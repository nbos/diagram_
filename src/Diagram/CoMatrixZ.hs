{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE InstanceSigs #-}

module Diagram.CoMatrixZ (module Diagram.CoMatrixZ) where

import Control.Monad
import Control.Monad.ST
import qualified Data.Vector.Unboxed as V
import qualified Data.Vector.Unboxed.Mutable as MV

import Diagram.Util

-- | Row-major, unboxed, immutable integer matrix.
data Matrix = Matrix
  { matRows :: !Int
  , matCols :: !Int
  , matData :: !(V.Vector Int)
  } deriving (Eq)

instance Show Matrix where
  show :: Matrix -> String
  show mat = unlines
    [ show [ idx mat r c | c <- [0 .. matCols mat - 1] ]
    | r <- [0 .. matRows mat - 1] ]

-- | /O(1)/ element access (unchecked).
idx :: Matrix -> Int -> Int -> Int
idx (Matrix _ nc v) r c = v `V.unsafeIndex` (r * nc + c)

-- | Build a 'Matrix' from a list of rows.
fromLists :: [[Int]] -> Matrix
fromLists [] = Matrix 0 0 V.empty
fromLists xss =
  let nr = length xss
      nc = length (head xss)
  in  Matrix nr nc (V.fromList (concat xss))

-- | Convert a 'Matrix' back to a list of rows.
toLists :: Matrix -> [[Int]]
toLists mat =
  [ [ idx mat r c | c <- [0 .. matCols mat - 1] ]
  | r <- [0 .. matRows mat - 1] ]

-- | A square integer matrix bundled with its cofactor matrix and
-- determinant.
--
-- All entries — matrix, cofactor matrix, and determinant — are exact
-- machine 'Int's.  No floating-point arithmetic is used anywhere.
--
-- __Overflow note.__ Intermediate products inside 'modify' and
-- 'bareiss' can reach roughly @(n!)² · B^(2n−1)@ for entry bound @B@.
-- For large @n@ or large entries, switch the element type to 'Integer'.
data CoMatrixZ = CoMatrixZ
  { _mat :: !Matrix   -- ^ the square matrix A
  , _cof :: !Matrix   -- ^ the cofactor matrix C
  , _det :: !Int }    -- ^ det(A)

instance Show CoMatrixZ where
  show (CoMatrixZ m c d) =
    "CoMatrixZ (det = " ++ show d ++ ")\n" ++
    "  mat: " ++ show (toLists m) ++ "\n" ++
    "  cof: " ++ show (toLists c)

-- | Build a 'CoMatrixZ' from a square integer matrix.
--
-- The cofactor matrix and determinant are computed in /O(n³)/ via
-- Bareiss fraction-free Gaussian elimination on the augmented matrix
-- @[A | I]@.
--
-- Errors if the matrix is not square or is singular.
fromMatrix :: Matrix -> CoMatrixZ
fromMatrix m
  | matRows m /= matCols m =
      error "fromMatrix: input must be a square matrix"
  | n == 0 = CoMatrixZ m m 1 -- empty: det = 1 by convention

  | n == 1 = let d = idx m 0 0
             in if d == 0 then error "fromMatrix: singular matrix"
                else CoMatrixZ m (fromLists [[1]]) d

  | otherwise = let (cof, d) = bareiss m
                in if d == 0 then error "fromMatrix: singular matrix"
                    else CoMatrixZ m cof d
  where n = matRows m

-- | The underlying square matrix.
matrix :: CoMatrixZ -> Matrix
matrix = _mat

-- | The cofactor matrix.
comatrix :: CoMatrixZ -> Matrix
comatrix = _cof

-- | The determinant of the matrix (cached, /O(1)/).
determinant :: CoMatrixZ -> Int
determinant = _det

-- | /O(1)/.  Compute the change in determinant that /would/ result from
-- replacing entry @(i,j)@ with a new value @v@, without actually
-- performing the modification:
--
-- @
-- deltaDet cm i j v  ==  determinant (modify cm i j v) − determinant cm
-- @
--
-- Mathematically,  $\Delta\!\det = (v - A_{ij})\,C_{ij}$.
deltaDet :: CoMatrixZ
         -> Int   -- ^ row index /i/
         -> Int   -- ^ column index /j/
         -> Int   -- ^ proposed new value /v/
         -> Int   -- ^ det(A') − det(A)
deltaDet (CoMatrixZ m c _) i j v =
  (v - idx m i j) * idx c i j

-- | /O(n²)/.  Replace entry @(i,j)@ with a new value @v@ and return the
-- updated 'CoMatrixZ' with a consistently updated cofactor matrix and
-- determinant.
--
-- The cofactor matrix is updated via the exact rank-1 formula
--
-- $$C'_{kl} \;=\; \frac{d'\,C_{kl} \;-\; \delta\,C_{kj}\,C_{il}}{d}$$
--
-- where $\delta = v - A_{ij}$ and $d' = d + \delta\,C_{ij}$.  The
-- division by $d$ is always exact in $\mathbb{Z}$.
--
-- Errors if the modification would make the matrix singular.
modify :: CoMatrixZ
       -> Int   -- ^ row index /i/
       -> Int   -- ^ column index /j/
       -> Int   -- ^ new value /v/
       -> CoMatrixZ
modify (CoMatrixZ m c d) i j v
  | delta == 0 = CoMatrixZ m c d
  | d'    == 0 = error "modify: result would be singular"
  | otherwise  = CoMatrixZ m' c' d'
  where
    n     = matRows m
    delta = v - idx m i j

    -- Updated matrix (single-entry change)
    m' = Matrix n n (matData m V.// [(i * n + j, v)])

    -- Updated determinant
    cij = idx c i j
    d'  = d + delta * cij

    -- Pre-extracted column j and row i of C
    colJ = V.generate n (\k -> idx c k j) -- C_{·,j}
    rowI = V.generate n (idx c i)         -- C_{i,·}

    -- Updated cofactor matrix (exact integer arithmetic, no rounding)
    c' = Matrix n n $ V.generate (n * n) $ \p ->
           let (k, l) = p `quotRem` n
               ckl    = matData c `V.unsafeIndex` p
               ckj    = colJ `V.unsafeIndex` k
               cil    = rowI `V.unsafeIndex` l
           in  (d' * ckl - delta * ckj * cil) `div` d

-- | Compute the cofactor matrix and determinant of a square integer
-- matrix using Bareiss fraction-free Gaussian elimination on the
-- augmented matrix @[A | I]@.
--
-- After full bidirectional elimination the left block becomes @(±det A)
-- · I@ and the right block holds @± adj(A)@.  The cofactor matrix is $C
-- = \operatorname{adj}(A)^{\!\top}$.
--
-- Every division in the Bareiss step is guaranteed exact by Sylvester's
-- identity, so all intermediate values remain in ℤ.
--
-- Complexity: /O(n³)/ time, /O(n²)/ space.
--
-- Returns @(cofactorMatrix, det)@. For a singular matrix returns @det =
-- 0@.
bareiss :: Matrix -> (Matrix, Int)
bareiss mat = runST $ do
    mv <- MV.new (n * nc)

    -- 1. Fill [A | I]
    numLoop 0 (n - 1) $ \r ->
      numLoop 0 (n - 1) $ \c -> do
        MV.unsafeWrite mv (r * nc + c) (idx mat r c)
        MV.unsafeWrite mv (r * nc + n + c) (if r == c then 1 else 0)

    -- 2. Elimination
    --  prev = pivot of the previous column (initialised to 1)
    --  sign = row-swap parity (+1 or −1)
    let step !col !prev !sign
          | col >= n  = return sign
          | otherwise = do
              mbPr <- pivotSearch mv col
              case mbPr of
                Nothing -> return 0 -- singular
                Just pr -> do
                  s <- if pr == col then return sign
                       else rowSwap mv col pr
                            >> return (negate sign)
                  piv <- MV.unsafeRead mv (col * nc + col)
                  numLoop 0 (n - 1) $ \row ->
                    when (row /= col) $ do
                      aRC <- MV.unsafeRead mv (row * nc + col)
                      numLoop 0 (nc - 1) $ \j -> do
                        aCJ <- MV.unsafeRead mv (col * nc + j)
                        aRJ <- MV.unsafeRead mv (row * nc + j)
                        -- Exact by Sylvester's identity
                        MV.unsafeWrite mv (row * nc + j)
                          ((piv * aRJ - aRC * aCJ) `div` prev)
                  step (col + 1) piv s

    sign <- step 0 1 1

    -- 3. Extract cofactor matrix and determinant
    frozen <- V.unsafeFreeze mv

    return $! if sign == 0
      then (Matrix n n (V.replicate (n * n) 0), 0)
      else
        -- Left diagonal entries are all  sign · det(A).
        -- Right block  =  sign · adj(A).
        -- Cofactor matrix  C[i][j] = adj(A)^T[i][j] = adj(A)[j][i]
        --                           = sign · M[j][n+i].
        let !d  = sign * (frozen `V.unsafeIndex` ((n - 1) * nc + n - 1))
            cof = V.generate (n * n) $ \k ->
                    let (i, j) = k `quotRem` n
                    in  sign * (frozen `V.unsafeIndex` (j * nc + n + i))
        in  (Matrix n n cof, d)

  where
    n  = matRows mat
    nc = 2 * n

    -- Find first row ≥ col with a non-zero entry in column col.
    pivotSearch mv col = go col
      where
        go !r | r >= n = return Nothing
        go !r = do
          val <- MV.unsafeRead mv (r * nc + col)
          if val /= 0 then return (Just r) else go (r + 1)

    -- Swap two entire rows of the augmented matrix.
    rowSwap mv r1 r2 =
      numLoop 0 (nc - 1) $ \j -> do
        let !o1 = r1 * nc + j
            !o2 = r2 * nc + j
        a <- MV.unsafeRead mv o1
        b <- MV.unsafeRead mv o2
        MV.unsafeWrite mv o1 b
        MV.unsafeWrite mv o2 a
