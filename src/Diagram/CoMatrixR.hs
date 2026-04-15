{-# LANGUAGE InstanceSigs #-}
module Diagram.CoMatrixR (module Diagram.CoMatrixR) where

import Numeric.LinearAlgebra

-- | A square, non-singular matrix bundled with its cofactor matrix and
-- determinant.
--
-- Invariants (maintained by all smart constructors):
--   * '_mat' is square,
--   * @abs ('_det' cm) > 'peps'@  (the matrix is non-singular).
data CoMatrixR = CoMatrixR
  { _mat :: !(Matrix R)   -- ^ the square matrix  A
  , _cof :: !(Matrix R)   -- ^ the cofactor matrix C
  , _det :: !R            -- ^ det(A)
  }

instance Show CoMatrixR where
  show :: CoMatrixR -> String
  show (CoMatrixR m c d) = unlines
    [ "CoMatrixR  (det = " ++ show d ++ ")"
    , "  matrix:"
    , "    " ++ dispf 4 m
    , "  cofactor matrix:"
    , "    " ++ dispf 4 c ]

-- | Build a 'CoMatrixR' from a square, non-singular matrix.
--
-- Errors if:
--   * the matrix is not square,
--   * the matrix is 0×0 (degenerate / unsupported),
--   * the matrix is singular (@|det A| ≤ peps@).
--
-- For non-singular matrices the cofactor matrix is computed as
-- @C = det(A) · (A⁻¹)ᵀ@ in O(n³).
fromMatrix :: Matrix R -> CoMatrixR
fromMatrix m
  | rows m /= cols m = err "input must be a square matrix"
  | n == 0 = err "0×0 matrices are not supported"
  | n == 1 = -- 1×1: the sole entry must be non-zero.
      let v = atIndex m (0, 0)
      in if abs v <= peps then err "singular 1×1 matrix"
         else CoMatrixR m ((1><1) [1]) v
  | abs d <= peps = err $ "singular matrix (det ~= " ++ show d ++ ")"
  | otherwise = CoMatrixR m (scale d (tr (inv m))) d
  where
    n = rows m
    d = det m
    err = error . ("fromMatrix: " ++)

-- | The underlying square matrix.
matrix :: CoMatrixR -> Matrix R
matrix = _mat

-- | The cofactor matrix.
comatrix :: CoMatrixR -> Matrix R
comatrix = _cof

-- | The determinant of the matrix (cached, O(1)).
determinant :: CoMatrixR -> R
determinant = _det

-- | /O(1)/.  Compute the change in determinant that /would/ result
-- from replacing entry @(i,j)@ with a new value @v@, without
-- actually performing the modification:
--
-- @
-- deltaDet cm i j v  ==  determinant (modify cm i j v) - determinant cm
-- @
--
-- Mathematically,
--
-- $$\Delta\!\det \;=\; (v - A_{ij})\,C_{ij}$$
deltaDet :: CoMatrixR
         -> Int   -- ^ row index /i/
         -> Int   -- ^ column index /j/
         -> R     -- ^ proposed new value /v/
         -> R     -- ^ det(A') − det(A)
deltaDet (CoMatrixR m c _) i j v =
  (v - atIndex m (i, j)) * atIndex c (i, j)

-- | /O(n²)/.  Replace entry @(i,j)@ with a new value @v@ and
-- return the updated 'CoMatrixR' with a consistently updated
-- cofactor matrix and determinant.
--
-- The cofactor matrix is updated via the rank-1 formula
--
-- $$C'_{kl} = C_{kl}
--     + \frac{\delta}{\det A}
--       \bigl(C_{ij}\,C_{kl} - C_{kj}\,C_{il}\bigr)$$
--
-- where $\delta = v - A_{ij}$.
--
-- Errors if the modification would make the matrix singular
-- (@|det A'| ≤ peps@).
modify :: CoMatrixR
       -> Int   -- ^ row index /i/
       -> Int   -- ^ column index /j/
       -> R     -- ^ new value /v/
       -> CoMatrixR
modify (CoMatrixR m c d) i j v
  -- No change at all — short-circuit.
  | delta == 0   = CoMatrixR m c d
  -- Result would be singular — unsupported.
  | abs d' <= peps =
      error $ "modify: modification makes the matrix singular (det' ≈ "
           ++ show d' ++ ")"
  -- Non-singular both before and after: efficient rank-1 update.
  | otherwise    = CoMatrixR m' c' d'
  where
    delta = v - atIndex m (i, j)

    -- Updated matrix (single-entry change)
    m' = accum m (+) [((i, j), delta)]

    -- Updated determinant
    cij = atIndex c (i, j)
    d'  = d + delta * cij

    -- Updated cofactor matrix
    --   C' = C + α (C_ij · C  −  col_j(C) ⊗ row_i(C))
    -- where α = δ / det(A).
    alpha = delta / d
    colJ  = flatten $ c ?? (All, Pos (idxs [j]))  -- C_{·,j}
    rowI  = flatten $ c ?? (Pos (idxs [i]), All)  -- C_{i,·}
    c'    = add c
          $ scale alpha
          $ add (scale cij c)
                (scale (-1) (outer colJ rowI))
