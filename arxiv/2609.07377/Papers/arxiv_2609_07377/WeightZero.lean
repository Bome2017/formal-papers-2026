module

public import Papers.arxiv_2609_07377.MatrixSystem

/-!
# Weight-`0` Rota–Baxter Operators on the Four-Dimensional Grassmann Algebra (`arXiv:2609.07377v2`)

This module formalizes Section 4 (*Rota-Baxter Operators with weight $0$ on
$\bigwedge(\mathbb{R}^2)$*) of Kamran Shakoor and Noor-ul-Ain, *The Classification of the
Rota-Baxter Operators on Four-dimensional Grassmann Algebra* (`arXiv:2609.07377v2`,
`The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`).

Working on Mathlib's canonical exterior algebra `ExteriorAlgebra R (Fin 2 → R)` equipped with its
four-element basis `ExteriorAlgebra.finTwoBasis R`, we establish:

1. The explicit `55`-equation polynomial system `ExteriorAlgebra.IsWeightZeroSystem` corresponding
   to `(c1)`–`(c55)` on `4 × 4` matrices `M` (`p_{r+1, c+1} = M r c`), together with its
   equivalences to `ExteriorAlgebra.IsFinTwoMatrixEquations (0 : R) M` and
   `IsRotaBaxterOperator (0 : R) P` over any commutative ring `R`.
2. The reduced algebraic characterization `ExteriorAlgebra.isWeightZeroSystem_real_iff_reduced`
   over `ℝ`, showing that row `0` and column `3` vanish, `M 1 1 = -M 2 2`, and the remaining
   entries satisfy six quadratic determinantal and orthogonality relations.
3. The complete `10`-branch matrix classification `ExteriorAlgebra.IsWeightZeroClassifiedMatrix`
   (`ExteriorAlgebra.weightZeroBranch1` through `ExteriorAlgebra.weightZeroBranch10`) with
   explicitly guarded nonzero denominators, the matrix equivalence
   `ExteriorAlgebra.isWeightZeroSystem_iff_classified`, the operator classification
   `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_iff_classified`, and the non-degenerate
   operator witness `ExteriorAlgebra.weightZeroBranch9Witness`.

## Main declarations

- `ExteriorAlgebra.IsWeightZeroSystem`: conjunction of the `55` scalar polynomial equations
  `(c1)`–`(c55)` on `M : Matrix (Fin 4) (Fin 4) R`.
- `ExteriorAlgebra.isFinTwoMatrixEquations_zero_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_toLin_finTwo_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_real_iff_isWeightZeroSystem`: bridges between
  weight-`0` Rota–Baxter operators, the four-matrix system, and `IsWeightZeroSystem`.
- `ExteriorAlgebra.isWeightZeroSystem_real_iff_reduced`: reduced `14`-condition characterization of
  `IsWeightZeroSystem M` over `ℝ`.
- `ExteriorAlgebra.weightZeroBranch1` .. `ExteriorAlgebra.weightZeroBranch10`: explicit `4 × 4`
  real matrix constructors for the `10` classification families.
- `ExteriorAlgebra.weightZeroBranch9_entries_ne_zero_iff`,
  `ExteriorAlgebra.weightZeroBranch10_entries_ne_zero_iff`: equivalences between the parameter
  non-vanishing conditions and the entrywise non-vanishing conditions on branches `9` and `10`.
- `ExteriorAlgebra.IsWeightZeroClassifiedMatrix`: `10`-branch classification predicate on
  `Matrix (Fin 4) (Fin 4) ℝ`.
- `ExteriorAlgebra.isWeightZeroSystem_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_toLin_finTwo_iff_classified`: complete classification
  of weight-`0` Rota–Baxter operators on `ExteriorAlgebra ℝ (Fin 2 → ℝ)`.
- `ExteriorAlgebra.weightZeroBranch9Witness`,
  `ExteriorAlgebra.weightZeroBranch9Witness_ne_zero`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_weightZeroBranch9Witness`: concrete nonzero
  weight-`0` Rota–Baxter operator on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` realizing branch `9`.

## Source correspondence

- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 4,
  equations `(c1)`–`(c55)`:
  `ExteriorAlgebra.IsWeightZeroSystem`, `ExteriorAlgebra.isWeightZeroSystem_def`,
  `ExteriorAlgebra.isWeightZeroSystem_iff`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_zero_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_toLin_finTwo_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_real_iff_isWeightZeroSystem`,
  `ExteriorAlgebra.isWeightZeroSystem_real_iff_reduced`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 4,
  Theorem 4.1 (Lean's `10`-branch `IsWeightZeroClassifiedMatrix` partitions the exact same
  solution set as the `3`-branch presentation in `v2`):
  `ExteriorAlgebra.weightZeroBranch1`, `ExteriorAlgebra.weightZeroBranch2`,
  `ExteriorAlgebra.weightZeroBranch3`, `ExteriorAlgebra.weightZeroBranch4`,
  `ExteriorAlgebra.weightZeroBranch5`, `ExteriorAlgebra.weightZeroBranch6`,
  `ExteriorAlgebra.weightZeroBranch7`, `ExteriorAlgebra.weightZeroBranch8`,
  `ExteriorAlgebra.weightZeroBranch9`, `ExteriorAlgebra.weightZeroBranch10`,
  `ExteriorAlgebra.weightZeroBranch9_entries_ne_zero_iff`,
  `ExteriorAlgebra.weightZeroBranch10_entries_ne_zero_iff`,
  `ExteriorAlgebra.IsWeightZeroClassifiedMatrix`,
  `ExteriorAlgebra.isWeightZeroClassifiedMatrix_def`,
  `ExteriorAlgebra.isWeightZeroClassifiedMatrix_iff`,
  `ExteriorAlgebra.isWeightZeroSystem_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_finTwo_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_toLin_finTwo_iff_classified`,
  `ExteriorAlgebra.weightZeroBranch9Witness`,
  `ExteriorAlgebra.weightZeroBranch9Witness_ne_zero`,
  `ExteriorAlgebra.isRotaBaxterOperator_zero_weightZeroBranch9Witness`.
-/

@[expose] public section

namespace Papers.«arxiv_2609_07377»

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra

section PolynomialSystem

/-- The `55`-equation scalar polynomial system `(c1)`–`(c55)` characterizing `4 × 4` matrices `M`
(`p_{r+1, c+1} = M r c`) of Rota–Baxter operators of weight `0` on
`ExteriorAlgebra R (Fin 2 → R)` with respect to `finTwoBasis R`. -/
def IsWeightZeroSystem {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 = 0 ∧
    2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 = 0 ∧
    2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 = 0 ∧
    2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 = 0 ∧
    M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
    M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
    M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
    -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
      M 3 1 * M 3 3 = 0 ∧
    M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
    M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
    M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
    -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
      M 3 2 * M 3 3 = 0 ∧
    M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
    M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
    M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
    -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
    M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
    M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
    M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
    M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
      M 3 1 * M 3 3 = 0 ∧
    M 0 1 ^ 2 = 0 ∧ M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
    M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
    -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
    M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
    -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
    M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
    -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
    -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
    M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
      M 3 2 * M 3 3 = 0 ∧
    -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
    M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
    -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
    M 0 2 ^ 2 = 0 ∧ -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
    M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
    M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
    M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
    M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
    M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
    -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 1 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧
    -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
    M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
    M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧ M 0 3 ^ 2 = 0

section SystemOverCommRing

variable {R : Type*} [CommRing R]

lemma isWeightZeroSystem_def (M : Matrix (Fin 4) (Fin 4) R) :
    IsWeightZeroSystem M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 = 0 ∧
        M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
        M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
        M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
        -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
          M 3 1 * M 3 3 = 0 ∧
        M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
        M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
        M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
        -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
          M 3 2 * M 3 3 = 0 ∧
        M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
        M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
        M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
        -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
        M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
        M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
        M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
        M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
          M 3 1 * M 3 3 = 0 ∧
        M 0 1 ^ 2 = 0 ∧ M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
        M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
        -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
        M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
        M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
        -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
        -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
        M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
          M 3 2 * M 3 3 = 0 ∧
        -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
        M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
        -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
        M 0 2 ^ 2 = 0 ∧ -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
        M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
        M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
        M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
        M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
        -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 1 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧
        -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
        M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧ M 0 3 ^ 2 = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isWeightZeroSystem_iff (M : Matrix (Fin 4) (Fin 4) R) :
    IsWeightZeroSystem M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 = 0 ∧
        2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 = 0 ∧
        M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
        M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
        M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
        -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
          M 3 1 * M 3 3 = 0 ∧
        M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
        M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
        M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
        -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
          M 3 2 * M 3 3 = 0 ∧
        M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
        M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
        M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
        -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
        M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 = 0 ∧
        M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 = 0 ∧
        M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 = 0 ∧
        M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
          M 3 1 * M 3 3 = 0 ∧
        M 0 1 ^ 2 = 0 ∧ M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
        M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
        -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
        M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
        M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 = 0 ∧
        -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 = 0 ∧
        -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 = 0 ∧
        M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
          M 3 2 * M 3 3 = 0 ∧
        -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 = 0 ∧
        M 1 1 * M 1 3 + M 1 3 * M 2 2 = 0 ∧ M 1 1 * M 2 3 + M 2 2 * M 2 3 = 0 ∧
        -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 = 0 ∧
        M 0 2 ^ 2 = 0 ∧ -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
        M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 = 0 ∧
        M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 = 0 ∧
        M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 = 0 ∧
        M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 = 0 ∧
        -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧ M 1 3 * M 2 3 = 0 ∧ M 2 3 ^ 2 = 0 ∧
        -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
        M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧ M 1 3 ^ 2 = 0 ∧ M 1 3 * M 2 3 = 0 ∧
        M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧ M 0 3 ^ 2 = 0 :=
  Iff.rfl

/-- Over any commutative ring `R`, a `4 × 4` matrix `M` satisfies the weight-`0` four-matrix
system `IsFinTwoMatrixEquations (0 : R) M` if and only if its entries satisfy the `55`-equation
polynomial system `IsWeightZeroSystem M`. -/
theorem isFinTwoMatrixEquations_zero_iff_isWeightZeroSystem (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations (0 : R) M ↔ IsWeightZeroSystem M := by
  rw [isFinTwoMatrixEquations_zero_iff_coord, isWeightZeroSystem_iff]

/-- Over any commutative ring `R`, an `R`-linear endomorphism `P` of
`ExteriorAlgebra R (Fin 2 → R)` is a Rota–Baxter operator of weight `0` if and only if its matrix
with respect to `finTwoBasis R` satisfies `IsWeightZeroSystem`. -/
theorem isRotaBaxterOperator_zero_finTwo_iff_isWeightZeroSystem
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) :
    IsRotaBaxterOperator (0 : R) P ↔
      IsWeightZeroSystem (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) :=
  (isRotaBaxterOperator_finTwo_iff_matrixEquations (0 : R) P).trans
    (isFinTwoMatrixEquations_zero_iff_isWeightZeroSystem _)

/-- Over any commutative ring `R`, a `4 × 4` matrix `M` defines a weight-`0` Rota–Baxter operator
`Matrix.toLin (finTwoBasis R) (finTwoBasis R) M` on `ExteriorAlgebra R (Fin 2 → R)` if and only if
`M` satisfies `IsWeightZeroSystem M`. -/
theorem isRotaBaxterOperator_zero_toLin_finTwo_iff_isWeightZeroSystem
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsRotaBaxterOperator (0 : R) (Matrix.toLin (finTwoBasis R) (finTwoBasis R) M) ↔
      IsWeightZeroSystem M :=
  (isRotaBaxterOperator_toLin_finTwo_iff_matrixEquations (0 : R) M).trans
    (isFinTwoMatrixEquations_zero_iff_isWeightZeroSystem M)

end SystemOverCommRing

/-- Over `ℝ`, an `ℝ`-linear endomorphism `P` of `ExteriorAlgebra ℝ (Fin 2 → ℝ)` is a Rota–Baxter
operator of weight `0` if and only if its matrix with respect to `finTwoBasis ℝ` satisfies
`IsWeightZeroSystem`. -/
theorem isRotaBaxterOperator_zero_finTwo_real_iff_isWeightZeroSystem
    (P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    IsRotaBaxterOperator (0 : ℝ) P ↔
      IsWeightZeroSystem (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P) :=
  isRotaBaxterOperator_zero_finTwo_iff_isWeightZeroSystem P

end PolynomialSystem

section ReducedCharacterization

/-- Over `ℝ`, the `55`-equation polynomial system `IsWeightZeroSystem M` is equivalent to the
vanishing of row `0` and column `3` together with the trace condition `M 1 1 = -M 2 2` and six
quadratic relations on the remaining nine entries. -/
theorem isWeightZeroSystem_real_iff_reduced (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightZeroSystem M ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
        M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0 ∧
        M 1 1 = -M 2 2 ∧ M 1 2 * M 2 1 = -(M 2 2 ^ 2) ∧
        M 1 0 * M 2 1 = -(M 2 0 * M 2 2) ∧ M 1 2 * M 2 0 = M 1 0 * M 2 2 ∧
        M 2 1 * M 3 2 = M 2 2 * M 3 1 ∧ M 1 2 * M 3 1 = -(M 2 2 * M 3 2) ∧
        M 1 0 * M 3 1 + M 2 0 * M 3 2 = 0 := by
  constructor
  · rw [isWeightZeroSystem_iff]
    rintro ⟨hc1, _, _, hc4, _, hc6, _, hc8, _, _, hc11, hc12, _, _, _, hc16, _, _, _, hc20,
      hc21, _, _, _, hc25, _, hc27, _, _, _, _, _, hc33, _, _, _, _, hc38, _, hc40, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hc55⟩
    have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp hc21
    have h02 : M 0 2 = 0 := sq_eq_zero_iff.mp hc38
    have h03 : M 0 3 = 0 := sq_eq_zero_iff.mp hc55
    have h13 : M 1 3 = 0 := sq_eq_zero_iff.mp hc40
    have h23 : M 2 3 = 0 := sq_eq_zero_iff.mp hc27
    have h00 : M 0 0 = 0 :=
      sq_eq_zero_iff.mp (by simpa [h01, h02, h03] using hc1)
    have h33 : M 3 3 = 0 :=
      sq_eq_zero_iff.mp (by simpa [h13, h23] using hc16)
    rw [h13] at hc6
    rw [h23] at hc11
    rw [h33] at hc25
    have hsum_sq : (M 1 1 + M 2 2) ^ 2 = 0 := by
      have hcomb : (M 1 1 + M 2 2) ^ 2 =
          (M 1 1 ^ 2 + M 1 2 * M 2 1 - 0 * M 2 0 + 0 * M 3 1) +
            (M 1 0 * 0 + M 1 2 * M 2 1 + M 2 2 ^ 2 + 0 * M 3 2) -
            2 * (-M 1 1 * M 2 2 + M 1 1 * 0 + M 1 2 * M 2 1 + M 2 2 * 0) := by
        ring
      linarith
    have h11 : M 1 1 = -M 2 2 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsum_sq)
    rw [h33] at hc4 hc8 hc20 hc12 hc33
    rw [h11] at hc8 hc20
    exact ⟨h00, h01, h02, h03, h13, h23, h33, h11,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h00, h01, h02, h03, h13, h23, h33, h11, hq1, hq2, hq3, hq4, hq5, hq6⟩
    rw [isWeightZeroSystem_iff, h00, h01, h02, h03, h13, h23, h33, h11]
    refine ⟨by ring, by linarith, by linarith, by linarith, by ring,
      by linarith, by ring, by linarith, by ring, by ring,
      by linarith, by linarith, by ring, by ring, by ring,
      by ring, by ring, by linarith, by ring, by linarith,
      by ring, by ring, by ring, by ring, by linarith,
      by ring, by ring, by ring, by ring, by ring,
      by ring, by linarith, by linarith, by ring, by ring,
      by ring, by linarith, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring⟩

end ReducedCharacterization

section ClassificationBranches

/-- First matrix family in the weight-`0` classification (`p43 ≠ 0`), supported on rows `1, 3` and
columns `0, 2`. -/
def weightZeroBranch1 (p21 p23 p41 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => p21
    | 1, 2 => p23
    | 3, 0 => p41
    | 3, 2 => p43
    | _, _ => 0

lemma weightZeroBranch1_def (p21 p23 p41 p43 : ℝ) :
    weightZeroBranch1 p21 p23 p41 p43 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => p21
        | 1, 2 => p23
        | 3, 0 => p41
        | 3, 2 => p43
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch1_apply (p21 p23 p41 p43 : ℝ) (r c : Fin 4) :
    weightZeroBranch1 p21 p23 p41 p43 r c =
      match r.val, c.val with
      | 1, 0 => p21
      | 1, 2 => p23
      | 3, 0 => p41
      | 3, 2 => p43
      | _, _ => 0 := rfl

/-- Second matrix family in the weight-`0` classification (`p32 * p42 ≠ 0`), supported on rows
`2, 3` and columns `0, 1`. -/
def weightZeroBranch2 (p31 p32 p41 p42 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 2, 0 => p31
    | 2, 1 => p32
    | 3, 0 => p41
    | 3, 1 => p42
    | _, _ => 0

lemma weightZeroBranch2_def (p31 p32 p41 p42 : ℝ) :
    weightZeroBranch2 p31 p32 p41 p42 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 2, 0 => p31
        | 2, 1 => p32
        | 3, 0 => p41
        | 3, 1 => p42
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch2_apply (p31 p32 p41 p42 : ℝ) (r c : Fin 4) :
    weightZeroBranch2 p31 p32 p41 p42 r c =
      match r.val, c.val with
      | 2, 0 => p31
      | 2, 1 => p32
      | 3, 0 => p41
      | 3, 1 => p42
      | _, _ => 0 := rfl

/-- Third matrix family in the weight-`0` classification (unconstrained parameters `p21, p23, p41`,
including the zero matrix). -/
def weightZeroBranch3 (p21 p23 p41 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => p21
    | 1, 2 => p23
    | 3, 0 => p41
    | _, _ => 0

lemma weightZeroBranch3_def (p21 p23 p41 : ℝ) :
    weightZeroBranch3 p21 p23 p41 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => p21
        | 1, 2 => p23
        | 3, 0 => p41
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch3_apply (p21 p23 p41 : ℝ) (r c : Fin 4) :
    weightZeroBranch3 p21 p23 p41 r c =
      match r.val, c.val with
      | 1, 0 => p21
      | 1, 2 => p23
      | 3, 0 => p41
      | _, _ => 0 := rfl

/-- Fourth matrix family in the weight-`0` classification (`p42 ≠ 0`), supported on entries
`(2, 0)`, `(3, 0)`, and `(3, 1)`. -/
def weightZeroBranch4 (p31 p41 p42 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 2, 0 => p31
    | 3, 0 => p41
    | 3, 1 => p42
    | _, _ => 0

lemma weightZeroBranch4_def (p31 p41 p42 : ℝ) :
    weightZeroBranch4 p31 p41 p42 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 2, 0 => p31
        | 3, 0 => p41
        | 3, 1 => p42
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch4_apply (p31 p41 p42 : ℝ) (r c : Fin 4) :
    weightZeroBranch4 p31 p41 p42 r c =
      match r.val, c.val with
      | 2, 0 => p31
      | 3, 0 => p41
      | 3, 1 => p42
      | _, _ => 0 := rfl

/-- Fifth matrix family in the weight-`0` classification (`p32 ≠ 0`), supported on entries
`(2, 0)`, `(2, 1)`, and `(3, 0)`. -/
def weightZeroBranch5 (p31 p32 p41 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 2, 0 => p31
    | 2, 1 => p32
    | 3, 0 => p41
    | _, _ => 0

lemma weightZeroBranch5_def (p31 p32 p41 : ℝ) :
    weightZeroBranch5 p31 p32 p41 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 2, 0 => p31
        | 2, 1 => p32
        | 3, 0 => p41
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch5_apply (p31 p32 p41 : ℝ) (r c : Fin 4) :
    weightZeroBranch5 p31 p32 p41 r c =
      match r.val, c.val with
      | 2, 0 => p31
      | 2, 1 => p32
      | 3, 0 => p41
      | _, _ => 0 := rfl

/-- Sixth matrix family in the weight-`0` classification (`p31 ≠ 0`), supported on column `0` in
rows `1, 2, 3`. -/
def weightZeroBranch6 (p21 p31 p41 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => p21
    | 2, 0 => p31
    | 3, 0 => p41
    | _, _ => 0

lemma weightZeroBranch6_def (p21 p31 p41 : ℝ) :
    weightZeroBranch6 p21 p31 p41 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => p21
        | 2, 0 => p31
        | 3, 0 => p41
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch6_apply (p21 p31 p41 : ℝ) (r c : Fin 4) :
    weightZeroBranch6 p21 p31 p41 r c =
      match r.val, c.val with
      | 1, 0 => p21
      | 2, 0 => p31
      | 3, 0 => p41
      | _, _ => 0 := rfl

/-- Seventh matrix family in the weight-`0` classification (`p31 ≠ 0, p42 ≠ 0, p43 ≠ 0`), with
entry `(1, 0)` equal to `-(p31 * p43) / p42`. -/
noncomputable def weightZeroBranch7 (p31 p41 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => -(p31 * p43) / p42
    | 2, 0 => p31
    | 3, 0 => p41
    | 3, 1 => p42
    | 3, 2 => p43
    | _, _ => 0

lemma weightZeroBranch7_def (p31 p41 p42 p43 : ℝ) :
    weightZeroBranch7 p31 p41 p42 p43 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => -(p31 * p43) / p42
        | 2, 0 => p31
        | 3, 0 => p41
        | 3, 1 => p42
        | 3, 2 => p43
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch7_apply (p31 p41 p42 p43 : ℝ) (r c : Fin 4) :
    weightZeroBranch7 p31 p41 p42 p43 r c =
      match r.val, c.val with
      | 1, 0 => -(p31 * p43) / p42
      | 2, 0 => p31
      | 3, 0 => p41
      | 3, 1 => p42
      | 3, 2 => p43
      | _, _ => 0 := rfl

/-- Eighth matrix family in the weight-`0` classification (`p42 ≠ 0, p43 ≠ 0`), supported on row
`3` in columns `0, 1, 2`. -/
def weightZeroBranch8 (p41 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 3, 0 => p41
    | 3, 1 => p42
    | 3, 2 => p43
    | _, _ => 0

lemma weightZeroBranch8_def (p41 p42 p43 : ℝ) :
    weightZeroBranch8 p41 p42 p43 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 3, 0 => p41
        | 3, 1 => p42
        | 3, 2 => p43
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch8_apply (p41 p42 p43 : ℝ) (r c : Fin 4) :
    weightZeroBranch8 p41 p42 p43 r c =
      match r.val, c.val with
      | 3, 0 => p41
      | 3, 1 => p42
      | 3, 2 => p43
      | _, _ => 0 := rfl

/-- Ninth matrix family in the weight-`0` classification (`p33 ≠ 0, p42 ≠ 0, p43 ≠ 0`), realizing
the generic five-parameter non-vanishing odd-diagonal locus. -/
noncomputable def weightZeroBranch9 (p31 p33 p41 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => -(p31 * p43) / p42
    | 1, 1 => -p33
    | 1, 2 => -(p33 * p43) / p42
    | 2, 0 => p31
    | 2, 1 => (p33 * p42) / p43
    | 2, 2 => p33
    | 3, 0 => p41
    | 3, 1 => p42
    | 3, 2 => p43
    | _, _ => 0

lemma weightZeroBranch9_def (p31 p33 p41 p42 p43 : ℝ) :
    weightZeroBranch9 p31 p33 p41 p42 p43 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => -(p31 * p43) / p42
        | 1, 1 => -p33
        | 1, 2 => -(p33 * p43) / p42
        | 2, 0 => p31
        | 2, 1 => (p33 * p42) / p43
        | 2, 2 => p33
        | 3, 0 => p41
        | 3, 1 => p42
        | 3, 2 => p43
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch9_apply (p31 p33 p41 p42 p43 : ℝ) (r c : Fin 4) :
    weightZeroBranch9 p31 p33 p41 p42 p43 r c =
      match r.val, c.val with
      | 1, 0 => -(p31 * p43) / p42
      | 1, 1 => -p33
      | 1, 2 => -(p33 * p43) / p42
      | 2, 0 => p31
      | 2, 1 => (p33 * p42) / p43
      | 2, 2 => p33
      | 3, 0 => p41
      | 3, 1 => p42
      | 3, 2 => p43
      | _, _ => 0 := rfl

/-- Tenth matrix family in the weight-`0` classification (`p32 ≠ 0, p33 ≠ 0`), realizing the
four-parameter non-vanishing odd-diagonal locus with `p42 = p43 = 0`. -/
noncomputable def weightZeroBranch10 (p31 p32 p33 p41 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 1, 0 => -(p31 * p33) / p32
    | 1, 1 => -p33
    | 1, 2 => -(p33 ^ 2) / p32
    | 2, 0 => p31
    | 2, 1 => p32
    | 2, 2 => p33
    | 3, 0 => p41
    | _, _ => 0

lemma weightZeroBranch10_def (p31 p32 p33 p41 : ℝ) :
    weightZeroBranch10 p31 p32 p33 p41 =
      Matrix.of fun r c ↦
        match r.val, c.val with
        | 1, 0 => -(p31 * p33) / p32
        | 1, 1 => -p33
        | 1, 2 => -(p33 ^ 2) / p32
        | 2, 0 => p31
        | 2, 1 => p32
        | 2, 2 => p33
        | 3, 0 => p41
        | _, _ => 0 := rfl

@[simp, grind =]
lemma weightZeroBranch10_apply (p31 p32 p33 p41 : ℝ) (r c : Fin 4) :
    weightZeroBranch10 p31 p32 p33 p41 r c =
      match r.val, c.val with
      | 1, 0 => -(p31 * p33) / p32
      | 1, 1 => -p33
      | 1, 2 => -(p33 ^ 2) / p32
      | 2, 0 => p31
      | 2, 1 => p32
      | 2, 2 => p33
      | 3, 0 => p41
      | _, _ => 0 := rfl

private lemma finFour_val_zero : (0 : Fin 4).val = 0 := rfl
private lemma finFour_val_one : (1 : Fin 4).val = 1 := rfl
private lemma finFour_val_two : (2 : Fin 4).val = 2 := rfl
private lemma finFour_val_three : (3 : Fin 4).val = 3 := rfl

/-- On `M = weightZeroBranch9 p31 p33 p41 p42 p43`, the denominator-safe parameter condition
`p33 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0` is equivalent to the entrywise condition
`M 3 2 ≠ 0 ∧ M 2 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 1 1 ≠ 0`. -/
theorem weightZeroBranch9_entries_ne_zero_iff {M : Matrix (Fin 4) (Fin 4) ℝ}
    {p31 p33 p41 p42 p43 : ℝ} (hM : M = weightZeroBranch9 p31 p33 p41 p42 p43) :
    p33 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ↔
      M 3 2 ≠ 0 ∧ M 2 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 1 1 ≠ 0 := by
  subst hM
  simp only [weightZeroBranch9_apply, Fin.isValue, finFour_val_one, finFour_val_two,
    finFour_val_three, neg_ne_zero]
  constructor
  · rintro ⟨hp33, hp42, hp43⟩
    exact ⟨hp43, div_ne_zero (mul_ne_zero hp33 hp42) hp43,
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hp33 hp43)) hp42, hp33⟩
  · rintro ⟨hp43, h21, _, hp33⟩
    refine ⟨hp33, ?_, hp43⟩
    intro hp42
    rw [hp42, mul_zero, zero_div] at h21
    exact h21 rfl

/-- On `M = weightZeroBranch10 p31 p32 p33 p41`, the denominator-safe parameter condition
`p32 ≠ 0 ∧ p33 ≠ 0` is equivalent to the entrywise condition
`M 2 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 1 1 ≠ 0`. -/
theorem weightZeroBranch10_entries_ne_zero_iff {M : Matrix (Fin 4) (Fin 4) ℝ}
    {p31 p32 p33 p41 : ℝ} (hM : M = weightZeroBranch10 p31 p32 p33 p41) :
    p32 ≠ 0 ∧ p33 ≠ 0 ↔ M 2 1 ≠ 0 ∧ M 1 2 ≠ 0 ∧ M 1 1 ≠ 0 := by
  subst hM
  simp only [weightZeroBranch10_apply, Fin.isValue, finFour_val_one, finFour_val_two, neg_ne_zero]
  constructor
  · rintro ⟨hp32, hp33⟩
    exact ⟨hp32, div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp33)) hp32, hp33⟩
  · rintro ⟨hp32, _, hp33⟩
    exact ⟨hp32, hp33⟩

/-- Complete `10`-branch matrix classification predicate for Rota–Baxter operators of weight `0` on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)` with respect to `finTwoBasis ℝ`, with every denominator explicitly
constrained to be nonzero. -/
def IsWeightZeroClassifiedMatrix (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∃ p21 p23 p41 p43 : ℝ, p43 ≠ 0 ∧ M = weightZeroBranch1 p21 p23 p41 p43) ∨
    (∃ p31 p32 p41 p42 : ℝ, p32 * p42 ≠ 0 ∧ M = weightZeroBranch2 p31 p32 p41 p42) ∨
    (∃ p21 p23 p41 : ℝ, M = weightZeroBranch3 p21 p23 p41) ∨
    (∃ p31 p41 p42 : ℝ, p42 ≠ 0 ∧ M = weightZeroBranch4 p31 p41 p42) ∨
    (∃ p31 p32 p41 : ℝ, p32 ≠ 0 ∧ M = weightZeroBranch5 p31 p32 p41) ∨
    (∃ p21 p31 p41 : ℝ, p31 ≠ 0 ∧ M = weightZeroBranch6 p21 p31 p41) ∨
    (∃ p31 p41 p42 p43 : ℝ, p31 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
      M = weightZeroBranch7 p31 p41 p42 p43) ∨
    (∃ p41 p42 p43 : ℝ, p42 ≠ 0 ∧ p43 ≠ 0 ∧ M = weightZeroBranch8 p41 p42 p43) ∨
    (∃ p31 p33 p41 p42 p43 : ℝ, p33 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
      M = weightZeroBranch9 p31 p33 p41 p42 p43) ∨
    (∃ p31 p32 p33 p41 : ℝ, p32 ≠ 0 ∧ p33 ≠ 0 ∧ M = weightZeroBranch10 p31 p32 p33 p41)

lemma isWeightZeroClassifiedMatrix_def (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightZeroClassifiedMatrix M ↔
      (∃ p21 p23 p41 p43 : ℝ, p43 ≠ 0 ∧ M = weightZeroBranch1 p21 p23 p41 p43) ∨
        (∃ p31 p32 p41 p42 : ℝ, p32 * p42 ≠ 0 ∧ M = weightZeroBranch2 p31 p32 p41 p42) ∨
        (∃ p21 p23 p41 : ℝ, M = weightZeroBranch3 p21 p23 p41) ∨
        (∃ p31 p41 p42 : ℝ, p42 ≠ 0 ∧ M = weightZeroBranch4 p31 p41 p42) ∨
        (∃ p31 p32 p41 : ℝ, p32 ≠ 0 ∧ M = weightZeroBranch5 p31 p32 p41) ∨
        (∃ p21 p31 p41 : ℝ, p31 ≠ 0 ∧ M = weightZeroBranch6 p21 p31 p41) ∨
        (∃ p31 p41 p42 p43 : ℝ, p31 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = weightZeroBranch7 p31 p41 p42 p43) ∨
        (∃ p41 p42 p43 : ℝ, p42 ≠ 0 ∧ p43 ≠ 0 ∧ M = weightZeroBranch8 p41 p42 p43) ∨
        (∃ p31 p33 p41 p42 p43 : ℝ, p33 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = weightZeroBranch9 p31 p33 p41 p42 p43) ∨
        (∃ p31 p32 p33 p41 : ℝ, p32 ≠ 0 ∧ p33 ≠ 0 ∧ M = weightZeroBranch10 p31 p32 p33 p41) :=
  Iff.rfl

@[simp, grind =]
lemma isWeightZeroClassifiedMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightZeroClassifiedMatrix M ↔
      (∃ p21 p23 p41 p43 : ℝ, p43 ≠ 0 ∧ M = weightZeroBranch1 p21 p23 p41 p43) ∨
        (∃ p31 p32 p41 p42 : ℝ, p32 * p42 ≠ 0 ∧ M = weightZeroBranch2 p31 p32 p41 p42) ∨
        (∃ p21 p23 p41 : ℝ, M = weightZeroBranch3 p21 p23 p41) ∨
        (∃ p31 p41 p42 : ℝ, p42 ≠ 0 ∧ M = weightZeroBranch4 p31 p41 p42) ∨
        (∃ p31 p32 p41 : ℝ, p32 ≠ 0 ∧ M = weightZeroBranch5 p31 p32 p41) ∨
        (∃ p21 p31 p41 : ℝ, p31 ≠ 0 ∧ M = weightZeroBranch6 p21 p31 p41) ∨
        (∃ p31 p41 p42 p43 : ℝ, p31 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = weightZeroBranch7 p31 p41 p42 p43) ∨
        (∃ p41 p42 p43 : ℝ, p42 ≠ 0 ∧ p43 ≠ 0 ∧ M = weightZeroBranch8 p41 p42 p43) ∨
        (∃ p31 p33 p41 p42 p43 : ℝ, p33 ≠ 0 ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = weightZeroBranch9 p31 p33 p41 p42 p43) ∨
        (∃ p31 p32 p33 p41 : ℝ, p32 ≠ 0 ∧ p33 ≠ 0 ∧ M = weightZeroBranch10 p31 p32 p33 p41) :=
  Iff.rfl

end ClassificationBranches

section ClassificationTheorem

private lemma eq_of_zero_border {M N : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0)
    (hN : N 0 0 = 0 ∧ N 0 1 = 0 ∧ N 0 2 = 0 ∧ N 0 3 = 0 ∧
      N 1 3 = 0 ∧ N 2 3 = 0 ∧ N 3 3 = 0)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2)
    (h30 : M 3 0 = N 3 0) (h31 : M 3 1 = N 3 1) (h32 : M 3 2 = N 3 2) :
    M = N := by
  rcases hM with ⟨hM00, hM01, hM02, hM03, hM13, hM23, hM33⟩
  rcases hN with ⟨hN00, hN01, hN02, hN03, hN13, hN23, hN33⟩
  ext r c
  fin_cases r <;> fin_cases c <;> simp_all

private lemma isWeightZeroSystem_of_classified {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hClass : IsWeightZeroClassifiedMatrix M) : IsWeightZeroSystem M := by
  rw [isWeightZeroSystem_real_iff_reduced]
  rw [isWeightZeroClassifiedMatrix_iff] at hClass
  rcases hClass with
    ⟨p21, p23, p41, p43, _, rfl⟩ |
    ⟨p31, p32, p41, p42, _, rfl⟩ |
    ⟨p21, p23, p41, rfl⟩ |
    ⟨p31, p41, p42, _, rfl⟩ |
    ⟨p31, p32, p41, _, rfl⟩ |
    ⟨p21, p31, p41, _, rfl⟩ |
    ⟨p31, p41, p42, p43, _, hp42, _, rfl⟩ |
    ⟨p41, p42, p43, _, _, rfl⟩ |
    ⟨p31, p33, p41, p42, p43, _, hp42, hp43, rfl⟩ |
    ⟨p31, p32, p33, p41, hp32, _, rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [weightZeroBranch7_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
      finFour_val_two, finFour_val_three, neg_zero, sq, mul_zero, zero_mul, true_and]
    field_simp
    ring
  · simp
  · simp only [weightZeroBranch9_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
      finFour_val_two, finFour_val_three, true_and]
    refine ⟨by field_simp, by field_simp, by field_simp, by field_simp, by field_simp, ?_⟩
    field_simp
    ring
  · simp only [weightZeroBranch10_apply, Fin.isValue, finFour_val_zero, finFour_val_one,
      finFour_val_two, finFour_val_three, neg_zero, mul_zero, add_zero, true_and, and_true]
    exact ⟨by field_simp, by field_simp, by field_simp⟩

private lemma isWeightZeroClassifiedMatrix_of_system {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hSys : IsWeightZeroSystem M) : IsWeightZeroClassifiedMatrix M := by
  obtain ⟨h00, h01, h02, h03, h13, h23, h33, h11, hq1, hq2, hq3, hq4, hq5, hq6⟩ :=
    (isWeightZeroSystem_real_iff_reduced M).mp hSys
  have hBorder : M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = 0 :=
    ⟨h00, h01, h02, h03, h13, h23, h33⟩
  rw [isWeightZeroClassifiedMatrix_iff]
  by_cases hp33 : M 2 2 = 0
  · have hp22 : M 1 1 = 0 := by simp [h11, hp33]
    rw [hp33] at hq1 hq2 hq3 hq4 hq5
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
      zero_mul] at hq1 hq2 hq3 hq4 hq5
    by_cases hp42 : M 3 1 = 0
    · by_cases hp43 : M 3 2 = 0
      · by_cases hp32 : M 2 1 = 0
        · by_cases hp31 : M 2 0 = 0
          · -- Branch 3: p33 = p42 = p43 = p32 = p31 = 0
            exact Or.inr <| Or.inr <| Or.inl ⟨M 1 0, M 1 2, M 3 0,
              eq_of_zero_border hBorder (by simp) rfl hp22 rfl hp31 hp32 hp33 rfl hp42 hp43⟩
          · -- Branch 6: p33 = p42 = p43 = p32 = 0, p31 ≠ 0
            have hp23 : M 1 2 = 0 := (mul_eq_zero.mp hq3).resolve_right hp31
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨M 1 0, M 2 0, M 3 0, hp31,
                eq_of_zero_border hBorder (by simp) rfl hp22 hp23 rfl hp32 hp33 rfl hp42 hp43⟩
        · -- Branch 5: p33 = p42 = p43 = 0, p32 ≠ 0
          have hp23 : M 1 2 = 0 := (mul_eq_zero.mp hq1).resolve_right hp32
          have hp21 : M 1 0 = 0 := (mul_eq_zero.mp hq2).resolve_right hp32
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨M 2 0, M 2 1, M 3 0, hp32,
              eq_of_zero_border hBorder (by simp) hp21 hp22 hp23 rfl rfl hp33 rfl hp42 hp43⟩
      · -- Branch 1: p33 = p42 = 0, p43 ≠ 0
        have hp32 : M 2 1 = 0 := (mul_eq_zero.mp hq4).resolve_right hp43
        have hp31 : M 2 0 = 0 := by
          rw [hp42, mul_zero, zero_add] at hq6
          exact (mul_eq_zero.mp hq6).resolve_right hp43
        exact Or.inl ⟨M 1 0, M 1 2, M 3 0, M 3 2, hp43,
          eq_of_zero_border hBorder (by simp) rfl hp22 rfl hp31 hp32 hp33 rfl hp42 rfl⟩
    · by_cases hp43 : M 3 2 = 0
      · have hp23 : M 1 2 = 0 := (mul_eq_zero.mp hq5).resolve_right hp42
        have hp21 : M 1 0 = 0 := by
          rw [hp43, mul_zero, add_zero] at hq6
          exact (mul_eq_zero.mp hq6).resolve_right hp42
        by_cases hp32 : M 2 1 = 0
        · -- Branch 4: p33 = p43 = p32 = 0, p42 ≠ 0
          exact Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨M 2 0, M 3 0, M 3 1, hp42,
              eq_of_zero_border hBorder (by simp) hp21 hp22 hp23 rfl hp32 hp33 rfl rfl hp43⟩
        · -- Branch 2: p33 = p43 = 0, p42 ≠ 0, p32 ≠ 0
          exact Or.inr <| Or.inl
            ⟨M 2 0, M 2 1, M 3 0, M 3 1, mul_ne_zero hp32 hp42,
              eq_of_zero_border hBorder (by simp) hp21 hp22 hp23 rfl rfl hp33 rfl rfl hp43⟩
      · have hp32 : M 2 1 = 0 := (mul_eq_zero.mp hq4).resolve_right hp43
        have hp23 : M 1 2 = 0 := (mul_eq_zero.mp hq5).resolve_right hp42
        by_cases hp31 : M 2 0 = 0
        · -- Branch 8: p33 = 0, p42 ≠ 0, p43 ≠ 0, p31 = 0
          have hp21 : M 1 0 = 0 := by
            rw [hp31, zero_mul, add_zero] at hq6
            exact (mul_eq_zero.mp hq6).resolve_right hp42
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨M 3 0, M 3 1, M 3 2, hp42, hp43,
              eq_of_zero_border hBorder (by simp) hp21 hp22 hp23 hp31 hp32 hp33 rfl rfl rfl⟩
        · -- Branch 7: p33 = 0, p42 ≠ 0, p43 ≠ 0, p31 ≠ 0
          have hp21 : M 1 0 = -(M 2 0 * M 3 2) / M 3 1 :=
            eq_div_of_mul_eq hp42 (by linarith)
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
            ⟨M 2 0, M 3 0, M 3 1, M 3 2, hp31, hp42, hp43,
              eq_of_zero_border hBorder (by simp) hp21 hp22 hp23 rfl hp32 hp33 rfl rfl rfl⟩
  · -- Non-vanishing odd-diagonal case: p33 = M 2 2 ≠ 0
    have hprod : M 1 2 * M 2 1 ≠ 0 := by
      rw [hq1]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hp33)
    have hp23 : M 1 2 ≠ 0 := left_ne_zero_of_mul hprod
    have hp32 : M 2 1 ≠ 0 := right_ne_zero_of_mul hprod
    by_cases hp43 : M 3 2 = 0
    · -- Branch 10: p33 ≠ 0, p43 = 0
      have hp42 : M 3 1 = 0 := by
        rw [hp43, mul_zero, neg_zero] at hq5
        exact (mul_eq_zero.mp hq5).resolve_left hp23
      have hp21 : M 1 0 = -(M 2 0 * M 2 2) / M 2 1 :=
        eq_div_of_mul_eq hp32 hq2
      have hp12 : M 1 2 = -(M 2 2 ^ 2) / M 2 1 :=
        eq_div_of_mul_eq hp32 hq1
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨M 2 0, M 2 1, M 2 2, M 3 0, hp32, hp33,
          eq_of_zero_border hBorder (by simp) hp21 h11 hp12 rfl rfl rfl rfl hp42 hp43⟩
    · -- Branch 9: p33 ≠ 0, p43 ≠ 0
      have hp42 : M 3 1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq4
        exact mul_ne_zero hp32 hp43 hq4
      have hp21 : M 1 0 = -(M 2 0 * M 3 2) / M 3 1 :=
        eq_div_of_mul_eq hp42 (by linarith)
      have hp12 : M 1 2 = -(M 2 2 * M 3 2) / M 3 1 :=
        eq_div_of_mul_eq hp42 hq5
      have hp32_eq : M 2 1 = (M 2 2 * M 3 1) / M 3 2 :=
        eq_div_of_mul_eq hp43 hq4
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨M 2 0, M 2 2, M 3 0, M 3 1, M 3 2, hp33, hp42, hp43,
          eq_of_zero_border hBorder (by simp) hp21 h11 hp12 rfl hp32_eq rfl rfl rfl rfl⟩

/-- A `4 × 4` real matrix `M` satisfies the `55`-equation polynomial system
`IsWeightZeroSystem M` if and only if `M` belongs to one of the `10` matrix families in
`IsWeightZeroClassifiedMatrix M`. -/
theorem isWeightZeroSystem_iff_classified (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightZeroSystem M ↔ IsWeightZeroClassifiedMatrix M :=
  ⟨isWeightZeroClassifiedMatrix_of_system, isWeightZeroSystem_of_classified⟩

/-- Complete classification of weight-`0` Rota–Baxter operators on the four-dimensional Grassmann
algebra `ExteriorAlgebra ℝ (Fin 2 → ℝ)`: an `ℝ`-linear endomorphism `P` is a Rota–Baxter operator
of weight `0` if and only if its matrix with respect to `finTwoBasis ℝ` satisfies
`IsWeightZeroClassifiedMatrix`. -/
theorem isRotaBaxterOperator_zero_finTwo_iff_classified
    (P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    IsRotaBaxterOperator (0 : ℝ) P ↔
      IsWeightZeroClassifiedMatrix (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P) :=
  (isRotaBaxterOperator_zero_finTwo_real_iff_isWeightZeroSystem P).trans
    (isWeightZeroSystem_iff_classified _)

/-- A `4 × 4` real matrix `M` defines a weight-`0` Rota–Baxter operator
`Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) M` on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` if and only if
`M` satisfies `IsWeightZeroClassifiedMatrix M`. -/
theorem isRotaBaxterOperator_zero_toLin_finTwo_iff_classified (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsRotaBaxterOperator (0 : ℝ) (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) M) ↔
      IsWeightZeroClassifiedMatrix M :=
  (isRotaBaxterOperator_zero_toLin_finTwo_iff_isWeightZeroSystem M).trans
    (isWeightZeroSystem_iff_classified M)

end ClassificationTheorem

section ConcreteWitness

/-- Concrete non-degenerate weight-`0` Rota–Baxter operator on `ExteriorAlgebra ℝ (Fin 2 → ℝ)`
associated to `weightZeroBranch9 1 1 1 1 1` with respect to `finTwoBasis ℝ`. -/
noncomputable def weightZeroBranch9Witness :
    ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (weightZeroBranch9 1 1 1 1 1)

lemma weightZeroBranch9Witness_def :
    weightZeroBranch9Witness =
      Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (weightZeroBranch9 1 1 1 1 1) :=
  rfl

@[simp, grind =]
lemma toMatrix_weightZeroBranch9Witness :
    LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) weightZeroBranch9Witness =
      weightZeroBranch9 1 1 1 1 1 :=
  LinearMap.toMatrix_toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (weightZeroBranch9 1 1 1 1 1)

/-- `weightZeroBranch9Witness` is a nonzero `ℝ`-linear endomorphism of
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem weightZeroBranch9Witness_ne_zero : weightZeroBranch9Witness ≠ 0 := by
  intro h
  have hMat :
      LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) weightZeroBranch9Witness 2 2 =
        LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ)
          (0 : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)) 2 2 := by
    rw [h]
  simp at hMat

/-- `weightZeroBranch9Witness` is a Rota–Baxter operator of weight `0` on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem isRotaBaxterOperator_zero_weightZeroBranch9Witness :
    IsRotaBaxterOperator (0 : ℝ) weightZeroBranch9Witness := by
  rw [isRotaBaxterOperator_zero_finTwo_iff_classified, toMatrix_weightZeroBranch9Witness,
    isWeightZeroClassifiedMatrix_iff]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨1, 1, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, rfl⟩

end ConcreteWitness

end ExteriorAlgebra

end Papers.«arxiv_2609_07377»
