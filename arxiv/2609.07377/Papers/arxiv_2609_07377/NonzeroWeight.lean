module

public import Papers.arxiv_2609_07377.MatrixSystem

/-!
# Nonzero-Weight Rota–Baxter Operators on the Grassmann Algebra (`arXiv:2609.07377v2`)

This module formalizes Section 5 (*Rota-Baxter Operators with non-zero weight $\lambda$ on
$\bigwedge(\mathbb{R}^2)$*) together with the splitting-operator property from Section 1
(*Introduction*) of Kamran Shakoor and Noor-ul-Ain,
*The Classification of the Rota-Baxter Operators on Four-dimensional Grassmann Algebra*
(`arXiv:2609.07377v2`, `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`).

Working on Mathlib's exterior algebra `ExteriorAlgebra R (Fin 2 → R)` equipped with its standard
four-element basis `ExteriorAlgebra.finTwoBasis R`, we establish:

1. The explicit `55`-equation polynomial coordinate system `ExteriorAlgebra.IsWeightedSystem`
   corresponding to `(d1)`–`(d55)` and its equivalence with
   `ExteriorAlgebra.IsFinTwoMatrixEquations` and `IsRotaBaxterOperator` over any commutative ring
   `R`.
2. For nonzero real weight `lam ≠ 0`, the exact reduction
   `ExteriorAlgebra.isWeightedSystem_ne_zero_iff_reduced`, the quadratic splitting identities
   `M ^ 2 + lam • M = 0` and `P ∘ₗ P + lam • P = 0`, and the resulting idempotent projection and
   complementary subalgebra decomposition `ExteriorAlgebra ℝ (Fin 2 → ℝ) = range P ⊕ ker P`.
3. The complete `20`-branch classification `ExteriorAlgebra.IsNonzeroWeightClassifiedMatrix` of
   weight-`lam` Rota–Baxter operators on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` for `lam ≠ 0`
   (characterizing the exact same matrix set as the `8`-branch form in `v2`), together with a
   concrete non-degenerate witness `ExteriorAlgebra.nonzeroWeightBranch36Witness`
   (historical `v1` counterexamples are proved in
   `Papers.arxiv_2609_07377.NonzeroWeightCounterexamples`).

## Main declarations

- `ExteriorAlgebra.IsWeightedSystem`: explicit `55`-equation scalar polynomial system `(d1)`–`(d55)`
  on `4 × 4` matrices over any commutative ring `R`.
- `ExteriorAlgebra.isFinTwoMatrixEquations_iff_isWeightedSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_isWeightedSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_toLin_finTwo_iff_isWeightedSystem`: equivalence of
  `(d1)`–`(d55)` with Section 3's matrix system and `IsRotaBaxterOperator`.
- `ExteriorAlgebra.isWeightedSystem_ne_zero_iff_reduced`: simplified block-lower-triangular
  characterization of `IsWeightedSystem lam M` for `lam ≠ 0`.
- `ExteriorAlgebra.sq_add_smul_eq_zero_of_isWeightedSystem_ne_zero`,
  `ExteriorAlgebra.comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.neg_inv_smul_comp_self_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.isCompl_range_ker_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.mul_mem_range_and_ker_of_isRotaBaxterOperator_ne_zero`: quadratic splitting law
  and projection decomposition onto complementary subalgebras for `lam ≠ 0`.
- `ExteriorAlgebra.nonzeroWeightBranch1`, `ExteriorAlgebra.nonzeroWeightBranch2`,
  `ExteriorAlgebra.nonzeroWeightBranch14`, `ExteriorAlgebra.nonzeroWeightBranch15`,
  `ExteriorAlgebra.nonzeroWeightBranch16`, `ExteriorAlgebra.nonzeroWeightBranch17`,
  `ExteriorAlgebra.nonzeroWeightBranch19`, `ExteriorAlgebra.nonzeroWeightBranch22`,
  `ExteriorAlgebra.nonzeroWeightBranch23`, `ExteriorAlgebra.nonzeroWeightBranch24`,
  `ExteriorAlgebra.nonzeroWeightBranch25`, `ExteriorAlgebra.nonzeroWeightBranch26`,
  `ExteriorAlgebra.nonzeroWeightBranch27`, `ExteriorAlgebra.nonzeroWeightBranch28`,
  `ExteriorAlgebra.nonzeroWeightBranch29`, `ExteriorAlgebra.nonzeroWeightBranch30`,
  `ExteriorAlgebra.nonzeroWeightBranch32`, `ExteriorAlgebra.nonzeroWeightBranch33`,
  `ExteriorAlgebra.nonzeroWeightBranch36`, `ExteriorAlgebra.nonzeroWeightBranch37`: `Matrix.of`
  constructors for the `20` nonzero-weight matrix families.
- `ExteriorAlgebra.IsNonzeroWeightClassifiedMatrix`,
  `ExteriorAlgebra.isWeightedSystem_ne_zero_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_ne_zero_finTwo_iff_classified`: complete `20`-branch
  classification of Rota–Baxter operators of nonzero weight `lam ≠ 0` on
  `ExteriorAlgebra ℝ (Fin 2 → ℝ)`.
- `ExteriorAlgebra.nonzeroWeightBranch36Witness`,
  `ExteriorAlgebra.nonzeroWeightBranch36Witness_ne_zero`,
  `ExteriorAlgebra.isRotaBaxterOperator_one_nonzeroWeightBranch36Witness`: concrete non-degenerate
  branch-`36` operator witness of weight `1`.

## Source correspondence

- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 1:
  `ExteriorAlgebra.sq_add_smul_eq_zero_of_isWeightedSystem_ne_zero`,
  `ExteriorAlgebra.comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.neg_inv_smul_comp_self_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.isCompl_range_ker_of_isRotaBaxterOperator_ne_zero`,
  `ExteriorAlgebra.mul_mem_range_and_ker_of_isRotaBaxterOperator_ne_zero`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 5,
  equations `(d1)`–`(d55)`:
  `ExteriorAlgebra.IsWeightedSystem`, `ExteriorAlgebra.isWeightedSystem_def`,
  `ExteriorAlgebra.isWeightedSystem_iff`,
  `ExteriorAlgebra.isFinTwoMatrixEquations_iff_isWeightedSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_finTwo_iff_isWeightedSystem`,
  `ExteriorAlgebra.isRotaBaxterOperator_toLin_finTwo_iff_isWeightedSystem`,
  `ExteriorAlgebra.isWeightedSystem_ne_zero_iff_reduced`.
- `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`, Section 5,
  Theorem 5.1 (Lean's `20`-branch `IsNonzeroWeightClassifiedMatrix` characterizes the exact
  same matrix set as the `8`-branch classification in `v2`):
  `ExteriorAlgebra.nonzeroWeightBranch1`, `ExteriorAlgebra.nonzeroWeightBranch1_eq_zero`,
  `ExteriorAlgebra.nonzeroWeightBranch2`, `ExteriorAlgebra.nonzeroWeightBranch14`,
  `ExteriorAlgebra.nonzeroWeightBranch15`, `ExteriorAlgebra.nonzeroWeightBranch16`,
  `ExteriorAlgebra.nonzeroWeightBranch17`, `ExteriorAlgebra.nonzeroWeightBranch19`,
  `ExteriorAlgebra.nonzeroWeightBranch22`, `ExteriorAlgebra.nonzeroWeightBranch23`,
  `ExteriorAlgebra.nonzeroWeightBranch24`, `ExteriorAlgebra.nonzeroWeightBranch25`,
  `ExteriorAlgebra.nonzeroWeightBranch26`, `ExteriorAlgebra.nonzeroWeightBranch27`,
  `ExteriorAlgebra.nonzeroWeightBranch28`, `ExteriorAlgebra.nonzeroWeightBranch29`,
  `ExteriorAlgebra.nonzeroWeightBranch30`, `ExteriorAlgebra.nonzeroWeightBranch32`,
  `ExteriorAlgebra.nonzeroWeightBranch33`, `ExteriorAlgebra.nonzeroWeightBranch36`,
  `ExteriorAlgebra.nonzeroWeightBranch37`, `ExteriorAlgebra.IsNonzeroWeightClassifiedMatrix`,
  `ExteriorAlgebra.isNonzeroWeightClassifiedMatrix_def`,
  `ExteriorAlgebra.isNonzeroWeightClassifiedMatrix_iff`,
  `ExteriorAlgebra.isWeightedSystem_ne_zero_iff_classified`,
  `ExteriorAlgebra.isRotaBaxterOperator_ne_zero_finTwo_iff_classified`,
  `ExteriorAlgebra.nonzeroWeightBranch36Witness`,
  `ExteriorAlgebra.nonzeroWeightBranch36Witness_ne_zero`,
  `ExteriorAlgebra.isRotaBaxterOperator_one_nonzeroWeightBranch36Witness`.

## Historical note on `arXiv:2609.07377v1`

In `arXiv:2609.07377v2`, Theorem 5.1 replaces the `39` unconditioned `Reduce` branches of `v1`
with `8` clean valid branches. Lean's `20`-branch `IsNonzeroWeightClassifiedMatrix` partitions
the exact same solution set, while `Papers/arxiv_2609_07377/NonzeroWeightCounterexamples.lean`
records counterexamples to the historical `v1` branches; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.«arxiv_2609_07377»

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra
open scoped _root_.Matrix

section WeightedPolynomialSystem

/-- The `55`-equation scalar polynomial system `(d1)`–`(d55)` on a `4 × 4` matrix `M` over `R`
(with `p_{r+1, c+1} = M r c`) characterizing Rota–Baxter operators of weight `w` on
`ExteriorAlgebra R (Fin 2 → R)` with respect to `finTwoBasis R`. -/
def IsWeightedSystem {R : Type*} [CommRing R] (w : R) (M : Matrix (Fin 4) (Fin 4) R) : Prop :=
  M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 + w * M 0 0 = 0 ∧
  2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 + w * M 1 0 = 0 ∧
  2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 + w * M 2 0 = 0 ∧
  2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 + w * M 3 0 = 0 ∧
  M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 +
    w * M 0 1 = 0 ∧
  M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
  M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
  -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
    M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
  M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 +
    w * M 0 2 = 0 ∧
  M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
  M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
  -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
    M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
  M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
  M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
  M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
  -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
  M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 +
    w * M 0 1 = 0 ∧
  M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
  M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
  M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
    M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
  M 0 1 ^ 2 = 0 ∧
  M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
  M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
  M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
  -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
  M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
  M 2 3 ^ 2 = 0 ∧
  M 1 3 * M 2 3 = 0 ∧
  -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
  M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 +
    w * M 0 2 = 0 ∧
  -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
  -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
  M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
    M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
  -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
  M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
  M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
  -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
  M 0 2 ^ 2 = 0 ∧
  -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
  M 1 3 ^ 2 = 0 ∧
  M 1 3 * M 2 3 = 0 ∧
  M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
  M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
  M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
  M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
  M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
  -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
  M 1 3 * M 2 3 = 0 ∧
  M 2 3 ^ 2 = 0 ∧
  -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
  M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
  M 1 3 ^ 2 = 0 ∧
  M 1 3 * M 2 3 = 0 ∧
  M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
  M 0 3 ^ 2 = 0

section OverCommRing

variable {R : Type*} [CommRing R]

lemma isWeightedSystem_def (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsWeightedSystem w M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 + w * M 0 0 = 0 ∧
      2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 + w * M 1 0 = 0 ∧
      2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 + w * M 2 0 = 0 ∧
      2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 + w * M 3 0 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 1 ^ 2 = 0 ∧
      M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 2 ^ 2 = 0 ∧
      -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 3 ^ 2 = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isWeightedSystem_iff (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsWeightedSystem w M ↔
      M 0 0 ^ 2 + 2 * M 0 1 * M 1 0 + 2 * M 0 2 * M 2 0 + 2 * M 0 3 * M 3 0 + w * M 0 0 = 0 ∧
      2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + 2 * M 1 3 * M 3 0 + w * M 1 0 = 0 ∧
      2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + 2 * M 2 3 * M 3 0 + w * M 2 0 = 0 ∧
      2 * M 1 0 * M 3 1 + 2 * M 2 0 * M 3 2 + 2 * M 3 0 * M 3 3 + w * M 3 0 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 - M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 - M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      -M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 + M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      -M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      -M 1 0 * M 2 3 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      M 0 0 * M 0 1 + M 0 1 * M 1 1 + M 0 2 * M 2 1 + M 0 3 * M 2 0 + M 0 3 * M 3 1 +
        w * M 0 1 = 0 ∧
      M 1 1 ^ 2 + M 1 2 * M 2 1 + M 1 3 * M 2 0 + M 1 3 * M 3 1 + w * M 1 1 = 0 ∧
      M 1 1 * M 2 1 + M 2 0 * M 2 3 + M 2 1 * M 2 2 + M 2 3 * M 3 1 + w * M 2 1 = 0 ∧
      M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 + M 2 1 * M 3 2 +
        M 3 1 * M 3 3 + w * M 3 1 = 0 ∧
      M 0 1 ^ 2 = 0 ∧
      M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 2 + M 0 1 * M 1 2 + M 0 2 * M 2 2 - M 0 3 * M 1 0 + M 0 3 * M 3 2 +
        w * M 0 2 = 0 ∧
      -M 1 0 * M 1 3 + M 1 1 * M 1 2 + M 1 2 * M 2 2 + M 1 3 * M 3 2 + w * M 1 2 = 0 ∧
      -M 1 0 * M 2 3 + M 1 2 * M 2 1 + M 2 2 ^ 2 + M 2 3 * M 3 2 + w * M 2 2 = 0 ∧
      M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 + M 2 2 * M 3 2 +
        M 3 2 * M 3 3 + w * M 3 2 = 0 ∧
      -M 0 1 * M 0 2 + M 0 3 * M 1 1 + M 0 3 * M 2 2 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 3 * M 2 2 + w * M 1 3 = 0 ∧
      M 1 1 * M 2 3 + M 2 2 * M 2 3 + w * M 2 3 = 0 ∧
      -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + w * M 3 3 = 0 ∧
      M 0 2 ^ 2 = 0 ∧
      -M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 0 * M 0 3 + M 0 1 * M 1 3 + M 0 2 * M 2 3 + M 0 3 * M 3 3 + w * M 0 3 = 0 ∧
      M 1 1 * M 1 3 + M 1 2 * M 2 3 + M 1 3 * M 3 3 + w * M 1 3 = 0 ∧
      M 1 3 * M 2 1 + M 2 2 * M 2 3 + M 2 3 * M 3 3 + w * M 2 3 = 0 ∧
      M 1 0 * M 2 3 - M 1 3 * M 2 0 + M 1 3 * M 3 1 + M 2 3 * M 3 2 + M 3 3 ^ 2 + w * M 3 3 = 0 ∧
      -M 0 1 * M 0 3 + M 0 3 * M 2 3 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 2 3 ^ 2 = 0 ∧
      -M 1 1 * M 2 3 + M 1 3 * M 2 1 + M 2 3 * M 3 3 = 0 ∧
      M 0 2 * M 0 3 + M 0 3 * M 1 3 = 0 ∧
      M 1 3 ^ 2 = 0 ∧
      M 1 3 * M 2 3 = 0 ∧
      M 1 2 * M 2 3 - M 1 3 * M 2 2 + M 1 3 * M 3 3 = 0 ∧
      M 0 3 ^ 2 = 0 :=
  Iff.rfl

/-- Over any commutative ring `R`, the four `4 × 4` matrix equations `IsFinTwoMatrixEquations w M`
are equivalent to the `55`-equation polynomial system `IsWeightedSystem w M`. -/
theorem isFinTwoMatrixEquations_iff_isWeightedSystem (w : R) (M : Matrix (Fin 4) (Fin 4) R) :
    IsFinTwoMatrixEquations w M ↔ IsWeightedSystem w M :=
  (isFinTwoMatrixEquations_iff_coord w M).trans (isWeightedSystem_iff w M).symm

/-- Over any commutative ring `R`, an `R`-linear endomorphism `P` of
`ExteriorAlgebra R (Fin 2 → R)` is a Rota–Baxter operator of weight `w` if and only if its matrix
with respect to `finTwoBasis R` satisfies `IsWeightedSystem w`. -/
theorem isRotaBaxterOperator_finTwo_iff_isWeightedSystem (w : R)
    (P : ExteriorAlgebra R (Fin 2 → R) →ₗ[R] ExteriorAlgebra R (Fin 2 → R)) :
    IsRotaBaxterOperator w P ↔
      IsWeightedSystem w (LinearMap.toMatrix (finTwoBasis R) (finTwoBasis R) P) :=
  (isRotaBaxterOperator_finTwo_iff_matrixEquations w P).trans
    (isFinTwoMatrixEquations_iff_isWeightedSystem w _)

/-- Over any commutative ring `R`, `Matrix.toLin (finTwoBasis R) (finTwoBasis R) M` is a
Rota–Baxter operator of weight `w` on `ExteriorAlgebra R (Fin 2 → R)` if and only if `M` satisfies
`IsWeightedSystem w M`. -/
theorem isRotaBaxterOperator_toLin_finTwo_iff_isWeightedSystem (w : R)
    (M : Matrix (Fin 4) (Fin 4) R) :
    IsRotaBaxterOperator w (Matrix.toLin (finTwoBasis R) (finTwoBasis R) M) ↔
      IsWeightedSystem w M :=
  (isRotaBaxterOperator_toLin_finTwo_iff_matrixEquations w M).trans
    (isFinTwoMatrixEquations_iff_isWeightedSystem w M)

end OverCommRing

end WeightedPolynomialSystem

section ReducedSystemAndSplitting

private lemma eq_zero_or_eq_neg_of_sq_add_mul_eq_zero {x lam : ℝ}
    (h : x ^ 2 + lam * x = 0) : x = 0 ∨ x = -lam := by
  have hfac : x * (x + lam) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.mp hfac with hx | hx
  · exact Or.inl hx
  · exact Or.inr (eq_neg_of_add_eq_zero_left hx)

private lemma sq_add_mul_eq_zero_of_eq_zero_or_eq_neg {x lam : ℝ}
    (h : x = 0 ∨ x = -lam) : x ^ 2 + lam * x = 0 := by
  rcases h with rfl | rfl <;> ring

private lemma two_mul_diag_diff_add_ne_zero {lam m11 m12 m21 m22 m33 : ℝ}
    (hlam : lam ≠ 0)
    (h33 : m33 = 0 ∨ m33 = -lam)
    (h11 : m11 * (m11 + lam) + m12 * m21 = 0)
    (h21 : m21 * (m11 + m22 + lam) = 0)
    (h12 : m12 * (m11 + m22 + lam) = 0)
    (h22 : m22 * (m22 + lam) + m12 * m21 = 0)
    (hd25 : -m11 * m22 + m12 * m21 + m33 * (m11 + m22 + lam) = 0) :
    2 * (m11 + m22 - m33) + lam ≠ 0 := by
  by_cases hsum : m11 + m22 + lam = 0
  · have h12_sum : m11 + m22 = -lam := eq_neg_of_add_eq_zero_left hsum
    rcases h33 with rfl | rfl
    · have hval : 2 * (m11 + m22 - 0) + lam = -lam := by rw [h12_sum]; ring
      rw [hval]
      exact neg_ne_zero.mpr hlam
    · have hval : 2 * (m11 + m22 - -lam) + lam = lam := by rw [h12_sum]; ring
      rw [hval]
      exact hlam
  · have hm21 : m21 = 0 := (mul_eq_zero.mp h21).resolve_right hsum
    have hm12 : m12 = 0 := (mul_eq_zero.mp h12).resolve_right hsum
    have hm11 : m11 = 0 ∨ m11 = -lam := by
      apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero
      rw [hm12, zero_mul, add_zero] at h11
      rw [← h11]; ring
    have hm22 : m22 = 0 ∨ m22 = -lam := by
      apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero
      rw [hm12, zero_mul, add_zero] at h22
      rw [← h22]; ring
    rcases hm11 with rfl | rfl <;> rcases hm22 with rfl | rfl
    · rw [hm12, zero_mul] at hd25
      have hm33_mul : m33 * lam = 0 := by simpa using hd25
      have hm33 : m33 = 0 := (mul_eq_zero.mp hm33_mul).resolve_right hlam
      subst hm33
      simpa using hlam
    · exact absurd (by ring : (0 : ℝ) + -lam + lam = 0) hsum
    · exact absurd (by ring : -lam + 0 + lam = 0) hsum
    · rw [hm12, zero_mul] at hd25
      have hm33_mul : -lam * (m33 + lam) = 0 := by rw [← hd25]; ring
      have hm33_add : m33 + lam = 0 :=
        (mul_eq_zero.mp hm33_mul).resolve_left (neg_ne_zero.mpr hlam)
      have hm33 : m33 = -lam := eq_neg_of_add_eq_zero_left hm33_add
      rw [hm33]
      have hval : 2 * (-lam + -lam - -lam) + lam = -lam := by ring
      rw [hval]
      exact neg_ne_zero.mpr hlam

/-- For nonzero real weight `lam ≠ 0`, a `4 × 4` real matrix `M` satisfies the `55`-equation
system `IsWeightedSystem lam M` if and only if its five super-diagonal entries and three
sub-diagonal column-`0` entries vanish, `M 0 0` and `M 3 3` lie in `{0, -lam}`, and the middle
`2 × 2` block and bottom row satisfy the seven reduced polynomial relations. -/
theorem isWeightedSystem_ne_zero_iff_reduced {lam : ℝ} (hlam : lam ≠ 0)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightedSystem lam M ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 ∧
        M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧
        (M 0 0 = 0 ∨ M 0 0 = -lam) ∧ (M 3 3 = 0 ∨ M 3 3 = -lam) ∧
        M 1 1 * (M 1 1 + lam) + M 1 2 * M 2 1 = 0 ∧
        M 2 1 * (M 1 1 + M 2 2 + lam) = 0 ∧
        M 1 2 * (M 1 1 + M 2 2 + lam) = 0 ∧
        M 2 2 * (M 2 2 + lam) + M 1 2 * M 2 1 = 0 ∧
        -M 1 1 * M 2 2 + M 1 2 * M 2 1 + M 3 3 * (M 1 1 + M 2 2 + lam) = 0 ∧
        M 3 1 * (M 1 1 + M 3 3 + lam) + M 2 1 * M 3 2 = 0 ∧
        M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + lam) = 0 := by
  rw [isWeightedSystem_iff]
  constructor
  · rintro ⟨hd1, hd2, hd3, hd4, -, hd6, hd7, hd8, -, hd10, hd11, hd12, -, -, -, hd16, -, -, -,
        hd20, hd21, -, -, -, hd25, -, hd27, -, -, -, -, -, hd33, -, -, -, -, hd38, -, hd40, -, -,
        -, -, -, -, -, -, -, -, -, -, -, -, hd55⟩
    have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp hd21
    have h02 : M 0 2 = 0 := sq_eq_zero_iff.mp hd38
    have h03 : M 0 3 = 0 := sq_eq_zero_iff.mp hd55
    have h13 : M 1 3 = 0 := sq_eq_zero_iff.mp hd40
    have h23 : M 2 3 = 0 := sq_eq_zero_iff.mp hd27
    simp only [h01, h02, h03, h13, h23, mul_zero, zero_mul, add_zero, sub_zero,
      zero_add] at hd1 hd2 hd3 hd4 hd6 hd7 hd8 hd10 hd11 hd12 hd16 hd20 hd33
    have h00 : M 0 0 = 0 ∨ M 0 0 = -lam := eq_zero_or_eq_neg_of_sq_add_mul_eq_zero hd1
    have h33 : M 3 3 = 0 ∨ M 3 3 = -lam := eq_zero_or_eq_neg_of_sq_add_mul_eq_zero hd16
    have h11 : M 1 1 * (M 1 1 + lam) + M 1 2 * M 2 1 = 0 := by rw [← hd6]; ring
    have h21 : M 2 1 * (M 1 1 + M 2 2 + lam) = 0 := by rw [← hd7]; ring
    have h12 : M 1 2 * (M 1 1 + M 2 2 + lam) = 0 := by rw [← hd10]; ring
    have h22 : M 2 2 * (M 2 2 + lam) + M 1 2 * M 2 1 = 0 := by rw [← hd11]; ring
    have hd25' : -M 1 1 * M 2 2 + M 1 2 * M 2 1 + M 3 3 * (M 1 1 + M 2 2 + lam) = 0 := by
      rw [← hd25]; ring
    have hfac_ne : 2 * (M 1 1 + M 2 2 - M 3 3) + lam ≠ 0 :=
      two_mul_diag_diff_add_ne_zero hlam h33 h11 h21 h12 h22 hd25'
    have h10_mul : M 1 0 * (2 * (M 1 1 + M 2 2 - M 3 3) + lam) = 0 := by
      calc
        M 1 0 * (2 * (M 1 1 + M 2 2 - M 3 3) + lam)
          = (2 * M 1 0 * M 1 1 + 2 * M 1 2 * M 2 0 + lam * M 1 0) -
              (-M 1 0 * M 2 2 + M 1 0 * M 3 3 + M 1 2 * M 2 0 + M 1 2 * M 3 1 +
                M 2 2 * M 3 2 + M 3 2 * M 3 3 + lam * M 3 2) +
              (M 1 0 * M 2 2 - M 1 0 * M 3 3 - M 1 2 * M 2 0 + M 1 2 * M 3 1 +
                M 2 2 * M 3 2 + M 3 2 * M 3 3 + lam * M 3 2) := by ring
        _ = 0 := by rw [hd2, hd12, hd33]; ring
    have h20_mul : M 2 0 * (2 * (M 1 1 + M 2 2 - M 3 3) + lam) = 0 := by
      calc
        M 2 0 * (2 * (M 1 1 + M 2 2 - M 3 3) + lam)
          = (2 * M 1 0 * M 2 1 + 2 * M 2 0 * M 2 2 + lam * M 2 0) -
              (M 1 0 * M 2 1 - M 1 1 * M 2 0 + M 1 1 * M 3 1 + M 2 0 * M 3 3 +
                M 2 1 * M 3 2 + M 3 1 * M 3 3 + lam * M 3 1) +
              (-M 1 0 * M 2 1 + M 1 1 * M 2 0 + M 1 1 * M 3 1 - M 2 0 * M 3 3 +
                M 2 1 * M 3 2 + M 3 1 * M 3 3 + lam * M 3 1) := by ring
        _ = 0 := by rw [hd3, hd20, hd8]; ring
    have h10 : M 1 0 = 0 := (mul_eq_zero.mp h10_mul).resolve_right hfac_ne
    have h20 : M 2 0 = 0 := (mul_eq_zero.mp h20_mul).resolve_right hfac_ne
    simp only [h10, h20, mul_zero, zero_mul, add_zero, sub_zero, zero_add, neg_zero]
      at hd4 hd8 hd12
    have h33_fac : 2 * M 3 3 + lam ≠ 0 := by
      rcases h33 with h33_0 | h33_neg
      · rw [h33_0]; simpa using hlam
      · rw [h33_neg]
        have hval : 2 * -lam + lam = -lam := by ring
        rw [hval]
        exact neg_ne_zero.mpr hlam
    have h30_mul : M 3 0 * (2 * M 3 3 + lam) = 0 := by rw [← hd4]; ring
    have h30 : M 3 0 = 0 := (mul_eq_zero.mp h30_mul).resolve_right h33_fac
    have h31 : M 3 1 * (M 1 1 + M 3 3 + lam) + M 2 1 * M 3 2 = 0 := by rw [← hd8]; ring
    have h32 : M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + lam) = 0 := by rw [← hd12]; ring
    exact ⟨h01, h02, h03, h13, h23, h10, h20, h30, h00, h33, h11, h21, h12, h22, hd25', h31, h32⟩
  · rintro ⟨h01, h02, h03, h13, h23, h10, h20, h30, h00, h33, h11, h21, h12, h22, hd25, h31, h32⟩
    have h00_sq : M 0 0 ^ 2 + lam * M 0 0 = 0 := sq_add_mul_eq_zero_of_eq_zero_or_eq_neg h00
    have h33_sq : M 3 3 ^ 2 + lam * M 3 3 = 0 := sq_add_mul_eq_zero_of_eq_zero_or_eq_neg h33
    have hd6 : M 1 1 ^ 2 + M 1 2 * M 2 1 + lam * M 1 1 = 0 := by rw [← h11]; ring
    have hd7 : M 1 1 * M 2 1 + M 2 1 * M 2 2 + lam * M 2 1 = 0 := by rw [← h21]; ring
    have hd8 : M 1 1 * M 3 1 + M 2 1 * M 3 2 + M 3 1 * M 3 3 + lam * M 3 1 = 0 := by
      rw [← h31]; ring
    have hd10 : M 1 1 * M 1 2 + M 1 2 * M 2 2 + lam * M 1 2 = 0 := by rw [← h12]; ring
    have hd11 : M 1 2 * M 2 1 + M 2 2 ^ 2 + lam * M 2 2 = 0 := by rw [← h22]; ring
    have hd12 : M 1 2 * M 3 1 + M 2 2 * M 3 2 + M 3 2 * M 3 3 + lam * M 3 2 = 0 := by
      rw [← h32]; ring
    have hd25' : -M 1 1 * M 2 2 + M 1 1 * M 3 3 + M 1 2 * M 2 1 + M 2 2 * M 3 3 + lam * M 3 3 = 0 :=
      by rw [← hd25]; ring
    simp only [h01, h02, h03, h13, h23, h10, h20, h30, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      and_true, true_and]
    exact ⟨h00_sq, hd6, hd7, hd8, hd10, hd11, hd12, h33_sq, hd6, hd7, hd8, hd25', hd10, hd11,
      hd12, hd25', h33_sq⟩

private lemma finFour_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Every `4 × 4` real matrix `M` satisfying `IsWeightedSystem lam M` with `lam ≠ 0` satisfies the
quadratic matrix identity `M ^ 2 + lam • M = 0`. -/
theorem sq_add_smul_eq_zero_of_isWeightedSystem_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsWeightedSystem lam M) :
    M ^ 2 + lam • M = 0 := by
  obtain ⟨h01, h02, h03, h13, h23, h10, h20, h30, h00, h33, h11, h21, h12, h22, -, h31, h32⟩ :=
    (isWeightedSystem_ne_zero_iff_reduced hlam M).mp hM
  have h00_sq : M 0 0 ^ 2 + lam * M 0 0 = 0 := sq_add_mul_eq_zero_of_eq_zero_or_eq_neg h00
  have h33_sq : M 3 3 ^ 2 + lam * M 3 3 = 0 := sq_add_mul_eq_zero_of_eq_zero_or_eq_neg h33
  ext r c
  rw [Matrix.add_apply, sq, Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply]
  rcases finFour_cases r with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases c with rfl | rfl | rfl | rfl <;>
    simp only [h01, h02, h03, h13, h23, h10, h20, h30, mul_zero, zero_mul, add_zero, zero_add]
  · rw [← h00_sq]; ring
  · rw [← h11]; ring
  · rw [← h12]; ring
  · rw [← h21]; ring
  · rw [← h22]; ring
  · rw [← h31]; ring
  · rw [← h32]; ring
  · rw [← h33_sq]; ring

/-- Every Rota–Baxter operator `P` of nonzero weight `lam ≠ 0` on `ExteriorAlgebra ℝ (Fin 2 → ℝ)`
satisfies the quadratic splitting identity `P ∘ₗ P + lam • P = 0`. -/
theorem comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)}
    (hP : IsRotaBaxterOperator lam P) :
    P ∘ₗ P + lam • P = 0 := by
  apply (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ)).injective
  rw [map_add, LinearMap.toMatrix_comp (finTwoBasis ℝ) (finTwoBasis ℝ) (finTwoBasis ℝ), ← sq,
    map_smul, map_zero]
  exact sq_add_smul_eq_zero_of_isWeightedSystem_ne_zero hlam
    ((isRotaBaxterOperator_finTwo_iff_isWeightedSystem lam P).mp hP)

/-- Rescaling a Rota–Baxter operator `P` of nonzero weight `lam ≠ 0` on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)` by `-lam⁻¹` produces an idempotent linear projection
`((-lam⁻¹) • P) ∘ₗ ((-lam⁻¹) • P) = (-lam⁻¹) • P`. -/
theorem neg_inv_smul_comp_self_of_isRotaBaxterOperator_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)}
    (hP : IsRotaBaxterOperator lam P) :
    ((-lam⁻¹) • P) ∘ₗ ((-lam⁻¹) • P) = (-lam⁻¹) • P := by
  have hcomp : P ∘ₗ P = -(lam • P) :=
    eq_neg_of_add_eq_zero_left (comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero hlam hP)
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hcomp, smul_neg, smul_smul, smul_neg, smul_smul]
  ext x
  simp only [LinearMap.smul_apply, ← neg_smul]
  congr 1
  field_simp [hlam]

/-- Every Rota–Baxter operator `P` of nonzero weight `lam ≠ 0` on `ExteriorAlgebra ℝ (Fin 2 → ℝ)`
decomposes the algebra as an internal direct sum `range P ⊕ ker P`. -/
theorem isCompl_range_ker_of_isRotaBaxterOperator_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)}
    (hP : IsRotaBaxterOperator lam P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  have hP2 : ∀ z, P (P z) = -(lam • P z) := fun z ↦ by
    have hz := LinearMap.congr_fun
      (comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero hlam hP) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.zero_apply] at hz
    exact eq_neg_of_add_eq_zero_left hz
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
  refine ⟨fun x hxR hxK ↦ ?_, fun x _ ↦ ?_⟩
  · rcases LinearMap.mem_range.mp hxR with ⟨z, rfl⟩
    rw [LinearMap.mem_ker] at hxK
    have h0 : -(lam • P z) = 0 := by rw [← hP2 z, hxK]
    exact (smul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left hlam
  · rw [Submodule.mem_sup]
    refine ⟨(-lam⁻¹) • P x, ⟨(-lam⁻¹) • x, by simp⟩, x - (-lam⁻¹) • P x, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, hP2 x, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ hlam, neg_smul, one_smul, sub_neg_eq_add, add_neg_cancel]

/-- For a Rota–Baxter operator `P` of nonzero weight `lam ≠ 0` on `ExteriorAlgebra ℝ (Fin 2 → ℝ)`,
both `LinearMap.range P` and `LinearMap.ker P` are closed under multiplication, realizing `P` (up
to `-lam⁻¹`) as a splitting projection onto a subalgebra along a complementary subalgebra. -/
theorem mul_mem_range_and_ker_of_isRotaBaxterOperator_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)}
    (hP : IsRotaBaxterOperator lam P) :
    (∀ {x y}, x ∈ LinearMap.range P → y ∈ LinearMap.range P → x * y ∈ LinearMap.range P) ∧
      (∀ {x y}, x ∈ LinearMap.ker P → y ∈ LinearMap.ker P → x * y ∈ LinearMap.ker P) := by
  rw [isRotaBaxterOperator_iff] at hP
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨P u * v + u * P v + lam • (u * v), (hP u v).symm⟩
  · intro x y hx hy
    rw [LinearMap.mem_ker] at hx hy ⊢
    have hxy := hP x y
    simp only [hx, hy, zero_mul, mul_zero, zero_add, map_smul] at hxy
    exact (smul_eq_zero.mp hxy.symm).resolve_left hlam

end ReducedSystemAndSplitting

section ClassificationMatrices

/-- Branch 1 (zero) `4 × 4` matrix constructor for nonzero-weight Rota–Baxter operators. -/
def nonzeroWeightBranch1 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 0

lemma nonzeroWeightBranch1_def :
    nonzeroWeightBranch1 = Matrix.of (fun _ _ : Fin 4 ↦ (0 : ℝ)) := rfl

@[simp, grind =] lemma nonzeroWeightBranch1_apply (r c : Fin 4) :
    nonzeroWeightBranch1 r c = 0 := rfl

/-- `nonzeroWeightBranch1` coincides with the zero `4 × 4` real matrix. -/
lemma nonzeroWeightBranch1_eq_zero : nonzeroWeightBranch1 = 0 := rfl

/-- Branch 2 diagonal matrix `diag (-lam, 0, 0, 0)` for nonzero-weight Rota–Baxter operators. -/
def nonzeroWeightBranch2 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦ match r.val, c.val with | 0, 0 => -lam | _, _ => 0

lemma nonzeroWeightBranch2_def (lam : ℝ) :
    nonzeroWeightBranch2 lam =
      Matrix.of fun r c ↦ match r.val, c.val with | 0, 0 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch2_apply (lam : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch2 lam r c = match r.val, c.val with | 0, 0 => -lam | _, _ => 0 := rfl

/-- Branch 14 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₂ ≠ 0`). -/
def nonzeroWeightBranch14 (lam p11 p42 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 1 => p42 | _, _ => 0

lemma nonzeroWeightBranch14_def (lam p11 p42 : ℝ) :
    nonzeroWeightBranch14 lam p11 p42 = Matrix.of fun r c ↦
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 1 => p42 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch14_apply (lam p11 p42 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch14 lam p11 p42 r c =
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 1 => p42 | _, _ => 0 := rfl

/-- Branch 15 matrix constructor (`p₁₁ ∈ {0, -λ}`). -/
def nonzeroWeightBranch15 (lam p11 p23 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | _, _ => 0

lemma nonzeroWeightBranch15_def (lam p11 p23 : ℝ) :
    nonzeroWeightBranch15 lam p11 p23 = Matrix.of fun r c ↦
      match r.val, c.val with | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch15_apply (lam p11 p23 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch15 lam p11 p23 r c =
      match r.val, c.val with | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | _, _ => 0 := rfl

/-- Branch 16 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₂ ≠ 0`). -/
def nonzeroWeightBranch16 (lam p11 p32 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | _, _ => 0

lemma nonzeroWeightBranch16_def (lam p11 p32 : ℝ) :
    nonzeroWeightBranch16 lam p11 p32 = Matrix.of fun r c ↦
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch16_apply (lam p11 p32 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch16 lam p11 p32 r c =
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | _, _ => 0 := rfl

/-- Branch 17 matrix constructor (`p₁₁ ∈ {0, -λ}`). -/
def nonzeroWeightBranch17 (lam p11 p23 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | _, _ => 0

lemma nonzeroWeightBranch17_def (lam p11 p23 : ℝ) :
    nonzeroWeightBranch17 lam p11 p23 = Matrix.of fun r c ↦
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch17_apply (lam p11 p23 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch17 lam p11 p23 r c =
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | _, _ => 0 := rfl

/-- Branch 19 matrix constructor (`p₁₁ ∈ {0, -λ}`). -/
def nonzeroWeightBranch19 (lam p11 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch19_def (lam p11 : ℝ) :
    nonzeroWeightBranch19 lam p11 = Matrix.of fun r c ↦
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch19_apply (lam p11 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch19 lam p11 r c =
      match r.val, c.val with | 0, 0 => p11 | 1, 1 => -lam | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 22 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₂ p₄₂ ≠ 0`). -/
def nonzeroWeightBranch22 (lam p11 p32 p42 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | 3, 1 => p42 | _, _ => 0

lemma nonzeroWeightBranch22_def (lam p11 p32 p42 : ℝ) :
    nonzeroWeightBranch22 lam p11 p32 p42 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | 3, 1 => p42 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch22_apply (lam p11 p32 p42 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch22 lam p11 p32 p42 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 2, 1 => p32 | 3, 1 => p42 | _, _ => 0 := rfl

/-- Branch 23 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₃ ≠ 0`). -/
def nonzeroWeightBranch23 (lam p11 p23 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | 3, 2 => p43 | _, _ => 0

lemma nonzeroWeightBranch23_def (lam p11 p23 p43 : ℝ) :
    nonzeroWeightBranch23 lam p11 p23 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | 3, 2 => p43 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch23_apply (lam p11 p23 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch23 lam p11 p23 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 2 => p23 | 2, 2 => -lam | 3, 2 => p43 | _, _ => 0 := rfl

/-- Branch 24 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₂₂ ∈ {0, -λ}`). -/
def nonzeroWeightBranch24 (lam p11 p22 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => p22 | 2, 2 => -lam | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch24_def (lam p11 p22 : ℝ) :
    nonzeroWeightBranch24 lam p11 p22 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => p22 | 2, 2 => -lam | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch24_apply (lam p11 p22 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch24 lam p11 p22 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => p22 | 2, 2 => -lam | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 25 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₃ ≠ 0`). -/
def nonzeroWeightBranch25 (lam p11 p23 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch25_def (lam p11 p23 p43 : ℝ) :
    nonzeroWeightBranch25 lam p11 p23 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch25_apply (lam p11 p23 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch25 lam p11 p23 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 26 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₂ ≠ 0`). -/
def nonzeroWeightBranch26 (lam p11 p32 p42 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 2, 1 => p32 | 2, 2 => -lam | 3, 1 => p42 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch26_def (lam p11 p32 p42 : ℝ) :
    nonzeroWeightBranch26 lam p11 p32 p42 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 2, 1 => p32 | 2, 2 => -lam | 3, 1 => p42 | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch26_apply (lam p11 p32 p42 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch26 lam p11 p32 p42 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 2, 1 => p32 | 2, 2 => -lam | 3, 1 => p42 | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 27 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₃ ∈ {0, -λ}`, `p₃₂ ≠ 0`). -/
def nonzeroWeightBranch27 (lam p11 p32 p33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch27_def (lam p11 p32 p33 : ℝ) :
    nonzeroWeightBranch27 lam p11 p32 p33 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam
      | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch27_apply (lam p11 p32 p33 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch27 lam p11 p32 p33 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam
      | _, _ => 0 := rfl

/-- Branch 28 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₃ ≠ 0`, `p₄₂ ≠ 0`,
`p₂₃ = -(λ p₄₃) / p₄₂`). -/
def nonzeroWeightBranch28 (lam p11 p23 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0

lemma nonzeroWeightBranch28_def (lam p11 p23 p42 p43 : ℝ) :
    nonzeroWeightBranch28 lam p11 p23 p42 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch28_apply (lam p11 p23 p42 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch28 lam p11 p23 p42 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam | 1, 2 => p23 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0 := rfl

/-- Branch 29 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₃ ≠ 0`, `p₃₂ ≠ 0`,
`p₂₃ = -(p₃₃ (λ + p₃₃)) / p₃₂`). -/
def nonzeroWeightBranch29 (lam p11 p23 p32 p33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => p32 | 2, 2 => p33 | _, _ => 0

lemma nonzeroWeightBranch29_def (lam p11 p23 p32 p33 : ℝ) :
    nonzeroWeightBranch29 lam p11 p23 p32 p33 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => p32 | 2, 2 => p33
      | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch29_apply (lam p11 p23 p32 p33 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch29 lam p11 p23 p32 p33 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => p32 | 2, 2 => p33
      | _, _ => 0 := rfl

/-- Branch 30 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₃ ∈ {0, -λ}`, `p₂₃ ≠ 0`). -/
def nonzeroWeightBranch30 (lam p11 p23 p33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 2 => p33 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch30_def (lam p11 p23 p33 : ℝ) :
    nonzeroWeightBranch30 lam p11 p23 p33 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 2 => p33 | 3, 3 => -lam
      | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch30_apply (lam p11 p23 p33 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch30 lam p11 p23 p33 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 2 => p33 | 3, 3 => -lam
      | _, _ => 0 := rfl

/-- Branch 32 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₂ ≠ 0`, `p₄₃ ≠ 0`). -/
noncomputable def nonzeroWeightBranch32 (lam p11 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 2 => (lam * p43) / p42 | 2, 2 => -lam | 3, 1 => p42
    | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch32_def (lam p11 p42 p43 : ℝ) :
    nonzeroWeightBranch32 lam p11 p42 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 2 => (lam * p43) / p42 | 2, 2 => -lam | 3, 1 => p42
      | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch32_apply (lam p11 p42 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch32 lam p11 p42 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 2 => (lam * p43) / p42 | 2, 2 => -lam | 3, 1 => p42
      | 3, 2 => p43 | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 33 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₃ ≠ 0`, `p₃₃ ≠ 0`, `p₄₂ ≠ 0`,
`p₂₃ = -((λ + p₃₃) p₄₃) / p₄₂`). -/
noncomputable def nonzeroWeightBranch33 (lam p11 p23 p33 p42 p43 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => (p33 * p42) / p43
    | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0

lemma nonzeroWeightBranch33_def (lam p11 p23 p33 p42 p43 : ℝ) :
    nonzeroWeightBranch33 lam p11 p23 p33 p42 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => (p33 * p42) / p43
      | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch33_apply (lam p11 p23 p33 p42 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch33 lam p11 p23 p33 p42 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => p23 | 2, 1 => (p33 * p42) / p43
      | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43 | _, _ => 0 := rfl

/-- Branch 36 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₄₃ ≠ 0`, `p₄₂ ≠ 0`,
`p₃₃(-λ) - (-λ)² ≠ 0`). -/
noncomputable def nonzeroWeightBranch36 (lam p11 p33 p42 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => -(p33 * p43) / p42
    | 2, 1 => ((lam + p33) * p42) / p43 | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43
    | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch36_def (lam p11 p33 p42 p43 : ℝ) :
    nonzeroWeightBranch36 lam p11 p33 p42 p43 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => -(p33 * p43) / p42
      | 2, 1 => ((lam + p33) * p42) / p43 | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43
      | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch36_apply (lam p11 p33 p42 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch36 lam p11 p33 p42 p43 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => -(p33 * p43) / p42
      | 2, 1 => ((lam + p33) * p42) / p43 | 2, 2 => p33 | 3, 1 => p42 | 3, 2 => p43
      | 3, 3 => -lam | _, _ => 0 := rfl

/-- Branch 37 matrix constructor (`p₁₁ ∈ {0, -λ}`, `p₃₂ ≠ 0`, `(-λ p₃₃ - p₃₃²) / p₃₂ ≠ 0`). -/
noncomputable def nonzeroWeightBranch37 (lam p11 p32 p33 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with
    | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => (-lam * p33 - p33 ^ 2) / p32
    | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam | _, _ => 0

lemma nonzeroWeightBranch37_def (lam p11 p32 p33 : ℝ) :
    nonzeroWeightBranch37 lam p11 p32 p33 = Matrix.of fun r c ↦
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => (-lam * p33 - p33 ^ 2) / p32
      | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam | _, _ => 0 := rfl

@[simp, grind =] lemma nonzeroWeightBranch37_apply (lam p11 p32 p33 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch37 lam p11 p32 p33 r c =
      match r.val, c.val with
      | 0, 0 => p11 | 1, 1 => -lam - p33 | 1, 2 => (-lam * p33 - p33 ^ 2) / p32
      | 2, 1 => p32 | 2, 2 => p33 | 3, 3 => -lam | _, _ => 0 := rfl

/-- Sharp `20`-branch classification predicate for `4 × 4` real matrices representing Rota–Baxter
operators of nonzero weight `lam ≠ 0` on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` with respect to
`finTwoBasis ℝ`. -/
def IsNonzeroWeightClassifiedMatrix (lam : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  M = 0 ∨
  M = nonzeroWeightBranch2 lam ∨
  (∃ p11 p42, (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch14 lam p11 p42) ∨
  (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch15 lam p11 p23) ∨
  (∃ p11 p32, (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ M = nonzeroWeightBranch16 lam p11 p32) ∨
  (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch17 lam p11 p23) ∨
  (∃ p11, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch19 lam p11) ∨
  (∃ p11 p32 p42,
    (p11 = 0 ∨ p11 = -lam) ∧ p32 * p42 ≠ 0 ∧ M = nonzeroWeightBranch22 lam p11 p32 p42) ∨
  (∃ p11 p23 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch23 lam p11 p23 p43) ∨
  (∃ p11 p22,
    (p11 = 0 ∨ p11 = -lam) ∧ (p22 = 0 ∨ p22 = -lam) ∧
      M = nonzeroWeightBranch24 lam p11 p22) ∨
  (∃ p11 p23 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch25 lam p11 p23 p43) ∨
  (∃ p11 p32 p42,
    (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch26 lam p11 p32 p42) ∨
  (∃ p11 p32 p33,
    (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p32 ≠ 0 ∧
      M = nonzeroWeightBranch27 lam p11 p32 p33) ∨
  (∃ p11 p23 p42 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p23 = -(lam * p43) / p42 ∧
      M = nonzeroWeightBranch28 lam p11 p23 p42 p43) ∨
  (∃ p11 p23 p32 p33,
    (p11 = 0 ∨ p11 = -lam) ∧ p33 ≠ 0 ∧ p32 ≠ 0 ∧ p23 = -(p33 * (lam + p33)) / p32 ∧
      M = nonzeroWeightBranch29 lam p11 p23 p32 p33) ∨
  (∃ p11 p23 p33,
    (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p23 ≠ 0 ∧
      M = nonzeroWeightBranch30 lam p11 p23 p33) ∨
  (∃ p11 p42 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch32 lam p11 p42 p43) ∨
  (∃ p11 p23 p33 p42 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p33 ≠ 0 ∧ p42 ≠ 0 ∧
      p23 = -((lam + p33) * p43) / p42 ∧
      M = nonzeroWeightBranch33 lam p11 p23 p33 p42 p43) ∨
  (∃ p11 p33 p42 p43,
    (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p33 * (-lam) - (-lam) ^ 2 ≠ 0 ∧
      M = nonzeroWeightBranch36 lam p11 p33 p42 p43) ∨
  (∃ p11 p32 p33,
    (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ (-lam * p33 - p33 ^ 2) / p32 ≠ 0 ∧
      M = nonzeroWeightBranch37 lam p11 p32 p33)

lemma isNonzeroWeightClassifiedMatrix_def (lam : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsNonzeroWeightClassifiedMatrix lam M ↔
      M = 0 ∨
      M = nonzeroWeightBranch2 lam ∨
      (∃ p11 p42, (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch14 lam p11 p42) ∨
      (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch15 lam p11 p23) ∨
      (∃ p11 p32, (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ M = nonzeroWeightBranch16 lam p11 p32) ∨
      (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch17 lam p11 p23) ∨
      (∃ p11, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch19 lam p11) ∨
      (∃ p11 p32 p42,
        (p11 = 0 ∨ p11 = -lam) ∧ p32 * p42 ≠ 0 ∧ M = nonzeroWeightBranch22 lam p11 p32 p42) ∨
      (∃ p11 p23 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch23 lam p11 p23 p43) ∨
      (∃ p11 p22,
        (p11 = 0 ∨ p11 = -lam) ∧ (p22 = 0 ∨ p22 = -lam) ∧
          M = nonzeroWeightBranch24 lam p11 p22) ∨
      (∃ p11 p23 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch25 lam p11 p23 p43) ∨
      (∃ p11 p32 p42,
        (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch26 lam p11 p32 p42) ∨
      (∃ p11 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p32 ≠ 0 ∧
          M = nonzeroWeightBranch27 lam p11 p32 p33) ∨
      (∃ p11 p23 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p23 = -(lam * p43) / p42 ∧
          M = nonzeroWeightBranch28 lam p11 p23 p42 p43) ∨
      (∃ p11 p23 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ p33 ≠ 0 ∧ p32 ≠ 0 ∧ p23 = -(p33 * (lam + p33)) / p32 ∧
          M = nonzeroWeightBranch29 lam p11 p23 p32 p33) ∨
      (∃ p11 p23 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p23 ≠ 0 ∧
          M = nonzeroWeightBranch30 lam p11 p23 p33) ∨
      (∃ p11 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = nonzeroWeightBranch32 lam p11 p42 p43) ∨
      (∃ p11 p23 p33 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p33 ≠ 0 ∧ p42 ≠ 0 ∧
          p23 = -((lam + p33) * p43) / p42 ∧
          M = nonzeroWeightBranch33 lam p11 p23 p33 p42 p43) ∨
      (∃ p11 p33 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p33 * (-lam) - (-lam) ^ 2 ≠ 0 ∧
          M = nonzeroWeightBranch36 lam p11 p33 p42 p43) ∨
      (∃ p11 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ (-lam * p33 - p33 ^ 2) / p32 ≠ 0 ∧
          M = nonzeroWeightBranch37 lam p11 p32 p33) :=
  Iff.rfl

@[simp, grind =]
lemma isNonzeroWeightClassifiedMatrix_iff (lam : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsNonzeroWeightClassifiedMatrix lam M ↔
      M = 0 ∨
      M = nonzeroWeightBranch2 lam ∨
      (∃ p11 p42, (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch14 lam p11 p42) ∨
      (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch15 lam p11 p23) ∨
      (∃ p11 p32, (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ M = nonzeroWeightBranch16 lam p11 p32) ∨
      (∃ p11 p23, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch17 lam p11 p23) ∨
      (∃ p11, (p11 = 0 ∨ p11 = -lam) ∧ M = nonzeroWeightBranch19 lam p11) ∨
      (∃ p11 p32 p42,
        (p11 = 0 ∨ p11 = -lam) ∧ p32 * p42 ≠ 0 ∧ M = nonzeroWeightBranch22 lam p11 p32 p42) ∨
      (∃ p11 p23 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch23 lam p11 p23 p43) ∨
      (∃ p11 p22,
        (p11 = 0 ∨ p11 = -lam) ∧ (p22 = 0 ∨ p22 = -lam) ∧
          M = nonzeroWeightBranch24 lam p11 p22) ∨
      (∃ p11 p23 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ M = nonzeroWeightBranch25 lam p11 p23 p43) ∨
      (∃ p11 p32 p42,
        (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ M = nonzeroWeightBranch26 lam p11 p32 p42) ∨
      (∃ p11 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p32 ≠ 0 ∧
          M = nonzeroWeightBranch27 lam p11 p32 p33) ∨
      (∃ p11 p23 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p23 = -(lam * p43) / p42 ∧
          M = nonzeroWeightBranch28 lam p11 p23 p42 p43) ∨
      (∃ p11 p23 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ p33 ≠ 0 ∧ p32 ≠ 0 ∧ p23 = -(p33 * (lam + p33)) / p32 ∧
          M = nonzeroWeightBranch29 lam p11 p23 p32 p33) ∨
      (∃ p11 p23 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ (p33 = 0 ∨ p33 = -lam) ∧ p23 ≠ 0 ∧
          M = nonzeroWeightBranch30 lam p11 p23 p33) ∨
      (∃ p11 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p42 ≠ 0 ∧ p43 ≠ 0 ∧
          M = nonzeroWeightBranch32 lam p11 p42 p43) ∨
      (∃ p11 p23 p33 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p33 ≠ 0 ∧ p42 ≠ 0 ∧
          p23 = -((lam + p33) * p43) / p42 ∧
          M = nonzeroWeightBranch33 lam p11 p23 p33 p42 p43) ∨
      (∃ p11 p33 p42 p43,
        (p11 = 0 ∨ p11 = -lam) ∧ p43 ≠ 0 ∧ p42 ≠ 0 ∧ p33 * (-lam) - (-lam) ^ 2 ≠ 0 ∧
          M = nonzeroWeightBranch36 lam p11 p33 p42 p43) ∨
      (∃ p11 p32 p33,
        (p11 = 0 ∨ p11 = -lam) ∧ p32 ≠ 0 ∧ (-lam * p33 - p33 ^ 2) / p32 ≠ 0 ∧
          M = nonzeroWeightBranch37 lam p11 p32 p33) :=
  Iff.rfl

end ClassificationMatrices

section ClassificationTheorem

private lemma eq_of_outer_zero {M N : Matrix (Fin 4) (Fin 4) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (n01 : N 0 1 = 0) (n02 : N 0 2 = 0) (n03 : N 0 3 = 0) (n13 : N 1 3 = 0) (n23 : N 2 3 = 0)
    (n10 : N 1 0 = 0) (n20 : N 2 0 = 0) (n30 : N 3 0 = 0)
    (h00 : M 0 0 = N 0 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2)
    (h31 : M 3 1 = N 3 1) (h32 : M 3 2 = N 3 2) (h33 : M 3 3 = N 3 3) :
    M = N := by
  ext r c
  rcases finFour_cases r with rfl | rfl | rfl | rfl <;>
    rcases finFour_cases c with rfl | rfl | rfl | rfl <;>
    first
    | exact h01.trans n01.symm
    | exact h02.trans n02.symm
    | exact h03.trans n03.symm
    | exact h13.trans n13.symm
    | exact h23.trans n23.symm
    | exact h10.trans n10.symm
    | exact h20.trans n20.symm
    | exact h30.trans n30.symm
    | assumption

private lemma classified_of_sum_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h00 : M 0 0 = 0 ∨ M 0 0 = -lam)
    (h11 : M 1 1 * (M 1 1 + lam) + M 1 2 * M 2 1 = 0)
    (h21 : M 2 1 * (M 1 1 + M 2 2 + lam) = 0)
    (h12 : M 1 2 * (M 1 1 + M 2 2 + lam) = 0)
    (h22 : M 2 2 * (M 2 2 + lam) + M 1 2 * M 2 1 = 0)
    (hd25 : -M 1 1 * M 2 2 + M 1 2 * M 2 1 + M 3 3 * (M 1 1 + M 2 2 + lam) = 0)
    (h31 : M 3 1 * (M 1 1 + M 3 3 + lam) + M 2 1 * M 3 2 = 0)
    (h32 : M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + lam) = 0)
    (hsum : M 1 1 + M 2 2 + lam ≠ 0) :
    IsNonzeroWeightClassifiedMatrix lam M := by
  have hm21 : M 2 1 = 0 := (mul_eq_zero.mp h21).resolve_right hsum
  have hm12 : M 1 2 = 0 := (mul_eq_zero.mp h12).resolve_right hsum
  rw [hm12, zero_mul, add_zero] at h11 h22 hd25
  rw [hm21, zero_mul, add_zero] at h31
  rw [hm12, zero_mul, zero_add] at h32
  have hm11 : M 1 1 = 0 ∨ M 1 1 = -lam := by
    apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero; rw [← h11]; ring
  have hm22 : M 2 2 = 0 ∨ M 2 2 = -lam := by
    apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero; rw [← h22]; ring
  rcases hm11 with hm11_0 | hm11_n <;> rcases hm22 with hm22_0 | hm22_n
  · have hm33_mul : M 3 3 * lam = 0 := by simpa [hm11_0, hm22_0] using hd25
    have hm33 : M 3 3 = 0 := (mul_eq_zero.mp hm33_mul).resolve_right hlam
    have hm31 : M 3 1 = 0 :=
      (mul_eq_zero.mp (by simpa [hm11_0, hm33] using h31)).resolve_right hlam
    have hm32 : M 3 2 = 0 :=
      (mul_eq_zero.mp (by simpa [hm22_0, hm33] using h32)).resolve_right hlam
    rcases h00 with hm00 | hm00
    · refine Or.inl (eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
        rfl rfl rfl rfl rfl rfl rfl rfl hm00 hm11_0 hm12 hm21 hm22_0 hm31 hm32 hm33)
    · refine Or.inr (Or.inl (eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
        rfl rfl rfl rfl rfl rfl rfl rfl hm00 hm11_0 hm12 hm21 hm22_0 hm31 hm32 hm33))
  · exact absurd (by rw [hm11_0, hm22_n]; ring) hsum
  · exact absurd (by rw [hm11_n, hm22_0]; ring) hsum
  · have hm33_mul : -lam * (M 3 3 + lam) = 0 := by rw [hm11_n, hm22_n] at hd25; rw [← hd25]; ring
    have hm33 : M 3 3 = -lam :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hm33_mul).resolve_left (neg_ne_zero.mpr hlam))
    have hm31 : M 3 1 = 0 := by
      have hmul : M 3 1 * (-lam) = 0 := by rw [hm11_n, hm33] at h31; rw [← h31]; ring
      exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hlam)
    have hm32 : M 3 2 = 0 := by
      have hmul : M 3 2 * (-lam) = 0 := by rw [hm22_n, hm33] at h32; rw [← h32]; ring
      exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hlam)
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨M 0 0, -lam, h00, Or.inr rfl, ?_⟩
    exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_n hm12 hm21 hm22_n hm31 hm32 hm33

private lemma classified_of_sum_eq_zero_m33_zero {lam : ℝ} (hlam : lam ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h00 : M 0 0 = 0 ∨ M 0 0 = -lam) (hm33 : M 3 3 = 0)
    (h11 : M 1 1 * (M 1 1 + lam) + M 1 2 * M 2 1 = 0)
    (h31 : M 3 1 * (M 1 1 + M 3 3 + lam) + M 2 1 * M 3 2 = 0)
    (h32 : M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + lam) = 0)
    (hsum : M 1 1 + M 2 2 + lam = 0) :
    IsNonzeroWeightClassifiedMatrix lam M := by
  have hm11 : M 1 1 = -lam - M 2 2 := by
    have h := eq_neg_of_add_eq_zero_left hsum
    rw [← h]; ring
  rw [hm11, hm33, add_zero] at h31
  rw [hm33, add_zero] at h32
  have hm31' : M 2 1 * M 3 2 - M 2 2 * M 3 1 = 0 := by rw [← h31]; ring
  have hm11_rel : M 2 2 * (lam + M 2 2) + M 1 2 * M 2 1 = 0 := by
    rw [hm11] at h11; rw [← h11]; ring
  by_cases hp33 : M 2 2 = 0
  · rw [hp33, zero_mul, sub_zero] at hm31'
    have hm11_val : M 1 1 = -lam := by rw [hm11, hp33, sub_zero]
    by_cases hm32 : M 3 2 = 0
    · by_cases hm31 : M 3 1 = 0
      · by_cases hm21 : M 2 1 = 0
        · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 1 2, h00, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val rfl hm21 hp33 hm31 hm32 hm33
        · have hm12 : M 1 2 = 0 := by
            rw [hp33, zero_mul, zero_add] at hm11_rel
            exact (mul_eq_zero.mp hm11_rel).resolve_right hm21
          refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 2 1, h00, hm21, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 rfl hp33 hm31 hm32 hm33
      · have hm12 : M 1 2 = 0 := by
          rw [hm32] at h32
          have h32' : M 1 2 * M 3 1 = 0 := by rw [← h32]; ring
          exact (mul_eq_zero.mp h32').resolve_right hm31
        by_cases hm21 : M 2 1 = 0
        · refine Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 3 1, h00, hm31, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 hm21 hp33 rfl hm32 hm33
        · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨M 0 0, M 2 1, M 3 1, h00, mul_ne_zero hm21 hm31, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 rfl hp33 rfl hm32 hm33
    · have hm21 : M 2 1 = 0 := (mul_eq_zero.mp hm31').resolve_right hm32
      have hm31 : M 3 1 ≠ 0 := by
        intro h
        rw [h, mul_zero, zero_add, hp33, zero_add] at h32
        exact hm32 ((mul_eq_zero.mp h32).resolve_right hlam)
      have hm12 : M 1 2 = -(lam * M 3 2) / M 3 1 := by
        rw [hp33, zero_add] at h32
        field_simp [hm31]
        linarith
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inl ⟨M 0 0, M 1 2, M 3 1, M 3 2, h00, hm32, hm31, hm12, ?_⟩
      exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val rfl hm21 hp33 rfl rfl hm33
  · by_cases hm32 : M 3 2 = 0
    · rw [hm32, mul_zero, zero_sub, neg_eq_zero] at hm31'
      have hm31 : M 3 1 = 0 := (mul_eq_zero.mp hm31').resolve_left hp33
      by_cases hm21 : M 2 1 = 0
      · have hp33_val : M 2 2 = -lam := by
          rw [hm21, mul_zero, add_zero] at hm11_rel
          have hadd : lam + M 2 2 = 0 := (mul_eq_zero.mp hm11_rel).resolve_left hp33
          exact eq_neg_of_add_eq_zero_right hadd
        have hm11_val : M 1 1 = 0 := by rw [hm11, hp33_val]; ring
        refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 1 2, h00, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val rfl hm21 hp33_val hm31 hm32 hm33
      · have hm12 : M 1 2 = -(M 2 2 * (lam + M 2 2)) / M 2 1 := by
          field_simp [hm21]; linarith
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨M 0 0, M 1 2, M 2 1, M 2 2, h00, hp33, hm21, hm12, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 rfl rfl rfl hm31 hm32 hm33
    · by_cases hm31 : M 3 1 = 0
      · rw [hm31, mul_zero, sub_zero] at hm31'
        have hm21 : M 2 1 = 0 := (mul_eq_zero.mp hm31').resolve_right hm32
        have hp33_val : M 2 2 = -lam := by
          rw [hm21, mul_zero, add_zero] at hm11_rel
          exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hm11_rel).resolve_left hp33)
        have hm11_val : M 1 1 = 0 := by rw [hm11, hp33_val]; ring
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨M 0 0, M 1 2, M 3 2, h00, hm32, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val rfl hm21 hp33_val hm31 rfl hm33
      · have hm21 : M 2 1 = (M 2 2 * M 3 1) / M 3 2 := by
          field_simp [hm32]; linarith
        have hm12 : M 1 2 = -((lam + M 2 2) * M 3 2) / M 3 1 := by
          field_simp [hm31]; linarith
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨M 0 0, M 1 2, M 2 2, M 3 1, M 3 2, h00, hm32, hp33, hm31, hm12, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 rfl hm21 rfl rfl rfl hm33

private lemma classified_of_sum_eq_zero_m33_neg {lam : ℝ} (hlam : lam ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h13 : M 1 3 = 0) (h23 : M 2 3 = 0)
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h00 : M 0 0 = 0 ∨ M 0 0 = -lam) (hm33 : M 3 3 = -lam)
    (h11 : M 1 1 * (M 1 1 + lam) + M 1 2 * M 2 1 = 0)
    (h31 : M 3 1 * (M 1 1 + M 3 3 + lam) + M 2 1 * M 3 2 = 0)
    (h32 : M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + lam) = 0)
    (hsum : M 1 1 + M 2 2 + lam = 0) :
    IsNonzeroWeightClassifiedMatrix lam M := by
  have hm11 : M 1 1 = -lam - M 2 2 := by
    have h := eq_neg_of_add_eq_zero_left hsum
    rw [← h]; ring
  rw [hm11, hm33] at h31
  rw [hm33] at h32
  have hm31' : M 2 1 * M 3 2 - (lam + M 2 2) * M 3 1 = 0 := by rw [← h31]; ring
  have hm32' : M 1 2 * M 3 1 + M 2 2 * M 3 2 = 0 := by rw [← h32]; ring
  have hm11_rel : M 2 2 * (lam + M 2 2) + M 1 2 * M 2 1 = 0 := by
    rw [hm11] at h11; rw [← h11]; ring
  by_cases hm31 : M 3 1 = 0
  · by_cases hm32 : M 3 2 = 0
    · by_cases hm21 : M 2 1 = 0
      · have hp33 : M 2 2 = 0 ∨ M 2 2 = -lam := by
          rw [hm21, mul_zero, add_zero] at hm11_rel
          apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero; rw [← hm11_rel]; ring
        by_cases hm12 : M 1 2 = 0
        · rcases hp33 with hp33_0 | hp33_n
          · have hm11_val : M 1 1 = -lam := by rw [hm11, hp33_0, sub_zero]
            refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inl ⟨M 0 0, h00, ?_⟩
            exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
              rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 hm21 hp33_0 hm31 hm32 hm33
          · have hm11_val : M 1 1 = 0 := by rw [hm11, hp33_n]; ring
            refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inl ⟨M 0 0, 0, h00, Or.inl rfl, ?_⟩
            exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
              rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 hm21 hp33_n hm31 hm32 hm33
        · refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨M 0 0, M 1 2, M 2 2, h00, hp33, hm12, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 rfl hm21 rfl hm31 hm32 hm33
      · by_cases hm12 : M 1 2 = 0
        · have hp33 : M 2 2 = 0 ∨ M 2 2 = -lam := by
            rw [hm12, zero_mul, add_zero] at hm11_rel
            apply eq_zero_or_eq_neg_of_sq_add_mul_eq_zero; rw [← hm11_rel]; ring
          refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl ⟨M 0 0, M 2 1, M 2 2, h00, hp33, hm21, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 hm12 rfl rfl hm31 hm32 hm33
        · have hm12_eq : M 1 2 = (-lam * M 2 2 - M 2 2 ^ 2) / M 2 1 := by
            field_simp [hm21]; linarith
          have hm12_ne : (-lam * M 2 2 - M 2 2 ^ 2) / M 2 1 ≠ 0 := by rw [← hm12_eq]; exact hm12
          refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inr <| Or.inr <| Or.inr ⟨M 0 0, M 2 1, M 2 2, h00, hm21, hm12_ne, ?_⟩
          exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
            rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 hm12_eq rfl rfl hm31 hm32 hm33
    · have hm32'' : M 2 2 * M 3 2 = 0 := by
        rw [hm31] at hm32'; rw [← hm32']; ring
      have hp33 : M 2 2 = 0 := (mul_eq_zero.mp hm32'').resolve_right hm32
      rw [hm31, mul_zero, sub_zero] at hm31'
      have hm21 : M 2 1 = 0 := (mul_eq_zero.mp hm31').resolve_right hm32
      have hm11_val : M 1 1 = -lam := by rw [hm11, hp33, sub_zero]
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 1 2, M 3 2, h00, hm32, ?_⟩
      exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val rfl hm21 hp33 hm31 rfl hm33
  · by_cases hm32 : M 3 2 = 0
    · rw [hm32, mul_zero, add_zero] at hm32'
      have hm12 : M 1 2 = 0 := (mul_eq_zero.mp hm32').resolve_right hm31
      rw [hm32, mul_zero, zero_sub, neg_eq_zero] at hm31'
      have hm22 : M 2 2 = -lam :=
        eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hm31').resolve_right hm31)
      have hm11_val : M 1 1 = 0 := by rw [hm11, hm22]; ring
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
        Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 2 1, M 3 1, h00, hm31, ?_⟩
      exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 rfl hm22 rfl hm32 hm33
    · by_cases hsum33 : lam + M 2 2 = 0
      · have hm22 : M 2 2 = -lam := eq_neg_of_add_eq_zero_right hsum33
        have hm11_val : M 1 1 = 0 := by rw [hm11, hm22]; ring
        rw [hsum33, zero_mul, sub_zero] at hm31'
        have hm21 : M 2 1 = 0 := (mul_eq_zero.mp hm31').resolve_right hm32
        have hm12 : M 1 2 = (lam * M 3 2) / M 3 1 := by
          rw [hm22] at hm32'
          field_simp [hm31]; linarith
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inl ⟨M 0 0, M 3 1, M 3 2, h00, hm31, hm32, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11_val hm12 hm21 hm22 rfl rfl hm33
      · have hcond36 : M 2 2 * (-lam) - (-lam) ^ 2 ≠ 0 := by
          have hfac : M 2 2 * (-lam) - (-lam) ^ 2 = -lam * (lam + M 2 2) := by ring
          rw [hfac]
          exact mul_ne_zero (neg_ne_zero.mpr hlam) hsum33
        have hm21 : M 2 1 = ((lam + M 2 2) * M 3 1) / M 3 2 := by
          field_simp [hm32]; linarith
        have hm12 : M 1 2 = -(M 2 2 * M 3 2) / M 3 1 := by
          field_simp [hm31]; linarith
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
          Or.inr <| Or.inr <| Or.inl ⟨M 0 0, M 2 2, M 3 1, M 3 2, h00, hm32, hm31, hcond36, ?_⟩
        exact eq_of_outer_zero h01 h02 h03 h13 h23 h10 h20 h30
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hm11 hm12 hm21 rfl rfl rfl hm33

/-- For nonzero real weight `lam ≠ 0`, a `4 × 4` real matrix `M` satisfies the `55`-equation
system `IsWeightedSystem lam M` if and only if it belongs to the sharp `20`-branch classification
`IsNonzeroWeightClassifiedMatrix lam M`. -/
theorem isWeightedSystem_ne_zero_iff_classified {lam : ℝ} (hlam : lam ≠ 0)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    IsWeightedSystem lam M ↔ IsNonzeroWeightClassifiedMatrix lam M := by
  constructor
  · intro hM
    obtain ⟨h01, h02, h03, h13, h23, h10, h20, h30, h00, h33, h11, h21, h12, h22, hd25, h31, h32⟩ :=
      (isWeightedSystem_ne_zero_iff_reduced hlam M).mp hM
    by_cases hsum : M 1 1 + M 2 2 + lam = 0
    · rcases h33 with hm33 | hm33
      · exact classified_of_sum_eq_zero_m33_zero hlam h01 h02 h03 h13 h23 h10 h20 h30 h00 hm33
          h11 h31 h32 hsum
      · exact classified_of_sum_eq_zero_m33_neg hlam h01 h02 h03 h13 h23 h10 h20 h30 h00 hm33
          h11 h31 h32 hsum
    · exact classified_of_sum_ne_zero hlam h01 h02 h03 h13 h23 h10 h20 h30 h00
        h11 h21 h12 h22 hd25 h31 h32 hsum
  · intro hM
    rw [isWeightedSystem_ne_zero_iff_reduced hlam]
    rcases hM with rfl | rfl |
      ⟨p11, p42, hp11, -, rfl⟩ |
      ⟨p11, p23, hp11, rfl⟩ |
      ⟨p11, p32, hp11, -, rfl⟩ |
      ⟨p11, p23, hp11, rfl⟩ |
      ⟨p11, hp11, rfl⟩ |
      ⟨p11, p32, p42, hp11, -, rfl⟩ |
      ⟨p11, p23, p43, hp11, -, rfl⟩ |
      ⟨p11, p22, hp11, hp22, rfl⟩ |
      ⟨p11, p23, p43, hp11, -, rfl⟩ |
      ⟨p11, p32, p42, hp11, -, rfl⟩ |
      ⟨p11, p32, p33, hp11, hp33, -, rfl⟩ |
      ⟨p11, p23, p42, p43, hp11, -, hp42, rfl, rfl⟩ |
      ⟨p11, p23, p32, p33, hp11, -, hp32, rfl, rfl⟩ |
      ⟨p11, p23, p33, hp11, hp33, -, rfl⟩ |
      ⟨p11, p42, p43, hp11, hp42, -, rfl⟩ |
      ⟨p11, p23, p33, p42, p43, hp11, hp43, -, hp42, rfl, rfl⟩ |
      ⟨p11, p33, p42, p43, hp11, hp43, hp42, -, rfl⟩ |
      ⟨p11, p32, p33, hp11, hp32, -, rfl⟩
    · simp
    · simp
    · simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · rcases hp22 with rfl | rfl <;> simp [hp11]
    · simp [hp11]
    · simp [hp11]
    · rcases hp33 with rfl | rfl <;> simp [hp11]
    · simp [hp11]; field_simp [hp42]; ring
    · simp [hp11]; field_simp [hp32]; refine ⟨?_, ?_, ?_⟩ <;> ring
    · rcases hp33 with rfl | rfl <;> simp [hp11]
    · simp [hp11]; field_simp [hp42]; ring
    · simp [hp11]; field_simp [hp42, hp43]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · simp [hp11]; field_simp [hp42, hp43]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · simp [hp11]; field_simp [hp32]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Over `ℝ`, an `ℝ`-linear endomorphism `P` of `ExteriorAlgebra ℝ (Fin 2 → ℝ)` is a Rota–Baxter
operator of nonzero weight `lam ≠ 0` if and only if its matrix with respect to `finTwoBasis ℝ`
belongs to the sharp `20`-branch classification `IsNonzeroWeightClassifiedMatrix lam`. -/
theorem isRotaBaxterOperator_ne_zero_finTwo_iff_classified {lam : ℝ} (hlam : lam ≠ 0)
    (P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    IsRotaBaxterOperator lam P ↔
      IsNonzeroWeightClassifiedMatrix lam
        (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P) :=
  (isRotaBaxterOperator_finTwo_iff_isWeightedSystem lam P).trans
    (isWeightedSystem_ne_zero_iff_classified hlam _)

/-- Concrete non-degenerate branch-`36` operator witness on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` at
weight `lam = 1` with parameters `p₁₁ = -1`, `p₃₃ = 1`, `p₄₂ = 1`, and `p₄₃ = 1`. -/
noncomputable def nonzeroWeightBranch36Witness :
    ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch36 1 (-1) 1 1 1)

lemma nonzeroWeightBranch36Witness_def :
    nonzeroWeightBranch36Witness =
      Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch36 1 (-1) 1 1 1) :=
  rfl

@[simp, grind =]
lemma toMatrix_nonzeroWeightBranch36Witness :
    LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) nonzeroWeightBranch36Witness =
      nonzeroWeightBranch36 1 (-1) 1 1 1 :=
  LinearMap.toMatrix_toLin _ _ _

/-- `nonzeroWeightBranch36Witness` is a nonzero `ℝ`-linear operator on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem nonzeroWeightBranch36Witness_ne_zero : nonzeroWeightBranch36Witness ≠ 0 := by
  intro h
  have h0 : (LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ)
      nonzeroWeightBranch36Witness) 0 0 = 0 := by rw [h, map_zero, Matrix.zero_apply]
  rw [toMatrix_nonzeroWeightBranch36Witness, nonzeroWeightBranch36_apply] at h0
  norm_num at h0

/-- `nonzeroWeightBranch36Witness` is a Rota–Baxter operator of weight `1` on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
theorem isRotaBaxterOperator_one_nonzeroWeightBranch36Witness :
    IsRotaBaxterOperator (1 : ℝ) nonzeroWeightBranch36Witness := by
  rw [isRotaBaxterOperator_ne_zero_finTwo_iff_classified one_ne_zero,
    toMatrix_nonzeroWeightBranch36Witness]
  refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
    Or.inr <| Or.inl ⟨-1, 1, 1, 1, Or.inr rfl, one_ne_zero, one_ne_zero, ?_, rfl⟩
  norm_num

end ClassificationTheorem

end ExteriorAlgebra

end Papers.«arxiv_2609_07377»
