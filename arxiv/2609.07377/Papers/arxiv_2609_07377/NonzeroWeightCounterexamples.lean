module

public import Papers.arxiv_2609_07377.NonzeroWeight

/-!
# Historical Counterexamples for `arXiv:2609.07377v1` Nonzero-Weight Classification

This module establishes operator counterexamples on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` documenting
the historical `arXiv:2609.07377v1` Section 5 statement discrepancies that were subsequently
resolved in the `8`-branch Theorem 5.1 of `arXiv:2609.07377v2`
(`The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`):

1. **Exclusion of the `19` weight-`0`-only branches from `v1`**:
   - `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero` refutes all `17`
     `v1` branches whose side conditions force `p₂₁ ≠ 0`, `p₃₁ ≠ 0`, or `p₄₁ ≠ 0`
     (positions `4`–`8`, `10`–`13`, `18`, `20`, `21`, `31`, `34`, `35`, `38`, `39`).
   - `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample` refutes
     `v1` Branch `3` (`p₂₃ ≠ 0` with `p₂₂ = p₃₃ = 0`), where `(d10)` reduces to `λ p₂₃ = 0`.
   - `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_branch9` and
     `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch9Counterexample` refute
     `v1` Branch `9` (`p₄₃ ≠ 0` with `p₃₃ = p₄₂ = p₄₄ = 0`, including when
     `p₂₁ = p₃₁ = p₄₁ = 0`), where `(d12)` / `(d33)` reduces to `λ p₄₃ = 0`.
2. **Omitted quadratic and rational parameter constraints in `v1`**:
   - `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch14_unconstrained`,
     `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch24_unconstrained`,
     `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch27_unconstrained`,
     `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch28_unconstrained`,
     `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch29_unconstrained`, and
     `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch33_unconstrained` show that omitting
     `p₁₁ ∈ {0, -λ}`, `p₂₂ ∈ {0, -λ}`, `p₃₃ ∈ {0, -λ}`, or the rational formulas for `p₂₃`
     violates `IsRotaBaxterOperator` at `λ = 1`.

## Main declarations

- `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero`
- `ExteriorAlgebra.nonzeroWeightBranch3Counterexample`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample`
- `ExteriorAlgebra.nonzeroWeightBranch9Matrix`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_branch9`,
  `ExteriorAlgebra.nonzeroWeightBranch9Counterexample`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch9Counterexample`
- `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch14_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch24_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch27_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch28_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch29_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch33_unconstrained`

## Source correspondence

- Historical `arXiv:2609.07377v1` Section 5 classification counterexamples (resolved in `v2`
  Theorem 5.1 in `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`; see
  `README.md#formalization-notes`):
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero`,
  `ExteriorAlgebra.nonzeroWeightBranch3Counterexample`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample`,
  `ExteriorAlgebra.nonzeroWeightBranch9Matrix`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_branch9`,
  `ExteriorAlgebra.nonzeroWeightBranch9Counterexample`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch9Counterexample`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch14_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch24_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch27_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch28_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch29_unconstrained`,
  `ExteriorAlgebra.not_isRotaBaxterOperator_one_branch33_unconstrained`.
-/

@[expose] public section

namespace Papers.«arxiv_2609_07377»

namespace ExteriorAlgebra

open _root_.ExteriorAlgebra

section DiscrepancyCounterexamples

/-- Any `ℝ`-linear endomorphism `P` of `ExteriorAlgebra ℝ (Fin 2 → ℝ)` with a nonzero sub-diagonal
entry in column `0` fails to be a Rota–Baxter operator of any nonzero weight `lam ≠ 0`, refuting
the `17` weight-`0`-only branches (`4`–`8`, `10`–`13`, `18`, `20`, `21`, `31`, `34`, `35`, `38`,
`39`) whose side conditions force `p₂₁ ≠ 0`, `p₃₁ ≠ 0`, or `p₄₁ ≠ 0`. -/
theorem not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero {lam : ℝ} (hlam : lam ≠ 0)
    {P : ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ)}
    (hcol : LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P 1 0 ≠ 0 ∨
      LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P 2 0 ≠ 0 ∨
      LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) P 3 0 ≠ 0) :
    ¬ IsRotaBaxterOperator lam P := by
  intro hP
  have hred := (isWeightedSystem_ne_zero_iff_reduced hlam _).mp
    ((isRotaBaxterOperator_finTwo_iff_isWeightedSystem lam P).mp hP)
  rcases hcol with h10 | h20 | h30
  · exact h10 hred.2.2.2.2.2.1
  · exact h20 hred.2.2.2.2.2.2.1
  · exact h30 hred.2.2.2.2.2.2.2.1

/-- Concrete rank-one operator realizing Branch 3 (`p₂₃ = 1`, zero elsewhere) on
`ExteriorAlgebra ℝ (Fin 2 → ℝ)`. -/
noncomputable def nonzeroWeightBranch3Counterexample :
    ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) where
  toFun x := ((finTwoBasis ℝ).repr x 2) • finTwoBasis ℝ 1
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

lemma nonzeroWeightBranch3Counterexample_def (x : ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    nonzeroWeightBranch3Counterexample x = ((finTwoBasis ℝ).repr x 2) • finTwoBasis ℝ 1 :=
  rfl

@[simp, grind =]
lemma nonzeroWeightBranch3Counterexample_apply (x : ExteriorAlgebra ℝ (Fin 2 → ℝ)) :
    nonzeroWeightBranch3Counterexample x = ((finTwoBasis ℝ).repr x 2) • finTwoBasis ℝ 1 :=
  rfl

/-- `nonzeroWeightBranch3Counterexample` fails to be a Rota–Baxter operator for every nonzero real
weight `lam ≠ 0`, refuting `v1` Branch 3. -/
theorem not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample {lam : ℝ}
    (hlam : lam ≠ 0) :
    ¬ IsRotaBaxterOperator lam nonzeroWeightBranch3Counterexample := by
  intro hP
  have heq := (isRotaBaxterOperator_iff lam nonzeroWeightBranch3Counterexample).mp hP
    (finTwoBasis ℝ 0) (finTwoBasis ℝ 2)
  have hrep : (finTwoBasis ℝ).repr
      (nonzeroWeightBranch3Counterexample (finTwoBasis ℝ 0) *
        nonzeroWeightBranch3Counterexample (finTwoBasis ℝ 2)) 1 =
      (finTwoBasis ℝ).repr
        (nonzeroWeightBranch3Counterexample
          (nonzeroWeightBranch3Counterexample (finTwoBasis ℝ 0) * finTwoBasis ℝ 2 +
            finTwoBasis ℝ 0 * nonzeroWeightBranch3Counterexample (finTwoBasis ℝ 2) +
            lam • (finTwoBasis ℝ 0 * finTwoBasis ℝ 2))) 1 :=
    congr_arg (fun z ↦ (finTwoBasis ℝ).repr z 1) heq
  simp only [nonzeroWeightBranch3Counterexample_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0), zero_smul, zero_mul,
    Finsupp.single_eq_same, one_smul, finTwoBasis_zero_mul, zero_add, map_add, map_smul,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrep
  have hsingle : (Finsupp.single (1 : Fin 4) (1 : ℝ)) 2 = 0 := by
    rw [Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  rw [hsingle, zero_add] at hrep
  exact hlam hrep.symm

/-- `4 × 4` matrix constructor for `v1` Branch 9 in Section 5, with
entries `p₂₁` at `(1, 0)`, `p₂₃` at `(1, 2)`, `p₄₃` at `(3, 2)`, and `0` elsewhere. -/
def nonzeroWeightBranch9Matrix (p21 p23 p43 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    match r.val, c.val with | 1, 0 => p21 | 1, 2 => p23 | 3, 2 => p43 | _, _ => 0

lemma nonzeroWeightBranch9Matrix_def (p21 p23 p43 : ℝ) :
    nonzeroWeightBranch9Matrix p21 p23 p43 = Matrix.of fun r c ↦
      match r.val, c.val with | 1, 0 => p21 | 1, 2 => p23 | 3, 2 => p43 | _, _ => 0 := rfl

@[simp, grind =]
lemma nonzeroWeightBranch9Matrix_apply (p21 p23 p43 : ℝ) (r c : Fin 4) :
    nonzeroWeightBranch9Matrix p21 p23 p43 r c =
      match r.val, c.val with | 1, 0 => p21 | 1, 2 => p23 | 3, 2 => p43 | _, _ => 0 := rfl

/-- Every matrix in the `v1` Branch 9 family (`p₄₃ ≠ 0`) fails
`IsRotaBaxterOperator lam` for every nonzero weight `lam ≠ 0`, including when `p₂₁ = 0`, because
equations `(d12)` / `(d33)` reduce to `lam * p₄₃ = 0`. -/
theorem not_isRotaBaxterOperator_ne_zero_branch9 {lam p21 p23 p43 : ℝ} (hlam : lam ≠ 0)
    (hp43 : p43 ≠ 0) :
    ¬ IsRotaBaxterOperator lam
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ)
          (nonzeroWeightBranch9Matrix p21 p23 p43)) := by
  intro hP
  have hred := (isWeightedSystem_ne_zero_iff_reduced hlam
    (nonzeroWeightBranch9Matrix p21 p23 p43)).mp
      ((isRotaBaxterOperator_toLin_finTwo_iff_isWeightedSystem lam
        (nonzeroWeightBranch9Matrix p21 p23 p43)).mp hP)
  have hd12 :
      nonzeroWeightBranch9Matrix p21 p23 p43 1 2 * nonzeroWeightBranch9Matrix p21 p23 p43 3 1 +
        nonzeroWeightBranch9Matrix p21 p23 p43 3 2 *
          (nonzeroWeightBranch9Matrix p21 p23 p43 2 2 +
            nonzeroWeightBranch9Matrix p21 p23 p43 3 3 + lam) = 0 :=
    hred.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp : p43 * lam = 0 := by simpa [nonzeroWeightBranch9Matrix_apply] using hd12
  exact mul_ne_zero hp43 hlam hp

/-- Concrete rank-one operator realizing Branch 9 with vanishing first column
(`p₂₁ = 0`, `p₂₃ = 0`, `p₄₃ = 1`, mapping `e₂ ↦ e₃` and `e₀, e₁, e₃ ↦ 0`). -/
noncomputable def nonzeroWeightBranch9Counterexample :
    ExteriorAlgebra ℝ (Fin 2 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 2 → ℝ) :=
  Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch9Matrix 0 0 1)

lemma nonzeroWeightBranch9Counterexample_def :
    nonzeroWeightBranch9Counterexample =
      Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch9Matrix 0 0 1) := rfl

@[simp, grind =]
lemma toMatrix_nonzeroWeightBranch9Counterexample :
    LinearMap.toMatrix (finTwoBasis ℝ) (finTwoBasis ℝ) nonzeroWeightBranch9Counterexample =
      nonzeroWeightBranch9Matrix 0 0 1 :=
  LinearMap.toMatrix_toLin _ _ _

/-- `nonzeroWeightBranch9Counterexample` has vanishing first column yet fails to be a Rota–Baxter
operator for every nonzero real weight `lam ≠ 0`, refuting `v1` Branch 9. -/
theorem not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch9Counterexample {lam : ℝ}
    (hlam : lam ≠ 0) :
    ¬ IsRotaBaxterOperator lam nonzeroWeightBranch9Counterexample :=
  not_isRotaBaxterOperator_ne_zero_branch9 hlam one_ne_zero

private lemma not_isRotaBaxterOperator_one_of_not_reduced {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hfail : ¬ ((M 0 0 = 0 ∨ M 0 0 = -1) ∧
      M 1 1 * (M 1 1 + 1) + M 1 2 * M 2 1 = 0 ∧
      M 1 2 * M 3 1 + M 3 2 * (M 2 2 + M 3 3 + 1) = 0)) :
    ¬ IsRotaBaxterOperator (1 : ℝ) (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) M) := by
  intro hP
  have hred := (isWeightedSystem_ne_zero_iff_reduced one_ne_zero M).mp
    ((isRotaBaxterOperator_toLin_finTwo_iff_isWeightedSystem 1 M).mp hP)
  exact hfail ⟨hred.2.2.2.2.2.2.2.2.1, hred.2.2.2.2.2.2.2.2.2.2.1,
    hred.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Branch 14 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when `p₁₁ = 1, p₄₂ = 1` without
the missing constraint `p₁₁ ∈ {0, -λ}`. -/
theorem not_isRotaBaxterOperator_one_branch14_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch14 1 1 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp; norm_num)

/-- Branch 24 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when `p₁₁ = 0, p₂₂ = 1` without
the missing constraint `p₂₂ ∈ {0, -λ}`. -/
theorem not_isRotaBaxterOperator_one_branch24_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch24 1 0 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp)

/-- Branch 27 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when `p₁₁ = 0, p₃₂ = 1, p₃₃ = 1`
without the missing constraint `p₃₃ ∈ {0, -λ}`. -/
theorem not_isRotaBaxterOperator_one_branch27_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch27 1 0 1 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp)

/-- Branch 28 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when
`p₁₁ = 0, p₂₃ = 1, p₄₂ = 1, p₄₃ = 1` without the omitted relation `p₂₃ = -(λ p₄₃) / p₄₂`. -/
theorem not_isRotaBaxterOperator_one_branch28_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch28 1 0 1 1 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp)

/-- Branch 29 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when
`p₁₁ = 0, p₂₃ = 1, p₃₂ = 1, p₃₃ = 1` without the omitted relation
`p₂₃ = -(p₃₃ (λ + p₃₃)) / p₃₂`. -/
theorem not_isRotaBaxterOperator_one_branch29_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch29 1 0 1 1 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp; norm_num)

/-- Branch 33 at `lam = 1` fails `IsRotaBaxterOperator (1 : ℝ)` when
`p₁₁ = 0, p₂₃ = 1, p₃₃ = 1, p₄₂ = 1, p₄₃ = 1` without the omitted relation
`p₂₃ = -((λ + p₃₃) p₄₃) / p₄₂`. -/
theorem not_isRotaBaxterOperator_one_branch33_unconstrained :
    ¬ IsRotaBaxterOperator (1 : ℝ)
        (Matrix.toLin (finTwoBasis ℝ) (finTwoBasis ℝ) (nonzeroWeightBranch33 1 0 1 1 1 1)) :=
  not_isRotaBaxterOperator_one_of_not_reduced (by simp; norm_num)

end DiscrepancyCounterexamples

end ExteriorAlgebra

end Papers.«arxiv_2609_07377»
