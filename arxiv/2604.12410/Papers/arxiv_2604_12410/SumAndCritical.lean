module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Urbanowski, "Notes on some
   inequalities, resulting uncertainty relations and correlations", arXiv:2604.12410 (v3),
   https://arxiv.org/abs/2604.12410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12410.Inequalities
public import Papers.arxiv_2604_12410.ProductUncertainty

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Sum Uncertainty Relations and Critical Points of Generalized Uncertainty Relations

This module formalizes Sections 1 (eigenstate, expectation, and standard-deviation identities),
4 (generalized sum uncertainty relations), and 5 (critical points of generalized uncertainty
relations) of Krzysztof Urbanowski, *Notes on some inequalities, resulting uncertainty relations
and correlations* (`arXiv:2604.12410v3`), under standard Lean axioms.

## Main declarations

- Section 1 (`\label{DF}`, `\label{dF}`, lines 69, 78–85):
  `expectationValue_eq_eigenvalue_of_eigenvector`, `expectationValue_eq_re_of_eigenvector`,
  `stdDev_eq_sqrt_expectationValue_sq_sub_sq`, `variance_eq_zero_of_eigenvector`,
  `stdDev_eq_zero_of_eigenvector`, `stdDev_pos_iff_not_eigenvector`.
- Section 4 (`\label{sum1}`, `\label{DF-N}`, `\label{Pat1}`, `\label{M12}`, `\label{Pat2}`,
  `\label{J3b+1}`): `deviationOp_sum`, `deviationOp_sum_fin`, `stdDev_sum_eq_norm_sum_deviationOp`,
  `stdDev_sum_fin_eq_norm_sum_deviationOp`, `sum_stdDev_two`, `sum_variance_two`,
  `sum_stdDev_sq_two`, `sum_stdDev_ge_stdDev_sum`, `sum_variance_ge_inv_n_variance_sum`,
  `sum_stdDev_sq_ge_inv_n`.
- Section 5 eigenvector critical points (`\label{sum1a}`, `\label{DF-N1a}`, `\label{fi=a2}`,
  `\label{Pat2a}`, `\label{J3bb}`): `inner_commutatorOp_eq_zero_of_eigenvector_left`,
  `inner_commutatorOp_eq_zero_of_eigenvector_right`, collapse theorems for `RS2`, `HR2`, `RS3`,
  `HR3`, `RS4`, `HR4`, general `n`-observable `RS`/`HR`, `B1a`, `B2a`, `B2b`, `Lu1a`, `Lu2a`,
  `Lu2b`, `deviationOp_sum_erase`, `stdDev_sum_eq_erase_of_eigenvector`,
  `variance_sum_eq_erase_of_eigenvector`, `stdDev_add_eq_of_eigenvector_right`,
  `sum_stdDev_two_collapse_of_eigenvector_right`, `sum_stdDev_erase_ge_of_eigenvector`,
  `sum_variance_erase_ge_of_eigenvector`, `sum_variance_erase_ge_inv_n_sub_one`, and
  `exists_eigenvector_critical_sum_pos_three`.
- Section 5 orthogonal-deviation critical points (lines 492–537):
  `orthog_deviationOp_commutatorOp_eq_zero`, `orthog_deviationOp_two_collapse`,
  `buzano_orthog_pair_left`, `buzano_orthog_pair_collapse`, `lupu_schwarz_orthog_pair_pos`,
  `sum_uncertainty_two_orthog`, and `exists_orthog_pair_sum_pos_three`.
  (All declarations live in `Papers.«arxiv-2604.12410»`.)

## Source correspondence

- `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`), Sections 1, 4, and 5
  (including `\label{J3b+1}` in Section 4; see `README.md#formalization-notes` for minor
  typographical notes and `Papers/arxiv_2604_12410/Errata.lean` for counterexamples).
-/

public section

namespace Papers.arxiv_2604_12410

open scoped InnerProductSpace
open QuantumInformation

section EigenstateAndVariance

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a normalized state `φ` that is an eigenvector of a symmetric operator `A` with eigenvalue
`μ`, the real expectation value coerced to `ℂ` equals `μ` (Section 1, line 69). -/
theorem expectationValue_eq_eigenvalue_of_eigenvector {A : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A φ = μ • φ) :
    (expectationValue A φ : ℂ) = μ := by
  rw [coe_expectationValue_of_isSymmetric hA φ, hμ, inner_smul_right, hφ.inner_self_eq_one,
    mul_one]

/-- In a normalized state `φ` satisfying `A φ = μ • φ`, the real expectation value equals
`μ.re`. -/
theorem expectationValue_eq_re_of_eigenvector {A : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) {μ : ℂ} (hμ : A φ = μ • φ) :
    expectationValue A φ = μ.re := by
  rw [expectationValue_apply, hμ, inner_smul_right, hφ.inner_self_eq_one, mul_one]

/-- Uncentered second-moment formula for standard deviation of a symmetric observable in a
normalized state: `Δ_φ A = √(⟨A²⟩_φ - ⟨A⟩_φ²)` (Section 1, line 85). -/
theorem stdDev_eq_sqrt_expectationValue_sq_sub_sq {A : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) :
    stdDev A φ = √(expectationValue (A ∘ₗ A) φ - expectationValue A φ ^ 2) := by
  rw [← sqrt_variance, hφ.variance_eq_expectationValue_comp_self_sub_sq hA]

/-- The variance of a symmetric observable vanishes in any normalized eigenvector. -/
theorem variance_eq_zero_of_eigenvector {A : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A φ = μ • φ) :
    variance A φ = 0 := by
  rw [variance_apply, deviationOp_eq_zero_of_eigenvector hφ hA hμ, norm_zero,
    zero_pow two_ne_zero]

/-- The standard deviation of a symmetric observable vanishes in any normalized eigenvector. -/
theorem stdDev_eq_zero_of_eigenvector {A : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A φ = μ • φ) :
    stdDev A φ = 0 := by
  rw [stdDev_apply, deviationOp_eq_zero_of_eigenvector hφ hA hμ, norm_zero]

/-- In a normed complex inner product space, a symmetric observable has strictly positive
standard deviation in a normalized state `φ` if and only if `φ` is not an eigenvector of `A`. -/
theorem stdDev_pos_iff_not_eigenvector {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {A : H' →ₗ[ℂ] H'} {φ : H'}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) :
    0 < stdDev A φ ↔ ¬ ∃ μ : ℂ, A φ = μ • φ := by
  have h0 : stdDev A φ = 0 ↔ ∃ μ : ℂ, A φ = μ • φ := by
    rw [← variance_eq_zero_iff_stdDev_eq_zero, hφ.variance_eq_zero_iff_exists_smul hA]
  rw [← h0]
  exact (stdDev_nonneg A φ).lt_iff_ne'

end EigenstateAndVariance

section SumUncertaintyRelations

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Additivity of the deviation vector for a finite sum of operators (`\label{sum1}`):
`δ_φ (∑ i ∈ s, A i) φ = ∑ i ∈ s, δ_φ (A i) φ`. -/
theorem deviationOp_sum {ι : Type*} (s : Finset ι) (A : ι → H →ₗ[ℂ] H) (φ : H) :
    deviationOp (∑ i ∈ s, A i) φ φ = ∑ i ∈ s, deviationOp (A i) φ φ := by
  rw [← deviationOpLinearMap_apply, map_sum, LinearMap.sum_apply]
  simp only [deviationOpLinearMap_apply]

/-- `Fin n`-indexed form of `deviationOp_sum` (`\label{sum1}`). -/
theorem deviationOp_sum_fin {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    deviationOp (∑ i : Fin n, A i) φ φ = ∑ i : Fin n, deviationOp (A i) φ φ :=
  deviationOp_sum Finset.univ A φ

/-- Norm identity for the standard deviation of a sum of operators (`\label{DF-N}`):
`Δ_φ (∑ i ∈ s, A i) = ‖∑ i ∈ s, δ_φ (A i) φ‖`. -/
theorem stdDev_sum_eq_norm_sum_deviationOp {ι : Type*} (s : Finset ι)
    (A : ι → H →ₗ[ℂ] H) (φ : H) :
    stdDev (∑ i ∈ s, A i) φ = ‖∑ i ∈ s, deviationOp (A i) φ φ‖ := by
  rw [stdDev_apply, deviationOp_sum]

/-- `Fin n`-indexed form of `stdDev_sum_eq_norm_sum_deviationOp` (`\label{DF-N}`). -/
theorem stdDev_sum_fin_eq_norm_sum_deviationOp {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    stdDev (∑ i : Fin n, A i) φ = ‖∑ i : Fin n, deviationOp (A i) φ φ‖ :=
  stdDev_sum_eq_norm_sum_deviationOp Finset.univ A φ

/-- Two-observable sum uncertainty relation (`\label{Pat1}`), derived via `gen_triangle_ineq` at
`n = 2`: `Δ_φ (A₁ + A₂) ≤ Δ_φ A₁ + Δ_φ A₂`. -/
theorem sum_stdDev_two (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    stdDev (A₁ + A₂) φ ≤ stdDev A₁ φ + stdDev A₂ φ := by
  have h := gen_triangle_ineq (n := 2) (by norm_num) ![deviationOp A₁ φ φ, deviationOp A₂ φ φ]
  rw [stdDev_apply, stdDev_apply, stdDev_apply, deviationOp_add, LinearMap.add_apply]
  simpa [Fin.sum_univ_two] using h

/-- Stronger two-observable sum uncertainty relation in variance form (`\label{M12}`), derived via
`jensen_norm_sq_two`: `(1 / 2) * Var_φ(A₁ + A₂) ≤ Var_φ(A₁) + Var_φ(A₂)`. -/
theorem sum_variance_two (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * variance (A₁ + A₂) φ ≤ variance A₁ φ + variance A₂ φ := by
  rw [variance_apply, variance_apply, variance_apply, deviationOp_add, LinearMap.add_apply]
  exact jensen_norm_sq_two (deviationOp A₁ φ φ) (deviationOp A₂ φ φ)

/-- Squared-standard-deviation form of `\label{M12}`:
`(1 / 2) * (Δ_φ (A₁ + A₂))² ≤ (Δ_φ A₁)² + (Δ_φ A₂)²`. -/
theorem sum_stdDev_sq_two (A₁ A₂ : H →ₗ[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * stdDev (A₁ + A₂) φ ^ 2 ≤ stdDev A₁ φ ^ 2 + stdDev A₂ φ ^ 2 := by
  simpa only [stdDev_sq] using sum_variance_two A₁ A₂ φ

/-- Generalized sum uncertainty relation for `n ≥ 2` observables (`\label{Pat2}`), derived via
`gen_triangle_ineq`: `Δ_φ (∑ i, A i) ≤ ∑ i, Δ_φ (A i)`. -/
theorem sum_stdDev_ge_stdDev_sum {n : ℕ} (hn : 2 ≤ n) (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    stdDev (∑ i : Fin n, A i) φ ≤ ∑ i : Fin n, stdDev (A i) φ := by
  rw [stdDev_sum_fin_eq_norm_sum_deviationOp]
  simpa only [stdDev_apply] using gen_triangle_ineq hn (fun i ↦ deviationOp (A i) φ φ)

/-- Generalized stronger sum uncertainty relation in variance form for `n ≥ 2` observables
(`\label{J3b+1}`), derived via `jensen_norm_sq_sum`:
`(1 / n) * Var_φ(∑ i, A i) ≤ ∑ i, Var_φ(A i)`. -/
theorem sum_variance_ge_inv_n_variance_sum {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    (1 / (n : ℝ)) * variance (∑ i : Fin n, A i) φ ≤ ∑ i : Fin n, variance (A i) φ := by
  rw [variance_apply, deviationOp_sum_fin]
  simpa only [variance_apply] using jensen_norm_sq_sum hn (fun i ↦ deviationOp (A i) φ φ)

/-- Squared-standard-deviation form of `\label{J3b+1}` for `n ≥ 2` observables:
`(1 / n) * (Δ_φ (∑ i, A i))² ≤ ∑ i, (Δ_φ (A i))²`. -/
theorem sum_stdDev_sq_ge_inv_n {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (φ : H) :
    (1 / (n : ℝ)) * stdDev (∑ i : Fin n, A i) φ ^ 2 ≤ ∑ i : Fin n, stdDev (A i) φ ^ 2 := by
  simpa only [stdDev_sq] using sum_variance_ge_inv_n_variance_sum hn A φ

end SumUncertaintyRelations

section EigenvectorCriticalPoints

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `φ` is a normalized eigenvector of a symmetric operator `A`, then the commutator
expectation `⟨φ, [A, B]φ⟩` vanishes for every linear operator `B`. -/
theorem inner_commutatorOp_eq_zero_of_eigenvector_left {A B : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA : A.IsSymmetric) {μ : ℂ} (hμ : A φ = μ • φ) :
    ⟪φ, commutatorOp A B φ⟫_ℂ = 0 := by
  have hexp : (expectationValue A φ : ℂ) = μ :=
    expectationValue_eq_eigenvalue_of_eigenvector hφ hA hμ
  rw [commutatorOp_apply, inner_sub_right, ← hA φ (B φ), hμ, inner_smul_left,
    LinearMap.map_smul, inner_smul_right, ← hexp, Complex.conj_ofReal, sub_self]

/-- If `φ` is a normalized eigenvector of a symmetric operator `B`, then the commutator
expectation `⟨φ, [A, B]φ⟩` vanishes for every linear operator `A`. -/
theorem inner_commutatorOp_eq_zero_of_eigenvector_right {A B : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hB : B.IsSymmetric) {μ : ℂ} (hμ : B φ = μ • φ) :
    ⟪φ, commutatorOp A B φ⟫_ℂ = 0 := by
  rw [commutatorOp_skew, LinearMap.neg_apply, inner_neg_right,
    inner_commutatorOp_eq_zero_of_eigenvector_left hφ hB hμ, neg_zero]

/-- Collapse of `\label{RS2}` to `0 ≤ 0` when `φ` is a normalized eigenvector of symmetric
`A₁`. -/
theorem rs_uncertainty_two_collapse_left {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₁ : A₁.IsSymmetric) {μ : ℂ} (hμ : A₁ φ = μ • φ) :
    ‖complexCovariance A₁ A₂ φ‖ = 0 ∧ stdDev A₁ φ * stdDev A₂ φ = 0 :=
  ⟨by rw [complexCovariance_eq_zero_of_eigenvector_left hφ hA₁ hμ, norm_zero],
    by rw [stdDev_eq_zero_of_eigenvector hφ hA₁ hμ, zero_mul]⟩

/-- Collapse of `\label{RS2}` to `0 ≤ 0` when `φ` is a normalized eigenvector of symmetric
`A₂`. -/
theorem rs_uncertainty_two_collapse_right {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₂ : A₂.IsSymmetric) {μ : ℂ} (hμ : A₂ φ = μ • φ) :
    ‖complexCovariance A₁ A₂ φ‖ = 0 ∧ stdDev A₁ φ * stdDev A₂ φ = 0 :=
  ⟨by rw [complexCovariance_eq_zero_of_eigenvector_right hφ hA₂ hμ, norm_zero],
    by rw [stdDev_eq_zero_of_eigenvector hφ hA₂ hμ, mul_zero]⟩

/-- Collapse of `\label{HR2}` to `0 ≤ 0` when `φ` is a normalized eigenvector of symmetric
`A₁`. -/
theorem hr_uncertainty_two_collapse_left {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₁ : A₁.IsSymmetric) {μ : ℂ} (hμ : A₁ φ = μ • φ) :
    (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ = 0 ∧ stdDev A₁ φ * stdDev A₂ φ = 0 :=
  ⟨by rw [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hA₁ hμ, norm_zero, mul_zero],
    by rw [stdDev_eq_zero_of_eigenvector hφ hA₁ hμ, zero_mul]⟩

/-- Collapse of `\label{HR2}` to `0 ≤ 0` when `φ` is a normalized eigenvector of symmetric
`A₂`. -/
theorem hr_uncertainty_two_collapse_right {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₂ : A₂.IsSymmetric) {μ : ℂ} (hμ : A₂ φ = μ • φ) :
    (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ = 0 ∧ stdDev A₁ φ * stdDev A₂ φ = 0 :=
  ⟨by rw [inner_commutatorOp_eq_zero_of_eigenvector_right hφ hA₂ hμ, norm_zero, mul_zero],
    by rw [stdDev_eq_zero_of_eigenvector hφ hA₂ hμ, mul_zero]⟩

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j <;> simp

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (j : Fin n) : ∃ k : Fin n, k ≠ j := by
  by_cases hj : (j : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hj] at h⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩

/-- Collapse of `\label{RS3}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem rs_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H) (j : Fin 3)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    ‖complexCovariance (A 0) (A 1) φ‖ * ‖complexCovariance (A 1) (A 2) φ‖ *
        ‖complexCovariance (A 0) (A 2) φ‖ = 0 ∧
      stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{HR3}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem hr_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H) (j : Fin 3)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / 8 : ℝ) *
        (‖⟪φ, commutatorOp (A 0) (A 1) φ⟫_ℂ‖ * ‖⟪φ, commutatorOp (A 1) (A 2) φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp (A 0) (A 2) φ⟫_ℂ‖) = 0 ∧
      stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hAj hμ,
      inner_commutatorOp_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{RS4}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
four symmetric observables `A j` (`j : Fin 4`). -/
theorem rs_uncertainty_four_collapse_of_eigenvector (A : Fin 4 → H →ₗ[ℂ] H) (j : Fin 4)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    ‖complexCovariance (A 0) (A 1) φ‖ * ‖complexCovariance (A 0) (A 2) φ‖ *
        ‖complexCovariance (A 0) (A 3) φ‖ * ‖complexCovariance (A 1) (A 2) φ‖ *
        ‖complexCovariance (A 1) (A 3) φ‖ * ‖complexCovariance (A 2) (A 3) φ‖ = 0 ∧
      stdDev (A 0) φ ^ 3 * stdDev (A 1) φ ^ 3 * stdDev (A 2) φ ^ 3 * stdDev (A 3) φ ^ 3 = 0 := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{HR4}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
four symmetric observables `A j` (`j : Fin 4`). -/
theorem hr_uncertainty_four_collapse_of_eigenvector (A : Fin 4 → H →ₗ[ℂ] H) (j : Fin 4)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / 16 : ℝ) *
        (‖⟪φ, commutatorOp (A 0) (A 1) φ⟫_ℂ‖ * ‖⟪φ, commutatorOp (A 0) (A 2) φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp (A 0) (A 3) φ⟫_ℂ‖ * ‖⟪φ, commutatorOp (A 1) (A 2) φ⟫_ℂ‖ *
          ‖⟪φ, commutatorOp (A 1) (A 3) φ⟫_ℂ‖ * ‖⟪φ, commutatorOp (A 2) (A 3) φ⟫_ℂ‖) = 0 ∧
      stdDev (A 0) φ ^ 3 * stdDev (A 1) φ ^ 3 * stdDev (A 2) φ ^ 3 * stdDev (A 3) φ ^ 3 = 0 := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    (simp only [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hAj hμ,
      inner_commutatorOp_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of the general `n`-observable Robertson–Schrödinger relation (`n ≥ 2`) to `0 ≤ 0`
when `φ` is a normalized eigenvector of one symmetric observable `A j`. -/
theorem rs_uncertainty_fin_collapse_of_eigenvector {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) {φ : H}
    (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, ‖complexCovariance (A i) (A k) φ‖) = 0 ∧
      (∏ i : Fin n, stdDev (A i) φ ^ (n - 1)) = 0 := by
  obtain ⟨k, hkj⟩ := exists_ne_fin hn j
  refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ j)
    (by rw [stdDev_eq_zero_of_eigenvector hφ hAj hμ, zero_pow (by omega)])⟩
  rcases lt_or_gt_of_ne hkj with hlt | hlt
  · exact Finset.prod_eq_zero (Finset.mem_univ k) <| Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      (by rw [complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ, norm_zero])
  · exact Finset.prod_eq_zero (Finset.mem_univ j) <| Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      (by rw [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ, norm_zero])

/-- Collapse of the general `n`-observable Heisenberg–Robertson relation (`n ≥ 2`) to `0 ≤ 0`
when `φ` is a normalized eigenvector of one symmetric observable `A j`. -/
theorem hr_uncertainty_fin_collapse_of_eigenvector {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) {φ : H}
    (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (∏ i : Fin n, ∏ k ∈ Finset.Ioi i,
        (1 / 2 : ℝ) * ‖⟪φ, commutatorOp (A i) (A k) φ⟫_ℂ‖) = 0 ∧
      (∏ i : Fin n, stdDev (A i) φ ^ (n - 1)) = 0 := by
  obtain ⟨k, hkj⟩ := exists_ne_fin hn j
  refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ j)
    (by rw [stdDev_eq_zero_of_eigenvector hφ hAj hμ, zero_pow (by omega)])⟩
  rcases lt_or_gt_of_ne hkj with hlt | hlt
  · exact Finset.prod_eq_zero (Finset.mem_univ k) <| Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      (by rw [inner_commutatorOp_eq_zero_of_eigenvector_right hφ hAj hμ, norm_zero, mul_zero])
  · exact Finset.prod_eq_zero (Finset.mem_univ j) <| Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      (by rw [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hAj hμ, norm_zero, mul_zero])

/-- Collapse of `\label{B1a}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem buzano_rs_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    2 * ‖complexCovariance (A 0) (A 2) φ * complexCovariance (A 2) (A 1) φ‖ = 0 ∧
      (stdDev (A 0) φ * stdDev (A 1) φ + ‖complexCovariance (A 0) (A 1) φ‖) *
        stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{B2a}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem weak_buzano_rs_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    ‖complexCovariance (A 0) (A 2) φ * complexCovariance (A 2) (A 1) φ‖ = 0 ∧
      stdDev (A 0) φ * stdDev (A 1) φ * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{B2b}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem weak_buzano_hr_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / 4 : ℝ) * ‖⟪φ, commutatorOp (A 0) (A 2) φ⟫_ℂ‖ *
        ‖⟪φ, commutatorOp (A 2) (A 1) φ⟫_ℂ‖ = 0 ∧
      stdDev (A 0) φ * stdDev (A 1) φ * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hAj hμ,
      inner_commutatorOp_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{Lu1a}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem lupu_schwarz_rs_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    stdDev (A 0) φ ^ 2 * ‖complexCovariance (A 1) (A 2) φ‖ ^ 2 +
        stdDev (A 1) φ ^ 2 * ‖complexCovariance (A 2) (A 0) φ‖ ^ 2 +
        stdDev (A 2) φ ^ 2 * ‖complexCovariance (A 0) (A 1) φ‖ ^ 2 -
        2 * ‖complexCovariance (A 0) (A 1) φ * complexCovariance (A 1) (A 2) φ *
          complexCovariance (A 0) (A 2) φ‖ = 0 ∧
      stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{Lu2a}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem weak_lupu_schwarz_rs_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / 3 : ℝ) *
        (stdDev (A 0) φ ^ 2 * ‖complexCovariance (A 1) (A 2) φ‖ ^ 2 +
          stdDev (A 1) φ ^ 2 * ‖complexCovariance (A 2) (A 0) φ‖ ^ 2 +
          stdDev (A 2) φ ^ 2 * ‖complexCovariance (A 0) (A 1) φ‖ ^ 2) = 0 ∧
      stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [complexCovariance_eq_zero_of_eigenvector_left hφ hAj hμ,
      complexCovariance_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Collapse of `\label{Lu2b}` to `0 ≤ 0` when `φ` is a normalized eigenvector of one of the
three symmetric observables `A j` (`j : Fin 3`). -/
theorem weak_lupu_schwarz_hr_uncertainty_three_collapse_of_eigenvector (A : Fin 3 → H →ₗ[ℂ] H)
    (j : Fin 3) {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / 12 : ℝ) *
        (stdDev (A 0) φ ^ 2 * ‖⟪φ, commutatorOp (A 1) (A 2) φ⟫_ℂ‖ ^ 2 +
          stdDev (A 1) φ ^ 2 * ‖⟪φ, commutatorOp (A 0) (A 2) φ⟫_ℂ‖ ^ 2 +
          stdDev (A 2) φ ^ 2 * ‖⟪φ, commutatorOp (A 0) (A 1) φ⟫_ℂ‖ ^ 2) = 0 ∧
      stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 := by
  rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [inner_commutatorOp_eq_zero_of_eigenvector_left hφ hAj hμ,
      inner_commutatorOp_eq_zero_of_eigenvector_right hφ hAj hμ,
      stdDev_eq_zero_of_eigenvector hφ hAj hμ]; simp)

/-- Splitting out the `j`-th term from a sum of deviation vectors (`\label{sum1a}`):
`δ_φ (∑ i, A i) φ = δ_φ (∑ i ≠ j, A i) φ + δ_φ (A j) φ`. -/
theorem deviationOp_sum_erase {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) (φ : H) :
    deviationOp (∑ i : Fin n, A i) φ φ =
      deviationOp (∑ i ∈ Finset.univ.erase j, A i) φ φ + deviationOp (A j) φ φ := by
  rw [deviationOp_sum_fin, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),
    ← deviationOp_sum]

/-- Reduction of the sum standard deviation when `φ` is a normalized eigenvector of a symmetric
summand `A j` (`\label{DF-N1a}`):
`Δ_φ (∑ i, A i) = Δ_φ (∑ i ≠ j, A i)`. -/
theorem stdDev_sum_eq_erase_of_eigenvector {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (j : Fin n)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    stdDev (∑ i : Fin n, A i) φ = stdDev (∑ i ∈ Finset.univ.erase j, A i) φ := by
  rw [stdDev_apply, deviationOp_sum_erase, deviationOp_eq_zero_of_eigenvector hφ hAj hμ,
    add_zero, ← stdDev_apply]

/-- Variance analogue of `stdDev_sum_eq_erase_of_eigenvector`:
`Var_φ(∑ i, A i) = Var_φ(∑ i ≠ j, A i)`. -/
theorem variance_sum_eq_erase_of_eigenvector {n : ℕ} (A : Fin n → H →ₗ[ℂ] H) (j : Fin n)
    {φ : H} (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    variance (∑ i : Fin n, A i) φ = variance (∑ i ∈ Finset.univ.erase j, A i) φ := by
  rw [← stdDev_sq, stdDev_sum_eq_erase_of_eigenvector A j hφ hAj hμ, stdDev_sq]

/-- For two observables, if `φ` is a normalized eigenvector of symmetric `A₂`, then
`Δ_φ (A₁ + A₂) = Δ_φ A₁` and `Δ_φ A₂ = 0` (`\label{fi=a2}`, lines 461–463). -/
theorem stdDev_add_eq_of_eigenvector_right {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₂ : A₂.IsSymmetric) {μ : ℂ} (hμ : A₂ φ = μ • φ) :
    stdDev (A₁ + A₂) φ = stdDev A₁ φ ∧ stdDev A₂ φ = 0 := by
  have h1 : stdDev (A₁ + A₂) φ = stdDev A₁ φ := by
    rw [stdDev_apply, deviationOp_add, LinearMap.add_apply,
      deviationOp_eq_zero_of_eigenvector hφ hA₂ hμ, add_zero, ← stdDev_apply]
  exact ⟨h1, stdDev_eq_zero_of_eigenvector hφ hA₂ hμ⟩

/-- Trivialization of two-observable sum bounds `\label{Pat1}` and `\label{M12}` when `φ` is a
normalized eigenvector of symmetric `A₂`: `\label{Pat1}` reduces to `Δ_φ A₁ ≤ Δ_φ A₁` and
`\label{M12}` reduces to `(1 / 2) Var_φ(A₁) ≤ Var_φ(A₁)` (lines 464–467). -/
theorem sum_stdDev_two_collapse_of_eigenvector_right {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hφ : IsNormalizedState φ) (hA₂ : A₂.IsSymmetric) {μ : ℂ} (hμ : A₂ φ = μ • φ) :
    stdDev (A₁ + A₂) φ = stdDev A₁ φ ∧
      stdDev A₁ φ + stdDev A₂ φ = stdDev A₁ φ ∧
      (1 / 2 : ℝ) * variance (A₁ + A₂) φ = (1 / 2 : ℝ) * variance A₁ φ ∧
      variance A₁ φ + variance A₂ φ = variance A₁ φ := by
  obtain ⟨hadd, h0⟩ := stdDev_add_eq_of_eigenvector_right (A₁ := A₁) hφ hA₂ hμ
  have hvar0 : variance A₂ φ = 0 := variance_eq_zero_of_eigenvector hφ hA₂ hμ
  have hvaradd : variance (A₁ + A₂) φ = variance A₁ φ := by rw [← stdDev_sq, hadd, stdDev_sq]
  exact ⟨hadd, by rw [h0, add_zero], by rw [hvaradd], by rw [hvar0, add_zero]⟩

/-- Generalized sum uncertainty relation with one eigenvector omitted (`\label{Pat2a}`), derived
for `n ≥ 3` from `\label{Pat2}` and `\label{DF-N1a}`:
`Δ_φ (∑ i ≠ j, A i) ≤ ∑ i ≠ j, Δ_φ (A i)`. -/
theorem sum_stdDev_erase_ge_of_eigenvector {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) {φ : H}
    (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    stdDev (∑ i ∈ Finset.univ.erase j, A i) φ ≤
      ∑ i ∈ Finset.univ.erase j, stdDev (A i) φ := by
  have hpat2 := sum_stdDev_ge_stdDev_sum (by omega : 2 ≤ n) A φ
  rw [stdDev_sum_eq_erase_of_eigenvector A j hφ hAj hμ,
    ← Finset.sum_erase_add Finset.univ (fun i ↦ stdDev (A i) φ) (Finset.mem_univ j),
    stdDev_eq_zero_of_eigenvector hφ hAj hμ, add_zero] at hpat2
  exact hpat2

/-- Generalized stronger sum uncertainty relation with one eigenvector omitted (`\label{J3bb}`),
derived for `n ≥ 3` from `\label{J3b+1}` and `\label{DF-N1a}` with the exact paper factor `1 / n`:
`(1 / n) * Var_φ(∑ i ≠ j, A i) ≤ ∑ i ≠ j, Var_φ(A i)`. -/
theorem sum_variance_erase_ge_of_eigenvector {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) {φ : H}
    (hφ : IsNormalizedState φ) (hAj : (A j).IsSymmetric)
    {μ : ℂ} (hμ : A j φ = μ • φ) :
    (1 / (n : ℝ)) * variance (∑ i ∈ Finset.univ.erase j, A i) φ ≤
      ∑ i ∈ Finset.univ.erase j, variance (A i) φ := by
  have hj3b := sum_variance_ge_inv_n_variance_sum (by omega : 2 ≤ n) A φ
  rw [variance_sum_eq_erase_of_eigenvector A j hφ hAj hμ,
    ← Finset.sum_erase_add Finset.univ (fun i ↦ variance (A i) φ) (Finset.mem_univ j),
    variance_eq_zero_of_eigenvector hφ hAj hμ, add_zero] at hj3b
  exact hj3b

/-- Sharper variance sum bound on the remaining `n - 1 ≥ 2` observables (factor `1 / (n - 1)`),
valid for `3 ≤ n` without requiring an eigenvector hypothesis. -/
theorem sum_variance_erase_ge_inv_n_sub_one {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → H →ₗ[ℂ] H) (j : Fin n) (φ : H) :
    (1 / ((n : ℝ) - 1)) * variance (∑ i ∈ Finset.univ.erase j, A i) φ ≤
      ∑ i ∈ Finset.univ.erase j, variance (A i) φ := by
  let t : Finset (Fin n) := Finset.univ.erase j
  have hn2 : (2 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num : 2 < 3) hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_gt : (1 : ℝ) < (n : ℝ) - 1 := by linarith
  let p : Fin n → ℝ := fun _ ↦ ((n : ℝ) - 1)⁻¹
  have hp : ∀ i ∈ t, p i ∈ Set.Ioo (0 : ℝ) 1 := fun _ _ ↦
    ⟨inv_pos.mpr hn1_pos, inv_lt_one_of_one_lt₀ hn1_gt⟩
  have hsum : ∑ i ∈ t, p i = 1 := by
    have hcard : (t.card : ℝ) = (n : ℝ) - 1 := by simp [t, Nat.cast_sub (by omega : 1 ≤ n)]
    simp only [Finset.sum_const, nsmul_eq_mul, p, hcard, mul_inv_cancel₀ hn1_pos.ne']
  have hj := jensen_norm_sq_weights (X := H) (t := t) (p := p)
    (fun i ↦ deviationOp (A i) φ φ) hp hsum
  have hlhs : ‖∑ i ∈ t, p i • deviationOp (A i) φ φ‖ ^ 2 =
      ((n : ℝ) - 1)⁻¹ * ((1 / ((n : ℝ) - 1)) * variance (∑ i ∈ t, A i) φ) := by
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1_pos.le),
      mul_pow, ← deviationOp_sum, ← variance_apply, one_div]; ring
  have hrhs : ∑ i ∈ t, p i * ‖deviationOp (A i) φ φ‖ ^ 2 =
      ((n : ℝ) - 1)⁻¹ * ∑ i ∈ t, variance (A i) φ := by
    simp only [p, variance_apply, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hj
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hn1_pos)

private noncomputable def ketZero1 : QubitSpace 1 := ket (fun _ : Fin 1 ↦ false)
private noncomputable def ketOne1 : QubitSpace 1 := ket (fun _ : Fin 1 ↦ true)

private lemma bitFlip_zero_ketZero1 :
    bitFlip (0 : Fin 1) (fun _ : Fin 1 ↦ false) = (fun _ : Fin 1 ↦ true) := by
  ext i; fin_cases i; simp

private lemma pauliXOp_ketZero1 : pauliXOp (0 : Fin 1) ketZero1 = ketOne1 := by
  rw [ketZero1, pauliXOp_ket, bitFlip_zero_ketZero1, ketOne1]

private lemma pauliYOp_ketZero1 :
    pauliYOp (0 : Fin 1) ketZero1 = Complex.I • ketOne1 := by
  rw [ketZero1, pauliYOp_ket, bitFlip_zero_ketZero1, bitSpin_false, Complex.ofReal_one,
    mul_one, ketOne1]

private lemma pauliZOp_ketZero1 : pauliZOp (0 : Fin 1) ketZero1 = (1 : ℂ) • ketZero1 := by
  rw [ketZero1, pauliZOp_ket, bitSpin_false, Complex.ofReal_one]

/-- Concrete single-qubit witness on `QubitSpace 1` (`|0⟩` with `X₀, Y₀, Z₀`) for Section 5
eigenvector critical points: `|0⟩` is an eigenstate of `Z₀`, all three observables pairwise
fail to commute, `RS3`/`HR3` products collapse to `0`, yet the remaining sum uncertainty bounds
`\label{Pat2a}` and `\label{J3bb}` have strictly positive left- and right-hand sides. -/
theorem exists_eigenvector_critical_sum_pos_three :
    ∃ (φ : QubitSpace 1) (A : Fin 3 → QubitSpace 1 →ₗ[ℂ] QubitSpace 1),
      IsNormalizedState φ ∧ (∀ i, (A i).IsSymmetric) ∧
        (∀ i j, i ≠ j → commutatorOp (A i) (A j) ≠ 0) ∧
        A 2 φ = (1 : ℂ) • φ ∧
        0 < stdDev (A 0) φ ∧ 0 < stdDev (A 1) φ ∧ stdDev (A 2) φ = 0 ∧
        stdDev (A 0) φ ^ 2 * stdDev (A 1) φ ^ 2 * stdDev (A 2) φ ^ 2 = 0 ∧
        0 < stdDev (∑ i ∈ Finset.univ.erase (2 : Fin 3), A i) φ ∧
        0 < (1 / (3 : ℝ)) * variance (∑ i ∈ Finset.univ.erase (2 : Fin 3), A i) φ := by
  let φ : QubitSpace 1 := ketZero1
  let A : Fin 3 → QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
    ![pauliXOp (0 : Fin 1), pauliYOp (0 : Fin 1), pauliZOp (0 : Fin 1)]
  have hnorm : IsNormalizedState φ := isNormalizedState_ket _
  have hsymm : ∀ i, (A i).IsSymmetric := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact isSymmetric_pauliXOp 0
    · exact isSymmetric_pauliYOp 0
    · exact isSymmetric_pauliZOp 0
  have hncXY : commutatorOp (pauliXOp (0 : Fin 1)) (pauliYOp (0 : Fin 1)) ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪φ, T φ⟫_ℂ) h
    rw [commutatorOp_pauliXOp_pauliYOp_same, LinearMap.smul_apply, pauliZOp_ketZero1, one_smul,
      inner_smul_right, hnorm.inner_self_eq_one, mul_one, LinearMap.zero_apply,
      inner_zero_right] at hv
    norm_num [Complex.ext_iff] at hv
  have hncYZ : commutatorOp (pauliYOp (0 : Fin 1)) (pauliZOp (0 : Fin 1)) ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪ketOne1, T φ⟫_ℂ) h
    rw [commutatorOp_pauliYOp_pauliZOp_same, LinearMap.smul_apply, show φ = ketZero1 from rfl,
      pauliXOp_ketZero1, inner_smul_right, ketOne1, inner_ket_self, mul_one,
      LinearMap.zero_apply, inner_zero_right] at hv
    norm_num [Complex.ext_iff] at hv
  have hncZX : commutatorOp (pauliZOp (0 : Fin 1)) (pauliXOp (0 : Fin 1)) ≠ 0 := fun h ↦ by
    have hv := congr_arg (fun T : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 ↦ ⟪ketOne1, T φ⟫_ℂ) h
    rw [commutatorOp_pauliZOp_pauliXOp_same, LinearMap.smul_apply, show φ = ketZero1 from rfl,
      pauliYOp_ketZero1, inner_smul_right, inner_smul_right, ketOne1, inner_ket_self, mul_one,
      LinearMap.zero_apply, inner_zero_right] at hv
    norm_num [Complex.ext_iff] at hv
  have hskew {T₁ T₂ : QubitSpace 1 →ₗ[ℂ] QubitSpace 1} (h : commutatorOp T₁ T₂ ≠ 0) :
      commutatorOp T₂ T₁ ≠ 0 := fun h0 ↦ h (by rw [commutatorOp_skew, h0, neg_zero])
  have hnc : ∀ i j, i ≠ j → commutatorOp (A i) (A j) ≠ 0 := fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact hncXY | exact hncYZ | exact hncZX |
        exact hskew hncXY | exact hskew hncYZ | exact hskew hncZX
  have heig : A 2 φ = (1 : ℂ) • φ := pauliZOp_ketZero1
  have hs0 : stdDev (A 0) φ = 1 := stdDev_pauliXOp_ket 0 _
  have hs1 : stdDev (A 1) φ = 1 := stdDev_pauliYOp_ket 0 _
  have hs2 : stdDev (A 2) φ = 0 := stdDev_eq_zero_of_eigenvector hnorm (hsymm 2) heig
  have hsum_erase : (∑ i ∈ Finset.univ.erase (2 : Fin 3), A i) = A 0 + A 1 := by
    rw [show (Finset.univ.erase (2 : Fin 3)) = ({0, 1} : Finset (Fin 3)) by decide,
      Finset.sum_pair (by decide)]
  have hexp0 : expectationValue (A 0) φ = 0 := expectationValue_pauliXOp_ket 0 _
  have hexp1 : expectationValue (A 1) φ = 0 := expectationValue_pauliYOp_ket 0 _
  have hdev_sum : deviationOp (A 0 + A 1) φ φ = (1 + Complex.I : ℂ) • ketOne1 := by
    rw [deviationOp_add, LinearMap.add_apply, deviationOp_apply, deviationOp_apply,
      hexp0, hexp1, Complex.ofReal_zero, zero_smul, sub_zero, sub_zero]
    change pauliXOp 0 ketZero1 + pauliYOp 0 ketZero1 = (1 + Complex.I) • ketOne1
    rw [pauliXOp_ketZero1, pauliYOp_ketZero1, add_smul, one_smul]
  have hstd_sum_pos : 0 < stdDev (∑ i ∈ Finset.univ.erase (2 : Fin 3), A i) φ := by
    rw [hsum_erase, stdDev_apply, hdev_sum, norm_smul, ketOne1, norm_ket, mul_one, norm_pos_iff]
    norm_num [Complex.ext_iff]
  have hvar_sum_pos :
      0 < (1 / (3 : ℝ)) * variance (∑ i ∈ Finset.univ.erase (2 : Fin 3), A i) φ := by
    rw [← stdDev_sq]; exact mul_pos (by norm_num) (sq_pos_of_pos hstd_sum_pos)
  refine ⟨φ, A, hnorm, hsymm, hnc, heig, by rw [hs0]; exact zero_lt_one,
    by rw [hs1]; exact zero_lt_one, hs2, by rw [hs2]; ring, hstd_sum_pos, hvar_sum_pos⟩

end EigenvectorCriticalPoints

section OrthogonalDeviationCriticalPoints

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If two symmetric operators `A₁, A₂` have orthogonal deviation vectors in `φ`, then their
commutator expectation `⟨φ, [A₁, A₂]φ⟩` vanishes. -/
theorem orthog_deviationOp_commutatorOp_eq_zero {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric)
    (horth : ⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ = 0) :
    ⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ = 0 := by
  have hswap : ⟪deviationOp A₂ φ φ, deviationOp A₁ φ φ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  rw [← inner_deviationOp_sub_swap hA₁ hA₂ φ, horth, hswap, sub_zero]

/-- Section 5 (lines 492–495): when `δ_φ A₁ φ ⊥ δ_φ A₂ φ` with `Δ_φ A₁ > 0` and `Δ_φ A₂ > 0`,
both `C_φ(A₁, A₂)` and `⟨φ, [A₁, A₂]φ⟩` vanish (collapsing `\label{RS2}` and `\label{HR2}`
lower bounds to `0`), while the upper product `Δ_φ A₁ * Δ_φ A₂` remains strictly positive. -/
theorem orthog_deviationOp_two_collapse {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (hA₁ : A₁.IsSymmetric) (hA₂ : A₂.IsSymmetric)
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ)
    (horth : ⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ = 0) :
    complexCovariance A₁ A₂ φ = 0 ∧
      ⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ = 0 ∧
      ‖complexCovariance A₁ A₂ φ‖ = 0 ∧
      (1 / 2 : ℝ) * ‖⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ‖ = 0 ∧
      0 < stdDev A₁ φ * stdDev A₂ φ := by
  have hC : complexCovariance A₁ A₂ φ = 0 := by rw [complexCovariance_apply, horth]
  have hcomm : ⟪φ, commutatorOp A₁ A₂ φ⟫_ℂ = 0 :=
    orthog_deviationOp_commutatorOp_eq_zero hA₁ hA₂ horth
  exact ⟨hC, hcomm, by rw [hC, norm_zero], by rw [hcomm, norm_zero, mul_zero], mul_pos h₁ h₂⟩

/-- Section 5 (lines 496–498): when `δ_φ A₁ φ ⊥ δ_φ A₂ φ`, the upper bound of `\label{B1a}`
reduces to the weakened Buzano form `Δ_φ A₁ * Δ_φ A₂ * (Δ_φ A₃)²`. -/
theorem buzano_orthog_pair_left (A₁ A₂ A₃ : H →ₗ[ℂ] H) (φ : H)
    (horth : ⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ = 0) :
    (stdDev A₁ φ * stdDev A₂ φ + ‖complexCovariance A₁ A₂ φ‖) * stdDev A₃ φ ^ 2 =
      stdDev A₁ φ * stdDev A₂ φ * stdDev A₃ φ ^ 2 := by
  rw [complexCovariance_apply, horth, norm_zero, add_zero]

/-- Section 5 (lines 498–502): when `δ_φ A₂ φ ⊥ δ_φ A₃ φ` or `δ_φ A₁ φ ⊥ δ_φ A₃ φ` with
`Δ_φ Aᵢ > 0`, the lower bound of `\label{B1a}` collapses to `0` while the upper bound is `> 0`. -/
theorem buzano_orthog_pair_collapse {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (horth : ⟪deviationOp A₂ φ φ, deviationOp A₃ φ φ⟫_ℂ = 0 ∨
      ⟪deviationOp A₁ φ φ, deviationOp A₃ φ φ⟫_ℂ = 0) :
    2 * ‖complexCovariance A₁ A₃ φ * complexCovariance A₃ A₂ φ‖ = 0 ∧
      0 < (stdDev A₁ φ * stdDev A₂ φ + ‖complexCovariance A₁ A₂ φ‖) * stdDev A₃ φ ^ 2 := by
  refine ⟨?_, mul_pos (add_pos_of_pos_of_nonneg (mul_pos h₁ h₂) (norm_nonneg _))
    (sq_pos_of_pos h₃)⟩
  rcases horth with h23 | h13
  · have h32 : complexCovariance A₃ A₂ φ = 0 := by
      rw [← complexCovariance_conj_swap, complexCovariance_apply, h23, map_zero]
    rw [h32, mul_zero, norm_zero, mul_zero]
  · have hc13 : complexCovariance A₁ A₃ φ = 0 := by rw [complexCovariance_apply, h13]
    rw [hc13, zero_mul, norm_zero, mul_zero]

/-- Section 5 (lines 503–515): if any one of the pairs `(A₁, A₂)`, `(A₂, A₃)`, or `(A₁, A₃)`
has orthogonal deviations in `φ` while the other two covariances are nonzero and `0 < Δ_φ Aᵢ`,
then the triple product term vanishes and the lower bounds in `\label{Lu1a}` and `\label{Lu2a}`
remain strictly positive. -/
theorem lupu_schwarz_orthog_pair_pos {A₁ A₂ A₃ : H →ₗ[ℂ] H} {φ : H}
    (h₁ : 0 < stdDev A₁ φ) (h₂ : 0 < stdDev A₂ φ) (h₃ : 0 < stdDev A₃ φ)
    (horth :
      (⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ = 0 ∧
        complexCovariance A₂ A₃ φ ≠ 0 ∧ complexCovariance A₁ A₃ φ ≠ 0) ∨
      (⟪deviationOp A₂ φ φ, deviationOp A₃ φ φ⟫_ℂ = 0 ∧
        complexCovariance A₁ A₂ φ ≠ 0 ∧ complexCovariance A₁ A₃ φ ≠ 0) ∨
      (⟪deviationOp A₁ φ φ, deviationOp A₃ φ φ⟫_ℂ = 0 ∧
        complexCovariance A₁ A₂ φ ≠ 0 ∧ complexCovariance A₂ A₃ φ ≠ 0)) :
    2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
          complexCovariance A₁ A₃ φ‖ = 0 ∧
      (stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 -
        2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
          complexCovariance A₁ A₃ φ‖ =
        stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
          stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
          stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2) ∧
      0 < stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 -
        2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
          complexCovariance A₁ A₃ φ‖ ∧
      0 < (1 / 3 : ℝ) * (stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2) ∧
      0 < stdDev A₁ φ ^ 2 * stdDev A₂ φ ^ 2 * stdDev A₃ φ ^ 2 := by
  have hprod_pos := mul_pos (mul_pos (sq_pos_of_pos h₁) (sq_pos_of_pos h₂)) (sq_pos_of_pos h₃)
  have hconj {X Y : H →ₗ[ℂ] H} (h : complexCovariance X Y φ ≠ 0) :
      complexCovariance Y X φ ≠ 0 :=
    fun h0 ↦ h (by rw [← complexCovariance_conj_swap, h0, map_zero])
  have hp {X Y Z : H →ₗ[ℂ] H} (hZ : 0 < stdDev Z φ) (hXY : complexCovariance X Y φ ≠ 0) :
      0 < stdDev Z φ ^ 2 * ‖complexCovariance X Y φ‖ ^ 2 :=
    mul_pos (sq_pos_of_pos hZ) (sq_pos_of_pos (norm_pos_iff.mpr hXY))
  have hcore : 2 * ‖complexCovariance A₁ A₂ φ * complexCovariance A₂ A₃ φ *
        complexCovariance A₁ A₃ φ‖ = 0 ∧
      0 < stdDev A₁ φ ^ 2 * ‖complexCovariance A₂ A₃ φ‖ ^ 2 +
        stdDev A₂ φ ^ 2 * ‖complexCovariance A₃ A₁ φ‖ ^ 2 +
        stdDev A₃ φ ^ 2 * ‖complexCovariance A₁ A₂ φ‖ ^ 2 := by
    rcases horth with ⟨h012, h23, h13⟩ | ⟨h023, h12, h13⟩ | ⟨h013, h12, h23⟩
    · have h12 : complexCovariance A₁ A₂ φ = 0 := by rw [complexCovariance_apply, h012]
      exact ⟨by rw [h12]; simp,
        add_pos_of_pos_of_nonneg (add_pos (hp h₁ h23) (hp h₂ (hconj h13))) (by positivity)⟩
    · have h23 : complexCovariance A₂ A₃ φ = 0 := by rw [complexCovariance_apply, h023]
      exact ⟨by rw [h23]; simp,
        add_pos (add_pos_of_nonneg_of_pos (by positivity) (hp h₂ (hconj h13))) (hp h₃ h12)⟩
    · have h13 : complexCovariance A₁ A₃ φ = 0 := by rw [complexCovariance_apply, h013]
      exact ⟨by rw [h13]; simp,
        add_pos (add_pos_of_pos_of_nonneg (hp h₁ h23) (by positivity)) (hp h₃ h12)⟩
  obtain ⟨ht, hpos⟩ := hcore
  exact ⟨ht, by rw [ht, sub_zero], by rw [ht, sub_zero]; exact hpos,
    mul_pos (by norm_num) hpos, hprod_pos⟩

/-- Section 5 (lines 521–528): when `δ_φ A₁ φ ⊥ δ_φ A₂ φ`, variances add under operator sum
(`Var_φ(A₁ + A₂) = Var_φ(A₁) + Var_φ(A₂)`), so squaring `\label{Pat1}` reduces to
`2 * (Δ_φ A₁ * Δ_φ A₂) ≥ 0` and `\label{M12}` reduces to
`(1 / 2) * (Var_φ(A₁) + Var_φ(A₂)) ≥ 0`. -/
theorem sum_uncertainty_two_orthog {A₁ A₂ : H →ₗ[ℂ] H} {φ : H}
    (horth : ⟪deviationOp A₁ φ φ, deviationOp A₂ φ φ⟫_ℂ = 0) :
    variance (A₁ + A₂) φ = variance A₁ φ + variance A₂ φ ∧
      stdDev (A₁ + A₂) φ ^ 2 = stdDev A₁ φ ^ 2 + stdDev A₂ φ ^ 2 ∧
      (stdDev A₁ φ + stdDev A₂ φ) ^ 2 - stdDev (A₁ + A₂) φ ^ 2 =
        2 * (stdDev A₁ φ * stdDev A₂ φ) ∧
      variance A₁ φ + variance A₂ φ - (1 / 2 : ℝ) * variance (A₁ + A₂) φ =
        (1 / 2 : ℝ) * (variance A₁ φ + variance A₂ φ) := by
  have hvar : variance (A₁ + A₂) φ = variance A₁ φ + variance A₂ φ := by
    rw [variance_apply, variance_apply, variance_apply, deviationOp_add, LinearMap.add_apply,
      sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hsq : stdDev (A₁ + A₂) φ ^ 2 = stdDev A₁ φ ^ 2 + stdDev A₂ φ ^ 2 := by
    simpa only [stdDev_sq] using hvar
  exact ⟨hvar, hsq, by rw [hsq]; ring, by rw [hvar]; ring⟩

private noncomputable def orthMat0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0

private noncomputable def orthMat1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 2 => 1 | 2, 0 => 1 | _, _ => 0

private noncomputable def orthMat2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => 1 | 2, 0 => 1 | 1, 1 => 1 | _, _ => 0

private lemma orthMat_isHermitian :
    orthMat0.IsHermitian ∧ orthMat1.IsHermitian ∧ orthMat2.IsHermitian := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> simp [orthMat0, orthMat1, orthMat2]

/-- Concrete three-dimensional witness on `EuclideanSpace ℂ (Fin 3)` for Section 5
orthogonal-deviation critical points: all three symmetric observables pairwise fail to commute,
`φ` is not an eigenvector of any of them (`0 < Δ_φ Aᵢ`), the first pair has orthogonal
deviations (`C_φ(A₀, A₁) = 0`), while `C_φ(A₀, A₂) ≠ 0` and `C_φ(A₁, A₂) ≠ 0`, so `\label{Pat2}`,
`\label{J3b+1}`, and `\label{Lu1a}` all retain strictly positive lower bounds. -/
theorem exists_orthog_pair_sum_pos_three :
    ∃ (φ : EuclideanSpace ℂ (Fin 3))
      (A : Fin 3 → EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)),
      IsNormalizedState φ ∧ (∀ i, (A i).IsSymmetric) ∧
        (∀ i j, i ≠ j → commutatorOp (A i) (A j) ≠ 0) ∧
        (∀ i, 0 < stdDev (A i) φ) ∧
        (∀ i, ¬ ∃ μ : ℂ, A i φ = μ • φ) ∧
        ⟪deviationOp (A 0) φ φ, deviationOp (A 1) φ φ⟫_ℂ = 0 ∧
        complexCovariance (A 0) (A 1) φ = 0 ∧
        complexCovariance (A 0) (A 2) φ ≠ 0 ∧
        complexCovariance (A 1) (A 2) φ ≠ 0 ∧
        0 < stdDev (∑ i : Fin 3, A i) φ ∧
        0 < (1 / (3 : ℝ)) * variance (∑ i : Fin 3, A i) φ ∧
        0 < stdDev (A 0) φ ^ 2 * ‖complexCovariance (A 1) (A 2) φ‖ ^ 2 +
          stdDev (A 1) φ ^ 2 * ‖complexCovariance (A 2) (A 0) φ‖ ^ 2 +
          stdDev (A 2) φ ^ 2 * ‖complexCovariance (A 0) (A 1) φ‖ ^ 2 -
          2 * ‖complexCovariance (A 0) (A 1) φ * complexCovariance (A 1) (A 2) φ *
            complexCovariance (A 0) (A 2) φ‖ := by
  let φ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let A₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := orthMat0.toEuclideanLin
  let A₁ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := orthMat1.toEuclideanLin
  let A₂ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := orthMat2.toEuclideanLin
  let A : Fin 3 → EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3) := ![A₀, A₁, A₂]
  have hnorm : IsNormalizedState φ := by simp [isNormalizedState_iff, φ]
  have hsymm : ∀ i, (A i).IsSymmetric := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr orthMat_isHermitian.1
    · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr orthMat_isHermitian.2.1
    · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr orthMat_isHermitian.2.2
  have hcol (M : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) (v : EuclideanSpace ℂ (Fin 3))
      (hv : ∀ i, M i j = v.ofLp i) : M.toEuclideanLin (EuclideanSpace.single j 1) = v := by
    ext i; simp [Matrix.toLpLin_apply, hv i]
  have hA₀φ : A₀ φ = e1 := hcol _ 0 _ (fun i ↦ by fin_cases i <;> simp [orthMat0, e1])
  have hA₀e1 : A₀ e1 = φ := hcol _ 1 _ (fun i ↦ by fin_cases i <;> simp [orthMat0, φ])
  have hA₀e2 : A₀ e2 = 0 := hcol _ 2 _ (fun i ↦ by fin_cases i <;> simp [orthMat0])
  have hA₁φ : A₁ φ = e2 := hcol _ 0 _ (fun i ↦ by fin_cases i <;> simp [orthMat1, e2])
  have hA₁e1 : A₁ e1 = 0 := hcol _ 1 _ (fun i ↦ by fin_cases i <;> simp [orthMat1])
  have hA₂φ : A₂ φ = e1 + e2 := hcol _ 0 _ (fun i ↦ by fin_cases i <;> simp [orthMat2, e1, e2])
  have hA₂e1 : A₂ e1 = φ + e1 := hcol _ 1 _ (fun i ↦ by fin_cases i <;> simp [orthMat2, φ, e1])
  have he1_ne : e1 ≠ 0 := fun h ↦ by have := congr_arg norm h; simp [e1] at this
  have he2_ne : e2 ≠ 0 := fun h ↦ by have := congr_arg norm h; simp [e2] at this
  have hnc01 : commutatorOp A₀ A₁ ≠ 0 := fun h ↦ he2_ne <| by
    have hv := congr_arg (fun T ↦ T e1) h
    rw [commutatorOp_apply, LinearMap.zero_apply, hA₁e1, map_zero, hA₀e1, hA₁φ,
      zero_sub, neg_eq_zero] at hv; exact hv
  have hnc02 : commutatorOp A₀ A₂ ≠ 0 := fun h ↦ he1_ne <| by
    have hv := congr_arg (fun T ↦ T φ) h
    rw [commutatorOp_apply, LinearMap.zero_apply, hA₂φ, map_add, hA₀e1, hA₀e2, add_zero,
      hA₀φ, hA₂e1, sub_add_cancel_left, neg_eq_zero] at hv; exact hv
  have hnc12 : commutatorOp A₁ A₂ ≠ 0 := fun h ↦ he2_ne <| by
    have hv := congr_arg (fun T ↦ T e1) h
    rw [commutatorOp_apply, LinearMap.zero_apply, hA₂e1, map_add, hA₁φ, hA₁e1, add_zero,
      map_zero, sub_zero] at hv; exact hv
  have hskew {T₁ T₂ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)}
      (h : commutatorOp T₁ T₂ ≠ 0) : commutatorOp T₂ T₁ ≠ 0 :=
    fun h0 ↦ h (by rw [commutatorOp_skew, h0, neg_zero])
  have hnc : ∀ i j, i ≠ j → commutatorOp (A i) (A j) ≠ 0 := fun i j hij ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact hnc01 | exact hnc02 | exact hnc12 |
        exact hskew hnc01 | exact hskew hnc02 | exact hskew hnc12
  have he01 : ⟪φ, e1⟫_ℂ = 0 := by simp [φ, e1, EuclideanSpace.inner_single_left]
  have he02 : ⟪φ, e2⟫_ℂ = 0 := by simp [φ, e2, EuclideanSpace.inner_single_left]
  have he12 : ⟪e1, e2⟫_ℂ = 0 := by simp [e1, e2, EuclideanSpace.inner_single_left]
  have hd0 : deviationOp (A 0) φ φ = e1 := by
    rw [show A 0 = A₀ from rfl, deviationOp_apply, expectationValue_apply, hA₀φ, he01]; simp
  have hd1 : deviationOp (A 1) φ φ = e2 := by
    rw [show A 1 = A₁ from rfl, deviationOp_apply, expectationValue_apply, hA₁φ, he02]; simp
  have hd2 : deviationOp (A 2) φ φ = e1 + e2 := by
    rw [show A 2 = A₂ from rfl, deviationOp_apply, expectationValue_apply, hA₂φ,
      inner_add_right, he01, he02]; simp
  have hsd2_pos : 0 < stdDev (A 2) φ := by
    rw [stdDev_apply, hd2, norm_pos_iff]
    exact fun h ↦ by
      have hv := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 1) h; simp [e1, e2] at hv
  have hsd_pos : ∀ i, 0 < stdDev (A i) φ := fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    · simp [stdDev_apply, hd0, e1]
    · simp [stdDev_apply, hd1, e2]
    · exact hsd2_pos
  have hnot_eig : ∀ i, ¬ ∃ μ : ℂ, A i φ = μ • φ := fun i ↦
    (stdDev_pos_iff_not_eigenvector hnorm (hsymm i)).mp (hsd_pos i)
  have horth01 : ⟪deviationOp (A 0) φ φ, deviationOp (A 1) φ φ⟫_ℂ = 0 := by rw [hd0, hd1, he12]
  have hC01 : complexCovariance (A 0) (A 1) φ = 0 := by rw [complexCovariance_apply, horth01]
  have hC02 : complexCovariance (A 0) (A 2) φ ≠ 0 := by
    rw [complexCovariance_apply, hd0, hd2, inner_add_right, he12, add_zero]; simp [e1]
  have hC12 : complexCovariance (A 1) (A 2) φ ≠ 0 := by
    have he21 : ⟪e2, e1⟫_ℂ = 0 := by rw [← inner_conj_symm, he12, map_zero]
    rw [complexCovariance_apply, hd1, hd2, inner_add_right, he21, zero_add]; simp [e2]
  have hsum_dev : deviationOp (∑ i : Fin 3, A i) φ φ = (2 : ℂ) • (e1 + e2) := by
    rw [deviationOp_sum_fin, Fin.sum_univ_three, hd0, hd1, hd2, two_smul]
  have hsum_std_pos : 0 < stdDev (∑ i : Fin 3, A i) φ := by
    rw [stdDev_apply, hsum_dev, norm_smul, ← hd2, ← stdDev_apply]
    exact mul_pos (by norm_num) hsd2_pos
  have hsum_var_pos : 0 < (1 / (3 : ℝ)) * variance (∑ i : Fin 3, A i) φ := by
    rw [← stdDev_sq]; exact mul_pos (by norm_num) (sq_pos_of_pos hsum_std_pos)
  have hlu1a := (lupu_schwarz_orthog_pair_pos (hsd_pos 0) (hsd_pos 1) (hsd_pos 2)
    (Or.inl ⟨horth01, hC12, hC02⟩)).2.2.1
  exact ⟨φ, A, hnorm, hsymm, hnc, hsd_pos, hnot_eig, horth01, hC01, hC02, hC12,
    hsum_std_pos, hsum_var_pos, hlu1a⟩

end OrthogonalDeviationCriticalPoints

end Papers.arxiv_2604_12410
