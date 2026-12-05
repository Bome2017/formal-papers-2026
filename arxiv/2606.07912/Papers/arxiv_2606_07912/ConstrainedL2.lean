module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07912.Basic
public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Constrained L²-Optimal Polynomial Chaos Expansions

Formalizes the constrained `L²` polynomial chaos approximation problem from Section 2
(`\label{sec:conL2}`, lines 78–275) of Deshpande–Bhattacharya (`arXiv:2606.07912v1`,
`acc2026_v2.tex`):

* Canonical library bridges connecting the polynomial chaos basis cardinality to
  `Finsupp.totalDegFinset`, the covariance matrix `covMatrix` to Mathlib's `covariance` and
  `TauCeti.covMatrix`, the basis expectation vector `E[Φ] = [1, 0, ..., 0]ᵀ`, and the centered
  cross-moment interpretation of `galerkinCrossMatrix`.
* The `L²` residual cost `l2ErrorSq` and error covariance matrix `errorCovMatrix`, the trace
  identity `l2ErrorSq = (errorCovMatrix).trace`, the mean-matched block expansion, exact costs
  `J_GP` and `J_U`, and the Pythagorean excess identity
  `J_U - J_GP = ‖L * U - R * W₁⁻¹/²‖_F ^ 2`.
* The global constrained `L²` optimizer `constrainedL2Coeff` (using `Lᵀ` in the weighted
  Procrustes objective without requiring invertibility of `L`), together with the exactness of
  the inverse-weighted `L⁻¹` formula in isotropic (`Lᵀ * L = c • 1`) and scalar (`n = 1`)
  regimes and a `2 × 2` witness demonstrating strict suboptimality of `L⁻¹` for general
  lower-triangular `L`.

## Main declarations

* `pceBasisCount_eq_card_totalDegFinset`, `covMatrix_apply_eq_covariance`,
  `covMatrix_eq_tauCeti_covMatrix_map`, `expectVec_basis_eq_single_zero`,
  `galerkinCrossMatrix_eq_centered`
* `l2ErrorSq`, `errorCovMatrix`, `l2ErrorSq_eq_trace_errorCovMatrix`,
  `covMatrix_pcEval_block`, `errorCovMatrix_pcCoeffMatrix_mean_eq`,
  `l2ErrorSq_galerkinCoeff_eq`, `l2ErrorSq_stiefel_eq`,
  `l2ErrorSq_stiefel_sub_galerkinCoeff_eq_trace`, `l2ErrorSq_stiefel_sub_galerkinCoeff_eq`,
  `l2ErrorSq_galerkinCoeff_le_stiefel`
* `constrainedL2Stiefel`, `constrainedL2Coeff`, `constrainedL2Stiefel_mul_transpose`,
  `constrainedL2Coeff_momentExact`, `constrainedL2Coeff_optimal`
* `paperConstrainedL2Stiefel`, `paperConstrainedL2Coeff`, `paperConstrainedL2Coeff_momentExact`,
  `paperConstrainedL2Coeff_momentExact_of_iso`, `paperConstrainedL2Coeff_optimal_of_iso`,
  `paperConstrainedL2Coeff_optimal_scalar`, `paperConstrainedL2Stiefel_suboptimal_witness`

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`), Section 2
(`\label{sec:conL2}`, lines 78–275):
* Basis count and `E[Φ]` (`lines 91, 108`): `pceBasisCount_eq_card_totalDegFinset`,
  `expectVec_basis_eq_single_zero`.
* Surrogate covariance and constrained `L²` optimization problem (`\eqn{gp:covFhat}`,
  `\eqn{QCopt}`–`\eqn{nonConvex1}`, lines 142, 204–229): `covMatrix_pcEval_block`, `l2ErrorSq`,
  `errorCovMatrix`, `l2ErrorSq_eq_trace_errorCovMatrix`, `errorCovMatrix_pcCoeffMatrix_mean_eq`.
* Cost comparison `J_U - J_GP` (`\eqn{gp:U>GP}`, lines 250–275):
  `l2ErrorSq_galerkinCoeff_eq`, `l2ErrorSq_stiefel_eq`,
  `l2ErrorSq_stiefel_sub_galerkinCoeff_eq`, `l2ErrorSq_galerkinCoeff_le_stiefel`.
* Theorem 2 (`\label{thm:bestL2}`, lines 236–274): `constrainedL2Coeff_optimal` (weighted
  Procrustes `Lᵀ` formulation) and `paperConstrainedL2Coeff_momentExact_of_iso` /
  `paperConstrainedL2Coeff_optimal_of_iso` / `paperConstrainedL2Coeff_optimal_scalar` (exactness
  and optimality of the `L⁻¹` formula when `Lᵀ * L = c • 1`).

## Formalization Notes

In `acc2026_v2.tex` (`arXiv:2606.07912v1`), Theorem 2 (`\label{thm:bestL2}`, lines 236–274)
projects `U_GP := L⁻¹ * R * W₁⁻¹/²` onto the Stiefel manifold `U * Uᵀ = I_n` via its SVD to
solve `\eqn{QCopt}`/`\eqn{nonConvex1}`. Minimizing
`‖L * U - R * W₁⁻¹/²‖_F^2 = ‖L‖_F^2 + ‖R * W₁⁻¹/²‖_F^2 - 2 * tr((Lᵀ * R * W₁⁻¹/²) * Uᵀ)`
is the weighted orthogonal Procrustes problem, whose trace maximizer is the polar factor of
`Lᵀ * R * W₁⁻¹/²` rather than `L⁻¹ * R * W₁⁻¹/²`. The two formulas coincide whenever
`Lᵀ * L = c • 1` (`c > 0`, including `n = 1`), whereas
`paperConstrainedL2Stiefel_suboptimal_witness` gives an explicit lower-triangular `2 × 2`
witness where `L⁻¹ * R * W₁⁻¹/²` is strictly suboptimal.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory PaperLib ProbabilityTheory
open scoped Matrix InnerProductSpace

/-! ### 1. Canonical Library Bridges -/

section Bridges

/-- Total-degree multi-index basis count identity
`(d + κ)! = |totalDegFinset (Fin d) κ| * d! * κ!` giving the cardinality of the `d`-variate
polynomial basis of total degree at most `κ`. -/
theorem pceBasisCount_eq_card_totalDegFinset (d κ : ℕ) :
    (Finsupp.totalDegFinset (Fin d) κ).card * (Nat.factorial d * Nat.factorial κ) =
      Nat.factorial (d + κ) := by
  rw [Finsupp.card_totalDegFinset_fin, pceBasisCount_mul_factorial]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Each entry of `covMatrix μ f` equals Mathlib's `ProbabilityTheory.covariance` of the
corresponding coordinate random variables. -/
theorem covMatrix_apply_eq_covariance (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ)
    (k l : Fin n) :
    covMatrix μ f k l = cov[fun ω ↦ f ω k, fun ω ↦ f ω l; μ] := by
  rw [covMatrix_apply]
  simp only [expectVec_apply]
  rfl

/-- For a square-integrable vector random variable `f : Ω → Fin n → ℝ`, `covMatrix μ f` agrees
with `TauCeti.covMatrix` of the pushforward law on `EuclideanSpace ℝ (Fin n)`. -/
theorem covMatrix_eq_tauCeti_covMatrix_map (μ : Measure Ω) {n : ℕ} (f : Ω → Fin n → ℝ)
    (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    covMatrix μ f = TauCeti.covMatrix (μ.map (fun ω ↦ WithLp.toLp 2 (f ω))) := by
  have hf_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (f ω)) μ :=
    (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun k ↦ (hf k).aestronglyMeasurable.aemeasurable)
  ext k l
  rw [TauCeti.covMatrix_apply, covMatrix_apply_eq_covariance]
  have hk_aesm :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z k)
        (μ.map (fun ω ↦ WithLp.toLp 2 (f ω))) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).aestronglyMeasurable
  have hl_aesm :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z l)
        (μ.map (fun ω ↦ WithLp.toLp 2 (f ω))) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).aestronglyMeasurable
  exact (ProbabilityTheory.covariance_map_fun hk_aesm hl_aesm hf_meas).symm

private lemma integral_basis_succ_eq_zero (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (i : Fin N) :
    ∫ ω, φ i.succ ω ∂μ = 0 := by
  have horth := hφ_orth 0 i.succ (Fin.succ_ne_zero i).symm
  simpa only [hφ0, one_mul] using horth

/-- Every non-constant orthogonal basis polynomial has zero mean under `μ`, so the basis
expectation vector satisfies `E[Φ] = [1, 0, ..., 0]ᵀ`. -/
theorem expectVec_basis_eq_single_zero (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0) :
    expectVec μ (fun ω i ↦ φ i ω) = Pi.single 0 1 := by
  ext i
  rw [expectVec_apply]
  induction i using Fin.cases with
  | zero =>
    simp [hφ0, Measure.real]
  | succ j =>
    rw [integral_basis_succ_eq_zero μ φ hφ0 hφ_orth j, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

/-- Since `E[φ_{i+1}] = 0`, the cross-moment matrix `R = E[f Φ₁ᵀ]` agrees with the centered
cross-covariance matrix `E[(f - E[f]) Φ₁ᵀ]`. -/
theorem galerkinCrossMatrix_eq_centered (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    galerkinCrossMatrix μ φ f =
      Matrix.of fun k (i : Fin N) ↦ ∫ ω, (f ω k - expectVec μ f k) * φ i.succ ω ∂μ := by
  ext k i
  rw [galerkinCrossMatrix_apply, Matrix.of_apply]
  have hint1 : Integrable (fun ω ↦ f ω k * φ i.succ ω) μ :=
    (hf k).integrable_mul (hφ_lp i.succ)
  have hint2 : Integrable (fun ω ↦ expectVec μ f k * φ i.succ ω) μ :=
    ((hφ_lp i.succ).integrable one_le_two).const_mul _
  simp_rw [sub_mul]
  rw [integral_sub hint1 hint2, integral_const_mul,
    integral_basis_succ_eq_zero μ φ hφ0 hφ_orth i, mul_zero, sub_zero]

end Bridges

/-! ### 2. Constrained L² Residual Cost and Comparison with Galerkin Projection -/

section ResidualCost

open scoped Matrix.Norms.Frobenius

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean squared `L²` residual error `E[‖f - F Φ‖₂^2]` of a truncated polynomial chaos surrogate
`pcEval φ F` relative to `f` under `μ`. -/
noncomputable def l2ErrorSq (μ : Measure Ω) {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) : ℝ :=
  ∫ ω, ∑ k : Fin n, (f ω k - pcEval φ F ω k) ^ 2 ∂μ

/-- Definitional formula for `l2ErrorSq`. -/
theorem l2ErrorSq_def (μ : Measure Ω) {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    l2ErrorSq μ φ f F = ∫ ω, ∑ k : Fin n, (f ω k - pcEval φ F ω k) ^ 2 ∂μ := by rfl

/-- Residual second-moment matrix `E[e eᵀ]` of the approximation error `e = f - F Φ`. -/
noncomputable def errorCovMatrix (μ : Measure Ω) {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  secondMomentMatrix μ (fun ω k ↦ f ω k - pcEval φ F ω k)

/-- Definitional formula for `errorCovMatrix`. -/
theorem errorCovMatrix_def (μ : Measure Ω) {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    errorCovMatrix μ φ f F = secondMomentMatrix μ (fun ω k ↦ f ω k - pcEval φ F ω k) := by rfl

/-- Entrywise formula for `errorCovMatrix`. -/
@[simp, grind =]
theorem errorCovMatrix_apply (μ : Measure Ω) {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ)
    (f : Ω → Fin n → ℝ) (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (k l : Fin n) :
    errorCovMatrix μ φ f F k l =
      ∫ ω, (f ω k - pcEval φ F ω k) * (f ω l - pcEval φ F ω l) ∂μ := by
  rw [errorCovMatrix_def, secondMomentMatrix_apply]

private lemma memLp_pcEval_sub (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) (k : Fin n) :
    MemLp (fun ω ↦ f ω k - pcEval φ F ω k) 2 μ :=
  (hf k).sub (memLp_pcEval μ φ hφ_lp F k)

/-- Trace identity relating the mean squared `L²` residual error to the trace of the residual
second-moment matrix. -/
theorem l2ErrorSq_eq_trace_errorCovMatrix (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ) :
    l2ErrorSq μ φ f F = (errorCovMatrix μ φ f F).trace := by
  have hint : ∀ k : Fin n, Integrable (fun ω ↦ (f ω k - pcEval φ F ω k) ^ 2) μ := fun k ↦ by
    have hl := memLp_pcEval_sub μ φ hφ_lp f hf F k
    simp_rw [sq]
    exact hl.integrable_mul hl
  rw [l2ErrorSq_def, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [errorCovMatrix_apply]
  simp_rw [sq]

private lemma memLp_tailEval (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (F₁ : Matrix (Fin n) (Fin N) ℝ) (k : Fin n) :
    MemLp (fun ω ↦ ∑ i : Fin N, F₁ k i * φ i.succ ω) 2 μ := by
  have hsum : ∀ s : Finset (Fin N), MemLp (fun ω ↦ ∑ i ∈ s, F₁ k i * φ i.succ ω) 2 μ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp_rw [Finset.sum_cons]
      exact ((hφ_lp i.succ).const_mul (F₁ k i)).add ih
  exact hsum Finset.univ

private lemma integral_centered_mul_tail (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F₁ : Matrix (Fin n) (Fin N) ℝ) (k l : Fin n) :
    ∫ ω, (f ω k - expectVec μ f k) * (∑ i : Fin N, F₁ l i * φ i.succ ω) ∂μ =
      (galerkinCrossMatrix μ φ f * F₁ᵀ) k l := by
  have hrew :
      (fun ω ↦ (f ω k - expectVec μ f k) * (∑ i : Fin N, F₁ l i * φ i.succ ω)) =
        fun ω ↦ ∑ i : Fin N, F₁ l i * ((f ω k - expectVec μ f k) * φ i.succ ω) := by
    ext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint : ∀ i : Fin N,
      Integrable (fun ω ↦ F₁ l i * ((f ω k - expectVec μ f k) * φ i.succ ω)) μ := fun i ↦ by
    have h1 : Integrable (fun ω ↦ f ω k * φ i.succ ω) μ :=
      (hf k).integrable_mul (hφ_lp i.succ)
    have h2 : Integrable (fun ω ↦ expectVec μ f k * φ i.succ ω) μ :=
      ((hφ_lp i.succ).integrable one_le_two).const_mul _
    simpa only [sub_mul, Pi.sub_apply] using (h1.sub h2).const_mul (F₁ l i)
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦ hint i, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, Matrix.transpose_apply,
    galerkinCrossMatrix_eq_centered μ φ hφ0 hφ_lp hφ_orth f hf, Matrix.of_apply]
  ring

/-- Covariance matrix of a partitioned PCE surrogate `pcEval φ (pcCoeffMatrix f₀ F₁)`: when
`φ 0 = 1` and `φ` is orthogonal under `μ`,
`covMatrix μ (pcEval φ (pcCoeffMatrix f₀ F₁)) = F₁ * W₁ * F₁ᵀ`. -/
theorem covMatrix_pcEval_block (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f₀ : Fin n → ℝ) (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    covMatrix μ (pcEval φ (pcCoeffMatrix f₀ F₁)) = F₁ * reducedGramMatrix μ φ * F₁ᵀ := by
  rw [covMatrix_eq_secondMoment_sub μ _ (memLp_pcEval μ φ hφ_lp _),
    expectVec_pcEval μ φ hφ0 hφ_lp hφ_orth f₀ F₁,
    secondMomentMatrix_pcEval_block μ φ hφ0 hφ_lp hφ_orth f₀ F₁,
    add_sub_cancel_left]

/-- Block expansion of the residual second-moment matrix for a mean-matched PCE coefficient
matrix `F = [E[f], F₁]`. -/
theorem errorCovMatrix_pcCoeffMatrix_mean_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (F₁ : Matrix (Fin n) (Fin N) ℝ) :
    errorCovMatrix μ φ f (pcCoeffMatrix (expectVec μ f) F₁) =
      covMatrix μ f - F₁ * (galerkinCrossMatrix μ φ f)ᵀ -
        galerkinCrossMatrix μ φ f * F₁ᵀ + F₁ * reducedGramMatrix μ φ * F₁ᵀ := by
  let g : Ω → Fin n → ℝ := fun ω k ↦ f ω k - expectVec μ f k
  let h : Ω → Fin n → ℝ := fun ω k ↦ ∑ i : Fin N, F₁ k i * φ i.succ ω
  have hg_lp : ∀ k, MemLp (fun ω ↦ g ω k) 2 μ := fun k ↦ (hf k).sub (memLp_const _)
  have hh_lp : ∀ k, MemLp (fun ω ↦ h ω k) 2 μ := fun k ↦ memLp_tailEval μ φ hφ_lp F₁ k
  have herr_eq : ∀ ω k,
      f ω k - pcEval φ (pcCoeffMatrix (expectVec μ f) F₁) ω k = g ω k - h ω k := by
    intro ω k
    rw [pcEval_apply, Fin.sum_univ_succ, pcCoeffMatrix_zero, hφ0, mul_one]
    simp only [pcCoeffMatrix_succ, g, h]
    ring
  have hh_sec : ∀ k l : Fin n,
      (∫ ω, h ω k * h ω l ∂μ) = (F₁ * reducedGramMatrix μ φ * F₁ᵀ) k l := by
    intro k l
    have h_eq : ∀ ω m, h ω m = pcEval φ (pcCoeffMatrix (fun _ : Fin n ↦ 0) F₁) ω m := by
      intro ω m
      rw [pcEval_apply, Fin.sum_univ_succ, pcCoeffMatrix_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pcCoeffMatrix_succ]
    have hblk :=
      secondMomentMatrix_pcEval_block μ φ hφ0 hφ_lp hφ_orth (fun _ : Fin n ↦ 0) F₁
    have hkl := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M k l) hblk
    rw [secondMomentMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply] at hkl
    simp_rw [← h_eq] at hkl
    simpa only [zero_mul, zero_add] using hkl
  ext k l
  rw [errorCovMatrix_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, covMatrix_apply]
  have hexp :
      (∫ ω, (f ω k - pcEval φ (pcCoeffMatrix (expectVec μ f) F₁) ω k) *
        (f ω l - pcEval φ (pcCoeffMatrix (expectVec μ f) F₁) ω l) ∂μ) =
        ∫ ω, ((g ω k * g ω l - h ω k * g ω l) - g ω k * h ω l) + h ω k * h ω l ∂μ :=
    congrArg (integral μ) (funext fun ω ↦ by rw [herr_eq ω k, herr_eq ω l]; ring)
  have hgg : Integrable (fun ω ↦ g ω k * g ω l) μ := (hg_lp k).integrable_mul (hg_lp l)
  have hhg : Integrable (fun ω ↦ h ω k * g ω l) μ := (hh_lp k).integrable_mul (hg_lp l)
  have hgh : Integrable (fun ω ↦ g ω k * h ω l) μ := (hg_lp k).integrable_mul (hh_lp l)
  have hhh : Integrable (fun ω ↦ h ω k * h ω l) μ := (hh_lp k).integrable_mul (hh_lp l)
  have hi1 := integral_add ((hgg.sub hhg).sub hgh) hhh
  have hi2 := integral_sub (hgg.sub hhg) hgh
  have hi3 := integral_sub hgg hhg
  simp only [Pi.sub_apply] at hi1 hi2
  have hterm_gh : (∫ ω, g ω k * h ω l ∂μ) = (galerkinCrossMatrix μ φ f * F₁ᵀ) k l :=
    integral_centered_mul_tail μ φ hφ0 hφ_lp hφ_orth f hf F₁ k l
  have hterm_hg : (∫ ω, h ω k * g ω l ∂μ) = (F₁ * (galerkinCrossMatrix μ φ f)ᵀ) k l := by
    have hcomm : (fun ω ↦ h ω k * g ω l) = fun ω ↦ g ω l * h ω k := funext fun ω ↦ mul_comm _ _
    rw [hcomm, integral_centered_mul_tail μ φ hφ0 hφ_lp hφ_orth f hf F₁ l k,
      ← Matrix.transpose_apply (F₁ * (galerkinCrossMatrix μ φ f)ᵀ) l k, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hi2, hi3, hterm_gh, hterm_hg, hh_sec k l] at hi1
  exact hexp.trans hi1

private lemma reducedGramMatrix_inv_transpose (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ) :
    ((reducedGramMatrix μ φ)⁻¹)ᵀ = (reducedGramMatrix μ φ)⁻¹ := by
  have hW_symm : (reducedGramMatrix μ φ)ᵀ = reducedGramMatrix μ φ := by
    rw [reducedGramMatrix_def, Matrix.diagonal_transpose]
  symm
  refine Matrix.inv_eq_left_inv ?_
  calc
    ((reducedGramMatrix μ φ)⁻¹)ᵀ * reducedGramMatrix μ φ
        = ((reducedGramMatrix μ φ)ᵀ * (reducedGramMatrix μ φ)⁻¹)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (reducedGramMatrix μ φ * (reducedGramMatrix μ φ)⁻¹)ᵀ := by rw [hW_symm]
    _ = 1 := by rw [reducedGramMatrix_mul_inv μ φ hW₁, Matrix.transpose_one]

private lemma reducedGramInvSqrt_transpose (μ : Measure Ω) {N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) :
    (reducedGramInvSqrt μ φ)ᵀ = reducedGramInvSqrt μ φ := by
  rw [reducedGramInvSqrt_def, Matrix.diagonal_transpose]

/-- Exact mean squared `L²` residual cost of the standard Galerkin projection:
`J_GP = tr(Q - R W₁⁻¹ Rᵀ)`. -/
theorem l2ErrorSq_galerkinCoeff_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ) :
    l2ErrorSq μ φ f (galerkinCoeff μ φ f) =
      (covMatrix μ f -
        galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
          (galerkinCrossMatrix μ φ f)ᵀ).trace := by
  rw [l2ErrorSq_eq_trace_errorCovMatrix μ φ hφ_lp f hf, galerkinCoeff_def,
    errorCovMatrix_pcCoeffMatrix_mean_eq μ φ hφ0 hφ_lp hφ_orth f hf]
  have hsymm : ((reducedGramMatrix μ φ)⁻¹)ᵀ = (reducedGramMatrix μ φ)⁻¹ :=
    reducedGramMatrix_inv_transpose μ φ hW₁
  have hterm2 :
      galerkinCrossMatrix μ φ f * (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹)ᵀ =
        galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
          (galerkinCrossMatrix μ φ f)ᵀ := by
    rw [Matrix.transpose_mul, hsymm, Matrix.mul_assoc]
  have hterm3 :
      galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ * reducedGramMatrix μ φ *
          (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹)ᵀ =
        galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
          (galerkinCrossMatrix μ φ f)ᵀ := by
    rw [Matrix.transpose_mul, hsymm]
    calc
      galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ * reducedGramMatrix μ φ *
          ((reducedGramMatrix μ φ)⁻¹ * (galerkinCrossMatrix μ φ f)ᵀ)
          = galerkinCrossMatrix μ φ f *
              ((reducedGramMatrix μ φ)⁻¹ * reducedGramMatrix μ φ) *
              ((reducedGramMatrix μ φ)⁻¹ * (galerkinCrossMatrix μ φ f)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
            (galerkinCrossMatrix μ φ f)ᵀ := by
          rw [reducedGramMatrix_inv_mul μ φ hW₁, Matrix.mul_one, Matrix.mul_assoc]
  rw [hterm2, hterm3, sub_add_cancel]

/-- Exact mean squared `L²` residual cost of a mean-matched PCE with higher-order block
`F₁ = L * U * W₁⁻¹/²`. -/
theorem l2ErrorSq_stiefel_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (L : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin N) ℝ) :
    l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)) =
      (covMatrix μ f + L * U * Uᵀ * Lᵀ -
        galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ * Uᵀ * Lᵀ -
        L * U * reducedGramInvSqrt μ φ * (galerkinCrossMatrix μ φ f)ᵀ).trace := by
  rw [l2ErrorSq_eq_trace_errorCovMatrix μ φ hφ_lp f hf,
    errorCovMatrix_pcCoeffMatrix_mean_eq μ φ hφ0 hφ_lp hφ_orth f hf]
  have hsymm := reducedGramInvSqrt_transpose μ φ
  have h1 :
      galerkinCrossMatrix μ φ f * (L * U * reducedGramInvSqrt μ φ)ᵀ =
        galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ * Uᵀ * Lᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm]
    simp only [Matrix.mul_assoc]
  have h2 :
      L * U * reducedGramInvSqrt μ φ * reducedGramMatrix μ φ *
          (L * U * reducedGramInvSqrt μ φ)ᵀ =
        L * U * Uᵀ * Lᵀ := by
    calc
      L * U * reducedGramInvSqrt μ φ * reducedGramMatrix μ φ *
          (L * U * reducedGramInvSqrt μ φ)ᵀ
          = L * U * (reducedGramInvSqrt μ φ * reducedGramMatrix μ φ *
              reducedGramInvSqrt μ φ) * Uᵀ * Lᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm]
            simp only [Matrix.mul_assoc]
      _ = L * U * Uᵀ * Lᵀ := by
          rw [reducedGramInvSqrt_mul_gram_mul_invSqrt μ φ hW₁, Matrix.mul_one]
  rw [h1, h2]
  congr 1
  abel

/-- Trace form of the excess `L²` residual cost over standard Galerkin projection:
`J_U - J_GP = tr((L * U - R * W₁⁻¹/²) * (L * U - R * W₁⁻¹/²)ᵀ)`. -/
theorem l2ErrorSq_stiefel_sub_galerkinCoeff_eq_trace (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (L : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin N) ℝ) :
    l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)) -
        l2ErrorSq μ φ f (galerkinCoeff μ φ f) =
      ((L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) *
        (L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ)ᵀ).trace := by
  rw [l2ErrorSq_stiefel_eq μ φ hφ0 hφ_lp hφ_orth hW₁ f hf L U,
    l2ErrorSq_galerkinCoeff_eq μ φ hφ0 hφ_lp hφ_orth hW₁ f hf, ← Matrix.trace_sub]
  congr 1
  have hsymm := reducedGramInvSqrt_transpose μ φ
  have hW_inv :
      reducedGramInvSqrt μ φ * reducedGramInvSqrt μ φ = (reducedGramMatrix μ φ)⁻¹ :=
    reducedGramInvSqrt_mul_self μ φ hW₁
  calc
    covMatrix μ f + L * U * Uᵀ * Lᵀ -
        galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ * Uᵀ * Lᵀ -
        L * U * reducedGramInvSqrt μ φ * (galerkinCrossMatrix μ φ f)ᵀ -
        (covMatrix μ f -
          galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹ *
            (galerkinCrossMatrix μ φ f)ᵀ)
        = L * U * Uᵀ * Lᵀ -
            L * U * reducedGramInvSqrt μ φ * (galerkinCrossMatrix μ φ f)ᵀ -
            galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ * Uᵀ * Lᵀ +
            galerkinCrossMatrix μ φ f * (reducedGramInvSqrt μ φ * reducedGramInvSqrt μ φ) *
              (galerkinCrossMatrix μ φ f)ᵀ := by
          rw [hW_inv]
          abel
    _ = (L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) *
          (Uᵀ * Lᵀ - reducedGramInvSqrt μ φ * (galerkinCrossMatrix μ φ f)ᵀ) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        abel
    _ = (L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) *
          (L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hsymm]

/-- Squared Frobenius norm form of the excess `L²` residual cost over standard Galerkin
projection: `J_U - J_GP = ‖L * U - R * W₁⁻¹/²‖_F ^ 2`. -/
theorem l2ErrorSq_stiefel_sub_galerkinCoeff_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (L : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin N) ℝ) :
    l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)) -
        l2ErrorSq μ φ f (galerkinCoeff μ φ f) =
      ‖L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ‖ ^ 2 := by
  rw [l2ErrorSq_stiefel_sub_galerkinCoeff_eq_trace μ φ hφ0 hφ_lp hφ_orth hW₁ f hf L U,
    frobenius_norm_sq_eq_trace_mul_transpose]

/-- Residual cost comparison with standard Galerkin projection: `J_GP ≤ J_U` for every `U`, with
strict inequality `J_GP < J_U` whenever `L * U ≠ R * W₁⁻¹/²`. -/
theorem l2ErrorSq_galerkinCoeff_le_stiefel (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1) (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    (L : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin N) ℝ) :
    l2ErrorSq μ φ f (galerkinCoeff μ φ f) ≤
        l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)) ∧
      (L * U ≠ galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ →
        l2ErrorSq μ φ f (galerkinCoeff μ φ f) <
          l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ))) := by
  have hdiff := l2ErrorSq_stiefel_sub_galerkinCoeff_eq μ φ hφ0 hφ_lp hφ_orth hW₁ f hf L U
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hnonneg :
        0 ≤ ‖L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ‖ ^ 2 :=
      sq_nonneg _
    linarith
  · have hpos :
        0 < ‖L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ‖ ^ 2 :=
      sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    linarith

end ResidualCost

/-! ### 3. Constrained L²-Optimal PCE Solver -/

section OptimalConstrainedL2

open scoped Matrix.Norms.Frobenius

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weighted Procrustes Stiefel factor `U* = procrustesMaxTrace (Lᵀ * R * W₁⁻¹/²)` maximizing
`tr((Lᵀ * R * W₁⁻¹/²) * Uᵀ)` over row-orthonormal matrices `U * Uᵀ = 1` without requiring
invertibility of `L`. -/
noncomputable def constrainedL2Stiefel (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  procrustesMaxTrace (Lᵀ * galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ)

/-- Definitional formula for `constrainedL2Stiefel`. -/
theorem constrainedL2Stiefel_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedL2Stiefel μ φ f L =
      procrustesMaxTrace (Lᵀ * galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) := by rfl

/-- Constrained `L²`-optimal PCE coefficient matrix `F* = [E[f], L * U* * W₁⁻¹/²]` built from
`constrainedL2Stiefel`. -/
noncomputable def constrainedL2Coeff (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  pcCoeffMatrix (expectVec μ f) (L * constrainedL2Stiefel μ φ f L * reducedGramInvSqrt μ φ)

/-- Definitional formula for `constrainedL2Coeff`. -/
theorem constrainedL2Coeff_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedL2Coeff μ φ f L =
      pcCoeffMatrix (expectVec μ f)
        (L * constrainedL2Stiefel μ φ f L * reducedGramInvSqrt μ φ) := by rfl

/-- When `n ≤ N`, `constrainedL2Stiefel μ φ f L` has orthonormal rows (`U* * U*ᵀ = 1`). -/
theorem constrainedL2Stiefel_mul_transpose (μ : Measure Ω) {n N : ℕ} (hnN : n ≤ N)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    constrainedL2Stiefel μ φ f L * (constrainedL2Stiefel μ φ f L)ᵀ = 1 := by
  rw [constrainedL2Stiefel_def]
  exact procrustesMaxTrace_mul_transpose hnN _

/-- When `n ≤ N` and `L * Lᵀ = covMatrix μ f`, `constrainedL2Coeff μ φ f L` reproduces the exact
first and second statistical moments of `f`. -/
theorem constrainedL2Coeff_momentExact (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f) :
    expectVec μ (pcEval φ (constrainedL2Coeff μ φ f L)) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ (constrainedL2Coeff μ φ f L)) =
        secondMomentMatrix μ f := by
  rw [constrainedL2Coeff_def]
  exact secondMomentExact_of_stiefel μ φ hφ0 hφ_lp hφ_orth hW₁ f hf hL
    (constrainedL2Stiefel_mul_transpose μ hnN φ f L)

private lemma l2ErrorSq_le_of_frobenius_stiefel_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {U_opt : Matrix (Fin n) (Fin N) ℝ}
    (hU_opt_le : ∀ {U : Matrix (Fin n) (Fin N) ℝ}, U * Uᵀ = 1 →
      ‖L * U_opt - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ‖ ^ 2 ≤
        ‖L * U - galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ‖ ^ 2)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    l2ErrorSq μ φ f (pcCoeffMatrix (expectVec μ f) (L * U_opt * reducedGramInvSqrt μ φ)) ≤
      l2ErrorSq μ φ f F := by
  obtain ⟨U, hU, hF⟩ :=
    exists_stiefel_of_secondMomentExact μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL F hmean hsec
  have h1 := l2ErrorSq_stiefel_sub_galerkinCoeff_eq μ φ hφ0 hφ_lp hφ_orth hW₁ f hf L U_opt
  have h2 := l2ErrorSq_stiefel_sub_galerkinCoeff_eq μ φ hφ0 hφ_lp hφ_orth hW₁ f hf L U
  have hle := hU_opt_le hU
  rw [← hF] at h2
  linarith

/-- Global constrained `L²` optimality: for any `n ≤ N` and any factor `L` satisfying
`L * Lᵀ = covMatrix μ f` (without requiring `L` to be invertible), `constrainedL2Coeff μ φ f L`
minimizes `l2ErrorSq μ φ f F` over every PCE coefficient matrix `F` matching both the first and
second statistical moments of `f`. -/
theorem constrainedL2Coeff_optimal (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    l2ErrorSq μ φ f (constrainedL2Coeff μ φ f L) ≤ l2ErrorSq μ φ f F := by
  rw [constrainedL2Coeff_def]
  refine l2ErrorSq_le_of_frobenius_stiefel_le μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL ?_ F hmean
    hsec
  intro U hU
  simpa only [constrainedL2Stiefel_def, Matrix.mul_assoc] using
    frobenius_norm_sq_mul_sub_le_procrustesMaxTrace hnN L
      (galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) hU

/-- Inverse-weighted Stiefel factor `U* = procrustesMaxTrace (L⁻¹ * R * W₁⁻¹/²)` obtained by
projecting `L⁻¹ * R * W₁⁻¹/²` onto `U * Uᵀ = 1`. -/
noncomputable def paperConstrainedL2Stiefel (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  procrustesMaxTrace (L⁻¹ * galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ)

/-- Definitional formula for `paperConstrainedL2Stiefel`. -/
theorem paperConstrainedL2Stiefel_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    paperConstrainedL2Stiefel μ φ f L =
      procrustesMaxTrace (L⁻¹ * galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ) := by rfl

/-- Moment-constrained PCE coefficient matrix `F = [E[f], L * U* * W₁⁻¹/²]` associated with the
inverse-weighted Stiefel factor `paperConstrainedL2Stiefel`. -/
noncomputable def paperConstrainedL2Coeff (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (N + 1)) ℝ :=
  pcCoeffMatrix (expectVec μ f) (L * paperConstrainedL2Stiefel μ φ f L * reducedGramInvSqrt μ φ)

/-- Definitional formula for `paperConstrainedL2Coeff`. -/
theorem paperConstrainedL2Coeff_def (μ : Measure Ω) {n N : ℕ}
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    paperConstrainedL2Coeff μ φ f L =
      pcCoeffMatrix (expectVec μ f)
        (L * paperConstrainedL2Stiefel μ φ f L * reducedGramInvSqrt μ φ) := by rfl

/-- When `n ≤ N` and `L` is nonsingular (`IsUnit L.det`), `paperConstrainedL2Stiefel μ φ f L`
satisfies `U* * U*ᵀ = 1` with genuine inverse `L⁻¹`. -/
theorem paperConstrainedL2Stiefel_mul_transpose (μ : Measure Ω) {n N : ℕ} (hnN : n ≤ N)
    (φ : Fin (N + 1) → Ω → ℝ) (f : Ω → Fin n → ℝ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_det : IsUnit L.det) :
    L * L⁻¹ = 1 ∧
      paperConstrainedL2Stiefel μ φ f L * (paperConstrainedL2Stiefel μ φ f L)ᵀ = 1 := by
  refine ⟨Matrix.mul_nonsing_inv L hL_det, ?_⟩
  rw [paperConstrainedL2Stiefel_def]
  exact procrustesMaxTrace_mul_transpose hnN _

/-- When `n ≤ N`, `L` is nonsingular (`IsUnit L.det`), and `L * Lᵀ = covMatrix μ f`,
`paperConstrainedL2Coeff μ φ f L` reproduces the exact first and second statistical moments of
`f`. -/
theorem paperConstrainedL2Coeff_momentExact (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ}
    (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL_det : IsUnit L.det) (hL : L * Lᵀ = covMatrix μ f) :
    expectVec μ (pcEval φ (paperConstrainedL2Coeff μ φ f L)) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ (paperConstrainedL2Coeff μ φ f L)) =
        secondMomentMatrix μ f := by
  rw [paperConstrainedL2Coeff_def]
  exact secondMomentExact_of_stiefel μ φ hφ0 hφ_lp hφ_orth hW₁ f hf hL
    (paperConstrainedL2Stiefel_mul_transpose μ hnN φ f hL_det).2

/-- When `n ≤ N`, `L * Lᵀ = covMatrix μ f`, and `Lᵀ * L = c • 1` with `0 < c`, `L` is
automatically nonsingular (`IsUnit L.det`) and `paperConstrainedL2Coeff μ φ f L` reproduces the
exact first and second statistical moments of `f`. -/
theorem paperConstrainedL2Coeff_momentExact_of_iso (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {c : ℝ} (hc : 0 < c) (hiso : Lᵀ * L = c • 1) :
    expectVec μ (pcEval φ (paperConstrainedL2Coeff μ φ f L)) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ (paperConstrainedL2Coeff μ φ f L)) =
        secondMomentMatrix μ f := by
  have hL_det : IsUnit L.det := by
    refine Matrix.isUnit_det_of_left_inverse (B := c⁻¹ • Lᵀ) ?_
    rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  exact paperConstrainedL2Coeff_momentExact μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL_det hL

/-- Isotropic constrained `L²` optimality of `paperConstrainedL2Coeff`: when `Lᵀ * L = c • 1`
with `0 < c`, `L⁻¹ = c⁻¹ • Lᵀ`, so `paperConstrainedL2Coeff μ φ f L` achieves the global minimum
of `l2ErrorSq μ φ f F` over all first- and second-moment-exact PCE coefficient matrices `F`. -/
theorem paperConstrainedL2Coeff_optimal_of_iso (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n N : ℕ} (hnN : n ≤ N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin n → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L * Lᵀ = covMatrix μ f)
    {c : ℝ} (hc : 0 < c) (hiso : Lᵀ * L = c • 1)
    (F : Matrix (Fin n) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    l2ErrorSq μ φ f (paperConstrainedL2Coeff μ φ f L) ≤ l2ErrorSq μ φ f F := by
  have hLinv : L⁻¹ = c⁻¹ • Lᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [paperConstrainedL2Coeff_def]
  refine l2ErrorSq_le_of_frobenius_stiefel_le μ hnN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL ?_ F hmean
    hsec
  intro U hU
  let B := galerkinCrossMatrix μ φ f * reducedGramInvSqrt μ φ
  let U_p := paperConstrainedL2Stiefel μ φ f L
  have hU_p_orth : U_p * U_pᵀ = 1 := by
    dsimp only [U_p]
    rw [paperConstrainedL2Stiefel_def]
    exact procrustesMaxTrace_mul_transpose hnN _
  have htr_scaled : ((L⁻¹ * B) * Uᵀ).trace ≤ ((L⁻¹ * B) * U_pᵀ).trace := by
    simpa only [U_p, paperConstrainedL2Stiefel_def, B, Matrix.mul_assoc] using
      trace_mul_transpose_le_procrustesMaxTrace hnN (L⁻¹ * B) hU
  have htr_unscaled : ((Lᵀ * B) * Uᵀ).trace ≤ ((Lᵀ * B) * U_pᵀ).trace := by
    rw [hLinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr_scaled
    exact le_of_mul_le_mul_left htr_scaled (inv_pos.mpr hc)
  rw [frobenius_norm_sq_mul_sub_eq L B hU_p_orth, frobenius_norm_sq_mul_sub_eq L B hU]
  linarith

/-- Scalar constrained `L²` optimality (`n = 1`): for a scalar-valued random variable `f` with
nonzero Cholesky factor `L ≠ 0` and `0 < N`, `paperConstrainedL2Coeff μ φ f L` minimizes
`l2ErrorSq μ φ f F` over all first- and second-moment-exact PCE coefficient matrices `F`. -/
theorem paperConstrainedL2Coeff_optimal_scalar (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) (φ : Fin (N + 1) → Ω → ℝ) (hφ0 : ∀ ω, φ 0 ω = 1)
    (hφ_lp : ∀ i, MemLp (φ i) 2 μ)
    (hφ_orth : ∀ i j : Fin (N + 1), i ≠ j → ∫ ω, φ i ω * φ j ω ∂μ = 0)
    (hW₁ : ∀ i : Fin N, 0 < basisGramDiag μ φ i.succ)
    (f : Ω → Fin 1 → ℝ) (hf : ∀ k, MemLp (fun ω ↦ f ω k) 2 μ)
    {L : Matrix (Fin 1) (Fin 1) ℝ} (hL : L * Lᵀ = covMatrix μ f) (hL_ne : L ≠ 0)
    (F : Matrix (Fin 1) (Fin (N + 1)) ℝ)
    (hmean : expectVec μ (pcEval φ F) = expectVec μ f)
    (hsec : secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f) :
    l2ErrorSq μ φ f (paperConstrainedL2Coeff μ φ f L) ≤ l2ErrorSq μ φ f F := by
  have hL00 : L 0 0 ≠ 0 := by
    intro h0
    apply hL_ne
    ext i j
    fin_cases i
    fin_cases j
    exact h0
  have hiso : Lᵀ * L = (L 0 0 ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, sq]
  exact paperConstrainedL2Coeff_optimal_of_iso μ hN φ hφ0 hφ_lp hφ_orth hW₁ f hf hL
    (sq_pos_of_ne_zero hL00) hiso F hmean hsec

/-- Concrete `2 × 2` witness showing that projecting `L⁻¹ * B` onto the Stiefel manifold fails
Frobenius optimality for general lower-triangular `L`: for `L = Matrix.of ![![1, 0], ![1, 1]]`
and `B = Matrix.of ![![2, 0], ![2, 1]]`, `L⁻¹ * B = diag(2, 1)` has unique Stiefel projection
`1` with error `‖L * 1 - B‖_F^2 = 2`, whereas
`U = Matrix.of ![![24 / 25, -7 / 25], ![7 / 25, 24 / 25]]` satisfies `U * Uᵀ = 1` and
`‖L * U - B‖_F^2 = 46 / 25 < 2`. -/
theorem paperConstrainedL2Stiefel_suboptimal_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![2, 1]]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![24 / 25, -7 / 25], ![7 / 25, 24 / 25]]
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ U * Uᵀ = 1 ∧
      ‖L * U - B‖ ^ 2 < ‖L * procrustesMaxTrace (L⁻¹ * B) - B‖ ^ 2 := by
  intro L B U
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hL_pos : ∀ i, 0 < L i i := fun i ↦ by fin_cases i <;> norm_num [L]
  have hU_orth : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.mul_apply, Matrix.one_apply]
  have hLinv : L⁻¹ = Matrix.of ![![1, 0], ![-1, 1]] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply, Matrix.one_apply]
  have hM : L⁻¹ * B = Matrix.of ![![2, 0], ![0, 1]] := by
    rw [hLinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply]
  let Up := procrustesMaxTrace (L⁻¹ * B)
  have hUp_orth : Up * Upᵀ = 1 := procrustesMaxTrace_mul_transpose (le_refl 2) _
  have h1_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by simp
  have htr_le := trace_mul_transpose_le_procrustesMaxTrace (le_refl 2) (L⁻¹ * B) h1_orth
  have htr_lhs : ((L⁻¹ * B) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace = 3 := by
    rw [hM, Matrix.transpose_one, Matrix.mul_one]
    norm_num [Matrix.trace]
  have htr_rhs : ((L⁻¹ * B) * Upᵀ).trace = 2 * Up 0 0 + Up 1 1 := by
    rw [hM]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hrow0 : Up 0 0 ^ 2 + Up 0 1 ^ 2 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hUp_orth
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
  have hrow1 : Up 1 0 ^ 2 + Up 1 1 ^ 2 = 1 := by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hUp_orth
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h11
  have hUp_eq_one : Up = 1 := by
    have h00_le : Up 0 0 ≤ 1 := by nlinarith
    have h11_le : Up 1 1 ≤ 1 := by nlinarith
    have h00_eq : Up 0 0 = 1 := by linarith
    have h11_eq : Up 1 1 = 1 := by linarith
    have h01_eq : Up 0 1 = 0 := by nlinarith
    have h10_eq : Up 1 0 = 0 := by nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00_eq, h01_eq, h10_eq, h11_eq]
  have herr_U : ‖L * U - B‖ ^ 2 = 46 / 25 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply]
    norm_num [L, U, B]
  have herr_Up : ‖L * Up - B‖ ^ 2 = 2 := by
    rw [hUp_eq_one, Matrix.mul_one, frobenius_norm_sq_eq_trace_mul_transpose]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.transpose_apply]
    norm_num [L, B]
  refine ⟨hL_tri, hL_pos, hU_orth, ?_⟩
  change ‖L * U - B‖ ^ 2 < ‖L * Up - B‖ ^ 2
  linarith

end OptimalConstrainedL2

end Papers.arxiv_2606_07912
