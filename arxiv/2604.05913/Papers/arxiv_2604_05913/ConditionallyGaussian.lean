module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2604_05913.ConditionallyGaussianIAS

import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Conditionally Gaussian Solvers: Expectation-Maximization Algorithm

This module re-exports `Papers.arxiv_2604_05913.ConditionallyGaussianIAS` (Weighted Gaussian
`wMNE`, Conditionally Gaussian joint posterior `wCG`, and Algorithm 1 `\label{algo:IAS_CG}`) and
formalizes Algorithm 2 (`\label{algo:EM_CG}`, Section 2.2.1, lines 322--393,
Expectation-Maximization for the Conditionally Gaussian model with Generalized Gamma hyperprior at
`s = ±1`) from Joonas Lahtinen and Alexandra Koulouri, *Overview of Bayesian Solvers in EEG
Distributed Source Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction*
(`arXiv:2604.05913v1`).

## Main declarations

### Dual Woodbury M-step (`\label{algo:EM_CG}`, lines 380--386)
* `cgEmStepDual`, `cgEmStepDual_eq_primal`,
  `cgEmStepDual_strict_min`: dual Woodbury regularized least-squares M-step,
  primal normal-equation equivalence, and unique global surrogate optimality.

### Gamma hyperprior (`s = 1`, GIG E-step and Bessel-$K$ `Q`-function, lines 325--342 and 364--370)
* `cgCondPosteriorGa_eq_gigPDFReal`,
  `integral_inv_mul_gigPDFReal_cg`,
  `cgEmQBlockTermGa_eq_line341`, `cgEmQFunctionGa`: normalized
  GIG conditional posterior, exact inverse expectation, and exact Bessel-$K$ `Q`-function.
* `cgEmPriorVarGa`, `cgEmPriorVarGa_pos`,
  `inv_cgEmPriorVarGa_zero_eq_expectation`,
  `cgEmQFunctionGa_strict_max`, `cgEmPriorVarGa_groupLaplace`:
  repaired prior variance entry with prefactor `√(β / 2)` and perturbation `δ ≥ 0`, exact
  `Q`-function maximization at `δ = 0`, and Group Laplace specialization `‖x̂_k‖ / λ`.
* `cgEmPaperLine368PriorVar`,
  `cgEmPaperLine368_counterexample`: concrete discrepancy witness showing that
  line 368's `√(2β)` yields `4 / 3` instead of the true maximizer `1` of line 341's `Q`-function.

### Inverse-Gamma hyperprior (`s = -1`, conjugate E-step and Student-$t$ descent, lines 344--386)
* `cgCondPosteriorIG_eq_inverseGammaPDFReal`,
  `integral_inv_mul_inverseGammaPDFReal`,
  `integral_inv_mul_inverseGammaPDFReal_cg`: conjugate Inverse-Gamma conditional
  posterior and exact conditional inverse expectation `(α + d / 2) / (‖x̂_k‖² / 2 + β)`.
* `cgEmWeightIG`, `cgEmStepIG`,
  `cgStudentTMargObjective`, `neg_log_studentTMargDensity_eq`,
  `cgStudentTMargObjective_cgEmStepIG_lt`,
  `cgStudentTMargObjective_cgEmStepIG_le`,
  `antitone_cgStudentTMargObjective_iterate_cgEmStepIG`: repaired Inverse-Gamma
  EM weight and step, marginal Student-$t$ negative log-posterior bridge, and strict/monotone MM
  descent across every EM iteration.
* `cgEmPaperLine374Weight`,
  `cgEmPaperLine374_counterexample`: concrete discrepancy witness showing that
  omitting `1 / 2` on `‖x̂_k‖²` on lines 344, 349, and 374 gives `3 / 5 ≠ 1`.

## Source correspondence

* `\label{sub:CG}` (Section 2.2.1, lines 322--393): EM derivations and `\label{algo:EM_CG}`.

## Formalization Notes

* In `\label{algo:EM_CG}` (line 368, `s = 1` Gamma branch), `1 / w_k` is printed with prefactor
  `√(2β)` instead of `√(β / 2)` despite the exact `Q`-function on line 341 having denominator
  `√(2β)` on `‖x_k‖²` (i.e. `w_k / 2 = 1 / √(2β) * ...`); `cgEmPaperLine368_counterexample` shows
  on `d = m = n = 1, α = 1, β = 2, δ = 0, L = 1, Γ_ξ = 1, y = 2, x̂ = 1` that maximizing line 341
  yields `x = 1`, whereas line 368 yields `4 / 3 ≠ 1`.
* In Section 2.2.1 and `\label{algo:EM_CG}` (lines 344, 349, 374, `s = -1` Inverse-Gamma branch),
  the posterior scale and EM weight denominator omit the factor `1 / 2` on `‖x̂_k‖²`, printing
  `‖x̂_k‖² + β` instead of `‖x̂_k‖² / 2 + β`; `cgEmPaperLine374_counterexample` shows at
  `d = 2, α = 2, β = 1, x̂_k = ![2, 0]` (`‖x̂_k‖² = 4`) that the true conditional expectation
  `E[γ_k⁻¹ ∣ x̂_k]` is `1`, whereas line 374 evaluates to `3 / 5 ≠ 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Matrix RealInnerProductSpace BigOperators

section EMConditionallyGaussian

/-- Dual Woodbury M-step of `\label{algo:EM_CG}` (lines 381--385):
`Γ_x Lᵀ (L Γ_x Lᵀ + Γ_ξ)⁻¹ y` with `Γ_x = blockDiagMatrix d (fun k ↦ (w k)⁻¹)`. -/
def cgEmStepDual {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) : Fin n × Fin d → ℝ :=
  (blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ) *ᵥ
    ((L * blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ + Γξ)⁻¹ *ᵥ y)

theorem cgEmStepDual_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (w : Fin n → ℝ) (y : Fin m → ℝ) :
    cgEmStepDual L Γξ w y =
      (blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ) *ᵥ
        ((L * blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ + Γξ)⁻¹ *ᵥ y) := rfl

/-- Primal-dual equality between `cgEmStepDual L Γξ w y` and
`(Lᵀ Γ_ξ⁻¹ L + blockDiagMatrix d w)⁻¹ Lᵀ Γ_ξ⁻¹ y` when `Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem cgEmStepDual_eq_primal {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ) :
    cgEmStepDual L Γξ w y =
      (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d w)⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
  have hw_inv : ∀ k, 0 < (w k)⁻¹ := fun k ↦ inv_pos.mpr (hw k)
  have hΓx : (blockDiagMatrix d (fun k ↦ (w k)⁻¹)).PosDef := posDef_blockDiagMatrix hw_inv
  have hinv : (blockDiagMatrix d (fun k ↦ (w k)⁻¹))⁻¹ = blockDiagMatrix d w := by
    rw [blockDiagMatrix_inv (fun k ↦ (hw_inv k).ne')]
    simp only [inv_inv]
  have hpush := regularizedLS_pushThrough L hΓξ hΓx
  rw [hinv] at hpush
  calc cgEmStepDual L Γξ w y
      = (blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ *
          (L * blockDiagMatrix d (fun k ↦ (w k)⁻¹) * Lᵀ + Γξ)⁻¹) *ᵥ y := by
        rw [cgEmStepDual_def, Matrix.mulVec_mulVec]
    _ = ((Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d w)⁻¹ * Lᵀ * Γξ⁻¹) *ᵥ y := by rw [← hpush]
    _ = (Lᵀ * Γξ⁻¹ * L + blockDiagMatrix d w)⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ y)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Strict global optimality of `cgEmStepDual L Γξ w y` for the quadratic EM M-step surrogate
`½ noiseMisfitSq Γξ (y - L x) + ½ ∑ k, w_k ‖x_k‖²` when `Γ_ξ.PosDef` and `∀ k, 0 < w k`. -/
theorem cgEmStepDual_strict_min {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {w : Fin n → ℝ} (hw : ∀ k, 0 < w k) (y : Fin m → ℝ)
    {x : Fin n × Fin d → ℝ} (hx : x ≠ cgEmStepDual L Γξ w y) :
    (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ cgEmStepDual L Γξ w y) +
        (1 / 2) * ∑ k : Fin n, w k * ‖dipoleBlock (cgEmStepDual L Γξ w y) k‖ ^ 2 <
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        (1 / 2) * ∑ k : Fin n, w k * ‖dipoleBlock x k‖ ^ 2 := by
  have hw2 : ∀ k, 0 < w k / 2 := fun k ↦ half_pos (hw k)
  have heq : cgEmStepDual L Γξ w y = wmneEstimate L Γξ (fun k ↦ w k / 2) y := by
    rw [cgEmStepDual_def, wmneEstimate_def]
    have hfn : (fun k : Fin n ↦ (2 * (w k / 2))⁻¹) = fun k ↦ (w k)⁻¹ := by
      funext k; congr 1; ring
    rw [hfn]
  have hmin := weightedGaussianObjective_strict_min L hΓξ hw2 y (by rwa [← heq])
  rw [← heq, weightedGaussianObjective_def, weightedGaussianObjective_def] at hmin
  have hsum : ∀ z : Fin n × Fin d → ℝ,
      (∑ k : Fin n, w k / 2 * ‖dipoleBlock z k‖ ^ 2) =
        (1 / 2) * ∑ k : Fin n, w k * ‖dipoleBlock z k‖ ^ 2 := by
    intro z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rwa [hsum, hsum] at hmin

/-- Normalized `s = 1` conditional posterior density of `γ_k` given `xhat_k ≠ 0` equals
`gigPDFReal (α - d / 2) (2 / β) (‖xhat_k‖²) γ` everywhere on `ℝ` (Section 2.2.1, line 327). -/
theorem cgCondPosteriorGa_eq_gigPDFReal {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) (γ : ℝ) :
    (multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) xhat_k *
        generalizedGammaPDFReal α 1 β γ) /
      (∫ γ' : ℝ, multivariateGaussianPDFReal 0 (γ' • (1 : Matrix (Fin d) (Fin d) ℝ)) xhat_k *
        generalizedGammaPDFReal α 1 β γ') =
      gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ := by
  rw [integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one hα hβ hxhat]
  have hpos := varianceGammaPDF_pos d hα hβ hxhat
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [generalizedGammaPDFReal_of_nonpos hγ, gigPDFReal_of_nonpos _ _ _ hγ, mul_zero, zero_div]
  · rw [multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_one hα hβ hγ hxhat,
      mul_div_cancel_left₀ _ hpos.ne']

/-- Exact conditional inverse expectation `∫ γ, γ⁻¹ * gigPDFReal (α - d/2) (2/β) (‖xhat_k‖²) γ`
for `0 < β` and `xhat_k ≠ 0`. -/
theorem integral_inv_mul_gigPDFReal_cg {d : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) :
    ∫ γ : ℝ, γ⁻¹ * gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ =
      Real.sqrt (2 / β) / ‖xhat_k‖ *
        (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) /
          Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖)) := by
  have ha : 0 < 2 / β := div_pos two_pos hβ
  have hnorm_pos : 0 < ‖xhat_k‖ := norm_pos_iff.mpr hxhat
  have hb : 0 < ‖xhat_k‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hcomm : (fun γ : ℝ ↦ γ⁻¹ * gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ) =
      fun γ : ℝ ↦ gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ • γ⁻¹ := by
    funext γ; simp [smul_eq_mul, mul_comm]
  rw [hcomm, ← integral_gigMeasure_eq, integral_inv_gigMeasure _ ha hb]
  have hsqrt_div : Real.sqrt ((2 / β) / ‖xhat_k‖ ^ 2) = Real.sqrt (2 / β) / ‖xhat_k‖ := by
    rw [Real.sqrt_div ha.le, Real.sqrt_sq hnorm_pos.le]
  have hsqrt_mul : Real.sqrt ((2 / β) * ‖xhat_k‖ ^ 2) = Real.sqrt (2 / β) * ‖xhat_k‖ := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq hnorm_pos.le]
  rw [hsqrt_div, hsqrt_mul, mul_div_assoc]

/-- Exact verification of the `s = 1` Bessel-$K$ penalty term in Equation (line 341):
`-(‖x_k‖² / 2) * E[γ_k⁻¹ ∣ x̂_k] = -‖x_k‖² / (√(2β) ‖x̂_k‖) * (K_{α-d/2-1}(...) / K_{α-d/2}(...))`.
-/
theorem cgEmQBlockTermGa_eq_line341 {d : ℕ} (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (x_k : EuclideanSpace ℝ (Fin d)) {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) :
    -(‖x_k‖ ^ 2 / 2) *
        (∫ γ : ℝ, γ⁻¹ * gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ) =
      -‖x_k‖ ^ 2 / (Real.sqrt (2 * β) * ‖xhat_k‖) *
        (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) /
          Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖)) := by
  rw [integral_inv_mul_gigPDFReal_cg α hβ hxhat]
  have hnorm_pos : 0 < ‖xhat_k‖ := norm_pos_iff.mpr hxhat
  have hsqrt_prod : Real.sqrt (2 / β) * Real.sqrt (2 * β) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show (2 / β) * (2 * β) = (2 : ℝ) ^ 2 by
      field_simp [hβ.ne'], Real.sqrt_sq zero_le_two]
  have hcoef : -(‖x_k‖ ^ 2 / 2) * (Real.sqrt (2 / β) / ‖xhat_k‖) =
      -‖x_k‖ ^ 2 / (Real.sqrt (2 * β) * ‖xhat_k‖) := by
    have h2b : Real.sqrt (2 * β) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h2b, hnorm_pos.ne']
    linear_combination -‖x_k‖ ^ 2 * hsqrt_prod
  rw [← mul_assoc, hcoef]

/-- Exact `s = 1` EM surrogate `Q(x; xhat)` of Section 2.2.1, line 341. -/
def cgEmQFunctionGa {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (xhat x : Fin n × Fin d → ℝ) : ℝ :=
  -(1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) -
    ∑ k : Fin n, ‖dipoleBlock x k‖ ^ 2 / (Real.sqrt (2 * β k) * ‖dipoleBlock xhat k‖) *
      (Real.besselK (α k - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖) /
        Real.besselK (α k - (d : ℝ) / 2) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖))

theorem cgEmQFunctionGa_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (xhat x : Fin n × Fin d → ℝ) :
    cgEmQFunctionGa L Γξ α β y xhat x =
      -(1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) -
        ∑ k : Fin n, ‖dipoleBlock x k‖ ^ 2 / (Real.sqrt (2 * β k) * ‖dipoleBlock xhat k‖) *
          (Real.besselK (α k - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖) /
            Real.besselK (α k - (d : ℝ) / 2) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖)) := rfl

/-- Repaired `\label{algo:EM_CG}` prior variance entry `1 / w_k` for `s = 1` (with prefactor
`√(β / 2)` instead of line 368's `√(2β)` and optional nonnegative denominator perturbation `δ`). -/
def cgEmPriorVarGa (d : ℕ) (α β δ : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (β / 2) * ‖xhat_k‖ *
    (Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) /
      (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) + δ))

theorem cgEmPriorVarGa_def (d : ℕ) (α β δ : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) :
    cgEmPriorVarGa d α β δ xhat_k =
      Real.sqrt (β / 2) * ‖xhat_k‖ *
        (Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) /
          (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) + δ)) := rfl

/-- Strict positivity of `cgEmPriorVarGa` for `0 < β`, `0 ≤ δ`, and `xhat_k ≠ 0`. -/
theorem cgEmPriorVarGa_pos (d : ℕ) (α : ℝ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) :
    0 < cgEmPriorVarGa d α β δ xhat_k := by
  rw [cgEmPriorVarGa_def]
  have hnorm : 0 < ‖xhat_k‖ := norm_pos_iff.mpr hxhat
  have hz : 0 < Real.sqrt (2 / β) * ‖xhat_k‖ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hnorm
  have hK1 : 0 < Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) :=
    Real.besselK_pos _ hz
  have hK2 : 0 < Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) :=
    Real.besselK_pos _ hz
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (half_pos hβ)) hnorm)
    (div_pos hK1 (by linarith))

/-- At `δ = 0` and `xhat_k ≠ 0`, `(cgEmPriorVarGa d α β 0 xhat_k)⁻¹` equals the exact conditional
inverse expectation `E[γ_k⁻¹ ∣ xhat_k]`. -/
theorem inv_cgEmPriorVarGa_zero_eq_expectation (d : ℕ) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) :
    (cgEmPriorVarGa d α β 0 xhat_k)⁻¹ =
      ∫ γ : ℝ, γ⁻¹ * gigPDFReal (α - (d : ℝ) / 2) (2 / β) (‖xhat_k‖ ^ 2) γ := by
  rw [cgEmPriorVarGa_def, add_zero, integral_inv_mul_gigPDFReal_cg α hβ hxhat]
  have hnorm : 0 < ‖xhat_k‖ := norm_pos_iff.mpr hxhat
  have hz : 0 < Real.sqrt (2 / β) * ‖xhat_k‖ := mul_pos (Real.sqrt_pos.mpr (by positivity)) hnorm
  have hK0 : Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) ≠ 0 :=
    (Real.besselK_pos _ hz).ne'
  have hK1 : Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) ≠ 0 :=
    (Real.besselK_pos _ hz).ne'
  have hsqrt_inv : (Real.sqrt (β / 2))⁻¹ = Real.sqrt (2 / β) := by
    rw [← Real.sqrt_inv, inv_div]
  rw [mul_inv, mul_inv, inv_div, hsqrt_inv]
  field_simp [hnorm.ne', hK0, hK1]

/-- Unique global maximization of line 341's `cgEmQFunctionGa` by `cgEmStepDual` with repaired
weights `w_k = (cgEmPriorVarGa d α_k β_k 0 xhat_k)⁻¹`. -/
theorem cgEmQFunctionGa_strict_max {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (α : Fin n → ℝ) {β : Fin n → ℝ} (hβ : ∀ k, 0 < β k) (y : Fin m → ℝ)
    {xhat : Fin n × Fin d → ℝ} (hxhat : ∀ k, dipoleBlock xhat k ≠ 0)
    {x : Fin n × Fin d → ℝ}
    (hx : x ≠ cgEmStepDual L Γξ
      (fun k ↦ (cgEmPriorVarGa d (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) y) :
    cgEmQFunctionGa L Γξ α β y xhat x <
      cgEmQFunctionGa L Γξ α β y xhat
        (cgEmStepDual L Γξ
          (fun k ↦ (cgEmPriorVarGa d (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) y) := by
  let w : Fin n → ℝ := fun k ↦ (cgEmPriorVarGa d (α k) (β k) 0 (dipoleBlock xhat k))⁻¹
  have hw : ∀ k, 0 < w k := fun k ↦
    inv_pos.mpr (cgEmPriorVarGa_pos d (α k) (hβ k) le_rfl (hxhat k))
  have hQ_eq : ∀ z : Fin n × Fin d → ℝ,
      cgEmQFunctionGa L Γξ α β y xhat z =
        -((1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ z) +
          (1 / 2) * ∑ k : Fin n, w k * ‖dipoleBlock z k‖ ^ 2) := by
    intro z
    rw [cgEmQFunctionGa_def]
    have hsum : ∑ k : Fin n, ‖dipoleBlock z k‖ ^ 2 /
          (Real.sqrt (2 * β k) * ‖dipoleBlock xhat k‖) *
          (Real.besselK (α k - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖) /
            Real.besselK (α k - (d : ℝ) / 2) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖)) =
        (1 / 2) * ∑ k : Fin n, w k * ‖dipoleBlock z k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hblk := cgEmQBlockTermGa_eq_line341 (α k) (hβ k) (dipoleBlock z k) (hxhat k)
      rw [← inv_cgEmPriorVarGa_zero_eq_expectation d (α k) (hβ k) (hxhat k)] at hblk
      dsimp only [w]
      calc ‖dipoleBlock z k‖ ^ 2 / (Real.sqrt (2 * β k) * ‖dipoleBlock xhat k‖) *
            (Real.besselK (α k - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖) /
              Real.besselK (α k - (d : ℝ) / 2) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖))
          = -(-‖dipoleBlock z k‖ ^ 2 / (Real.sqrt (2 * β k) * ‖dipoleBlock xhat k‖) *
              (Real.besselK (α k - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖) /
                Real.besselK (α k - (d : ℝ) / 2)
                  (Real.sqrt (2 / β k) * ‖dipoleBlock xhat k‖))) := by ring
        _ = -(-(‖dipoleBlock z k‖ ^ 2 / 2) *
              (cgEmPriorVarGa d (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) := by rw [← hblk]
        _ = 1 / 2 * ((cgEmPriorVarGa d (α k) (β k) 0 (dipoleBlock xhat k))⁻¹ *
              ‖dipoleBlock z k‖ ^ 2) := by ring
    rw [hsum]; ring
  set xstar := cgEmStepDual L Γξ w y
  rw [hQ_eq x, hQ_eq xstar, neg_lt_neg_iff]
  exact cgEmStepDual_strict_min L hΓξ hw y hx

/-- At the Group Laplace parameters `α = (d + 1) / 2`, `β = 2 / λ²`, `δ = 0` (`0 < λ`,
`xhat_k ≠ 0`), `cgEmPriorVarGa` simplifies via `Real.besselK_neg_left` to `‖xhat_k‖ / λ`. -/
theorem cgEmPriorVarGa_groupLaplace (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {xhat_k : EuclideanSpace ℝ (Fin d)} (hxhat : xhat_k ≠ 0) :
    cgEmPriorVarGa d (((d : ℝ) + 1) / 2) (2 / lam ^ 2) 0 xhat_k = ‖xhat_k‖ / lam := by
  rw [cgEmPriorVarGa_def, add_zero]
  have hnorm : 0 < ‖xhat_k‖ := norm_pos_iff.mpr hxhat
  have hq1 : ((d : ℝ) + 1) / 2 - (d : ℝ) / 2 - 1 = -(1 / 2) := by ring
  have hq : ((d : ℝ) + 1) / 2 - (d : ℝ) / 2 = 1 / 2 := by ring
  have hz_pos : 0 < Real.sqrt (2 / (2 / lam ^ 2)) * ‖xhat_k‖ :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hnorm
  rw [hq1, hq, Real.besselK_neg_left, div_self (Real.besselK_pos (1 / 2) hz_pos).ne', mul_one,
    show (2 / lam ^ 2) / 2 = (lam⁻¹) ^ 2 by field_simp [hlam.ne'],
    Real.sqrt_sq (inv_pos.mpr hlam).le, inv_mul_eq_div]

/-- Printed prior variance entry `1 / w_k` on line 368 of `\label{algo:EM_CG}` with prefactor
`√(2β)`. -/
def cgEmPaperLine368PriorVar (d : ℕ) (α β δ : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (2 * β) * ‖xhat_k‖ *
    (Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) /
      (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) + δ))

theorem cgEmPaperLine368PriorVar_def (d : ℕ) (α β δ : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) :
    cgEmPaperLine368PriorVar d α β δ xhat_k =
      Real.sqrt (2 * β) * ‖xhat_k‖ *
        (Real.besselK (α - (d : ℝ) / 2) (Real.sqrt (2 / β) * ‖xhat_k‖) /
          (Real.besselK (α - (d : ℝ) / 2 - 1) (Real.sqrt (2 / β) * ‖xhat_k‖) + δ)) := rfl

/-- Counterexample to line 368 of `\label{algo:EM_CG}`: on `d = 1, m = 1, n = 1`,
`α = 1, β = 2, δ = 0, L = 1, Γ_ξ = 1, y = 2, xhat = 1`, the exact `Q`-function of line 341 has
unique global maximizer `x = 1` (achieved by `cgEmStepDual` with `cgEmPriorVarGa = 1`), whereas
line 368's `cgEmPaperLine368PriorVar = 2` yields `x = 4 / 3 ≠ 1`. -/
theorem cgEmPaperLine368_counterexample :
    let L : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Γξ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 2
    let y : Fin 1 → ℝ := fun _ ↦ 2
    let xhat : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
    let xExact : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1
    let wPaper : Fin 1 → ℝ := fun k ↦ (cgEmPaperLine368PriorVar 1 (α k) (β k) 0
      (dipoleBlock xhat k))⁻¹
    let xPaper : Fin 1 × Fin 1 → ℝ := cgEmStepDual L Γξ wPaper y
    cgEmPriorVarGa 1 1 2 0 (dipoleBlock xhat 0) = 1 ∧
      cgEmPaperLine368PriorVar 1 1 2 0 (dipoleBlock xhat 0) = 2 ∧
      cgEmStepDual L Γξ (fun k ↦ (cgEmPriorVarGa 1 (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) y =
        xExact ∧
      (∀ x, x ≠ xExact → cgEmQFunctionGa L Γξ α β y xhat x <
        cgEmQFunctionGa L Γξ α β y xhat xExact) ∧
      xPaper = (fun _ ↦ 4 / 3) ∧
      xPaper ≠ xExact := by
  intro L Γξ α β y xhat xExact wPaper xPaper
  have hnorm : ‖dipoleBlock xhat 0‖ = 1 := by
    have hsq : ‖dipoleBlock xhat 0‖ ^ 2 = 1 := by
      rw [norm_dipoleBlock_sq, Fin.sum_univ_one]; norm_num [xhat]
    nlinarith [norm_nonneg (dipoleBlock xhat 0)]
  have hxhat_ne : ∀ k : Fin 1, dipoleBlock xhat k ≠ 0 := fun k ↦ by
    rw [Fin.fin_one_eq_zero k]; exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hvar_true : cgEmPriorVarGa 1 1 2 0 (dipoleBlock xhat 0) = 1 := by
    have hgl := cgEmPriorVarGa_groupLaplace 1 one_pos (hxhat_ne 0)
    norm_num [hnorm] at hgl
    exact hgl
  have hvar_paper : cgEmPaperLine368PriorVar 1 1 2 0 (dipoleBlock xhat 0) = 2 := by
    rw [cgEmPaperLine368PriorVar_def, hnorm, add_zero]
    push_cast
    rw [show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      Real.besselK_neg_left,
      div_self (Real.besselK_pos _ (by positivity)).ne',
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have hdual_eval : ∀ (c : ℝ), 0 < c →
      cgEmStepDual L Γξ (fun _ ↦ c⁻¹) y = fun _ ↦ (2 * c) / (c + 1) := by
    intro c hc
    ext p
    rcases p with ⟨i, j⟩
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    let M : Matrix (Fin 1) (Fin 1) ℝ :=
      L * blockDiagMatrix 1 (fun _ : Fin 1 ↦ (c⁻¹)⁻¹) * Lᵀ + Γξ
    have hM00 : M 0 0 = c + 1 := by
      simp [M, L, Γξ, blockDiagMatrix_apply, Matrix.mul_apply]
    have hMinv : M⁻¹ 0 0 = (c + 1)⁻¹ := by
      have h1 : (M * Matrix.of (fun _ _ : Fin 1 ↦ (c + 1)⁻¹)) = 1 := by
        ext r s; rw [Fin.fin_one_eq_zero r, Fin.fin_one_eq_zero s]
        simp [Matrix.mul_apply, hM00]
        field_simp [(by linarith : c + 1 ≠ 0)]
      have heq : M⁻¹ = Matrix.of (fun _ _ : Fin 1 ↦ (c + 1)⁻¹) := Matrix.inv_eq_right_inv h1
      rw [heq]; rfl
    rw [cgEmStepDual_def]
    change ((blockDiagMatrix 1 (fun _ : Fin 1 ↦ (c⁻¹)⁻¹) * Lᵀ) *ᵥ (M⁻¹ *ᵥ y)) (0, 0) =
      (2 * c) / (c + 1)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Matrix.mul_apply, blockDiagMatrix_apply, ↓reduceIte, inv_inv, L, Matrix.of_apply,
      Matrix.transpose_apply, hMinv, y]
    ring
  have hexact_eq : cgEmStepDual L Γξ
      (fun k ↦ (cgEmPriorVarGa 1 (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) y = xExact := by
    have hfn : (fun k : Fin 1 ↦ (cgEmPriorVarGa 1 (α k) (β k) 0 (dipoleBlock xhat k))⁻¹) =
        fun _ ↦ (1 : ℝ)⁻¹ := by
      funext k; rw [Fin.fin_one_eq_zero k]; dsimp [α, β]; rw [hvar_true]
    rw [hfn, hdual_eval 1 one_pos]
    ext p; norm_num [xExact]
  have hpaper_eq : xPaper = fun _ ↦ 4 / 3 := by
    have hfn : wPaper = fun _ ↦ (2 : ℝ)⁻¹ := by
      funext k; dsimp [wPaper, α, β]; rw [Fin.fin_one_eq_zero k, hvar_paper]
    dsimp [xPaper]; rw [hfn, hdual_eval 2 two_pos]
    ext p; norm_num
  have hmax : ∀ x, x ≠ xExact →
      cgEmQFunctionGa L Γξ α β y xhat x < cgEmQFunctionGa L Γξ α β y xhat xExact := by
    intro x hx
    rw [← hexact_eq] at hx ⊢
    exact cgEmQFunctionGa_strict_max L Matrix.PosDef.one α (fun _ ↦ two_pos) y hxhat_ne hx
  have hne : xPaper ≠ xExact := by
    rw [hpaper_eq]; intro h
    have h0 := congrArg (fun f ↦ f (0, 0)) h
    norm_num [xExact] at h0
  exact ⟨hvar_true, hvar_paper, hexact_eq, hmax, hpaper_eq, hne⟩

/-- Normalized `s = -1` conjugate conditional posterior density of `γ_k` given `xhat_k` equals
`inverseGammaPDFReal (α + d / 2) (‖xhat_k‖² / 2 + β) γ` everywhere on `ℝ` (repaired line 344). -/
theorem cgCondPosteriorIG_eq_inverseGammaPDFReal {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (xhat_k : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    (multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin d) (Fin d) ℝ)) xhat_k *
        generalizedGammaPDFReal α (-1) β γ) /
      (∫ γ' : ℝ, multivariateGaussianPDFReal 0 (γ' • (1 : Matrix (Fin d) (Fin d) ℝ)) xhat_k *
        generalizedGammaPDFReal α (-1) β γ') =
      inverseGammaPDFReal (α + (d : ℝ) / 2) (‖xhat_k‖ ^ 2 / 2 + β) γ := by
  rw [integral_multivariateGaussianPDFReal_mul_generalizedGammaPDFReal_neg_one hα hβ xhat_k,
    generalizedGammaPDFReal_neg_one, mul_comm (multivariateGaussianPDFReal _ _ _),
    inverseGammaPDFReal_mul_multivariateGaussianPDFReal 0 Matrix.PosDef.one hα hβ γ xhat_k]
  have hpos : 0 < multivariateTPDFReal 0 ((β / α) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α)
      xhat_k := by
    rw [← isoStudentTPDFReal_eq_multivariateTPDFReal hα hβ 0 xhat_k]
    exact isoStudentTPDFReal_pos hα hβ 0 xhat_k
  rw [mul_div_cancel_left₀ _ hpos.ne', Fintype.card_fin, sub_zero, inv_one,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq, add_comm β]

/-- Exact inverse first moment of `inverseGammaPDFReal`: for `0 < a` and `0 < r`,
`∫ γ, γ⁻¹ * inverseGammaPDFReal a r γ = a / r`. -/
theorem integral_inv_mul_inverseGammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ γ : ℝ, γ⁻¹ * inverseGammaPDFReal a r γ = a / r := by
  have hmeas : AEMeasurable (inverseGammaPDFReal a r) volume :=
    (measurable_inverseGammaPDFReal a r).aemeasurable
  have hnn : 0 ≤ᵐ[volume] inverseGammaPDFReal a r :=
    ae_of_all _ (inverseGammaPDFReal_nonneg a r)
  have htrans := TauCeti.Probability.integral_withDensity_ofReal hmeas hnn (fun γ : ℝ ↦ γ⁻¹)
  rw [← funext (inverseGammaPDF_eq_ofReal a r), ← inverseGammaMeasure_eq_withDensity a r] at htrans
  have hcomm : (fun γ : ℝ ↦ γ⁻¹ * inverseGammaPDFReal a r γ) =
      fun γ : ℝ ↦ inverseGammaPDFReal a r γ • γ⁻¹ := by
    funext γ; simp [smul_eq_mul, mul_comm]
  rw [hcomm, ← htrans]
  have hrpow := TauCeti.Probability.integral_rpow_inverseGammaMeasure ha hr
    (q := -1) (by linarith)
  simp only [Real.rpow_neg_one] at hrpow
  rw [hrpow, show a - -1 = a + 1 by ring, Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne', hr.ne']

/-- Exact conditional inverse expectation for the `s = -1` conjugate posterior:
`∫ γ, γ⁻¹ * inverseGammaPDFReal (α + d/2) (‖xhat_k‖² / 2 + β) γ =
  (α + d/2) / (‖xhat_k‖² / 2 + β)` (repaired lines 349 and 374). -/
theorem integral_inv_mul_inverseGammaPDFReal_cg {d : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (xhat_k : EuclideanSpace ℝ (Fin d)) :
    ∫ γ : ℝ, γ⁻¹ * inverseGammaPDFReal (α + (d : ℝ) / 2) (‖xhat_k‖ ^ 2 / 2 + β) γ =
      (α + (d : ℝ) / 2) / (‖xhat_k‖ ^ 2 / 2 + β) :=
  integral_inv_mul_inverseGammaPDFReal (by positivity) (by positivity)

/-- Repaired `\label{algo:EM_CG}` `s = -1` Inverse-Gamma weight
`w_k = (α + d / 2) / (‖xhat_k‖² / 2 + β)` (repaired line 374). -/
def cgEmWeightIG (d : ℕ) (α β : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (α + (d : ℝ) / 2) / (‖xhat_k‖ ^ 2 / 2 + β)

theorem cgEmWeightIG_def (d : ℕ) (α β : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) :
    cgEmWeightIG d α β xhat_k = (α + (d : ℝ) / 2) / (‖xhat_k‖ ^ 2 / 2 + β) := rfl

/-- Strict positivity of `cgEmWeightIG` for `0 < α` and `0 < β`. -/
theorem cgEmWeightIG_pos (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (xhat_k : EuclideanSpace ℝ (Fin d)) : 0 < cgEmWeightIG d α β xhat_k := by
  rw [cgEmWeightIG_def]; positivity

/-- Agreement of `cgEmWeightIG` with the conditional inverse expectation `E[γ_k⁻¹ ∣ xhat_k]`. -/
theorem cgEmWeightIG_eq_integral_inv (d : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (xhat_k : EuclideanSpace ℝ (Fin d)) :
    cgEmWeightIG d α β xhat_k =
      ∫ γ : ℝ, γ⁻¹ * inverseGammaPDFReal (α + (d : ℝ) / 2) (‖xhat_k‖ ^ 2 / 2 + β) γ :=
  (integral_inv_mul_inverseGammaPDFReal_cg hα hβ xhat_k).symm

/-- Full `s = -1` EM iteration `xhat ↦ cgEmStepDual L Γξ (fun k ↦ cgEmWeightIG ...) y`
(`\label{algo:EM_CG}`, lines 374 and 385, with repaired `‖x̂_k‖² / 2 + β`). -/
def cgEmStepIG {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (xhat : Fin n × Fin d → ℝ) : Fin n × Fin d → ℝ :=
  cgEmStepDual L Γξ (fun k ↦ cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k)) y

theorem cgEmStepIG_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (xhat : Fin n × Fin d → ℝ) :
    cgEmStepIG L Γξ α β y xhat =
      cgEmStepDual L Γξ (fun k ↦ cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k)) y := rfl

/-- Marginal Student-$t$ negative log-posterior objective minimized by the `s = -1` EM algorithm:
`½ noiseMisfitSq Γξ (y - L x) + ∑ k, (α_k + d / 2) log (‖x_k‖² / 2 + β_k)`. -/
def cgStudentTMargObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
    ∑ k : Fin n, (α k + (d : ℝ) / 2) * Real.log (‖dipoleBlock x k‖ ^ 2 / 2 + β k)

theorem cgStudentTMargObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (α β : Fin n → ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) :
    cgStudentTMargObjective L Γξ α β y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
        ∑ k : Fin n, (α k + (d : ℝ) / 2) * Real.log (‖dipoleBlock x k‖ ^ 2 / 2 + β k) := rfl

/-- Exact bridge from the `s = -1` marginal Student-$t$ posterior density
`eegGaussianLikelihood L 0 Γξ x y * ∏ k, multivariateTPDFReal 0 ((β_k / α_k) • 1) (2 α_k) x_k`
to `cgStudentTMargObjective` up to an `x`-independent constant. -/
theorem neg_log_studentTMargDensity_eq {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    -Real.log (eegGaussianLikelihood L 0 Γξ x y *
        ∏ k : Fin n, multivariateTPDFReal 0 ((β k / α k) • (1 : Matrix (Fin d) (Fin d) ℝ))
          (2 * α k) (dipoleBlock x k)) =
      cgStudentTMargObjective L Γξ α β y x -
        (Real.log (((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2)) +
          ∑ k : Fin n,
            (Real.log (Real.Gamma (α k + (d : ℝ) / 2) /
              (Real.Gamma (α k) * (2 * π * β k) ^ ((d : ℝ) / 2))) +
              (α k + (d : ℝ) / 2) * Real.log (β k))) := by
  have hlik_pos := eegGaussianLikelihood_pos L 0 hΓξ x y
  have ht_pos : ∀ k : Fin n,
      0 < multivariateTPDFReal 0 ((β k / α k) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α k)
        (dipoleBlock x k) := fun k ↦ by
    rw [← isoStudentTPDFReal_eq_multivariateTPDFReal (hα k) (hβ k) 0 (dipoleBlock x k)]
    exact isoStudentTPDFReal_pos (hα k) (hβ k) 0 (dipoleBlock x k)
  rw [Real.log_mul hlik_pos.ne' (Finset.prod_pos fun k _ ↦ ht_pos k).ne',
    Real.log_prod fun k _ ↦ (ht_pos k).ne',
    eegGaussianLikelihood_eq L 0 hΓξ x y, sub_zero,
    Real.log_mul (Real.rpow_pos_of_pos (mul_pos (by positivity) hΓξ.det_pos) _).ne'
      (Real.exp_pos _).ne',
    Real.log_exp]
  have hterm : ∀ k : Fin n,
      Real.log (multivariateTPDFReal 0 ((β k / α k) • (1 : Matrix (Fin d) (Fin d) ℝ)) (2 * α k)
          (dipoleBlock x k)) =
        Real.log (Real.Gamma (α k + (d : ℝ) / 2) /
          (Real.Gamma (α k) * (2 * π * β k) ^ ((d : ℝ) / 2))) +
          (α k + (d : ℝ) / 2) * Real.log (β k) -
          (α k + (d : ℝ) / 2) * Real.log (‖dipoleBlock x k‖ ^ 2 / 2 + β k) := by
    intro k
    have hαk := hα k
    have hβk := hβ k
    have hc_pos : 0 < Real.Gamma (α k + (d : ℝ) / 2) /
        (Real.Gamma (α k) * (2 * π * β k) ^ ((d : ℝ) / 2)) :=
      div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.Gamma_pos_of_pos hαk) (Real.rpow_pos_of_pos (by positivity) _))
    have hbase_pos : 0 < 1 + ‖dipoleBlock x k‖ ^ 2 / (2 * β k) := by positivity
    have hu_pos : 0 < ‖dipoleBlock x k‖ ^ 2 / 2 + β k := by positivity
    have hratio : 1 + ‖dipoleBlock x k‖ ^ 2 / (2 * β k) =
        (‖dipoleBlock x k‖ ^ 2 / 2 + β k) / β k := by field_simp [hβk.ne']; ring
    rw [multivariateTPDFReal_smul_one_eq_closedForm hαk hβk (dipoleBlock x k),
      Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hbase_pos _).ne',
      Real.log_rpow hbase_pos, hratio, Real.log_div hu_pos.ne' hβk.ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [cgStudentTMargObjective_def]; ring

private lemma cgStudentTMargObjective_sub_le_surrogate {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (xhat x : Fin n × Fin d → ℝ) :
    cgStudentTMargObjective L Γξ α β y x - cgStudentTMargObjective L Γξ α β y xhat ≤
      ((1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x) +
          (1 / 2) * ∑ k : Fin n,
            cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock x k‖ ^ 2) -
        ((1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ xhat) +
          (1 / 2) * ∑ k : Fin n,
            cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock xhat k‖ ^ 2) := by
  have hblk : ∀ k : Fin n,
      (α k + (d : ℝ) / 2) * (Real.log (‖dipoleBlock x k‖ ^ 2 / 2 + β k) -
          Real.log (‖dipoleBlock xhat k‖ ^ 2 / 2 + β k)) ≤
        (1 / 2) * (cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock x k‖ ^ 2 -
          cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock xhat k‖ ^ 2) := by
    intro k
    have hαk := hα k
    have hβk := hβ k
    set ux := ‖dipoleBlock x k‖ ^ 2 / 2 + β k
    set u0 := ‖dipoleBlock xhat k‖ ^ 2 / 2 + β k
    have hux : 0 < ux := by dsimp [ux]; positivity
    have hu0 : 0 < u0 := by dsimp [u0]; positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hux hu0)
    rw [Real.log_div hux.ne' hu0.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ α k + (d : ℝ) / 2)
    have hw_u0 : cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) = (α k + (d : ℝ) / 2) / u0 :=
      rfl
    have hdiff_u : ux - u0 = (1 / 2) * (‖dipoleBlock x k‖ ^ 2 - ‖dipoleBlock xhat k‖ ^ 2) := by
      dsimp [ux, u0]; ring
    have hrhs : (α k + (d : ℝ) / 2) * (ux / u0 - 1) =
        (1 / 2) * (cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock x k‖ ^ 2 -
          cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) * ‖dipoleBlock xhat k‖ ^ 2) := by
      calc (α k + (d : ℝ) / 2) * (ux / u0 - 1)
          = ((α k + (d : ℝ) / 2) / u0) * (ux - u0) := by field_simp [hu0.ne']
        _ = _ := by rw [← hw_u0, hdiff_u]; ring
    rwa [hrhs] at hmul
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hblk k
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [cgStudentTMargObjective_def, cgStudentTMargObjective_def]
  linarith

/-- Strict MM descent of `cgStudentTMargObjective` at every non-stationary `s = -1` EM step
`cgEmStepIG L Γξ α β y xhat ≠ xhat`. -/
theorem cgStudentTMargObjective_cgEmStepIG_lt {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) {xhat : Fin n × Fin d → ℝ}
    (hne : cgEmStepIG L Γξ α β y xhat ≠ xhat) :
    cgStudentTMargObjective L Γξ α β y (cgEmStepIG L Γξ α β y xhat) <
      cgStudentTMargObjective L Γξ α β y xhat := by
  have hw : ∀ k, 0 < cgEmWeightIG d (α k) (β k) (dipoleBlock xhat k) := fun k ↦
    cgEmWeightIG_pos d (hα k) (hβ k) (dipoleBlock xhat k)
  have hstrict := cgEmStepDual_strict_min L hΓξ hw y (x := xhat) (by
    rw [← cgEmStepIG_def]; exact hne.symm)
  simp_rw [← cgEmStepIG_def] at hstrict
  have hmaj := cgStudentTMargObjective_sub_le_surrogate L Γξ hα hβ y xhat
    (cgEmStepIG L Γξ α β y xhat)
  set xnext := cgEmStepIG L Γξ α β y xhat
  linarith

/-- Monotone MM descent of the marginal Student-$t$ negative log-posterior
`cgStudentTMargObjective` across every `s = -1` EM iteration `cgEmStepIG`. -/
theorem cgStudentTMargObjective_cgEmStepIG_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    cgStudentTMargObjective L Γξ α β y (cgEmStepIG L Γξ α β y xhat) ≤
      cgStudentTMargObjective L Γξ α β y xhat := by
  by_cases h : cgEmStepIG L Γξ α β y xhat = xhat
  · rw [h]
  · exact (cgStudentTMargObjective_cgEmStepIG_lt L hΓξ hα hβ y h).le

/-- Multi-step monotonicity of `cgStudentTMargObjective` along `Nat.iterate` of `cgEmStepIG`. -/
theorem antitone_cgStudentTMargObjective_iterate_cgEmStepIG {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {α β : Fin n → ℝ} (hα : ∀ k, 0 < α k) (hβ : ∀ k, 0 < β k)
    (y : Fin m → ℝ) (x₀ : Fin n × Fin d → ℝ) :
    Antitone (fun t : ℕ ↦ cgStudentTMargObjective L Γξ α β y ((cgEmStepIG L Γξ α β y)^[t] x₀)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact cgStudentTMargObjective_cgEmStepIG_le L hΓξ hα hβ y _

/-- Printed `s = -1` EM weight `(α + d / 2) / (‖xhat_k‖² + β)` on lines 349 and 374 of
`\label{algo:EM_CG}` omitting the factor `1 / 2` on `‖xhat_k‖²`. -/
def cgEmPaperLine374Weight (d : ℕ) (α β : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (α + (d : ℝ) / 2) / (‖xhat_k‖ ^ 2 + β)

theorem cgEmPaperLine374Weight_def (d : ℕ) (α β : ℝ) (xhat_k : EuclideanSpace ℝ (Fin d)) :
    cgEmPaperLine374Weight d α β xhat_k = (α + (d : ℝ) / 2) / (‖xhat_k‖ ^ 2 + β) := rfl

/-- Counterexample to lines 344, 349, and 374 of `\label{algo:EM_CG}`: at `d = 2, α = 2, β = 1`
and `xhat_k = ![2, 0]` (`‖xhat_k‖² = 4`), the true conditional expectation `E[γ_k⁻¹ ∣ xhat_k]`
under the `s = -1` posterior is `(2 + 1) / (4 / 2 + 1) = 1`, whereas line 374 gives
`(2 + 1) / (4 + 1) = 3 / 5 ≠ 1`. -/
theorem cgEmPaperLine374_counterexample :
    let xhat_k : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let condPost : ℝ → ℝ := fun γ ↦
      (multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) xhat_k *
          generalizedGammaPDFReal 2 (-1) 1 γ) /
        (∫ γ' : ℝ, multivariateGaussianPDFReal 0 (γ' • (1 : Matrix (Fin 2) (Fin 2) ℝ)) xhat_k *
          generalizedGammaPDFReal 2 (-1) 1 γ')
    ‖xhat_k‖ ^ 2 = 4 ∧
      (∫ γ : ℝ, γ⁻¹ * condPost γ = 1) ∧
      cgEmWeightIG 2 2 1 xhat_k = 1 ∧
      cgEmPaperLine374Weight 2 2 1 xhat_k = 3 / 5 ∧
      (1 : ℝ) ≠ 3 / 5 := by
  intro xhat_k condPost
  have hnorm : ‖xhat_k‖ ^ 2 = 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [xhat_k]; norm_num
  have hcond : ∀ γ : ℝ, condPost γ = inverseGammaPDFReal 3 3 γ := by
    intro γ
    dsimp [condPost]
    rw [cgCondPosteriorIG_eq_inverseGammaPDFReal two_pos one_pos xhat_k γ, hnorm]
    norm_num
  have hint : ∫ γ : ℝ, γ⁻¹ * condPost γ = 1 := by
    simp_rw [hcond]
    rw [integral_inv_mul_inverseGammaPDFReal (by norm_num) (by norm_num)]
    norm_num
  have hw_true : cgEmWeightIG 2 2 1 xhat_k = 1 := by
    rw [cgEmWeightIG_def, hnorm]; norm_num
  have hw_paper : cgEmPaperLine374Weight 2 2 1 xhat_k = 3 / 5 := by
    rw [cgEmPaperLine374Weight_def, hnorm]; norm_num
  exact ⟨hnorm, hint, hw_true, hw_paper, by norm_num⟩

end EMConditionallyGaussian

end Papers.arxiv_2604_05913
