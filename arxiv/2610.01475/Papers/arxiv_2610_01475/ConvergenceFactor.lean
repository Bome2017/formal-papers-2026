module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp Birken and Niklas Kotarsky, "Dirichlet--Neumann waveform relaxation for heterogeneous heat
equations: fully discrete l^2 analysis", arXiv:2610.01475v1, https://arxiv.org/abs/2610.01475v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_01475/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuous, Time-Discrete, and Fully Discrete DNWR Convergence Factors

Fourier-transformed convergence factors for Dirichlet--Neumann waveform relaxation (DNWR) on
coupled 1D heat equations on $Q_1 = (-a, 0)$ and $Q_2 = (0, b)$: continuous $\hat{\rho}$,
implicit Euler $\hat{\rho}^{IE}$, discrete BVP solution via shifted Chebyshev polynomials, and
fully discrete $\hat{\rho}_{FD}^{IE}$ together with non-vanishing and continuity on $\Re(z) \ge 0$.

## Main declarations

* `Papers.arxiv_2610_01475.optimalRelaxationParam`,
  `Papers.arxiv_2610_01475.optimalRelaxationParam_mem_Ioo`,
  `Papers.arxiv_2610_01475.printedOptimalRelaxationParam`,
  `Papers.arxiv_2610_01475.contConvFactor`,
  `Papers.arxiv_2610_01475.continuousOn_contConvFactor_re_nonneg`,
  `Papers.arxiv_2610_01475.tendsto_contConvFactor_optimalRelaxationParam_atTop`,
  `Papers.arxiv_2610_01475.contConvFactor_erratum_printedOptimalRelaxationParam_simple`,
  `Papers.arxiv_2610_01475.timeDiscConvFactor`,
  `Papers.arxiv_2610_01475.continuousOn_timeDiscConvFactor_re_nonneg`
* `Papers.arxiv_2610_01475.spatialFreqParam`, `Papers.arxiv_2610_01475.subsolverCFL`,
  `Papers.arxiv_2610_01475.norm_spatialFreqParam_le_inv_subsolverCFL`,
  `Papers.arxiv_2610_01475.charRootPlus`, `Papers.arxiv_2610_01475.charRootMinus`,
  `Papers.arxiv_2610_01475.subproblemCharRootPlus`,
  `Papers.arxiv_2610_01475.subproblemCharRootMinus`, `Papers.arxiv_2610_01475.chebSecondShift`,
  `Papers.arxiv_2610_01475.chebFirstShift`, `Papers.arxiv_2610_01475.subdomainTransferAux`,
  `Papers.arxiv_2610_01475.subdomainTransfer`,
  `Papers.arxiv_2610_01475.subdomainTransfer_eq_root_quotient`
* `Papers.arxiv_2610_01475.complexSubproblem1_solution`,
  `Papers.arxiv_2610_01475.complexSubproblem2_solution`,
  `Papers.arxiv_2610_01475.dnwrFDConvFactor`, `Papers.arxiv_2610_01475.dnwrFDConvFactor_zero`,
  `Papers.arxiv_2610_01475.dnwrFDConvFactor_symmetric_half`,
  `Papers.arxiv_2610_01475.continuousOn_dnwrFDConvFactor_re_nonneg`,
  `Papers.arxiv_2610_01475.continuous_dnwrFDConvFactor_freq`

## Source correspondence

* `modelProblem.tex`:
  * Continuous and time-discrete convergence factors (lines 42--45, 63--65):
    `optimalRelaxationParam`, `contConvFactor`, `timeDiscConvFactor`.
* `fullyDiscreteEstimates.tex`:
  * Characteristic roots, exact discrete BVP solutions, and $\hat{\rho}_{FD}^{IE}$ (lines 42--79):
    `subproblemCharRootPlus`, `subproblemCharRootMinus`,
    `complexSubproblem1_solution_root_quotient`,
    `complexSubproblem2_solution_root_quotient`, `subdomainTransfer`, `dnwrFDConvFactor`.
* `analysisOfFullyDiscEst.tex`:
  * Spatial-frequency symbol $s_m$ and CFL number $c_m$ (lines 6--8, 63--65):
    `spatialFreqParam`, `subsolverCFL`, `norm_spatialFreqParam_le_inv_subsolverCFL`.
-/

@[expose] public section

open Complex Filter
open scoped Nat Topology Uniformity

namespace Papers.arxiv_2610_01475

/-! ### Private hyperbolic, complex-power, and uniform-quotient helpers -/

private lemma sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 := by
  intro h; have h2 : Complex.exp z - Complex.exp (-z) = 0 := by rw [← Complex.two_sinh, h, mul_zero]
  have hn := congrArg norm (sub_eq_zero.mp h2)
  rw [Complex.norm_exp, Complex.norm_exp, neg_re, Real.exp_eq_exp] at hn; linarith
private lemma cosh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 := by
  intro h; have h2 : Complex.exp z + Complex.exp (-z) = 0 := by rw [← Complex.two_cosh, h, mul_zero]
  have hn : ‖Complex.exp z‖ = ‖Complex.exp (-z)‖ := by
    simpa using congrArg norm (eq_neg_of_add_eq_zero_left h2)
  rw [Complex.norm_exp, Complex.norm_exp, neg_re, Real.exp_eq_exp] at hn; linarith
private lemma mulCoth_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.mulCoth z ≠ 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.mulCoth_of_ne_zero hz0, Complex.coth_def]
  exact mul_ne_zero hz0 (div_ne_zero (cosh_ne_zero_of_re_pos hz) (sinh_ne_zero_of_re_pos hz))
private lemma continuousAt_mulCoth_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.mulCoth z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine (continuousAt_id.mul (Complex.continuousAt_coth (sinh_ne_zero_of_re_pos hz))).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; exact (Complex.mulCoth_of_ne_zero hw).symm
private lemma re_cpow_half_pos {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    0 < (s ^ (1 / 2 : ℂ)).re := by
  have habs := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hs)
  rw [Complex.cpow_def_of_ne_zero hs0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (Complex.log s * (1 / 2 : ℂ)).im = s.arg / 2 := by
    simp [Complex.mul_im, Complex.log_im]; ring
  rw [him]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
private lemma re_one_sub_exp_neg_div_nonneg {z : ℂ} {Δt : ℝ} (hz : 0 ≤ z.re) (hΔt : 0 < Δt) :
    0 ≤ ((1 - Complex.exp (-z)) / (Δt : ℂ)).re := by
  have hexp : (Complex.exp (-z)).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [Complex.norm_exp, neg_re, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith))
  rw [Complex.div_ofReal_re, sub_re, one_re]; exact div_nonneg (sub_nonneg.mpr hexp) hΔt.le
private lemma norm_one_sub_exp_neg_le_two {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - Complex.exp (-z)‖ ≤ 2 := by
  have hexp : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp, neg_re]; exact Real.exp_le_one_iff.mpr (by linarith)
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
private lemma tendstoUniformlyOn_div_of_compact {ι α : Type*} {l : Filter ι} [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) {F₁ F₂ : ι → α → ℂ} {f₁ f₂ : α → ℂ}
    (hF₁ : TendstoUniformlyOn F₁ f₁ l s) (hF₂ : TendstoUniformlyOn F₂ f₂ l s)
    (hf₁_cont : ContinuousOn f₁ s) (hf₂_cont : ContinuousOn f₂ s) (hf₁_ne : ∀ x ∈ s, f₁ x ≠ 0) :
    TendstoUniformlyOn (fun i x ↦ F₂ i x / F₁ i x) (fun x ↦ f₂ x / f₁ x) l s := by
  rcases s.eq_empty_or_nonempty with rfl | hs_ne; · simp [tendstoUniformlyOn_empty]
  obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hs_ne hf₁_cont.norm
  obtain ⟨x₁, -, hmax⟩ := hs.exists_isMaxOn hs_ne hf₂_cont.norm
  set δ := ‖f₁ x₀‖; set M := ‖f₂ x₁‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hf₁_ne x₀ hx₀); have hM : 0 ≤ M := norm_nonneg _
  rw [Metric.tendstoUniformlyOn_iff] at hF₁ hF₂ ⊢; intro ε hε
  set η := min (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [hF₁ η hη, hF₂ η hη] with i hi₁ hi₂ x hx
  have h1_ge : δ ≤ ‖f₁ x‖ := hmin hx; have h2_le : ‖f₂ x‖ ≤ M := hmax hx
  have hi₁' : ‖F₁ i x - f₁ x‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hi₁ x hx
  have hi₂' : ‖F₂ i x - f₂ x‖ < η := by simpa [dist_eq_norm, norm_sub_rev] using hi₂ x hx
  have hF₁_ge : δ / 2 ≤ ‖F₁ i x‖ := by
    have htri := norm_le_norm_sub_add (f₁ x) (F₁ i x); rw [norm_sub_rev] at htri
    linarith [min_le_left (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1)))]
  have hF₁_ne : F₁ i x ≠ 0 := norm_pos_iff.mp (by linarith); have hf₁_ne' := hf₁_ne x hx
  rw [dist_eq_norm, norm_sub_rev, show F₂ i x / F₁ i x - f₂ x / f₁ x =
    ((F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)) / (F₁ i x * f₁ x) by
    field_simp [hF₁_ne, hf₁_ne']; ring, norm_div, norm_mul]
  have hnum : ‖(F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)‖ ≤ η * (‖f₁ x‖ + M) := by
    have htri := (norm_sub_le ((F₂ i x - f₂ x) * f₁ x) (f₂ x * (F₁ i x - f₁ x))).trans
      (by rw [norm_mul, norm_mul])
    have ha := add_le_add (mul_le_mul_of_nonneg_right hi₂'.le (norm_nonneg (f₁ x)))
      (mul_le_mul h2_le hi₁'.le (norm_nonneg _) hM); linarith
  have hdiv : ‖(F₂ i x - f₂ x) * f₁ x - f₂ x * (F₁ i x - f₁ x)‖ / (‖F₁ i x‖ * ‖f₁ x‖) ≤
      (η * 2 * (δ + M)) / δ ^ 2 := by
    refine (div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul_of_nonneg_right hF₁_ge (norm_nonneg _))).trans ?_
    rw [show (η * (‖f₁ x‖ + M)) / (δ / 2 * ‖f₁ x‖) = (η * 2 / δ) * ((‖f₁ x‖ + M) / ‖f₁ x‖) by
      field_simp [hδ.ne', norm_ne_zero_iff.mpr hf₁_ne'],
      show (η * 2 * (δ + M)) / δ ^ 2 = (η * 2 / δ) * (1 + M / δ) by field_simp [hδ.ne']]
    gcongr; rw [add_div, div_self (norm_ne_zero_iff.mpr hf₁_ne')]; gcongr
  have hmul := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (ε * δ ^ 2 / (2 * (δ + M + 1))))
    (by positivity : 0 ≤ 2 * (δ + M))
  have hp : 0 < ε * δ ^ 2 / (2 * (δ + M + 1)) * 2 := by positivity
  have hlt : (η * 2 * (δ + M)) / δ ^ 2 <
      (ε * δ ^ 2 / (2 * (δ + M + 1))) * 2 * (δ + M + 1) / δ ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  rw [show (ε * δ ^ 2 / (2 * (δ + M + 1))) * 2 * (δ + M + 1) / δ ^ 2 = ε by
    field_simp [hδ.ne', show δ + M + 1 ≠ 0 by positivity]] at hlt; linarith

/-! ### Continuous and time-discrete convergence factors -/

/-- Optimal DNWR relaxation parameter $\theta^* = \sqrt{\alpha_2 \lambda_2} /
(\sqrt{\alpha_1 \lambda_1} + \sqrt{\alpha_2 \lambda_2})$. -/
noncomputable def optimalRelaxationParam (α₁ α₂ lam₁ lam₂ : ℝ) : ℝ :=
  Real.sqrt (α₂ * lam₂) / (Real.sqrt (α₁ * lam₁) + Real.sqrt (α₂ * lam₂))
/-- Definitional unfolding of `optimalRelaxationParam`. -/
theorem optimalRelaxationParam_def (α₁ α₂ lam₁ lam₂ : ℝ) : optimalRelaxationParam α₁ α₂ lam₁ lam₂ =
    Real.sqrt (α₂ * lam₂) / (Real.sqrt (α₁ * lam₁) + Real.sqrt (α₂ * lam₂)) := rfl
/-- For positive parameters, `optimalRelaxationParam` lies strictly in `(0, 1)`. -/
theorem optimalRelaxationParam_mem_Ioo {α₁ α₂ lam₁ lam₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    optimalRelaxationParam α₁ α₂ lam₁ lam₂ ∈ Set.Ioo 0 1 := by
  rw [optimalRelaxationParam_def]
  have hs₁ := Real.sqrt_pos.mpr (mul_pos hα₁ hlam₁)
  have hs₂ := Real.sqrt_pos.mpr (mul_pos hα₂ hlam₂)
  exact ⟨div_pos hs₂ (add_pos hs₁ hs₂), (div_lt_one (add_pos hs₁ hs₂)).mpr (by linarith)⟩
/-- Printed relaxation-parameter formula with swapped numerator indices (`1` for `2`). -/
noncomputable def printedOptimalRelaxationParam (α₁ α₂ lam₁ lam₂ : ℝ) : ℝ :=
  Real.sqrt (α₁ * lam₁) / (Real.sqrt (α₁ * lam₁) + Real.sqrt (α₂ * lam₂))
/-- Definitional unfolding of `printedOptimalRelaxationParam`. -/
theorem printedOptimalRelaxationParam_def (α₁ α₂ lam₁ lam₂ : ℝ) :
    printedOptimalRelaxationParam α₁ α₂ lam₁ lam₂ =
      Real.sqrt (α₁ * lam₁) / (Real.sqrt (α₁ * lam₁) + Real.sqrt (α₂ * lam₂)) := rfl
/-- Continuous Fourier-transformed DNWR convergence factor $\hat{\rho}(s)$ on $\mathbb{C}$. -/
noncomputable def contConvFactor (α₁ α₂ lam₁ lam₂ a b θ : ℝ) (s : ℂ) : ℂ :=
  if s = 0 then ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ)
  else ((1 - θ : ℝ) : ℂ) - ((θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ) *
    Complex.coth (((Real.sqrt (α₁ / lam₁) * a : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) *
    Complex.tanh (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ))
/-- Definitional unfolding of `contConvFactor`. -/
theorem contConvFactor_def (α₁ α₂ lam₁ lam₂ a b θ : ℝ) (s : ℂ) :
    contConvFactor α₁ α₂ lam₁ lam₂ a b θ s =
      if s = 0 then ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ)
      else ((1 - θ : ℝ) : ℂ) - ((θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ) *
        Complex.coth (((Real.sqrt (α₁ / lam₁) * a : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) *
        Complex.tanh (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) := rfl
/-- Value of `contConvFactor` at `s = 0`. -/
@[simp, grind =] theorem contConvFactor_zero (α₁ α₂ lam₁ lam₂ a b θ : ℝ) :
    contConvFactor α₁ α₂ lam₁ lam₂ a b θ 0 =
      ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) := by simp [contConvFactor_def]
/-- Formula for `contConvFactor` away from `s = 0`. -/
theorem contConvFactor_of_ne_zero (α₁ α₂ lam₁ lam₂ a b θ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    contConvFactor α₁ α₂ lam₁ lam₂ a b θ s =
      ((1 - θ : ℝ) : ℂ) - ((θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ) *
        Complex.coth (((Real.sqrt (α₁ / lam₁) * a : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) *
        Complex.tanh (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) := by
  simp [contConvFactor_def, hs]
/-- Regularized quotient form of `contConvFactor` on `{s : ℂ | 0 ≤ s.re}` via `Complex.mulCoth`.
-/
theorem contConvFactor_eq_mulCoth_div {α₁ α₂ lam₁ lam₂ a b : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b) (θ : ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) : contConvFactor α₁ α₂ lam₁ lam₂ a b θ s = ((1 - θ : ℝ) : ℂ) -
      ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) *
        (Complex.mulCoth (((Real.sqrt (α₁ / lam₁) * a : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) /
         Complex.mulCoth (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ))) := by
  rcases eq_or_ne s 0 with rfl | hs0; · simp
  rw [contConvFactor_of_ne_zero _ _ _ _ _ _ _ hs0]
  set c₁ := Real.sqrt (α₁ / lam₁) * a; set c₂ := Real.sqrt (α₂ / lam₂) * b; set w := s ^ (1 / 2 : ℂ)
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₁ hlam₁)) ha
  have hc₂ : 0 < c₂ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₂ hlam₂)) hb
  have hw_re : 0 < w.re := re_cpow_half_pos hs hs0
  have hw0 : w ≠ 0 := by rintro hwz; rw [hwz, Complex.zero_re] at hw_re; exact lt_irrefl _ hw_re
  have hz₁0 : (c₁ : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hc₁.ne') hw0
  have hz₂0 : (c₂ : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hc₂.ne') hw0
  have hz₂_re : 0 < ((c₂ : ℂ) * w).re := by simpa using mul_pos hc₂ hw_re
  rw [Complex.mulCoth_of_ne_zero hz₁0, Complex.mulCoth_of_ne_zero hz₂0,
    Complex.coth_def ((c₂ : ℂ) * w), Complex.tanh_eq_sinh_div_cosh]
  have hcoeff : θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) =
      (θ * (lam₁ * b) / (lam₂ * a)) * (c₁ / c₂) := by
    have hsq (α lam : ℝ) (hα : 0 < α) (hlam : 0 < lam) :
        Real.sqrt (α * lam) = lam * Real.sqrt (α / lam) := by
      rw [Real.sqrt_mul hα.le, Real.sqrt_div hα.le]; have := Real.mul_self_sqrt hlam.le
      field_simp [Real.sqrt_ne_zero'.mpr hlam]; nlinarith
    rw [Real.sqrt_div (mul_pos hα₁ hlam₁).le, hsq α₁ lam₁ hα₁ hlam₁, hsq α₂ lam₂ hα₂ hlam₂]
    dsimp [c₁, c₂]; field_simp [hlam₁.ne', hlam₂.ne', ha.ne', hb.ne']
  rw [hcoeff]; push_cast
  field_simp [hw0, hc₁.ne', hc₂.ne', sinh_ne_zero_of_re_pos hz₂_re, cosh_ne_zero_of_re_pos hz₂_re]
/-- `contConvFactor` is continuous on `{s : ℂ | 0 ≤ s.re}`. -/
theorem continuousOn_contConvFactor_re_nonneg {α₁ α₂ lam₁ lam₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b)
    (θ : ℝ) : ContinuousOn (contConvFactor α₁ α₂ lam₁ lam₂ a b θ) {s : ℂ | 0 ≤ s.re} := by
  let f : ℂ → ℂ := fun s ↦ ((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) *
    (Complex.mulCoth (((Real.sqrt (α₁ / lam₁) * a : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) /
     Complex.mulCoth (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)))
  refine ContinuousOn.congr (fun s hs ↦ ?_) fun s hs ↦
    contConvFactor_eq_mulCoth_div hα₁ hα₂ hlam₁ hlam₂ ha hb θ hs
  have hc₁ : 0 < Real.sqrt (α₁ / lam₁) * a := mul_pos (Real.sqrt_pos.mpr (div_pos hα₁ hlam₁)) ha
  have hc₂ : 0 < Real.sqrt (α₂ / lam₂) * b := mul_pos (Real.sqrt_pos.mpr (div_pos hα₂ hlam₂)) hb
  have hpow : ContinuousAt (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) s :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hs) (by norm_num)
  have hmc (c : ℝ) (hc : 0 < c) : ContinuousAt
      (fun w : ℂ ↦ Complex.mulCoth ((c : ℂ) * w ^ (1 / 2 : ℂ))) s := by
    refine ContinuousAt.comp (g := Complex.mulCoth) ?_ (continuousAt_const.mul hpow)
    rcases eq_or_ne s 0 with rfl | hs0; · simpa using Complex.continuousAt_mulCoth_zero
    exact continuousAt_mulCoth_of_re_pos (by simpa using mul_pos hc (re_cpow_half_pos hs hs0))
  have h2_ne : Complex.mulCoth (((Real.sqrt (α₂ / lam₂) * b : ℝ) : ℂ) * s ^ (1 / 2 : ℂ)) ≠ 0 := by
    rcases eq_or_ne s 0 with rfl | hs0; · simp
    exact mulCoth_ne_zero_of_re_pos (by simpa using mul_pos hc₂ (re_cpow_half_pos hs hs0))
  exact (continuousAt_const.sub (continuousAt_const.mul
    ((hmc _ hc₁).div (hmc _ hc₂) h2_ne))).continuousWithinAt
private lemma tendsto_contConvFactor_ofReal_atTop {α₁ α₂ lam₁ lam₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b)
    (θ : ℝ) : Tendsto (fun s : ℝ ↦ contConvFactor α₁ α₂ lam₁ lam₂ a b θ (s : ℂ)) atTop
      (𝓝 (((1 - θ - θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ))) := by
  let c₁ := Real.sqrt (α₁ / lam₁) * a; let c₂ := Real.sqrt (α₂ / lam₂) * b
  have hc₁ : 0 < c₁ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₁ hlam₁)) ha
  have hc₂ : 0 < c₂ := mul_pos (Real.sqrt_pos.mpr (div_pos hα₂ hlam₂)) hb
  have hsqrt : Tendsto Real.sqrt atTop atTop := Filter.tendsto_atTop_atTop.mpr fun B ↦
    ⟨max B 0 ^ 2, fun _ hx ↦ (le_max_left B 0).trans (Real.le_sqrt_of_sq_le hx)⟩
  have hcoth : Tendsto (fun s : ℝ ↦ (Real.coth (c₁ * Real.sqrt s) : ℂ)) atTop (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp
      (Real.tendsto_coth_atTop.comp (hsqrt.const_mul_atTop hc₁))
  have htanh : Tendsto (fun s : ℝ ↦ (Real.tanh (c₂ * Real.sqrt s) : ℂ)) atTop (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp
      (Real.tendsto_tanh_atTop.comp (hsqrt.const_mul_atTop hc₂))
  have hlim := ((tendsto_const_nhds (x := ((1 - θ : ℝ) : ℂ))).sub
    ((tendsto_const_nhds (x :=
      ((θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ)).mul hcoth).mul htanh))
  rw [show ((1 - θ : ℝ) : ℂ) - ((θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ) * 1 * 1 =
      ((1 - θ - θ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) : ℝ) : ℂ) by push_cast; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hcpow : (s : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt s : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hs.le,
      Real.sqrt_eq_rpow]
  have htanh_real (x : ℝ) : Complex.tanh (x : ℂ) = (Real.tanh x : ℂ) := by
    rw [Complex.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div,
      Complex.ofReal_sinh, Complex.ofReal_cosh]
  rw [contConvFactor_of_ne_zero _ _ _ _ _ _ _ (ofReal_ne_zero.mpr hs.ne'), hcpow,
    ← Complex.ofReal_mul c₁, Complex.coth_ofReal, ← Complex.ofReal_mul c₂, htanh_real]
/-- Along `s : ℝ → +∞`, `contConvFactor` at `optimalRelaxationParam` tends to `0`. -/
theorem tendsto_contConvFactor_optimalRelaxationParam_atTop {α₁ α₂ lam₁ lam₂ a b : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s : ℝ ↦
        contConvFactor α₁ α₂ lam₁ lam₂ a b (optimalRelaxationParam α₁ α₂ lam₁ lam₂) (s : ℂ))
      atTop (𝓝 0) := by
  have hp₁ := Real.sqrt_pos.mpr (mul_pos hα₁ hlam₁)
  have hp₂ := Real.sqrt_pos.mpr (mul_pos hα₂ hlam₂)
  have hzero : 1 - optimalRelaxationParam α₁ α₂ lam₁ lam₂ -
      optimalRelaxationParam α₁ α₂ lam₁ lam₂ * Real.sqrt ((α₁ * lam₁) / (α₂ * lam₂)) = 0 := by
    rw [optimalRelaxationParam_def, Real.sqrt_div (mul_pos hα₁ hlam₁).le]
    field_simp [(add_pos hp₁ hp₂).ne', hp₂.ne']; ring
  simpa [hzero] using tendsto_contConvFactor_ofReal_atTop hα₁ hα₂ hlam₁ hlam₂ ha hb
    (optimalRelaxationParam α₁ α₂ lam₁ lam₂)
/-- Concrete discrepancy witness on the `Simple` case (`α₁ = 4, α₂ = λ₁ = λ₂ = a = b = 1`). -/
theorem contConvFactor_erratum_printedOptimalRelaxationParam_simple :
    printedOptimalRelaxationParam 4 1 1 1 = 2 / 3 ∧ printedOptimalRelaxationParam 4 1 1 1 ≠ 1 / 3 ∧
      Tendsto (fun s : ℝ ↦
          contConvFactor 4 1 1 1 1 1 (printedOptimalRelaxationParam 4 1 1 1) (s : ℂ))
        atTop (𝓝 (-1)) ∧ optimalRelaxationParam 4 1 1 1 = 1 / 3 ∧
      Tendsto (fun s : ℝ ↦
          contConvFactor 4 1 1 1 1 1 (optimalRelaxationParam 4 1 1 1) (s : ℂ)) atTop (𝓝 0) := by
  have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpr : printedOptimalRelaxationParam 4 1 1 1 = 2 / 3 := by
    rw [printedOptimalRelaxationParam_def, mul_one, mul_one, hs4, Real.sqrt_one]; norm_num
  have hop : optimalRelaxationParam 4 1 1 1 = 1 / 3 := by
    rw [optimalRelaxationParam_def, mul_one, mul_one, hs4, Real.sqrt_one]; norm_num
  have hlim := tendsto_contConvFactor_ofReal_atTop (by norm_num : (0 : ℝ) < 4) one_pos one_pos
    one_pos one_pos one_pos (printedOptimalRelaxationParam 4 1 1 1)
  rw [show ((1 - printedOptimalRelaxationParam 4 1 1 1 -
      printedOptimalRelaxationParam 4 1 1 1 * Real.sqrt ((4 * 1) / (1 * 1)) : ℝ) : ℂ) = -1 by
    rw [hpr, mul_one, mul_one, div_one, hs4]; norm_num] at hlim
  exact ⟨hpr, by linarith, hlim, hop,
    tendsto_contConvFactor_optimalRelaxationParam_atTop (by norm_num) one_pos one_pos one_pos
      one_pos one_pos⟩
/-- Implicit-Euler time-discrete Fourier convergence factor $\hat{\rho}^{IE}(z) =
\hat{\rho}((1 - e^{-z}) / \Delta t)$. -/
noncomputable def timeDiscConvFactor (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (z : ℂ) : ℂ :=
  contConvFactor α₁ α₂ lam₁ lam₂ a b θ ((1 - Complex.exp (-z)) / (Δt : ℂ))
/-- Definitional unfolding of `timeDiscConvFactor`. -/
theorem timeDiscConvFactor_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (z : ℂ) :
    timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ z =
      contConvFactor α₁ α₂ lam₁ lam₂ a b θ ((1 - Complex.exp (-z)) / (Δt : ℂ)) := rfl
/-- Value of `timeDiscConvFactor` at `z = 0`. -/
@[simp, grind =] theorem timeDiscConvFactor_zero (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) :
    timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ 0 =
      ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) := by simp [timeDiscConvFactor_def]
/-- `timeDiscConvFactor` is continuous on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_timeDiscConvFactor_re_nonneg {α₁ α₂ lam₁ lam₂ a b Δt : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b)
    (hΔt : 0 < Δt) (θ : ℝ) :
    ContinuousOn (timeDiscConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ) {z : ℂ | 0 ≤ z.re} :=
  (continuousOn_contConvFactor_re_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb θ).comp
    (by fun_prop : Continuous fun z : ℂ ↦ (1 - Complex.exp (-z)) / (Δt : ℂ)).continuousOn
    fun _ hz ↦ re_one_sub_exp_neg_div_nonneg hz hΔt

/-! ### Spatial-frequency symbol, CFL number, characteristic roots, and Chebyshev polynomials -/

/-- Spatial-frequency parameter $s_m(z) = \frac{\alpha_m \Delta x_m^2 (1 - e^{-z})}{2 \lambda_m
\Delta t}$. -/
noncomputable def spatialFreqParam (αm lamm Δxm Δt : ℝ) (z : ℂ) : ℂ :=
  ((αm * Δxm ^ 2 : ℝ) : ℂ) * (1 - Complex.exp (-z)) / ((2 * lamm * Δt : ℝ) : ℂ)
/-- Definitional unfolding of `spatialFreqParam`. -/
theorem spatialFreqParam_def (αm lamm Δxm Δt : ℝ) (z : ℂ) :
    spatialFreqParam αm lamm Δxm Δt z =
      ((αm * Δxm ^ 2 : ℝ) : ℂ) * (1 - Complex.exp (-z)) / ((2 * lamm * Δt : ℝ) : ℂ) := rfl
/-- Value of `spatialFreqParam` at `z = 0`. -/
@[simp, grind =] theorem spatialFreqParam_zero (αm lamm Δxm Δt : ℝ) :
    spatialFreqParam αm lamm Δxm Δt 0 = 0 := by simp [spatialFreqParam_def]
/-- Subsolver diffusive CFL number $c_m = (\lambda_m \Delta t) / (\alpha_m \Delta x_m^2)$. -/
noncomputable def subsolverCFL (αm lamm Δxm Δt : ℝ) : ℝ := (lamm * Δt) / (αm * Δxm ^ 2)
/-- Definitional unfolding of `subsolverCFL`. -/
theorem subsolverCFL_def (αm lamm Δxm Δt : ℝ) :
    subsolverCFL αm lamm Δxm Δt = (lamm * Δt) / (αm * Δxm ^ 2) := rfl
/-- Positivity of `subsolverCFL` for positive parameters. -/
theorem subsolverCFL_pos {αm lamm Δxm Δt : ℝ} (hαm : 0 < αm) (hlamm : 0 < lamm)
    (hΔxm : 0 < Δxm) (hΔt : 0 < Δt) : 0 < subsolverCFL αm lamm Δxm Δt := by
  rw [subsolverCFL_def]; positivity
/-- Uniform bound on `spatialFreqParam` by `(subsolverCFL)⁻¹` on `{z : ℂ | 0 ≤ z.re}`. -/
theorem norm_spatialFreqParam_le_inv_subsolverCFL {αm lamm Δxm Δt r : ℝ} (hαm : 0 < αm)
    (hlamm : 0 < lamm) (hΔxm : 0 < Δxm) (hΔt : 0 < Δt) (hr : 0 ≤ r) (ω : ℝ) :
    ‖spatialFreqParam αm lamm Δxm Δt (((r * Δt : ℝ) : ℂ) + Complex.I * ω)‖ ≤
      (subsolverCFL αm lamm Δxm Δt)⁻¹ := by
  rw [spatialFreqParam_def, subsolverCFL_def, norm_div, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2 := norm_one_sub_exp_neg_le_two (by simp [mul_nonneg hr hΔt.le] :
    0 ≤ (((r * Δt : ℝ) : ℂ) + Complex.I * ω).re)
  rw [← show (αm * Δxm ^ 2) * 2 / (2 * lamm * Δt) = ((lamm * Δt) / (αm * Δxm ^ 2))⁻¹ by
    field_simp [hαm.ne', hlamm.ne', hΔxm.ne', hΔt.ne']]; gcongr
/-- Positive characteristic root $r_+(\sigma) = 1 + \sigma / 2 + \sigma^{1/2} (1 + \sigma /
4)^{1/2}$. -/
noncomputable def charRootPlus (σ : ℂ) : ℂ :=
  1 + σ / 2 + σ ^ (1 / 2 : ℂ) * (1 + σ / 4) ^ (1 / 2 : ℂ)
/-- Definitional unfolding of `charRootPlus`. -/
theorem charRootPlus_def (σ : ℂ) :
    charRootPlus σ = 1 + σ / 2 + σ ^ (1 / 2 : ℂ) * (1 + σ / 4) ^ (1 / 2 : ℂ) := rfl
/-- Negative characteristic root $r_-(\sigma) = 1 + \sigma / 2 - \sigma^{1/2} (1 + \sigma /
4)^{1/2}$. -/
noncomputable def charRootMinus (σ : ℂ) : ℂ :=
  1 + σ / 2 - σ ^ (1 / 2 : ℂ) * (1 + σ / 4) ^ (1 / 2 : ℂ)
/-- Definitional unfolding of `charRootMinus`. -/
theorem charRootMinus_def (σ : ℂ) :
    charRootMinus σ = 1 + σ / 2 - σ ^ (1 / 2 : ℂ) * (1 + σ / 4) ^ (1 / 2 : ℂ) := rfl
/-- Sum of characteristic roots equals `2 + σ`. -/
theorem charRootPlus_add_charRootMinus (σ : ℂ) :
    charRootPlus σ + charRootMinus σ = 2 + σ := by rw [charRootPlus_def, charRootMinus_def]; ring
/-- Product of characteristic roots equals `1`. -/
theorem charRootPlus_mul_charRootMinus (σ : ℂ) : charRootPlus σ * charRootMinus σ = 1 := by
  rw [charRootPlus_def, charRootMinus_def]
  have hsq : (σ ^ (1 / 2 : ℂ) * (1 + σ / 4) ^ (1 / 2 : ℂ)) ^ 2 = σ * (1 + σ / 4) := by
    rw [mul_pow, cpow_half_sq, cpow_half_sq]
  linear_combination -hsq
/-- `charRootPlus σ` satisfies `r^2 - (2 + σ) r + 1 = 0`. -/
theorem charRootPlus_quad (σ : ℂ) : charRootPlus σ ^ 2 - (2 + σ) * charRootPlus σ + 1 = 0 := by
  rw [← charRootPlus_add_charRootMinus σ, ← charRootPlus_mul_charRootMinus σ]; ring
/-- `charRootMinus σ` satisfies `r^2 - (2 + σ) r + 1 = 0`. -/
theorem charRootMinus_quad (σ : ℂ) : charRootMinus σ ^ 2 - (2 + σ) * charRootMinus σ + 1 = 0 := by
  rw [← charRootPlus_add_charRootMinus σ, ← charRootPlus_mul_charRootMinus σ]; ring
/-- Subproblem characteristic root $r_{m, +}(z) = \mathrm{charRootPlus}(2 s_m(z))$. -/
noncomputable def subproblemCharRootPlus (αm lamm Δxm Δt : ℝ) (z : ℂ) : ℂ :=
  charRootPlus (2 * spatialFreqParam αm lamm Δxm Δt z)
/-- Definitional unfolding of `subproblemCharRootPlus`. -/
theorem subproblemCharRootPlus_def (αm lamm Δxm Δt : ℝ) (z : ℂ) :
    subproblemCharRootPlus αm lamm Δxm Δt z =
      charRootPlus (2 * spatialFreqParam αm lamm Δxm Δt z) := rfl
/-- Subproblem characteristic root $r_{m, -}(z) = \mathrm{charRootMinus}(2 s_m(z))$. -/
noncomputable def subproblemCharRootMinus (αm lamm Δxm Δt : ℝ) (z : ℂ) : ℂ :=
  charRootMinus (2 * spatialFreqParam αm lamm Δxm Δt z)
/-- Definitional unfolding of `subproblemCharRootMinus`. -/
theorem subproblemCharRootMinus_def (αm lamm Δxm Δt : ℝ) (z : ℂ) :
    subproblemCharRootMinus αm lamm Δxm Δt z =
      charRootMinus (2 * spatialFreqParam αm lamm Δxm Δt z) := rfl
private lemma two_mul_spatialFreqParam_eq {αm lamm Δxm Δt : ℝ} (hlamm : lamm ≠ 0) (hΔt : Δt ≠ 0)
    (z : ℂ) : 2 * spatialFreqParam αm lamm Δxm Δt z =
      ((αm : ℂ) * (1 - Complex.exp (-z)) / (lamm : ℂ)) * ((Δxm ^ 2 / Δt : ℝ) : ℂ) := by
  rw [spatialFreqParam_def]; push_cast
  field_simp [ofReal_ne_zero.mpr hlamm, ofReal_ne_zero.mpr hΔt]
/-- Exact formula for `subproblemCharRootPlus` in terms of physical and mesh parameters. -/
theorem subproblemCharRootPlus_eq {αm lamm Δxm Δt : ℝ} (hlamm : lamm ≠ 0) (hΔt : Δt ≠ 0) (z : ℂ) :
    subproblemCharRootPlus αm lamm Δxm Δt z =
      1 + ((αm : ℂ) * (1 - Complex.exp (-z)) / (2 * (lamm : ℂ))) * ((Δxm ^ 2 / Δt : ℝ) : ℂ) +
        (((αm : ℂ) * (1 - Complex.exp (-z)) / (lamm : ℂ)) * ((Δxm ^ 2 / Δt : ℝ) : ℂ)) ^
          (1 / 2 : ℂ) * (1 + ((αm : ℂ) * (1 - Complex.exp (-z)) / (4 * (lamm : ℂ))) *
          ((Δxm ^ 2 / Δt : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [subproblemCharRootPlus_def, charRootPlus_def, two_mul_spatialFreqParam_eq hlamm hΔt z]
  congr 2; · ring
  · congr 2; ring
/-- Exact formula for `subproblemCharRootMinus` in terms of physical and mesh parameters. -/
theorem subproblemCharRootMinus_eq {αm lamm Δxm Δt : ℝ} (hlamm : lamm ≠ 0) (hΔt : Δt ≠ 0) (z : ℂ) :
    subproblemCharRootMinus αm lamm Δxm Δt z =
      1 + ((αm : ℂ) * (1 - Complex.exp (-z)) / (2 * (lamm : ℂ))) * ((Δxm ^ 2 / Δt : ℝ) : ℂ) -
        (((αm : ℂ) * (1 - Complex.exp (-z)) / (lamm : ℂ)) * ((Δxm ^ 2 / Δt : ℝ) : ℂ)) ^
          (1 / 2 : ℂ) * (1 + ((αm : ℂ) * (1 - Complex.exp (-z)) / (4 * (lamm : ℂ))) *
          ((Δxm ^ 2 / Δt : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [subproblemCharRootMinus_def, charRootMinus_def, two_mul_spatialFreqParam_eq hlamm hΔt z]
  congr 2; · ring
  · congr 2; ring
/-- Shifted Chebyshev polynomial of the second kind `P_n(σ)`. -/
def chebSecondShift : ℕ → ℂ → ℂ
  | 0, _ => 0 | 1, _ => 1 | n + 2, σ => (2 + σ) * chebSecondShift (n + 1) σ - chebSecondShift n σ
/-- Base value `chebSecondShift 0 σ = 0`. -/
@[simp, grind =] theorem chebSecondShift_zero (σ : ℂ) : chebSecondShift 0 σ = 0 := rfl
/-- Base value `chebSecondShift 1 σ = 1`. -/
@[simp, grind =] theorem chebSecondShift_one (σ : ℂ) : chebSecondShift 1 σ = 1 := rfl
/-- Recurrence relation for `chebSecondShift`. -/
theorem chebSecondShift_succ_succ (n : ℕ) (σ : ℂ) :
    chebSecondShift (n + 2) σ = (2 + σ) * chebSecondShift (n + 1) σ - chebSecondShift n σ := rfl
/-- Value of `chebSecondShift` at `σ = 0`. -/
@[simp, grind =] theorem chebSecondShift_at_zero (n : ℕ) : chebSecondShift n 0 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · simp
    · simp
    · rw [chebSecondShift_succ_succ, ih (n + 1) (by omega), ih n (by omega)]; push_cast; ring
/-- Shifted Chebyshev polynomial of the first kind `Q_n(σ)`. -/
def chebFirstShift : ℕ → ℂ → ℂ
  | 0, _ => 2 | 1, σ => 2 + σ | n + 2, σ => (2 + σ) * chebFirstShift (n + 1) σ - chebFirstShift n σ
/-- Base value `chebFirstShift 0 σ = 2`. -/
@[simp, grind =] theorem chebFirstShift_zero (σ : ℂ) : chebFirstShift 0 σ = 2 := rfl
/-- Base value `chebFirstShift 1 σ = 2 + σ`. -/
@[simp, grind =] theorem chebFirstShift_one (σ : ℂ) : chebFirstShift 1 σ = 2 + σ := rfl
/-- Recurrence relation for `chebFirstShift`. -/
theorem chebFirstShift_succ_succ (n : ℕ) (σ : ℂ) :
    chebFirstShift (n + 2) σ = (2 + σ) * chebFirstShift (n + 1) σ - chebFirstShift n σ := rfl
/-- Value of `chebFirstShift` at `σ = 0`. -/
@[simp, grind =] theorem chebFirstShift_at_zero (n : ℕ) : chebFirstShift n 0 = 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · simp
    · simp
    · rw [chebFirstShift_succ_succ, ih (n + 1) (by omega), ih n (by omega)]; ring
private lemma continuous_chebRec (f : ℕ → ℂ → ℂ)
    (hf_rec : ∀ n σ, f (n + 2) σ = (2 + σ) * f (n + 1) σ - f n σ)
    (hf0 : Continuous (f 0)) (hf1 : Continuous (f 1)) (n : ℕ) : Continuous (f n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · exact hf0
    · exact hf1
    · simp only [funext (hf_rec n)]
      exact ((continuous_const.add continuous_id).mul (ih (n + 1) (by omega))).sub (ih n (by omega))
/-- Continuity of `chebSecondShift n` on `ℂ`. -/
@[continuity, fun_prop] theorem continuous_chebSecondShift (n : ℕ) :
    Continuous (chebSecondShift n) :=
  continuous_chebRec chebSecondShift chebSecondShift_succ_succ
    (by rw [show chebSecondShift 0 = fun _ ↦ 0 from rfl]; exact continuous_const)
    (by rw [show chebSecondShift 1 = fun _ ↦ 1 from rfl]; exact continuous_const) n
/-- Continuity of `chebFirstShift n` on `ℂ`. -/
@[continuity, fun_prop] theorem continuous_chebFirstShift (n : ℕ) :
    Continuous (chebFirstShift n) :=
  continuous_chebRec chebFirstShift chebFirstShift_succ_succ
    (by rw [show chebFirstShift 0 = fun _ ↦ 2 from rfl]; exact continuous_const)
    (by rw [show chebFirstShift 1 = fun σ ↦ 2 + σ from rfl]
        exact continuous_const.add continuous_id) n
/-- Difference identity `chebSecondShift (n + 1) σ - chebSecondShift (n - 1) σ = chebFirstShift n σ`
for `1 ≤ n`. -/
theorem chebSecondShift_succ_sub_pred {n : ℕ} (hn : 1 ≤ n) (σ : ℂ) :
    chebSecondShift (n + 1) σ - chebSecondShift (n - 1) σ = chebFirstShift n σ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m; · simp [chebSecondShift_succ_succ]
    · simp [chebSecondShift_succ_succ, chebFirstShift_succ_succ]; ring
    · have ih1 := ih (m + 1) (by omega); have ih2 := ih m (by omega)
      have hrec4 := chebSecondShift_succ_succ (m + 2) σ
      have hrec2 := chebSecondShift_succ_succ m σ
      have hq3 := chebFirstShift_succ_succ (m + 1) σ
      change chebSecondShift (m + 4) σ - chebSecondShift (m + 2) σ = chebFirstShift (m + 3) σ
      change chebSecondShift (m + 3) σ - chebSecondShift (m + 1) σ = chebFirstShift (m + 2) σ
        at ih1
      change chebSecondShift (m + 2) σ - chebSecondShift m σ = chebFirstShift (m + 1) σ at ih2
      linear_combination hrec4 - hrec2 - hq3 + (2 + σ) * ih1 - ih2
/-- Binet identity `(charRootPlus σ - charRootMinus σ) * chebSecondShift n σ =
charRootPlus σ ^ n - charRootMinus σ ^ n`. -/
theorem charRoot_sub_mul_chebSecondShift (n : ℕ) (σ : ℂ) :
    (charRootPlus σ - charRootMinus σ) * chebSecondShift n σ =
      charRootPlus σ ^ n - charRootMinus σ ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · simp
    · simp
    · have ih1 := ih (n + 1) (by omega); have ih2 := ih n (by omega)
      have hp : charRootPlus σ * charRootPlus σ - (2 + σ) * charRootPlus σ + 1 = 0 := by
        simpa [sq] using charRootPlus_quad σ
      have hm : charRootMinus σ * charRootMinus σ - (2 + σ) * charRootMinus σ + 1 = 0 := by
        simpa [sq] using charRootMinus_quad σ
      rw [chebSecondShift_succ_succ]; simp only [pow_succ] at ih1 ⊢
      linear_combination (2 + σ) * ih1 - ih2 - (charRootPlus σ ^ n) * hp +
        (charRootMinus σ ^ n) * hm
/-- Binet identity `chebFirstShift n σ = charRootPlus σ ^ n + charRootMinus σ ^ n`. -/
theorem chebFirstShift_eq_pow_add_pow (n : ℕ) (σ : ℂ) :
    chebFirstShift n σ = charRootPlus σ ^ n + charRootMinus σ ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n; · simp; ring
    · simp [charRootPlus_add_charRootMinus]
    · have ih1 := ih (n + 1) (by omega); have ih2 := ih n (by omega)
      have hp : charRootPlus σ * charRootPlus σ - (2 + σ) * charRootPlus σ + 1 = 0 := by
        simpa [sq] using charRootPlus_quad σ
      have hm : charRootMinus σ * charRootMinus σ - (2 + σ) * charRootMinus σ + 1 = 0 := by
        simpa [sq] using charRootMinus_quad σ
      rw [chebFirstShift_succ_succ]; simp only [pow_succ] at ih1 ⊢
      linear_combination (2 + σ) * ih1 - ih2 - (charRootPlus σ ^ n) * hp -
        (charRootMinus σ ^ n) * hm
/-- Root-difference product identity for `chebFirstShift` when `1 ≤ n`. -/
theorem charRoot_sub_mul_chebFirstShift {n : ℕ} (hn : 1 ≤ n) (σ : ℂ) :
    (charRootPlus σ - charRootMinus σ) * chebFirstShift n σ =
      charRootPlus σ ^ (n + 1) - charRootMinus σ ^ (n + 1) -
        charRootPlus σ ^ (n - 1) + charRootMinus σ ^ (n - 1) := by
  rw [← chebSecondShift_succ_sub_pred hn, mul_sub, charRoot_sub_mul_chebSecondShift,
    charRoot_sub_mul_chebSecondShift]; ring
private lemma norm_charRootPlus_ne_norm_charRootMinus {σ : ℂ} (hσ : 0 ≤ σ.re) (hσ0 : σ ≠ 0) :
    ‖charRootPlus σ‖ ≠ ‖charRootMinus σ‖ := by
  intro heq; set r₁ := charRootPlus σ; set r₂ := charRootMinus σ
  have hmul := charRootPlus_mul_charRootMinus σ
  have hn1 : ‖r₁‖ = 1 := by
    have hnm : ‖r₁‖ * ‖r₂‖ = 1 := by rw [← norm_mul, hmul, norm_one]
    nlinarith [norm_nonneg r₁]
  have hr1_ne : r₁ ≠ 0 := by rintro h; rw [h, norm_zero] at hn1; norm_num at hn1
  have hstar : r₁ * star r₁ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]; norm_num
  have hr2 : r₂ = star r₁ := mul_left_cancel₀ hr1_ne (hmul.trans hstar.symm)
  have hsum : 2 + σ = ((2 * r₁.re : ℝ) : ℂ) := by
    calc 2 + σ = r₁ + r₂ := (charRootPlus_add_charRootMinus σ).symm
      _ = r₁ + star r₁ := by rw [hr2]
      _ = ((2 * r₁.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [two_mul]
  have him : σ.im = 0 := by simpa using congrArg Complex.im hsum
  have hre : 2 + σ.re ≤ 2 := by
    have h := congrArg Complex.re hsum
    have hle : r₁.re ≤ 1 := by simpa [hn1] using Complex.re_le_norm r₁
    simp only [add_re, re_ofNat, ofReal_re] at h; linarith
  exact hσ0 (Complex.ext (by rw [Complex.zero_re]; linarith) him)
private lemma charRoot_sub_ne_zero {σ : ℂ} (hσ : 0 ≤ σ.re) (hσ0 : σ ≠ 0) :
    charRootPlus σ - charRootMinus σ ≠ 0 := fun h ↦
  norm_charRootPlus_ne_norm_charRootMinus hσ hσ0 (by rw [sub_eq_zero.mp h])
/-- On `{σ : ℂ | 0 ≤ σ.re}`, `chebSecondShift n σ` never vanishes for `1 ≤ n`. -/
theorem chebSecondShift_ne_zero_of_re_nonneg {n : ℕ} (hn : 1 ≤ n) {σ : ℂ} (hσ : 0 ≤ σ.re) :
    chebSecondShift n σ ≠ 0 := by
  rcases eq_or_ne σ 0 with rfl | hσ0
  · rw [chebSecondShift_at_zero]; exact Nat.cast_ne_zero.mpr (by omega)
  · intro hz; have hbin := charRoot_sub_mul_chebSecondShift n σ; rw [hz, mul_zero] at hbin
    have hn0 : n ≠ 0 := by omega
    exact norm_charRootPlus_ne_norm_charRootMinus hσ hσ0
      ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn0).mp
        (by simpa only [norm_pow] using congrArg norm (sub_eq_zero.mp hbin.symm)))
/-- On `{σ : ℂ | 0 ≤ σ.re}`, `chebFirstShift n σ` never vanishes for `1 ≤ n`. -/
theorem chebFirstShift_ne_zero_of_re_nonneg {n : ℕ} (hn : 1 ≤ n) {σ : ℂ} (hσ : 0 ≤ σ.re) :
    chebFirstShift n σ ≠ 0 := by
  rcases eq_or_ne σ 0 with rfl | hσ0
  · rw [chebFirstShift_at_zero]; norm_num
  · intro hz; have hbin := chebFirstShift_eq_pow_add_pow n σ; rw [hz] at hbin
    have hn0 : n ≠ 0 := by omega
    exact norm_charRootPlus_ne_norm_charRootMinus hσ hσ0
      ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn0).mp (by
        simpa only [norm_pow, norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left hbin.symm)))
/-- Auxiliary subdomain transfer quotient `chebSecondShift n σ / chebFirstShift n σ`. -/
noncomputable def subdomainTransferAux (n : ℕ) (σ : ℂ) : ℂ :=
  chebSecondShift n σ / chebFirstShift n σ
/-- Definitional unfolding of `subdomainTransferAux`. -/
theorem subdomainTransferAux_def (n : ℕ) (σ : ℂ) :
    subdomainTransferAux n σ = chebSecondShift n σ / chebFirstShift n σ := rfl
/-- Value of `subdomainTransferAux` at `σ = 0`. -/
@[simp, grind =] theorem subdomainTransferAux_zero_arg (n : ℕ) :
    subdomainTransferAux n 0 = (n : ℂ) / 2 := by simp [subdomainTransferAux_def]
/-- Subdomain transfer function `f_m(z) = subdomainTransferAux nm (2 * s_m(z))`. -/
noncomputable def subdomainTransfer (αm lamm Δxm Δt : ℝ) (nm : ℕ) (z : ℂ) : ℂ :=
  subdomainTransferAux nm (2 * spatialFreqParam αm lamm Δxm Δt z)
/-- Definitional unfolding of `subdomainTransfer`. -/
theorem subdomainTransfer_def (αm lamm Δxm Δt : ℝ) (nm : ℕ) (z : ℂ) :
    subdomainTransfer αm lamm Δxm Δt nm z =
      subdomainTransferAux nm (2 * spatialFreqParam αm lamm Δxm Δt z) := rfl
/-- Value of `subdomainTransfer` at `z = 0`. -/
@[simp, grind =] theorem subdomainTransfer_zero (αm lamm Δxm Δt : ℝ) (nm : ℕ) :
    subdomainTransfer αm lamm Δxm Δt nm 0 = (nm : ℂ) / 2 := by simp [subdomainTransfer_def]
private lemma two_mul_spatialFreqParam_re_nonneg {αm lamm Δxm Δt : ℝ}
    (hαm : 0 ≤ αm) (hlamm : 0 < lamm) (hΔt : 0 < Δt) {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ (2 * spatialFreqParam αm lamm Δxm Δt z).re := by
  have h1 : 0 ≤ (1 - Complex.exp (-z)).re := by
    have hd := re_one_sub_exp_neg_div_nonneg hz hΔt; rw [Complex.div_ofReal_re] at hd
    exact nonneg_of_mul_nonneg_left hd (inv_pos.mpr hΔt)
  rw [spatialFreqParam_def, show 2 * (((αm * Δxm ^ 2 : ℝ) : ℂ) * (1 - Complex.exp (-z)) /
    ((2 * lamm * Δt : ℝ) : ℂ)) = ((αm * Δxm ^ 2 / (lamm * Δt) : ℝ) : ℂ) * (1 - Complex.exp (-z))
    by push_cast; field_simp [ofReal_ne_zero.mpr hlamm.ne', ofReal_ne_zero.mpr hΔt.ne'],
    Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) h1
/-- Characteristic-root quotient representation of `subdomainTransfer` away from `exp (-z) = 1`. -/
theorem subdomainTransfer_eq_root_quotient {αm lamm Δxm Δt : ℝ}
    (hαm : 0 < αm) (hlamm : 0 < lamm) (_hΔxm : 0 < Δxm) (hΔt : 0 < Δt) {nm : ℕ} (hnm : 1 ≤ nm)
    {z : ℂ} (hz : 0 ≤ z.re) (hexp : 1 - Complex.exp (-z) ≠ 0) :
    subdomainTransfer αm lamm Δxm Δt nm z =
      (subproblemCharRootPlus αm lamm Δxm Δt z ^ nm -
          subproblemCharRootMinus αm lamm Δxm Δt z ^ nm) /
        (subproblemCharRootPlus αm lamm Δxm Δt z ^ (nm + 1) -
          subproblemCharRootMinus αm lamm Δxm Δt z ^ (nm + 1) -
          subproblemCharRootPlus αm lamm Δxm Δt z ^ (nm - 1) +
          subproblemCharRootMinus αm lamm Δxm Δt z ^ (nm - 1)) := by
  set σ : ℂ := 2 * spatialFreqParam αm lamm Δxm Δt z
  have hσ_ne : σ ≠ 0 := by
    change 2 * spatialFreqParam αm lamm Δxm Δt z ≠ 0
    rw [two_mul_spatialFreqParam_eq hlamm.ne' hΔt.ne' z]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hαm.ne') hexp)
      (ofReal_ne_zero.mpr hlamm.ne')) (ofReal_ne_zero.mpr (by positivity))
  have hdiff_ne := charRoot_sub_ne_zero
    (two_mul_spatialFreqParam_re_nonneg (Δxm := Δxm) hαm.le hlamm hΔt hz) hσ_ne
  rw [subdomainTransfer_def, subproblemCharRootPlus_def, subproblemCharRootMinus_def]
  change subdomainTransferAux nm σ = _
  rw [subdomainTransferAux_def, ← charRoot_sub_mul_chebSecondShift nm σ,
    ← charRoot_sub_mul_chebFirstShift hnm σ, mul_div_mul_left _ _ hdiff_ne]

/-! ### Closed-form solution of complex spatial difference BVPs -/

private lemma fin_recurrence_eq_chebSecondShift {n : ℕ} {σ : ℂ} (u : Fin (n + 2) → ℂ)
    (hu0 : u 0 = 0) (hrec : ∀ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ n), σ * u ⟨i, by omega⟩ -
      (u ⟨i + 1, by omega⟩ - 2 * u ⟨i, by omega⟩ + u ⟨i - 1, by omega⟩) = 0) :
    ∀ (i : ℕ) (hi : i ≤ n + 1), u ⟨i, by omega⟩ = chebSecondShift i σ * u ⟨1, by omega⟩ := by
  intro i hi; induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i; · change u 0 = _; simp [hu0]
    · simp
    · have hi1 := ih (i + 1) (by omega) (by omega); have hi0 := ih i (by omega) (by omega)
      have hstep := hrec (i + 1) ⟨by omega, by omega⟩
      have h2 : (⟨(i + 1) + 1, by omega⟩ : Fin (n + 2)) = ⟨i + 2, by omega⟩ := by ext; simp
      have h0 : (⟨(i + 1) - 1, by omega⟩ : Fin (n + 2)) = ⟨i, by omega⟩ := by ext; simp
      rw [h2, h0] at hstep
      have hu2 : u ⟨i + 2, by omega⟩ = (2 + σ) * u ⟨i + 1, by omega⟩ - u ⟨i, by omega⟩ := by
        linear_combination -hstep
      rw [hu2, hi1, hi0, chebSecondShift_succ_succ]; ring
/-- Closed-form Chebyshev solution and discrete Neumann boundary derivative for subproblem 1. -/
theorem complexSubproblem1_solution {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {σ₁ hHat : ℂ} (hσ₁ : 0 ≤ σ₁.re)
    (u₁ : Fin (n₁ + 2) → ℂ) (hu0 : u₁ 0 = 0) (hun : u₁ ⟨n₁, by omega⟩ = hHat)
    (hrec : ∀ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁), σ₁ * u₁ ⟨i, by omega⟩ -
      (u₁ ⟨i + 1, by omega⟩ - 2 * u₁ ⟨i, by omega⟩ + u₁ ⟨i - 1, by omega⟩) = 0) :
    (∀ (i : ℕ) (hi : i ≤ n₁ + 1),
      u₁ ⟨i, by omega⟩ = (chebSecondShift i σ₁ / chebSecondShift n₁ σ₁) * hHat) ∧
      u₁ ⟨n₁ + 1, by omega⟩ - u₁ ⟨n₁ - 1, by omega⟩ = (subdomainTransferAux n₁ σ₁)⁻¹ * hHat := by
  have hform := fin_recurrence_eq_chebSecondShift u₁ hu0 hrec
  have hu1 : u₁ ⟨1, by omega⟩ = hHat / chebSecondShift n₁ σ₁ := by
    have h := hform n₁ (by omega); rw [hun] at h
    exact (eq_div_iff_mul_eq (chebSecondShift_ne_zero_of_re_nonneg hn₁ hσ₁)).mpr
      (by rw [mul_comm]; exact h.symm)
  have hsol : ∀ (i : ℕ) (hi : i ≤ n₁ + 1),
      u₁ ⟨i, by omega⟩ = (chebSecondShift i σ₁ / chebSecondShift n₁ σ₁) * hHat := fun i hi ↦ by
    rw [hform i hi, hu1]; ring
  refine ⟨hsol, ?_⟩
  rw [hsol (n₁ + 1) (by omega), hsol (n₁ - 1) (by omega), subdomainTransferAux_def, inv_div,
    ← sub_mul, div_sub_div_same, chebSecondShift_succ_sub_pred hn₁]
/-- Characteristic-root quotient form of `complexSubproblem1_solution` when `σ₁ ≠ 0`. -/
theorem complexSubproblem1_solution_root_quotient {n₁ : ℕ} (hn₁ : 1 ≤ n₁) {σ₁ hHat : ℂ}
    (hσ₁ : 0 ≤ σ₁.re) (hσ₁_ne : σ₁ ≠ 0) (u₁ : Fin (n₁ + 2) → ℂ) (hu0 : u₁ 0 = 0)
    (hun : u₁ ⟨n₁, by omega⟩ = hHat) (hrec : ∀ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₁),
      σ₁ * u₁ ⟨i, by omega⟩ -
        (u₁ ⟨i + 1, by omega⟩ - 2 * u₁ ⟨i, by omega⟩ + u₁ ⟨i - 1, by omega⟩) = 0) :
    ∀ (i : ℕ) (hi : i ≤ n₁ + 1),
      u₁ ⟨i, by omega⟩ = ((charRootPlus σ₁ ^ i - charRootMinus σ₁ ^ i) /
        (charRootPlus σ₁ ^ n₁ - charRootMinus σ₁ ^ n₁)) * hHat := fun i hi ↦ by
  rw [(complexSubproblem1_solution hn₁ hσ₁ u₁ hu0 hun hrec).1 i hi,
    ← charRoot_sub_mul_chebSecondShift i σ₁, ← charRoot_sub_mul_chebSecondShift n₁ σ₁,
    mul_div_mul_left _ _ (charRoot_sub_ne_zero hσ₁ hσ₁_ne)]
/-- Closed-form Chebyshev solution and interface value for subproblem 2. -/
theorem complexSubproblem2_solution {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {σ₂ cFlux : ℂ} (hσ₂ : 0 ≤ σ₂.re)
    (u₂ : Fin (n₂ + 2) → ℂ) (hu0 : u₂ 0 = 0) (hrec : ∀ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂),
      σ₂ * u₂ ⟨i, by omega⟩ -
        (u₂ ⟨i + 1, by omega⟩ - 2 * u₂ ⟨i, by omega⟩ + u₂ ⟨i - 1, by omega⟩) = 0)
    (hflux : (u₂ ⟨n₂ + 1, by omega⟩ - u₂ ⟨n₂ - 1, by omega⟩) + cFlux = 0) :
    (∀ (i : ℕ) (hi : i ≤ n₂ + 1),
      u₂ ⟨i, by omega⟩ = -(chebSecondShift i σ₂ / chebFirstShift n₂ σ₂) * cFlux) ∧
      u₂ ⟨n₂, by omega⟩ = -subdomainTransferAux n₂ σ₂ * cFlux := by
  have hform := fin_recurrence_eq_chebSecondShift u₂ hu0 hrec
  have hu1 : u₂ ⟨1, by omega⟩ = -cFlux / chebFirstShift n₂ σ₂ := by
    refine (eq_div_iff_mul_eq (chebFirstShift_ne_zero_of_re_nonneg hn₂ hσ₂)).mpr ?_
    rw [mul_comm, ← chebSecondShift_succ_sub_pred hn₂ σ₂, sub_mul, ← hform (n₂ + 1) (by omega),
      ← hform (n₂ - 1) (by omega)]; exact eq_neg_of_add_eq_zero_left hflux
  have hsol : ∀ (i : ℕ) (hi : i ≤ n₂ + 1),
      u₂ ⟨i, by omega⟩ = -(chebSecondShift i σ₂ / chebFirstShift n₂ σ₂) * cFlux := fun i hi ↦ by
    rw [hform i hi, hu1]; ring
  exact ⟨hsol, by rw [hsol n₂ (by omega), subdomainTransferAux_def]⟩
/-- Characteristic-root quotient form of `complexSubproblem2_solution` when `σ₂ ≠ 0`. -/
theorem complexSubproblem2_solution_root_quotient {n₂ : ℕ} (hn₂ : 1 ≤ n₂) {σ₂ cFlux : ℂ}
    (hσ₂ : 0 ≤ σ₂.re) (hσ₂_ne : σ₂ ≠ 0) (u₂ : Fin (n₂ + 2) → ℂ) (hu0 : u₂ 0 = 0)
    (hrec : ∀ (i : ℕ) (hi : 1 ≤ i ∧ i ≤ n₂), σ₂ * u₂ ⟨i, by omega⟩ -
      (u₂ ⟨i + 1, by omega⟩ - 2 * u₂ ⟨i, by omega⟩ + u₂ ⟨i - 1, by omega⟩) = 0)
    (hflux : (u₂ ⟨n₂ + 1, by omega⟩ - u₂ ⟨n₂ - 1, by omega⟩) + cFlux = 0) :
    ∀ (i : ℕ) (hi : i ≤ n₂ + 1),
      u₂ ⟨i, by omega⟩ = -((charRootPlus σ₂ ^ i - charRootMinus σ₂ ^ i) /
        (charRootPlus σ₂ ^ (n₂ + 1) - charRootMinus σ₂ ^ (n₂ + 1) -
          charRootPlus σ₂ ^ (n₂ - 1) + charRootMinus σ₂ ^ (n₂ - 1))) * cFlux := fun i hi ↦ by
  rw [(complexSubproblem2_solution hn₂ hσ₂ u₂ hu0 hrec hflux).1 i hi,
    ← charRoot_sub_mul_chebSecondShift i σ₂, ← charRoot_sub_mul_chebFirstShift hn₂ σ₂,
    mul_div_mul_left _ _ (charRoot_sub_ne_zero hσ₂ hσ₂_ne)]

/-! ### Fully discrete convergence factor -/

/-- Fully discrete Fourier-transformed DNWR convergence factor $\hat{\rho}_{FD}^{IE}(z)$. -/
noncomputable def dnwrFDConvFactor (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ : ℕ) (z : ℂ) : ℂ :=
  ((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * (b / (n₂ : ℝ))) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
    (subdomainTransfer α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂ z /
      subdomainTransfer α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁ z)
/-- Definitional unfolding of `dnwrFDConvFactor`. -/
theorem dnwrFDConvFactor_def (α₁ α₂ lam₁ lam₂ a b Δt θ : ℝ) (n₁ n₂ : ℕ) (z : ℂ) :
    dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ z =
      ((1 - θ : ℝ) : ℂ) - ((θ * (lam₁ * (b / (n₂ : ℝ))) / (lam₂ * (a / (n₁ : ℝ))) : ℝ) : ℂ) *
        (subdomainTransfer α₂ lam₂ (b / (n₂ : ℝ)) Δt n₂ z /
          subdomainTransfer α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁ z) := rfl
/-- Value of `dnwrFDConvFactor` at `z = 0`. -/
@[simp, grind =] theorem dnwrFDConvFactor_zero (α₁ α₂ lam₁ : ℝ) {lam₂ a b : ℝ} (hlam₂ : lam₂ ≠ 0)
    (ha : a ≠ 0) (_hb : b ≠ 0) (Δt θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ 0 =
      ((1 - θ - θ * (lam₁ * b) / (lam₂ * a) : ℝ) : ℂ) := by
  have hn₁C : (n₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₂C : (n₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dnwrFDConvFactor_def, subdomainTransfer_zero, subdomainTransfer_zero]; push_cast
  field_simp [ofReal_ne_zero.mpr hlam₂, ofReal_ne_zero.mpr ha, hn₁C, hn₂C]
/-- In the symmetric case (`α₁ = α₂`, `λ₁ = λ₂`, `a = b`, `n₁ = n₂`, `θ = 1 / 2`),
`dnwrFDConvFactor` vanishes identically on `{z : ℂ | 0 ≤ z.re}`. -/
theorem dnwrFDConvFactor_symmetric_half {α lam a Δt : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (ha : 0 < a) (hΔt : 0 < Δt) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 ≤ z.re) :
    dnwrFDConvFactor α α lam lam a a Δt (1 / 2) n n z = 0 := by
  have hσ_re := two_mul_spatialFreqParam_re_nonneg (Δxm := a / (n : ℝ)) hα.le hlam hΔt hz
  have hf_ne : subdomainTransfer α lam (a / (n : ℝ)) Δt n z ≠ 0 := by
    rw [subdomainTransfer_def, subdomainTransferAux_def]
    exact div_ne_zero (chebSecondShift_ne_zero_of_re_nonneg hn hσ_re)
      (chebFirstShift_ne_zero_of_re_nonneg hn hσ_re)
  have hden : lam * (a / (n : ℝ)) ≠ 0 :=
    mul_ne_zero hlam.ne' (div_ne_zero ha.ne' (Nat.cast_ne_zero.mpr (by omega)))
  rw [dnwrFDConvFactor_def, div_self hf_ne, mul_one, mul_div_assoc, div_self hden, mul_one]
  norm_num
private lemma continuousOn_subdomainTransfer_re_nonneg {αm lamm Δxm Δt : ℝ}
    (hαm : 0 ≤ αm) (hlamm : 0 < lamm) (hΔt : 0 < Δt) {nm : ℕ} (hnm : 1 ≤ nm) :
    ContinuousOn (subdomainTransfer αm lamm Δxm Δt nm) {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  have hσ_cont : Continuous (fun w : ℂ ↦ 2 * spatialFreqParam αm lamm Δxm Δt w) := by
    simp only [funext (spatialFreqParam_def αm lamm Δxm Δt)]; fun_prop
  have hQ_ne := chebFirstShift_ne_zero_of_re_nonneg hnm
    (two_mul_spatialFreqParam_re_nonneg (Δxm := Δxm) hαm hlamm hΔt hz)
  exact (((continuous_chebSecondShift nm).comp hσ_cont).continuousAt.div
    ((continuous_chebFirstShift nm).comp hσ_cont).continuousAt hQ_ne).continuousWithinAt
/-- `dnwrFDConvFactor` is continuous on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_dnwrFDConvFactor_re_nonneg {α₁ α₂ lam₁ lam₂ a b Δt : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (_ha : 0 < a) (_hb : 0 < b)
    (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ContinuousOn (dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂) {z : ℂ | 0 ≤ z.re} := by
  intro z hz
  have h1 := continuousOn_subdomainTransfer_re_nonneg (Δxm := a / (n₁ : ℝ)) hα₁.le hlam₁ hΔt
    hn₁ z hz
  have h2 := continuousOn_subdomainTransfer_re_nonneg (Δxm := b / (n₂ : ℝ)) hα₂.le hlam₂ hΔt
    hn₂ z hz
  have hne : subdomainTransfer α₁ lam₁ (a / (n₁ : ℝ)) Δt n₁ z ≠ 0 := by
    rw [subdomainTransfer_def, subdomainTransferAux_def]
    have hσ_re := two_mul_spatialFreqParam_re_nonneg (Δxm := a / (n₁ : ℝ)) hα₁.le hlam₁ hΔt hz
    exact div_ne_zero (chebSecondShift_ne_zero_of_re_nonneg hn₁ hσ_re)
      (chebFirstShift_ne_zero_of_re_nonneg hn₁ hσ_re)
  exact (continuousWithinAt_const.sub (continuousWithinAt_const.mul (h2.div h1 hne))).congr
    (fun w _ ↦ (dnwrFDConvFactor_def α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ w).symm)
    (dnwrFDConvFactor_def α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ z).symm
/-- For `0 ≤ r` and `0 < Δt`, `ω ↦ dnwrFDConvFactor ... ((r * Δt : ℝ) + I * ω)` is continuous. -/
theorem continuous_dnwrFDConvFactor_freq {α₁ α₂ lam₁ lam₂ a b Δt r : ℝ} (hα₁ : 0 < α₁)
    (hα₂ : 0 < α₂) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ha : 0 < a) (hb : 0 < b)
    (hΔt : 0 < Δt) (θ : ℝ) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hr : 0 ≤ r) :
    Continuous (fun ω : ℝ ↦
      dnwrFDConvFactor α₁ α₂ lam₁ lam₂ a b Δt θ n₁ n₂ (((r * Δt : ℝ) : ℂ) + Complex.I * ω)) :=
  (continuousOn_dnwrFDConvFactor_re_nonneg hα₁ hα₂ hlam₁ hlam₂ ha hb hΔt θ hn₁
    hn₂).comp_continuous (by fun_prop) fun _ ↦ by simp [mul_nonneg hr hΔt.le]


end Papers.arxiv_2610_01475

end
