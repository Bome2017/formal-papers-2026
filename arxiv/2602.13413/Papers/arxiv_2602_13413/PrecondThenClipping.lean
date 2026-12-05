module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13413.Preconditioner

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Preconditioning-Then-Clipping Analysis under Heavy-Tailed Noise

This module formalizes the one-step theoretical analysis of the Preconditioning-Then-Clipping
update `x_{k+1} = x_k - η min(1, τ / ‖D_k gBar_k‖) D_k gBar_k` for `arXiv:2602.13413v1` (*Why is
Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned SGD
under Heavy-Tailed Noise*, Yuchen Fang, James Demmel, and Javad Lavaei), proved under standard
Lean axioms.

In the small-gradient regime `‖∇f(x_k)‖ < τ / (2 M_D)`, we bound the clipping bias `ε_k^b` and
fluctuation variance `𝔼_k[‖ε_k^u‖^2]`, establish the one-step expected smoothness bound retaining
the preconditioner-noise cross term `-(η - L η^2 M_D) ⟪∇f(x_k), 𝔼_k[D_k ε_k^u]⟫`, and derive the
worst-case upper bound containing the `O(η M_D τ^(2 - p) σ^p)` variance penalty. In the
large-gradient regime `‖∇f(x_k)‖ ≥ τ / (2 M_D)`, we prove that selecting `τ` at (or above)
`precondThenClipThreshold m_D M_D p σ` and `0 ≤ η ≤ m_D / (24 L M_D^2)` yields expected descent.

## Main declarations

* `Papers.arxiv_2602_13413.precondThenClip_bias_and_variance_le`: upper bounds on
  `‖clipBiasErr‖` and `∫ ‖clipUnbiasedErr‖^2` when `‖gradient f x‖ < τ / (2 * M_D)`.
* `Papers.arxiv_2602_13413.precondThenClip_small_grad_step_bound`: expected one-step objective
  bound in the small-gradient regime exposing the preconditioner-noise covariance term.
* `Papers.arxiv_2602_13413.precondThenClip_small_grad_intermediate_bound`: intermediate
  worst-case expected step bound in terms of `‖clipBiasErr‖^2` and `∫ ‖clipUnbiasedErr‖^2`.
* `Papers.arxiv_2602_13413.precondThenClip_small_grad_worst_case_bound`: worst-case expected
  one-step bound in terms of `upsilon1` and `upsilon2` when `‖gradient f x‖ < τ / (2 * M_D)`.
* `Papers.arxiv_2602_13413.precondThenClip_large_grad_descent_of_threshold_le`,
  `Papers.arxiv_2602_13413.precondThenClip_large_grad_descent`,
  `Papers.arxiv_2602_13413.precondThenClip_large_grad_descent_lt`: expected one-step objective
  descent in the large-gradient regime `τ / (2 * M_D) ≤ ‖gradient f x‖`.

## Source correspondence

* `sec/4_analysis.tex` (`arXiv:2602.13413v1`): `\label{subsec:clipping2}` (lines 106–120).
* `sec/appendix_C.tex` (`arXiv:2602.13413v1`): Preconditioning-Then-Clipping subsection
  (lines 262–581), including `\label{lemmac8}`.

## Formalization Notes

In the small-gradient expected step bounds (`sec/4_analysis.tex` lines 110–117 and
`sec/appendix_C.tex` lines 338–344, 379–384), the stepsize condition `0 ≤ η` and
`η ≤ 1 / (L * M_D)` is included so `0 ≤ η - L * η ^ 2 * M_D` holds without assuming `M_D > 1`.
In the large-gradient descent bound, `0 ≤ η` is included alongside
`η ≤ m_D / (24 * L * M_D ^ 2)`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Internal real, measurability, and integrability helpers -/

section RealHelpers

private lemma tau_pos_of_norm_lt_div {v_norm τ M_D : ℝ} (hv : 0 ≤ v_norm) (hM : 0 < M_D)
    (hlt : v_norm < τ / (2 * M_D)) : 0 < τ :=
  (div_pos_iff_of_pos_right (by positivity : 0 < 2 * M_D)).mp (hv.trans_lt hlt)

private lemma eta_sub_sq_nonneg {η L M_D : ℝ} (hL : 0 < L) (hM : 0 < M_D)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    0 ≤ η - L * η ^ 2 * M_D := by
  have hprod : η * (L * M_D) ≤ 1 := (le_div_iff₀ (mul_pos hL hM)).mp hη₁
  linarith [mul_le_mul_of_nonneg_left hprod hη₀]

private lemma sqrt_ratio_le_of_le {m_D M_D : ℝ} (hm : 0 < m_D) (hmM : m_D ≤ M_D) :
    m_D / (4 * M_D) ≤ Real.sqrt m_D / (3 * Real.sqrt M_D) := by
  have hM : 0 < M_D := hm.trans_le hmM
  have hsm : 0 < Real.sqrt m_D := Real.sqrt_pos.mpr hm
  have hsM : 0 < Real.sqrt M_D := Real.sqrt_pos.mpr hM
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.sqrt_le_sqrt hmM, Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hM.le,
    mul_nonneg hsm.le hsM.le]

private lemma threshold_error_one_le {m_D M_D p σ τ : ℝ}
    (hm : 0 < m_D) (hmM : m_D ≤ M_D) (hp1 : 1 < p) (hσ : 0 ≤ σ) (hτ_pos : 0 < τ)
    (hτ3 : 64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)) ≤ τ) :
    Real.sqrt M_D * (τ * Real.sqrt m_D / (4 * M_D)) ^ (1 - p) * M_D ^ (p / 2) * σ ^ p ≤
      τ * m_D / (12 * M_D) := by
  have hM : 0 < M_D := hm.trans_le hmM
  have hp_pos : 0 < p := by linarith
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · rw [Real.zero_rpow hp_pos.ne', mul_zero]; positivity
  · have h3_le : (3 : ℝ) ^ (1 / p) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ hp1.le hp_pos.le)).trans_eq (Real.rpow_one 3)
    have hexp_le : (p + 1) / (2 * p) ≤ (3 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hκ_pow : (M_D / m_D) ^ ((p + 1) / (2 * p)) ≤ (M_D / m_D) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hm).mpr hmM) hexp_le
    have hM52 : M_D * (M_D / m_D) ^ (3 / 2 : ℝ) = M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ) := by
      rw [Real.div_rpow hM.le hm.le, ← mul_div_assoc]
      congr 1
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hM, Real.rpow_one]
    set B := 4 * (3 : ℝ) ^ (1 / p) * σ * M_D * (M_D / m_D) ^ ((p + 1) / (2 * p))
    have hB_le_τ : B ≤ τ := by
      have h1 : 4 * (3 : ℝ) ^ (1 / p) * (σ * M_D) ≤ 64 * (σ * M_D) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 := mul_le_mul h1 hκ_pow (by positivity) (by positivity)
      calc
        B ≤ 64 * σ * M_D * (M_D / m_D) ^ (3 / 2 : ℝ) := by linarith
        _ = 64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)) := by rw [mul_assoc (64 * σ), hM52]
        _ ≤ τ := hτ3
    have hBp_le : B ^ p ≤ τ ^ p := Real.rpow_le_rpow (by positivity) hB_le_τ hp_pos.le
    have hBp_eq : B ^ p = 3 * (4 : ℝ) ^ p * σ ^ p * M_D ^ p *
        (M_D ^ ((p + 1) / 2) / m_D ^ ((p + 1) / 2)) := by
      dsimp only [B]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hM.le, Real.mul_rpow (by positivity) hσ_pos.le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num) (1 / p) p, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity) ((p + 1) / (2 * p)) p,
        show (p + 1) / (2 * p) * p = (p + 1) / 2 by field_simp [hp_pos.ne'],
        Real.div_rpow hM.le hm.le]
      ring
    have ha_eq : (τ * Real.sqrt m_D / (4 * M_D)) ^ (1 - p) =
        (τ / τ ^ p) * (m_D / m_D ^ ((p + 1) / 2)) /
          (((4 : ℝ) / (4 : ℝ) ^ p) * (M_D / M_D ^ p)) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hτ_pos.le (Real.sqrt_nonneg _), Real.mul_rpow (by positivity) hM.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le,
        Real.rpow_sub hτ_pos, Real.rpow_one,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one,
        Real.rpow_sub hM, Real.rpow_one,
        show (1 / 2 : ℝ) * (1 - p) = 1 - (p + 1) / 2 by ring,
        Real.rpow_sub hm, Real.rpow_one]
    have hM_comb : Real.sqrt M_D * M_D ^ (p / 2) = M_D ^ ((p + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM]; congr 1; ring
    have h_ident :
        Real.sqrt M_D * (τ * Real.sqrt m_D / (4 * M_D)) ^ (1 - p) * M_D ^ (p / 2) * σ ^ p =
          (τ * m_D / (12 * M_D)) * (B ^ p / τ ^ p) := by
      rw [show Real.sqrt M_D * (τ * Real.sqrt m_D / (4 * M_D)) ^ (1 - p) * M_D ^ (p / 2) * σ ^ p =
          (Real.sqrt M_D * M_D ^ (p / 2)) * (τ * Real.sqrt m_D / (4 * M_D)) ^ (1 - p) * σ ^ p
          by ring, hM_comb, ha_eq, hBp_eq]
      have h4p : (4 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      have hMp : M_D ^ p ≠ 0 := (Real.rpow_pos_of_pos hM p).ne'
      have hmp : m_D ^ ((p + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
      have hτp : τ ^ p ≠ 0 := (Real.rpow_pos_of_pos hτ_pos p).ne'
      field_simp [hM.ne', h4p, hMp, hmp, hτp]; norm_num
    rw [h_ident]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_one (Real.rpow_pos_of_pos hτ_pos p)).mpr hBp_le) (by positivity)).trans_eq
      (mul_one _)

private lemma threshold_error_two_le {m_D M_D σ τ g_norm : ℝ}
    (hm : 0 < m_D) (hmM : m_D ≤ M_D) (hσ : 0 ≤ σ) (hτ_pos : 0 < τ)
    (hτ3 : 64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)) ≤ τ)
    (hgrad : τ / (2 * M_D) ≤ g_norm) :
    2 * τ * (1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D) * Real.sqrt M_D * σ ≤
      (τ * m_D / (12 * M_D)) * g_norm := by
  have hM : 0 < M_D := hm.trans_le hmM
  have hsm : 0 < Real.sqrt m_D := Real.sqrt_pos.mpr hm
  have hsM : 0 < Real.sqrt M_D := Real.sqrt_pos.mpr hM
  have hinv : 1 / Real.sqrt M_D ≤ 1 / Real.sqrt m_D :=
    one_div_le_one_div_of_le hsm (Real.sqrt_le_sqrt hmM)
  have hsum : 1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D ≤ 4 / (3 * Real.sqrt m_D) := by
    have h1 : 1 / (3 * Real.sqrt M_D) = (1 / 3) * (1 / Real.sqrt M_D) := by
      field_simp [hsM.ne']
    have h2 : 4 / (3 * Real.sqrt m_D) = (1 / 3) * (1 / Real.sqrt m_D) + 1 / Real.sqrt m_D := by
      field_simp [hsm.ne']; ring
    linarith
  have hM52 : M_D ^ (5 / 2 : ℝ) = M_D ^ 2 * Real.sqrt M_D := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hM, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hm32 : m_D ^ (3 / 2 : ℝ) = m_D * Real.sqrt m_D := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hτ3' : 64 * σ * (M_D ^ 2 * Real.sqrt M_D / (m_D * Real.sqrt m_D)) ≤ τ := by
    rwa [hM52, hm32] at hτ3
  have hstep1 :
      2 * τ * (1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D) * Real.sqrt M_D * σ ≤
        (8 / 3) * τ * (Real.sqrt M_D / Real.sqrt m_D) * σ := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * τ)) (mul_nonneg hsM.le hσ)
    linarith [show 2 * τ * (4 / (3 * Real.sqrt m_D)) * (Real.sqrt M_D * σ) =
        (8 / 3) * τ * (Real.sqrt M_D / Real.sqrt m_D) * σ by ring]
  have hstep2 :
      (8 / 3) * τ * (Real.sqrt M_D / Real.sqrt m_D) * σ ≤ τ ^ 2 * m_D / (24 * M_D ^ 2) := by
    have heq : (8 / 3) * τ * (Real.sqrt M_D / Real.sqrt m_D) * σ =
        (64 * σ * (M_D ^ 2 * Real.sqrt M_D / (m_D * Real.sqrt m_D))) *
          (τ * m_D / (24 * M_D ^ 2)) := by
      field_simp [hm.ne', hM.ne', hsm.ne']; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right hτ3' (by positivity)).trans_eq (by ring)
  have hstep3 : τ ^ 2 * m_D / (24 * M_D ^ 2) ≤ (τ * m_D / (12 * M_D)) * g_norm := by
    rw [show τ ^ 2 * m_D / (24 * M_D ^ 2) = (τ * m_D / (12 * M_D)) * (τ / (2 * M_D)) by ring]
    exact mul_le_mul_of_nonneg_left hgrad (by positivity)
  exact hstep1.trans (hstep2.trans hstep3)

end RealHelpers

section VectorAndMeasureHelpers

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]

private lemma integral_norm_clipUnbiasedErr_add_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gHat : Ω → EuclideanSpace ℝ ι} {C : ℝ} (_hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable gHat μ) (hbdd : ∀ ω, ‖gHat ω‖ ≤ C)
    (b : EuclideanSpace ℝ ι) :
    ∫ ω, ‖clipUnbiasedErr μ gHat ω + b‖ ^ 2 ∂μ =
      (∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2 := by
  have hgHat_int : Integrable gHat μ := Integrable.of_bound hmeas C (.of_forall hbdd)
  set μHat := ∫ ω', gHat ω' ∂μ
  have hμHat_norm : ‖μHat‖ ≤ C :=
    (norm_integral_le_integral_norm gHat).trans
      ((integral_mono hgHat_int.norm (integrable_const C) hbdd).trans_eq (by simp))
  set u : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipUnbiasedErr μ gHat ω
  have hu_eq : ∀ ω, u ω = gHat ω - μHat := fun ω ↦ clipUnbiasedErr_def μ gHat ω
  have hu_meas : AEStronglyMeasurable u μ := by
    rw [show u = fun ω ↦ gHat ω - μHat from funext hu_eq]
    exact hmeas.sub aestronglyMeasurable_const
  have hu_bdd : ∀ ω, ‖u ω‖ ≤ 2 * C := fun ω ↦ by
    rw [hu_eq ω]; linarith [norm_sub_le (gHat ω) μHat, hbdd ω]
  have hu_int : Integrable u μ := Integrable.of_bound hu_meas (2 * C) (.of_forall hu_bdd)
  have hu_zero : ∫ ω, u ω ∂μ = 0 := by
    rw [integral_congr_ae (.of_forall hu_eq), integral_sub hgHat_int (integrable_const μHat)]
    simp [μHat]
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hu_meas.norm.pow 2) ((2 * C) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu_bdd ω) 2
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪u ω, b⟫_ℝ) μ := by
    have h1 : (fun ω ↦ 2 * ⟪u ω, b⟫_ℝ) = fun ω ↦ 2 * ⟪b, u ω⟫_ℝ :=
      funext fun ω ↦ by rw [real_inner_comm]
    rw [h1]; exact ((innerSL ℝ b).integrable_comp hu_int).const_mul 2
  have hinner_zero : ∫ ω, 2 * ⟪u ω, b⟫_ℝ ∂μ = 0 := by
    have h1 : (fun ω ↦ 2 * ⟪u ω, b⟫_ℝ) = fun ω ↦ 2 * ((innerSL ℝ b) (u ω)) :=
      funext fun ω ↦ by simp [real_inner_comm]
    rw [h1, integral_const_mul, (innerSL ℝ b).integral_comp_comm hu_int, hu_zero, map_zero,
      mul_zero]
  calc
    ∫ ω, ‖u ω + b‖ ^ 2 ∂μ = ∫ ω, ((‖u ω‖ ^ 2 + 2 * ⟪u ω, b⟫_ℝ) + ‖b‖ ^ 2) ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ norm_add_sq_real (u ω) b)
    _ = (∫ ω, (‖u ω‖ ^ 2 + 2 * ⟪u ω, b⟫_ℝ) ∂μ) + ∫ _ : Ω, ‖b‖ ^ 2 ∂μ :=
      integral_add (hu_sq_int.add hinner_int) (integrable_const _)
    _ = (∫ ω, ‖u ω‖ ^ 2 ∂μ) + (∫ ω, 2 * ⟪u ω, b⟫_ℝ ∂μ) + ‖b‖ ^ 2 := by
      rw [integral_add hu_sq_int hinner_int]; simp
    _ = (∫ ω, ‖u ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2 := by rw [hinner_zero, add_zero]

private lemma integral_norm_le_of_isStepPBCM {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {p σ : ℝ}
    (hPBCM : IsStepPBCM μ f x gBar p σ) :
    ∫ ω, ‖gBar ω - gradient f x‖ ∂μ ≤ σ := by
  obtain ⟨hp1, _, hσ, hg_int, hgp_int, _, hgp_le⟩ := isStepPBCM_iff.mp hPBCM
  have hp_pos : 0 < p := by linarith
  set φ : Ω → ℝ := fun ω ↦ ‖gBar ω - gradient f x‖
  have hφ_int : Integrable φ μ := (hg_int.sub (integrable_const _)).norm
  have hφ_nonneg : ∀ ω, 0 ≤ φ ω := fun _ ↦ norm_nonneg _
  have hjensen : (∫ ω, φ ω ∂μ) ^ p ≤ ∫ ω, φ ω ^ p ∂μ :=
    (convexOn_rpow hp1.le).map_integral_le (Real.continuous_rpow_const hp_pos.le).continuousOn
      isClosed_Ici (.of_forall hφ_nonneg) hφ_int hgp_int
  have hint_nonneg : 0 ≤ ∫ ω, φ ω ∂μ := integral_nonneg hφ_nonneg
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg p) (hjensen.trans hgp_le)
    (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul hint_nonneg, ← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne',
    Real.rpow_one, Real.rpow_one] at h1

end VectorAndMeasureHelpers

section MatrixClippingHelpers

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

private lemma m_D_le_M_D_of_isStepUniformPrecond [Finite ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Matrix ι ι ℝ} {m_D M_D : ℝ} (hD : IsStepUniformPrecond μ D m_D M_D) :
    m_D ≤ M_D := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hm, _, _, hloew⟩ := isStepUniformPrecond_iff.mp hD
  have hne : Nonempty Ω := by
    by_contra! hemp
    have huniv : (univ : Set Ω) = ∅ := eq_empty_of_forall_notMem fun ω _ ↦ hemp.false ω
    have h1 : μ univ = 1 := measure_univ
    rw [huniv, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  exact (posDef_and_eigenvalue_bounds_of_loewner hm (hloew ω₀).1 (hloew ω₀).2).2.1

variable [Fintype ι] [DecidableEq ι]

private lemma precondThenClipGrad_eq_self_of_le {τ m_D : ℝ} {D : Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι} (hm : 0 < m_D) (hlo : m_D * ‖g‖ ≤ ‖D.toEuclideanLin g‖)
    (hle : ‖D.toEuclideanLin g‖ ≤ τ) :
    precondThenClipGrad τ D g = g := by
  rw [precondThenClipGrad_def]
  by_cases hg0 : g = 0
  · subst hg0; simp
  · have hpos : 0 < ‖D.toEuclideanLin g‖ := (mul_pos hm (norm_pos_iff.mpr hg0)).trans_le hlo
    rw [min_eq_left ((one_le_div hpos).mpr hle), one_smul]

private lemma precondThenClipGrad_eq_smul_of_lt {τ : ℝ} (hτ : 0 ≤ τ) {D : Matrix ι ι ℝ}
    {g : EuclideanSpace ℝ ι} (hlt : τ < ‖D.toEuclideanLin g‖) :
    precondThenClipGrad τ D g = (τ / ‖D.toEuclideanLin g‖) • g := by
  rw [precondThenClipGrad_def, min_eq_right ((div_le_one (hτ.trans_lt hlt)).mpr hlt.le)]

private lemma aestronglyMeasurable_toEuclideanLin {μ : Measure Ω}
    {D : Ω → Matrix ι ι ℝ} {v : Ω → EuclideanSpace ℝ ι}
    (hD : AEStronglyMeasurable D μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω ↦ (D ω).toEuclideanLin (v ω)) μ := by
  have hclm : Continuous (fun q : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      toEuclideanCLM (𝕜 := ℝ) q.1 q.2) := continuous_uncurry_toEuclideanCLM
  simpa only [Function.comp_def, toEuclideanCLM_apply] using
    hclm.comp_aestronglyMeasurable (hD.prodMk hv)

private lemma aestronglyMeasurable_precondThenClipGrad {μ : Measure Ω} (τ : ℝ)
    {D : Ω → Matrix ι ι ℝ} {gBar : Ω → EuclideanSpace ℝ ι}
    (hD : AEStronglyMeasurable D μ) (hg : AEStronglyMeasurable gBar μ) :
    AEStronglyMeasurable (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)) μ := by
  have hDg := aestronglyMeasurable_toEuclideanLin hD hg
  have hscale : AEStronglyMeasurable (fun ω ↦ min 1 (τ / ‖(D ω).toEuclideanLin (gBar ω)‖)) μ :=
    (aemeasurable_const.min (aemeasurable_const.div hDg.norm.aemeasurable)).aestronglyMeasurable
  rw [show (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)) =
      fun ω ↦ min 1 (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) • gBar ω from
    funext fun ω ↦ precondThenClipGrad_def τ (D ω) (gBar ω)]
  exact hscale.smul hg

variable [Nonempty ι]

private lemma norm_precondThenClipGrad_le {τ m_D M_D : ℝ} (hτ : 0 ≤ τ) (hm : 0 < m_D)
    {D : Matrix ι ι ℝ} (hlo : m_D • (1 : Matrix ι ι ℝ) ≤ D)
    (hhi : D ≤ M_D • (1 : Matrix ι ι ℝ)) (g : EuclideanSpace ℝ ι) :
    ‖precondThenClipGrad τ D g‖ ≤ τ / m_D := by
  have hb := (loewner_sqrt_and_norm_bounds hm hlo hhi (precondThenClipGrad τ D g)).2.2.2.2.2.2.1
  have h1 : m_D * ‖precondThenClipGrad τ D g‖ ≤ τ :=
    hb.trans ((congrArg norm (toEuclideanLin_precondThenClipGrad τ D g)).trans_le
      (norm_clipThenPrecondGrad_le hτ _))
  exact (le_div_iff₀ hm).mpr (by linarith)

omit [Nonempty ι] in
private lemma integrable_obj_precondThenClipStep {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {L η τ m_D M_D : ℝ} (hτ : 0 ≤ τ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (x : EuclideanSpace ℝ ι) {D : Ω → Matrix ι ι ℝ} {gBar : Ω → EuclideanSpace ℝ ι}
    (hD : IsStepUniformPrecond μ D m_D M_D) (hg : AEStronglyMeasurable gBar μ) :
    Integrable (fun ω ↦ f (precondThenClipStep η τ x (D ω) (gBar ω))) μ := by
  obtain ⟨_, _, hD_meas, _⟩ := isStepUniformPrecond_iff.mp hD
  have hDgHat_meas := aestronglyMeasurable_toEuclideanLin hD_meas
    (aestronglyMeasurable_precondThenClipGrad τ hD_meas hg)
  have hstep_meas : AEStronglyMeasurable
      (fun ω ↦ precondThenClipStep η τ x (D ω) (gBar ω)) μ := by
    rw [show (fun ω ↦ precondThenClipStep η τ x (D ω) (gBar ω)) =
        fun ω ↦ x - η • (D ω).toEuclideanLin (precondThenClipGrad τ (D ω) (gBar ω)) from
      funext fun ω ↦ precondThenClipStep_def η τ x (D ω) (gBar ω)]
    exact aestronglyMeasurable_const.sub (hDgHat_meas.const_smul η)
  set R := |η| * τ
  have hL_nonneg : 0 ≤ L := hsmooth.nonneg
  refine Integrable.of_bound (hsmooth.continuous.comp_aestronglyMeasurable hstep_meas)
    (|f x| + ‖gradient f x‖ * R + L / 2 * R ^ 2) (.of_forall fun ω ↦ ?_)
  have hy_sub : ‖precondThenClipStep η τ x (D ω) (gBar ω) - x‖ ≤ R := by
    rw [precondThenClipStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      toEuclideanLin_precondThenClipGrad]
    exact mul_le_mul_of_nonneg_left (norm_clipThenPrecondGrad_le hτ _) (abs_nonneg η)
  set y := precondThenClipStep η τ x (D ω) (gBar ω)
  have hlip := hsmooth.abs_sub_sub_inner_le x y
  have hinner : |⟪gradient f x, y - x⟫_ℝ| ≤ ‖gradient f x‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy_sub (norm_nonneg _))
  have hquad : L / 2 * ‖y - x‖ ^ 2 ≤ L / 2 * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_sub 2) (by positivity)
  rw [Real.norm_eq_abs]
  have htri :
      |f y| ≤ |f x| + |⟪gradient f x, y - x⟫_ℝ| + |f y - f x - ⟪gradient f x, y - x⟫_ℝ| := by
    conv_lhs => rw [show f y = f x + ⟪gradient f x, y - x⟫_ℝ +
      (f y - f x - ⟪gradient f x, y - x⟫_ℝ) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma integrable_small_grad_pieces {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Matrix ι ι ℝ} {gBar : Ω → EuclideanSpace ℝ ι} {m_D M_D τ : ℝ}
    (hτ : 0 ≤ τ) (hD : IsStepUniformPrecond μ D m_D M_D)
    (hg : AEStronglyMeasurable gBar μ) (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ‖(CFC.sqrt (D ω)).toEuclideanLin v‖ ^ 2) μ ∧
      Integrable (fun ω ↦ (D ω).toEuclideanLin
        (clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω)) μ ∧
      Integrable (fun ω ↦ ‖clipUnbiasedErr μ
        (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω‖ ^ 2) μ := by
  obtain ⟨hm, hM, hD_meas, hD_loew⟩ := isStepUniformPrecond_iff.mp hD
  have hPD : ∀ ω, (D ω).PosDef := fun ω ↦
    (posDef_and_eigenvalue_bounds_of_loewner hm (hD_loew ω).1 (hD_loew ω).2).1
  have hSv_int : Integrable (fun ω ↦ ‖(CFC.sqrt (D ω)).toEuclideanLin v‖ ^ 2) μ := by
    have hmeas := (aestronglyMeasurable_norm_sqrt_toEuclideanLin
      (fun ω ↦ (hPD ω).posSemidef) hD_meas (aestronglyMeasurable_const (b := v))).pow 2
    refine Integrable.of_bound hmeas (M_D * ‖v‖ ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 v).2.1
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)
  have hgHat_meas := aestronglyMeasurable_precondThenClipGrad τ hD_meas hg
  have hgHat_bdd : ∀ ω, ‖gHat ω‖ ≤ τ / m_D := fun ω ↦
    norm_precondThenClipGrad_le hτ hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
  have hgHat_int : Integrable gHat μ :=
    Integrable.of_bound hgHat_meas (τ / m_D) (.of_forall hgHat_bdd)
  have hμHat_le : ‖∫ ω', gHat ω' ∂μ‖ ≤ τ / m_D :=
    (norm_integral_le_integral_norm gHat).trans
      ((integral_mono hgHat_int.norm (integrable_const _) hgHat_bdd).trans_eq (by simp))
  set u : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipUnbiasedErr μ gHat ω
  have hu_meas : AEStronglyMeasurable u μ := by
    rw [show u = fun ω ↦ gHat ω - ∫ ω', gHat ω' ∂μ from
      funext fun ω ↦ clipUnbiasedErr_def μ gHat ω]
    exact hgHat_meas.sub aestronglyMeasurable_const
  have hu_bdd : ∀ ω, ‖u ω‖ ≤ 2 * (τ / m_D) := fun ω ↦ by
    rw [show u ω = gHat ω - ∫ ω', gHat ω' ∂μ from clipUnbiasedErr_def μ gHat ω]
    linarith [norm_sub_le (gHat ω) (∫ ω', gHat ω' ∂μ), hgHat_bdd ω]
  have hDu_int : Integrable (fun ω ↦ (D ω).toEuclideanLin (u ω)) μ := by
    refine Integrable.of_bound (aestronglyMeasurable_toEuclideanLin hD_meas hu_meas)
      (M_D * (2 * (τ / m_D))) (.of_forall fun ω ↦ ?_)
    exact (loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2
      (u ω)).2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (hu_bdd ω) hM.le)
  have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hu_meas.norm.pow 2) ((2 * (τ / m_D)) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hu_bdd ω) 2
  exact ⟨hSv_int, hDu_int, hu_sq_int⟩

end MatrixClippingHelpers

/-! ### Small-gradient bias and variance bounds -/

section SmallGradientBounds

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- In the small-gradient regime `‖gradient f x‖ < τ / (2 * M_D)`, the Preconditioning-Then-Clipping
estimator `gHat ω = precondThenClipGrad τ (D ω) (gBar ω)` satisfies
`‖clipBiasErr μ f x gHat‖ ≤ upsilon1 m_D M_D p * σ ^ p * τ ^ (1 - p)` and
`∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p`. -/
theorem precondThenClip_bias_and_variance_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {p σ m_D M_D τ : ℝ}
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / (2 * M_D)) :
    ‖clipBiasErr μ f x (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω))‖ ≤
        upsilon1 m_D M_D p * σ ^ p * τ ^ (1 - p) ∧
      ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω‖ ^ 2 ∂μ ≤
        upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p := by
  have hmM : m_D ≤ M_D := m_D_le_M_D_of_isStepUniformPrecond hD
  obtain ⟨hp1, hp2, _, hg_int, hgp_int, hg_mean, hgp_le⟩ := isStepPBCM_iff.mp hPBCM
  obtain ⟨hm, hM, hD_meas, hD_loew⟩ := isStepUniformPrecond_iff.mp hD
  set g := gradient f x
  have hτ : 0 < τ := tau_pos_of_norm_lt_div (norm_nonneg g) hM hgrad
  have hp_pos : 0 < p := by linarith
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)
  have hgHat_meas := aestronglyMeasurable_precondThenClipGrad τ hD_meas hg_int.aestronglyMeasurable
  have hgHat_bdd : ∀ ω, ‖gHat ω‖ ≤ τ / m_D := fun ω ↦
    norm_precondThenClipGrad_le hτ.le hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
  have hgHat_int : Integrable gHat μ :=
    Integrable.of_bound hgHat_meas (τ / m_D) (.of_forall hgHat_bdd)
  have hDg_lt : ∀ ω, ‖(D ω).toEuclideanLin g‖ < τ / 2 := fun ω ↦ by
    have hb := (loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 g).2.2.2.2.2.2.2
    exact hb.trans_lt ((mul_lt_mul_of_pos_left hgrad hM).trans_eq (by field_simp [hM.ne']))
  have hbias_pw : ∀ ω,
      ‖gHat ω - gBar ω‖ ≤ upsilon1 m_D M_D p * τ ^ (1 - p) * ‖gBar ω - g‖ ^ p := fun ω ↦ by
    have hloew_bar := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
    have hloew_del := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω - g)
    by_cases hle : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ τ
    · simp only [gHat, precondThenClipGrad_eq_self_of_le hm hloew_bar.2.2.2.2.2.2.1 hle,
        sub_self, norm_zero, upsilon1_def]
      positivity
    · push Not at hle
      have heq := precondThenClipGrad_eq_smul_of_lt hτ.le hle
      have hDg_pos : 0 < ‖(D ω).toEuclideanLin (gBar ω)‖ := hτ.trans hle
      have hdiv_le : τ / ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ 1 := (div_le_one hDg_pos).mpr hle.le
      have hdiff_norm :
          ‖gHat ω - gBar ω‖ = (1 - τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * ‖gBar ω‖ := by
        have hsub : gHat ω - gBar ω = (τ / ‖(D ω).toEuclideanLin (gBar ω)‖ - 1) • gBar ω := by
          simp only [gHat, heq, sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
      have hbar_le : ‖gBar ω‖ ≤ ‖(D ω).toEuclideanLin (gBar ω)‖ / m_D :=
        (le_div_iff₀ hm).mpr (by linarith [hloew_bar.2.2.2.2.2.2.1])
      have hstep1 : ‖gHat ω - gBar ω‖ ≤ (‖(D ω).toEuclideanLin (gBar ω)‖ - τ) / m_D := by
        rw [hdiff_norm]
        exact (mul_le_mul_of_nonneg_left hbar_le (by linarith)).trans_eq
          (by field_simp [hDg_pos.ne', hm.ne'])
      have htri : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤
          ‖(D ω).toEuclideanLin (gBar ω - g)‖ + ‖(D ω).toEuclideanLin g‖ := by
        rw [show (D ω).toEuclideanLin (gBar ω) =
          (D ω).toEuclideanLin (gBar ω - g) + (D ω).toEuclideanLin g by
          rw [← map_add, sub_add_cancel]]
        exact norm_add_le _ _
      have hdel_gt : τ / 2 < ‖(D ω).toEuclideanLin (gBar ω - g)‖ := by linarith [hDg_lt ω]
      have hdel_pos : 0 < ‖(D ω).toEuclideanLin (gBar ω - g)‖ := by linarith
      have hstep2 : (‖(D ω).toEuclideanLin (gBar ω)‖ - τ) / m_D ≤
          ‖(D ω).toEuclideanLin (gBar ω - g)‖ / m_D :=
        div_le_div_of_nonneg_right (by linarith [hDg_lt ω]) hm.le
      have hp_fac : ‖(D ω).toEuclideanLin (gBar ω - g)‖ ^ p ≤ M_D ^ p * ‖gBar ω - g‖ ^ p :=
        (Real.rpow_le_rpow (norm_nonneg _) hloew_del.2.2.2.2.2.2.2 hp_pos.le).trans_eq
          (Real.mul_rpow hM.le (norm_nonneg _))
      have h1mp_fac : ‖(D ω).toEuclideanLin (gBar ω - g)‖ ^ (1 - p) ≤
          τ ^ (1 - p) / (2 : ℝ) ^ (1 - p) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdel_gt.le (by linarith)).trans_eq
          (Real.div_rpow hτ.le (by norm_num : (0 : ℝ) ≤ 2) (1 - p))
      have hprod_le : ‖(D ω).toEuclideanLin (gBar ω - g)‖ ≤
          (M_D ^ p * ‖gBar ω - g‖ ^ p) * (τ ^ (1 - p) / (2 : ℝ) ^ (1 - p)) := by
        conv_lhs => rw [← Real.rpow_one ‖(D ω).toEuclideanLin (gBar ω - g)‖,
          show (1 : ℝ) = p + (1 - p) by ring, Real.rpow_add hdel_pos]
        exact mul_le_mul hp_fac h1mp_fac (by positivity) (by positivity)
      exact (hstep1.trans hstep2).trans ((div_le_div_of_nonneg_right hprod_le hm.le).trans_eq
        (by rw [upsilon1_def]; ring))
  have hbias_le : ‖clipBiasErr μ f x gHat‖ ≤ upsilon1 m_D M_D p * σ ^ p * τ ^ (1 - p) := by
    have hcb : clipBiasErr μ f x gHat = ∫ ω, (gHat ω - gBar ω) ∂μ := by
      rw [clipBiasErr_def]; change (∫ ω', gHat ω' ∂μ) - g = _
      rw [← hg_mean, ← integral_sub hgHat_int hg_int]
    rw [hcb]
    have hups_nonneg : 0 ≤ upsilon1 m_D M_D p * τ ^ (1 - p) := by rw [upsilon1_def]; positivity
    calc
      ‖∫ ω, (gHat ω - gBar ω) ∂μ‖ ≤ ∫ ω, ‖gHat ω - gBar ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, upsilon1 m_D M_D p * τ ^ (1 - p) * ‖gBar ω - g‖ ^ p ∂μ :=
        integral_mono (hgHat_int.sub hg_int).norm (hgp_int.const_mul _) hbias_pw
      _ = upsilon1 m_D M_D p * τ ^ (1 - p) * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ upsilon1 m_D M_D p * τ ^ (1 - p) * σ ^ p := mul_le_mul_of_nonneg_left hgp_le hups_nonneg
      _ = upsilon1 m_D M_D p * σ ^ p * τ ^ (1 - p) := by ring
  have hg_le_2m : ‖g‖ ≤ τ / (2 * m_D) :=
    hgrad.le.trans (div_le_div_of_nonneg_left hτ.le (by positivity) (by linarith))
  have hvar_pw : ∀ ω,
      ‖gHat ω - g‖ ^ 2 ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p := fun ω ↦ by
    have hloew_bar := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
    have hloew_del := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω - g)
    by_cases hle : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ τ
    · simp only [gHat, precondThenClipGrad_eq_self_of_le hm hloew_bar.2.2.2.2.2.2.1 hle]
      set d := ‖gBar ω - g‖
      rcases (norm_nonneg (gBar ω - g)).eq_or_lt with hd0 | hd_pos
      · rw [show d = 0 from hd0.symm, sq, mul_zero, upsilon2_def]; positivity
      · have hbar_le : ‖gBar ω‖ ≤ τ / m_D :=
          (le_div_iff₀ hm).mpr (by linarith [hloew_bar.2.2.2.2.2.2.1])
        have hd_le : d ≤ 3 * τ / (2 * m_D) :=
          (norm_sub_le _ _).trans ((add_le_add hbar_le hg_le_2m).trans_eq (by ring))
        have hd_2mp : d ^ (2 - p) ≤ (3 / (2 * m_D)) ^ (2 - p) * τ ^ (2 - p) := by
          calc
            d ^ (2 - p) ≤ (3 * τ / (2 * m_D)) ^ (2 - p) :=
              Real.rpow_le_rpow hd_pos.le hd_le (by linarith)
            _ = ((3 / (2 * m_D)) * τ) ^ (2 - p) := by congr 1; ring
            _ = (3 / (2 * m_D)) ^ (2 - p) * τ ^ (2 - p) := Real.mul_rpow (by positivity) hτ.le
        have hterm2_le : (3 / (2 * m_D)) ^ (2 - p) ≤ upsilon2 m_D M_D p := by
          rw [upsilon2_def]; linarith [show 0 ≤ 9 * M_D ^ p / m_D ^ 2 by positivity]
        calc
          d ^ 2 = d ^ (2 - p) * d ^ p := by
            symm; rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_two]
          _ ≤ ((3 / (2 * m_D)) ^ (2 - p) * τ ^ (2 - p)) * d ^ p :=
            mul_le_mul_of_nonneg_right hd_2mp (by positivity)
          _ ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * d ^ p :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hterm2_le (by positivity)) (by positivity)
    · push Not at hle
      have hsq_le : ‖gHat ω - g‖ ^ 2 ≤ 9 * τ ^ 2 / (4 * m_D ^ 2) := by
        have hn : ‖gHat ω - g‖ ≤ 3 * τ / (2 * m_D) :=
          (norm_sub_le _ _).trans ((add_le_add (hgHat_bdd ω) hg_le_2m).trans_eq (by ring))
        exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
      have htri : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤
          ‖(D ω).toEuclideanLin (gBar ω - g)‖ + ‖(D ω).toEuclideanLin g‖ := by
        rw [show (D ω).toEuclideanLin (gBar ω) =
          (D ω).toEuclideanLin (gBar ω - g) + (D ω).toEuclideanLin g by
          rw [← map_add, sub_add_cancel]]
        exact norm_add_le _ _
      have hone_le : 1 ≤ (2 * M_D / τ) * ‖gBar ω - g‖ := by
        have hτ_le : τ ≤ 2 * M_D * ‖gBar ω - g‖ := by
          linarith [hle, htri, hDg_lt ω, hloew_del.2.2.2.2.2.2.2]
        exact ((one_le_div hτ).mpr hτ_le).trans_eq (by ring)
      have hone_pow : 1 ≤ (2 : ℝ) ^ p * M_D ^ p / τ ^ p * ‖gBar ω - g‖ ^ p := by
        calc
          (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
          _ ≤ ((2 * M_D / τ) * ‖gBar ω - g‖) ^ p :=
            Real.rpow_le_rpow zero_le_one hone_le hp_pos.le
          _ = (2 : ℝ) ^ p * M_D ^ p / τ ^ p * ‖gBar ω - g‖ ^ p := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              Real.div_rpow (by positivity) hτ.le, Real.mul_rpow (by norm_num) hM.le]
      have h2p_le : (2 : ℝ) ^ p ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2).trans_eq (by norm_num)
      have hterm1_le : 9 * M_D ^ p / m_D ^ 2 ≤ upsilon2 m_D M_D p := by
        rw [upsilon2_def]; linarith [show 0 ≤ (3 / (2 * m_D)) ^ (2 - p) by positivity]
      calc
        ‖gHat ω - g‖ ^ 2 ≤ (9 * τ ^ 2 / (4 * m_D ^ 2)) *
            ((2 : ℝ) ^ p * M_D ^ p / τ ^ p * ‖gBar ω - g‖ ^ p) :=
          (by linarith : ‖gHat ω - g‖ ^ 2 ≤ 9 * τ ^ 2 / (4 * m_D ^ 2) * 1).trans
            (mul_le_mul_of_nonneg_left hone_pow (by positivity))
        _ ≤ (9 * τ ^ 2 / (4 * m_D ^ 2)) * (4 * M_D ^ p / τ ^ p * ‖gBar ω - g‖ ^ p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2p_le (by positivity))
              (by positivity)) (by positivity)) (by positivity)
        _ = (9 * M_D ^ p / m_D ^ 2) * (τ ^ 2 / τ ^ p) * ‖gBar ω - g‖ ^ p := by
          field_simp [hm.ne', (Real.rpow_pos_of_pos hτ p).ne']
        _ = (9 * M_D ^ p / m_D ^ 2) * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p := by
          rw [← Real.rpow_two τ, ← Real.rpow_sub hτ]
        _ ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hterm1_le (by positivity)) (by positivity)
  have hvar_le :
      ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p := by
    have hsum_eq : ∀ ω, clipUnbiasedErr μ gHat ω + clipBiasErr μ f x gHat = gHat ω - g :=
      fun ω ↦ by rw [clipUnbiasedErr_def, clipBiasErr_def]; exact sub_add_sub_cancel _ _ _
    have hsum_int :
        (∫ ω, ‖clipUnbiasedErr μ gHat ω + clipBiasErr μ f x gHat‖ ^ 2 ∂μ) =
          ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hsum_eq ω))
    have hpyth :
        ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ =
          (∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ) + ‖clipBiasErr μ f x gHat‖ ^ 2 := by
      rw [← hsum_int]
      exact integral_norm_clipUnbiasedErr_add_sq (div_nonneg hτ.le hm.le)
        hgHat_meas hgHat_bdd (clipBiasErr μ f x gHat)
    have htot_int : Integrable (fun ω ↦ ‖gHat ω - g‖ ^ 2) μ := by
      refine Integrable.of_bound
        ((hgHat_meas.sub (aestronglyMeasurable_const (b := g))).norm.pow 2)
        ((τ / m_D + ‖g‖) ^ 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : ‖gHat ω - g‖ ≤ τ / m_D + ‖g‖ := by
        linarith [norm_sub_le (gHat ω) g, hgHat_bdd ω]
      exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
    have hups2_nonneg : 0 ≤ upsilon2 m_D M_D p * τ ^ (2 - p) := by rw [upsilon2_def]; positivity
    calc
      ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ := by
        linarith [sq_nonneg ‖clipBiasErr μ f x gHat‖]
      _ ≤ ∫ ω, upsilon2 m_D M_D p * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p ∂μ :=
        integral_mono htot_int (hgp_int.const_mul _) hvar_pw
      _ = upsilon2 m_D M_D p * τ ^ (2 - p) * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p := mul_le_mul_of_nonneg_left hgp_le hups2_nonneg
  exact ⟨hbias_le, hvar_le⟩

/-! ### Small-gradient one-step expected objective bounds -/

/-- Expected one-step objective upper bound for Preconditioning-Then-Clipping in the
small-gradient regime `‖gradient f x‖ < τ / (2 * M_D)` with `0 ≤ η ≤ 1 / (L * M_D)`, retaining
the preconditioner-noise covariance term `-(η - L * η ^ 2 * M_D) * ⟪gradient f x, 𝔼[D ε^u]⟫`. -/
theorem precondThenClip_small_grad_step_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / (2 * M_D))
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) -
        (η - L * η ^ 2 * M_D) *
          ⟪gradient f x,
            ∫ ω, (D ω).toEuclideanLin
              (clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω) ∂μ⟫_ℝ +
        1 / 2 * η * M_D *
          ‖clipBiasErr μ f x (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω))‖ ^ 2 +
        η ^ 2 * L / 2 * M_D ^ 2 *
          ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω‖ ^ 2 ∂μ := by
  have hg_meas : AEStronglyMeasurable gBar μ :=
    (isStepPBCM_iff.mp hPBCM).2.2.2.1.aestronglyMeasurable
  obtain ⟨hm, hM, hD_meas, hD_loew⟩ := isStepUniformPrecond_iff.mp hD
  set g := gradient f x
  have hτ : 0 < τ := tau_pos_of_norm_lt_div (norm_nonneg g) hM hgrad
  have hcoef : 0 ≤ η - L * η ^ 2 * M_D := eta_sub_sq_nonneg hL hM hη₀ hη₁
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)
  set u : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipUnbiasedErr μ gHat ω
  set b : EuclideanSpace ℝ ι := clipBiasErr μ f x gHat
  have hgHat_meas := aestronglyMeasurable_precondThenClipGrad τ hD_meas hg_meas
  have hgHat_bdd : ∀ ω, ‖gHat ω‖ ≤ τ / m_D := fun ω ↦
    norm_precondThenClipGrad_le hτ.le hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
  have hPD : ∀ ω, (D ω).PosDef := fun ω ↦
    (posDef_and_eigenvalue_bounds_of_loewner hm (hD_loew ω).1 (hD_loew ω).2).1
  obtain ⟨hSg_int, hDu_int, hu_sq_int⟩ := integrable_small_grad_pieces hτ.le hD hg_meas g
  have hpw : ∀ ω,
      f (precondThenClipStep η τ x (D ω) (gBar ω)) ≤
        f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 -
          (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
          1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2 +
          η ^ 2 * L / 2 * M_D ^ 2 * ‖u ω + b‖ ^ 2 := fun ω ↦ by
    set e := u ω + b
    have hgHat_split : precondThenClipGrad τ (D ω) (gBar ω) = g + e := by
      change gHat ω = g + (clipUnbiasedErr μ gHat ω + clipBiasErr μ f x gHat)
      rw [clipUnbiasedErr_def, clipBiasErr_def]; change gHat ω = g + (_ + (_ - g)); abel
    have hstep_sub : precondThenClipStep η τ x (D ω) (gBar ω) - x =
        -(η • (D ω).toEuclideanLin (g + e)) := by
      rw [precondThenClipStep_def, sub_sub_cancel_left, hgHat_split]
    have htaylor := hsmooth.apply_le_add_inner_add_div_norm_sq x
      (precondThenClipStep η τ x (D ω) (gBar ω))
    rw [hstep_sub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at htaylor
    set S := (CFC.sqrt (D ω)).toEuclideanLin
    have hpsd := (hPD ω).posSemidef
    have hlo_ge := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (g + e)
    have hlo_e := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 e
    have hlo_b := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 b
    have hDge_sq :
        ‖(D ω).toEuclideanLin (g + e)‖ ^ 2 ≤
          M_D * ‖S g‖ ^ 2 + 2 * M_D * ⟪g, (D ω).toEuclideanLin e⟫_ℝ + M_D ^ 2 * ‖e‖ ^ 2 := by
      have h1 : ‖(D ω).toEuclideanLin (g + e)‖ ^ 2 ≤ M_D * ‖S (g + e)‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hlo_ge.2.2.2.2.1 2
        rwa [mul_pow, Real.sq_sqrt hM.le] at hsq
      have h2 : ‖S (g + e)‖ ^ 2 =
          ‖S g‖ ^ 2 + 2 * ⟪g, (D ω).toEuclideanLin e⟫_ℝ + ‖S e‖ ^ 2 := by
        rw [map_add, norm_add_sq_real, inner_toEuclideanLin_eq_inner_sqrt hpsd]
      have hSe : M_D * ‖S e‖ ^ 2 ≤ M_D ^ 2 * ‖e‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hlo_e.2.1 hM.le).trans_eq (by ring)
      linarith [show M_D * ‖S (g + e)‖ ^ 2 =
        M_D * ‖S g‖ ^ 2 + 2 * M_D * ⟪g, (D ω).toEuclideanLin e⟫_ℝ + M_D * ‖S e‖ ^ 2 by
        rw [h2]; ring]
    have hinner_ge : ⟪g, (D ω).toEuclideanLin (g + e)⟫_ℝ =
        ‖S g‖ ^ 2 + ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ := by
      rw [map_add, inner_add_right, inner_toEuclideanLin_eq_norm_sqrt_sq hpsd]
      simp only [e, map_add, inner_add_right]; ring
    have hyoung_b : -⟪g, (D ω).toEuclideanLin b⟫_ℝ ≤
        1 / 2 * ‖S g‖ ^ 2 + 1 / 2 * M_D * ‖b‖ ^ 2 := by
      rw [inner_toEuclideanLin_eq_inner_sqrt hpsd]
      have hcs : -⟪S g, S b⟫_ℝ ≤ ‖S g‖ * ‖S b‖ := by
        simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (S g) (-S b)
      linarith [sq_nonneg (‖S g‖ - ‖S b‖), hlo_b.2.1]
    have hquad_mul := mul_le_mul_of_nonneg_left hDge_sq (by positivity : 0 ≤ L / 2 * η ^ 2)
    have hyoung_mul := mul_le_mul_of_nonneg_left hyoung_b hcoef
    have hinner_e : ⟪g, (D ω).toEuclideanLin e⟫_ℝ =
        ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ := by
      simp only [e, map_add, inner_add_right]
    rw [hinner_ge] at htaylor; rw [hinner_e] at hquad_mul; linarith
  have hf_int := integrable_obj_precondThenClipStep (η := η) hτ.le hsmooth x hD hg_meas
  have hinner_Du_int : Integrable (fun ω ↦ ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ :=
    (innerSL ℝ g).integrable_comp hDu_int
  have hub_sq_int : Integrable (fun ω ↦ ‖u ω + b‖ ^ 2) μ := by
    have hgHat_int : Integrable gHat μ :=
      Integrable.of_bound hgHat_meas (τ / m_D) (.of_forall hgHat_bdd)
    have hμHat_le : ‖∫ ω', gHat ω' ∂μ‖ ≤ τ / m_D :=
      (norm_integral_le_integral_norm gHat).trans
        ((integral_mono hgHat_int.norm (integrable_const _) hgHat_bdd).trans_eq (by simp))
    have hu_meas : AEStronglyMeasurable u μ := by
      rw [show u = fun ω ↦ gHat ω - ∫ ω', gHat ω' ∂μ from
        funext fun ω ↦ clipUnbiasedErr_def μ gHat ω]
      exact hgHat_meas.sub aestronglyMeasurable_const
    refine Integrable.of_bound
      ((hu_meas.add (aestronglyMeasurable_const (b := b))).norm.pow 2)
      ((2 * (τ / m_D) + ‖b‖) ^ 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hu_le : ‖u ω‖ ≤ 2 * (τ / m_D) := by
      rw [show u ω = gHat ω - ∫ ω', gHat ω' ∂μ from clipUnbiasedErr_def μ gHat ω]
      linarith [norm_sub_le (gHat ω) (∫ ω', gHat ω' ∂μ), hgHat_bdd ω, hμHat_le]
    have hadd : ‖u ω + b‖ ≤ 2 * (τ / m_D) + ‖b‖ := by
      linarith [norm_add_le (u ω) b, hu_le]
    exact pow_le_pow_left₀ (norm_nonneg _) hadd 2
  have h1_int :
      Integrable (fun ω ↦ f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) μ :=
    (integrable_const (f x)).sub (hSg_int.const_mul (1 / 2 * η))
  have h2_int :
      Integrable (fun ω ↦ f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 -
        (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ :=
    h1_int.sub (hinner_Du_int.const_mul (η - L * η ^ 2 * M_D))
  have hmain_int :
      Integrable (fun ω ↦ f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 -
        (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
        1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2) μ :=
    h2_int.add (integrable_const _)
  have hint_le :
      ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
        ∫ ω, (f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 -
          (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
          1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2 +
          η ^ 2 * L / 2 * M_D ^ 2 * ‖u ω + b‖ ^ 2) ∂μ :=
    integral_mono hf_int (hmain_int.add (hub_sq_int.const_mul (η ^ 2 * L / 2 * M_D ^ 2))) hpw
  rw [integral_add hmain_int (hub_sq_int.const_mul _),
    integral_add h2_int (integrable_const _),
    integral_sub h1_int (hinner_Du_int.const_mul _),
    integral_sub (integrable_const (f x)) (hSg_int.const_mul _)] at hint_le
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hint_le
  have hclm_comm : ∫ ω, ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ ∂μ =
      ⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ := (innerSL ℝ g).integral_comp_comm hDu_int
  have hpyth :
      ∫ ω, ‖u ω + b‖ ^ 2 ∂μ = (∫ ω, ‖u ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2 :=
    integral_norm_clipUnbiasedErr_add_sq (div_nonneg hτ.le hm.le) hgHat_meas hgHat_bdd b
  rw [hclm_comm, hpyth] at hint_le
  have hrhs :
      f x - 1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) -
          (η - L * η ^ 2 * M_D) * ⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ +
          1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2 +
          η ^ 2 * L / 2 * M_D ^ 2 * ((∫ ω, ‖u ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2) =
        f x - 1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) -
          (η - L * η ^ 2 * M_D) * ⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ +
          1 / 2 * η * M_D * ‖b‖ ^ 2 +
          η ^ 2 * L / 2 * M_D ^ 2 * ∫ ω, ‖u ω‖ ^ 2 ∂μ := by
    ring
  exact hint_le.trans_eq hrhs

/-- Intermediate worst-case expected step bound in the small-gradient regime
`‖gradient f x‖ < τ / (2 * M_D)` with `0 ≤ η ≤ 1 / (L * M_D)`, upper-bounding the covariance
cross term in terms of `‖clipBiasErr‖ ^ 2` and `∫ ‖clipUnbiasedErr‖ ^ 2`. -/
theorem precondThenClip_small_grad_intermediate_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / (2 * M_D))
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 4 * η * m_D * ‖gradient f x‖ ^ 2 +
        1 / 2 * η * M_D *
          ‖clipBiasErr μ f x (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω))‖ ^ 2 +
        η * M_D *
          ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω‖ ^ 2 ∂μ := by
  have hstep := precondThenClip_small_grad_step_bound hL hsmooth hPBCM hD hgrad hη₀ hη₁
  have hg_meas : AEStronglyMeasurable gBar μ :=
    (isStepPBCM_iff.mp hPBCM).2.2.2.1.aestronglyMeasurable
  obtain ⟨hm, hM, _, hD_loew⟩ := isStepUniformPrecond_iff.mp hD
  set g := gradient f x
  have hτ : 0 < τ := tau_pos_of_norm_lt_div (norm_nonneg g) hM hgrad
  have hcoef : 0 ≤ η - L * η ^ 2 * M_D := eta_sub_sq_nonneg hL hM hη₀ hη₁
  obtain ⟨hSg_int, hDu_int, hu_sq_int⟩ := integrable_small_grad_pieces hτ.le hD hg_meas g
  set u : Ω → EuclideanSpace ℝ ι :=
    fun ω ↦ clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω
  have hPD : ∀ ω, (D ω).PosDef := fun ω ↦
    (posDef_and_eigenvalue_bounds_of_loewner hm (hD_loew ω).1 (hD_loew ω).2).1
  have hcov_pw : ∀ ω, -⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ ≤
      1 / 4 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 + M_D * ‖u ω‖ ^ 2 := fun ω ↦ by
    rw [inner_toEuclideanLin_eq_inner_sqrt (hPD ω).posSemidef]
    set a := ‖(CFC.sqrt (D ω)).toEuclideanLin g‖
    set c := ‖(CFC.sqrt (D ω)).toEuclideanLin (u ω)‖
    have hcs : -⟪(CFC.sqrt (D ω)).toEuclideanLin g,
        (CFC.sqrt (D ω)).toEuclideanLin (u ω)⟫_ℝ ≤ a * c := by
      simpa only [inner_neg_right, norm_neg] using
        real_inner_le_norm ((CFC.sqrt (D ω)).toEuclideanLin g)
          (-(CFC.sqrt (D ω)).toEuclideanLin (u ω))
    have hc_sq : c ^ 2 ≤ M_D * ‖u ω‖ ^ 2 :=
      (loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (u ω)).2.1
    nlinarith [sq_nonneg (1 / 2 * a - c)]
  have hcov_int : -⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ ≤
      1 / 4 * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) +
        M_D * ∫ ω, ‖u ω‖ ^ 2 ∂μ := by
    have hcomm : ⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ =
        ∫ ω, ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ ∂μ :=
      ((innerSL ℝ g).integral_comp_comm hDu_int).symm
    rw [hcomm, ← integral_neg]
    have hmono :
        ∫ ω, -⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ ∂μ ≤
          ∫ ω, (1 / 4 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 + M_D * ‖u ω‖ ^ 2) ∂μ :=
      integral_mono (((innerSL ℝ g).integrable_comp hDu_int).neg)
        ((hSg_int.const_mul (1 / 4)).add (hu_sq_int.const_mul M_D)) hcov_pw
    rwa [integral_add (hSg_int.const_mul _) (hu_sq_int.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
  have hcov_mul := mul_le_mul_of_nonneg_left hcov_int hcoef
  have hSg_lo : m_D * ‖g‖ ^ 2 ≤ ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const (m_D * ‖g‖ ^ 2)) hSg_int fun ω ↦
        (loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 g).1
  have hSg_nonneg : 0 ≤ ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ :=
    (mul_nonneg hm.le (sq_nonneg _)).trans hSg_lo
  have hu_nonneg : 0 ≤ ∫ ω, ‖u ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad_sg : 0 ≤ (1 / 4 * L * η ^ 2 * M_D) *
      (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) := mul_nonneg (by positivity) hSg_nonneg
  have hquad_u : 0 ≤ (1 / 2 * L * η ^ 2 * M_D ^ 2) * ∫ ω, ‖u ω‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) hu_nonneg
  have hsg_mul := mul_le_mul_of_nonneg_left hSg_lo (by positivity : 0 ≤ 1 / 4 * η)
  have hcov_exp : (η - L * η ^ 2 * M_D) *
      (1 / 4 * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) + M_D * ∫ ω, ‖u ω‖ ^ 2 ∂μ) =
      1 / 4 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) -
        (1 / 4 * L * η ^ 2 * M_D) * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) +
        η * M_D * (∫ ω, ‖u ω‖ ^ 2 ∂μ) -
        2 * ((1 / 2 * L * η ^ 2 * M_D ^ 2) * ∫ ω, ‖u ω‖ ^ 2 ∂μ) := by ring
  linarith

/-- Worst-case expected one-step objective bound for Preconditioning-Then-Clipping in the
small-gradient regime `‖gradient f x‖ < τ / (2 * M_D)` with `0 ≤ η ≤ 1 / (L * M_D)`. -/
theorem precondThenClip_small_grad_worst_case_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / (2 * M_D))
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 4 * η * m_D * ‖gradient f x‖ ^ 2 +
        η * M_D * upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2) +
        η * M_D * upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p := by
  have hint := precondThenClip_small_grad_intermediate_bound hL hsmooth hPBCM hD hgrad hη₀ hη₁
  obtain ⟨hbias, hvar⟩ := precondThenClip_bias_and_variance_le hPBCM hD hgrad
  have hσ : 0 ≤ σ := (isStepPBCM_iff.mp hPBCM).2.2.1
  have hM : 0 < M_D := (isStepUniformPrecond_iff.mp hD).2.1
  have hτ : 0 < τ := tau_pos_of_norm_lt_div (norm_nonneg (gradient f x)) hM hgrad
  have hbias_sq :
      ‖clipBiasErr μ f x (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω))‖ ^ 2 ≤
        upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hbias 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_two (σ ^ p), ← Real.rpow_mul hσ,
      ← Real.rpow_two (τ ^ (1 - p)), ← Real.rpow_mul hτ.le,
      show p * 2 = 2 * p by ring, show (1 - p) * 2 = -2 * p + 2 by ring]
  have hbias_term :
      1 / 2 * η * M_D *
          ‖clipBiasErr μ f x (fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω))‖ ^ 2 ≤
        η * M_D * upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by
    have h1 := mul_le_mul_of_nonneg_left hbias_sq (by positivity : 0 ≤ 1 / 2 * η * M_D)
    have hnn : 0 ≤ η * M_D * upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by
      positivity
    linarith [show 1 / 2 * η * M_D * (upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2)) =
      1 / 2 * (η * M_D * upsilon1 m_D M_D p ^ 2 * σ ^ (2 * p) * τ ^ (-2 * p + 2)) by ring]
  have hvar_term :
      η * M_D * ∫ ω,
          ‖clipUnbiasedErr μ (fun ω' ↦ precondThenClipGrad τ (D ω') (gBar ω')) ω‖ ^ 2 ∂μ ≤
        η * M_D * upsilon2 m_D M_D p * τ ^ (2 - p) * σ ^ p :=
    (mul_le_mul_of_nonneg_left hvar (mul_nonneg hη₀ hM.le)).trans_eq (by ring)
  linarith

end SmallGradientBounds

/-! ### Large-gradient expected descent -/

section LargeGradientDescent

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Expected one-step objective descent for Preconditioning-Then-Clipping in the large-gradient
regime `τ / (2 * M_D) ≤ ‖gradient f x‖` whenever `precondThenClipThreshold m_D M_D p σ ≤ τ` and
`0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)`. -/
theorem precondThenClip_large_grad_descent_of_threshold_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : precondThenClipThreshold m_D M_D p σ ≤ τ)
    (hgrad : τ / (2 * M_D) ≤ ‖gradient f x‖)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - η * m_D / (12 * M_D) * ‖gradient f x‖ := by
  have hmM : m_D ≤ M_D := m_D_le_M_D_of_isStepUniformPrecond hD
  have hnorm1_le : ∫ ω, ‖gBar ω - gradient f x‖ ∂μ ≤ σ := integral_norm_le_of_isStepPBCM hPBCM
  obtain ⟨hp1, _, hσ, hg_int, hgp_int, _, hgp_le⟩ := isStepPBCM_iff.mp hPBCM
  obtain ⟨hm, hM, _, hD_loew⟩ := isStepUniformPrecond_iff.mp hD
  rw [precondThenClipThreshold_def] at hτ
  have hτ_two : 2 ≤ τ := le_of_max_le_left hτ
  have hτ3 : 64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ)) ≤ τ :=
    le_of_max_le_right (le_of_max_le_right hτ)
  have hτ_pos : 0 < τ := by linarith
  have hp_pos : 0 < p := by linarith
  set g := gradient f x
  have hg_pos : 0 < ‖g‖ := (div_pos hτ_pos (by positivity)).trans_le hgrad
  set a := τ * Real.sqrt m_D / (4 * M_D)
  have ha_pos : 0 < a := by positivity
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ precondThenClipGrad τ (D ω) (gBar ω)
  set δ : Ω → EuclideanSpace ℝ ι := fun ω ↦ gBar ω - g
  set c₁ := Real.sqrt M_D * ‖g‖ * a ^ (1 - p) * M_D ^ (p / 2)
  set c₂ := 2 * τ * (1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D) * Real.sqrt M_D
  have hc₁_nonneg : 0 ≤ c₁ := by positivity
  have hc₂_nonneg : 0 ≤ c₂ := by positivity
  have halign_pw : ∀ ω,
      (τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p - c₂ * ‖δ ω‖ ≤
        ⟪g, (D ω).toEuclideanLin (gHat ω)⟫_ℝ := fun ω ↦ by
    have hpsd :=
      (posDef_and_eigenvalue_bounds_of_loewner hm (hD_loew ω).1 (hD_loew ω).2).1.posSemidef
    set S := (CFC.sqrt (D ω)).toEuclideanLin
    have hlo_g := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 g
    have hlo_bar := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (gBar ω)
    have hlo_del := loewner_sqrt_and_norm_bounds hm (hD_loew ω).1 (hD_loew ω).2 (δ ω)
    have hSg_ge_2a : 2 * a ≤ ‖S g‖ := by
      calc
        2 * a = Real.sqrt m_D * (τ / (2 * M_D)) := by simp only [a]; ring
        _ ≤ Real.sqrt m_D * ‖g‖ := mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _)
        _ ≤ ‖S g‖ := hlo_g.2.2.1
    have hhalf_Sg_sq : (τ * m_D / (4 * M_D)) * ‖g‖ ≤ 1 / 2 * ‖S g‖ ^ 2 := by
      calc
        (τ * m_D / (4 * M_D)) * ‖g‖ = 1 / 2 * m_D * (τ / (2 * M_D) * ‖g‖) := by ring
        _ ≤ 1 / 2 * (m_D * ‖g‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgrad hg_pos.le)
            (by positivity : 0 ≤ 1 / 2 * m_D)]
        _ ≤ 1 / 2 * ‖S g‖ ^ 2 := mul_le_mul_of_nonneg_left hlo_g.1 (by positivity)
    have hinner_bar : ‖S g‖ ^ 2 - ‖S g‖ * ‖S (δ ω)‖ ≤ ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
      rw [show gBar ω = g + δ ω by simp [δ], map_add, inner_add_right,
        inner_toEuclideanLin_eq_norm_sqrt_sq hpsd, inner_toEuclideanLin_eq_inner_sqrt hpsd]
      linarith [show -⟪S g, S (δ ω)⟫_ℝ ≤ ‖S g‖ * ‖S (δ ω)‖ by
        simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (S g) (-S (δ ω))]
    have hE1_nonneg : 0 ≤ c₁ * ‖δ ω‖ ^ p := mul_nonneg hc₁_nonneg (by positivity)
    have hE2_nonneg : 0 ≤ c₂ * ‖δ ω‖ := mul_nonneg hc₂_nonneg (norm_nonneg _)
    by_cases hle : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ τ
    · simp only [gHat, precondThenClipGrad_eq_self_of_le hm hlo_bar.2.2.2.2.2.2.1 hle]
      by_cases hSdel : ‖S (δ ω)‖ ≤ a
      · have hprod : ‖S g‖ * ‖S (δ ω)‖ ≤ 1 / 2 * ‖S g‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left (by linarith : ‖S (δ ω)‖ ≤ 1 / 2 * ‖S g‖)
            (norm_nonneg _)).trans_eq (by ring)
        linarith
      · push Not at hSdel
        have hSg_sq_ge : (τ * m_D / (4 * M_D)) * ‖g‖ ≤ ‖S g‖ ^ 2 :=
          hhalf_Sg_sq.trans (by linarith [sq_nonneg ‖S g‖])
        have hSdel_pos : 0 < ‖S (δ ω)‖ := ha_pos.trans hSdel
        have h1 : ‖S (δ ω)‖ ^ (1 - p) ≤ a ^ (1 - p) :=
          Real.rpow_le_rpow_of_nonpos ha_pos hSdel.le (by linarith)
        have h2 : ‖S (δ ω)‖ ^ p ≤ M_D ^ (p / 2) * ‖δ ω‖ ^ p := by
          calc
            ‖S (δ ω)‖ ^ p ≤ (Real.sqrt M_D * ‖δ ω‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hlo_del.2.2.2.1 hp_pos.le
            _ = (Real.sqrt M_D) ^ p * ‖δ ω‖ ^ p :=
              Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)
            _ = M_D ^ (p / 2) * ‖δ ω‖ ^ p := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le]; congr 2; ring
        have hSdel_bound : ‖S (δ ω)‖ ≤ a ^ (1 - p) * M_D ^ (p / 2) * ‖δ ω‖ ^ p := by
          conv_lhs => rw [← Real.rpow_one ‖S (δ ω)‖,
            show (1 : ℝ) = (1 - p) + p by ring, Real.rpow_add hSdel_pos]
          exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
        have hprod_le : ‖S g‖ * ‖S (δ ω)‖ ≤ c₁ * ‖δ ω‖ ^ p :=
          (mul_le_mul hlo_g.2.2.2.1 hSdel_bound (norm_nonneg _) (by positivity)).trans_eq
            (by simp only [c₁]; ring)
        linarith
    · push Not at hle
      have heq := precondThenClipGrad_eq_smul_of_lt hτ_pos.le hle
      have hDg_pos : 0 < ‖(D ω).toEuclideanLin (gBar ω)‖ := hτ_pos.trans hle
      have hSg_pos : 0 < ‖S g‖ := (by positivity : 0 < 2 * a).trans_le hSg_ge_2a
      simp only [gHat, heq, map_smul, inner_smul_right]
      have hSg_base : (τ * m_D / (4 * M_D)) * ‖g‖ ≤ (τ / (3 * Real.sqrt M_D)) * ‖S g‖ := by
        calc
          (τ * m_D / (4 * M_D)) * ‖g‖ = τ * (m_D / (4 * M_D)) * ‖g‖ := by ring
          _ ≤ τ * (Real.sqrt m_D / (3 * Real.sqrt M_D)) * ‖g‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sqrt_ratio_le_of_le hm hmM) hτ_pos.le) hg_pos.le
          _ = (τ / (3 * Real.sqrt M_D)) * (Real.sqrt m_D * ‖g‖) := by ring
          _ ≤ (τ / (3 * Real.sqrt M_D)) * ‖S g‖ :=
            mul_le_mul_of_nonneg_left hlo_g.2.2.1 (by positivity)
      by_cases h2del : 2 * ‖S (δ ω)‖ ≤ ‖S g‖
      · have hinner_half : 1 / 2 * ‖S g‖ ^ 2 ≤ ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          have h1 : ‖S g‖ * ‖S (δ ω)‖ ≤ 1 / 2 * ‖S g‖ ^ 2 :=
            (mul_le_mul_of_nonneg_left (by linarith : ‖S (δ ω)‖ ≤ 1 / 2 * ‖S g‖)
              hSg_pos.le).trans_eq (by ring)
          linarith
        have hSbar_le : ‖S (gBar ω)‖ ≤ 3 / 2 * ‖S g‖ := by
          rw [show S (gBar ω) = S g + S (δ ω) by rw [← map_add]; congr 1; simp [δ]]
          linarith [norm_add_le (S g) (S (δ ω))]
        have hDbar_le : ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ 3 / 2 * Real.sqrt M_D * ‖S g‖ :=
          hlo_bar.2.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hSbar_le (Real.sqrt_nonneg _)).trans_eq (by ring))
        have hsM_pos : 0 < Real.sqrt M_D := Real.sqrt_pos.mpr hM
        have hquot_ge :
            (τ / (3 * Real.sqrt M_D)) * ‖S g‖ ≤
              (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          calc
            (τ / (3 * Real.sqrt M_D)) * ‖S g‖ =
                (τ / (3 / 2 * Real.sqrt M_D * ‖S g‖)) * (1 / 2 * ‖S g‖ ^ 2) := by
              field_simp [hsM_pos.ne', hSg_pos.ne']
            _ ≤ (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * (1 / 2 * ‖S g‖ ^ 2) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hτ_pos.le hDg_pos hDbar_le) (by positivity)
            _ ≤ (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ :=
              mul_le_mul_of_nonneg_left hinner_half (by positivity)
        linarith
      · push Not at h2del
        have hsm_pos : 0 < Real.sqrt m_D := Real.sqrt_pos.mpr hm
        have hcs_bar : -⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ ≤ ‖S g‖ * ‖S (gBar ω)‖ := by
          rw [inner_toEuclideanLin_eq_inner_sqrt hpsd]
          simpa only [inner_neg_right, norm_neg] using real_inner_le_norm (S g) (-S (gBar ω))
        have hratio_bar :
            ‖S (gBar ω)‖ / ‖(D ω).toEuclideanLin (gBar ω)‖ ≤ 1 / Real.sqrt m_D := by
          rw [div_le_div_iff₀ hDg_pos hsm_pos]; linarith [hlo_bar.2.2.2.2.2.1]
        have hneg_ge :
            -(τ / Real.sqrt m_D) * ‖S g‖ ≤
              (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          have h1 :
              (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) *
                  (-⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ) ≤
                (τ / Real.sqrt m_D) * ‖S g‖ :=
            (mul_le_mul_of_nonneg_left hcs_bar
              (by positivity : 0 ≤ τ / ‖(D ω).toEuclideanLin (gBar ω)‖)).trans
              ((by ring : (τ / ‖(D ω).toEuclideanLin (gBar ω)‖) * (‖S g‖ * ‖S (gBar ω)‖) =
                τ * ‖S g‖ * (‖S (gBar ω)‖ / ‖(D ω).toEuclideanLin (gBar ω)‖)).trans_le
                ((mul_le_mul_of_nonneg_left hratio_bar (by positivity)).trans_eq (by ring)))
          linarith
        have hSg_le_2del : ‖S g‖ ≤ 2 * Real.sqrt M_D * ‖δ ω‖ := by
          calc
            ‖S g‖ ≤ 2 * ‖S (δ ω)‖ := h2del.le
            _ ≤ 2 * (Real.sqrt M_D * ‖δ ω‖) :=
              mul_le_mul_of_nonneg_left hlo_del.2.2.2.1 (by norm_num)
            _ = 2 * Real.sqrt M_D * ‖δ ω‖ := by ring
        have herr2 :
            τ * (1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D) * ‖S g‖ ≤ c₂ * ‖δ ω‖ :=
          (mul_le_mul_of_nonneg_left hSg_le_2del (by positivity)).trans_eq
            (by simp only [c₂]; ring)
        linarith [show -(τ / Real.sqrt m_D) * ‖S g‖ = (τ / (3 * Real.sqrt M_D)) * ‖S g‖ -
          τ * (1 / (3 * Real.sqrt M_D) + 1 / Real.sqrt m_D) * ‖S g‖ by ring]
  have hstep_pw : ∀ ω,
      f (precondThenClipStep η τ x (D ω) (gBar ω)) ≤
        f x - η * ((τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p - c₂ * ‖δ ω‖) +
          η ^ 2 * L / 2 * τ ^ 2 := fun ω ↦ by
    have hstep_sub : precondThenClipStep η τ x (D ω) (gBar ω) - x =
        -(η • (D ω).toEuclideanLin (gHat ω)) := by
      rw [precondThenClipStep_def, sub_sub_cancel_left]
    have htaylor := hsmooth.apply_le_add_inner_add_div_norm_sq x
      (precondThenClipStep η τ x (D ω) (gBar ω))
    rw [hstep_sub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at htaylor
    have hDgHat_le : ‖(D ω).toEuclideanLin (gHat ω)‖ ^ 2 ≤ τ ^ 2 := by
      have h1 : ‖(D ω).toEuclideanLin (gHat ω)‖ ≤ τ := by
        rw [show gHat ω = precondThenClipGrad τ (D ω) (gBar ω) by rfl,
          toEuclideanLin_precondThenClipGrad]
        exact norm_clipThenPrecondGrad_le hτ_pos.le _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [mul_le_mul_of_nonneg_left hDgHat_le (by positivity : 0 ≤ L / 2 * η ^ 2),
      mul_le_mul_of_nonneg_left (halign_pw ω) hη₀]
  have hf_int := integrable_obj_precondThenClipStep (η := η) hτ_pos.le hsmooth x hD
    hg_int.aestronglyMeasurable
  have hdel_int : Integrable (fun ω ↦ ‖δ ω‖) μ := (hg_int.sub (integrable_const g)).norm
  have hgp_int' : Integrable (fun ω ↦ ‖δ ω‖ ^ p) μ := hgp_int
  have hlin1_int : Integrable (fun ω ↦ (τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p) μ :=
    (integrable_const _).sub (hgp_int'.const_mul c₁)
  have hlin_int : Integrable
      (fun ω ↦ (τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p - c₂ * ‖δ ω‖) μ :=
    hlin1_int.sub (hdel_int.const_mul c₂)
  have hsub_int : Integrable
      (fun ω ↦ f x - η * ((τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p - c₂ * ‖δ ω‖)) μ :=
    (integrable_const (f x)).sub (hlin_int.const_mul η)
  have hint_le :
      ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
        ∫ ω, (f x - η * ((τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * ‖δ ω‖ ^ p - c₂ * ‖δ ω‖) +
          η ^ 2 * L / 2 * τ ^ 2) ∂μ :=
    integral_mono hf_int (hsub_int.add (integrable_const _)) hstep_pw
  rw [integral_add hsub_int (integrable_const _),
    integral_sub (integrable_const (f x)) (hlin_int.const_mul η),
    integral_const_mul η,
    integral_sub hlin1_int (hdel_int.const_mul c₂),
    integral_sub (integrable_const _) (hgp_int'.const_mul c₁)] at hint_le
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  rw [integral_const_mul c₁, integral_const_mul c₂] at hint_le
  have herr1_int : c₁ * (∫ ω, ‖δ ω‖ ^ p ∂μ) ≤ (τ * m_D / (12 * M_D)) * ‖g‖ := by
    refine (mul_le_mul_of_nonneg_left hgp_le hc₁_nonneg).trans ?_
    rw [show c₁ * σ ^ p =
      (Real.sqrt M_D * a ^ (1 - p) * M_D ^ (p / 2) * σ ^ p) * ‖g‖ by simp only [c₁]; ring]
    exact mul_le_mul_of_nonneg_right (threshold_error_one_le hm hmM hp1 hσ hτ_pos hτ3) hg_pos.le
  have herr2_int : c₂ * (∫ ω, ‖δ ω‖ ∂μ) ≤ (τ * m_D / (12 * M_D)) * ‖g‖ :=
    (mul_le_mul_of_nonneg_left hnorm1_le hc₂_nonneg).trans
      (threshold_error_two_le hm hmM hσ hτ_pos hτ3 hgrad)
  have halign_int : (η * τ * m_D / (12 * M_D)) * ‖g‖ ≤
      η * ((τ * m_D / (4 * M_D)) * ‖g‖ - c₁ * (∫ ω, ‖δ ω‖ ^ p ∂μ) - c₂ * (∫ ω, ‖δ ω‖ ∂μ)) := by
    have hquarter : (τ * m_D / (4 * M_D)) * ‖g‖ = 3 * ((τ * m_D / (12 * M_D)) * ‖g‖) := by
      field_simp [hM.ne']; ring
    rw [show (η * τ * m_D / (12 * M_D)) * ‖g‖ = η * ((τ * m_D / (12 * M_D)) * ‖g‖) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hη₀
  have hquad_le : η ^ 2 * L / 2 * τ ^ 2 ≤ (η * τ * m_D / (24 * M_D)) * ‖g‖ := by
    have hτ_le_g : τ ≤ 2 * M_D * ‖g‖ :=
      ((div_le_iff₀ (by positivity)).mp hgrad).trans_eq (by ring)
    have h1 : η ^ 2 * L / 2 * τ ^ 2 ≤ η ^ 2 * L * τ * M_D * ‖g‖ := by
      have hsq : τ ^ 2 ≤ τ * (2 * M_D * ‖g‖) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hτ_le_g hτ_pos.le
      linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ η ^ 2 * L / 2)]
    have hη_prod : η * (24 * L * M_D ^ 2) ≤ m_D :=
      (le_div_iff₀ (by positivity : 0 < 24 * L * M_D ^ 2)).mp hη₁
    have hm2 := mul_le_mul_of_nonneg_left hη_prod (by positivity : 0 ≤ η * τ * ‖g‖ / (24 * M_D))
    have hlhs : (η * τ * ‖g‖ / (24 * M_D)) * (η * (24 * L * M_D ^ 2)) =
        η ^ 2 * L * τ * M_D * ‖g‖ := by field_simp [hM.ne']
    linarith [show (η * τ * ‖g‖ / (24 * M_D)) * m_D = (η * τ * m_D / (24 * M_D)) * ‖g‖ by ring]
  have htau2_le : η * m_D / (12 * M_D) * ‖g‖ ≤ (η * τ * m_D / (24 * M_D)) * ‖g‖ := by
    have h1 : 2 * (η * m_D / (24 * M_D) * ‖g‖) ≤ τ * (η * m_D / (24 * M_D) * ‖g‖) :=
      mul_le_mul_of_nonneg_right hτ_two (by positivity)
    have h2 : 2 * (η * m_D / (24 * M_D) * ‖g‖) = η * m_D / (12 * M_D) * ‖g‖ := by
      field_simp [hM.ne']; ring
    have h3 : τ * (η * m_D / (24 * M_D) * ‖g‖) = (η * τ * m_D / (24 * M_D)) * ‖g‖ := by ring
    linarith
  have hcomb :
      (η * τ * m_D / (24 * M_D)) * ‖g‖ + (η * τ * m_D / (24 * M_D)) * ‖g‖ =
        (η * τ * m_D / (12 * M_D)) * ‖g‖ := by
    field_simp [hM.ne']; ring
  change ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
    f x - η * m_D / (12 * M_D) * ‖g‖
  linarith

/-- Expected one-step objective descent for Preconditioning-Then-Clipping in the large-gradient
regime `τ / (2 * M_D) ≤ ‖gradient f x‖` at the prescribed clipping threshold
`τ = precondThenClipThreshold m_D M_D p σ` with `0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)`. -/
theorem precondThenClip_large_grad_descent {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : τ = precondThenClipThreshold m_D M_D p σ)
    (hgrad : τ / (2 * M_D) ≤ ‖gradient f x‖)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - η * m_D / (12 * M_D) * ‖gradient f x‖ :=
  precondThenClip_large_grad_descent_of_threshold_le hL hsmooth hPBCM hD hτ.ge hgrad hη₀ hη₁

/-- Strict expected objective decrease `𝔼[f(x_{k+1})] < f(x_k)` for Preconditioning-Then-Clipping
in the large-gradient regime `τ / (2 * M_D) ≤ ‖gradient f x‖` for positive stepsize
`0 < η ≤ m_D / (24 * L * M_D ^ 2)` at `τ = precondThenClipThreshold m_D M_D p σ`. -/
theorem precondThenClip_large_grad_descent_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : τ = precondThenClipThreshold m_D M_D p σ)
    (hgrad : τ / (2 * M_D) ≤ ‖gradient f x‖)
    (hη₀ : 0 < η) (hη₁ : η ≤ m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ < f x := by
  have hle := precondThenClip_large_grad_descent hL hsmooth hPBCM hD hτ hgrad hη₀.le hη₁
  obtain ⟨hm, hM, _, _⟩ := isStepUniformPrecond_iff.mp hD
  have hτ_pos : 0 < τ := by
    rw [hτ, precondThenClipThreshold_def]
    linarith [le_max_left 2 (max (4 * (3 : ℝ) ^ (1 / p) * σ *
        (M_D ^ (1 + 3 / (2 * p)) / m_D ^ ((p + 1) / (2 * p))))
      (64 * σ * (M_D ^ (5 / 2 : ℝ) / m_D ^ (3 / 2 : ℝ))))]
  have hg_pos : 0 < ‖gradient f x‖ := (div_pos hτ_pos (by positivity)).trans_le hgrad
  have hdec_pos : 0 < η * m_D / (12 * M_D) * ‖gradient f x‖ := by positivity
  linarith

end LargeGradientDescent

end Papers.arxiv_2602_13413

end
