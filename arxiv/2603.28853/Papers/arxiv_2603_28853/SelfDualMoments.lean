module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.MomentBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Tail Convergence, Self-Dual Hankel Bounds, and Rescaled MGF Approximation

This module formalizes high-energy OPE tail convergence, coarse polynomial moment bounds, sharp
two-sided self-dual second-moment bounds via Stieltjes Hankel determinants, uniform rescaled
moment generating function bounds, and the coherent-state local free energy approximation from
Appendix B of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `ope_tail_convergence_estimate`, `coarse_moment_bound`, `HeavyingSequence.moment_isBigO`:
  high-energy OPE tail estimates and coarse polynomial moment bounds across the causal diamond.
- `omega2Plus`, `CrossingCorrelator.pureMoment_one`, `CrossingCorrelator.pureMoment_three_eq`,
  `CrossingCorrelator.pureMoment_two_bounds`, `omega2Plus_asymptotic`: exact first and third pure
  moment relations and sharp two-sided bounds on the second pure moment at the self-dual point.
- `sInv_sub_sqrt_two_mul_bounds`, `abs_sInv_sub_sqrt_two_mul_le`: quadratic Taylor estimate for
  $s^{-1}(u) - \sqrt{2}\, u$.
- `CrossingCorrelator.mgfRescaled`, `CrossingCorrelator.mgfRescaled_le`,
  `CrossingCorrelator.mgfRescaled_le_exp_quadratic`,
  `CrossingCorrelator.abs_alphaLocalFreeEnergy_sub_log_mgfRescaled_le`,
  `HeavyingSequence.mgfRescaled_asymptotic_le`, `HeavyingSequence.coherentState_approx_isBigO`:
  rescaled OPE moment generating function bounds and coherent-state local free energy approximation.

## Source correspondence

- `\label{convestimate}`, `\label{expdecayest}`: `ope_tail_convergence_estimate`,
  `coarse_moment_bound`, `HeavyingSequence.moment_isBigO`.
- `\label{sdmomentbounds}`: `omega2Plus`, `CrossingCorrelator.pureMoment_one`,
  `CrossingCorrelator.pureMoment_three_eq`, `CrossingCorrelator.pureMoment_two_bounds`,
  `omega2Plus_asymptotic`.
- `\label{mgfbound}`, `\label{cohstateapprox}`: `CrossingCorrelator.mgfRescaled`,
  `CrossingCorrelator.mgfRescaled_le`, `CrossingCorrelator.mgfRescaled_le_exp_quadratic`,
  `CrossingCorrelator.abs_alphaLocalFreeEnergy_sub_log_mgfRescaled_le`,
  `HeavyingSequence.mgfRescaled_asymptotic_le`, `HeavyingSequence.coherentState_approx_isBigO`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Asymptotics Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. High-energy OPE tail convergence and coarse moment bounds -/

private lemma two_mul_le_exp_sub_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  have hm : Monotone (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t) := by
    refine monotone_of_deriv_nonneg ?_ fun t ↦ ?_
    · intro t
      exact (((Real.hasDerivAt_exp t).sub
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).sub
        ((hasDerivAt_id t).const_mul 2)).differentiableAt
    · have hd : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp (-x) - 2 * x)
          (Real.exp t + Real.exp (-t) - 2) t :=
        (((Real.hasDerivAt_exp t).sub
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)).sub
          ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      rw [hd.deriv]
      have hsq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 =
          Real.exp t + Real.exp (-t) - 2 := by
        have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; ring_nf
        have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; ring_nf
        have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      rw [← hsq]; exact sq_nonneg _
  have h0 := hm hu
  simp only [Real.exp_zero, neg_zero, sub_self, mul_zero] at h0
  linarith

private lemma chiOfRho_exp_neg_le {s : ℝ} (hs : 0 < s) :
    chiOfRho (Real.exp (-s)) ≤ 4 / s ^ 2 := by
  rw [chiOfRho_apply]
  have h1 : s ≤ Real.exp (s / 2) - Real.exp (-(s / 2)) := by
    have := two_mul_le_exp_sub_exp_neg (by linarith : 0 ≤ s / 2); linarith
  have hmul : (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 =
      Real.exp s * (1 - Real.exp (-s)) ^ 2 := by
    have ha : Real.exp (s / 2) ^ 2 = Real.exp s := by rw [← Real.exp_nat_mul]; ring_nf
    have hb : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [← Real.exp_nat_mul]; ring_nf
    have hc : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hsq : s ^ 2 ≤ Real.exp s * (1 - Real.exp (-s)) ^ 2 := hmul ▸ pow_le_pow_left₀ hs.le h1 2
  have hpos : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos hs)]
  calc 4 * Real.exp (-s) * s ^ 2
      ≤ 4 * Real.exp (-s) * (Real.exp s * (1 - Real.exp (-s)) ^ 2) := by gcongr
    _ = 4 * (Real.exp (-s) * Real.exp s) * (1 - Real.exp (-s)) ^ 2 := by ring
    _ = 4 * (1 - Real.exp (-s)) ^ 2 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma pow_mul_exp_neg_le {M a t : ℝ} (j : ℕ) (hM : 0 < M) (ha : (j : ℝ) / M ≤ a)
    (ht : M ≤ t) : t ^ j * Real.exp (-a * t) ≤ M ^ j * Real.exp (-a * M) := by
  set u := t - M
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  have ht_eq : t = M * (u / M + 1) := by
    dsimp [u]; rw [div_add_one hM.ne', mul_div_cancel₀ _ hM.ne']; ring
  have hpow : (u / M + 1) ^ j ≤ Real.exp (a * u) := by
    calc (u / M + 1) ^ j ≤ (Real.exp (u / M)) ^ j :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (u / M)) j
      _ = Real.exp (((j : ℝ) / M) * u) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (a * u) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hu)
  have hpre : t ^ j * Real.exp (-a * t) =
      M ^ j * ((u / M + 1) ^ j * Real.exp (-a * (M + u))) := by
    rw [show M + u = t by dsimp [u]; ring]
    conv_lhs => arg 1; rw [ht_eq, mul_pow]
    ring
  calc t ^ j * Real.exp (-a * t)
      = M ^ j * ((u / M + 1) ^ j * Real.exp (-a * (M + u))) := hpre
    _ ≤ M ^ j * (Real.exp (a * u) * Real.exp (-a * (M + u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (pow_nonneg hM.le j)
    _ = M ^ j * Real.exp (-a * M) := by congr 1; rw [← Real.exp_add]; congr 1; ring

private lemma rpow_radial_split {r s' t : ℝ} (hr : 0 < r) :
    (r / rhoStar) ^ t = Real.exp (-(-Real.log r - s') * t) * (Real.exp (-s') / rhoStar) ^ t := by
  have hr_exp : r = Real.exp (-(-Real.log r)) := by rw [neg_neg, Real.exp_log hr]
  conv_lhs => rw [hr_exp]
  rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos _) rhoStar_pos),
    Real.rpow_def_of_pos (div_pos (Real.exp_pos _) rhoStar_pos), ← Real.exp_add,
    Real.log_div (Real.exp_pos _).ne' rhoStar_ne_zero,
    Real.log_div (Real.exp_pos _).ne' rhoStar_ne_zero, Real.log_exp, Real.log_exp]
  congr 1; ring

private lemma ae_nonneg_opeMeasureAt {Δ : ℝ} (G : CrossingCorrelator Δ) (r₁ r₂ : ℝ) :
    ∀ᵐ h : R2 ∂(G.opeMeasureAt r₁ r₂), 0 ≤ h 0 ∧ 0 ≤ h 1 := by
  have hzero : (G.opeMeasureAt r₁ r₂) NonnegQuadrantᶜ = 0 := by
    rw [CrossingCorrelator.opeMeasureAt_def, smul_apply,
      withDensity_apply _ measurableSet_nonnegQuadrant.compl,
      Measure.restrict_eq_zero.mpr G.support_nonneg, lintegral_zero_measure, smul_zero]
  filter_upwards [mem_ae_iff.mpr hzero] with h hh
  rw [mem_nonnegQuadrant_iff] at hh
  exact hh

private lemma evalRho_exp_neg_le_general {Δ : ℝ} (G : CrossingCorrelator Δ)
    {s₁ r₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioc 0 sStar) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    G.evalRho (Real.exp (-s₁)) r₂ ≤ ((4 / s₁ ^ 2) * max 1 (chiOfRho r₂)) ^ Δ := by
  have hr₁ : Real.exp (-s₁) ∈ Set.Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs₁.1)⟩
  have hchi1_ge : 1 ≤ chiOfRho (Real.exp (-s₁)) := by
    rw [← chiOfRho_rhoStar]
    exact strictMonoOn_chiOfRho.monotoneOn rhoStar_mem_Ioo hr₁
      (exp_neg_sStar ▸ Real.exp_le_exp.mpr (neg_le_neg hs₁.2))
  rw [show G.evalRho (Real.exp (-s₁)) r₂ = G.evalX (vec2 (xOfRho (Real.exp (-s₁))) (xOfRho r₂))
    by rw [G.evalX_def, vec2_zero, vec2_one, rhoOfX_xOfRho hr₁, rhoOfX_xOfRho hr₂]]
  refine (G.evalX_le_exp_max _).trans ?_
  rw [vec2_zero, vec2_one, xOfRho_apply (Real.exp (-s₁)), max_eq_right (Real.log_nonneg hchi1_ge)]
  have hmax2 : max 0 (xOfRho r₂) = Real.log (max 1 (chiOfRho r₂)) := by
    rcases le_total 1 (chiOfRho r₂) with h | h
    · rw [max_eq_right h, xOfRho_apply, max_eq_right (Real.log_nonneg h)]
    · rw [max_eq_left h, Real.log_one, xOfRho_apply,
        max_eq_left (Real.log_nonpos (chiOfRho_pos hr₂).le h)]
  rw [hmax2, ← Real.log_mul (chiOfRho_pos hr₁).ne' (by positivity),
    mul_comm Δ, ← Real.rpow_def_of_pos (mul_pos (chiOfRho_pos hr₁) (by positivity))]
  exact Real.rpow_le_rpow (mul_pos (chiOfRho_pos hr₁) (by positivity)).le
    (mul_le_mul_of_nonneg_right (chiOfRho_exp_neg_le hs₁.1) (by positivity)) G.dim_pos.le

private lemma setIntegral_opeMeasureAt_eq {Δ : ℝ} (G : CrossingCorrelator Δ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1)
    {S : Set R2} (hS : MeasurableSet S) (j k : ℕ) :
    G.evalRho r₁ r₂ * ∫ h in S, h 0 ^ j * h 1 ^ k ∂(G.opeMeasureAt r₁ r₂) =
      ∫ h in S, h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
        ∂(G.baseMeasure : Measure R2) := by
  rw [CrossingCorrelator.opeMeasureAt_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (G.evalRho_pos hr₁ hr₂).le), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (G.evalRho_pos hr₁ hr₂).ne', one_mul]
  have hf_meas : Measurable (fun h : R2 ↦
      ENNReal.ofReal ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))) :=
    ((measurable_const.pow (PiLp.continuous_apply 2 _ 0).measurable).mul
      (measurable_const.pow (PiLp.continuous_apply 2 _ 1).measurable)).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
    (fun h : R2 ↦ h 0 ^ j * h 1 ^ k) hS]
  refine setIntegral_congr_fun hS fun h _ ↦ ?_
  have hnn : 0 ≤ (r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1) :=
    mul_nonneg (Real.rpow_nonneg (div_pos hr₁.1 rhoStar_pos).le _)
      (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]

private lemma setIntegral_opeMeasureAt_tail_le {Δ : ℝ} (G : CrossingCorrelator Δ)
    {r₁ r₂ r₁' r₂' C : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1)
    (hr₁' : r₁' ∈ Set.Ioo 0 1) (hr₂' : r₂' ∈ Set.Ioo 0 1)
    {S : Set R2} (hS : MeasurableSet S) (j k : ℕ)
    (hpt : ∀ h ∈ S, h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) ≤
      C * ((r₁' / rhoStar) ^ (h 0) * (r₂' / rhoStar) ^ (h 1))) (hC : 0 ≤ C) :
    G.evalRho r₁ r₂ * ∫ h in S, h 0 ^ j * h 1 ^ k ∂(G.opeMeasureAt r₁ r₂) ≤
      C * G.evalRho r₁' r₂' := by
  rw [setIntegral_opeMeasureAt_eq G hr₁ hr₂ hS j k]
  have hint_rhs := G.integrable_radial r₁' hr₁' r₂' hr₂'
  calc ∫ h in S, h 0 ^ j * h 1 ^ k * ((r₁ / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1))
          ∂(G.baseMeasure : Measure R2)
      ≤ ∫ h in S, C * ((r₁' / rhoStar) ^ (h 0) * (r₂' / rhoStar) ^ (h 1))
          ∂(G.baseMeasure : Measure R2) :=
        setIntegral_mono_on (G.integrable_moment_radial hr₁ hr₂ j k).integrableOn
          (hint_rhs.const_mul C).integrableOn hS hpt
    _ = C * ∫ h in S, (r₁' / rhoStar) ^ (h 0) * (r₂' / rhoStar) ^ (h 1)
          ∂(G.baseMeasure : Measure R2) := integral_const_mul _ _
    _ ≤ C * G.evalRho r₁' r₂' := by
        rw [G.evalRho_def]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_rhs
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg
            (Real.rpow_nonneg (div_pos hr₁'.1 rhoStar_pos).le _)
            (Real.rpow_nonneg (div_pos hr₂'.1 rhoStar_pos).le _))) hC

/-- High-energy tail convergence estimate for the normalized OPE measure: for every
$\alpha > 1/2$, $j, k \in \mathbb{N}$, and $(r_1, r_2) \in (0, 1)^2$, there exist
$g(\Delta) = O(\Delta^{1 - 2\alpha} \log \Delta)$ as $\Delta \to \infty$ and $\Delta_0 > 0$ such
that for all $\Delta \ge \Delta_0$ and all `G : CrossingCorrelator Δ`,
$\mathcal{G}(r_1, r_2) \int_{\{h_0, h_1 \ge \Delta^{2\alpha}\}} h_0^j h_1^k \, d\mu \le
\Delta^{2\alpha(j + k)} (r_1 r_2)^{\Delta^{2\alpha}(1 + g(\Delta))}$. -/
theorem ope_tail_convergence_estimate {α : ℝ} (hα : 1 / 2 < α) (j k : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    ∃ g : ℝ → ℝ, g =O[atTop] (fun Δ : ℝ ↦ Δ ^ (1 - 2 * α) * Real.log Δ) ∧
      ∃ Δ₀ > 0, ∀ Δ ≥ Δ₀, ∀ G : CrossingCorrelator Δ,
        G.evalRho r₁ r₂ *
            ∫ h in {h : R2 | Δ ^ (2 * α) ≤ h 0 ∧ Δ ^ (2 * α) ≤ h 1},
              h 0 ^ j * h 1 ^ k ∂(G.opeMeasureAt r₁ r₂) ≤
          Δ ^ (2 * α * (j + k : ℝ)) * (r₁ * r₂) ^ (Δ ^ (2 * α) * (1 + g Δ)) := by
  set s₁ := -Real.log r₁; set s₂ := -Real.log r₂
  have hs₁_pos : 0 < s₁ := neg_pos.mpr (Real.log_neg hr₁.1 hr₁.2)
  have hs₂_pos : 0 < s₂ := neg_pos.mpr (Real.log_neg hr₂.1 hr₂.2)
  have hsum_pos : 0 < s₁ + s₂ := add_pos hs₁_pos hs₂_pos
  let g : ℝ → ℝ := fun Δ ↦
    -((2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) / (s₁ + s₂)) * Δ ^ (1 - 2 * α)
  refine ⟨g, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(2 + Real.log 16 + 4 * (2 * α - 1)) / (s₁ + s₂), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with Δ hΔ
    have hΔ_pos : 0 < Δ := (Real.exp_pos 1).trans_le hΔ
    have hlog_ge : 1 ≤ Real.log Δ := by simpa using Real.log_le_log (Real.exp_pos 1) hΔ
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hnum_nn : 0 ≤ 2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ := by nlinarith
    have hrpow_pos : 0 < Δ ^ (1 - 2 * α) := Real.rpow_pos_of_pos hΔ_pos _
    have hg_nonpos : g Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hnum_nn hsum_pos.le)) hrpow_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hg_nonpos,
      abs_of_nonneg (mul_nonneg hrpow_pos.le (by linarith))]
    dsimp [g]
    rw [neg_mul, neg_neg, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hsum_pos]
    have hlin : 2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ ≤
        (2 + Real.log 16 + 4 * (2 * α - 1)) * Real.log Δ := by nlinarith
    calc (2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) * Δ ^ (1 - 2 * α)
        ≤ ((2 + Real.log 16 + 4 * (2 * α - 1)) * Real.log Δ) * Δ ^ (1 - 2 * α) := by
          gcongr
      _ = (2 + Real.log 16 + 4 * (2 * α - 1)) * (Δ ^ (1 - 2 * α) * Real.log Δ) := by
          ring
  · have htend_neg : Filter.Tendsto (fun Δ : ℝ ↦ Δ ^ (1 - 2 * α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - 2 * α))).congr fun _ ↦ by simp
    have htend_pos : Filter.Tendsto (fun Δ : ℝ ↦ Δ ^ (2 * α)) atTop atTop :=
      tendsto_rpow_atTop (by linarith : 0 < 2 * α)
    have hev : ∀ᶠ Δ : ℝ in atTop, 1 ≤ Δ ∧ Δ ^ (1 - 2 * α) ≤ sStar ∧
        Δ ^ (1 - 2 * α) ≤ s₁ / 2 ∧ Δ ^ (1 - 2 * α) ≤ s₂ / 2 ∧
        max (2 * (j : ℝ) / s₁) (2 * (k : ℝ) / s₂) ≤ Δ ^ (2 * α) :=
      ((Filter.eventually_ge_atTop 1).and (((htend_neg.eventually (ge_mem_nhds sStar_pos)).and
        ((htend_neg.eventually (ge_mem_nhds (half_pos hs₁_pos))).and
          (htend_neg.eventually (ge_mem_nhds (half_pos hs₂_pos))))).and
        (htend_pos.eventually_ge_atTop _))).mono fun _ ⟨h1, ⟨⟨h2, h3, h4⟩, h5⟩⟩ ↦
        ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max 1 B, by positivity, fun Δ hΔ G ↦ ?_⟩
    obtain ⟨hΔ1, hs'_star, hs'_1, hs'_2, hM_ge⟩ := hB Δ ((le_max_right 1 B).trans hΔ)
    have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ1
    set M := Δ ^ (2 * α); set s' := Δ ^ (1 - 2 * α)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hΔ_pos _
    have hs'_pos : 0 < s' := Real.rpow_pos_of_pos hΔ_pos _
    set S : Set R2 := {h : R2 | M ≤ h 0 ∧ M ≤ h 1}
    have hS_meas : MeasurableSet S :=
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))).measurableSet
    have hr'_mem : Real.exp (-s') ∈ Set.Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs'_pos)⟩
    have hj_le : (j : ℝ) / M ≤ s₁ - s' := by
      have h1 : 2 * (j : ℝ) / s₁ ≤ M := (le_max_left _ _).trans hM_ge
      rw [div_le_iff₀ hs₁_pos] at h1
      have : (j : ℝ) / M ≤ s₁ / 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    have hk_le : (k : ℝ) / M ≤ s₂ - s' := by
      have h1 : 2 * (k : ℝ) / s₂ ≤ M := (le_max_right _ _).trans hM_ge
      rw [div_le_iff₀ hs₂_pos] at h1
      have : (k : ℝ) / M ≤ s₂ / 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    have hset_le := setIntegral_opeMeasureAt_tail_le G hr₁ hr₂ hr'_mem hr'_mem hS_meas j k
      (fun h ⟨hh0, hh1⟩ ↦ by
        rw [rpow_radial_split (s' := s') hr₁.1, rpow_radial_split (s' := s') hr₂.1]
        have hb0 := pow_mul_exp_neg_le j hM_pos hj_le hh0
        have hb1 := pow_mul_exp_neg_le k hM_pos hk_le hh1
        have hnn1 : 0 ≤ h 1 ^ k * Real.exp (-(s₂ - s') * h 1) :=
          mul_nonneg (pow_nonneg (hM_pos.le.trans hh1) k) (Real.exp_pos _).le
        have hrad_nn : 0 ≤ (Real.exp (-s') / rhoStar) ^ (h 0) *
            (Real.exp (-s') / rhoStar) ^ (h 1) :=
          mul_nonneg (Real.rpow_nonneg (div_pos (Real.exp_pos _) rhoStar_pos).le _)
            (Real.rpow_nonneg (div_pos (Real.exp_pos _) rhoStar_pos).le _)
        calc h 0 ^ j * h 1 ^ k *
              ((Real.exp (-(s₁ - s') * h 0) * (Real.exp (-s') / rhoStar) ^ (h 0)) *
                (Real.exp (-(s₂ - s') * h 1) * (Real.exp (-s') / rhoStar) ^ (h 1)))
            = ((h 0 ^ j * Real.exp (-(s₁ - s') * h 0)) *
                (h 1 ^ k * Real.exp (-(s₂ - s') * h 1))) *
                ((Real.exp (-s') / rhoStar) ^ (h 0) * (Real.exp (-s') / rhoStar) ^ (h 1)) := by ring
          _ ≤ ((M ^ j * Real.exp (-(s₁ - s') * M)) * (M ^ k * Real.exp (-(s₂ - s') * M))) *
                ((Real.exp (-s') / rhoStar) ^ (h 0) * (Real.exp (-s') / rhoStar) ^ (h 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hb0 hb1 hnn1 (mul_nonneg (pow_nonneg hM_pos.le j) (Real.exp_pos _).le))
                hrad_nn
          _ = M ^ (j + k) * Real.exp (-(s₁ + s₂ - 2 * s') * M) *
                ((Real.exp (-s') / rhoStar) ^ (h 0) * (Real.exp (-s') / rhoStar) ^ (h 1)) := by
              rw [pow_add, show (M ^ j * Real.exp (-(s₁ - s') * M)) *
                (M ^ k * Real.exp (-(s₂ - s') * M)) =
                M ^ j * M ^ k * (Real.exp (-(s₁ - s') * M) * Real.exp (-(s₂ - s') * M)) by ring,
                ← Real.exp_add, show -(s₁ - s') * M + -(s₂ - s') * M = -(s₁ + s₂ - 2 * s') * M by
                ring])
      (by positivity)
    have heval_le : G.evalRho (Real.exp (-s')) (Real.exp (-s')) ≤ (16 / s' ^ 4) ^ Δ := by
      have hc := evalRho_exp_neg_le_general G ⟨hs'_pos, hs'_star⟩ hr'_mem
      have hc_ge : 1 ≤ chiOfRho (Real.exp (-s')) := by
        rw [← chiOfRho_rhoStar]
        exact strictMonoOn_chiOfRho.monotoneOn rhoStar_mem_Ioo hr'_mem
          (exp_neg_sStar ▸ Real.exp_le_exp.mpr (neg_le_neg hs'_star))
      rw [max_eq_right hc_ge] at hc
      refine hc.trans (Real.rpow_le_rpow (by positivity) ?_ G.dim_pos.le)
      calc 4 / s' ^ 2 * chiOfRho (Real.exp (-s'))
          ≤ 4 / s' ^ 2 * (4 / s' ^ 2) :=
            mul_le_mul_of_nonneg_left (chiOfRho_exp_neg_le hs'_pos) (by positivity)
        _ = 16 / s' ^ 4 := by ring
    have hM_pow : M ^ (j + k) = Δ ^ (2 * α * (j + k : ℝ)) := by
      dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]; push_cast; ring
    have hs'M : s' * M = Δ := by
      dsimp [s', M]; rw [← Real.rpow_add hΔ_pos, show 1 - 2 * α + 2 * α = 1 by ring, Real.rpow_one]
    have h16_eq : (16 / s' ^ 4) ^ Δ =
        Real.exp ((Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) * Δ) := by
      have hs'4 : s' ^ 4 = Δ ^ (4 * (1 - 2 * α)) := by
        dsimp [s']
        rw [← Real.rpow_natCast (Δ ^ (1 - 2 * α)) 4, ← Real.rpow_mul hΔ_pos.le, Nat.cast_ofNat]
        congr 1; ring
      rw [Real.rpow_def_of_pos (by positivity : 0 < 16 / s' ^ 4),
        Real.log_div (by norm_num) (pow_ne_zero 4 hs'_pos.ne'), hs'4, Real.log_rpow hΔ_pos]
      congr 1; ring
    have hprod_eq : (r₁ * r₂) ^ (M * (1 + g Δ)) =
        Real.exp (-(s₁ + s₂ - 2 * s') * M) * (16 / s' ^ 4) ^ Δ := by
      rw [h16_eq, ← Real.exp_add, Real.rpow_def_of_pos (mul_pos hr₁.1 hr₂.1),
        Real.log_mul hr₁.1.ne' hr₂.1.ne',
        show Real.log r₁ + Real.log r₂ = -(s₁ + s₂) by dsimp [s₁, s₂]; ring]
      congr 1; dsimp [g]
      calc -(s₁ + s₂) * (M * (1 +
            -((2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) / (s₁ + s₂)) * Δ ^ (1 - 2 * α)))
          = -(s₁ + s₂) * M +
              (2 + Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) * (s' * M) := by
            dsimp [s']; field_simp [hsum_pos.ne']; ring
        _ = -(s₁ + s₂ - 2 * s') * M + (Real.log 16 + 4 * (2 * α - 1) * Real.log Δ) * Δ := by
            rw [hs'M]; rw [← hs'M]; ring
    refine hset_le.trans ?_
    rw [hM_pow, hprod_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heval_le (Real.exp_pos _).le)
      (Real.rpow_nonneg hΔ_pos.le _)

private lemma log_le_rpow_div {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ) :
    Real.log Δ ≤ Δ ^ δ / δ := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hΔ δ)
  rw [Real.log_rpow hΔ] at h
  rw [le_div_iff₀ hδ]; linarith

private lemma pure_moment_coarse_bound {α : ℝ} (hα : 1 / 2 < α) (m : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    ∃ Δ₀ > 0, ∀ Δ ≥ Δ₀, ∀ G : CrossingCorrelator Δ,
      G.moment r₁ r₂ m 0 ≤ Δ ^ (2 * α * (m : ℝ)) + 1 := by
  set s₁ := -Real.log r₁
  have hs₁_pos : 0 < s₁ := neg_pos.mpr (Real.log_neg hr₁.1 hr₁.2)
  set K : ℝ := 1 + Real.log (4 * max 1 (chiOfRho r₂)) + |xOfRho r₁| + |xOfRho r₂|
  set δ := (2 * α - 1) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have htend_s' : Filter.Tendsto (fun Δ : ℝ ↦ Δ ^ (1 - 2 * α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - 2 * α))).congr fun _ ↦ by simp
  have htend_δ : Filter.Tendsto (fun Δ : ℝ ↦ Δ ^ (-δ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hδ_pos
  have htend_M : Filter.Tendsto (fun Δ : ℝ ↦ Δ ^ (2 * α)) atTop atTop :=
    tendsto_rpow_atTop (by linarith : 0 < 2 * α)
  have htend_comb : Filter.Tendsto (fun Δ : ℝ ↦ K * Δ ^ (1 - 2 * α) +
      (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (-δ)) atTop (𝓝 0) := by
    simpa using (htend_s'.const_mul K).add (htend_δ.const_mul _)
  have hev : ∀ᶠ Δ : ℝ in atTop, 1 ≤ Δ ∧ Δ ^ (1 - 2 * α) ≤ sStar ∧
      Δ ^ (1 - 2 * α) ≤ s₁ / 2 ∧ 2 * (m : ℝ) / s₁ ≤ Δ ^ (2 * α) ∧
      K * Δ ^ (1 - 2 * α) + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (-δ) ≤ s₁ :=
    ((Filter.eventually_ge_atTop 1).and ((htend_s'.eventually (ge_mem_nhds sStar_pos)).and
      ((htend_s'.eventually (ge_mem_nhds (half_pos hs₁_pos))).and
        ((htend_M.eventually_ge_atTop _).and (htend_comb.eventually (ge_mem_nhds hs₁_pos)))))).mono
      fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 B, by positivity, fun Δ hΔ G ↦ ?_⟩
  obtain ⟨hΔ1, hs'_star, hs'_1, hM_ge, hK_le⟩ := hB Δ ((le_max_right 1 B).trans hΔ)
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ1
  set M := Δ ^ (2 * α); set s' := Δ ^ (1 - 2 * α)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hΔ_pos _
  have hs'_pos : 0 < s' := Real.rpow_pos_of_pos hΔ_pos _
  set A : Set R2 := {h : R2 | h 0 < M}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  have hprob := G.isProbabilityMeasure_opeMeasureAt hr₁ hr₂
  have hint_m := G.integrable_moment_opeMeasureAt hr₁ hr₂ m 0
  rw [G.moment_def, ← integral_add_compl hA_meas hint_m]
  have hlow : ∫ h in A, h 0 ^ m * h 1 ^ 0 ∂(G.opeMeasureAt r₁ r₂) ≤ Δ ^ (2 * α * (m : ℝ)) := by
    have hM_pow : M ^ m = Δ ^ (2 * α * (m : ℝ)) := by
      dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le]
    calc ∫ h in A, h 0 ^ m * h 1 ^ 0 ∂(G.opeMeasureAt r₁ r₂)
        ≤ ∫ _ in A, M ^ m ∂(G.opeMeasureAt r₁ r₂) := by
          refine integral_mono_ae hint_m.integrableOn (integrable_const _).integrableOn ?_
          exact (ae_restrict_iff' hA_meas).mpr
            ((ae_nonneg_opeMeasureAt G r₁ r₂).mono fun h hh hhA ↦ by
              dsimp only; rw [pow_zero, mul_one]; exact pow_le_pow_left₀ hh.1 hhA.le m)
      _ = (G.opeMeasureAt r₁ r₂).real A * M ^ m := setIntegral_const _
      _ ≤ 1 * M ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM_pos.le m)
          simpa [measureReal_def] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (G.opeMeasureAt r₁ r₂) A ≤ 1)
      _ = Δ ^ (2 * α * (m : ℝ)) := by rw [one_mul, hM_pow]
  have hhigh : ∫ h in Aᶜ, h 0 ^ m * h 1 ^ 0 ∂(G.opeMeasureAt r₁ r₂) ≤ 1 := by
    have hAc_eq : Aᶜ = {h : R2 | M ≤ h 0} := by ext h; simp [A]
    rw [hAc_eq]
    set S : Set R2 := {h : R2 | M ≤ h 0}
    have hS_meas : MeasurableSet S := hAc_eq ▸ hA_meas.compl
    suffices hmul : G.evalRho r₁ r₂ * ∫ h in S, h 0 ^ m * h 1 ^ 0 ∂(G.opeMeasureAt r₁ r₂) ≤
        G.evalRho r₁ r₂ from
      le_of_mul_le_mul_left (hmul.trans_eq (mul_one _).symm) (G.evalRho_pos hr₁ hr₂)
    have hr'_mem : Real.exp (-s') ∈ Set.Ioo 0 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs'_pos)⟩
    have hm_le : (m : ℝ) / M ≤ s₁ - s' := by
      rw [div_le_iff₀ hs₁_pos] at hM_ge
      have h2 : (m : ℝ) / M ≤ s₁ / 2 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    have hset_le := setIntegral_opeMeasureAt_tail_le G hr₁ hr₂ hr'_mem hr₂ hS_meas m 0
      (fun h hhS ↦ by
        rw [pow_zero, mul_one, rpow_radial_split (s' := s') hr₁.1,
          show h 0 ^ m * ((Real.exp (-(s₁ - s') * h 0) * (Real.exp (-s') / rhoStar) ^ (h 0)) *
            (r₂ / rhoStar) ^ (h 1)) =
            (h 0 ^ m * Real.exp (-(s₁ - s') * h 0)) *
              ((Real.exp (-s') / rhoStar) ^ (h 0) * (r₂ / rhoStar) ^ (h 1)) by ring]
        exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_le m hM_pos hm_le hhS)
          (mul_nonneg (Real.rpow_nonneg (div_pos (Real.exp_pos _) rhoStar_pos).le _)
            (Real.rpow_nonneg (div_pos hr₂.1 rhoStar_pos).le _)))
      (mul_nonneg (pow_nonneg hM_pos.le m) (Real.exp_pos _).le)
    have heval_lb : Real.exp (-Δ * (|xOfRho r₁| + |xOfRho r₂|)) ≤ G.evalRho r₁ r₂ := by
      have heq_x : G.evalRho r₁ r₂ = G.evalX (vec2 (xOfRho r₁) (xOfRho r₂)) := by
        rw [G.evalX_def, vec2_zero, vec2_one, rhoOfX_xOfRho hr₁, rhoOfX_xOfRho hr₂]
      have hlip := G.abs_dynFreeEnergy_sub_le_l1 (vec2 (xOfRho r₁) (xOfRho r₂)) 0
      simp only [G.dynFreeEnergy_zero, sub_zero, PiLp.zero_apply, vec2_zero, vec2_one] at hlip
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hlip).1 G.dim_pos.le
      rw [G.dynFreeEnergy_def, ← mul_assoc, mul_inv_cancel₀ G.dim_pos.ne', one_mul, ← heq_x] at hmul
      rw [← Real.exp_log (G.evalRho_pos hr₁ hr₂)]
      exact Real.exp_le_exp.mpr (by linarith)
    refine hset_le.trans ((mul_le_mul_of_nonneg_left
      (evalRho_exp_neg_le_general G ⟨hs'_pos, hs'_star⟩ hr₂)
      (mul_nonneg (pow_nonneg hM_pos.le m) (Real.exp_pos _).le)).trans (le_trans ?_ heval_lb))
    have hs'M : s' * M = Δ := by
      dsimp [s', M]; rw [← Real.rpow_add hΔ_pos, show 1 - 2 * α + 2 * α = 1 by ring, Real.rpow_one]
    have hM_exp : M ^ m = Real.exp (2 * α * m * Real.log Δ) := by
      dsimp [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ_pos.le, Real.rpow_def_of_pos hΔ_pos]
      congr 1; ring
    have hrpow_eq : ((4 / s' ^ 2) * max 1 (chiOfRho r₂)) ^ Δ =
        Real.exp ((Real.log (4 * max 1 (chiOfRho r₂)) + 2 * (2 * α - 1) * Real.log Δ) * Δ) := by
      have hs'2 : s' ^ 2 = Δ ^ (2 * (1 - 2 * α)) := by
        dsimp [s']
        rw [← Real.rpow_natCast (Δ ^ (1 - 2 * α)) 2, ← Real.rpow_mul hΔ_pos.le, Nat.cast_ofNat]
        congr 1; ring
      rw [show (4 / s' ^ 2) * max 1 (chiOfRho r₂) = (4 * max 1 (chiOfRho r₂)) / s' ^ 2 by ring,
        Real.rpow_def_of_pos (div_pos (by positivity) (sq_pos_of_pos hs'_pos)),
        Real.log_div (by positivity) (sq_pos_of_pos hs'_pos).ne', hs'2, Real.log_rpow hΔ_pos]
      congr 1; ring
    rw [hM_exp, hrpow_eq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog1 : Real.log Δ ≤ Δ ^ δ / δ := log_le_rpow_div hΔ_pos hδ_pos
    have hlog2 : Real.log Δ ≤ Δ ^ (2 * α - δ) / δ :=
      hlog1.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hΔ1 (by dsimp [δ]; linarith)) hδ_pos.le)
    have hmul_M := mul_le_mul_of_nonneg_right hK_le hM_pos.le
    have hp_δ : Δ ^ (-δ) * M = Δ ^ (2 * α - δ) := by
      dsimp [M]; rw [← Real.rpow_add hΔ_pos]; congr 1; ring
    have hp_Δδ : Δ * Δ ^ δ = Δ ^ (2 * α - δ) := by
      nth_rw 1 [← Real.rpow_one Δ]; rw [← Real.rpow_add hΔ_pos]; congr 1; dsimp [δ]; ring
    have hexpand : (K * s' + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (-δ)) * M =
        K * Δ + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (2 * α - δ) := by
      calc (K * s' + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (-δ)) * M
          = K * (s' * M) + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * (Δ ^ (-δ) * M) := by ring
        _ = K * Δ + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (2 * α - δ) := by
            rw [hs'M, hp_δ]
    change (K * s' + (2 * (2 * α - 1) / δ + 2 * α * m / δ) * Δ ^ (-δ)) * M ≤ s₁ * M at hmul_M
    rw [hexpand] at hmul_M
    have hterm1 : 2 * (2 * α - 1) * Real.log Δ * Δ ≤
        (2 * (2 * α - 1) / δ) * Δ ^ (2 * α - δ) := by
      calc 2 * (2 * α - 1) * Real.log Δ * Δ
          ≤ 2 * (2 * α - 1) * (Δ ^ δ / δ) * Δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by linarith)) hΔ_pos.le
        _ = (2 * (2 * α - 1) / δ) * Δ ^ (2 * α - δ) := by rw [← hp_Δδ]; ring
    have hterm2 : 2 * α * m * Real.log Δ ≤ (2 * α * m / δ) * Δ ^ (2 * α - δ) := by
      calc 2 * α * m * Real.log Δ
          ≤ 2 * α * m * (Δ ^ (2 * α - δ) / δ) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = (2 * α * m / δ) * Δ ^ (2 * α - δ) := by ring
    dsimp [K] at hmul_M
    rw [show -(s₁ - s') * M = -s₁ * M + Δ by rw [← hs'M]; ring]; linarith
  linarith

/-- Coarse polynomial moment bound throughout the causal diamond: for every $\varepsilon > 0$,
$j, k \in \mathbb{N}$, and $(r_1, r_2) \in (0, 1)^2$, there exist $\Delta_0 > 0$ and $C > 0$ such
that $\omega_{j,k}(r_1, r_2) \le C \, \Delta^{j + k + \varepsilon}$ uniformly over all
$\Delta \ge \Delta_0$ and all `G : CrossingCorrelator Δ`. -/
theorem coarse_moment_bound {ε : ℝ} (hε : 0 < ε) (j k : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ Δ ≥ Δ₀, ∀ G : CrossingCorrelator Δ,
      G.moment r₁ r₂ j k ≤ C * Δ ^ ((j + k : ℝ) + ε) := by
  set m := j + k
  set α := 1 / 2 + ε / (2 * ((m : ℝ) + 1))
  have hα : 1 / 2 < α := by dsimp [α]; linarith [div_pos hε (by positivity : 0 < 2 * ((m : ℝ) + 1))]
  obtain ⟨Δ₁, _, h1⟩ := pure_moment_coarse_bound hα m hr₁ hr₂
  obtain ⟨Δ₂, _, h2⟩ := pure_moment_coarse_bound hα m hr₂ hr₁
  refine ⟨max 1 (max Δ₁ Δ₂), by positivity, 4, by norm_num, fun Δ hΔ G ↦ ?_⟩
  have hΔ1 : 1 ≤ Δ := (le_max_left _ _).trans hΔ
  have hΔ_rest : max Δ₁ Δ₂ ≤ Δ := (le_max_right _ _).trans hΔ
  have hm_sum : G.moment r₁ r₂ j k ≤ G.moment r₁ r₂ m 0 + G.moment r₂ r₁ m 0 := by
    rw [G.moment_chiral r₁ r₂ 0 m, G.moment_def, G.moment_def, G.moment_def,
      ← integral_add (G.integrable_moment_opeMeasureAt hr₁ hr₂ m 0)
        (G.integrable_moment_opeMeasureAt hr₁ hr₂ 0 m)]
    refine integral_mono_ae (G.integrable_moment_opeMeasureAt hr₁ hr₂ j k)
      ((G.integrable_moment_opeMeasureAt hr₁ hr₂ m 0).add
        (G.integrable_moment_opeMeasureAt hr₁ hr₂ 0 m)) ?_
    filter_upwards [ae_nonneg_opeMeasureAt G r₁ r₂] with h ⟨hh0, hh1⟩
    simp only [pow_zero, mul_one, one_mul]
    rcases le_total (h 0) (h 1) with hle | hle
    · have : h 0 ^ j * h 1 ^ k ≤ h 1 ^ m := by
        dsimp [m]; rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh0 hle j) (pow_nonneg hh1 k)
      linarith [pow_nonneg hh0 m]
    · have : h 0 ^ j * h 1 ^ k ≤ h 0 ^ m := by
        dsimp [m]; rw [pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh1 hle k) (pow_nonneg hh0 j)
      linarith [pow_nonneg hh1 m]
  have hexp_le : 2 * α * (m : ℝ) ≤ (j + k : ℝ) + ε := by
    have hm_cast : (m : ℝ) = (j + k : ℝ) := by dsimp [m]; push_cast; ring
    rw [← hm_cast]; dsimp [α]
    have hden : 0 < (m : ℝ) + 1 := by positivity
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    calc (2 * (1 / 2 + ε / (2 * ((m : ℝ) + 1)))) * (m : ℝ)
        = (m : ℝ) + ε * ((m : ℝ) / ((m : ℝ) + 1)) := by field_simp [hden.ne']
      _ ≤ (m : ℝ) + ε * 1 := by nlinarith
      _ = (m : ℝ) + ε := by ring
  have hrpow1 : Δ ^ (2 * α * (m : ℝ)) ≤ Δ ^ ((j + k : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hΔ1 hexp_le
  have hrpow0 : 1 ≤ Δ ^ ((j + k : ℝ) + ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hΔ1 (by positivity : (0 : ℝ) ≤ (j + k : ℝ) + ε)
  have hb1 := h1 Δ ((le_max_left Δ₁ Δ₂).trans hΔ_rest) G
  have hb2 := h2 Δ ((le_max_right Δ₁ Δ₂).trans hΔ_rest) G
  linarith

/-- Along any heavying sequence, $\omega_{j,k}(r_1, r_2) = O(\Delta_n^{j + k + \varepsilon})$ as
$n \to \infty$. -/
theorem HeavyingSequence.moment_isBigO (H : HeavyingSequence) {ε : ℝ} (hε : 0 < ε) (j k : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (fun n ↦ (H.corr n).moment r₁ r₂ j k) =O[atTop]
      (fun n ↦ (H.dim n) ^ ((j + k : ℝ) + ε)) := by
  obtain ⟨Δ₀, _, C, _, hC⟩ := coarse_moment_bound hε j k hr₁ hr₂
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [H.dim_tendsto.eventually_ge_atTop Δ₀] with n hn
  rw [Real.norm_of_nonneg ((H.corr n).moment_nonneg hr₁ hr₂ j k),
    Real.norm_of_nonneg (Real.rpow_nonneg (H.dim_pos n).le _)]
  exact hC (H.dim n) hn (H.corr n)

/-! ### 2. Self-dual pure moments and sharp second-moment bounds -/

/-- Upper root $\omega_2^{(+)}(\Delta) =
\frac{1}{8}(6\Delta^2 + 3\Delta + \sqrt{\Delta^2(4\Delta(\Delta + 3) + 13)})$ of the self-dual
Hankel-crossing constraint. -/
noncomputable def omega2Plus (Δ : ℝ) : ℝ :=
  (6 * Δ ^ 2 + 3 * Δ + Real.sqrt (Δ ^ 2 * (4 * Δ * (Δ + 3) + 13))) / 8

theorem omega2Plus_def (Δ : ℝ) :
    omega2Plus Δ = (6 * Δ ^ 2 + 3 * Δ + Real.sqrt (Δ ^ 2 * (4 * Δ * (Δ + 3) + 13))) / 8 := by rfl

private noncomputable def gShift (u : ℝ) : ℝ := Real.sinh ((sStar - u) / 2)

private lemma gShift_pos {u : ℝ} (hu : u < sStar) : 0 < gShift u := by
  dsimp [gShift]; rw [Real.sinh_eq]
  have hlt : Real.exp (-((sStar - u) / 2)) < Real.exp ((sStar - u) / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma gShift_zero : gShift 0 = 1 := by
  simp [gShift, sinh_sStar_div_two]

private lemma hasDerivAt_gShift (u : ℝ) :
    HasDerivAt gShift (-Real.cosh ((sStar - u) / 2) / 2) u := by
  refine ((Real.hasDerivAt_sinh ((sStar - u) / 2)).comp u
    (((hasDerivAt_const u sStar).sub (hasDerivAt_id u)).div_const 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_cosh_sStar (u : ℝ) :
    HasDerivAt (fun v ↦ Real.cosh ((sStar - v) / 2)) (-gShift u / 2) u := by
  refine ((Real.hasDerivAt_cosh ((sStar - u) / 2)).comp u
    (((hasDerivAt_const u sStar).sub (hasDerivAt_id u)).div_const 2)).congr_deriv ?_
  dsimp [gShift]; ring

private lemma chiOfRho_rhoStar_mul_exp {u : ℝ} (hu : u < sStar) :
    chiOfRho (rhoStar * Real.exp u) = (gShift u ^ 2)⁻¹ := by
  have hr : rhoStar * Real.exp u = Real.exp (u - sStar) := by
    rw [← exp_neg_sStar, ← Real.exp_add]; ring_nf
  rw [hr, chiOfRho_apply, gShift, Real.sinh_eq]
  have he1 : Real.exp ((sStar - u) / 2) ^ 2 = Real.exp (sStar - u) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have he2 : Real.exp (-((sStar - u) / 2)) ^ 2 = Real.exp (u - sStar) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have he3 : Real.exp ((sStar - u) / 2) * Real.exp (-((sStar - u) / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he4 : Real.exp (sStar - u) * Real.exp (u - sStar) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1m : 1 - Real.exp (u - sStar) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have h1 : (Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 *
      Real.exp (u - sStar) = (1 - Real.exp (u - sStar)) ^ 2 := by
    calc (Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 *
          Real.exp (u - sStar)
        = (Real.exp (sStar - u) + Real.exp (u - sStar) - 2) * Real.exp (u - sStar) := by
            rw [sub_sq, he1, he2, mul_assoc, he3, mul_one]; ring
      _ = Real.exp (sStar - u) * Real.exp (u - sStar) + Real.exp (u - sStar) ^ 2 -
            2 * Real.exp (u - sStar) := by ring
      _ = (1 - Real.exp (u - sStar)) ^ 2 := by rw [he4]; ring
  have hsub_ne : Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2)) ≠ 0 := by
    have hpos := gShift_pos hu; rw [gShift, Real.sinh_eq] at hpos; linarith
  rw [div_pow, inv_div]
  calc 4 * Real.exp (u - sStar) / (1 - Real.exp (u - sStar)) ^ 2
      = 4 * Real.exp (u - sStar) /
          ((Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 *
            Real.exp (u - sStar)) := by rw [h1]
    _ = 2 ^ 2 / (Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 := by
        field_simp [(Real.exp_pos (u - sStar)).ne', pow_ne_zero 2 hsub_ne]; ring

namespace CrossingCorrelator

section SelfDualMoments

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Exact first pure moment $\omega_1 = \Delta / \sqrt{2}$ at the self-dual point. -/
theorem pureMoment_one : G.pureMoment 1 = Δ / Real.sqrt 2 := by
  have hc := G.moment_one_zero_crossing rhoStar_mem_Ioo rhoStar_mem_Ioo
  rw [rhoHat_rhoStar, ← pureMoment_def, one_add_rhoStar, one_sub_rhoStar, sqrt_rhoStar] at hc
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (2 * Real.sqrt 2 * (Real.sqrt 2 - 1)) / (2 * (Real.sqrt 2 - 1)) = Real.sqrt 2 := by
    field_simp [hne]
  have h2 : 2 * (Real.sqrt 2 - 1) / (2 * (Real.sqrt 2 - 1)) = 1 := by field_simp [hne]
  rw [h1, h2, one_mul] at hc
  have hsum : 2 * G.pureMoment 1 = Δ * Real.sqrt 2 := by linarith
  calc G.pureMoment 1 = (2 * G.pureMoment 1) / 2 := by ring
    _ = (Δ * Real.sqrt 2) / 2 := by rw [hsum]
    _ = Δ / Real.sqrt 2 := by field_simp [h2ne]; rw [hsq]

/-- Exact anti-chiral first moment $\omega_{0,1}(\boldsymbol{\rho}_*) = \Delta / \sqrt{2}$ at the
self-dual point. -/
theorem moment_selfDual_zero_one : G.moment rhoStar rhoStar 0 1 = Δ / Real.sqrt 2 := by
  rw [G.moment_selfDual_zero_right, G.pureMoment_one]

/-- Exact linear relation between the third and second pure moments at the self-dual point from
the third derivative of crossing symmetry:
$\omega_3 = \frac{\Delta - 2\Delta^2(4\Delta + 3)}{8\sqrt{2}} +
\frac{3(2\Delta + 1)}{2\sqrt{2}} \omega_2$. -/
theorem pureMoment_three_eq :
    G.pureMoment 3 =
      (Δ - 2 * Δ ^ 2 * (4 * Δ + 3)) / (8 * Real.sqrt 2) +
        3 * (2 * Δ + 1) / (2 * Real.sqrt 2) * G.pureMoment 2 := by
  let f : ℕ → ℝ → ℝ := fun k u ↦ G.shiftedMomentIntegral k 0 (vec2 u 0)
  have hf_deriv : ∀ (k : ℕ) {u : ℝ}, u < sStar → HasDerivAt (f k) (f (k + 1) u) u :=
    fun k _ hu ↦ G.hasDerivAt_shiftedMomentIntegral_fst k 0 hu sStar_pos
  have hf0 : f 0 0 = 1 := by
    dsimp [f]; rw [vec2_zero_zero, G.shiftedMomentIntegral_at_zero, G.moment_zero_zero
      rhoStar_mem_Ioo rhoStar_mem_Ioo]
  have hf_val : ∀ k, f k 0 = G.pureMoment k := fun k ↦ by
    dsimp [f]; rw [vec2_zero_zero, G.shiftedMomentIntegral_at_zero, pureMoment_def]
  let g1 : ℝ → ℝ := fun u ↦ -Real.cosh ((sStar - u) / 2) / 2
  have hg_d : ∀ u : ℝ, HasDerivAt gShift (g1 u) u := hasDerivAt_gShift
  have hg1_d : ∀ u : ℝ, HasDerivAt g1 (gShift u / 4) u := fun u ↦
    ((hasDerivAt_cosh_sStar u).neg.div_const 2).congr_deriv (by dsimp [gShift]; ring)
  let q1 : ℝ → ℝ := fun u ↦ g1 u / gShift u
  let q2 : ℝ → ℝ := fun u ↦ -1 / (4 * gShift u ^ 2)
  have hq_d : ∀ {u : ℝ}, u < sStar → HasDerivAt (fun v ↦ Real.log (gShift v)) (q1 u) u :=
    fun hu ↦ (hg_d _).log (gShift_pos hu).ne'
  have hq1_d : ∀ {u : ℝ}, u < sStar → HasDerivAt q1 (q2 u) u := fun {u} hu ↦ by
    refine ((hg1_d u).div (hg_d u) (gShift_pos hu).ne').congr_deriv ?_
    dsimp [g1, gShift, q2]
    have hne : Real.sinh ((sStar - u) / 2) ≠ 0 := (gShift_pos hu).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq ((sStar - u) / 2)
    field_simp [hne]; nlinarith
  have hq2_d0 : HasDerivAt q2 (-Real.sqrt 2 / 4) 0 := by
    have hd_sq : HasDerivAt (fun v ↦ 4 * gShift v ^ 2) (-4 * Real.sqrt 2) 0 := by
      refine (((hg_d 0).pow 2).const_mul 4).congr_deriv ?_
      dsimp [g1]; rw [gShift_zero, sub_zero, cosh_sStar_div_two]; ring
    refine ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div hd_sq
      (by rw [gShift_zero]; norm_num)).congr_deriv ?_
    rw [gShift_zero]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2ne]; nlinarith
  let p : ℝ → ℝ := fun u ↦ Real.exp (2 * Δ * Real.log (gShift u))
  let p1 : ℝ → ℝ := fun u ↦ 2 * Δ * q1 u * p u
  let p2 : ℝ → ℝ := fun u ↦ (2 * Δ * q2 u + (2 * Δ * q1 u) ^ 2) * p u
  have hp_d : ∀ {u : ℝ}, u < sStar → HasDerivAt p (p1 u) u := fun hu ↦
    (((hq_d hu).const_mul (2 * Δ)).exp).congr_deriv (by dsimp [p, p1]; ring)
  have hp1_d : ∀ {u : ℝ}, u < sStar → HasDerivAt p1 (p2 u) u := fun hu ↦
    ((((hq1_d hu).const_mul (2 * Δ)).mul (hp_d hu))).congr_deriv (by dsimp [p1, p2]; ring)
  have hp0 : p 0 = 1 := by dsimp [p]; rw [gShift_zero, Real.log_one, mul_zero, Real.exp_zero]
  have hq1_0 : q1 0 = -Real.sqrt 2 / 2 := by
    dsimp [q1, g1]; rw [gShift_zero, sub_zero, cosh_sStar_div_two, div_one]
  have hq2_0 : q2 0 = -1 / 4 := by dsimp [q2]; rw [gShift_zero]; ring
  have hp2_d0 : HasDerivAt p2
      ((2 * Δ * (-Real.sqrt 2 / 4) + 2 * (2 * Δ * q1 0) * (2 * Δ * q2 0)) * p 0 +
        (2 * Δ * q2 0 + (2 * Δ * q1 0) ^ 2) * p1 0) 0 := by
    have hd_inner : HasDerivAt (fun u ↦ 2 * Δ * q2 u + (2 * Δ * q1 u) ^ 2)
        (2 * Δ * (-Real.sqrt 2 / 4) + 2 * (2 * Δ * q1 0) * (2 * Δ * q2 0)) 0 := by
      refine ((hq2_d0.const_mul (2 * Δ)).add
        (((hq1_d sStar_pos).const_mul (2 * Δ)).pow 2)).congr_deriv ?_
      dsimp; ring
    exact hd_inner.mul (hp_d sStar_pos)
  let L : ℝ → ℝ := fun u ↦ p u * f 0 u
  let L1 : ℝ → ℝ := fun u ↦ p1 u * f 0 u + p u * f 1 u
  let L2 : ℝ → ℝ := fun u ↦ p2 u * f 0 u + 2 * p1 u * f 1 u + p u * f 2 u
  have hL_d : ∀ {u : ℝ}, u < sStar → HasDerivAt L (L1 u) u := fun hu ↦
    (hp_d hu).mul (hf_deriv 0 hu)
  have hL1_d : ∀ {u : ℝ}, u < sStar → HasDerivAt L1 (L2 u) u := fun hu ↦
    (((hp1_d hu).mul (hf_deriv 0 hu)).add ((hp_d hu).mul (hf_deriv 1 hu))).congr_deriv
      (by dsimp [L2]; ring)
  have hL2_d0 : HasDerivAt L2
      (((2 * Δ * (-Real.sqrt 2 / 4) + 2 * (2 * Δ * q1 0) * (2 * Δ * q2 0)) * p 0 +
          (2 * Δ * q2 0 + (2 * Δ * q1 0) ^ 2) * p1 0) * f 0 0 +
        3 * p2 0 * f 1 0 + 3 * p1 0 * f 2 0 + p 0 * f 3 0) 0 := by
    refine (((hp2_d0.mul (hf_deriv 0 sStar_pos)).add
      (((hp1_d sStar_pos).const_mul 2).mul (hf_deriv 1 sStar_pos))).add
      ((hp_d sStar_pos).mul (hf_deriv 2 sStar_pos))).congr_deriv ?_
    ring
  let ψ : ℝ → ℝ := fun u ↦ Real.log (rhoHat (rhoStar * Real.exp u) / rhoStar)
  have hψ_zero : ψ 0 = 0 := by
    dsimp [ψ]; rw [Real.exp_zero, mul_one, rhoHat_rhoStar, div_self rhoStar_ne_zero, Real.log_one]
  have hψ_lt : ∀ {u : ℝ}, u < sStar → ψ u < sStar := fun hu ↦
    log_div_rhoStar_lt_sStar (rhoHat_mem_Ioo (rhoStar_mul_exp_mem_Ioo hu))
  have hψ_d : ∀ {u : ℝ}, u < sStar → HasDerivAt ψ (-(gShift u)⁻¹) u := fun {u} hu ↦ by
    have hrm := rhoStar_mul_exp_mem_Ioo hu
    have hd_r : HasDerivAt (fun v ↦ rhoStar * Real.exp v) (rhoStar * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul rhoStar
    have hd_rh := (hasDerivAt_rhoHat hrm.1).comp u hd_r
    have hd_log := ((hd_rh.log (rhoHat_mem_Ioo hrm).1.ne').sub_const (Real.log rhoStar))
    have hloc :
        (fun v ↦ Real.log (rhoHat (rhoStar * Real.exp v)) - Real.log rhoStar) =ᶠ[𝓝 u] ψ := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      dsimp [ψ]
      rw [Real.log_div (rhoHat_mem_Ioo (rhoStar_mul_exp_mem_Ioo hv)).1.ne' rhoStar_ne_zero]
    refine (hd_log.congr_of_eventuallyEq hloc.symm).congr_deriv ?_
    rw [← deriv_rhoHat hrm.1]
    have hld := log_deriv_rhoHat hrm
    have hr_exp : rhoStar * Real.exp u = Real.exp ((u - sStar) / 2) ^ 2 := by
      rw [← exp_neg_sStar, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    have hsqrt_eq : Real.sqrt (rhoStar * Real.exp u) = Real.exp ((u - sStar) / 2) := by
      rw [hr_exp, Real.sqrt_sq (Real.exp_pos _).le]
    have halg : -2 * Real.sqrt (rhoStar * Real.exp u) / (1 - rhoStar * Real.exp u) =
        -(gShift u)⁻¹ := by
      rw [hsqrt_eq, hr_exp, gShift, Real.sinh_eq,
        show -((sStar - u) / 2) = (u - sStar) / 2 by ring]
      have h1m : 1 - Real.exp ((u - sStar) / 2) ^ 2 ≠ 0 := by rw [← hr_exp]; linarith [hrm.2]
      have hsub_ne : Real.exp ((sStar - u) / 2) - Real.exp ((u - sStar) / 2) ≠ 0 := by
        have hpos := gShift_pos hu
        rw [gShift, Real.sinh_eq, show -((sStar - u) / 2) = (u - sStar) / 2 by ring] at hpos
        linarith
      have he_inv : Real.exp ((sStar - u) / 2) * Real.exp ((u - sStar) / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      field_simp [h1m, hsub_ne]
      have hdiff_id : Real.exp ((u - sStar) / 2) *
            (Real.exp ((sStar - u) / 2) - Real.exp ((u - sStar) / 2)) =
          1 - Real.exp ((u - sStar) / 2) ^ 2 := by
        rw [mul_sub, mul_comm (Real.exp ((u - sStar) / 2)), he_inv, sq]
      rw [hdiff_id]
    calc deriv rhoHat (rhoStar * Real.exp u) * (rhoStar * Real.exp u) /
            rhoHat (rhoStar * Real.exp u)
        = (rhoStar * Real.exp u) * deriv rhoHat (rhoStar * Real.exp u) /
            rhoHat (rhoStar * Real.exp u) := by ring
      _ = -2 * Real.sqrt (rhoStar * Real.exp u) / (1 - rhoStar * Real.exp u) := hld
      _ = -(gShift u)⁻¹ := halg
  let R : ℝ → ℝ := fun u ↦ f 0 (ψ u)
  let R1 : ℝ → ℝ := fun u ↦ -(gShift u)⁻¹ * f 1 (ψ u)
  let R2 : ℝ → ℝ := fun u ↦ (gShift u ^ 2)⁻¹ * (g1 u * f 1 (ψ u) + f 2 (ψ u))
  have hR_d : ∀ {u : ℝ}, u < sStar → HasDerivAt R (R1 u) u := fun hu ↦
    ((hf_deriv 0 (hψ_lt hu)).comp _ (hψ_d hu)).congr_deriv (by dsimp [R1]; ring)
  have hR1_d : ∀ {u : ℝ}, u < sStar → HasDerivAt R1 (R2 u) u := fun {u} hu ↦ by
    have hd_inv : HasDerivAt (fun v ↦ -(gShift v)⁻¹) (g1 u / gShift u ^ 2) u :=
      ((hg_d u).inv (gShift_pos hu).ne').neg.congr_deriv (by ring)
    have hd_f1 : HasDerivAt (fun v ↦ f 1 (ψ v)) (f 2 (ψ u) * (-(gShift u)⁻¹)) u :=
      (hf_deriv 1 (hψ_lt hu)).comp u (hψ_d hu)
    refine (hd_inv.mul hd_f1).congr_deriv ?_
    dsimp [R2]
    have hne : gShift u ≠ 0 := (gShift_pos hu).ne'
    field_simp [hne]
  have hR2_d0 : HasDerivAt R2
      ((-2 * g1 0) * (g1 0 * f 1 0 + f 2 0) +
        (1 / 4 * f 1 0 - g1 0 * f 2 0 - f 3 0)) 0 := by
    have hd_gsq_inv : HasDerivAt (fun v ↦ (gShift v ^ 2)⁻¹) (-2 * g1 0) 0 := by
      have hsq : HasDerivAt (fun v ↦ gShift v ^ 2) (2 * g1 0) 0 :=
        (((hasDerivAt_id' (gShift 0)).pow 2).comp 0 (hg_d 0)).congr_deriv
          (by simp [gShift_zero])
      exact (hsq.inv (by rw [gShift_zero]; norm_num)).congr_deriv (by rw [gShift_zero]; ring)
    have hd_f1_0 : HasDerivAt (fun v ↦ f 1 (ψ v)) (-f 2 0) 0 := by
      refine ((hf_deriv 1 (hψ_lt sStar_pos)).comp 0 (hψ_d sStar_pos)).congr_deriv ?_
      rw [hψ_zero, gShift_zero]; ring
    have hd_f2_0 : HasDerivAt (fun v ↦ f 2 (ψ v)) (-f 3 0) 0 := by
      refine ((hf_deriv 2 (hψ_lt sStar_pos)).comp 0 (hψ_d sStar_pos)).congr_deriv ?_
      rw [hψ_zero, gShift_zero]; ring
    have hd_inner : HasDerivAt (fun v ↦ g1 v * f 1 (ψ v) + f 2 (ψ v))
        (1 / 4 * f 1 0 - g1 0 * f 2 0 - f 3 0) 0 := by
      have hg1_0 := hg1_d 0
      rw [gShift_zero] at hg1_0
      refine ((hg1_0.mul hd_f1_0).add hd_f2_0).congr_deriv ?_
      rw [hψ_zero]; ring
    refine (hd_gsq_inv.mul hd_inner).congr_deriv ?_
    rw [hψ_zero, gShift_zero]; ring
  have hLR_eq : L =ᶠ[𝓝 0] R := by
    filter_upwards [isOpen_Iio.mem_nhds sStar_pos] with u hu
    dsimp [L, R, f, p]
    simp only [G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one, Real.exp_zero, mul_one]
    rw [G.evalRho_crossing (rhoStar_mul_exp_mem_Ioo hu) rhoStar_mem_Ioo,
      chiOfRho_rhoStar, mul_one, rhoHat_rhoStar,
      show rhoStar * Real.exp (ψ u) = rhoHat (rhoStar * Real.exp u) from
        rhoStar_mul_exp_log_div (rhoHat_mem_Ioo (rhoStar_mul_exp_mem_Ioo hu)).1,
      chiOfRho_rhoStar_mul_exp hu, ← mul_assoc]
    have hg_pos := gShift_pos hu
    have h1 : Real.exp (2 * Δ * Real.log (gShift u)) * ((gShift u ^ 2)⁻¹) ^ Δ = 1 := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr (sq_pos_of_pos hg_pos)), ← Real.exp_add,
        Real.log_inv, Real.log_pow]
      push_cast
      rw [show 2 * Δ * Real.log (gShift u) + -(2 * Real.log (gShift u)) * Δ = 0 by ring,
        Real.exp_zero]
    rw [h1, one_mul]
  have hL1R1_eq : L1 =ᶠ[𝓝 0] R1 := by
    have hd_eq := hLR_eq.deriv
    filter_upwards [isOpen_Iio.mem_nhds sStar_pos, hd_eq] with u hu hdu
    rwa [(hL_d hu).deriv, (hR_d hu).deriv] at hdu
  have hL2R2_eq : L2 =ᶠ[𝓝 0] R2 := by
    have hd_eq := hL1R1_eq.deriv
    filter_upwards [isOpen_Iio.mem_nhds sStar_pos, hd_eq] with u hu hdu
    rwa [(hL1_d hu).deriv, (hR1_d hu).deriv] at hdu
  have h3_eq := hL2_d0.unique (hR2_d0.congr_of_eventuallyEq hL2R2_eq)
  dsimp [p1, p2] at h3_eq
  have hg1_val : g1 0 = -Real.sqrt 2 / 2 := by
    dsimp [g1]; rw [sub_zero, cosh_sStar_div_two]
  rw [hp0, hq1_0, hq2_0, hg1_val, hf0, hf_val 1, hf_val 2, hf_val 3, G.pureMoment_one] at h3_eq
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [h2ne] at h3_eq
  rw [hsq] at h3_eq
  have halg1 : 8 * Real.sqrt 2 * G.pureMoment 3 =
      Δ - 2 * Δ ^ 2 * (4 * Δ + 3) + 12 * (2 * Δ + 1) * G.pureMoment 2 := by linarith
  rw [eq_add_of_sub_eq' (show G.pureMoment 3 - _ = _ by
    calc G.pureMoment 3 - 3 * (2 * Δ + 1) / (2 * Real.sqrt 2) * G.pureMoment 2
        = (8 * Real.sqrt 2 * G.pureMoment 3 - 12 * (2 * Δ + 1) * G.pureMoment 2) /
            (8 * Real.sqrt 2) := by field_simp [h2ne]; ring
      _ = (Δ - 2 * Δ ^ 2 * (4 * Δ + 3)) / (8 * Real.sqrt 2) := by rw [halg1]; ring)]; ring

/-- Stieltjes Hankel determinant inequality $\omega_2^2 \le \omega_1 \omega_3$ on
$\mathbb{R}^2_+$. -/
theorem pureMoment_two_sq_le_one_mul_three :
    G.pureMoment 2 ^ 2 ≤ G.pureMoment 1 * G.pureMoment 3 := by
  have hω1_pos : 0 < G.pureMoment 1 := by
    rw [G.pureMoment_one]; exact div_pos G.dim_pos (by positivity)
  set t := G.pureMoment 2 / G.pureMoment 1
  have hint1 : Integrable (fun h : R2 ↦ h 0) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 1 0
  have hint2 : Integrable (fun h : R2 ↦ h 0 ^ 2) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 2 0
  have hint3 : Integrable (fun h : R2 ↦ h 0 ^ 3) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 3 0
  have hnn : 0 ≤ ∫ h : R2, h 0 * (h 0 - t) ^ 2 ∂(G.baseMeasure : Measure R2) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [G.ae_nonneg] with h hh
    exact mul_nonneg hh.1 (sq_nonneg _)
  have hexp : (fun h : R2 ↦ h 0 * (h 0 - t) ^ 2) =
      fun h : R2 ↦ (h 0 ^ 3 - 2 * t * h 0 ^ 2) + t ^ 2 * h 0 := by ext h; ring
  rw [hexp, integral_add (f := fun h : R2 ↦ h 0 ^ 3 - 2 * t * h 0 ^ 2)
      (g := fun h : R2 ↦ t ^ 2 * h 0) (hint3.sub (hint2.const_mul (2 * t)))
      (hint1.const_mul (t ^ 2)),
    integral_sub (f := fun h : R2 ↦ h 0 ^ 3) (g := fun h : R2 ↦ 2 * t * h 0 ^ 2)
      hint3 (hint2.const_mul (2 * t)),
    integral_const_mul, integral_const_mul] at hnn
  have hm1 : ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) = G.pureMoment 1 := by
    rw [G.pureMoment_eq 1]; simp
  have hm2 : ∫ h : R2, h 0 ^ 2 ∂(G.baseMeasure : Measure R2) = G.pureMoment 2 :=
    (G.pureMoment_eq 2).symm
  have hm3 : ∫ h : R2, h 0 ^ 3 ∂(G.baseMeasure : Measure R2) = G.pureMoment 3 :=
    (G.pureMoment_eq 3).symm
  rw [hm1, hm2, hm3] at hnn
  have hmul := mul_nonneg hnn hω1_pos.le
  dsimp [t] at hmul
  have hne : G.pureMoment 1 ≠ 0 := hω1_pos.ne'
  have hsimp : (G.pureMoment 3 - 2 * (G.pureMoment 2 / G.pureMoment 1) * G.pureMoment 2 +
      (G.pureMoment 2 / G.pureMoment 1) ^ 2 * G.pureMoment 1) * G.pureMoment 1 =
      G.pureMoment 1 * G.pureMoment 3 - G.pureMoment 2 ^ 2 := by
    field_simp [hne]; ring
  linarith

/-- Sharp two-sided bounds on the second pure moment at the self-dual point:
$\Delta^2 / 2 \le \omega_2 \le \omega_2^{(+)}(\Delta)$. -/
theorem pureMoment_two_bounds :
    Δ ^ 2 / 2 ≤ G.pureMoment 2 ∧ G.pureMoment 2 ≤ omega2Plus Δ := by
  refine ⟨?_, ?_⟩
  · have hj := G.moment_one_zero_sq_le rhoStar_mem_Ioo rhoStar_mem_Ioo
    rw [← pureMoment_def, ← pureMoment_def, G.pureMoment_one, div_pow,
      Real.sq_sqrt (by norm_num)] at hj
    exact hj
  · have hhankel := G.pureMoment_two_sq_le_one_mul_three
    rw [G.pureMoment_one, G.pureMoment_three_eq] at hhankel
    have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hprod : Δ / Real.sqrt 2 *
        ((Δ - 2 * Δ ^ 2 * (4 * Δ + 3)) / (8 * Real.sqrt 2) +
          3 * (2 * Δ + 1) / (2 * Real.sqrt 2) * G.pureMoment 2) =
        (Δ ^ 2 - 2 * Δ ^ 3 * (4 * Δ + 3)) / 16 +
          3 * Δ * (2 * Δ + 1) / 4 * G.pureMoment 2 := by
      calc Δ / Real.sqrt 2 * ((Δ - 2 * Δ ^ 2 * (4 * Δ + 3)) / (8 * Real.sqrt 2) +
              3 * (2 * Δ + 1) / (2 * Real.sqrt 2) * G.pureMoment 2)
          = (Δ * (Δ - 2 * Δ ^ 2 * (4 * Δ + 3))) / (8 * (Real.sqrt 2 * Real.sqrt 2)) +
              (3 * Δ * (2 * Δ + 1) * G.pureMoment 2) / (2 * (Real.sqrt 2 * Real.sqrt 2)) := by
            ring
        _ = (Δ ^ 2 - 2 * Δ ^ 3 * (4 * Δ + 3)) / 16 +
              3 * Δ * (2 * Δ + 1) / 4 * G.pureMoment 2 := by
            rw [hmul]; ring
    rw [hprod] at hhankel
    have hdisc : (8 * G.pureMoment 2 - (6 * Δ ^ 2 + 3 * Δ)) ^ 2 ≤
        Δ ^ 2 * (4 * Δ * (Δ + 3) + 13) := by linarith
    have hle_sqrt : 8 * G.pureMoment 2 - (6 * Δ ^ 2 + 3 * Δ) ≤
        Real.sqrt (Δ ^ 2 * (4 * Δ * (Δ + 3) + 13)) := by
      rcases le_or_gt (8 * G.pureMoment 2 - (6 * Δ ^ 2 + 3 * Δ)) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · rw [← Real.sqrt_sq hgt.le]; exact Real.sqrt_le_sqrt hdisc
    rw [omega2Plus_def]; linarith

end SelfDualMoments

end CrossingCorrelator

/-- Explicit non-asymptotic remainder bounds for $\omega_2^{(+)}(\Delta) / \Delta^2$ for all
$\Delta > 0$. -/
theorem omega2Plus_sub_asymptotic_bounds {Δ : ℝ} (hΔ : 0 < Δ) :
    0 ≤ omega2Plus Δ / Δ ^ 2 - (1 + 3 / (4 * Δ)) ∧
      omega2Plus Δ / Δ ^ 2 - (1 + 3 / (4 * Δ)) ≤ 1 / (8 * Δ ^ 2) := by
  have hsq_eq : Δ ^ 2 * (4 * Δ * (Δ + 3) + 13) = (Δ * (2 * Δ + 3)) ^ 2 + 4 * Δ ^ 2 := by ring
  set S := Real.sqrt (Δ ^ 2 * (4 * Δ * (Δ + 3) + 13))
  have hS_ge : Δ * (2 * Δ + 3) ≤ S := by
    calc Δ * (2 * Δ + 3) = Real.sqrt ((Δ * (2 * Δ + 3)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Δ * (2 * Δ + 3)) ^ 2 + 4 * Δ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg (2 * Δ)])
      _ = S := by dsimp [S]; rw [hsq_eq]
  have hS_le : S ≤ Δ * (2 * Δ + 3) + 1 := by
    calc S = Real.sqrt ((Δ * (2 * Δ + 3)) ^ 2 + 4 * Δ ^ 2) := by dsimp [S]; rw [hsq_eq]
      _ ≤ Real.sqrt ((Δ * (2 * Δ + 3) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Δ * (2 * Δ + 3) + 1 := Real.sqrt_sq (by positivity)
  have hdiff : omega2Plus Δ / Δ ^ 2 - (1 + 3 / (4 * Δ)) =
      (S - Δ * (2 * Δ + 3)) / (8 * Δ ^ 2) := by
    dsimp [S]; rw [omega2Plus_def]; field_simp [hΔ.ne']; ring
  rw [hdiff]
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_div_iff_of_pos_right (by positivity : 0 < 8 * Δ ^ 2)).mpr (by linarith)⟩

/-- Large-$\Delta$ asymptotic expansion
$\omega_2^{(+)}(\Delta) / \Delta^2 = 1 + \frac{3}{4\Delta} + O(1 / \Delta^2)$. -/
theorem omega2Plus_asymptotic :
    (fun Δ : ℝ ↦ omega2Plus Δ / Δ ^ 2 - (1 + 3 / (4 * Δ))) =O[atTop]
      (fun Δ : ℝ ↦ 1 / Δ ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 8, ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with Δ hΔ
  obtain ⟨hlo, hhi⟩ := omega2Plus_sub_asymptotic_bounds hΔ
  rw [Real.norm_of_nonneg hlo, Real.norm_of_nonneg (by positivity)]
  exact hhi.trans_eq (by ring)

/-! ### 3. Rescaled OPE moment generating function and coherent-state approximation -/

private lemma one_lt_sStar : 1 < sStar := by
  rw [sStar_def, ← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  rw [rhoStar_inv]
  have h1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [Real.exp_one_lt_d9]

private lemma sInv_eq_neg_two_log_gShift {u : ℝ} (hu : u ∈ Set.Ioo (-sMax) sMax) :
    sInv u = -2 * Real.log (gShift u) := by
  have hu' : u < sStar := sMax_eq_sStar ▸ hu.2
  rw [sInv_eq_xOfRho hu, xOfRho_apply, chiOfRho_rhoStar_mul_exp hu', Real.log_inv, Real.log_pow]
  push_cast; ring

private lemma monotone_nonneg_of_deriv_on_Iic {F F' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hF0 : F 0 = 0) (hd : ∀ {t : ℝ}, t ≤ b → HasDerivAt F (F' t) t)
    (hpos : ∀ {t : ℝ}, 0 ≤ t → t ≤ b → 0 ≤ F' t)
    (hneg : ∀ {t : ℝ}, t ≤ 0 → F' t ≤ 0) {u : ℝ} (hu : u ≤ b) : 0 ≤ F u := by
  rcases le_total 0 u with hu0 | hu0
  · have hm : MonotoneOn F (Set.Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht ↦ (hd ht.2).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd (interior_subset ht).2).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hd ht'.2).deriv]; exact hpos ht'.1 ht'.2
    simpa [hF0] using hm ⟨le_rfl, hb⟩ ⟨hu0, hu⟩ hu0
  · have ha : AntitoneOn F (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t ht ↦ (hd (ht.trans hb)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd ((interior_subset ht).trans hb)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hd ((interior_subset ht).trans hb)).deriv]; exact hneg (interior_subset ht)
    simpa [hF0] using ha hu0 le_rfl hu0

/-- Two-sided quadratic Taylor estimate $0 \le s^{-1}(u) - \sqrt{2} u \le 4 u^2$ for all
$u \in (-s_{\max}, s_{\max} / 2]$. -/
theorem sInv_sub_sqrt_two_mul_bounds {u : ℝ} (hu : u ∈ Set.Ioc (-sMax) (sMax / 2)) :
    0 ≤ sInv u - Real.sqrt 2 * u ∧ sInv u - Real.sqrt 2 * u ≤ 4 * u ^ 2 := by
  have hu_mem : u ∈ Set.Ioo (-sMax) sMax := ⟨hu.1, by linarith [sMax_pos, hu.2]⟩
  let φ : ℝ → ℝ := fun t ↦ -2 * Real.log (gShift t)
  let φ1 : ℝ → ℝ := fun t ↦ Real.cosh ((sStar - t) / 2) / gShift t
  let φ2 : ℝ → ℝ := fun t ↦ 1 / (2 * gShift t ^ 2)
  have hφ_d : ∀ {t : ℝ}, t < sStar → HasDerivAt φ (φ1 t) t := fun {t} ht ↦
    (((hasDerivAt_gShift t).log (gShift_pos ht).ne').const_mul (-2)).congr_deriv
      (by dsimp [φ1]; ring)
  have hφ1_d : ∀ {t : ℝ}, t < sStar → HasDerivAt φ1 (φ2 t) t := fun {t} ht ↦ by
    refine ((hasDerivAt_cosh_sStar t).div (hasDerivAt_gShift t) (gShift_pos ht).ne').congr_deriv ?_
    dsimp [φ2, gShift]
    have hne : Real.sinh ((sStar - t) / 2) ≠ 0 := (gShift_pos ht).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq ((sStar - t) / 2)
    field_simp [hne]; nlinarith
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [gShift_zero, Real.log_one, mul_zero]
  have hφ1_0 : φ1 0 = Real.sqrt 2 := by
    dsimp [φ1]; rw [gShift_zero, sub_zero, cosh_sStar_div_two, div_one]
  have hφ2_le8 : ∀ {t : ℝ}, t ≤ sStar / 2 → φ2 t ≤ 8 := fun {t} ht ↦ by
    dsimp [φ2]
    have hsinh_ge : 1 / 4 ≤ gShift t := by
      dsimp [gShift]; rw [Real.sinh_eq]
      have := two_mul_le_exp_sub_exp_neg (by linarith [one_lt_sStar] : 0 ≤ (sStar - t) / 2)
      linarith [one_lt_sStar]
    have hsq_ge : (1 / 4 : ℝ) ^ 2 ≤ gShift t ^ 2 := pow_le_pow_left₀ (by norm_num) hsinh_ge 2
    rw [div_le_iff₀ (mul_pos zero_lt_two (lt_of_lt_of_le (by norm_num) hsq_ge))]
    nlinarith
  have hb : 0 ≤ sStar / 2 := by linarith [sStar_pos]
  have hlt : ∀ {t : ℝ}, t ≤ sStar / 2 → t < sStar := fun ht ↦ by linarith [sStar_pos]
  have hφ1_mono : MonotoneOn φ1 (Set.Iic (sStar / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun t ht ↦ (hφ1_d (hlt ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ1_d (hlt (interior_subset ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hφ1_d (hlt (interior_subset ht))).deriv]; dsimp [φ2]; positivity
  have h_upper_d : AntitoneOn (fun t ↦ φ1 t - Real.sqrt 2 - 8 * t) (Set.Iic (sStar / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Iic _)
      (fun t ht ↦ (((hφ1_d (hlt ht)).sub_const _).sub
        ((hasDerivAt_id' t).const_mul 8)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (((hφ1_d (hlt (interior_subset ht))).sub_const _).sub
        ((hasDerivAt_id' t).const_mul 8)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht_le : t ≤ sStar / 2 := interior_subset ht
        have hd : HasDerivAt (fun t ↦ φ1 t - Real.sqrt 2 - 8 * t) (φ2 t - 8) t :=
          (((hφ1_d (hlt ht_le)).sub_const (Real.sqrt 2)).sub
            ((hasDerivAt_id' t).const_mul 8)).congr_deriv (by ring)
        rw [hd.deriv]; linarith [hφ2_le8 ht_le]
  have hu_le : u ≤ sStar / 2 := by rw [← sMax_eq_sStar]; exact hu.2
  rw [sInv_eq_neg_two_log_gShift hu_mem]
  refine ⟨?_, ?_⟩
  · have hlo := monotone_nonneg_of_deriv_on_Iic (F := fun t ↦ φ t - Real.sqrt 2 * t)
      (F' := fun t ↦ φ1 t - Real.sqrt 2) hb (by simp [hφ0])
      (fun {t} ht ↦ ((hφ_d (hlt ht)).sub ((hasDerivAt_id' t).const_mul (Real.sqrt 2))).congr_deriv
        (by ring))
      (fun {t} ht0 htb ↦ by linarith [hφ1_mono hb htb ht0, hφ1_0])
      (fun {t} ht0 ↦ by linarith [hφ1_mono (ht0.trans hb) hb ht0, hφ1_0]) hu_le
    simpa [φ] using hlo
  · have hhi := monotone_nonneg_of_deriv_on_Iic
      (F := fun t ↦ Real.sqrt 2 * t + 4 * t ^ 2 - φ t)
      (F' := fun t ↦ Real.sqrt 2 + 8 * t - φ1 t) hb (by simp [hφ0])
      (fun {t} ht ↦
        ((((hasDerivAt_id' t).const_mul (Real.sqrt 2)).add
          (((hasDerivAt_id' t).pow 2).const_mul 4)).sub (hφ_d (hlt ht))).congr_deriv (by ring))
      (fun {t} ht0 htb ↦ by
        have := h_upper_d hb htb ht0; dsimp at this; linarith [hφ1_0])
      (fun {t} ht0 ↦ by
        have := h_upper_d (ht0.trans hb) hb ht0; dsimp at this; linarith [hφ1_0]) hu_le
    dsimp [φ] at hhi; linarith

/-- Quadratic Taylor remainder bound $|s^{-1}(u) - \sqrt{2} u| \le 4 u^2$ for
$|u| \le s_{\max}/2$. -/
theorem abs_sInv_sub_sqrt_two_mul_le {u : ℝ} (hu : |u| ≤ sMax / 2) :
    |sInv u - Real.sqrt 2 * u| ≤ 4 * u ^ 2 := by
  have hmem : u ∈ Set.Ioc (-sMax) (sMax / 2) :=
    ⟨by linarith [(abs_le.mp hu).1, sMax_pos], (abs_le.mp hu).2⟩
  obtain ⟨hlo, hhi⟩ := sInv_sub_sqrt_two_mul_bounds hmem
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg u], hhi⟩

namespace CrossingCorrelator

section MGFAndApproximation

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Moment generating function $M_\nu(\boldsymbol{c}) = \int e^{\langle \boldsymbol{c},
\boldsymbol{\eta}\rangle} \, d\nu(\boldsymbol{\eta})$ of the rescaled OPE measure at the self-dual
point. -/
noncomputable def mgfRescaled (c : R2) : ℝ :=
  ∫ η : R2, Real.exp ⟪c, η⟫_ℝ ∂(G.rescaledMeasure : Measure R2)

theorem mgfRescaled_def (c : R2) :
    G.mgfRescaled c = ∫ η : R2, Real.exp ⟪c, η⟫_ℝ ∂(G.rescaledMeasure : Measure R2) := by rfl

@[simp] theorem mgfRescaled_zero : G.mgfRescaled 0 = 1 := by
  rw [mgfRescaled_def]; simp

/-- Integrability of $e^{\langle \boldsymbol{c}, \boldsymbol{\eta}\rangle}$ against
`G.rescaledMeasure` for all $c_0, c_1 < \Delta \, s_{\max}$. -/
theorem integrable_exp_inner_rescaledMeasure {c : R2}
    (hc₀ : c 0 < Δ * sMax) (hc₁ : c 1 < Δ * sMax) :
    Integrable (fun η : R2 ↦ Real.exp ⟪c, η⟫_ℝ) (G.rescaledMeasure : Measure R2) := by
  rw [G.toMeasure_rescaledMeasure]
  have hcont : Continuous (fun η : R2 ↦ Real.exp ⟪c, η⟫_ℝ) :=
    Real.continuous_exp.comp (continuous_const.inner continuous_id)
  rw [integrable_map_measure hcont.aestronglyMeasurable
    (continuous_const_smul Δ⁻¹).measurable.aemeasurable]
  have hu0 : c 0 / Δ < sStar := by
    rw [← sMax_eq_sStar, div_lt_iff₀ G.dim_pos]; linarith
  have hu1 : c 1 / Δ < sStar := by
    rw [← sMax_eq_sStar, div_lt_iff₀ G.dim_pos]; linarith
  have hint := G.integrable_shiftedMoment 0 0 (u := vec2 (c 0 / Δ) (c 1 / Δ))
    (by simpa using hu0) (by simpa using hu1)
  refine hint.congr ?_
  filter_upwards with h
  simp only [pow_zero, one_mul, Function.comp_apply, r2_inner_eq, vec2_zero, vec2_one,
    PiLp.smul_apply, smul_eq_mul]
  congr 1; ring

/-- Exact identity $M_\nu(\boldsymbol{c}) = \mathcal{G}(\rho_* e^{c_0 / \Delta},
\rho_* e^{c_1 / \Delta})$ for all $\boldsymbol{c} \in \mathbb{R}^2$. -/
theorem mgfRescaled_eq_evalRho (c : R2) :
    G.mgfRescaled c =
      G.evalRho (rhoStar * Real.exp (c 0 / Δ)) (rhoStar * Real.exp (c 1 / Δ)) := by
  rw [mgfRescaled_def, G.toMeasure_rescaledMeasure]
  have hcont : Continuous (fun η : R2 ↦ Real.exp ⟪c, η⟫_ℝ) :=
    Real.continuous_exp.comp (continuous_const.inner continuous_id)
  have hZ0 : G.evalRho (rhoStar * Real.exp (c 0 / Δ)) (rhoStar * Real.exp (c 1 / Δ)) =
      G.shiftedMomentIntegral 0 0 (vec2 (c 0 / Δ) (c 1 / Δ)) := by
    rw [G.shiftedMomentIntegral_zero_zero, vec2_zero, vec2_one]
  rw [integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hcont.aestronglyMeasurable,
    hZ0, shiftedMomentIntegral_def]
  congr 1 with h
  simp only [pow_zero, one_mul, r2_inner_eq, vec2_zero, vec2_one, PiLp.smul_apply, smul_eq_mul]
  congr 1; ring

/-- Exact identity $M_\nu(\boldsymbol{c}) = \mathcal{G}(s^{-1}(c_0 / \Delta),
s^{-1}(c_1 / \Delta))$ for $c_0 / \Delta, c_1 / \Delta \in (-s_{\max}, s_{\max})$. -/
theorem mgfRescaled_eq_evalX_sInv {c : R2}
    (hc₀ : c 0 / Δ ∈ Set.Ioo (-sMax) sMax) (hc₁ : c 1 / Δ ∈ Set.Ioo (-sMax) sMax) :
    G.mgfRescaled c = G.evalX (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ))) := by
  have hm0 := rhoStar_mul_exp_mem_Ioo (sMax_eq_sStar ▸ hc₀.2)
  have hm1 := rhoStar_mul_exp_mem_Ioo (sMax_eq_sStar ▸ hc₁.2)
  rw [G.mgfRescaled_eq_evalRho, G.evalX_def, vec2_zero, vec2_one, sInv_eq_xOfRho hc₀,
    sInv_eq_xOfRho hc₁, rhoOfX_xOfRho hm0, rhoOfX_xOfRho hm1]

/-- Positivity of `G.mgfRescaled c` when $c_0, c_1 < \Delta \, s_{\max}$. -/
theorem mgfRescaled_pos {c : R2} (hc₀ : c 0 < Δ * sMax) (hc₁ : c 1 < Δ * sMax) :
    0 < G.mgfRescaled c := by
  rw [G.mgfRescaled_eq_evalRho]
  exact G.evalRho_pos
    (rhoStar_mul_exp_mem_Ioo (sMax_eq_sStar ▸ (div_lt_iff₀ G.dim_pos).mpr (by linarith)))
    (rhoStar_mul_exp_mem_Ioo (sMax_eq_sStar ▸ (div_lt_iff₀ G.dim_pos).mpr (by linarith)))

/-- Exact cumulant generating function identity
$\log M_\nu(\boldsymbol{c}) = \Delta \, \lambda(s^{-1}(c_0 / \Delta), s^{-1}(c_1 / \Delta))$ on
$(-\Delta s_{\max}, \Delta s_{\max})^2$. -/
theorem log_mgfRescaled_eq_dynFreeEnergy {c : R2}
    (hc₀ : c 0 / Δ ∈ Set.Ioo (-sMax) sMax) (hc₁ : c 1 / Δ ∈ Set.Ioo (-sMax) sMax) :
    Real.log (G.mgfRescaled c) =
      Δ * G.dynFreeEnergy (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ))) := by
  rw [G.mgfRescaled_eq_evalX_sInv hc₀ hc₁, G.dynFreeEnergy_def, ← mul_assoc,
    mul_inv_cancel₀ G.dim_pos.ne', one_mul]

/-- Uniform upper bound on the rescaled OPE moment generating function: for all
$c_0, c_1 \in [0, \Delta \, s_{\max})$,
$M_\nu(c_0, c_1) \le \exp(\Delta (s^{-1}(c_0 / \Delta) + s^{-1}(c_1 / \Delta)))$. -/
theorem mgfRescaled_le {c₀ c₁ : ℝ}
    (hc₀ : c₀ ∈ Set.Ico 0 (Δ * sMax)) (hc₁ : c₁ ∈ Set.Ico 0 (Δ * sMax)) :
    G.mgfRescaled (vec2 c₀ c₁) ≤
      Real.exp (Δ * (sInv (c₀ / Δ) + sInv (c₁ / Δ))) := by
  have hu0 : c₀ / Δ ∈ Set.Ioo (-sMax) sMax :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr sMax_pos) (div_nonneg hc₀.1 G.dim_pos.le),
      (div_lt_iff₀ G.dim_pos).mpr (by linarith [hc₀.2])⟩
  have hu1 : c₁ / Δ ∈ Set.Ioo (-sMax) sMax :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr sMax_pos) (div_nonneg hc₁.1 G.dim_pos.le),
      (div_lt_iff₀ G.dim_pos).mpr (by linarith [hc₁.2])⟩
  have hs0_nn : 0 ≤ sInv (c₀ / Δ) := by
    rw [← sMap_nonneg_iff, sMap_sInv hu0]; exact div_nonneg hc₀.1 G.dim_pos.le
  have hs1_nn : 0 ≤ sInv (c₁ / Δ) := by
    rw [← sMap_nonneg_iff, sMap_sInv hu1]; exact div_nonneg hc₁.1 G.dim_pos.le
  rw [G.mgfRescaled_eq_evalX_sInv (by simpa using hu0) (by simpa using hu1),
    vec2_zero, vec2_one]
  refine (G.evalX_le_exp_max _).trans ?_
  rw [vec2_zero, vec2_one, max_eq_right hs0_nn, max_eq_right hs1_nn]

/-- Non-asymptotic quadratic expansion bound on the rescaled MGF: for $c_0, c_1 \ge 0$ with
$c_0, c_1 \le \Delta \, s_{\max} / 2$,
$M_\nu(c_0, c_1) \le \exp(\sqrt{2}(c_0 + c_1) + 4(c_0^2 + c_1^2) / \Delta)$. -/
theorem mgfRescaled_le_exp_quadratic {c₀ c₁ : ℝ}
    (hc₀ : c₀ ∈ Set.Icc 0 (Δ * sMax / 2)) (hc₁ : c₁ ∈ Set.Icc 0 (Δ * sMax / 2)) :
    G.mgfRescaled (vec2 c₀ c₁) ≤
      Real.exp (Real.sqrt 2 * (c₀ + c₁) + 4 * (c₀ ^ 2 + c₁ ^ 2) / Δ) := by
  have hc₀' : c₀ ∈ Set.Ico 0 (Δ * sMax) :=
    ⟨hc₀.1, by linarith [hc₀.2, mul_pos G.dim_pos sMax_pos]⟩
  have hc₁' : c₁ ∈ Set.Ico 0 (Δ * sMax) :=
    ⟨hc₁.1, by linarith [hc₁.2, mul_pos G.dim_pos sMax_pos]⟩
  refine (G.mgfRescaled_le hc₀' hc₁').trans (Real.exp_le_exp.mpr ?_)
  have hb0 := (sInv_sub_sqrt_two_mul_bounds (u := c₀ / Δ)
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr sMax_pos) (div_nonneg hc₀.1 G.dim_pos.le),
      (div_le_iff₀ G.dim_pos).mpr (by linarith [hc₀.2])⟩).2
  have hb1 := (sInv_sub_sqrt_two_mul_bounds (u := c₁ / Δ)
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr sMax_pos) (div_nonneg hc₁.1 G.dim_pos.le),
      (div_le_iff₀ G.dim_pos).mpr (by linarith [hc₁.2])⟩).2
  have hsum : sInv (c₀ / Δ) + sInv (c₁ / Δ) ≤
      Real.sqrt 2 * ((c₀ + c₁) / Δ) + 4 * ((c₀ / Δ) ^ 2 + (c₁ / Δ) ^ 2) := by
    rw [add_div]; linarith
  calc Δ * (sInv (c₀ / Δ) + sInv (c₁ / Δ))
      ≤ Δ * (Real.sqrt 2 * ((c₀ + c₁) / Δ) + 4 * ((c₀ / Δ) ^ 2 + (c₁ / Δ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum G.dim_pos.le
    _ = Real.sqrt 2 * (c₀ + c₁) + 4 * (c₀ ^ 2 + c₁ ^ 2) / Δ := by
        field_simp [G.dim_pos.ne']

/-- Uniform non-asymptotic coherent-state approximation for the $\alpha$-local free energy density:
whenever $\max(|x_0|, |x_1|) / (\sqrt{2} \Delta^\alpha) \le s_{\max} / 2$,
$|\lambda(\alpha; \boldsymbol{x}) - \Delta^{-(1-\alpha)} \log M_\nu(\Delta^{1-\alpha}
\boldsymbol{x} / \sqrt{2})| \le 2 \|\boldsymbol{x}\|^2 \Delta^{-\alpha}$. -/
theorem abs_alphaLocalFreeEnergy_sub_log_mgfRescaled_le (α : ℝ) (x : R2)
    (hx : max |x 0| |x 1| / (Real.sqrt 2 * Δ ^ α) ≤ sMax / 2) :
    |G.alphaLocalFreeEnergy α x -
        (Δ ^ (1 - α))⁻¹ * Real.log (G.mgfRescaled ((Δ ^ (1 - α) / Real.sqrt 2) • x))| ≤
      2 * ‖x‖ ^ 2 * Δ ^ (-α) := by
  set c := (Δ ^ (1 - α) / Real.sqrt 2) • x
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  have hc_div (i : Fin 2) : c i / Δ = x i / (Real.sqrt 2 * Δ ^ α) := by
    simp only [c, PiLp.smul_apply, smul_eq_mul]
    have hpow : Δ ^ (1 - α) * Δ ^ α = Δ := by
      rw [← Real.rpow_add G.dim_pos, sub_add_cancel, Real.rpow_one]
    field_simp [G.dim_pos.ne', h2pos.ne', hΔα_pos.ne']
    rw [mul_assoc (Δ ^ (1 - α)), mul_comm (x i) (Δ ^ α), ← mul_assoc (Δ ^ (1 - α)), hpow]
    ring
  have habs_le (i : Fin 2) : |c i / Δ| ≤ sMax / 2 := by
    rw [hc_div i, abs_div, abs_of_pos (mul_pos h2pos hΔα_pos)]
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hx
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmem (i : Fin 2) : c i / Δ ∈ Set.Ioo (-sMax) sMax :=
    ⟨by linarith [(abs_le.mp (habs_le i)).1, sMax_pos],
      by linarith [(abs_le.mp (habs_le i)).2, sMax_pos]⟩
  rw [G.alphaLocalFreeEnergy_eq_rescale, G.log_mgfRescaled_eq_dynFreeEnergy (hmem 0) (hmem 1)]
  have hscale : (Δ ^ (1 - α))⁻¹ *
        (Δ * G.dynFreeEnergy (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ)))) =
      Δ ^ α * G.dynFreeEnergy (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ))) := by
    rw [← mul_assoc]; congr 1
    have hpow : Δ ^ (1 - α) * Δ ^ α = Δ := by
      rw [← Real.rpow_add G.dim_pos, sub_add_cancel, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos G.dim_pos (1 - α)).ne']; linarith
  rw [hscale, ← mul_sub, abs_mul, abs_of_pos hΔα_pos]
  have hlip := G.abs_dynFreeEnergy_sub_le_l1 ((Δ ^ α)⁻¹ • x)
    (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ)))
  simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one] at hlip
  have hcoord (i : Fin 2) :
      |(Δ ^ α)⁻¹ * x i - sInv (c i / Δ)| ≤ 2 * x i ^ 2 / (Δ ^ α) ^ 2 := by
    have h1 := abs_sInv_sub_sqrt_two_mul_le (habs_le i)
    have h2 : (Δ ^ α)⁻¹ * x i = Real.sqrt 2 * (c i / Δ) := by
      rw [hc_div i]; field_simp [h2pos.ne', hΔα_pos.ne']
    rw [h2, abs_sub_comm]
    refine h1.trans_eq ?_
    rw [hc_div i, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hΔα_pos.ne']; ring
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [r2_norm_eq, Real.sq_sqrt (by positivity)]
  calc Δ ^ α * |G.dynFreeEnergy ((Δ ^ α)⁻¹ • x) -
          G.dynFreeEnergy (vec2 (sInv (c 0 / Δ)) (sInv (c 1 / Δ)))|
      ≤ Δ ^ α * (|(Δ ^ α)⁻¹ * x 0 - sInv (c 0 / Δ)| +
          |(Δ ^ α)⁻¹ * x 1 - sInv (c 1 / Δ)|) :=
        mul_le_mul_of_nonneg_left hlip hΔα_pos.le
    _ ≤ Δ ^ α * (2 * x 0 ^ 2 / (Δ ^ α) ^ 2 + 2 * x 1 ^ 2 / (Δ ^ α) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcoord 0) (hcoord 1)) hΔα_pos.le
    _ = 2 * ‖x‖ ^ 2 * Δ ^ (-α) := by
        rw [hnorm_sq, Real.rpow_neg G.dim_pos.le]
        field_simp [hΔα_pos.ne']

end MGFAndApproximation

end CrossingCorrelator

/-- Along any heavying sequence and fixed $c_0, c_1 \ge 0$, $M_{\nu_n}(c_0, c_1) \le
\exp(\sqrt{2}(c_0 + c_1) + r_n)$ eventually with $r_n = O(1 / \Delta_n)$. -/
theorem HeavyingSequence.mgfRescaled_asymptotic_le (H : HeavyingSequence) {c₀ c₁ : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    ∃ r : ℕ → ℝ, r =O[atTop] (fun n ↦ 1 / H.dim n) ∧
      ∀ᶠ n in atTop,
        (H.corr n).mgfRescaled (vec2 c₀ c₁) ≤
          Real.exp (Real.sqrt 2 * (c₀ + c₁) + r n) := by
  refine ⟨fun n ↦ 4 * (c₀ ^ 2 + c₁ ^ 2) / H.dim n, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c₀ ^ 2 + c₁ ^ 2), Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (H.dim_pos n).le),
      Real.norm_of_nonneg (div_nonneg zero_le_one (H.dim_pos n).le), mul_one_div]
  · filter_upwards [H.dim_tendsto.eventually_ge_atTop (2 * max c₀ c₁ / sMax)] with n hn
    have hc₀_ub : c₀ ≤ H.dim n * sMax / 2 := by
      have := (div_le_iff₀ sMax_pos).mp hn
      linarith [le_max_left c₀ c₁]
    have hc₁_ub : c₁ ≤ H.dim n * sMax / 2 := by
      have := (div_le_iff₀ sMax_pos).mp hn
      linarith [le_max_right c₀ c₁]
    exact (H.corr n).mgfRescaled_le_exp_quadratic ⟨hc₀, hc₀_ub⟩ ⟨hc₁, hc₁_ub⟩

/-- Coherent-state local free energy approximation along any heavying sequence: for all $\alpha > 0$
and $\boldsymbol{x} \in \mathbb{R}^2$,
$\lambda_n(\alpha; \boldsymbol{x}) - \Delta_n^{-(1-\alpha)} \log M_{\nu_n}(\Delta_n^{1-\alpha}
\boldsymbol{x} / \sqrt{2}) = O(\Delta_n^{-\alpha})$. -/
theorem HeavyingSequence.coherentState_approx_isBigO (H : HeavyingSequence) {α : ℝ} (hα : 0 < α)
    (x : R2) :
    (fun n ↦ (H.corr n).alphaLocalFreeEnergy α x -
      ((H.dim n) ^ (1 - α))⁻¹ *
        Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x))) =O[atTop]
      (fun n ↦ (H.dim n) ^ (-α)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * ‖x‖ ^ 2, ?_⟩
  have htend : Filter.Tendsto (fun n ↦ H.dim n ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp H.dim_tendsto
  filter_upwards [htend.eventually_ge_atTop
    (2 * max |x 0| |x 1| / (Real.sqrt 2 * sMax))] with n hn
  have hx : max |x 0| |x 1| / (Real.sqrt 2 * (H.dim n) ^ α) ≤ sMax / 2 := by
    have hpos1 : 0 < Real.sqrt 2 * sMax := mul_pos (by positivity) sMax_pos
    have hpos2 : 0 < Real.sqrt 2 * (H.dim n) ^ α :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (H.dim_pos n) α)
    rw [div_le_iff₀ hpos2]; rw [div_le_iff₀ hpos1] at hn; linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (H.dim_pos n).le _)]
  exact (H.corr n).abs_alphaLocalFreeEnergy_sub_log_mgfRescaled_le α x hx

end Papers.arxiv_2603_28853
