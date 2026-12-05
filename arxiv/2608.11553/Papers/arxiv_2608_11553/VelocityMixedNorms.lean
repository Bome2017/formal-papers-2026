module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.VelocityRates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three-Regime $L^m(D)$ Velocity Rates, Mixed-Norm Ranges, and Terminal Profile

Uniform $L^2(D)$ bound `\eqref{eq:L2-uniform}`, three-regime $L^m(D)$ velocity rates
`\eqref{eq:velocity-Lm-rate}`, exact mixed-norm ranges
`\eqref{eq:velocity-mixed-iff}`--`\eqref{eq:velocity-space-endpoint}`, and strong $L^m(D)$
convergence to the singular terminal profile $v_T = \beta(r - r^{\alpha-1}) e_\theta$ for
$\alpha > 1 - 2/m$.

## Main declarations

* `velocity_eLpNorm_subcritical_rate`, `velocity_eLpNorm_two_uniform`,
  `velocity_eLpNorm_critical_rate`, `velocity_eLpNorm_supercritical_rate`,
  `velocity_eLpNorm_rate`: three-regime $L^m(D)$ rates `\eqref{eq:velocity-Lm-rate}` and
  uniform $L^2(D)$ bound `\eqref{eq:L2-uniform}`.
* `velocity_memMixedLp_iff`, `velocity_memMixedLp_top_left_iff`,
  `velocity_memMixedLp_top_right_iff`: exact mixed-norm ranges
  `\eqref{eq:velocity-mixed-iff}`--`\eqref{eq:velocity-space-endpoint}`.
* `terminalSwirlAmp`, `terminalSwirlVel`, `terminalSwirlVel_memLp_iff`,
  `tendsto_eLpNorm_sub_terminalSwirlVel`: terminal trace $v_T$ and strong $L^m(D)$ convergence.

## Source correspondence (`main.tex`)

* Section 4, Lemma `\label{lem:velocity-rates}` (`\eqref{eq:L2-uniform}`):
  `velocity_eLpNorm_two_uniform`.
* Section 4, Lemma `\label{lem:velocity-mixed}`
  (`\eqref{eq:velocity-Lm-rate}`--`\eqref{eq:velocity-space-endpoint}`):
  `velocity_eLpNorm_rate`, `velocity_memMixedLp_iff`, `velocity_memMixedLp_top_left_iff`,
  `velocity_memMixedLp_top_right_iff`, `terminalSwirlVel_memLp_iff`,
  `tendsto_eLpNorm_sub_terminalSwirlVel`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open Filter IncompressibleNavierStokes MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### 3. Lemma 4.3: Three-regime $L^m(D)$ rates, uniform $L^2(D)$, and mixed-norm ranges -/

private lemma aestronglyMeasurable_swirlAmp_Ioo (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    AEStronglyMeasurable (fun r ↦ swirlAmp P α r t) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (continuousOn_swirlAmp_Ioo P α ht).aestronglyMeasurable measurableSet_Ioo

private lemma rpow_two_sub_le_half {α r : ℝ} (hα1 : α < 1) (hr_pos : 0 < r)
    (hr_le : r ≤ min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))) :
    r ^ (2 - α) ≤ 1 / 2 := by
  have hr₀_pos : 0 < min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ (1 / (2 - α))) :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  calc r ^ (2 - α) ≤ (min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ (1 / (2 - α)))) ^ (2 - α) :=
        Real.rpow_le_rpow hr_pos.le hr_le (by linarith)
    _ ≤ ((1 / 2 : ℝ) ^ (1 / (2 - α))) ^ (2 - α) :=
        Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by linarith)
    _ = 1 / 2 := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]

/-- Subcritical spatial $L^m(D)$ bound in `\eqref{eq:velocity-Lm-rate}` when $m(1 - \alpha) < 2$:
$\|v(t)\|_{L^m(D)}$ is uniformly bounded on $[0, T)$ and bounded below near $t \uparrow T$. -/
theorem velocity_eLpNorm_subcritical_rate (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hsub : m * (1 - α) < 2) :
    ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < P.T ∧ 0 ≤ tₘ ∧
      (∀ t ∈ Ico 0 P.T,
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤ C) ∧
      (∀ t ∈ Ioo tₘ P.T,
        c ≤ (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le_rpow_add_self P hα0
  have hC₀m_pos : 0 < C₀ ^ m := Real.rpow_pos_of_pos hC₀_pos m
  have hbetam_pos : 0 < (P.beta / 2) ^ m := Real.rpow_pos_of_pos (half_pos P.beta_pos) m
  have h2m1_pos : 0 < (2 : ℝ) ^ (m - 1) := Real.rpow_pos_of_pos zero_lt_two (m - 1)
  let p : ℝ := 1 - m * (1 - α)
  have hp_gt : -1 < p := by dsimp [p]; linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  let K : ℝ := 2 * Real.pi * (C₀ ^ m * 2 ^ (m - 1) * (1 / (p + 1) + 1 / (m + 2)))
  have hK_pos : 0 < K := by positivity [Real.pi_pos, hC₀m_pos, h2m1_pos, hp1_pos, hm2_pos]
  let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let δ : ℝ := r₀ ^ 2 / (8 * P.b ^ 2)
  have hδ_pos : 0 < δ := by positivity [P.b_pos]
  let tₘ : ℝ := max 0 (P.T - δ)
  have htₘ_lt : tₘ < P.T := max_lt P.T_pos (by linarith)
  let κ : ℝ := 2 * Real.pi * (P.beta / 2) ^ m *
    ((r₀ ^ (p + 1) - (r₀ / 2) ^ (p + 1)) / (p + 1))
  have hκ_pos : 0 < κ := by
    have hpow_lt : (r₀ / 2) ^ (p + 1) < r₀ ^ (p + 1) :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
    positivity [Real.pi_pos, hbetam_pos, hp1_pos,
      show 0 < r₀ ^ (p + 1) - (r₀ / 2) ^ (p + 1) by linarith]
  refine ⟨κ ^ (1 / m), K ^ (1 / m), tₘ,
    Real.rpow_pos_of_pos hκ_pos _, Real.rpow_pos_of_pos hK_pos _,
    htₘ_lt, le_max_left _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hW_aes := aestronglyMeasurable_swirlAmp_Ioo P α ht.2
    have hint_W := integrableOn_radial_swirlAmp_rpow P α m ht.2 hm
    have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hW_aes hm hint_W
    have hint_dom : IntegrableOn (fun r : ℝ ↦ C₀ ^ m * 2 ^ (m - 1) * (r ^ p + r ^ (m + 1)))
        (Ioo 0 1) volume :=
      (((intervalIntegral.intervalIntegrable_rpow' hp_gt).add
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < m + 1))).const_mul _)
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    have hdom : ∀ r ∈ Ioo (0 : ℝ) 1,
        r * |swirlAmp P α r t| ^ m ≤ C₀ ^ m * 2 ^ (m - 1) * (r ^ p + r ^ (m + 1)) := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have hpow1 := Real.rpow_le_rpow (abs_nonneg _) (hC₀ r hr_pos t ht.2) hm_pos.le
      rw [Real.mul_rpow hC₀_pos.le (by positivity [Real.rpow_nonneg hr_pos.le (α - 1)])] at hpow1
      have hconv := add_rpow_le_two_rpow_mul (Real.rpow_nonneg hr_pos.le (α - 1)) hr_pos.le hm
      have hpow : |swirlAmp P α r t| ^ m ≤ C₀ ^ m * (2 ^ (m - 1) * ((r ^ (α - 1)) ^ m + r ^ m)) :=
        hpow1.trans (mul_le_mul_of_nonneg_left hconv hC₀m_pos.le)
      calc r * |swirlAmp P α r t| ^ m
          ≤ r * (C₀ ^ m * (2 ^ (m - 1) * ((r ^ (α - 1)) ^ m + r ^ m))) := by gcongr
        _ = C₀ ^ m * 2 ^ (m - 1) * (r * r ^ ((α - 1) * m) + r * r ^ m) := by
            rw [← Real.rpow_mul hr_pos.le]; ring
        _ = C₀ ^ m * 2 ^ (m - 1) * (r ^ p + r ^ (m + 1)) := by
            rw [mul_comm r, ← Real.rpow_add_one hr_pos.ne', mul_comm r,
              ← Real.rpow_add_one hr_pos.ne']
            dsimp [p]; congr 3; ring
    have heval : ∫ r in Ioo (0 : ℝ) 1, C₀ ^ m * 2 ^ (m - 1) * (r ^ p + r ^ (m + 1)) =
        C₀ ^ m * 2 ^ (m - 1) * (1 / (p + 1) + 1 / (m + 2)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_rpow' hp_gt)
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < m + 1)),
        integral_rpow (Or.inl hp_gt), integral_rpow (Or.inl (by linarith : -1 < m + 1)),
        Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.one_rpow, Real.one_rpow]
      ring
    have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
    have hpow_le :
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m ≤
          K := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      calc 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m
          ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1,
              C₀ ^ m * 2 ^ (m - 1) * (r ^ p + r ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_W hint_dom measurableSet_Ioo hdom)
              (by positivity [Real.pi_pos])
        _ = K := by rw [heval]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hpow_le
      (one_div_nonneg.mpr hm_pos.le)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
  · have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
    have hs_lt_δ : P.T - t < δ := by
      have hge : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      linarith
    have ha₀_le : P.b * P.rescaleR t ≤ r₀ / 2 := by
      have hsq : (P.b * P.rescaleR t) ^ 2 ≤ (r₀ / 2) ^ 2 := by
        dsimp [δ] at hs_lt_δ
        rw [mul_pow, P.rescaleR_sq ht.2.le]
        have hmul : P.b ^ 2 * (2 * (P.T - t)) ≤ P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt_δ.le zero_le_two) (sq_nonneg _)
        have hsimpl : P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) = (r₀ / 2) ^ 2 := by
          field_simp [P.b_pos.ne']; norm_num
        linarith
      nlinarith [mul_pos P.b_pos (P.rescaleR_pos ht.2)]
    have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hW_aes := aestronglyMeasurable_swirlAmp_Ioo P α ht.2
    have hint_W := integrableOn_radial_swirlAmp_rpow P α m ht.2 hm
    have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hW_aes hm hint_W
    have hdom : ∀ r ∈ Ioo (r₀ / 2) r₀,
        (P.beta / 2) ^ m * r ^ p ≤ r * |swirlAmp P α r t| ^ m := by
      intro r hr
      have hr_pos : 0 < r := lt_trans (by positivity) hr.1
      have hr_sub_le := rpow_two_sub_le_half hα1 hr_pos hr.2.le
      have hW_ge : (P.beta / 2) * r ^ (α - 1) ≤ |swirlAmp P α r t| :=
        abs_swirlAmp_outer_ge hr_pos ht.2 (ha₀_le.trans hr.1.le) hr_sub_le
      have hpow := Real.rpow_le_rpow (by positivity [P.beta_pos]) hW_ge hm_pos.le
      rw [Real.mul_rpow (by positivity [P.beta_pos]) (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_mul hr_pos.le] at hpow
      calc (P.beta / 2) ^ m * r ^ p
          = (P.beta / 2) ^ m * (r ^ ((α - 1) * m) * r) := by
              rw [← Real.rpow_add_one hr_pos.ne']
              dsimp [p]; congr 2; ring
        _ = r * ((P.beta / 2) ^ m * r ^ ((α - 1) * m)) := by ring
        _ ≤ r * |swirlAmp P α r t| ^ m := mul_le_mul_of_nonneg_left hpow hr_pos.le
    have hr₀_half_pos : (0 : ℝ) < r₀ / 2 := half_pos hr₀_pos
    have hsub_Ioo : Ioo (r₀ / 2) r₀ ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo hr₀_half_pos.le hr₀_lt_one.le
    have hint_sub : IntegrableOn (fun r : ℝ ↦ (P.beta / 2) ^ m * r ^ p) (Ioo (r₀ / 2) r₀) volume :=
      ((intervalIntegral.intervalIntegrable_rpow
        (Or.inr (notMem_uIcc_of_lt hr₀_half_pos hr₀_pos))).const_mul _)
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : r₀ / 2 ≤ r₀)).mp
        |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    have hle1 : ∫ r in Ioo (r₀ / 2) r₀, (P.beta / 2) ^ m * r ^ p ≤
        ∫ r in Ioo (r₀ / 2) r₀, r * |swirlAmp P α r t| ^ m :=
      setIntegral_mono_on hint_sub (hint_W.mono_set hsub_Ioo) measurableSet_Ioo hdom
    have hle2 : ∫ r in Ioo (r₀ / 2) r₀, r * |swirlAmp P α r t| ^ m ≤
        ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
      setIntegral_mono_set hint_W
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦
          mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))
        (Eventually.of_forall hsub_Ioo)
    have heval : ∫ r in Ioo (r₀ / 2) r₀, (P.beta / 2) ^ m * r ^ p =
        (P.beta / 2) ^ m * ((r₀ ^ (p + 1) - (r₀ / 2) ^ (p + 1)) / (p + 1)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : r₀ / 2 ≤ r₀),
        integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hr₀_half_pos hr₀_pos⟩)]
    have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
    have hpow_ge : κ ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      calc κ = 2 * Real.pi * ∫ r in Ioo (r₀ / 2) r₀, (P.beta / 2) ^ m * r ^ p := by
            rw [heval]; dsimp [κ]; ring
        _ ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity [Real.pi_pos])
    have h1 := Real.rpow_le_rpow hκ_pos.le hpow_ge (one_div_nonneg.mpr hm_pos.le)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1

/-- Uniform spatial $L^2(D)$ bound `\eqref{eq:L2-uniform}` for $0 < \alpha < 1$. -/
theorem velocity_eLpNorm_two_uniform (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t ∈ Ico 0 P.T,
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal 2) cylDomainMeas).toReal ≤ C := by
  obtain ⟨_, C, _, _, hC, _, _, hup, _⟩ :=
    velocity_eLpNorm_subcritical_rate P hα0 hα1 (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  exact ⟨C, hC, hup⟩

/-- Critical spatial $L^m(D)$ rate in `\eqref{eq:velocity-Lm-rate}` when $m(1 - \alpha) = 2$:
$c |\log(T - t)|^{1/m} \le \|v(t)\|_{L^m(D)} \le C |\log(T - t)|^{1/m}$ near $t \uparrow T$. -/
theorem velocity_eLpNorm_critical_rate (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hcrit : m * (1 - α) = 2) :
    ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < P.T ∧ 0 ≤ tₘ ∧ ∀ t ∈ Ioo tₘ P.T,
      c * |Real.log (P.T - t)| ^ (1 / m) ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
        C * |Real.log (P.T - t)| ^ (1 / m) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le P hα0
  have hC₀m_pos : 0 < C₀ ^ m := Real.rpow_pos_of_pos hC₀_pos m
  have hbetam_pos : 0 < (P.beta / 2) ^ m := Real.rpow_pos_of_pos (half_pos P.beta_pos) m
  have hbeta_m_pos : 0 < P.beta ^ m := Real.rpow_pos_of_pos P.beta_pos m
  have h2m1_pos : 0 < (2 : ℝ) ^ (m - 1) := Real.rpow_pos_of_pos zero_lt_two (m - 1)
  let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let δ₀ : ℝ := min (1 / 4) (r₀ ^ 4 / (4 * P.b ^ 4))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity [P.b_pos])
  let tₘ : ℝ := max 0 (P.T - δ₀)
  have htₘ_lt : tₘ < P.T := max_lt P.T_pos (by linarith)
  let K : ℝ := 2 * Real.pi * 2 ^ (m - 1) *
    (C₀ ^ m * (1 / (2 * m) + 1 / 2) + P.beta ^ m / (m + 2))
  have hK_pos : 0 < K := by positivity [Real.pi_pos, hC₀m_pos, hbeta_m_pos, h2m1_pos]
  let κ : ℝ := 2 * Real.pi * ((P.beta / 2) ^ m / 4)
  have hκ_pos : 0 < κ := by positivity [Real.pi_pos, hbetam_pos]
  refine ⟨κ ^ (1 / m), K ^ (1 / m), tₘ,
    Real.rpow_pos_of_pos hκ_pos _, Real.rpow_pos_of_pos hK_pos _,
    htₘ_lt, le_max_left _ _, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_lt_δ₀ : P.T - t < δ₀ := by
    have hge : P.T - δ₀ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    linarith
  have hs_lt_quarter : P.T - t < 1 / 4 := hs_lt_δ₀.trans_le (min_le_left _ _)
  have hlog_ge_one : 1 ≤ |Real.log (P.T - t)| := by
    have hlog_neg : Real.log (P.T - t) < 0 := Real.log_neg hs_pos (by linarith)
    rw [abs_of_neg hlog_neg]
    have hlog_le : Real.log (P.T - t) ≤ Real.log (1 / 4) :=
      Real.log_le_log hs_pos hs_lt_quarter.le
    have h4 : (1 : ℝ) ≤ -Real.log (1 / 4) := by
      rw [one_div, Real.log_inv, neg_neg]
      have hhalf : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
        have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((1 : ℝ) / 2)).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h2
        linarith
      have hexp1_le : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp1_le
    linarith
  have hW_aes := aestronglyMeasurable_swirlAmp_Ioo P α ht.2
  have hint_W := integrableOn_radial_swirlAmp_rpow P α m ht.2 hm
  have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hW_aes hm hint_W
  have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
  refine ⟨?_, ?_⟩
  · -- Lower bound
    let a₀ : ℝ := P.b * P.rescaleR t
    have ha₀_pos : 0 < a₀ := mul_pos P.b_pos (P.rescaleR_pos ht.2)
    have ha₀_le_r₀_s_quarter : a₀ ≤ r₀ * (P.T - t) ^ ((1 : ℝ) / 4) := by
      have hs_le_r4 : P.T - t ≤ r₀ ^ 4 / (4 * P.b ^ 4) :=
        hs_lt_δ₀.le.trans (min_le_right _ _)
      have hpow4 : a₀ ^ 4 ≤ (r₀ * (P.T - t) ^ ((1 : ℝ) / 4)) ^ 4 := by
        have h1 : a₀ ^ 4 = (4 * P.b ^ 4 * (P.T - t)) * (P.T - t) := by
          have ha2 : a₀ ^ 2 = P.b ^ 2 * (2 * (P.T - t)) := by
            dsimp [a₀]; rw [mul_pow, P.rescaleR_sq ht.2.le]
          calc a₀ ^ 4 = (a₀ ^ 2) ^ 2 := by ring
            _ = (P.b ^ 2 * (2 * (P.T - t))) ^ 2 := by rw [ha2]
            _ = (4 * P.b ^ 4 * (P.T - t)) * (P.T - t) := by ring
        have hmul : 4 * P.b ^ 4 * (P.T - t) ≤ r₀ ^ 4 := by
          have h4b : (0 : ℝ) ≤ 4 * P.b ^ 4 := by positivity [P.b_pos]
          have h := mul_le_mul_of_nonneg_left hs_le_r4 h4b
          have hsimpl : 4 * P.b ^ 4 * (r₀ ^ 4 / (4 * P.b ^ 4)) = r₀ ^ 4 := by
            field_simp [P.b_pos.ne']
          linarith
        have h2 : (r₀ * (P.T - t) ^ ((1 : ℝ) / 4)) ^ 4 = r₀ ^ 4 * (P.T - t) := by
          rw [mul_pow, ← Real.rpow_natCast ((P.T - t) ^ ((1 : ℝ) / 4)) 4,
            ← Real.rpow_mul hs_pos.le]
          norm_num
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_right hmul hs_pos.le
      calc a₀ = (a₀ ^ 4) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast a₀ 4, ← Real.rpow_mul ha₀_pos.le]
            norm_num
        _ ≤ ((r₀ * (P.T - t) ^ ((1 : ℝ) / 4)) ^ 4) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
        _ = r₀ * (P.T - t) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast (r₀ * (P.T - t) ^ ((1 : ℝ) / 4)) 4,
              ← Real.rpow_mul (by positivity [hr₀_pos, hs_pos])]
            norm_num
    have ha₀_lt_r₀ : a₀ < r₀ := by
      have hs4_lt : (P.T - t) ^ ((1 : ℝ) / 4) < 1 :=
        Real.rpow_lt_one hs_pos.le (by linarith) (by norm_num)
      nlinarith
    have hsub : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r⁻¹ ≤
        ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m := by
      have hdom : ∀ r ∈ Ioo a₀ r₀, (P.beta / 2) ^ m * r⁻¹ ≤ r * |swirlAmp P α r t| ^ m := by
        intro r hr
        have hr_pos : 0 < r := lt_trans ha₀_pos hr.1
        have hr_sub_le := rpow_two_sub_le_half hα1 hr_pos hr.2.le
        have hW_ge : (P.beta / 2) * r ^ (α - 1) ≤ |swirlAmp P α r t| :=
          abs_swirlAmp_outer_ge hr_pos ht.2 hr.1.le hr_sub_le
        have hpow := Real.rpow_le_rpow (by positivity [P.beta_pos]) hW_ge hm_pos.le
        rw [Real.mul_rpow (by positivity [P.beta_pos]) (Real.rpow_nonneg hr_pos.le _),
          ← Real.rpow_mul hr_pos.le] at hpow
        have hexp_inv : r * r ^ ((α - 1) * m) = r⁻¹ := by
          rw [mul_comm r, ← Real.rpow_add_one hr_pos.ne', ← Real.rpow_neg_one]
          congr 1; linarith
        calc (P.beta / 2) ^ m * r⁻¹
            = r * ((P.beta / 2) ^ m * r ^ ((α - 1) * m)) := by
                rw [← mul_assoc, mul_comm r, mul_assoc, hexp_inv]
          _ ≤ r * |swirlAmp P α r t| ^ m := mul_le_mul_of_nonneg_left hpow hr_pos.le
      have hint_sub : IntegrableOn (fun r : ℝ ↦ (P.beta / 2) ^ m * r⁻¹) (Ioo a₀ r₀) volume :=
        ((continuousOn_const.mul (continuousOn_id.inv₀ fun r hr ↦
          ne_of_gt (lt_of_lt_of_le ha₀_pos (mem_Icc.mp hr).1))).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hle1 : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r⁻¹ ≤
          ∫ r in Ioo a₀ r₀, r * |swirlAmp P α r t| ^ m :=
        setIntegral_mono_on hint_sub
          (hint_W.mono_set (Ioo_subset_Ioo ha₀_pos.le hr₀_lt_one.le)) measurableSet_Ioo hdom
      have hle2 : ∫ r in Ioo a₀ r₀, r * |swirlAmp P α r t| ^ m ≤
          ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
        setIntegral_mono_set hint_W
          (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦
            mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))
          (Eventually.of_forall (Ioo_subset_Ioo ha₀_pos.le hr₀_lt_one.le))
      exact hle1.trans hle2
    have heval : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r⁻¹ =
        (P.beta / 2) ^ m * Real.log (r₀ / a₀) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ha₀_lt_r₀.le,
        integral_inv_of_pos ha₀_pos hr₀_pos]
    have hlog_ge : (1 / 4 : ℝ) * |Real.log (P.T - t)| ≤ Real.log (r₀ / a₀) := by
      have hquot_ge : (P.T - t) ^ (-(1 : ℝ) / 4) ≤ r₀ / a₀ := by
        calc (P.T - t) ^ (-(1 : ℝ) / 4)
            = ((P.T - t) ^ ((1 : ℝ) / 4))⁻¹ := by
              rw [← Real.rpow_neg hs_pos.le]
              congr 1; ring
          _ = r₀ / (r₀ * (P.T - t) ^ ((1 : ℝ) / 4)) := by
              field_simp [hr₀_pos.ne']
          _ ≤ r₀ / a₀ :=
              div_le_div_of_nonneg_left hr₀_pos.le ha₀_pos ha₀_le_r₀_s_quarter
      have hlog_neg : Real.log (P.T - t) < 0 := Real.log_neg hs_pos (by linarith)
      rw [abs_of_neg hlog_neg]
      calc (1 / 4 : ℝ) * (-Real.log (P.T - t))
          = Real.log ((P.T - t) ^ (-(1 : ℝ) / 4)) := by
            rw [Real.log_rpow hs_pos]; ring
        _ ≤ Real.log (r₀ / a₀) :=
            Real.log_le_log (Real.rpow_pos_of_pos hs_pos _) hquot_ge
    have hpow_ge : κ * |Real.log (P.T - t)| ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      calc κ * |Real.log (P.T - t)|
          = 2 * Real.pi * ((P.beta / 2) ^ m * ((1 / 4 : ℝ) * |Real.log (P.T - t)|)) := by
            dsimp [κ]; ring
        _ ≤ 2 * Real.pi * ((P.beta / 2) ^ m * Real.log (r₀ / a₀)) := by gcongr
        _ = 2 * Real.pi * ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r⁻¹ := by rw [heval]
        _ ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
            mul_le_mul_of_nonneg_left hsub (by positivity [Real.pi_pos])
    have h1 := Real.rpow_le_rpow (by positivity [hκ_pos]) hpow_ge (one_div_nonneg.mpr hm_pos.le)
    rw [Real.mul_rpow hκ_pos.le (abs_nonneg _),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    exact h1
  · -- Upper bound
    let δ : ℝ := Real.sqrt (P.T - t)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hs_pos
    have hδ_lt_one : δ < 1 := by
      have h1 : Real.sqrt (P.T - t) < Real.sqrt 1 := Real.sqrt_lt_sqrt hs_pos.le (by linarith)
      simpa [δ] using h1
    let h : ℝ → ℝ := fun r ↦ r * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) ^ m
    have hint_h : IntegrableOn h (Ioo 0 1) volume := by
      have hcont : ContinuousOn h (Icc 0 1) := by
        intro r _
        exact (continuous_id.mul (((continuous_id.rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ α + 1)).div
          ((continuous_id.pow 2).add continuous_const)
          fun r ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg r) hs_pos)).rpow_const
          fun _ ↦ Or.inr hm_pos.le)).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hh_le : ∫ r in Ioo (0 : ℝ) 1, h r ≤
        (1 / (2 * m) + 1 / 2) * |Real.log (P.T - t)| := by
      have hsplit : ∫ r in Ioo (0 : ℝ) 1, h r =
          (∫ r in Ioo (0 : ℝ) δ, h r) + ∫ r in Ioo δ 1, h r := by
        have h1 : IntervalIntegrable h volume 0 δ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
            ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (hint_h.mono_set (Ioo_subset_Ioo_right hδ_lt_one.le)))
        have h2 : IntervalIntegrable h volume δ 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt_one.le).mpr
            ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (hint_h.mono_set (Ioo_subset_Ioo_left hδ_pos.le)))
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_pos.le,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_lt_one.le,
          intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ r in Ioo (0 : ℝ) δ, h r ≤ 1 / (2 * m) := by
        have hexp_eq : m * (α + 1) + 1 = 2 * m - 1 := by linarith
        have hdom : ∀ r ∈ Ioo (0 : ℝ) δ, h r ≤ (P.T - t) ^ (-m) * r ^ (2 * m - 1) := by
          intro r hr
          have hr_pos : 0 < r := hr.1
          have hden : P.T - t ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_left (sq_nonneg r)
          have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α + 1) / (P.T - t) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) hs_pos hden
          calc h r ≤ r * (r ^ (α + 1) / (P.T - t)) ^ m := by dsimp [h]; gcongr
            _ = (P.T - t) ^ (-m) * (r ^ ((α + 1) * m) * r) := by
                rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) hs_pos.le,
                  ← Real.rpow_mul hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
                ring
            _ = (P.T - t) ^ (-m) * r ^ (2 * m - 1) := by
                rw [← Real.rpow_add_one hr_pos.ne',
                  show (α + 1) * m + 1 = m * (α + 1) + 1 by ring, hexp_eq]
        have hint_dom : IntegrableOn (fun r : ℝ ↦ (P.T - t) ^ (-m) * r ^ (2 * m - 1))
            (Ioo 0 δ) volume :=
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * m - 1)).const_mul _)
            |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
            |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
        have hle1 : ∫ r in Ioo (0 : ℝ) δ, h r ≤
            ∫ r in Ioo (0 : ℝ) δ, (P.T - t) ^ (-m) * r ^ (2 * m - 1) :=
          setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_right hδ_lt_one.le)) hint_dom
            measurableSet_Ioo hdom
        have heval : ∫ r in Ioo (0 : ℝ) δ, (P.T - t) ^ (-m) * r ^ (2 * m - 1) = 1 / (2 * m) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_pos.le,
            intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith), sub_zero]
          have hδ_pow : δ ^ (2 * m - 1 + 1) = (P.T - t) ^ m := by
            dsimp [δ]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
            congr 1; ring
          rw [hδ_pow,
            show (P.T - t) ^ (-m) * ((P.T - t) ^ m / (2 * m - 1 + 1)) =
              ((P.T - t) ^ (-m) * (P.T - t) ^ m) / (2 * m - 1 + 1) by ring,
            ← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
          congr 1; ring
        exact hle1.trans_eq heval
      have hright : ∫ r in Ioo δ 1, h r ≤ (1 / 2) * |Real.log (P.T - t)| := by
        have hdom : ∀ r ∈ Ioo δ 1, h r ≤ r⁻¹ := by
          intro r hr
          have hr_pos : 0 < r := lt_trans hδ_pos hr.1
          have hden : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
          have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α + 1) / r ^ 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) (sq_pos_of_pos hr_pos) hden
          calc h r ≤ r * (r ^ (α + 1) / r ^ 2) ^ m := by dsimp [h]; gcongr
            _ = (r ^ ((α + 1) * m) * r) * r ^ (-(2 * m)) := by
                rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) (sq_nonneg r),
                  ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
                  div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
                push_cast; ring
            _ = r⁻¹ := by
                rw [← Real.rpow_add_one hr_pos.ne', ← Real.rpow_add hr_pos, ← Real.rpow_neg_one]
                congr 1; linarith
        have hint_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo δ 1) volume :=
          ((continuousOn_id.inv₀ fun r hr ↦
            ne_of_gt (lt_of_lt_of_le hδ_pos (mem_Icc.mp hr).1)).integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        have hle1 : ∫ r in Ioo δ 1, h r ≤ ∫ r in Ioo δ 1, r⁻¹ :=
          setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_left hδ_pos.le)) hint_inv
            measurableSet_Ioo hdom
        have heval : ∫ r in Ioo δ 1, r⁻¹ = (1 / 2) * |Real.log (P.T - t)| := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_lt_one.le,
            integral_inv_of_pos hδ_pos zero_lt_one, one_div, Real.log_inv,
            show δ = (P.T - t) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
            Real.log_rpow hs_pos, abs_of_neg (Real.log_neg hs_pos (by linarith))]
          ring
        exact hle1.trans_eq heval
      calc ∫ r in Ioo (0 : ℝ) 1, h r ≤ 1 / (2 * m) + (1 / 2) * |Real.log (P.T - t)| := by
            linarith [hsplit, hleft, hright]
        _ ≤ 1 / (2 * m) * |Real.log (P.T - t)| + (1 / 2) * |Real.log (P.T - t)| := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) hlog_ge_one
        _ = (1 / (2 * m) + 1 / 2) * |Real.log (P.T - t)| := by ring
    have hint_lin : IntegrableOn (fun r : ℝ ↦ P.beta ^ m * r ^ (m + 1)) (Ioo 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < m + 1)).const_mul _)
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    have hint_lin_val : ∫ r in Ioo (0 : ℝ) 1, P.beta ^ m * r ^ (m + 1) = P.beta ^ m / (m + 2) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < m + 1)),
        Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]
      ring
    have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
        r * |swirlAmp P α r t| ^ m ≤
          2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * r ^ (m + 1)) := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have hpow := (Real.rpow_le_rpow (abs_nonneg _) (hC₀ r hr_pos.le t ht.2) hm_pos.le).trans
        (add_rpow_le_two_rpow_mul (by positivity) (by positivity [P.beta_pos]) hm)
      rw [Real.mul_rpow hC₀_pos.le (by positivity),
        Real.mul_rpow P.beta_pos.le hr_pos.le] at hpow
      calc r * |swirlAmp P α r t| ^ m
          ≤ r * (2 ^ (m - 1) * (C₀ ^ m * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) ^ m +
              P.beta ^ m * r ^ m)) := mul_le_mul_of_nonneg_left hpow hr_pos.le
        _ = 2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * (r ^ m * r)) := by dsimp [h]; ring
        _ = 2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * r ^ (m + 1)) := by
            rw [← Real.rpow_add_one hr_pos.ne']
    have hpow_le :
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m ≤
          K * |Real.log (P.T - t)| := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      have hmono := setIntegral_mono_on hint_W
        (((hint_h.const_mul (C₀ ^ m)).add hint_lin).const_mul (2 ^ (m - 1))) measurableSet_Ioo hpt
      simp only [Pi.add_apply, integral_const_mul,
        integral_add (hint_h.const_mul (C₀ ^ m)) hint_lin, hint_lin_val] at hmono
      calc 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m
          ≤ 2 * Real.pi * (2 ^ (m - 1) *
              (C₀ ^ m * ((1 / (2 * m) + 1 / 2) * |Real.log (P.T - t)|) +
                P.beta ^ m / (m + 2))) := by
            gcongr
            exact hmono.trans (by gcongr)
        _ ≤ 2 * Real.pi * (2 ^ (m - 1) *
              (C₀ ^ m * ((1 / (2 * m) + 1 / 2) * |Real.log (P.T - t)|) +
                (P.beta ^ m / (m + 2)) * |Real.log (P.T - t)|)) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity [hbeta_m_pos]) hlog_ge_one
        _ = K * |Real.log (P.T - t)| := by dsimp [K]; ring
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hpow_le
      (one_div_nonneg.mpr hm_pos.le)
    rw [Real.mul_rpow hK_pos.le (abs_nonneg _),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    exact h1

/-- Supercritical spatial $L^m(D)$ rate in `\eqref{eq:velocity-Lm-rate}` when $m(1 - \alpha) > 2$:
$c (T - t)^{-(1-\alpha)/2 + 1/m} \le \|v(t)\|_{L^m(D)} \le C (T - t)^{-(1-\alpha)/2 + 1/m}$
near $t \uparrow T$. -/
theorem velocity_eLpNorm_supercritical_rate (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) (hsup : 2 < m * (1 - α)) :
    ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < P.T ∧ 0 ≤ tₘ ∧
      (∀ t ∈ Ico 0 P.T,
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
          C * (P.T - t) ^ (-(1 - α) / 2 + 1 / m)) ∧
      (∀ t ∈ Ioo tₘ P.T,
        c * (P.T - t) ^ (-(1 - α) / 2 + 1 / m) ≤
          (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal) := by
  have hm_pos : 0 < m := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le P hα0
  have hC₀m_pos : 0 < C₀ ^ m := Real.rpow_pos_of_pos hC₀_pos m
  have hbetam_pos : 0 < (P.beta / 2) ^ m := Real.rpow_pos_of_pos (half_pos P.beta_pos) m
  have hbeta_m_pos : 0 < P.beta ^ m := Real.rpow_pos_of_pos P.beta_pos m
  let B : ℝ := (m * (1 - α) - 2) / 2
  have hB_pos : 0 < B := by dsimp [B]; linarith
  let K : ℝ := 2 * Real.pi * 2 ^ (m - 1) *
    (C₀ ^ m * (1 / (m * (α + 1) + 2) + 1 / (m * (1 - α) - 2)) +
      (P.beta ^ m / (m + 2)) * P.T ^ B)
  have hK_pos : 0 < K := by
    positivity [Real.pi_pos, hC₀m_pos, hbeta_m_pos, Real.rpow_pos_of_pos P.T_pos B]
  let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let δ : ℝ := r₀ ^ 2 / (8 * P.b ^ 2)
  have hδ_pos : 0 < δ := by positivity [P.b_pos]
  let tₘ : ℝ := max 0 (P.T - δ)
  have htₘ_lt : tₘ < P.T := max_lt P.T_pos (by linarith)
  let κ : ℝ := 2 * Real.pi * (P.beta / 2) ^ m *
    ((1 - (2 : ℝ) ^ (-(2 * B))) / (2 * B)) * (P.b * Real.sqrt 2) ^ (-(2 * B))
  have hκ_pos : 0 < κ := by
    have h2B_inv : (2 : ℝ) ^ (-(2 * B)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    positivity [Real.pi_pos, hbetam_pos, P.b_pos, show 0 < 1 - (2 : ℝ) ^ (-(2 * B)) by linarith]
  refine ⟨κ ^ (1 / m), K ^ (1 / m), tₘ,
    Real.rpow_pos_of_pos hκ_pos _, Real.rpow_pos_of_pos hK_pos _,
    htₘ_lt, le_max_left _ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- Upper bound on [0, T)
    have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
    have hs_le_T : P.T - t ≤ P.T := sub_le_self P.T ht.1
    let δt : ℝ := min 1 (Real.sqrt (P.T - t))
    have hδt_pos : 0 < δt := lt_min zero_lt_one (Real.sqrt_pos.mpr hs_pos)
    have hδt_le_one : δt ≤ 1 := min_le_left _ _
    let h : ℝ → ℝ := fun r ↦ r * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) ^ m
    have hint_h : IntegrableOn h (Ioo 0 1) volume := by
      have hcont : ContinuousOn h (Icc 0 1) := by
        intro r _
        exact (continuous_id.mul (((continuous_id.rpow_const
          fun _ ↦ Or.inr (by linarith : 0 ≤ α + 1)).div
          ((continuous_id.pow 2).add continuous_const)
          fun r ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg r) hs_pos)).rpow_const
          fun _ ↦ Or.inr hm_pos.le)).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hh_le : ∫ r in Ioo (0 : ℝ) 1, h r ≤
        (1 / (m * (α + 1) + 2) + 1 / (m * (1 - α) - 2)) * (P.T - t) ^ (-B) := by
      have hsplit : ∫ r in Ioo (0 : ℝ) 1, h r =
          (∫ r in Ioo (0 : ℝ) δt, h r) + ∫ r in Ioo δt 1, h r := by
        have h1 : IntervalIntegrable h volume 0 δt :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδt_pos.le).mpr
            ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (hint_h.mono_set (Ioo_subset_Ioo_right hδt_le_one)))
        have h2 : IntervalIntegrable h volume δt 1 :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hδt_le_one).mpr
            ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
              (hint_h.mono_set (Ioo_subset_Ioo_left hδt_pos.le)))
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδt_pos.le,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδt_le_one,
          intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hleft : ∫ r in Ioo (0 : ℝ) δt, h r ≤
          (1 / (m * (α + 1) + 2)) * (P.T - t) ^ (-B) := by
        have hma_pos : 0 < m * (α + 1) := mul_pos hm_pos (by linarith)
        have hdom : ∀ r ∈ Ioo (0 : ℝ) δt,
            h r ≤ (P.T - t) ^ (-m) * r ^ (m * (α + 1) + 1) := by
          intro r hr
          have hr_pos : 0 < r := hr.1
          have hden : P.T - t ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_left (sq_nonneg r)
          have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α + 1) / (P.T - t) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) hs_pos hden
          calc h r ≤ r * (r ^ (α + 1) / (P.T - t)) ^ m := by dsimp [h]; gcongr
            _ = (P.T - t) ^ (-m) * (r ^ ((α + 1) * m) * r) := by
                rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) hs_pos.le,
                  ← Real.rpow_mul hr_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
                ring
            _ = (P.T - t) ^ (-m) * r ^ (m * (α + 1) + 1) := by
                rw [← Real.rpow_add_one hr_pos.ne']
                congr 2; ring
        have hint_dom : IntegrableOn (fun r : ℝ ↦ (P.T - t) ^ (-m) * r ^ (m * (α + 1) + 1))
            (Ioo 0 δt) volume :=
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < m * (α + 1) + 1)).const_mul _)
            |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hδt_pos.le).mp
            |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
        have hle1 : ∫ r in Ioo (0 : ℝ) δt, h r ≤
            ∫ r in Ioo (0 : ℝ) δt, (P.T - t) ^ (-m) * r ^ (m * (α + 1) + 1) :=
          setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_right hδt_le_one)) hint_dom
            measurableSet_Ioo hdom
        have heval : ∫ r in Ioo (0 : ℝ) δt, (P.T - t) ^ (-m) * r ^ (m * (α + 1) + 1) =
            (1 / (m * (α + 1) + 2)) * (P.T - t) ^ (-m) * δt ^ (m * (α + 1) + 2) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδt_pos.le,
            intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < m * (α + 1) + 1)),
            Real.zero_rpow (by positivity), sub_zero]
          have hden_eq : m * (α + 1) + 1 + 1 = m * (α + 1) + 2 := by ring
          rw [hden_eq]; ring
        have hδt_pow : δt ^ (m * (α + 1) + 2) ≤ (P.T - t) ^ (m * (α + 1) / 2 + 1) := by
          calc δt ^ (m * (α + 1) + 2) ≤ (Real.sqrt (P.T - t)) ^ (m * (α + 1) + 2) :=
                Real.rpow_le_rpow hδt_pos.le (min_le_right _ _) (by positivity)
            _ = (P.T - t) ^ (m * (α + 1) / 2 + 1) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
                congr 1; ring
        calc ∫ r in Ioo (0 : ℝ) δt, h r
            ≤ (1 / (m * (α + 1) + 2)) * (P.T - t) ^ (-m) * δt ^ (m * (α + 1) + 2) :=
              hle1.trans_eq heval
          _ ≤ (1 / (m * (α + 1) + 2)) * (P.T - t) ^ (-m) * (P.T - t) ^ (m * (α + 1) / 2 + 1) := by
              gcongr
          _ = (1 / (m * (α + 1) + 2)) * (P.T - t) ^ (-B) := by
              rw [mul_assoc, ← Real.rpow_add hs_pos]
              congr 2; dsimp [B]; ring
      have hright : ∫ r in Ioo δt 1, h r ≤
          (1 / (m * (1 - α) - 2)) * (P.T - t) ^ (-B) := by
        rcases le_or_gt 1 (Real.sqrt (P.T - t)) with hge1 | hlt1
        · have hmin : δt = 1 := min_eq_left hge1
          rw [hmin, Ioo_self, setIntegral_empty]
          positivity [Real.rpow_pos_of_pos hs_pos (-B), show 0 < m * (1 - α) - 2 by linarith]
        · have hδt_eq : δt = Real.sqrt (P.T - t) := min_eq_right hlt1.le
          let p : ℝ := 1 - m * (1 - α)
          have hp_lt : p < -1 := by dsimp [p]; linarith
          have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ p) (Ioi δt) volume :=
            integrableOn_Ioi_rpow_of_lt hp_lt hδt_pos
          have hdom : ∀ r ∈ Ioo δt 1, h r ≤ r ^ p := by
            intro r hr
            have hr_pos : 0 < r := lt_trans hδt_pos hr.1
            have hden : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
            have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α + 1) / r ^ 2 :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) (sq_pos_of_pos hr_pos) hden
            calc h r ≤ r * (r ^ (α + 1) / r ^ 2) ^ m := by dsimp [h]; gcongr
              _ = (r ^ ((α + 1) * m) * r) * r ^ (-(2 * m)) := by
                  rw [Real.div_rpow (Real.rpow_nonneg hr_pos.le _) (sq_nonneg r),
                    ← Real.rpow_mul hr_pos.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le,
                    div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
                  push_cast; ring
              _ = r ^ p := by
                  rw [← Real.rpow_add_one hr_pos.ne', ← Real.rpow_add hr_pos]
                  dsimp [p]; congr 1; ring
          have hle1 : ∫ r in Ioo δt 1, h r ≤ ∫ r in Ioo δt 1, r ^ p :=
            setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_left hδt_pos.le))
              (hint_Ioi.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hdom
          have hle2 : ∫ r in Ioo δt 1, r ^ p ≤ ∫ r in Ioi δt, r ^ p :=
            setIntegral_mono_set hint_Ioi
              (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
                Real.rpow_nonneg (lt_trans hδt_pos hr).le _)
              (Eventually.of_forall Ioo_subset_Ioi_self)
          have heval : ∫ r in Ioi δt, r ^ p = (1 / (m * (1 - α) - 2)) * (P.T - t) ^ (-B) := by
            rw [integral_Ioi_rpow_of_lt hp_lt hδt_pos, hδt_eq, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hs_pos.le]
            have hexp : ((1 : ℝ) / 2) * (p + 1) = -B := by dsimp [p, B]; ring
            have hden_eq : p + 1 = -(m * (1 - α) - 2) := by dsimp [p]; ring
            rw [hexp, hden_eq]
            field_simp [show m * (1 - α) - 2 ≠ 0 by linarith]
          exact (hle1.trans hle2).trans_eq heval
      linarith
    have hint_lin : IntegrableOn (fun r : ℝ ↦ P.beta ^ m * r ^ (m + 1)) (Ioo 0 1) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < m + 1)).const_mul _)
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    have hint_lin_val : ∫ r in Ioo (0 : ℝ) 1, P.beta ^ m * r ^ (m + 1) = P.beta ^ m / (m + 2) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < m + 1)),
        Real.zero_rpow (by linarith), Real.one_rpow, sub_zero]
      ring
    have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
        r * |swirlAmp P α r t| ^ m ≤
          2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * r ^ (m + 1)) := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have hpow := (Real.rpow_le_rpow (abs_nonneg _) (hC₀ r hr_pos.le t ht.2) hm_pos.le).trans
        (add_rpow_le_two_rpow_mul (by positivity) (by positivity [P.beta_pos]) hm)
      rw [Real.mul_rpow hC₀_pos.le (by positivity),
        Real.mul_rpow P.beta_pos.le hr_pos.le] at hpow
      calc r * |swirlAmp P α r t| ^ m
          ≤ r * (2 ^ (m - 1) * (C₀ ^ m * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) ^ m +
              P.beta ^ m * r ^ m)) := mul_le_mul_of_nonneg_left hpow hr_pos.le
        _ = 2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * (r ^ m * r)) := by dsimp [h]; ring
        _ = 2 ^ (m - 1) * (C₀ ^ m * h r + P.beta ^ m * r ^ (m + 1)) := by
            rw [← Real.rpow_add_one hr_pos.ne']
    have hbeta_le : P.beta ^ m / (m + 2) ≤ (P.beta ^ m / (m + 2)) * P.T ^ B * (P.T - t) ^ (-B) := by
      have hpow : P.T ^ (-B) ≤ (P.T - t) ^ (-B) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hs_le_T (by linarith)
      have h1 : (1 : ℝ) = P.T ^ B * P.T ^ (-B) := by
        rw [← Real.rpow_add P.T_pos, add_neg_cancel, Real.rpow_zero]
      calc P.beta ^ m / (m + 2) = (P.beta ^ m / (m + 2)) * (P.T ^ B * P.T ^ (-B)) := by
            rw [← h1, mul_one]
        _ ≤ (P.beta ^ m / (m + 2)) * (P.T ^ B * (P.T - t) ^ (-B)) := by
            gcongr
            positivity [P.T_pos]
        _ = (P.beta ^ m / (m + 2)) * P.T ^ B * (P.T - t) ^ (-B) := by ring
    have hW_aes := aestronglyMeasurable_swirlAmp_Ioo P α ht.2
    have hint_W := integrableOn_radial_swirlAmp_rpow P α m ht.2 hm
    have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hW_aes hm hint_W
    have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
    have hpow_le :
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m ≤
          K * (P.T - t) ^ (-B) := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      have hmono := setIntegral_mono_on hint_W
        (((hint_h.const_mul (C₀ ^ m)).add hint_lin).const_mul (2 ^ (m - 1))) measurableSet_Ioo hpt
      simp only [Pi.add_apply, integral_const_mul,
        integral_add (hint_h.const_mul (C₀ ^ m)) hint_lin, hint_lin_val] at hmono
      calc 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m
          ≤ 2 * Real.pi * (2 ^ (m - 1) *
              (C₀ ^ m * ((1 / (m * (α + 1) + 2) + 1 / (m * (1 - α) - 2)) * (P.T - t) ^ (-B)) +
                P.beta ^ m / (m + 2))) := by
            gcongr
            exact hmono.trans (by gcongr)
        _ ≤ 2 * Real.pi * (2 ^ (m - 1) *
              (C₀ ^ m * ((1 / (m * (α + 1) + 2) + 1 / (m * (1 - α) - 2)) * (P.T - t) ^ (-B)) +
                (P.beta ^ m / (m + 2)) * P.T ^ B * (P.T - t) ^ (-B))) := by
            gcongr
        _ = K * (P.T - t) ^ (-B) := by dsimp [K]; ring
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hpow_le
      (one_div_nonneg.mpr hm_pos.le)
    rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hs_pos.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    have hexp_eq : -B * (1 / m) = -(1 - α) / 2 + 1 / m := by
      dsimp [B]; field_simp [hm_pos.ne']; ring
    rwa [hexp_eq] at h1
  · -- Lower bound near T
    have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
    have hs_lt_δ : P.T - t < δ := by
      have hge : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      linarith
    let a₀ : ℝ := P.b * P.rescaleR t
    have ha₀_pos : 0 < a₀ := mul_pos P.b_pos (P.rescaleR_pos ht.2)
    have ha₀_le_half_r₀ : a₀ ≤ r₀ / 2 := by
      have hsq : a₀ ^ 2 ≤ (r₀ / 2) ^ 2 := by
        dsimp [a₀, δ] at *
        rw [mul_pow, P.rescaleR_sq ht.2.le]
        have hmul : P.b ^ 2 * (2 * (P.T - t)) ≤ P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt_δ.le zero_le_two) (sq_nonneg _)
        have hsimpl : P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) = (r₀ / 2) ^ 2 := by
          field_simp [P.b_pos.ne']; norm_num
        linarith
      nlinarith
    have ha₀_lt_r₀ : a₀ < r₀ := by linarith
    let p : ℝ := 1 - m * (1 - α)
    have hp_eq : p = -2 * B - 1 := by dsimp [p, B]; ring
    have hp1_eq : p + 1 = -(2 * B) := by dsimp [p, B]; ring
    have hW_aes := aestronglyMeasurable_swirlAmp_Ioo P α ht.2
    have hint_W := integrableOn_radial_swirlAmp_rpow P α m ht.2 hm
    have hnorm_pow := eLpNorm_pureSwirlVec_toReal_rpow hW_aes hm hint_W
    have hsub_Ioo : Ioo a₀ r₀ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha₀_pos.le hr₀_lt_one.le
    have hsub : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r ^ p ≤
        ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m := by
      have hdom : ∀ r ∈ Ioo a₀ r₀, (P.beta / 2) ^ m * r ^ p ≤ r * |swirlAmp P α r t| ^ m := by
        intro r hr
        have hr_pos : 0 < r := lt_trans ha₀_pos hr.1
        have hr_sub_le := rpow_two_sub_le_half hα1 hr_pos hr.2.le
        have hW_ge : (P.beta / 2) * r ^ (α - 1) ≤ |swirlAmp P α r t| :=
          abs_swirlAmp_outer_ge hr_pos ht.2 hr.1.le hr_sub_le
        have hpow := Real.rpow_le_rpow (by positivity [P.beta_pos]) hW_ge hm_pos.le
        rw [Real.mul_rpow (by positivity [P.beta_pos]) (Real.rpow_nonneg hr_pos.le _),
          ← Real.rpow_mul hr_pos.le] at hpow
        calc (P.beta / 2) ^ m * r ^ p
            = (P.beta / 2) ^ m * (r ^ ((α - 1) * m) * r) := by
                rw [← Real.rpow_add_one hr_pos.ne']
                dsimp [p]; congr 2; ring
          _ = r * ((P.beta / 2) ^ m * r ^ ((α - 1) * m)) := by ring
          _ ≤ r * |swirlAmp P α r t| ^ m := mul_le_mul_of_nonneg_left hpow hr_pos.le
      have hint_sub : IntegrableOn (fun r : ℝ ↦ (P.beta / 2) ^ m * r ^ p) (Ioo a₀ r₀) volume :=
        ((intervalIntegral.intervalIntegrable_rpow
          (Or.inr (notMem_uIcc_of_lt ha₀_pos (ha₀_pos.trans ha₀_lt_r₀)))).const_mul _)
          |> (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀_lt_r₀.le).mp
          |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      have hle1 : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r ^ p ≤
          ∫ r in Ioo a₀ r₀, r * |swirlAmp P α r t| ^ m :=
        setIntegral_mono_on hint_sub (hint_W.mono_set hsub_Ioo) measurableSet_Ioo hdom
      have hle2 : ∫ r in Ioo a₀ r₀, r * |swirlAmp P α r t| ^ m ≤
          ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
        setIntegral_mono_set hint_W
          (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦
            mul_nonneg hr.1.le (Real.rpow_nonneg (abs_nonneg _) _))
          (Eventually.of_forall hsub_Ioo)
      exact hle1.trans hle2
    have heval : ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r ^ p =
        (P.beta / 2) ^ m * ((a₀ ^ (-(2 * B)) - r₀ ^ (-(2 * B))) / (2 * B)) := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ha₀_lt_r₀.le,
        integral_rpow (Or.inr ⟨by rw [hp_eq]; linarith,
          notMem_uIcc_of_lt ha₀_pos (ha₀_pos.trans ha₀_lt_r₀)⟩), hp1_eq]
      congr 1; field_simp [hB_pos.ne']; ring
    have hr₀_pow_le : r₀ ^ (-(2 * B)) ≤ (2 : ℝ) ^ (-(2 * B)) * a₀ ^ (-(2 * B)) := by
      have hprod : 2 * a₀ ≤ r₀ := by linarith
      have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two ha₀_pos) hprod
        (by linarith : -(2 * B) ≤ 0)
      rwa [Real.mul_rpow zero_le_two ha₀_pos.le] at hpow
    have ha₀_pow : a₀ ^ (-(2 * B)) = (P.b * Real.sqrt 2) ^ (-(2 * B)) * (P.T - t) ^ (-B) := by
      have ha₀_eq : a₀ = (P.b * Real.sqrt 2) * (P.T - t) ^ ((1 : ℝ) / 2) := by
        dsimp [a₀]
        rw [P.rescaleR_def, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (P.T - t)]
        ring
      rw [ha₀_eq, Real.mul_rpow (by positivity [P.b_pos]) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul hs_pos.le]
      congr 2; ring
    have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
    have hpow_ge : κ * (P.T - t) ^ (-B) ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ^ m := by
      rw [hsw, hnorm_pow, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      calc κ * (P.T - t) ^ (-B)
          = 2 * Real.pi * ((P.beta / 2) ^ m *
              (((1 - (2 : ℝ) ^ (-(2 * B))) * a₀ ^ (-(2 * B))) / (2 * B))) := by
            rw [ha₀_pow]; dsimp [κ]; ring
        _ ≤ 2 * Real.pi * ((P.beta / 2) ^ m *
              ((a₀ ^ (-(2 * B)) - r₀ ^ (-(2 * B))) / (2 * B))) := by
            gcongr
            linarith
        _ = 2 * Real.pi * ∫ r in Ioo a₀ r₀, (P.beta / 2) ^ m * r ^ p := by rw [heval]
        _ ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1, r * |swirlAmp P α r t| ^ m :=
            mul_le_mul_of_nonneg_left hsub (by positivity [Real.pi_pos])
    have h1 := Real.rpow_le_rpow (by positivity [hκ_pos]) hpow_ge (one_div_nonneg.mpr hm_pos.le)
    rw [Real.mul_rpow hκ_pos.le (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hs_pos.le,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one] at h1
    have hexp_eq : -B * (1 / m) = -(1 - α) / 2 + 1 / m := by
      dsimp [B]; field_simp [hm_pos.ne']; ring
    rwa [hexp_eq] at h1

/-- Three-regime spatial $L^m(D)$ velocity asymptotics `\eqref{eq:velocity-Lm-rate}` for
$0 < \alpha < 1$ and $1 \le m < \infty$. -/
theorem velocity_eLpNorm_rate (P : AnnularBump) {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 1 ≤ m) :
    ∃ c C tₘ : ℝ, 0 < c ∧ 0 < C ∧ tₘ < P.T ∧ 0 ≤ tₘ ∧ ∀ t ∈ Ioo tₘ P.T,
      (m * (1 - α) < 2 →
        c ≤ (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤ C) ∧
      (m * (1 - α) = 2 →
        c * |Real.log (P.T - t)| ^ (1 / m) ≤
          (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
          C * |Real.log (P.T - t)| ^ (1 / m)) ∧
      (2 < m * (1 - α) →
        c * (P.T - t) ^ (-(1 - α) / 2 + 1 / m) ≤
          (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ∧
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas).toReal ≤
          C * (P.T - t) ^ (-(1 - α) / 2 + 1 / m)) := by
  rcases lt_trichotomy (m * (1 - α)) 2 with hlt | heq | hgt
  · obtain ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, hup, hlow⟩ :=
      velocity_eLpNorm_subcritical_rate P hα0 hα1 hm hlt
    exact ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, fun t ht ↦
      ⟨fun _ ↦ ⟨hlow t ht, hup t ⟨htₘ0.trans ht.1.le, ht.2⟩⟩,
       fun h ↦ absurd h hlt.ne, fun h ↦ absurd h (not_lt_of_gt hlt)⟩⟩
  · obtain ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, hrate⟩ :=
      velocity_eLpNorm_critical_rate P hα0 hα1 hm heq
    exact ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, fun t ht ↦
      ⟨fun h ↦ absurd h heq.not_lt, fun _ ↦ hrate t ht, fun h ↦ absurd h heq.not_gt⟩⟩
  · obtain ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, hup, hlow⟩ :=
      velocity_eLpNorm_supercritical_rate P hα0 hα1 hm hgt
    exact ⟨c, C, tₘ, hc, hC, htₘ, htₘ0, fun t ht ↦
      ⟨fun h ↦ absurd h (not_lt_of_gt hgt), fun h ↦ absurd h hgt.ne',
       fun _ ↦ ⟨hlow t ht, hup t ⟨htₘ0.trans ht.1.le, ht.2⟩⟩⟩⟩

end Papers.arxiv_2608_11553
