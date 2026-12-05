module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs

import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.LogIntegral

/-!
# Prime Number Theorem Partial Summation on `[α log_2 x, β log_2 x]`

Provides the ratio form of the Prime Number Theorem `tendsto_primeCounting_floor_div_log`,
the scaled prime-counting asymptotic `tendsto_primeCounting_scale_mul_iterLog`, and the general
Riemann-type partial summation formula `tendsto_sum_primes_Ioc_div_log_eq_integral` (`eq:integral`)
for continuous functions on `[1/β, 1/α]`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace ProbabilityTheory

section PNTPartialSummation

private lemma primeCountingMod_one_one (x : ℝ) :
    Nat.primeCountingMod x 1 1 = Nat.primeCounting ⌊x⌋₊ := by
  rw [Nat.primeCountingMod_def, ← Nat.primesLE_card_eq_primeCounting]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Nat.cast_one, Int.modEq_one,
    and_true]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩

/-- Prime Number Theorem in ratio form: `π(⌊x⌋) / (x / log x) → 1` as `x → ∞`. -/
theorem tendsto_primeCounting_floor_div_log :
    Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨c₃, hc₃, hSW⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  obtain ⟨C, hC, hbound⟩ := hSW 1 one_pos
  have h1 : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - 1 * TauCeti.Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hexp_lim : Tendsto (fun x : ℝ ↦ C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ C * u ^ 2 * Real.exp (-c₃ * u)) atTop (𝓝 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (tendsto_id.const_mul_atTop hc₃)
        have heq : (fun u : ℝ ↦ C * u ^ 2 * Real.exp (-c₃ * u)) =
            fun u ↦ (C / c₃ ^ 2) * ((c₃ * u) ^ 2 * Real.exp (-(c₃ * u))) := by
          ext u; field_simp
        rw [heq]; simpa using h.const_mul (C / c₃ ^ 2)
      have hcomp := hsub.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hnn : 0 ≤ Real.log x := Real.log_nonneg hx
      simp [Function.comp_apply, Real.sq_sqrt hnn]
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      (tendsto_order.mp hexp_lim).2 ε hε] with x hx hlt
    have hx2 : 2 ≤ x := le_trans (by linarith [Real.add_one_lt_exp one_ne_zero]) hx
    have hlog1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog1
    have hq1 : ((1 : ℕ) : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by simpa [Real.rpow_one] using hlog1
    have hsw := hbound x hx2 1 le_rfl hq1 1 isCoprime_one_right
    rw [primeCountingMod_one_one, Nat.totient_one, Nat.cast_one, div_one] at hsw
    have hx_pos : 0 < x := by linarith
    have hnorm : ‖x / Real.log x‖ = x / Real.log x :=
      Real.norm_of_nonneg (div_nonneg hx_pos.le hlog_pos.le)
    rw [Real.norm_eq_abs, hnorm, one_mul]
    calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - TauCeti.Real.logIntegral x|
        ≤ C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) := hsw
      _ = (C * Real.log x * Real.exp (-c₃ * Real.sqrt (Real.log x))) * (x / Real.log x) := by
          field_simp
      _ ≤ ε * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right hlt.le (div_nonneg hx_pos.le hlog_pos.le)
  exact TauCeti.Real.tendsto_div_div_log_of_isLittleO_logIntegral h1

/-- Scaled prime-counting asymptotic: `(log_3 x / log_2 x) π(⌊u log_2 x⌋) → u` for `u > 0`. -/
theorem tendsto_primeCounting_scale_mul_iterLog {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ ↦
      (Real.iterLog 3 x / Real.iterLog 2 x) *
        (Nat.primeCounting ⌊u * Real.iterLog 2 x⌋₊ : ℝ)) atTop (𝓝 u) := by
  have huL2 : Tendsto (fun x : ℝ ↦ u * Real.iterLog 2 x) atTop atTop :=
    (Real.tendsto_iterLog_atTop 2).const_mul_atTop hu
  have hPNT : Tendsto (fun x : ℝ ↦
      (Nat.primeCounting ⌊u * Real.iterLog 2 x⌋₊ : ℝ) /
        (u * Real.iterLog 2 x / Real.log (u * Real.iterLog 2 x))) atTop (𝓝 1) :=
    tendsto_primeCounting_floor_div_log.comp huL2
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (u * Real.iterLog 2 x) / Real.iterLog 3 x)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log u / Real.iterLog 3 x + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_iterLog_atTop 3)).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    rw [Real.log_mul hu.ne' hl2.ne', ← Real.iterLog_succ 2 x, add_div, div_self hl3.ne']
  have hprod := (hPNT.div hlog one_ne_zero).const_mul u
  rw [div_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop (1 / u)] with x hl2 hl3 hgt
  have huL2_gt1 : 1 < u * Real.iterLog 2 x := by
    rwa [one_div, inv_lt_iff_one_lt_mul₀' hu] at hgt
  have hlog_ne : Real.log (u * Real.iterLog 2 x) ≠ 0 := (Real.log_pos huL2_gt1).ne'
  simp only [Pi.div_apply]
  field_simp [hl2.ne', hl3.ne', hu.ne', hlog_ne]

private lemma integral_comp_inv_div_sq {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (1 / β) (1 / α))) :
    ∫ a in (1 / β)..(1 / α), g a / a ^ 2 = ∫ u in α..β, g (1 / u) := by
  let G : ℝ → ℝ := fun a ↦ -(g a / a ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc α β, HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(u ^ 2)⁻¹) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hαβ] at hu
    exact hasDerivAt_inv (by linarith [hu.1])
  have hcont_d : ContinuousOn (fun u : ℝ ↦ -(u ^ 2)⁻¹) (Set.uIcc α β) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ (continuous_pow 2).continuousOn fun u hu ↦ ?_)
    rw [Set.uIcc_of_le hαβ] at hu
    exact pow_ne_zero 2 (by linarith [hu.1])
  have himg : (fun t : ℝ ↦ t⁻¹) '' Set.uIcc α β ⊆ Set.Icc (1 / β) (1 / α) := by
    rintro a ⟨u, hu, rfl⟩
    rw [Set.uIcc_of_le hαβ] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    exact ⟨by rw [one_div]; exact inv_anti₀ hu_pos hu.2,
      by rw [one_div]; exact inv_anti₀ hα hu.1⟩
  have hcont_G : ContinuousOn G ((fun t : ℝ ↦ t⁻¹) '' Set.uIcc α β) := by
    refine ContinuousOn.neg ((hg.mono himg).div (continuous_pow 2).continuousOn fun a ha ↦ ?_)
    have ha_mem := himg ha
    have hβ_pos : 0 < 1 / β := one_div_pos.mpr (lt_of_lt_of_le hα hαβ)
    exact pow_ne_zero 2 (by linarith [ha_mem.1])
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_G
  have hLHS : (∫ u in α..β, (G ∘ fun t : ℝ ↦ t⁻¹) u * -(u ^ 2)⁻¹) =
      ∫ u in α..β, g (1 / u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hαβ] at hu
    have hu_ne : u ≠ 0 := by linarith [hu.1]
    dsimp [G, Function.comp_apply]
    rw [one_div]; field_simp
  have hRHS : (∫ a in α⁻¹..β⁻¹, G a) = ∫ a in (1 / β)..(1 / α), g a / a ^ 2 := by
    rw [← one_div, ← one_div, intervalIntegral.integral_symm (1 / β) (1 / α)]
    simp [G, intervalIntegral.integral_neg]
  rw [← hLHS, hsub, hRHS]

/-- Prime-sum partial summation against PNT: for `0 < α < β` and `g` continuous on
`[1/β, 1/α]`, `(log_3 x / log_2 x) ∑_{α log_2 x ≤ q ≤ β log_2 x} g(log_2 x / q)` converges to
`∫_{1/β}^{1/α} g(a) / a^2 da`. -/
theorem tendsto_sum_primes_Ioc_div_log_eq_integral {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (1 / β) (1 / α))) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      ∑ q ∈ (Nat.primesLE ⌊β * Real.iterLog 2 x⌋₊).filter
        (fun q : ℕ ↦ α * Real.iterLog 2 x ≤ (q : ℝ)),
        g (Real.iterLog 2 x / (q : ℝ)))
      atTop (𝓝 (∫ a in (1 / β)..(1 / α), g a / a ^ 2)) := by
  rw [integral_comp_inv_div_sq hα hαβ.le hg]
  let h : ℝ → ℝ := fun u ↦ g (1 / u)
  have hh_cont : ContinuousOn h (Set.Icc α β) := by
    refine hg.comp (continuousOn_const.div continuousOn_id fun u hu ↦ by linarith [hu.1]) ?_
    intro u hu
    exact ⟨by rw [one_div, one_div]; exact inv_anti₀ (by linarith [hu.1]) hu.2,
      by rw [one_div, one_div]; exact inv_anti₀ hα hu.1⟩
  obtain ⟨M_h, hM_h_pos, hM_h⟩ : ∃ M > 0, ∀ u ∈ Set.Icc α β, |h u| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.bddAbove_image hh_cont.abs)
    refine ⟨max M₀ 1, by positivity, fun u hu ↦ (hM₀ ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ₀ : ℝ := ε / (6 * (β - α) + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hh_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ₀ hδ₀
  obtain ⟨M, hM_pos, hM_step⟩ : ∃ M : ℕ, 1 ≤ M ∧ (β - α) / (M : ℝ) < η := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((β - α) / η)
    refine ⟨max M₀ 1, le_max_right _ _, ?_⟩
    have hM_gt : (β - α) / η < (max M₀ 1 : ℕ) :=
      hM₀.trans_le (by exact_mod_cast le_max_left M₀ 1)
    have hM_cast : (0 : ℝ) < (max M₀ 1 : ℕ) := by positivity
    exact (div_lt_iff₀ hM_cast).mpr ((div_lt_iff₀ hη_pos).mp hM_gt |>.trans_eq (mul_comm _ _))
  let u : ℕ → ℝ := fun m ↦ α + (m : ℝ) * (β - α) / (M : ℝ)
  have hu0 : u 0 = α := by simp [u]
  have huM : u M = β := by
    dsimp [u]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hu_pos : ∀ m, 0 < u m := fun m ↦ by
    dsimp [u]
    have : 0 ≤ (m : ℝ) * (β - α) / (M : ℝ) := by positivity
    linarith
  have hu_step : ∀ m, u (m + 1) - u m = (β - α) / (M : ℝ) := fun m ↦ by
    dsimp [u]; push_cast; ring
  have hu_mem : ∀ m ≤ M, u m ∈ Set.Icc α β := fun m hm ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [u]
      have : 0 ≤ (m : ℝ) * (β - α) / (M : ℝ) := by positivity
      linarith
    · dsimp [u]
      have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
      have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      calc α + (m : ℝ) * (β - α) / (M : ℝ) ≤ α + (M : ℝ) * (β - α) / (M : ℝ) := by gcongr
        _ = β := by field_simp [hM_posR.ne']; ring
  have hint_sum : ∫ t in α..β, h t = ∑ m ∈ Finset.range M, ∫ t in u m..u (m + 1), h t := by
    rw [← hu0, ← huM]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun m hm ↦ by
      have hm_lt : m < M := hm
      have hu_sub : Set.uIcc (u m) (u (m + 1)) ⊆ Set.Icc α β := by
        rw [Set.uIcc_of_le (by linarith [hu_step m, show (0 : ℝ) ≤ (β - α) / M by positivity])]
        exact fun t ht ↦ ⟨(hu_mem m hm_lt.le).1.trans ht.1, ht.2.trans (hu_mem (m + 1) hm_lt).2⟩
      exact (hh_cont.mono hu_sub).intervalIntegrable).symm
  have hint_approx : |(∫ t in α..β, h t) - ∑ m ∈ Finset.range M, h (u m) * (u (m + 1) - u m)| ≤
      δ₀ * (β - α) := by
    rw [hint_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range M, |(∫ t in u m..u (m + 1), h t) - h (u m) * (u (m + 1) - u m)|
        ≤ ∑ m ∈ Finset.range M, δ₀ * (u (m + 1) - u m) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm_lt : m < M := Finset.mem_range.mp hm
          have hle : u m ≤ u (m + 1) := by
            linarith [hu_step m, show (0 : ℝ) ≤ (β - α) / M by positivity]
          have hsub_int : IntervalIntegrable (fun t ↦ h t - h (u m)) volume (u m) (u (m + 1)) := by
            have hu_sub : Set.uIcc (u m) (u (m + 1)) ⊆ Set.Icc α β := by
              rw [Set.uIcc_of_le hle]
              exact fun t ht ↦
                ⟨(hu_mem m hm_lt.le).1.trans ht.1, ht.2.trans (hu_mem (m + 1) hm_lt).2⟩
            exact ((hh_cont.mono hu_sub).sub continuousOn_const).intervalIntegrable
          have heq : (∫ t in u m..u (m + 1), h t) - h (u m) * (u (m + 1) - u m) =
              ∫ t in u m..u (m + 1), (h t - h (u m)) := by
            rw [intervalIntegral.integral_sub _ intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul, mul_comm]
            have hu_sub : Set.uIcc (u m) (u (m + 1)) ⊆ Set.Icc α β := by
              rw [Set.uIcc_of_le hle]
              exact fun t ht ↦
                ⟨(hu_mem m hm_lt.le).1.trans ht.1, ht.2.trans (hu_mem (m + 1) hm_lt).2⟩
            exact (hh_cont.mono hu_sub).intervalIntegrable
          rw [heq]
          refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
          refine (intervalIntegral.integral_mono_on hle hsub_int.abs intervalIntegrable_const
            fun t ht ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul,
              mul_comm])
          have ht_mem : t ∈ Set.Icc α β :=
            ⟨(hu_mem m hm_lt.le).1.trans ht.1, ht.2.trans (hu_mem (m + 1) hm_lt).2⟩
          have hdist : dist t (u m) < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact (sub_le_sub_right ht.2 (u m)).trans_lt (by rw [hu_step]; exact hM_step)
          exact (hη t ht_mem (u m) (hu_mem m hm_lt.le) hdist).le
      _ = δ₀ * (β - α) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub u M, huM, hu0]
  have hev_m : ∀ m ∈ Finset.range M, ∀ᶠ x : ℝ in atTop,
      (Real.iterLog 3 x / Real.iterLog 2 x) *
          ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
            (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) ≤ 2 * (u (m + 1) - u m) ∧
        |h (u m)| * |(Real.iterLog 3 x / Real.iterLog 2 x) *
          ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
            (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) -
          (u (m + 1) - u m)| ≤ ε / (4 * (M : ℝ)) := fun m hm ↦ by
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hlim_sub : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
        ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
          (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)))
        atTop (𝓝 (u (m + 1) - u m)) := by
      have hsub := (tendsto_primeCounting_scale_mul_iterLog (hu_pos (m + 1))).sub
        (tendsto_primeCounting_scale_mul_iterLog (hu_pos m))
      refine hsub.congr' (Eventually.of_forall fun x ↦ by ring)
    have hstep_pos : 0 < u (m + 1) - u m := by rw [hu_step]; positivity
    filter_upwards [(tendsto_order.mp hlim_sub).2 (2 * (u (m + 1) - u m)) (by linarith),
      (Metric.tendsto_nhds.mp hlim_sub) (ε / (4 * (M : ℝ) * M_h))
        (by have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega); positivity)] with x hx1 hx2
    refine ⟨hx1.le, ?_⟩
    have hm_abs : |h (u m)| ≤ M_h := hM_h (u m) (hu_mem m hm_lt.le)
    rw [Real.dist_eq] at hx2
    calc |h (u m)| * |_ - (u (m + 1) - u m)|
        ≤ M_h * (ε / (4 * (M : ℝ) * M_h)) :=
          mul_le_mul hm_abs hx2.le (abs_nonneg _) hM_h_pos.le
      _ = ε / (4 * (M : ℝ)) := by
          have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hM_h_pos.ne']
  have hev_all : ∀ᶠ x : ℝ in atTop, ∀ m ∈ Finset.range M,
      (Real.iterLog 3 x / Real.iterLog 2 x) *
          ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
            (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) ≤ 2 * (u (m + 1) - u m) ∧
        |h (u m)| * |(Real.iterLog 3 x / Real.iterLog 2 x) *
          ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
            (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) -
          (u (m + 1) - u m)| ≤ ε / (4 * (M : ℝ)) := by
    have haux : ∀ s : Finset ℕ, s ⊆ Finset.range M → ∀ᶠ x : ℝ in atTop, ∀ m ∈ s,
        (Real.iterLog 3 x / Real.iterLog 2 x) *
            ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
              (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) ≤ 2 * (u (m + 1) - u m) ∧
          |h (u m)| * |(Real.iterLog 3 x / Real.iterLog 2 x) *
            ((Nat.primeCounting ⌊u (m + 1) * Real.iterLog 2 x⌋₊ : ℝ) -
              (Nat.primeCounting ⌊u m * Real.iterLog 2 x⌋₊ : ℝ)) -
            (u (m + 1) - u m)| ≤ ε / (4 * (M : ℝ)) := fun s hs ↦ by
      induction s using Finset.induction with
      | empty => exact Eventually.of_forall fun _ _ hm ↦ by simp at hm
      | @insert a s _ ih =>
        have ha : a ∈ Finset.range M := hs (Finset.mem_insert_self a s)
        have hs' : s ⊆ Finset.range M := Finset.Subset.trans (Finset.subset_insert a s) hs
        filter_upwards [hev_m a ha, ih hs'] with x hxa hxs m hm
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hxa
        · exact hxs m hm'
    exact haux (Finset.range M) Finset.Subset.rfl
  have hL3L2 : Tendsto (fun x : ℝ ↦ M_h * (Real.iterLog 3 x / Real.iterLog 2 x)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h32 : Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) :=
      (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
        (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])
    simpa using h32.const_mul M_h
  filter_upwards [hev_all, (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
    (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0,
    (tendsto_order.mp hL3L2).2 (ε / 4) (by positivity)] with x hx hl2 hl3 hbd_pt
  rw [Real.dist_eq]
  let L2 := Real.iterLog 2 x
  let L3 := Real.iterLog 3 x
  let S_all := (Nat.primesLE ⌊β * L2⌋₊).filter (fun q : ℕ ↦ α * L2 ≤ (q : ℝ))
  let S_gt := (Nat.primesLE ⌊β * L2⌋₊).filter (fun q : ℕ ↦ α * L2 < (q : ℝ))
  let S_eq := (Nat.primesLE ⌊β * L2⌋₊).filter (fun q : ℕ ↦ (q : ℝ) = α * L2)
  have hS_part : S_all = S_gt ∪ S_eq := by
    ext q; simp only [S_all, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hq, hle⟩ ↦ (lt_or_eq_of_le hle).imp (fun h ↦ ⟨hq, h⟩) (fun h ↦ ⟨hq, h.symm⟩),
      fun h ↦ h.elim (fun ⟨hq, hlt⟩ ↦ ⟨hq, hlt.le⟩) (fun ⟨hq, heq⟩ ↦ ⟨hq, heq.ge⟩)⟩
  have hS_disj : Disjoint S_gt S_eq := Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ by linarith
  have hSeq_bd : (L3 / L2) * |∑ q ∈ S_eq, g (L2 / (q : ℝ))| ≤ ε / 4 := by
    have hcard : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun q₁ h1 q₂ h2 ↦ by
      have he1 : (q₁ : ℝ) = α * L2 := (Finset.mem_filter.mp h1).2
      have he2 : (q₂ : ℝ) = α * L2 := (Finset.mem_filter.mp h2).2
      exact_mod_cast he1.trans he2.symm
    have hsum : |∑ q ∈ S_eq, g (L2 / (q : ℝ))| ≤ M_h := by
      calc |∑ q ∈ S_eq, g (L2 / (q : ℝ))|
          ≤ ∑ q ∈ S_eq, |g (L2 / (q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ S_eq, M_h := Finset.sum_le_sum fun q hq ↦ by
            have hq_mem : q ∈ S_all := hS_part ▸ Finset.mem_union_right _ hq
            have hq_lo : α * L2 ≤ (q : ℝ) := (Finset.mem_filter.mp hq_mem).2
            have hq_hi : (q : ℝ) ≤ β * L2 :=
              (Nat.le_floor_iff (mul_pos (hα.trans hαβ) hl2).le).mp (Nat.mem_primesLE.mp
                (Finset.mem_filter.mp hq_mem).1).1
            have hmem : (q : ℝ) / L2 ∈ Set.Icc α β :=
              ⟨(le_div_iff₀ hl2).mpr hq_lo, (div_le_iff₀ hl2).mpr hq_hi⟩
            simpa [h, one_div, inv_div] using hM_h ((q : ℝ) / L2) hmem
        _ = (S_eq.card : ℝ) * M_h := by simp
        _ ≤ 1 * M_h := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM_h_pos.le
        _ = M_h := one_mul M_h
    calc (L3 / L2) * |∑ q ∈ S_eq, g (L2 / (q : ℝ))|
        ≤ (L3 / L2) * M_h := mul_le_mul_of_nonneg_left hsum (div_nonneg hl3.le hl2.le)
      _ = M_h * (L3 / L2) := mul_comm _ _
      _ ≤ ε / 4 := hbd_pt.le
  let Sm : ℕ → Finset ℕ := fun m ↦
    (Nat.primesLE ⌊u (m + 1) * L2⌋₊).filter (fun q : ℕ ↦ u m * L2 < (q : ℝ))
  have hSgt_part : S_gt = (Finset.range M).biUnion Sm := by
    ext q
    simp only [S_gt, Sm, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hq_fl, hqp⟩, hq_gt⟩
      have hq_le_β : (q : ℝ) ≤ β * L2 :=
        (Nat.le_floor_iff (mul_pos (hα.trans hαβ) hl2).le).mp hq_fl
      have hq_div_lt : α < (q : ℝ) / L2 := (lt_div_iff₀ hl2).mpr hq_gt
      have hq_div_le : (q : ℝ) / L2 ≤ β := (div_le_iff₀ hl2).mpr hq_le_β
      let m_raw := ⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ - 1
      have hpos_num : 0 < ((q : ℝ) / L2 - α) * (M : ℝ) / (β - α) := by
        have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        exact div_pos (mul_pos (sub_pos.mpr hq_div_lt) this) (sub_pos.mpr hαβ)
      have hm_ceil_pos : 1 ≤ ⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ :=
        Nat.ceil_pos.mpr hpos_num
      have hm_ceil_le : ⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ ≤ M := by
        refine Nat.ceil_le.mpr ?_
        have : (q : ℝ) / L2 - α ≤ β - α := sub_le_sub_right hq_div_le α
        calc ((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)
            ≤ (β - α) * (M : ℝ) / (β - α) := by gcongr
          _ = M := by field_simp [(sub_pos.mpr hαβ).ne']
      refine ⟨m_raw, by omega, ⟨⟨Nat.le_floor ?_, hqp⟩, ?_⟩⟩
      · have hceil_ge : ((q : ℝ) / L2 - α) * (M : ℝ) / (β - α) ≤ (m_raw + 1 : ℕ) := by
          rw [show m_raw + 1 = ⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ by omega]
          exact Nat.le_ceil _
        have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        have hle_div : (q : ℝ) / L2 ≤ u (m_raw + 1) := by
          dsimp [u]
          have h1 := (div_le_iff₀ (sub_pos.mpr hαβ)).mp hceil_ge
          have h2 : ((q : ℝ) / L2 - α) ≤ (↑(m_raw + 1) : ℝ) * (β - α) / (M : ℝ) := by
            rw [le_div_iff₀ hM_posR]; linarith
          linarith
        exact (div_le_iff₀ hl2).mp hle_div
      · have hlt_ceil : (m_raw : ℝ) < ((q : ℝ) / L2 - α) * (M : ℝ) / (β - α) := by
          have hm1 : (m_raw : ℝ) = (⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ : ℝ) - 1 := by
            dsimp [m_raw]; rw [Nat.cast_sub hm_ceil_pos, Nat.cast_one]
          have hsub1 : (⌈((q : ℝ) / L2 - α) * (M : ℝ) / (β - α)⌉₊ : ℝ) - 1 <
              ((q : ℝ) / L2 - α) * (M : ℝ) / (β - α) := by
            have := Nat.ceil_lt_add_one hpos_num.le
            linarith
          linarith [hm1]
        have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        have hlt_div : u m_raw < (q : ℝ) / L2 := by
          dsimp [u]
          have h1 := (lt_div_iff₀ (sub_pos.mpr hαβ)).mp hlt_ceil
          have h2 : (m_raw : ℝ) * (β - α) / (M : ℝ) < (q : ℝ) / L2 - α := by
            rw [div_lt_iff₀ hM_posR]; linarith
          linarith
        exact (lt_div_iff₀ hl2).mp hlt_div
    · rintro ⟨m, hm, ⟨hq_fl, hqp⟩, hq_gt⟩
      have hm_lt : m < M := hm
      have hq_le_um1 : (q : ℝ) ≤ u (m + 1) * L2 :=
        (Nat.le_floor_iff (mul_pos (hu_pos (m + 1)) hl2).le).mp hq_fl
      have hle_β : u (m + 1) ≤ β := (hu_mem (m + 1) hm_lt).2
      have hge_α : α ≤ u m := (hu_mem m hm_lt.le).1
      refine ⟨⟨Nat.le_floor (hq_le_um1.trans (mul_le_mul_of_nonneg_right hle_β hl2.le)), hqp⟩, ?_⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hge_α hl2.le) hq_gt
  have hSm_disj : Set.Pairwise (Finset.range M : Set ℕ) (fun m₁ m₂ ↦ Disjoint (Sm m₁) (Sm m₂)) := by
    intro m₁ _ m₂ _ hne
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hq1_gt : u m₁ * L2 < (q : ℝ) := (Finset.mem_filter.mp hq1).2
    have hq1_le : (q : ℝ) ≤ u (m₁ + 1) * L2 := (Nat.le_floor_iff
      (mul_pos (hu_pos (m₁ + 1)) hl2).le).mp (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq1).1).1
    have hq2_gt : u m₂ * L2 < (q : ℝ) := (Finset.mem_filter.mp hq2).2
    have hq2_le : (q : ℝ) ≤ u (m₂ + 1) * L2 := (Nat.le_floor_iff
      (mul_pos (hu_pos (m₂ + 1)) hl2).le).mp (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq2).1).1
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hm12 : m₁ + 1 ≤ m₂ := h12
      have hu12 : u (m₁ + 1) ≤ u m₂ := by dsimp [u]; gcongr
      linarith [mul_le_mul_of_nonneg_right hu12 hl2.le]
    · have hm21 : m₂ + 1 ≤ m₁ := h21
      have hu21 : u (m₂ + 1) ≤ u m₁ := by dsimp [u]; gcongr
      linarith [mul_le_mul_of_nonneg_right hu21 hl2.le]
  have hSm_card : ∀ m ∈ Finset.range M, (Sm m).card =
      Nat.primeCounting ⌊u (m + 1) * L2⌋₊ - Nat.primeCounting ⌊u m * L2⌋₊ := fun m hm ↦ by
    have heq_set : Sm m = Nat.primesLE ⌊u (m + 1) * L2⌋₊ \ Nat.primesLE ⌊u m * L2⌋₊ := by
      ext q
      simp only [Sm, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hq1, hqp⟩, hgt⟩
        refine ⟨⟨hq1, hqp⟩, fun hle ↦ ?_⟩
        have : (q : ℝ) ≤ ⌊u m * L2⌋₊ := by exact_mod_cast hle.1
        have : (⌊u m * L2⌋₊ : ℝ) ≤ u m * L2 := Nat.floor_le (mul_pos (hu_pos m) hl2).le
        linarith
      · rintro ⟨⟨hq1, hqp⟩, hn⟩
        refine ⟨⟨hq1, hqp⟩, ?_⟩
        have hq_not_le : ¬ q ≤ ⌊u m * L2⌋₊ := fun hle ↦ hn ⟨hle, hqp⟩
        exact (Nat.floor_lt (mul_pos (hu_pos m) hl2).le).mp (Nat.lt_of_not_le hq_not_le)
    have hsub : Nat.primesLE ⌊u m * L2⌋₊ ⊆ Nat.primesLE ⌊u (m + 1) * L2⌋₊ := fun q hq ↦
      Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right
        (by linarith [hu_step m, show (0 : ℝ) ≤ (β - α) / M by positivity]) hl2.le)) hq
    rw [heq_set, Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hSm_sum_err :
      |(L3 / L2) * (∑ q ∈ S_gt, g (L2 / (q : ℝ))) -
          ∑ m ∈ Finset.range M, h (u m) * (u (m + 1) - u m)| ≤
        2 * δ₀ * (β - α) + ε / 4 := by
    rw [hSgt_part, Finset.sum_biUnion hSm_disj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ Finset.range M,
        |(L3 / L2) * (∑ q ∈ Sm m, g (L2 / (q : ℝ))) - h (u m) * (u (m + 1) - u m)| ≤
          δ₀ * (2 * (u (m + 1) - u m)) + ε / (4 * (M : ℝ)) := fun m hm ↦ by
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hcard_cast := hSm_card m hm
      have hcard_real : ((Sm m).card : ℝ) =
          (Nat.primeCounting ⌊u (m + 1) * L2⌋₊ : ℝ) -
            (Nat.primeCounting ⌊u m * L2⌋₊ : ℝ) := by
        have hle_cnt : Nat.primeCounting ⌊u m * L2⌋₊ ≤ Nat.primeCounting ⌊u (m + 1) * L2⌋₊ :=
          Nat.monotone_primeCounting (Nat.floor_mono (mul_le_mul_of_nonneg_right
            (by linarith [hu_step m, show (0 : ℝ) ≤ (β - α) / M by positivity]) hl2.le))
        rw [hcard_cast, Nat.cast_sub hle_cnt]
      have hcard_bd := (hx m hm).1
      have hcard_err := (hx m hm).2
      rw [← hcard_real] at hcard_bd hcard_err
      have hdiff1 : |(L3 / L2) * (∑ q ∈ Sm m, (g (L2 / (q : ℝ)) - h (u m)))| ≤
          δ₀ * (2 * (u (m + 1) - u m)) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hl3.le hl2.le)]
        calc (L3 / L2) * |∑ q ∈ Sm m, (g (L2 / (q : ℝ)) - h (u m))|
            ≤ (L3 / L2) * ∑ q ∈ Sm m, |g (L2 / (q : ℝ)) - h (u m)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hl3.le hl2.le)
          _ ≤ (L3 / L2) * ∑ _q ∈ Sm m, δ₀ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦ ?_)
                (div_nonneg hl3.le hl2.le)
              have hq_gt : u m * L2 < (q : ℝ) := (Finset.mem_filter.mp hq).2
              have hq_le : (q : ℝ) ≤ u (m + 1) * L2 := (Nat.le_floor_iff
                (mul_pos (hu_pos (m + 1)) hl2).le).mp
                (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).1
              have hq_mem : (q : ℝ) / L2 ∈ Set.Icc α β :=
                ⟨(hu_mem m hm_lt.le).1.trans ((lt_div_iff₀ hl2).mpr hq_gt).le,
                  ((div_le_iff₀ hl2).mpr hq_le).trans (hu_mem (m + 1) hm_lt).2⟩
              have hdist : dist ((q : ℝ) / L2) (u m) < η := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((lt_div_iff₀ hl2).mpr hq_gt).le)]
                have hq_div_le : (q : ℝ) / L2 ≤ u (m + 1) := (div_le_iff₀ hl2).mpr hq_le
                exact (sub_le_sub_right hq_div_le (u m)).trans_lt (by rw [hu_step]; exact hM_step)
              simpa [h, one_div, inv_div, Real.dist_eq] using
                (hη ((q : ℝ) / L2) hq_mem (u m) (hu_mem m hm_lt.le) hdist).le
          _ = δ₀ * ((L3 / L2) * ((Sm m).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ δ₀ * (2 * (u (m + 1) - u m)) := mul_le_mul_of_nonneg_left hcard_bd hδ₀.le
      have hcard_err' : |h (u m) * ((L3 / L2) * ((Sm m).card : ℝ) - (u (m + 1) - u m))| ≤
          ε / (4 * (M : ℝ)) := by
        rw [abs_mul]; exact hcard_err
      have hsplit : (L3 / L2) * (∑ q ∈ Sm m, g (L2 / (q : ℝ))) - h (u m) * (u (m + 1) - u m) =
          (L3 / L2) * (∑ q ∈ Sm m, (g (L2 / (q : ℝ)) - h (u m))) +
            h (u m) * ((L3 / L2) * ((Sm m).card : ℝ) - (u (m + 1) - u m)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hdiff1 hcard_err')
    calc ∑ m ∈ Finset.range M,
          |(L3 / L2) * (∑ q ∈ Sm m, g (L2 / (q : ℝ))) - h (u m) * (u (m + 1) - u m)|
        ≤ ∑ m ∈ Finset.range M, (δ₀ * (2 * (u (m + 1) - u m)) + ε / (4 * (M : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = 2 * δ₀ * (∑ m ∈ Finset.range M, (u (m + 1) - u m)) +
            (M : ℝ) * (ε / (4 * (M : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : ∑ m ∈ Finset.range M, δ₀ * (2 * (u (m + 1) - u m)) =
              2 * δ₀ * ∑ m ∈ Finset.range M, (u (m + 1) - u m) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this]
      _ = 2 * δ₀ * (β - α) + ε / 4 := by
          rw [Finset.sum_range_sub u M, huM, hu0]
          have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  have hsum_split : (L3 / L2) * (∑ q ∈ S_all, g (L2 / (q : ℝ))) =
      (L3 / L2) * (∑ q ∈ S_gt, g (L2 / (q : ℝ))) + (L3 / L2) * (∑ q ∈ S_eq, g (L2 / (q : ℝ))) := by
    rw [hS_part, Finset.sum_union hS_disj, mul_add]
  have htri : |(L3 / L2) * (∑ q ∈ S_all, g (L2 / (q : ℝ))) - (∫ t in α..β, h t)| ≤
      (L3 / L2) * |∑ q ∈ S_eq, g (L2 / (q : ℝ))| +
        |(L3 / L2) * (∑ q ∈ S_gt, g (L2 / (q : ℝ))) -
          ∑ m ∈ Finset.range M, h (u m) * (u (m + 1) - u m)| +
        |(∫ t in α..β, h t) - ∑ m ∈ Finset.range M, h (u m) * (u (m + 1) - u m)| := by
    let A := (L3 / L2) * ∑ q ∈ S_gt, g (L2 / (q : ℝ))
    let B := (L3 / L2) * ∑ q ∈ S_eq, g (L2 / (q : ℝ))
    let R := ∑ m ∈ Finset.range M, h (u m) * (u (m + 1) - u m)
    let I := ∫ t in α..β, h t
    have h4 : |B| = (L3 / L2) * |∑ q ∈ S_eq, g (L2 / (q : ℝ))| := by
      dsimp [B]; rw [abs_mul, abs_of_nonneg (div_nonneg hl3.le hl2.le)]
    have h_ab : |A + B - I| ≤ |(A + B - R) - (I - R)| := by
      rw [show (A + B - R) - (I - R) = A + B - I by ring]
    have h_tri1 := abs_sub (A + B - R) (I - R)
    have h_tri2 := abs_add_le B (A - R)
    rw [show B + (A - R) = A + B - R by ring] at h_tri2
    rw [hsum_split]
    change |A + B - I| ≤ (L3 / L2) * |∑ q ∈ S_eq, g (L2 / (q : ℝ))| + |A - R| + |I - R|
    linarith
  have hδ_lt : 3 * δ₀ * (β - α) < ε / 2 := by
    dsimp [δ₀]
    have hpos_den : 0 < 6 * (β - α) + 1 := by positivity
    rw [show 3 * (ε / (6 * (β - α) + 1)) * (β - α) =
        ε * (3 * (β - α)) / (6 * (β - α) + 1) by ring, div_lt_div_iff₀ hpos_den (by norm_num)]
    nlinarith
  have htot := htri.trans (add_le_add (add_le_add hSeq_bd hSm_sum_err) hint_approx)
  linarith

end PNTPartialSummation

end ProbabilityTheory

end
