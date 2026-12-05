module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, "A Critical-Scale
   Extension of Zhizhiashvili's Theorem for Rectangular Fourier Series", arXiv:2606.21637,
   https://arxiv.org/abs/2606.21637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21637.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Endpoint Smoothness Classes, Recovery of Zhizhiashvili's Theorem, and Gap Separation

This module formalizes the smoothness-class implications and strict endpoint separation remarks
from Ushangi Goginava, *A Critical-Scale Extension of Zhizhiashvili's Theorem for Rectangular
Fourier Series* (`arXiv:2606.21637`), together with an explicit continuous `L²(𝕋^d)` witness
lying in the strict endpoint gap:

* `Papers.arxiv_2606_21637.zhizhiashvili_implies_dini`: proves that Zhizhiashvili's classical
  modulus condition `ω_2(f, δ) = O((log(1/δ))^{-β})` with `β > d / 2` implies the endpoint Dini
  condition `∫_0^η ω_2(f, t)^2 (log(e/t))^{d-1} dt / t < ∞` (`eq:main-dini`).
* `Papers.arxiv_2606_21637.double_log_implies_dini`: proves that the double-logarithmic critical
  condition `ω_2(f, δ) = O((log(e/δ))^{-d/2} (log log(e^e/δ))^{-1/2 - γ})` with `γ > 0` implies
  the endpoint Dini condition (`eq:double-log-assumption` ⇒ `eq:main-dini`).
* `Papers.arxiv_2606_21637.not_isBigO_double_log_rpow`: proves that the double-logarithmic
  modulus scale is strictly slower than `(log(1/δ))^{-d/2 - ε}` for every `ε > 0`.
* `Papers.arxiv_2606_21637.endpointGapWitness`: a continuous (hence `L²(𝕋^d)`) lacunary
  Fourier series satisfying the double-logarithmic critical condition for any `γ > 0` while
  failing Zhizhiashvili's condition for every `β > d / 2`.

All proofs rest on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21637

open AddCircle Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

local instance instFactTwoPiPosEndpoint : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-! ### 1. Logarithm Bounds and Improper Integral Helpers -/

private lemma exp_one_lt_four_ep : Real.exp 1 < 4 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), exp_one_lt_four_ep]
  have := Real.log_lt_log (Real.exp_pos _) hlt
  rwa [Real.log_exp] at this

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have := Real.log_lt_log (by norm_num) h2e
  rwa [Real.log_exp] at this

private lemma log_exp_div_gt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 < Real.log (Real.exp 1 / t) := by
  have h1 : Real.exp 1 < Real.exp 1 / t := (lt_div_iff₀ ht0).mpr (by nlinarith [Real.exp_pos 1])
  have := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at this

private lemma log_exp_exp_div_gt_exp_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp 1 < Real.log (Real.exp (Real.exp 1) / t) := by
  have h1 : Real.exp (Real.exp 1) < Real.exp (Real.exp 1) / t :=
    (lt_div_iff₀ ht0).mpr (by nlinarith [Real.exp_pos (Real.exp 1)])
  have := Real.log_lt_log (Real.exp_pos (Real.exp 1)) h1
  rwa [Real.log_exp] at this

private lemma log_log_exp_exp_div_gt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 < Real.log (Real.log (Real.exp (Real.exp 1) / t)) := by
  have := Real.log_lt_log (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one ht0 ht1)
  rwa [Real.log_exp] at this

private lemma hasDerivAt_log_exp_div {c t : ℝ} (hc : 0 < c) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (c / x)) (-t⁻¹) t := by
  have hinv : HasDerivAt (fun x : ℝ ↦ c / x) (c * (-(t ^ 2)⁻¹)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ht).const_mul c
  have hlog := hinv.log (div_ne_zero hc.ne' ht)
  have hslope : c * (-(t ^ 2)⁻¹) / (c / t) = -t⁻¹ := by field_simp [hc.ne', ht]
  rwa [hslope] at hlog

private lemma integrableOn_Ioo_of_hasDerivAt {g F : ℝ → ℝ} {η : ℝ} (hη0 : 0 < η)
    (hg_cont : ∀ a ∈ Set.Ioo 0 η, ContinuousOn g (Set.Icc a η))
    (hg_nn : ∀ t ∈ Set.Ioc 0 η, 0 ≤ g t)
    (hF_deriv : ∀ a ∈ Set.Ioo 0 η, ∀ t ∈ Set.Icc a η, HasDerivAt F (g t) t)
    (hF_nn : ∀ t ∈ Set.Ioo 0 η, 0 ≤ F t) :
    IntegrableOn g (Set.Ioo 0 η) volume := by
  let a : ℕ → ℝ := fun n ↦ η / ((n : ℝ) + 2)
  have ha_mem (n : ℕ) : a n ∈ Set.Ioo 0 η := by
    refine ⟨by positivity, ?_⟩
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hfi (n : ℕ) : IntegrableOn g (Set.Ioc (a n) η) volume :=
    (hg_cont (a n) (ha_mem n)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hbound (n : ℕ) : (∫ t in Set.Ioc (a n) η, ‖g t‖) ≤ F η := by
    have ha0 : 0 < a n := (ha_mem n).1
    have ha_lt : a n < η := (ha_mem n).2
    have hnorm_eq : (∫ t in Set.Ioc (a n) η, ‖g t‖) = ∫ t in (a n)..η, g t := by
      rw [intervalIntegral.integral_of_le ha_lt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        Real.norm_of_nonneg (hg_nn t ⟨lt_of_lt_of_le ha0 ht.1.le, ht.2⟩)
    have hderiv : ∀ t ∈ Set.uIcc (a n) η, HasDerivAt F (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le ha_lt.le] at ht
      exact hF_deriv (a n) (ha_mem n) t ht
    have hint : IntervalIntegrable g volume (a n) η :=
      (hg_cont (a n) (ha_mem n)).intervalIntegrable_of_Icc ha_lt.le
    rw [hnorm_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    linarith [hF_nn (a n) (ha_mem n)]
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [a, div_eq_mul_inv] using tendsto_const_nhds.mul hadd.inv_tendsto_atTop
  exact (MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    hfi ha_tendsto (Eventually.of_forall hbound)).mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_log_rpow_div {η p : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp : p < -1) :
    IntegrableOn (fun t : ℝ ↦ (Real.log (Real.exp 1 / t)) ^ p / t) (Set.Ioo 0 η) volume := by
  let g : ℝ → ℝ := fun t ↦ (Real.log (Real.exp 1 / t)) ^ p / t
  let F : ℝ → ℝ := fun t ↦ (Real.log (Real.exp 1 / t)) ^ (p + 1) / (-(p + 1))
  have hden_pos : 0 < -(p + 1) := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  refine integrableOn_Ioo_of_hasDerivAt (g := g) (F := F) hη0 ?_ ?_ ?_ ?_
  · intro a ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
    have hlog_pos : 0 < Real.log (Real.exp 1 / t) :=
      zero_lt_one.trans (log_exp_div_gt_one ht0 (lt_of_le_of_lt ht.2 hη1))
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ continuousAt_id ht0.ne')
    exact (ContinuousAt.log (continuousAt_const.div continuousAt_id ht0.ne')
      (div_ne_zero (Real.exp_pos 1).ne' ht0.ne')).rpow continuousAt_const (Or.inl hlog_pos.ne')
  · intro t ht
    have hlog_pos : 0 < Real.log (Real.exp 1 / t) :=
      zero_lt_one.trans (log_exp_div_gt_one ht.1 (ht.2.trans_lt hη1))
    dsimp [g]; exact div_nonneg (Real.rpow_nonneg hlog_pos.le _) ht.1.le
  · intro a ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
    have hlog_pos : 0 < Real.log (Real.exp 1 / t) :=
      zero_lt_one.trans (log_exp_div_gt_one ht0 (lt_of_le_of_lt ht.2 hη1))
    have hL := hasDerivAt_log_exp_div (Real.exp_pos 1) ht0.ne'
    have hrpow := (hL.rpow_const (p := p + 1) (Or.inl hlog_pos.ne')).div_const (-(p + 1))
    have hslope : (-t⁻¹ * (p + 1) * (Real.log (Real.exp 1 / t)) ^ (p + 1 - 1)) /
        (-(p + 1)) = g t := by
      rw [show p + 1 - 1 = p by ring]
      dsimp [g]; field_simp [hp1, hden_pos.ne', ht0.ne']
    rwa [hslope] at hrpow
  · intro t ht
    have hlog_pos : 0 < Real.log (Real.exp 1 / t) :=
      zero_lt_one.trans (log_exp_div_gt_one ht.1 (ht.2.trans hη1))
    dsimp [F]; exact div_nonneg (Real.rpow_nonneg hlog_pos.le _) hden_pos.le

private lemma integrableOn_double_log_rpow_div {η γ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hγ : 0 < γ) :
    IntegrableOn (fun t : ℝ ↦
      (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)) /
        (t * Real.log (Real.exp (Real.exp 1) / t))) (Set.Ioo 0 η) volume := by
  let L2 : ℝ → ℝ := fun t ↦ Real.log (Real.exp (Real.exp 1) / t)
  let L3 : ℝ → ℝ := fun t ↦ Real.log (L2 t)
  let g : ℝ → ℝ := fun t ↦ L3 t ^ (-(1 + 2 * γ)) / (t * L2 t)
  let F : ℝ → ℝ := fun t ↦ L3 t ^ (-(2 * γ)) / (2 * γ)
  refine integrableOn_Ioo_of_hasDerivAt (g := g) (F := F) hη0 ?_ ?_ ?_ ?_
  · intro a ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hη1
    have hL2_pos : 0 < L2 t := lt_trans (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one ht0 ht1)
    have hL3_pos : 0 < L3 t := zero_lt_one.trans (log_log_exp_exp_div_gt_one ht0 ht1)
    have hL2_cont : ContinuousAt L2 t :=
      ContinuousAt.log (continuousAt_const.div continuousAt_id ht0.ne')
        (div_ne_zero (Real.exp_pos (Real.exp 1)).ne' ht0.ne')
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div
      ((hL2_cont.log hL2_pos.ne').rpow continuousAt_const (Or.inl hL3_pos.ne'))
      (continuousAt_id.mul hL2_cont) (mul_ne_zero ht0.ne' hL2_pos.ne'))
  · intro t ht
    have ht1 : t < 1 := ht.2.trans_lt hη1
    have hL2_pos : 0 < L2 t := lt_trans (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one ht.1 ht1)
    have hL3_pos : 0 < L3 t := zero_lt_one.trans (log_log_exp_exp_div_gt_one ht.1 ht1)
    dsimp [g]; exact div_nonneg (Real.rpow_nonneg hL3_pos.le _) (mul_nonneg ht.1.le hL2_pos.le)
  · intro a ha t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hη1
    have hL2_pos : 0 < L2 t := lt_trans (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one ht0 ht1)
    have hL3_pos : 0 < L3 t := zero_lt_one.trans (log_log_exp_exp_div_gt_one ht0 ht1)
    have hL3 : HasDerivAt L3 (-(t * L2 t)⁻¹) t := by
      have h1 := (hasDerivAt_log_exp_div (Real.exp_pos (Real.exp 1)) ht0.ne').log hL2_pos.ne'
      have hslope : -t⁻¹ / L2 t = -(t * L2 t)⁻¹ := by field_simp [ht0.ne', hL2_pos.ne']
      rwa [hslope] at h1
    have hrpow := (hL3.rpow_const (p := -(2 * γ)) (Or.inl hL3_pos.ne')).div_const (2 * γ)
    have hslope : (-(t * L2 t)⁻¹ * (-(2 * γ)) * L3 t ^ (-(2 * γ) - 1)) / (2 * γ) = g t := by
      rw [show -(2 * γ) - 1 = -(1 + 2 * γ) by ring]
      dsimp [g]; field_simp [hγ.ne', ht0.ne', hL2_pos.ne']
    rwa [hslope] at hrpow
  · intro t ht
    have hL3_pos : 0 < L3 t :=
      zero_lt_one.trans (log_log_exp_exp_div_gt_one ht.1 (ht.2.trans hη1))
    dsimp [F]; positivity

private lemma aesm_dini_integrand {d : ℕ} {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) (η : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
      (volume.restrict (Set.Ioo 0 η)) := by
  have hm : Measurable (fun t : ℝ ↦
      l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) :=
    (((measurable_l2Modulus hf).pow_const 2).mul
      ((Measurable.log (measurable_const.div measurable_id)).pow_const (d - 1))).div measurable_id
  exact hm.aestronglyMeasurable

private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x ^ e) ^ 2 = x ^ (2 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]

private lemma rpow_neg_le_mul_rpow_neg {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 ≤ p) (hbc : b ≤ c * a) :
    a ^ (-p) ≤ c ^ p * b ^ (-p) := by
  have hle := Real.rpow_le_rpow_of_nonpos hb hbc (neg_nonpos.mpr hp)
  rw [Real.mul_rpow hc.le ha.le] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc.le p)
  have hcancel : c ^ p * c ^ (-p) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  calc a ^ (-p) = (c ^ p * c ^ (-p)) * a ^ (-p) := by rw [hcancel, one_mul]
    _ = c ^ p * (c ^ (-p) * a ^ (-p)) := by ring
    _ ≤ c ^ p * b ^ (-p) := hmul

private lemma sqrt_rpow_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) (γ : ℝ) :
    Real.sqrt (a ^ (-(d : ℝ)) * b ^ (-(1 + 2 * γ))) =
      a ^ (-((d : ℝ) / 2)) * b ^ (-(1 / 2 : ℝ) - γ) := by
  rw [Real.sqrt_mul (Real.rpow_nonneg ha _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  congr 1 <;> [congr 1; congr 1] <;> ring

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_of_continuous {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∑ i ∈ s, ∫ t in a..b, f i t = ∫ t in a..b, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_s : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [ih hf_s, intervalIntegral.integral_add
      ((hf i (Finset.mem_insert_self i s)).intervalIntegrable a b)
      ((continuous_finset_sum' s hf_s).intervalIntegrable a b)]

/-! ### 2. Classical Zhizhiashvili and Double-Logarithmic Imply Endpoint Dini -/

/-- **Classical Zhizhiashvili criterion implies endpoint Dini** (`eq:zhizhiashvili-classical` ⇒
`eq:main-dini`): if `d ≥ 2`, `f ∈ L²(𝕋^d)`, `β > d / 2`, and
`ω_2(f, δ) = O((log(1/δ))^{-β})` as `δ → 0+`, then there exists `η ∈ (0, 1)` such that
`∫_0^η ω_2(f, t)^2 (log(e/t))^{d-1} dt / t < ∞`. -/
theorem zhizhiashvili_implies_dini {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {β : ℝ} (hβ : (d : ℝ) / 2 < β)
    (hzh : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
      (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β))) :
    ∃ η : ℝ, η ∈ Set.Ioo (0 : ℝ) 1 ∧
      IntegrableOn (fun t : ℝ ↦
        l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
        (Set.Ioo 0 η) volume := by
  rw [Asymptotics.isBigO_iff] at hzh
  obtain ⟨C, hC⟩ := hzh
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hC
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by norm_num)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  have hη1 : η < 1 := hη_half.trans_lt (by norm_num)
  have hη_lt_η₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀_pos)
  refine ⟨η, ⟨hη_pos, hη1⟩, ?_⟩
  let K : ℝ := 1 + (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_pos : 0 < K := by positivity
  let C' : ℝ := max C 0
  let M : ℝ := C' ^ 2 * K ^ (2 * β)
  have hg_int : IntegrableOn (fun t : ℝ ↦
      (Real.log (Real.exp 1 / t)) ^ ((d : ℝ) - 1 - 2 * β) / t) (Set.Ioo 0 η) volume :=
    integrableOn_log_rpow_div hη_pos hη1 (by linarith)
  refine (hg_int.const_mul M).mono' (aesm_dini_integrand hf η) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := (ht.2.trans_le hη_half).trans (by norm_num)
  have hlog1t_gt : Real.log 2 < Real.log (1 / t) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ ht0).mpr (by linarith [ht.2.trans_le hη_half]))
  have hlog1t_pos : 0 < Real.log (1 / t) := hlog2_pos.trans hlog1t_gt
  have hlog_et_pos : 0 < Real.log (Real.exp 1 / t) :=
    zero_lt_one.trans (log_exp_div_gt_one ht0 ht1)
  have hlog_et_le : Real.log (Real.exp 1 / t) ≤ K * Real.log (1 / t) := by
    have heq : Real.log (Real.exp 1 / t) = 1 + Real.log (1 / t) := by
      rw [show Real.exp 1 / t = Real.exp 1 * (1 / t) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (one_div_ne_zero ht0.ne'), Real.log_exp]
    have h1 : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (1 / t) := by
      calc (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2_pos.ne').symm
        _ ≤ (Real.log 2)⁻¹ * Real.log (1 / t) :=
          mul_le_mul_of_nonneg_left hlog1t_gt.le (inv_nonneg.mpr hlog2_pos.le)
    rw [heq]; dsimp [K]; linarith
  have hbig := hη₀ (show dist t 0 < η₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht.2.trans hη_lt_η₀) ht.1
  have hrpow_pos : 0 < (Real.log (1 / t)) ^ (-β) := Real.rpow_pos_of_pos hlog1t_pos (-β)
  rw [Real.norm_of_nonneg (l2Modulus_nonneg f t), Real.norm_of_nonneg hrpow_pos.le] at hbig
  have hmod_le : l2Modulus f t ≤ C' * (Real.log (1 / t)) ^ (-β) :=
    hbig.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow_pos.le)
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ
  have hsq_le : l2Modulus f t ^ 2 ≤ C' ^ 2 * (Real.log (1 / t)) ^ (-2 * β) := by
    have hsq := pow_le_pow_left₀ (l2Modulus_nonneg f t) hmod_le 2
    rw [mul_pow, rpow_sq_eq hlog1t_pos.le, show 2 * (-β) = -2 * β by ring] at hsq
    exact hsq
  have hrpow_comp : (Real.log (1 / t)) ^ (-(2 * β)) ≤
      K ^ (2 * β) * (Real.log (Real.exp 1 / t)) ^ (-(2 * β)) :=
    rpow_neg_le_mul_rpow_neg hlog1t_pos hlog_et_pos hK_pos (by positivity) hlog_et_le
  rw [show -(2 * β) = -2 * β by ring] at hrpow_comp
  have hcomb : (Real.log (Real.exp 1 / t)) ^ (-2 * β) * (Real.log (Real.exp 1 / t)) ^ (d - 1) =
      (Real.log (Real.exp 1 / t)) ^ ((d : ℝ) - 1 - 2 * β) := by
    rw [← Real.rpow_natCast (Real.log (Real.exp 1 / t)) (d - 1), ← Real.rpow_add hlog_et_pos,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    congr 1; ring
  rw [Real.norm_of_nonneg (by positivity)]
  calc l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
      ≤ (C' ^ 2 * (Real.log (1 / t)) ^ (-2 * β)) * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by
        gcongr
    _ ≤ (C' ^ 2 * (K ^ (2 * β) * (Real.log (Real.exp 1 / t)) ^ (-2 * β))) *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by gcongr
    _ = M * ((Real.log (Real.exp 1 / t)) ^ (-2 * β) *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t) := by dsimp [M]; ring
    _ = M * ((Real.log (Real.exp 1 / t)) ^ ((d : ℝ) - 1 - 2 * β) / t) := by rw [hcomb]

private lemma log_exp_exp_div_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (Real.exp (Real.exp 1) / t) ≤ Real.exp 1 * Real.log (Real.exp 1 / t) := by
  have hexp : Real.exp (Real.exp 1) / t = Real.exp (Real.exp 1 - 1) * (Real.exp 1 / t) := by
    rw [← mul_div_assoc, ← Real.exp_add, show Real.exp 1 - 1 + 1 = Real.exp 1 by ring]
  rw [hexp, Real.log_mul (Real.exp_pos _).ne' (div_pos (Real.exp_pos 1) ht0).ne', Real.log_exp]
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  linarith [le_mul_of_one_le_right he1 (log_exp_div_gt_one ht0 ht1).le]

/-- **Double-logarithmic critical smoothness implies endpoint Dini** (`eq:double-log-assumption` ⇒
`eq:main-dini`): if `d ≥ 2`, `f ∈ L²(𝕋^d)`, `γ > 0`, and
`ω_2(f, δ) = O((log(e/δ))^{-d/2} (log log(e^e/δ))^{-1/2 - γ})` as `δ → 0+`, then there exists
`η ∈ (0, 1)` such that `∫_0^η ω_2(f, t)^2 (log(e/t))^{d-1} dt / t < ∞`. -/
theorem double_log_implies_dini {d : ℕ} (hd : 2 ≤ d) {f : TwoPiTorus d → ℂ}
    (hf : MemLp f 2 (haarTwoPiTorus d)) {γ : ℝ} (hγ : 0 < γ)
    (hdl : Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus f)
      (fun δ : ℝ ↦
        (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ))) :
    ∃ η : ℝ, η ∈ Set.Ioo (0 : ℝ) 1 ∧
      IntegrableOn (fun t : ℝ ↦
        l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t)
        (Set.Ioo 0 η) volume := by
  rw [Asymptotics.isBigO_iff] at hdl
  obtain ⟨C, hC⟩ := hdl
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hC
  let η : ℝ := min (η₀ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_lt_η₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀_pos)
  refine ⟨η, ⟨hη_pos, hη1⟩, ?_⟩
  let C' : ℝ := max C 0
  let M : ℝ := C' ^ 2 * Real.exp 1
  have hg_int : IntegrableOn (fun t : ℝ ↦
      (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)) /
        (t * Real.log (Real.exp (Real.exp 1) / t))) (Set.Ioo 0 η) volume :=
    integrableOn_double_log_rpow_div hη_pos hη1 hγ
  refine (hg_int.const_mul M).mono' (aesm_dini_integrand hf η) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.trans hη1
  have hL1_pos : 0 < Real.log (Real.exp 1 / t) := zero_lt_one.trans (log_exp_div_gt_one ht0 ht1)
  have hL2_pos : 0 < Real.log (Real.exp (Real.exp 1) / t) :=
    lt_trans (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one ht0 ht1)
  have hL3_pos : 0 < Real.log (Real.log (Real.exp (Real.exp 1) / t)) :=
    zero_lt_one.trans (log_log_exp_exp_div_gt_one ht0 ht1)
  have hbig := hη₀ (show dist t 0 < η₀ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht.2.trans hη_lt_η₀) ht.1
  have hrhs_pos : 0 < (Real.log (Real.exp 1 / t)) ^ (-((d : ℝ) / 2)) *
      (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 / 2 : ℝ) - γ) := by positivity
  rw [Real.norm_of_nonneg (l2Modulus_nonneg f t), Real.norm_of_nonneg hrhs_pos.le] at hbig
  have hmod_le : l2Modulus f t ≤ C' * ((Real.log (Real.exp 1 / t)) ^ (-((d : ℝ) / 2)) *
      (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 / 2 : ℝ) - γ)) :=
    hbig.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrhs_pos.le)
  have hsq_le : l2Modulus f t ^ 2 ≤ C' ^ 2 *
      ((Real.log (Real.exp 1 / t)) ^ (-(d : ℝ)) *
        (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ))) := by
    have hsq := pow_le_pow_left₀ (l2Modulus_nonneg f t) hmod_le 2
    rw [mul_pow, mul_pow, rpow_sq_eq hL1_pos.le, rpow_sq_eq hL3_pos.le,
      show 2 * (-((d : ℝ) / 2)) = -(d : ℝ) by ring,
      show 2 * (-(1 / 2 : ℝ) - γ) = -(1 + 2 * γ) by ring] at hsq
    exact hsq
  have hL1_inv_le : (Real.log (Real.exp 1 / t))⁻¹ ≤
      Real.exp 1 / Real.log (Real.exp (Real.exp 1) / t) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hL1_pos hL2_pos, one_mul]
    exact log_exp_exp_div_le ht0 ht1
  have hL1_pow : (Real.log (Real.exp 1 / t)) ^ (-(d : ℝ)) *
      (Real.log (Real.exp 1 / t)) ^ (d - 1) = (Real.log (Real.exp 1 / t))⁻¹ := by
    rw [← Real.rpow_natCast (Real.log (Real.exp 1 / t)) (d - 1), ← Real.rpow_add hL1_pos,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, show -(d : ℝ) + ((d : ℝ) - 1) = -1 by ring,
      Real.rpow_neg_one]
  rw [Real.norm_of_nonneg (by positivity)]
  calc l2Modulus f t ^ 2 * (Real.log (Real.exp 1 / t)) ^ (d - 1) / t
      ≤ (C' ^ 2 * ((Real.log (Real.exp 1 / t)) ^ (-(d : ℝ)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)))) *
          (Real.log (Real.exp 1 / t)) ^ (d - 1) / t := by gcongr
    _ = C' ^ 2 * ((Real.log (Real.exp 1 / t))⁻¹ *
          (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)) / t) := by
        rw [← hL1_pow]; ring
    _ ≤ C' ^ 2 * ((Real.exp 1 / Real.log (Real.exp (Real.exp 1) / t)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)) / t) := by gcongr
    _ = M * ((Real.log (Real.log (Real.exp (Real.exp 1) / t))) ^ (-(1 + 2 * γ)) /
          (t * Real.log (Real.exp (Real.exp 1) / t))) := by dsimp [M]; ring

/-! ### 3. Strict Separation of the Double-Logarithmic Scale from Zhizhiashvili's Scale -/

/-- **Strict endpoint scale separation**: for any `d : ℕ`, `γ > 0`, and `ε > 0`, the
double-logarithmic modulus profile `(log(e/δ))^{-d/2} (log log(e^e/δ))^{-1/2 - γ}` is not
`O((log(1/δ))^{-d/2 - ε})` as `δ → 0+`. -/
theorem not_isBigO_double_log_rpow (d : ℕ) {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun δ : ℝ ↦
        (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ))
      (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-((d : ℝ) / 2) - ε)) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
  obtain ⟨η, hη_pos, hη⟩ := hC
  let C' : ℝ := max C 1
  let c₀ : ℝ := (2 : ℝ) ^ (-((d : ℝ) / 2)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) - γ)
  let r : ℝ := ε / (2 * (1 / 2 + γ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hr_pos : 0 < r := by positivity
  have hlog_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ r := by
    filter_upwards [(_root_.isLittleO_log_rpow_atTop hr_pos).bound zero_lt_one,
      eventually_gt_atTop (1 : ℝ)] with x hx hx1
    simpa [Real.norm_of_nonneg (Real.log_pos hx1).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hx1).le r), one_mul] using hx
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hlog_ev
  let δ : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) + 4))
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h_large : ∀ᶠ n : ℕ in atTop,
      δ n < η ∧ Real.exp 1 ≤ (n : ℝ) + 4 ∧ X₀ ≤ (n : ℝ) + 4 ∧
        C' < c₀ * ((n : ℝ) + 4) ^ (ε / 2) := by
    refine (hδ_tendsto.eventually (gt_mem_nhds hη_pos)).and
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop
        (Real.exp 1)).and
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop X₀).and
        ((Tendsto.const_mul_atTop hc₀_pos ((tendsto_rpow_atTop (half_pos hε)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).eventually_gt_atTop C')))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := h_large.exists
  let x : ℝ := (n : ℝ) + 4
  have hx4 : 4 ≤ x := by dsimp [x]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hx_pos : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_four_ep.trans_le hx4)
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  have h1d : Real.log (1 / δ n) = x := by
    rw [show 1 / δ n = Real.exp x by dsimp [δ, x]; rw [one_div, ← Real.exp_neg, neg_neg],
      Real.log_exp]
  have hed : Real.log (Real.exp 1 / δ n) = x + 1 := by
    rw [show Real.exp 1 / δ n = Real.exp (x + 1) by
      dsimp [δ, x]; rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 1; ring, Real.log_exp]
  have heed : Real.log (Real.exp (Real.exp 1) / δ n) = x + Real.exp 1 := by
    rw [show Real.exp (Real.exp 1) / δ n = Real.exp (x + Real.exp 1) by
      dsimp [δ, x]; rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 1; ring, Real.log_exp]
  have hbound := hη (show dist (δ n) 0 < η by
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]; exact hn1) (Real.exp_pos _)
  have hlog_xexp_pos : 0 < Real.log (x + Real.exp 1) :=
    Real.log_pos (by linarith [Real.exp_pos 1])
  rw [h1d, hed, heed, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    at hbound
  have hbound' : (x + 1) ^ (-((d : ℝ) / 2)) *
      (Real.log (x + Real.exp 1)) ^ (-(1 / 2 : ℝ) - γ) ≤ C' * x ^ (-((d : ℝ) / 2) - ε) :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hpow1_ge : (2 : ℝ) ^ (-((d : ℝ) / 2)) * x ^ (-((d : ℝ) / 2)) ≤
      (x + 1) ^ (-((d : ℝ) / 2)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x + 1)
      (by linarith : x + 1 ≤ 2 * x)
      (z := -((d : ℝ) / 2)) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    rwa [Real.mul_rpow (by norm_num) hx_pos.le] at hle
  have hlog_xexp_le : Real.log (x + Real.exp 1) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by positivity : 0 < x + Real.exp 1)
      (by nlinarith : x + Real.exp 1 ≤ x ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hpow2_ge : (2 : ℝ) ^ (-(1 / 2 : ℝ) - γ) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ) ≤
      (Real.log (x + Real.exp 1)) ^ (-(1 / 2 : ℝ) - γ) := by
    have hle := Real.rpow_le_rpow_of_nonpos hlog_xexp_pos hlog_xexp_le
      (z := -(1 / 2 : ℝ) - γ) (by linarith)
    rwa [Real.mul_rpow (by norm_num) hlogx_pos.le] at hle
  have hlow : c₀ * x ^ (-((d : ℝ) / 2)) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ) ≤
      C' * x ^ (-((d : ℝ) / 2) - ε) := by
    have hmul := mul_le_mul hpow1_ge hpow2_ge
      (mul_nonneg (by positivity) (Real.rpow_nonneg hlogx_pos.le _))
      (Real.rpow_nonneg (by positivity) _)
    linarith [show ((2 : ℝ) ^ (-((d : ℝ) / 2)) * x ^ (-((d : ℝ) / 2))) *
      ((2 : ℝ) ^ (-(1 / 2 : ℝ) - γ) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ)) =
      c₀ * x ^ (-((d : ℝ) / 2)) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ) by dsimp [c₀]; ring]
  have hlog_xr : (Real.log x) ^ (1 / 2 + γ) ≤ x ^ (ε / 2) := by
    have h2 := Real.rpow_le_rpow hlogx_pos.le (hX₀ x hn3) (by positivity : 0 ≤ (1 / 2 : ℝ) + γ)
    have h3 : (x ^ r) ^ (1 / 2 + γ) = x ^ (ε / 2) := by
      rw [← Real.rpow_mul hx_pos.le]; congr 1; dsimp [r]; field_simp
    rwa [h3] at h2
  have hscaled := mul_le_mul_of_nonneg_right hlow
    (by positivity : 0 ≤ x ^ ((d : ℝ) / 2 + ε) * (Real.log x) ^ (1 / 2 + γ))
  have hLHS : c₀ * x ^ (-((d : ℝ) / 2)) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ) *
      (x ^ ((d : ℝ) / 2 + ε) * (Real.log x) ^ (1 / 2 + γ)) = c₀ * x ^ ε := by
    have h1 : x ^ (-((d : ℝ) / 2)) * x ^ ((d : ℝ) / 2 + ε) = x ^ ε := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have h2 : (Real.log x) ^ (-(1 / 2 : ℝ) - γ) * (Real.log x) ^ (1 / 2 + γ) = 1 := by
      rw [← Real.rpow_add hlogx_pos, show -(1 / 2 : ℝ) - γ + (1 / 2 + γ) = 0 by ring,
        Real.rpow_zero]
    calc c₀ * x ^ (-((d : ℝ) / 2)) * (Real.log x) ^ (-(1 / 2 : ℝ) - γ) *
          (x ^ ((d : ℝ) / 2 + ε) * (Real.log x) ^ (1 / 2 + γ))
        = c₀ * (x ^ (-((d : ℝ) / 2)) * x ^ ((d : ℝ) / 2 + ε)) *
            ((Real.log x) ^ (-(1 / 2 : ℝ) - γ) * (Real.log x) ^ (1 / 2 + γ)) := by ring
      _ = c₀ * x ^ ε := by rw [h1, h2, mul_one]
  have hRHS : C' * x ^ (-((d : ℝ) / 2) - ε) *
      (x ^ ((d : ℝ) / 2 + ε) * (Real.log x) ^ (1 / 2 + γ)) =
      C' * (Real.log x) ^ (1 / 2 + γ) := by
    have h1 : x ^ (-((d : ℝ) / 2) - ε) * x ^ ((d : ℝ) / 2 + ε) = 1 := by
      rw [← Real.rpow_add hx_pos, show -((d : ℝ) / 2) - ε + ((d : ℝ) / 2 + ε) = 0 by ring,
        Real.rpow_zero]
    calc C' * x ^ (-((d : ℝ) / 2) - ε) *
          (x ^ ((d : ℝ) / 2 + ε) * (Real.log x) ^ (1 / 2 + γ))
        = C' * (x ^ (-((d : ℝ) / 2) - ε) * x ^ ((d : ℝ) / 2 + ε)) *
            (Real.log x) ^ (1 / 2 + γ) := by ring
      _ = C' * (Real.log x) ^ (1 / 2 + γ) := by rw [h1, mul_one]
  rw [hLHS, hRHS] at hscaled
  have hcomb : c₀ * x ^ ε ≤ C' * x ^ (ε / 2) :=
    hscaled.trans (mul_le_mul_of_nonneg_left hlog_xr (by positivity))
  have hxeps_pos : 0 < x ^ (ε / 2) := Real.rpow_pos_of_pos hx_pos (ε / 2)
  have hdiv := mul_le_mul_of_nonneg_right hcomb (inv_nonneg.mpr hxeps_pos.le)
  have hcancel1 : c₀ * x ^ ε * (x ^ (ε / 2))⁻¹ = c₀ * x ^ (ε / 2) := by
    have heq : x ^ ε = x ^ (ε / 2) * x ^ (ε / 2) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [heq]; field_simp [hxeps_pos.ne']
  rw [hcancel1, mul_inv_cancel_right₀ hxeps_pos.ne'] at hdiv
  linarith

/-! ### 4. Concrete Genuine `L²(𝕋^d)` Witness in the Strict Endpoint Gap -/

/-- Lacunary Fourier coefficient sequence `(n + 2)^{-(d + 1)/2} (log(n + 2))^{-1/2 - γ}` for the
strict endpoint gap witness. -/
def endpointCoeff (d : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) *
    (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ)

/-- Function-level definitional formula for `endpointCoeff`. -/
theorem endpointCoeff_def (d : ℕ) (γ : ℝ) :
    endpointCoeff d γ = fun n : ℕ ↦
      ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) *
        (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ) := by
  rfl

/-- Pointwise evaluation formula for `endpointCoeff`. -/
@[simp] theorem endpointCoeff_apply (d : ℕ) (γ : ℝ) (n : ℕ) :
    endpointCoeff d γ n =
      ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) *
        (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ) := by
  rfl

/-- Lacunary Fourier series witness in `L²(𝕋^d)` lying in the strict endpoint gap between
Zhizhiashvili's criterion (`β > d / 2`) and the double-logarithmic critical class (`γ > 0`). -/
def endpointGapWitness (d : ℕ) (γ : ℝ) (x : TwoPiTorus d) : ℂ :=
  ∑' n : ℕ, (endpointCoeff d γ n : ℂ) *
    mFourier (fun i : Fin d ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0) x

/-- Function-level definitional formula for `endpointGapWitness`. -/
theorem endpointGapWitness_def (d : ℕ) (γ : ℝ) :
    endpointGapWitness d γ = fun x : TwoPiTorus d ↦
      ∑' n : ℕ, (endpointCoeff d γ n : ℂ) *
        mFourier (fun i : Fin d ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0) x := by
  rfl

/-- Pointwise evaluation formula for `endpointGapWitness`. -/
@[simp] theorem endpointGapWitness_apply (d : ℕ) (γ : ℝ) (x : TwoPiTorus d) :
    endpointGapWitness d γ x =
      ∑' n : ℕ, (endpointCoeff d γ n : ℂ) *
        mFourier (fun i : Fin d ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0) x := by
  rfl

private lemma endpointCoeff_nonneg (d : ℕ) (γ : ℝ) (n : ℕ) : 0 ≤ endpointCoeff d γ n := by
  rw [endpointCoeff_apply]
  have hlog : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  positivity

private lemma endpointCoeff_antitone {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    Antitone (endpointCoeff d γ) := by
  intro m n hmn
  rw [endpointCoeff_apply, endpointCoeff_apply]
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
  have hlogm : 0 < Real.log ((m : ℝ) + 2) :=
    Real.log_pos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have h1 : ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) ≤ ((m : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hm2 hle (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have h2 : (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ) ≤
      (Real.log ((m : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ) :=
    Real.rpow_le_rpow_of_nonpos hlogm (Real.log_le_log hm2 hle) (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (by positivity)

private lemma summable_endpointCoeff {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    Summable (endpointCoeff d γ) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hp_shift : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr hp
  let C : ℝ := (Real.log 2) ^ (-(1 / 2 : ℝ) - γ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Summable.of_nonneg_of_le (endpointCoeff_nonneg d γ) (fun n ↦ ?_) (hp_shift.mul_left C)
  rw [endpointCoeff_apply]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpow1 : ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) ≤ ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  have hpow2 : (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ) ≤ C :=
    Real.rpow_le_rpow_of_nonpos hlog2_pos (Real.log_le_log (by norm_num) hn2) (by linarith)
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
  calc ((n : ℝ) + 2) ^ (-(((d : ℝ) + 1) / 2)) * (Real.log ((n : ℝ) + 2)) ^ (-(1 / 2 : ℝ) - γ)
      ≤ ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) * C :=
        mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hlog_pos.le _) (by positivity)
    _ = C * ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by ring

/-- For `d ≥ 2` and `γ > 0`, `endpointGapWitness d γ` is continuous on `𝕋^d` by the Weierstrass
M-test. -/
theorem continuous_endpointGapWitness {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    Continuous (endpointGapWitness d γ) := by
  rw [endpointGapWitness_def]
  refine continuous_tsum (fun n ↦ ?_) (summable_endpointCoeff hd hγ) (fun n x ↦ ?_)
  · exact continuous_const.mul
      (mFourier (T := 2 * Real.pi)
        (fun i : Fin d ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0)).continuous
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endpointCoeff_nonneg d γ n),
      norm_mFourier_apply, mul_one]

/-- For `d ≥ 2` and `γ > 0`, `endpointGapWitness d γ` belongs to `L²(𝕋^d)`. -/
theorem memLp_two_endpointGapWitness {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    MemLp (endpointGapWitness d γ) 2 (haarTwoPiTorus d) := by
  refine MemLp.of_bound (continuous_endpointGapWitness hd hγ).aestronglyMeasurable
    (∑' n : ℕ, endpointCoeff d γ n) (Eventually.of_forall fun x ↦ ?_)
  rw [endpointGapWitness_apply]
  have hsum : Summable (fun n : ℕ ↦ ‖(endpointCoeff d γ n : ℂ) *
      mFourier (fun i : Fin d ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0) x‖) := by
    refine (summable_endpointCoeff hd hγ).congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endpointCoeff_nonneg d γ n),
      norm_mFourier_apply, mul_one]
  refine (norm_tsum_le_tsum_norm hsum).trans_eq ?_
  congr 1; ext n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endpointCoeff_nonneg d γ n),
    norm_mFourier_apply, mul_one]

private def witnessFreq (d : ℕ) (n : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.1 = 0 then (2 ^ (n + 1) : ℤ) else 0

private lemma witnessFreq_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (witnessFreq d) := by
  intro m n hmn
  have h0 : witnessFreq d m ⟨0, hd⟩ = witnessFreq d n ⟨0, hd⟩ := congr_fun hmn ⟨0, hd⟩
  simp only [witnessFreq, ↓reduceIte] at h0
  have hpow : m + 1 = n + 1 := Nat.pow_right_injective (by norm_num) (Int.ofNat.inj h0)
  omega

private lemma mFourierCoeff_endpointGapWitness {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (k : Fin d → ℤ) :
    mFourierCoeff (T := 2 * Real.pi) (endpointGapWitness d γ) k =
      ∑' n : ℕ, if k = witnessFreq d n then (endpointCoeff d γ n : ℂ) else 0 := by
  rw [mFourierCoeff_def]
  let F : ℕ → TwoPiTorus d → ℂ := fun n x ↦
    (endpointCoeff d γ n : ℂ) *
      (mFourier (T := 2 * Real.pi) (-k) x * mFourier (T := 2 * Real.pi) (witnessFreq d n) x)
  have hF_int (n : ℕ) : Integrable (F n) (haarTorus (2 * Real.pi) (Fin d)) := by
    have hcont : Continuous (F n) := continuous_const.mul
      ((mFourier (-k)).continuous.mul (mFourier (witnessFreq d n)).continuous)
    refine Integrable.of_bound hcont.aestronglyMeasurable (endpointCoeff d γ n)
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endpointCoeff_nonneg d γ n),
      norm_mul, norm_mFourier_apply, norm_mFourier_apply, mul_one, mul_one]
  have hF_norm_sum : Summable (fun n : ℕ ↦
      ∫ x : TwoPiTorus d, ‖F n x‖ ∂(haarTorus (2 * Real.pi) (Fin d))) := by
    refine (summable_endpointCoeff hd hγ).congr fun n ↦ ?_
    have hconst : (fun x : TwoPiTorus d ↦ ‖F n x‖) = fun _ ↦ endpointCoeff d γ n := by
      ext x; dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endpointCoeff_nonneg d γ n),
        norm_mul, norm_mFourier_apply, norm_mFourier_apply, mul_one, mul_one]
    rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul]
  have hpoint (x : TwoPiTorus d) :
      mFourier (T := 2 * Real.pi) (-k) x • endpointGapWitness d γ x = ∑' n : ℕ, F n x := by
    rw [endpointGapWitness_apply, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    change mFourier (T := 2 * Real.pi) (-k) x *
      ((endpointCoeff d γ n : ℂ) * mFourier (witnessFreq d n) x) = F n x
    dsimp [F]; ring
  simp_rw [hpoint]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  refine tsum_congr fun n ↦ ?_
  have heq : ∫ x : TwoPiTorus d, F n x ∂(haarTorus (2 * Real.pi) (Fin d)) =
      (endpointCoeff d γ n : ℂ) *
        mFourierCoeff (T := 2 * Real.pi) (mFourier (witnessFreq d n)) k := by
    rw [mFourierCoeff_def, ← integral_const_mul]
    rfl
  rw [heq, mFourierCoeff_mFourier]
  split_ifs <;> simp

private lemma norm_exp_I_mul_sub_one_sq_ep (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by push_cast; ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linarith [Real.cos_sq_add_sin_sq θ, sq (Real.cos θ - 1)]

private lemma norm_exp_I_mul_sub_one_sq_le_sq_ep (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
  rw [norm_exp_I_mul_sub_one_sq_ep, show 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 by
    rw [Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring]; ring]
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
    sq_le_sq.mpr (Real.abs_sin_le_abs (x := θ / 2))
  linarith

private lemma hasSum_sq_norm_endpointGapWitness_translate_sub {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ : 0 < γ) (h : TwoPiTorus d) {u₀ : ℝ}
    (hu₀ : (u₀ : AddCircle (2 * Real.pi)) = h ⟨0, by omega⟩) :
    HasSum (fun n : ℕ ↦ (endpointCoeff d γ n) ^ 2 *
        ‖Complex.exp (Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (u₀ : ℂ)) - 1‖ ^ 2)
      (l2TorusNorm (fun x ↦ endpointGapWitness d γ (x + h) - endpointGapWitness d γ x) ^ 2) := by
  let f := endpointGapWitness d γ
  let g : TwoPiTorus d → ℂ := fun x ↦ f (x + h) - f x
  have hf_mem : MemLp f 2 (haarTwoPiTorus d) := memLp_two_endpointGapWitness hd hγ
  have hg_mem : MemLp g 2 (haarTwoPiTorus d) := (memLp_two_comp_add_right hf_mem h).sub hf_mem
  have hf_int : Integrable f (haarTorus (2 * Real.pi) (Fin d)) := by
    rw [← haarTwoPiTorus_def]; exact integrable_of_memLp_two hf_mem
  have hf_shift_int : Integrable (fun x ↦ f (x + h)) (haarTorus (2 * Real.pi) (Fin d)) :=
    (measurePreserving_add_right
      (haarTorus (2 * Real.pi) (Fin d)) h).integrable_comp_of_integrable hf_int
  have hg_coeff (k : Fin d → ℤ) :
      mFourierCoeff (T := 2 * Real.pi) g k =
        (mFourier (T := 2 * Real.pi) k h - 1) * mFourierCoeff (T := 2 * Real.pi) f k := by
    have hg_eq : g = (fun x ↦ f (x + h)) + (-1 : ℂ) • f := by
      ext x; simp [g, sub_eq_add_neg]
    rw [hg_eq, mFourierCoeff_add hf_shift_int (hf_int.smul (-1 : ℂ)), mFourierCoeff_smul,
      mFourierCoeff_comp_add_right]
    simp only [smul_eq_mul, neg_one_mul]; ring
  have hg_mem' : MemLp g 2 (haarTorus (2 * Real.pi) (Fin d)) := by rwa [← haarTwoPiTorus_def]
  have hplanch := hasSum_sq_mFourierCoeff hg_mem'
  rw [sq_l2TorusNorm, haarTwoPiTorus_def]
  have hplanch' : HasSum (fun k : Fin d → ℤ ↦
      ‖mFourier (T := 2 * Real.pi) k h - 1‖ ^ 2 *
        ‖mFourierCoeff (T := 2 * Real.pi) f k‖ ^ 2)
      (∫ x : TwoPiTorus d, ‖g x‖ ^ 2 ∂(haarTorus (2 * Real.pi) (Fin d))) := by
    refine hplanch.congr_fun fun k ↦ ?_
    rw [hg_coeff k, norm_mul, mul_pow]
  have hinj := witnessFreq_injective (d := d) (by omega)
  have hzero : ∀ k ∉ Set.range (witnessFreq d),
      ‖mFourier (T := 2 * Real.pi) k h - 1‖ ^ 2 *
        ‖mFourierCoeff (T := 2 * Real.pi) f k‖ ^ 2 = 0 := by
    intro k hk
    have hcoeff0 : mFourierCoeff (T := 2 * Real.pi) f k = 0 := by
      rw [mFourierCoeff_endpointGapWitness hd hγ k]
      have hne (n : ℕ) : k ≠ witnessFreq d n := fun heq ↦ hk ⟨n, heq.symm⟩
      simp [hne]
    simp [hcoeff0]
  rw [← hinj.hasSum_iff hzero] at hplanch'
  refine hplanch'.congr_fun fun n ↦ ?_
  have hcoeff_n : mFourierCoeff (T := 2 * Real.pi) f (witnessFreq d n) =
      (endpointCoeff d γ n : ℂ) := by
    rw [mFourierCoeff_endpointGapWitness hd hγ]
    refine (tsum_eq_single n fun m hm ↦ ?_).trans (by simp)
    have hne : witnessFreq d n ≠ witnessFreq d m := fun heq ↦ hm (hinj heq).symm
    simp [hne]
  have hchar : mFourier (T := 2 * Real.pi) (witnessFreq d n) h =
      Complex.exp (Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (u₀ : ℂ)) := by
    rw [mFourier_apply, Finset.prod_eq_single ⟨0, by omega⟩]
    · simp only [witnessFreq, ↓reduceIte, ← hu₀]
      rw [fourier_coe_apply]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    · intro i _ hi; have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); simp [witnessFreq, hi0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [Function.comp_apply, hcoeff_n, hchar, Complex.norm_real,
    Real.norm_of_nonneg (endpointCoeff_nonneg d γ n)]
  ring

private lemma sum_four_pow_le (M : ℕ) : ∑ n ∈ Finset.range M, (4 : ℝ) ^ n ≤ (4 : ℝ) ^ M := by
  rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) M]
  have hnn : 0 ≤ (4 : ℝ) ^ M := by positivity
  linarith

private lemma tsum_nat_add_rpow_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    ∑' k : ℕ, ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) ≤
      ((2 : ℝ) ^ d / (d : ℝ)) * ((N : ℝ) + 2) ^ (-(d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let ψ : ℕ → ℝ := fun k ↦ (((N + k : ℝ) + 1) ^ d)⁻¹
  have hstep (k : ℕ) : (d : ℝ) * ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) ≤ ψ k - ψ (k + 1) := by
    let a : ℝ := (N + k : ℝ) + 1
    let b : ℝ := (N + k : ℝ) + 2
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hbern : 1 + (d : ℝ) * a⁻¹ ≤ (b / a) ^ d := by
      have heq : 1 + a⁻¹ = b / a := by dsimp [a, b]; field_simp [ha_pos.ne']; ring
      have h1a : -2 ≤ a⁻¹ := by
        have : 0 ≤ a⁻¹ := inv_nonneg.mpr ha_pos.le
        linarith
      simpa [heq] using one_add_mul_le_pow h1a d
    have hbern' : (d : ℝ) / a ≤ b ^ d / a ^ d - 1 := by
      rw [div_pow] at hbern; linarith [show (d : ℝ) * a⁻¹ = (d : ℝ) / a by ring]
    have hdiff : ψ k - ψ (k + 1) = (b ^ d / a ^ d - 1) / b ^ d := by
      dsimp [ψ, a, b]; push_cast
      rw [show (N : ℝ) + ((k : ℝ) + 1) + 1 = (N : ℝ) + (k : ℝ) + 2 by ring]
      field_simp [ha_pos.ne', hb_pos.ne']
    have hrpow : ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) = (b ^ (d + 1))⁻¹ := by
      dsimp [b]; rw [← Real.rpow_natCast, Real.rpow_neg hb_pos.le, Nat.cast_add, Nat.cast_one]
    rw [hrpow, hdiff]
    calc (d : ℝ) * (b ^ (d + 1))⁻¹ = (d : ℝ) / (b * b ^ d) := by rw [pow_succ']; ring
      _ ≤ (d : ℝ) / (a * b ^ d) := by gcongr; dsimp [a, b]; linarith
      _ = ((d : ℝ) / a) / b ^ d := (div_div (d : ℝ) a (b ^ d)).symm
      _ ≤ (b ^ d / a ^ d - 1) / b ^ d := by gcongr
  have hsum_bd (K : ℕ) :
      ∑ k ∈ Finset.range K, ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) ≤
        ((2 : ℝ) ^ d / (d : ℝ)) * ((N : ℝ) + 2) ^ (-(d : ℝ)) := by
    have htele := (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq (Finset.sum_range_sub' ψ K)
    have hψK_nn : 0 ≤ ψ K := by dsimp [ψ]; positivity
    have hψ0_le : ψ 0 ≤ (2 : ℝ) ^ d * ((N : ℝ) + 2) ^ (-(d : ℝ)) := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hpow_le : ((N : ℝ) + 2) ^ d ≤ (2 * ((N : ℝ) + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith) d
      rw [mul_pow] at hpow_le
      dsimp [ψ]
      rw [Nat.cast_zero, add_zero, Real.rpow_neg (by positivity), Real.rpow_natCast,
        ← one_div, ← one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hpow_le
    rw [← Finset.mul_sum] at htele
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
    linarith
  exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hsum_bd

private lemma endpointCoeff_sq {d : ℕ} {γ : ℝ} (n : ℕ) :
    endpointCoeff d γ n ^ 2 =
      ((n : ℝ) + 2) ^ (-((d : ℝ) + 1)) * (Real.log ((n : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
    Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [endpointCoeff_apply, mul_pow, rpow_sq_eq hn_pos.le, rpow_sq_eq hlog_pos.le,
    show 2 * (-(((d : ℝ) + 1) / 2)) = -((d : ℝ) + 1) by ring,
    show 2 * (-(1 / 2 : ℝ) - γ) = -(1 + 2 * γ) by ring]

private lemma log2_floor_bracket {x : ℝ} {k : ℕ} (hk : 2 ^ k ≤ x) :
    k ≤ Nat.log 2 (Nat.floor x) ∧ (2 : ℝ) ^ Nat.log 2 (Nat.floor x) ≤ x ∧
      x < (2 : ℝ) ^ (Nat.log 2 (Nat.floor x) + 1) := by
  have hx_nn : 0 ≤ x := le_trans (by positivity) hk
  have hm_ge : 2 ^ k ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hk)
  have hm_pos : Nat.floor x ≠ 0 := by
    have hpow_pos : 0 < 2 ^ k := pow_pos (by norm_num) k
    omega
  refine ⟨(Nat.le_log_iff_pow_le (by norm_num) hm_pos).mpr hm_ge, ?_, ?_⟩
  · have hpow : (2 : ℕ) ^ Nat.log 2 (Nat.floor x) ≤ Nat.floor x := Nat.pow_log_le_self 2 hm_pos
    exact (show ((2 : ℕ) ^ Nat.log 2 (Nat.floor x) : ℝ) ≤ Nat.floor x from
      by exact_mod_cast hpow).trans (Nat.floor_le hx_nn)
  · exact (Nat.lt_floor_add_one x).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (Nat.floor x))

/-- For `d ≥ 2` and `γ > 0`, `endpointGapWitness d γ` satisfies the double-logarithmic critical
modulus condition (`eq:double-log-assumption`). -/
theorem isBigO_l2Modulus_endpointGapWitness {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus (endpointGapWitness d γ))
      (fun δ : ℝ ↦
        (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ)) := by
  let f := endpointGapWitness d γ
  have hf_mem : MemLp f 2 (haarTwoPiTorus d) := memLp_two_endpointGapWitness hd hγ
  let K : ℕ := Nat.ceil ((d : ℝ) + 1 + 2 * γ)
  let C1 : ℝ := 4 * endpointCoeff d γ 0 ^ 2 *
    (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * Real.exp 1
  let C2 : ℝ := 4 * (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (1 + 2 * γ)
  let C3 : ℝ := 4 * ((2 : ℝ) ^ d / (d : ℝ))
  let Ctot : ℝ := C1 + (C2 + C3) * (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + 2 * γ)
  have hCtot_nn : 0 ≤ Ctot := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.sqrt Ctot, ?_⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 / 8, by norm_num, fun δ hδ_dist hδ_mem ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ_mem
  have hδ_lt : δ < 1 / 8 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist; exact hδ_dist
  have hδ1 : δ < 1 := hδ_lt.trans (by norm_num)
  let L1 : ℝ := Real.log (Real.exp 1 / δ)
  let L2 : ℝ := Real.log (Real.exp (Real.exp 1) / δ)
  let L3 : ℝ := Real.log L2
  have hL1_gt1 : 1 < L1 := log_exp_div_gt_one hδ_pos hδ1
  have hL1_pos : 0 < L1 := zero_lt_one.trans hL1_gt1
  have hL2_pos : 0 < L2 := lt_trans (Real.exp_pos 1) (log_exp_exp_div_gt_exp_one hδ_pos hδ1)
  have hL3_pos : 0 < L3 := zero_lt_one.trans (log_log_exp_exp_div_gt_one hδ_pos hδ1)
  let N : ℕ := Nat.log 2 (Nat.floor (1 / δ))
  obtain ⟨hN_ge3, h2N_le, h_lt_2N1⟩ :=
    log2_floor_bracket (x := 1 / δ) (k := 3) ((le_div_iff₀ hδ_pos).mpr (by norm_num; linarith))
  have hδ_abs : δ ≤ (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * Real.exp 1 *
      (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
    have hL3_le : L3 ≤ 2 * L1 := by
      have h1 : L3 ≤ Real.log (Real.exp 1 * L1) :=
        Real.log_le_log hL2_pos (log_exp_exp_div_le hδ_pos hδ1)
      rw [Real.log_mul (Real.exp_pos 1).ne' hL1_pos.ne', Real.log_exp] at h1
      linarith [Real.log_le_sub_one_of_pos hL1_pos]
    have hL3_pow : L3 ^ (1 + 2 * γ) ≤ (2 : ℝ) ^ (1 + 2 * γ) * L1 ^ (1 + 2 * γ) := by
      have := Real.rpow_le_rpow hL3_pos.le hL3_le (by positivity : 0 ≤ 1 + 2 * γ)
      rwa [Real.mul_rpow (by norm_num) hL1_pos.le] at this
    have hL1_K : L1 ^ ((d : ℝ) + 1 + 2 * γ) ≤ L1 ^ K := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hL1_gt1.le (Nat.le_ceil ((d : ℝ) + 1 + 2 * γ))
      rwa [Real.rpow_natCast] at h1
    have hL1_fact : L1 ^ K ≤ (K.factorial : ℝ) * (Real.exp 1 / δ) := by
      have hpow := Real.pow_div_factorial_le_exp (x := L1) hL1_pos.le K
      have hexp_L1 : Real.exp L1 = Real.exp 1 / δ :=
        Real.exp_log (div_pos (Real.exp_pos 1) hδ_pos)
      have hfact_pos : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos K)
      rw [hexp_L1, div_le_iff₀ hfact_pos] at hpow
      linarith
    have hprod_le : L1 ^ (d : ℝ) * L3 ^ (1 + 2 * γ) ≤
        (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * (Real.exp 1 / δ) := by
      calc L1 ^ (d : ℝ) * L3 ^ (1 + 2 * γ)
          ≤ L1 ^ (d : ℝ) * ((2 : ℝ) ^ (1 + 2 * γ) * L1 ^ (1 + 2 * γ)) := by gcongr
        _ = (2 : ℝ) ^ (1 + 2 * γ) * L1 ^ ((d : ℝ) + 1 + 2 * γ) := by
            rw [mul_left_comm, ← Real.rpow_add hL1_pos]; congr 2; ring
        _ ≤ (2 : ℝ) ^ (1 + 2 * γ) * L1 ^ K := by gcongr
        _ ≤ (2 : ℝ) ^ (1 + 2 * γ) * ((K.factorial : ℝ) * (Real.exp 1 / δ)) := by gcongr
        _ = (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * (Real.exp 1 / δ) := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod_le
      (by positivity : 0 ≤ δ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))))
    have h1 : L1 ^ (d : ℝ) * L1 ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add hL1_pos, add_neg_cancel, Real.rpow_zero]
    have h2 : L3 ^ (1 + 2 * γ) * L3 ^ (-(1 + 2 * γ)) = 1 := by
      rw [← Real.rpow_add hL3_pos, add_neg_cancel, Real.rpow_zero]
    rw [show L1 ^ (d : ℝ) * L3 ^ (1 + 2 * γ) *
        (δ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ)))) =
        δ * (L1 ^ (d : ℝ) * L1 ^ (-(d : ℝ))) *
          (L3 ^ (1 + 2 * γ) * L3 ^ (-(1 + 2 * γ))) by ring,
      h1, h2, mul_one, mul_one,
      show (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * (Real.exp 1 / δ) *
          (δ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ)))) =
        (2 : ℝ) ^ (1 + 2 * γ) * (K.factorial : ℝ) * Real.exp 1 *
          (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) by field_simp [hδ_pos.ne']] at hmul
    exact hmul
  have hN_comp : ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) ≤
      (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + 2 * γ) * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
    have hlog1d_lt : Real.log (1 / δ) ≤ (N : ℝ) + 2 := by
      have h := Real.log_lt_log (by positivity : 0 < 1 / δ) h_lt_2N1
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
      nlinarith [log_two_lt_one, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hL1_eq : L1 = 1 + Real.log (1 / δ) := by
      dsimp [L1]; rw [show Real.exp 1 / δ = Real.exp 1 * (1 / δ) by ring,
        Real.log_mul (Real.exp_pos 1).ne' (one_div_ne_zero hδ_pos.ne'), Real.log_exp]
    have hL1_le : L1 ≤ 2 * ((N : ℝ) + 2) := by
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hL3_le : L3 ≤ 2 * Real.log ((N : ℝ) + 2) := by
      have hL2_eq : L2 = Real.exp 1 + Real.log (1 / δ) := by
        dsimp [L2]; rw [show Real.exp (Real.exp 1) / δ = Real.exp (Real.exp 1) * (1 / δ) by ring,
          Real.log_mul (Real.exp_pos _).ne' (one_div_ne_zero hδ_pos.ne'), Real.log_exp]
      have he4 : Real.exp 1 ≤ (N : ℝ) + 2 := by
        have : (5 : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast (by omega : 5 ≤ N + 2)
        linarith [exp_one_lt_four_ep]
      have h2N2 : 2 * ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ 2 := by
        have : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
        nlinarith
      have hlog := Real.log_le_log hL2_pos (by linarith : L2 ≤ ((N : ℝ) + 2) ^ 2)
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlogN_pos : 0 < Real.log ((N : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hpow1 : ((N : ℝ) + 2) ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * L1 ^ (-(d : ℝ)) := by
      simpa [Real.rpow_natCast] using
        rpow_neg_le_mul_rpow_neg hN2_pos hL1_pos (by norm_num) (Nat.cast_nonneg d) hL1_le
    have hpow2 : (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) ≤
        (2 : ℝ) ^ (1 + 2 * γ) * L3 ^ (-(1 + 2 * γ)) :=
      rpow_neg_le_mul_rpow_neg hlogN_pos hL3_pos (by norm_num) (by positivity) hL3_le
    calc ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))
        ≤ ((2 : ℝ) ^ d * L1 ^ (-(d : ℝ))) *
            ((2 : ℝ) ^ (1 + 2 * γ) * L3 ^ (-(1 + 2 * γ))) :=
          mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hlogN_pos.le _) (by positivity)
      _ = (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + 2 * γ) * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
          ring
  have hmod_le : l2Modulus f δ ≤
      Real.sqrt Ctot * (L1 ^ (-((d : ℝ) / 2)) * L3 ^ (-(1 / 2 : ℝ) - γ)) := by
    rw [l2Modulus_of_nonneg f hδ_pos.le]
    refine csSup_le ⟨_, ⟨0, by simp [hδ_pos.le], rfl⟩⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    rw [Set.mem_ofPred_eq] at hh
    obtain ⟨u₀, hu₀_coe, hu₀_abs, _⟩ := exists_coe_eq_and_abs_eq_norm (T := 2 * Real.pi)
      (h ⟨0, by omega⟩)
    have hu₀_le : |u₀| ≤ δ := by
      rw [hu₀_abs]
      have hj_le : ‖h ⟨0, by omega⟩‖ ≤ torusShiftNorm h := by
        rw [torusShiftNorm_def, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖h i‖) (Finset.mem_univ _))
      exact hj_le.trans hh
    have hhas := hasSum_sq_norm_endpointGapWitness_translate_sub hd hγ h hu₀_coe
    let a : ℕ → ℝ := fun n ↦ (endpointCoeff d γ n) ^ 2 *
      ‖Complex.exp (Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (u₀ : ℂ)) - 1‖ ^ 2
    have ha_eq : l2TorusNorm (fun x ↦ f (x + h) - f x) ^ 2 =
        (∑ n ∈ Finset.range (N / 2), a n) +
          (∑ n ∈ Finset.Ico (N / 2) N, a n) + ∑' k : ℕ, a (k + N) := by
      rw [← hhas.tsum_eq, ← hhas.summable.sum_add_tsum_nat_add N,
        ← Finset.sum_range_add_sum_Ico a (Nat.div_le_self N 2)]
    have ha_trig (n : ℕ) :
        ‖Complex.exp (Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (u₀ : ℂ)) - 1‖ ^ 2 ≤
          4 * δ ^ 2 * (4 : ℝ) ^ n := by
      have hC : Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (u₀ : ℂ) =
          Complex.I * ((((2 : ℝ) ^ (n + 1) * u₀ : ℝ) : ℂ)) := by push_cast; ring
      rw [hC]
      have h1 := norm_exp_I_mul_sub_one_sq_le_sq_ep ((2 : ℝ) ^ (n + 1) * u₀)
      have hu₀_sq : u₀ ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs u₀]; exact pow_le_pow_left₀ (abs_nonneg _) hu₀_le 2
      have hpow4 : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * (4 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
      calc ‖Complex.exp (Complex.I * (((2 : ℝ) ^ (n + 1) * u₀ : ℝ) : ℂ)) - 1‖ ^ 2
          ≤ ((2 : ℝ) ^ (n + 1) * u₀) ^ 2 := h1
        _ = 4 * u₀ ^ 2 * (4 : ℝ) ^ n := by rw [mul_pow, hpow4]; ring
        _ ≤ 4 * δ ^ 2 * (4 : ℝ) ^ n := by gcongr
    have hpiece1 : ∑ n ∈ Finset.range (N / 2), a n ≤
        C1 * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
      have hsum1 : ∑ n ∈ Finset.range (N / 2), a n ≤
          4 * endpointCoeff d γ 0 ^ 2 * δ ^ 2 * ∑ n ∈ Finset.range (N / 2), (4 : ℝ) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hce : endpointCoeff d γ n ^ 2 ≤ endpointCoeff d γ 0 ^ 2 :=
          pow_le_pow_left₀ (endpointCoeff_nonneg d γ n)
            (endpointCoeff_antitone hγ (Nat.zero_le n)) 2
        calc a n ≤ endpointCoeff d γ 0 ^ 2 * (4 * δ ^ 2 * (4 : ℝ) ^ n) :=
              mul_le_mul hce (ha_trig n) (by positivity) (by positivity)
          _ = 4 * endpointCoeff d γ 0 ^ 2 * δ ^ 2 * (4 : ℝ) ^ n := by ring
      have h4M : (4 : ℝ) ^ (N / 2) ≤ 1 / δ := by
        have h2M : (4 : ℝ) ^ (N / 2) = (2 : ℝ) ^ (2 * (N / 2)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact (h2M.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))).trans h2N_le
      calc ∑ n ∈ Finset.range (N / 2), a n
          ≤ 4 * endpointCoeff d γ 0 ^ 2 * δ ^ 2 * (4 : ℝ) ^ (N / 2) :=
            hsum1.trans (mul_le_mul_of_nonneg_left (sum_four_pow_le _) (by positivity))
        _ ≤ 4 * endpointCoeff d γ 0 ^ 2 * δ ^ 2 * (1 / δ) := by gcongr
        _ = 4 * endpointCoeff d γ 0 ^ 2 * δ := by field_simp [hδ_pos.ne']
        _ ≤ C1 * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
            have hsc := mul_le_mul_of_nonneg_left hδ_abs
              (by positivity : 0 ≤ 4 * endpointCoeff d γ 0 ^ 2)
            simpa [C1, mul_assoc] using hsc
    have hpiece2 : ∑ n ∈ Finset.Ico (N / 2) N, a n ≤
        C2 * ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
      let M := N / 2
      have hsum2 : ∑ n ∈ Finset.Ico M N, a n ≤
          4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * ∑ n ∈ Finset.range N, (4 : ℝ) ^ n := by
        have hle1 : ∑ n ∈ Finset.Ico M N, a n ≤
            ∑ n ∈ Finset.Ico M N, 4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * (4 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hce : endpointCoeff d γ n ^ 2 ≤ endpointCoeff d γ M ^ 2 :=
            pow_le_pow_left₀ (endpointCoeff_nonneg d γ n)
              (endpointCoeff_antitone hγ (Finset.mem_Ico.mp hn).1) 2
          calc a n ≤ endpointCoeff d γ M ^ 2 * (4 * δ ^ 2 * (4 : ℝ) ^ n) :=
                mul_le_mul hce (ha_trig n) (by positivity) (by positivity)
            _ = 4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * (4 : ℝ) ^ n := by ring
        have hle2 : ∑ n ∈ Finset.Ico M N, (4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * (4 : ℝ) ^ n) ≤
            ∑ n ∈ Finset.range N, (4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * (4 : ℝ) ^ n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Iio_self.trans (by
            intro x hx; simpa using hx)) (fun _ _ _ ↦ by positivity)
        conv_rhs at hle2 => rw [← Finset.mul_sum]
        exact hle1.trans hle2
      have h4Nδ : (4 : ℝ) ^ N * δ ^ 2 ≤ 1 := by
        have h1 : (2 : ℝ) ^ N * δ ≤ 1 := (le_div_iff₀ hδ_pos).mp h2N_le
        have h2nn : 0 ≤ (2 : ℝ) ^ N * δ := by positivity
        have hsq : ((2 : ℝ) ^ N * δ) ^ 2 ≤ 1 := by nlinarith
        calc (4 : ℝ) ^ N * δ ^ 2 = ((2 : ℝ) ^ N * δ) ^ 2 := by
              rw [mul_pow, show ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          _ ≤ 1 := hsq
      have hM_ge : ((N : ℝ) + 2) / 2 ≤ (M : ℝ) + 2 := by
        have h1r : (N : ℝ) ≤ 2 * (M : ℝ) + 1 := by
          exact_mod_cast (by dsimp [M]; omega : N ≤ 2 * M + 1)
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
      have hpow_M : ((M : ℝ) + 2) ^ (-((d : ℝ) + 1)) ≤
          (2 : ℝ) ^ (d + 1) * ((N : ℝ) + 2) ^ (-(d : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((N : ℝ) + 2) / 2) hM_ge
          (z := -((d : ℝ) + 1)) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          Real.inv_rpow (by norm_num), show ((2 : ℝ) ^ (-((d : ℝ) + 1)))⁻¹ = (2 : ℝ) ^ (d + 1) by
            rw [Real.rpow_neg (by norm_num), inv_inv, ← Real.rpow_natCast (2 : ℝ) (d + 1),
              Nat.cast_add, Nat.cast_one]] at h1
        have hle_d : ((N : ℝ) + 2) ^ (-((d : ℝ) + 1)) ≤ ((N : ℝ) + 2) ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
            (by linarith)
        calc ((M : ℝ) + 2) ^ (-((d : ℝ) + 1))
            ≤ ((N : ℝ) + 2) ^ (-((d : ℝ) + 1)) * (2 : ℝ) ^ (d + 1) := h1
          _ ≤ ((N : ℝ) + 2) ^ (-(d : ℝ)) * (2 : ℝ) ^ (d + 1) := by gcongr
          _ = (2 : ℝ) ^ (d + 1) * ((N : ℝ) + 2) ^ (-(d : ℝ)) := by ring
      have hlogM_pos : 0 < Real.log ((M : ℝ) + 2) :=
        Real.log_pos (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
      have hlogN_pos : 0 < Real.log ((N : ℝ) + 2) :=
        Real.log_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
      have hlog_M : (Real.log ((M : ℝ) + 2)) ^ (-(1 + 2 * γ)) ≤
          (2 : ℝ) ^ (1 + 2 * γ) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
        have hsq_ge : (N : ℝ) + 2 ≤ ((M : ℝ) + 2) ^ 2 := by
          have h4 : (4 : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast (by omega : 4 ≤ N + 2)
          nlinarith
        have hlog1 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log ((M : ℝ) + 2) := by
          have h := Real.log_le_log (by positivity : 0 < (N : ℝ) + 2) hsq_ge
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        exact rpow_neg_le_mul_rpow_neg hlogM_pos hlogN_pos (by norm_num) (by positivity) hlog1
      have hceM_le : endpointCoeff d γ M ^ 2 ≤
          (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (1 + 2 * γ) *
            ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
        rw [endpointCoeff_sq M]
        calc ((M : ℝ) + 2) ^ (-((d : ℝ) + 1)) * (Real.log ((M : ℝ) + 2)) ^ (-(1 + 2 * γ))
            ≤ ((2 : ℝ) ^ (d + 1) * ((N : ℝ) + 2) ^ (-(d : ℝ))) *
                ((2 : ℝ) ^ (1 + 2 * γ) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) :=
              mul_le_mul hpow_M hlog_M (Real.rpow_nonneg hlogM_pos.le _) (by positivity)
          _ = (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (1 + 2 * γ) *
                ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by ring
      calc ∑ n ∈ Finset.Ico M N, a n
          ≤ 4 * endpointCoeff d γ M ^ 2 * δ ^ 2 * (4 : ℝ) ^ N :=
            hsum2.trans (mul_le_mul_of_nonneg_left (sum_four_pow_le N) (by positivity))
        _ = 4 * endpointCoeff d γ M ^ 2 * ((4 : ℝ) ^ N * δ ^ 2) := by ring
        _ ≤ 4 * endpointCoeff d γ M ^ 2 * 1 := by gcongr
        _ = 4 * endpointCoeff d γ M ^ 2 := mul_one _
        _ ≤ C2 * ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
            have := mul_le_mul_of_nonneg_left hceM_le (by norm_num : (0 : ℝ) ≤ 4)
            simpa [C2, mul_assoc] using this
    have hlogN_pos : 0 < Real.log ((N : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    have hpiece3 : ∑' k : ℕ, a (k + N) ≤
        C3 * ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
      have hterm (k : ℕ) : a (k + N) ≤
          (4 * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) *
            ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) := by
        have hC : Complex.I * ((2 ^ (k + N + 1) : ℤ) : ℂ) * (u₀ : ℂ) =
            Complex.I * ((((2 : ℝ) ^ (k + N + 1) * u₀ : ℝ) : ℂ)) := by push_cast; ring
        have hosc4 : ‖Complex.exp (Complex.I * ((2 ^ (k + N + 1) : ℤ) : ℂ) * (u₀ : ℂ)) - 1‖ ^ 2 ≤
            4 := by
          rw [hC, norm_exp_I_mul_sub_one_sq_ep]
          linarith [Real.neg_one_le_cos ((2 : ℝ) ^ (k + N + 1) * u₀)]
        have hkN_pos : (0 : ℝ) < (k + N : ℝ) + 2 := by positivity
        have hlog_kN_pos : 0 < Real.log ((k + N : ℝ) + 2) :=
          Real.log_pos (by linarith [(Nat.cast_nonneg (k + N) : (0 : ℝ) ≤ (k + N : ℕ))])
        have hce_sq : endpointCoeff d γ (k + N) ^ 2 =
            ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) *
              (Real.log ((k + N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
          rw [endpointCoeff_sq (k + N), Nat.cast_add, add_comm (k : ℝ) N]
        have hlog_le : (Real.log ((k + N : ℝ) + 2)) ^ (-(1 + 2 * γ)) ≤
            (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos hlogN_pos
            (Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
            (by linarith)
        dsimp [a]; rw [hce_sq]
        have hlog_N_nn : 0 ≤ (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) :=
          Real.rpow_nonneg hlogN_pos.le _
        calc ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) *
              (Real.log ((k + N : ℝ) + 2)) ^ (-(1 + 2 * γ)) *
              ‖Complex.exp (Complex.I * ((2 ^ (k + N + 1) : ℤ) : ℂ) * (u₀ : ℂ)) - 1‖ ^ 2
            ≤ ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) *
                (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) * 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hosc4
                (by positivity) (mul_nonneg (by positivity) hlog_N_nn)
          _ = (4 * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) *
                ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) := by ring
      have htsum_tail : Summable (fun k : ℕ ↦ a (k + N)) :=
        hhas.summable.comp_injective (add_left_injective N)
      have htsum_rpow : Summable (fun k : ℕ ↦ ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1))) := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-((d : ℝ) + 1))) :=
          Real.summable_nat_rpow.mpr (by linarith)
        simpa [Nat.cast_add, add_assoc, add_left_comm, add_comm] using
          (summable_nat_add_iff (N + 2)).mpr hp
      have hsum3 : ∑' k : ℕ, a (k + N) ≤
          (4 * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) *
            ∑' k : ℕ, ((N + k : ℝ) + 2) ^ (-((d : ℝ) + 1)) := by
        rw [← tsum_mul_left]
        exact htsum_tail.tsum_le_tsum hterm (htsum_rpow.mul_left _)
      calc ∑' k : ℕ, a (k + N)
          ≤ (4 * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) *
              (((2 : ℝ) ^ d / (d : ℝ)) * ((N : ℝ) + 2) ^ (-(d : ℝ))) :=
            hsum3.trans (mul_le_mul_of_nonneg_left (tsum_nat_add_rpow_le hd (by omega))
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hlogN_pos.le _)))
        _ = C3 * ((N : ℝ) + 2) ^ (-(d : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
            dsimp [C3]; ring
    have hsq_bound : l2TorusNorm (fun x ↦ f (x + h) - f x) ^ 2 ≤
        Ctot * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
      have h23 : ∑ n ∈ Finset.Ico (N / 2) N, a n + ∑' k : ℕ, a (k + N) ≤
          (C2 + C3) * (2 : ℝ) ^ d * (2 : ℝ) ^ (1 + 2 * γ) *
            (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) := by
        have hsum_23 : (C2 + C3) * (((N : ℝ) + 2) ^ (-(d : ℝ)) *
              (Real.log ((N : ℝ) + 2)) ^ (-(1 + 2 * γ))) ≤
            (C2 + C3) * ((2 : ℝ) ^ d * (2 : ℝ) ^ (1 + 2 * γ) *
              (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ)))) :=
          mul_le_mul_of_nonneg_left hN_comp (by
            have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity)
        linarith
      rw [ha_eq]; dsimp [Ctot]; linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_sq (l2TorusNorm_nonneg _), Real.sqrt_mul hCtot_nn,
      sqrt_rpow_mul_eq hL1_pos.le hL3_pos.le d γ] at hsqrt
    exact hsqrt
  rw [Real.norm_of_nonneg (l2Modulus_nonneg f δ),
    Real.norm_of_nonneg (by positivity : 0 ≤ L1 ^ (-((d : ℝ) / 2)) * L3 ^ (-(1 / 2 : ℝ) - γ))]
  exact hmod_le

/-- For `d ≥ 2`, `γ > 0`, and every `β > d / 2`, `endpointGapWitness d γ` does NOT satisfy
Zhizhiashvili's classical modulus hypothesis (`eq:zhizhiashvili-classical`). -/
theorem not_isBigO_l2Modulus_endpointGapWitness_zhizhiashvili {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ : 0 < γ) {β : ℝ} (hβ : (d : ℝ) / 2 < β) :
    ¬ Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (l2Modulus (endpointGapWitness d γ))
      (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β)) := by
  let f := endpointGapWitness d γ
  have hf_mem : MemLp f 2 (haarTwoPiTorus d) := memLp_two_endpointGapWitness hd hγ
  let j₀ : Fin d := ⟨0, by omega⟩
  let c₁ : ℝ := (3 : ℝ) ^ (-((d : ℝ) + 1)) * (Real.log 2) ^ d * (4 : ℝ) ^ (-(1 + 2 * γ))
  have hc₁_pos : 0 < c₁ := by have := Real.log_pos one_lt_two; positivity
  have hlow_bigO : Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun δ : ℝ ↦
        (Real.log (Real.exp 1 / δ)) ^ (-((d : ℝ) / 2)) *
          (Real.log (Real.log (Real.exp (Real.exp 1) / δ))) ^ (-(1 / 2 : ℝ) - γ))
      (l2Modulus f) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(Real.sqrt c₁)⁻¹, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 / 32, by norm_num, fun δ hδ_dist hδ_mem ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ_mem
    have hδ_lt : δ < 1 / 32 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist; exact hδ_dist
    have hδ1 : δ < 1 := hδ_lt.trans (by norm_num)
    let L1 : ℝ := Real.log (Real.exp 1 / δ)
    let L2 : ℝ := Real.log (Real.exp (Real.exp 1) / δ)
    let L3 : ℝ := Real.log L2
    have hL1_gt1 : 1 < L1 := log_exp_div_gt_one hδ_pos hδ1
    have hL1_pos : 0 < L1 := zero_lt_one.trans hL1_gt1
    have hL2_gt : Real.exp 1 < L2 := log_exp_exp_div_gt_exp_one hδ_pos hδ1
    have hL2_pos : 0 < L2 := lt_trans (Real.exp_pos 1) hL2_gt
    have hL3_pos : 0 < L3 := zero_lt_one.trans (log_log_exp_exp_div_gt_one hδ_pos hδ1)
    let N : ℕ := Nat.log 2 (Nat.floor (2 / δ))
    obtain ⟨hN_ge6, h2N_le, h_lt_2N1⟩ :=
      log2_floor_bracket (x := 2 / δ) (k := 6) ((le_div_iff₀ hδ_pos).mpr (by norm_num; linarith))
    let g : ℕ → ℝ → ℝ := fun n t ↦
      (endpointCoeff d γ n) ^ 2 * (2 - 2 * Real.cos ((2 : ℝ) ^ (n + 1) * t))
    have hg_cont (n : ℕ) : Continuous (g n) := by
      dsimp [g]
      exact continuous_const.mul (continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
    have hcoord_ge (t : ℝ) :
        ∑ n ∈ Finset.Ico N (2 * N), g n t ≤ l2TorusNorm (coordDiff j₀ t f) ^ 2 := by
      have hcoe : (t : AddCircle (2 * Real.pi)) = coordShift j₀ t ⟨0, by omega⟩ :=
        (coordShift_apply_self j₀ t).symm
      have hhas := hasSum_sq_norm_endpointGapWitness_translate_sub hd hγ (coordShift j₀ t) hcoe
      rw [← coordDiff_def j₀ t f] at hhas
      have hcongr : HasSum (fun n : ℕ ↦ g n t) (l2TorusNorm (coordDiff j₀ t f) ^ 2) := by
        refine hhas.congr_fun fun n ↦ ?_
        have hC : Complex.I * ((2 ^ (n + 1) : ℤ) : ℂ) * (t : ℂ) =
            Complex.I * ((((2 : ℝ) ^ (n + 1) * t : ℝ) : ℂ)) := by push_cast; ring
        dsimp [g]; rw [hC, norm_exp_I_mul_sub_one_sq_ep]
      refine (hcongr.summable.sum_le_tsum (Finset.Ico N (2 * N)) fun n _ ↦ ?_).trans_eq
        hcongr.tsum_eq
      dsimp [g]
      exact mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one ((2 : ℝ) ^ (n + 1) * t)])
    have h_int_sum :
        ∑ n ∈ Finset.Ico N (2 * N), ∫ t in (0 : ℝ)..δ, g n t ≤
          ∫ t in (0 : ℝ)..δ, l2TorusNorm (coordDiff j₀ t f) ^ 2 := by
      have hsum_eq : ∑ n ∈ Finset.Ico N (2 * N), ∫ t in (0 : ℝ)..δ, g n t =
          ∫ t in (0 : ℝ)..δ, ∑ n ∈ Finset.Ico N (2 * N), g n t :=
        intervalIntegral_finset_sum_of_continuous (Finset.Ico N (2 * N)) (fun n _ ↦ hg_cont n) 0 δ
      have hsum_int :
          IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Ico N (2 * N), g n t) volume 0 δ :=
        (continuous_finset_sum' (Finset.Ico N (2 * N)) fun n _ ↦ hg_cont n).intervalIntegrable 0 δ
      rw [hsum_eq]
      exact intervalIntegral.integral_mono_on hδ_pos.le hsum_int
        (((continuous_l2TorusNorm_coordDiff j₀ hf_mem).pow 2).intervalIntegrable 0 δ)
        fun t _ ↦ hcoord_ge t
    have h_int_rhs :
        ∫ t in (0 : ℝ)..δ, l2TorusNorm (coordDiff j₀ t f) ^ 2 ≤ δ * l2Modulus f δ ^ 2 := by
      have hmono := intervalIntegral.integral_mono_on hδ_pos.le
        (((continuous_l2TorusNorm_coordDiff j₀ hf_mem).pow 2).intervalIntegrable 0 δ)
        (intervalIntegrable_const (μ := volume) (c := l2Modulus f δ ^ 2)) fun t ht ↦ ?_
      · simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
      · have hle : l2TorusNorm (coordDiff j₀ t f) ≤ l2Modulus f δ := by
          rw [coordDiff_def]
          exact l2TorusNorm_translate_sub_le_l2Modulus hf_mem hδ_pos.le
            ((torusShiftNorm_coordShift_le_abs j₀ t).trans
              (by rw [abs_of_nonneg ht.1]; exact ht.2))
        exact pow_le_pow_left₀ (l2TorusNorm_nonneg _) hle 2
    have h_term_int (n : ℕ) (hn : n ∈ Finset.Ico N (2 * N)) :
        δ * endpointCoeff d γ n ^ 2 ≤ ∫ t in (0 : ℝ)..δ, g n t := by
      let ω : ℝ := (2 : ℝ) ^ (n + 1)
      have hω_pos : 0 < ω := by positivity
      have hωδ_ge : 2 ≤ ω * δ := by
        have h2pow : (2 : ℝ) ^ (N + 1) ≤ ω :=
          pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Finset.mem_Ico.mp hn).1 1)
        have h2d : 2 < (2 : ℝ) ^ (N + 1) * δ := (div_lt_iff₀ hδ_pos).mp h_lt_2N1
        nlinarith
      have hcos_int : ∫ t in (0 : ℝ)..δ, Real.cos (ω * t) = Real.sin (ω * δ) / ω := by
        rw [intervalIntegral.integral_comp_mul_left Real.cos hω_pos.ne', mul_zero,
          integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
      have hg_int_eq : ∫ t in (0 : ℝ)..δ, g n t =
          endpointCoeff d γ n ^ 2 * (2 * δ - 2 * (Real.sin (ω * δ) / ω)) := by
        dsimp [g]
        have hcm := intervalIntegral.integral_const_mul (μ := volume) (endpointCoeff d γ n ^ 2)
          (fun t : ℝ ↦ 2 - 2 * Real.cos (ω * t)) (a := 0) (b := δ)
        have hsub := intervalIntegral.integral_sub (a := 0) (b := δ) (μ := volume)
          (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun t : ℝ ↦ 2 * Real.cos (ω * t))
          intervalIntegrable_const
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
            2 |>.intervalIntegrable 0 δ)
        have hcm2 := intervalIntegral.integral_const_mul (μ := volume) (2 : ℝ)
          (fun t : ℝ ↦ Real.cos (ω * t)) (a := 0) (b := δ)
        rw [show (fun t : ℝ ↦
              endpointCoeff d γ n ^ 2 * (2 - 2 * Real.cos ((2 : ℝ) ^ (n + 1) * t))) =
            fun t : ℝ ↦ endpointCoeff d γ n ^ 2 * (2 - 2 * Real.cos (ω * t)) by rfl,
          hcm, hsub, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hcm2, hcos_int]
        ring
      have hsin_bound : Real.sin (ω * δ) / ω ≤ δ / 2 := by
        have h1 : Real.sin (ω * δ) ≤ 1 := Real.sin_le_one _
        rw [div_le_div_iff₀ hω_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      rw [hg_int_eq]
      have hdiff : δ ≤ 2 * δ - 2 * (Real.sin (ω * δ) / ω) := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hdiff (sq_nonneg (endpointCoeff d γ n))
    have h_fin_sum : (N : ℝ) * endpointCoeff d γ (2 * N) ^ 2 ≤ l2Modulus f δ ^ 2 := by
      have h1 : δ * ∑ n ∈ Finset.Ico N (2 * N), endpointCoeff d γ n ^ 2 ≤
          δ * l2Modulus f δ ^ 2 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum h_term_int).trans (h_int_sum.trans h_int_rhs)
      have h2 : ∑ n ∈ Finset.Ico N (2 * N), endpointCoeff d γ n ^ 2 ≤ l2Modulus f δ ^ 2 := by
        nlinarith [hδ_pos]
      have hcard : (Finset.Ico N (2 * N)).card = N := by simp; omega
      have h3 : (N : ℝ) * endpointCoeff d γ (2 * N) ^ 2 ≤
          ∑ n ∈ Finset.Ico N (2 * N), endpointCoeff d γ n ^ 2 := by
        calc (N : ℝ) * endpointCoeff d γ (2 * N) ^ 2
            = ∑ _n ∈ Finset.Ico N (2 * N), endpointCoeff d γ (2 * N) ^ 2 := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Finset.Ico N (2 * N), endpointCoeff d γ n ^ 2 :=
              Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (endpointCoeff_nonneg d γ (2 * N))
                (endpointCoeff_antitone hγ (Finset.mem_Ico.mp hn).2.le) 2
      exact h3.trans h2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hN_ub : (N : ℝ) ≤ (Real.log 2)⁻¹ * L1 := by
      have h1 := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ N) h2N_le
      rw [Real.log_pow, show 2 / δ = 2 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (one_div_ne_zero hδ_pos.ne')] at h1
      have hL1_eq : L1 = 1 + Real.log (1 / δ) := by
        dsimp [L1]; rw [show Real.exp 1 / δ = Real.exp 1 * (1 / δ) by ring,
          Real.log_mul (Real.exp_pos 1).ne' (one_div_ne_zero hδ_pos.ne'), Real.log_exp]
      have hle_L1 : (N : ℝ) * Real.log 2 ≤ L1 := by linarith [log_two_lt_one]
      have hmul := mul_le_mul_of_nonneg_left hle_L1 (inv_nonneg.mpr hlog2_pos.le)
      rwa [mul_left_comm, inv_mul_cancel₀ hlog2_pos.ne', mul_one] at hmul
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_pow_ge : (3 : ℝ) ^ (-((d : ℝ) + 1)) * (Real.log 2) ^ d * L1 ^ (-(d : ℝ)) ≤
        (N : ℝ) * (((2 * N : ℕ) : ℝ) + 2) ^ (-((d : ℝ) + 1)) := by
      have h2N2_le : ((2 * N : ℕ) : ℝ) + 2 ≤ 3 * (N : ℝ) := by
        exact_mod_cast (by omega : 2 * N + 2 ≤ 3 * N)
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ((2 * N : ℕ) : ℝ) + 2) h2N2_le
        (z := -((d : ℝ) + 1)) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
      have hN_comb : (N : ℝ) * (N : ℝ) ^ (-((d : ℝ) + 1)) = (N : ℝ) ^ (-(d : ℝ)) := by
        calc (N : ℝ) * (N : ℝ) ^ (-((d : ℝ) + 1))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((d : ℝ) + 1)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (-(d : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      have hL1_comp : (Real.log 2) ^ d * L1 ^ (-(d : ℝ)) ≤ (N : ℝ) ^ (-(d : ℝ)) := by
        have h := Real.rpow_le_rpow_of_nonpos hN_pos hN_ub
          (z := -(d : ℝ)) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
        rwa [Real.mul_rpow (inv_nonneg.mpr hlog2_pos.le) hL1_pos.le,
          Real.inv_rpow hlog2_pos.le, Real.rpow_neg hlog2_pos.le, inv_inv,
          Real.rpow_natCast] at h
      calc (3 : ℝ) ^ (-((d : ℝ) + 1)) * (Real.log 2) ^ d * L1 ^ (-(d : ℝ))
          = (3 : ℝ) ^ (-((d : ℝ) + 1)) * ((Real.log 2) ^ d * L1 ^ (-(d : ℝ))) := by ring
        _ ≤ (3 : ℝ) ^ (-((d : ℝ) + 1)) * (N : ℝ) ^ (-(d : ℝ)) := by gcongr
        _ = (N : ℝ) * ((3 : ℝ) ^ (-((d : ℝ) + 1)) * (N : ℝ) ^ (-((d : ℝ) + 1))) := by
            rw [← hN_comb]; ring
        _ ≤ (N : ℝ) * (((2 * N : ℕ) : ℝ) + 2) ^ (-((d : ℝ) + 1)) := by gcongr
    have hlog2N_pos : 0 < Real.log (((2 * N : ℕ) : ℝ) + 2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg (2 * N) : (0 : ℝ) ≤ (2 * N : ℕ))])
    have hlog2N_ge : (4 : ℝ) ^ (-(1 + 2 * γ)) * L3 ^ (-(1 + 2 * γ)) ≤
        (Real.log (((2 * N : ℕ) : ℝ) + 2)) ^ (-(1 + 2 * γ)) := by
      have h2N2_sq : ((2 * N : ℕ) : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by
        have hnat : 2 * N + 2 ≤ N * N := by nlinarith [hN_ge6]
        exact_mod_cast (by simpa [sq] using hnat : 2 * N + 2 ≤ N ^ 2)
      have hlog1 : Real.log (((2 * N : ℕ) : ℝ) + 2) ≤ 2 * Real.log N := by
        have h := Real.log_le_log (by positivity : 0 < ((2 * N : ℕ) : ℝ) + 2) h2N2_sq
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hN_le_L2sq : (N : ℝ) ≤ L2 ^ 2 := by
        have hL1_le_L2 : L1 ≤ L2 := by
          dsimp [L1, L2]; refine Real.log_le_log (div_pos (Real.exp_pos 1) hδ_pos) ?_
          rw [div_le_div_iff₀ hδ_pos hδ_pos]
          have h1e : Real.exp 1 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by
            have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith)
          nlinarith
        have h1 : (Real.log 2)⁻¹ ≤ 2 := by
          have hmul := mul_le_mul_of_nonneg_left
            (by linarith [half_lt_log_two] : (1 / 2 : ℝ) ≤ Real.log 2)
            (inv_nonneg.mpr hlog2_pos.le)
          rw [inv_mul_cancel₀ hlog2_pos.ne'] at hmul; linarith
        have h2 : (N : ℝ) ≤ 2 * L2 :=
          hN_ub.trans (mul_le_mul h1 hL1_le_L2 hL1_pos.le (by norm_num))
        have hL2_ge2 : 2 ≤ L2 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
        nlinarith
      have hlogN : Real.log N ≤ 2 * L3 := by
        have h := Real.log_le_log hN_pos hN_le_L2sq
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      exact (Real.rpow_le_rpow_of_nonpos hlog2N_pos
        (by linarith : Real.log (((2 * N : ℕ) : ℝ) + 2) ≤ 4 * L3)
        (z := -(1 + 2 * γ)) (by linarith)).trans_eq' (by
          rw [Real.mul_rpow (by norm_num) hL3_pos.le])
    have hsq_final : c₁ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) ≤ l2Modulus f δ ^ 2 := by
      have hmul : c₁ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ))) ≤
          (N : ℝ) * endpointCoeff d γ (2 * N) ^ 2 := by
        rw [endpointCoeff_sq (2 * N),
          show (N : ℝ) * ((((2 * N : ℕ) : ℝ) + 2) ^ (-((d : ℝ) + 1)) *
            (Real.log (((2 * N : ℕ) : ℝ) + 2)) ^ (-(1 + 2 * γ))) =
          ((N : ℝ) * (((2 * N : ℕ) : ℝ) + 2) ^ (-((d : ℝ) + 1))) *
            (Real.log (((2 * N : ℕ) : ℝ) + 2)) ^ (-(1 + 2 * γ)) by ring]
        calc c₁ * (L1 ^ (-(d : ℝ)) * L3 ^ (-(1 + 2 * γ)))
            = ((3 : ℝ) ^ (-((d : ℝ) + 1)) * (Real.log 2) ^ d * L1 ^ (-(d : ℝ))) *
                ((4 : ℝ) ^ (-(1 + 2 * γ)) * L3 ^ (-(1 + 2 * γ))) := by dsimp [c₁]; ring
          _ ≤ ((N : ℝ) * (((2 * N : ℕ) : ℝ) + 2) ^ (-((d : ℝ) + 1))) *
                (Real.log (((2 * N : ℕ) : ℝ) + 2)) ^ (-(1 + 2 * γ)) :=
              mul_le_mul hN_pow_ge hlog2N_ge (by positivity) (by positivity)
      exact hmul.trans h_fin_sum
    have hsqrt := Real.sqrt_le_sqrt hsq_final
    rw [Real.sqrt_sq (l2Modulus_nonneg f δ), Real.sqrt_mul hc₁_pos.le,
      sqrt_rpow_mul_eq hL1_pos.le hL3_pos.le d γ] at hsqrt
    have hsc_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁_pos
    have hdiv : L1 ^ (-((d : ℝ) / 2)) * L3 ^ (-(1 / 2 : ℝ) - γ) ≤
        (Real.sqrt c₁)⁻¹ * l2Modulus f δ := by
      rw [← inv_mul_cancel_left₀ hsc_pos.ne' (L1 ^ (-((d : ℝ) / 2)) * L3 ^ (-(1 / 2 : ℝ) - γ))]
      exact mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hsc_pos.le)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ L1 ^ (-((d : ℝ) / 2)) * L3 ^ (-(1 / 2 : ℝ) - γ)),
      Real.norm_of_nonneg (l2Modulus_nonneg f δ)]
    exact hdiv
  intro hzh
  have hcomp := hlow_bigO.trans hzh
  have heq : (fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-β)) =
      fun δ : ℝ ↦ (Real.log (1 / δ)) ^ (-((d : ℝ) / 2) - (β - (d : ℝ) / 2)) := by
    ext δ; congr 1; ring
  rw [heq] at hcomp
  exact not_isBigO_double_log_rpow d hγ (sub_pos.mpr hβ) hcomp

end Papers.arxiv_2606_21637
