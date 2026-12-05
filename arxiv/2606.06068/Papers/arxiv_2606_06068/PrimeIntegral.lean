module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.Basic
import TauCeti.NumberTheory.PrimeCounting

/-!
# Prime-Counting and Improper-Integral Asymptotics

This module establishes the asymptotic $p_m \sim m \log m$ for the $m$-th prime together with the
improper integral upper and lower bounds for $x \log x \, e^{-\eta x \log x}$ as $\eta \to 0^+$
used in Section 5 of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime
Partition Function* (`arXiv:2606.06068v1`).

## Main declarations

- `Papers.arxiv_2606_06068.nth_prime_isEquivalent_mul_log`
- `Papers.arxiv_2606_06068.integrableOn_mul_log_exp_Ioi`
- `Papers.arxiv_2606_06068.eventually_integral_mul_log_exp_le`
- `Papers.arxiv_2606_06068.eventually_le_integral_mul_log_exp`

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 5 (lines 556–569, 591–595):
  improper integral bounds.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

/-! ### Asymptotics of the $m$-th Prime -/

private lemma tendsto_log_div_rpow_one_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_one] using h

private lemma tendsto_log_div_rpow_two_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y ^ 2) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop two_pos).tendsto_div_nhds_zero
  simpa only [Real.rpow_two] using h

private lemma tendsto_inv_one_div_atTop :
    Tendsto (fun η : ℝ ↦ 1 / η) (𝓝[>] 0) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private lemma tendsto_log_inv_atTop :
    Tendsto (fun η : ℝ ↦ Real.log (1 / η)) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_one_div_atTop

/-- **Asymptotic of the $m$-th prime**: $p_m \sim m \log m$ as $m \to \infty$ (with 0-indexed
`Nat.nth Nat.Prime m`), deduced from `Nat.tendsto_primeCounting_floor_div_div_log` and
`Nat.primeCounting_nth_prime`. -/
theorem nth_prime_isEquivalent_mul_log :
    (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ)) ~[atTop] fun m : ℕ ↦ (m : ℝ) * Real.log m := by
  have hnth_atTop : Tendsto (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h_pnt_comp :
      Tendsto (fun m : ℕ ↦
        (Nat.primeCounting ⌊(Nat.nth Nat.Prime m : ℝ)⌋₊ : ℝ) /
          ((Nat.nth Nat.Prime m : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ)))
        atTop (𝓝 1) :=
    Nat.tendsto_primeCounting_floor_div_div_log.comp hnth_atTop
  have h_mp1_div :
      Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * Real.log (Nat.nth Nat.Prime m : ℝ) /
        (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 1) := by
    refine h_pnt_comp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _hm
    rw [Nat.floor_natCast, Nat.primeCounting_nth_prime, Nat.cast_add, Nat.cast_one,
      div_div_eq_mul_div]
  have h_m_div_mp1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _hm
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp
    ring
  have h_m_logp_div_p :
      Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log (Nat.nth Nat.Prime m : ℝ) /
        (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 1) := by
    have hmul := h_mp1_div.mul h_m_div_mp1
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _hm
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hp_ne : (Nat.nth Nat.Prime m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_nth_prime m).ne_zero
    field_simp
  have h_log_diff :
      Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) * Real.log (Nat.nth Nat.Prime m : ℝ) /
        (Nat.nth Nat.Prime m : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.continuousAt_log one_ne_zero).tendsto.comp h_m_logp_div_p
    rw [Function.comp_def, Real.log_one] at h0
    exact h0
  have h_logp_atTop : Tendsto (fun m : ℕ ↦ Real.log (Nat.nth Nat.Prime m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnth_atTop
  have h_loglog_div :
      Tendsto (fun m : ℕ ↦ Real.log (Real.log (Nat.nth Nat.Prime m : ℝ)) /
        Real.log (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_rpow_one_atTop.comp h_logp_atTop
  have h_diff_div_logp :
      Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) * Real.log (Nat.nth Nat.Prime m : ℝ) /
        (Nat.nth Nat.Prime m : ℝ)) / Real.log (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 0) :=
    h_log_diff.div_atTop h_logp_atTop
  have h_logm_div_logp :
      Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 1) := by
    have hlin : Tendsto (fun m : ℕ ↦
        1 + Real.log ((m : ℝ) * Real.log (Nat.nth Nat.Prime m : ℝ) /
          (Nat.nth Nat.Prime m : ℝ)) / Real.log (Nat.nth Nat.Prime m : ℝ) -
        Real.log (Real.log (Nat.nth Nat.Prime m : ℝ)) /
          Real.log (Nat.nth Nat.Prime m : ℝ)) atTop (𝓝 (1 + 0 - 0)) :=
      (tendsto_const_nhds.add h_diff_div_logp).sub h_loglog_div
    norm_num at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have hp_gt1 : (1 : ℝ) < (Nat.nth Nat.Prime m : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime m).one_lt
    have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime m : ℝ) := by linarith
    have hlogp_pos : 0 < Real.log (Nat.nth Nat.Prime m : ℝ) := Real.log_pos hp_gt1
    rw [Real.log_div (mul_pos hm_pos hlogp_pos).ne' hp_pos.ne',
      Real.log_mul hm_pos.ne' hlogp_pos.ne']
    have hlogp_ne : Real.log (Nat.nth Nat.Prime m : ℝ) ≠ 0 := hlogp_pos.ne'
    field_simp
    ring
  have h_p_div_mlogm :
      Tendsto (fun m : ℕ ↦ (Nat.nth Nat.Prime m : ℝ) / ((m : ℝ) * Real.log m)) atTop (𝓝 1) := by
    have hinv := (h_m_logp_div_p.mul h_logm_div_logp).inv₀ (by norm_num)
    norm_num at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm_gt1).ne'
    have hp_gt1 : (1 : ℝ) < (Nat.nth Nat.Prime m : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime m).one_lt
    have hp_ne : (Nat.nth Nat.Prime m : ℝ) ≠ 0 := by linarith
    have hlogp_ne : Real.log (Nat.nth Nat.Prime m : ℝ) ≠ 0 := (Real.log_pos hp_gt1).ne'
    field_simp
  have hne : ∀ᶠ m : ℕ in atTop, (m : ℝ) * Real.log m ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
    exact (mul_pos (by linarith) (Real.log_pos hm_gt1)).ne'
  exact (isEquivalent_iff_tendsto_one hne).mpr h_p_div_mlogm

/-! ### Improper Integral and Sum-to-Integral Bounds for $x \log x \, e^{-\eta x \log x}$ -/

/-- Integrability of $x \log x \, e^{-\eta x \log x}$ on $(a, \infty)$ for $\eta > 0$ and
$a \ge 1$. -/
theorem integrableOn_mul_log_exp_Ioi {η a : ℝ} (hη : 0 < η) (ha : 1 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.log x * Real.exp (-η * x * Real.log x)) (Ioi a) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.log x * Real.exp (-η * x * Real.log x))
      (Ici a) := by
    refine (continuousOn_id.mul (Real.continuousOn_log.mono ?_)).mul ?_
    · intro x hx
      exact (lt_of_lt_of_le one_pos (ha.trans hx)).ne'
    · refine Real.continuous_exp.comp_continuousOn ?_
      exact (continuousOn_const.mul continuousOn_id).mul (Real.continuousOn_log.mono fun x hx ↦
        (lt_of_lt_of_le one_pos (ha.trans hx)).ne')
  have hbigO : (fun x : ℝ ↦ x * Real.log x * Real.exp (-η * x * Real.log x)) =O[atTop]
      fun x : ℝ ↦ Real.exp (-(η / 2) * x) := by
    refine Asymptotics.IsBigO.of_bound (2 / η) ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le one_pos hlog_ge1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx_pos.le hlog_pos.le) (Real.exp_pos _).le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hlin := Real.add_one_le_exp (η * x * Real.log x / 2)
    have h1 : x * Real.log x ≤ (2 / η) * Real.exp (η * x * Real.log x / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      linarith
    have h2 : Real.exp (η * x * Real.log x / 2) * Real.exp (-η * x * Real.log x) =
        Real.exp (-(η / 2) * (x * Real.log x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (-(η / 2) * (x * Real.log x)) ≤ Real.exp (-(η / 2) * x) := by
      refine Real.exp_le_exp.mpr ?_
      have hx_le : x ≤ x * Real.log x := le_mul_of_one_le_right hx_pos.le hlog_ge1
      nlinarith
    calc x * Real.log x * Real.exp (-η * x * Real.log x)
        ≤ ((2 / η) * Real.exp (η * x * Real.log x / 2)) * Real.exp (-η * x * Real.log x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (2 / η) * (Real.exp (η * x * Real.log x / 2) * Real.exp (-η * x * Real.log x)) := by ring
      _ = (2 / η) * Real.exp (-(η / 2) * (x * Real.log x)) := by rw [h2]
      _ ≤ (2 / η) * Real.exp (-(η / 2) * x) :=
          mul_le_mul_of_nonneg_left h3 (div_nonneg two_pos.le hη.le)
  exact integrable_of_isBigO_exp_neg (half_pos hη) hcont hbigO

private lemma integral_mul_exp_neg_Ioi_zero :
    ∫ z : ℝ in Ioi 0, z * Real.exp (-z) = 1 := by
  have heq : ∫ z : ℝ in Ioi 0, z * Real.exp (-z) =
      ∫ z : ℝ in Ioi 0, Real.exp (-z) * z ^ ((2 : ℝ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _hz ↦ ?_
    norm_num [Real.rpow_one, mul_comm]
  rw [heq, ← Real.Gamma_eq_integral two_pos]
  norm_num

private lemma integrableOn_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent two_pos).congr_fun ?_ measurableSet_Ioi
  intro z _hz
  norm_num [Real.rpow_one, mul_comm]

private lemma integrableOn_z_exp_div_log {η a : ℝ} (hη : 0 < η) (ha : Real.exp 1 ≤ a) :
    IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / η)) (Ioi (η * a * Real.log a)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hloga_ge1 : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ha
  have hz0_pos : 0 < η * a * Real.log a := by positivity
  have h_aloga_gt1 : 1 < a * Real.log a := by
    have : 2 < a := lt_of_lt_of_le Real.exp_one_gt_two ha
    nlinarith
  have hlog_aloga_pos : 0 < Real.log (a * Real.log a) := Real.log_pos h_aloga_gt1
  have hbase : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z)) (Ioi (η * a * Real.log a)) :=
    integrableOn_mul_exp_neg_Ioi_zero.mono_set (Ioi_subset_Ioi hz0_pos.le)
  have hcont_z : ContinuousOn (fun z : ℝ ↦ z * Real.exp (-z) / Real.log (z / η))
      (Ioi (η * a * Real.log a)) := by
    refine (continuousOn_id.mul (Real.continuous_exp.comp continuous_neg).continuousOn).div ?_ ?_
    · refine Real.continuousOn_log.comp (continuousOn_id.div_const η) fun z hz ↦ ?_
      exact (div_pos (hz0_pos.trans hz) hη).ne'
    · intro z hz
      have hz_div : a * Real.log a < z / η := (lt_div_iff₀ hη).mpr (by linarith [mem_Ioi.mp hz])
      exact (hlog_aloga_pos.trans (Real.log_lt_log (by positivity) hz_div)).ne'
  refine (hbase.const_mul (1 / Real.log (a * Real.log a))).mono'
    (hcont_z.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz_pos : 0 < z := hz0_pos.trans hz
  have hz_div : a * Real.log a ≤ z / η := (le_div_iff₀ hη).mpr (by linarith [mem_Ioi.mp hz])
  have hlog_ge : Real.log (a * Real.log a) ≤ Real.log (z / η) :=
    Real.log_le_log (by positivity) hz_div
  have hnum_nn : 0 ≤ z * Real.exp (-z) := mul_nonneg hz_pos.le (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (hlog_aloga_pos.trans_le hlog_ge).le),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left hnum_nn hlog_aloga_pos hlog_ge

private lemma integral_change_of_vars_mul_log {η a : ℝ} (hη : 0 < η) (ha : Real.exp 1 ≤ a) :
    ∫ x : ℝ in Ioi a,
      ((η * x * Real.log x) * Real.exp (-(η * x * Real.log x)) /
        Real.log (x * Real.log x)) * (η * (Real.log x + 1)) =
      ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) := by
  let f : ℝ → ℝ := fun x ↦ η * x * Real.log x
  let f' : ℝ → ℝ := fun x ↦ η * (Real.log x + 1)
  let g : ℝ → ℝ := fun z ↦ z * Real.exp (-z) / Real.log (z / η)
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hloga_ge1 : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ha
  have ha_gt1 : 1 < a := lt_of_lt_of_le (by linarith [Real.exp_one_gt_two]) ha
  have hf_cont : ContinuousOn f (Ici a) :=
    (continuousOn_const.mul continuousOn_id).mul
      (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans_le hx).ne')
  have hf_top : Tendsto f atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.log x) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
    simpa [f, mul_assoc] using Tendsto.const_mul_atTop hη h1
  have hf_deriv : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans hx
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have hd' : HasDerivAt f (f' x) x := by
      refine (hd.const_mul η).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards with t
        simp [f, mul_assoc]
      · simp [f', hx_pos.ne', add_comm]
    exact hd'.hasDerivWithinAt
  have himg_sub : f '' Ici a ⊆ Ici (η * Real.exp 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < x := ha_pos.trans_le hx
    have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx)
    have h_ex_le : Real.exp 1 ≤ x * Real.log x := by
      calc Real.exp 1 ≤ a := ha
        _ ≤ x := hx
        _ = x * 1 := (mul_one x).symm
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlogx hx_pos.le
    dsimp only [f]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h_ex_le hη.le
  have hg_cont_Ici : ContinuousOn g (Ici (η * Real.exp 1)) := by
    refine (continuousOn_id.mul (Real.continuous_exp.comp continuous_neg).continuousOn).div ?_ ?_
    · refine Real.continuousOn_log.comp (continuousOn_id.div_const η) fun z hz ↦ ?_
      have hz_ge : Real.exp 1 ≤ z / η := (le_div_iff₀ hη).mpr (by linarith [mem_Ici.mp hz])
      exact (lt_of_lt_of_le (Real.exp_pos 1) hz_ge).ne'
    · intro z hz
      have hz_ge : Real.exp 1 ≤ z / η := (le_div_iff₀ hη).mpr (by linarith [mem_Ici.mp hz])
      have hlog_ge : 1 ≤ Real.log (z / η) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hz_ge
      linarith
  have hg_int_Ici : IntegrableOn g (Ici (η * Real.exp 1)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hbase : IntegrableOn (fun z : ℝ ↦ z * Real.exp (-z)) (Ioi (η * Real.exp 1)) :=
      integrableOn_mul_exp_neg_Ioi_zero.mono_set (Ioi_subset_Ioi (by positivity))
    refine hbase.mono' ((hg_cont_Ici.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz_pos : 0 < z := lt_trans (by positivity) hz
    have hz_ge : Real.exp 1 ≤ z / η := (le_div_iff₀ hη).mpr (by linarith [mem_Ioi.mp hz])
    have hlog_ge : 1 ≤ Real.log (z / η) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hz_ge
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hz_pos.le (Real.exp_pos _).le) (by linarith))]
    exact div_le_self (mul_nonneg hz_pos.le (Real.exp_pos _).le) hlog_ge
  have hg2_int : IntegrableOn (fun x : ℝ ↦ (g ∘ f) x * f' x) (Ici a) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hbase := (integrableOn_mul_log_exp_Ioi hη ha_gt1.le).const_mul (2 * η ^ 2)
    have hcont_comp : ContinuousOn (fun x : ℝ ↦ (g ∘ f) x * f' x) (Ioi a) :=
      (hg_cont_Ici.comp (hf_cont.mono Ioi_subset_Ici_self) fun x hx ↦
        himg_sub (mem_image_of_mem f (Ioi_subset_Ici_self hx))).mul
        (continuousOn_const.mul
          ((Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne').add
            continuousOn_const))
    refine hbase.mono' (hcont_comp.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := ha_pos.trans hx
    have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx.le)
    have hf_div : f x / η = x * Real.log x := by
      dsimp only [f]
      field_simp [hη.ne']
    have hlog_ux : Real.log x ≤ Real.log (x * Real.log x) :=
      Real.log_le_log hx_pos (le_mul_of_one_le_right hx_pos.le hlogx)
    have hlog_ux_pos : 0 < Real.log (x * Real.log x) :=
      lt_of_lt_of_le zero_lt_one (hlogx.trans hlog_ux)
    have hratio_le : (Real.log x + 1) / Real.log (x * Real.log x) ≤ 2 := by
      rw [div_le_iff₀ hlog_ux_pos]
      linarith
    have hval_eq : (g ∘ f) x * f' x =
        η ^ 2 * (x * Real.log x * Real.exp (-η * x * Real.log x)) *
          ((Real.log x + 1) / Real.log (x * Real.log x)) := by
      dsimp only [Function.comp_apply, g, f, f']
      rw [hf_div]
      have hneg : -(η * x * Real.log x) = -η * x * Real.log x := by ring
      rw [hneg]
      ring
    rw [hval_eq, Real.norm_of_nonneg (by positivity)]
    have hprod_nn : 0 ≤ x * Real.log x * Real.exp (-η * x * Real.log x) := by positivity
    calc η ^ 2 * (x * Real.log x * Real.exp (-η * x * Real.log x)) *
          ((Real.log x + 1) / Real.log (x * Real.log x))
        ≤ η ^ 2 * (x * Real.log x * Real.exp (-η * x * Real.log x)) * 2 :=
          mul_le_mul_of_nonneg_left hratio_le (mul_nonneg (sq_nonneg η) hprod_nn)
      _ = 2 * η ^ 2 * (x * Real.log x * Real.exp (-η * x * Real.log x)) := by ring
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hf_top hf_deriv
    (hg_cont_Ici.mono ((image_mono Ioi_subset_Ici_self).trans himg_sub))
    (hg_int_Ici.mono_set himg_sub) hg2_int
  refine (setIntegral_congr_fun measurableSet_Ioi fun x _hx ↦ ?_).trans hcov
  dsimp only [Function.comp_apply, g, f, f']
  have hf_div : η * x * Real.log x / η = x * Real.log x := by field_simp [hη.ne']
  rw [hf_div]

private lemma eventually_integral_mul_log_exp_le_of_lt_one {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        (1 + ξ) / (η ^ 2 * Real.log (1 / η)) := by
  have h_lim_a : Tendsto (fun x : ℝ ↦ (Real.log x + 1) / Real.log (x * Real.log x))
      atTop (𝓝 1) := by
    have h_ll : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
      tendsto_log_div_rpow_one_atTop.comp Real.tendsto_log_atTop
    have h_inv : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h_comb : Tendsto
        (fun x : ℝ ↦ (1 + 1 / Real.log x) / (1 + Real.log (Real.log x) / Real.log x))
        atTop (𝓝 ((1 + 0) / (1 + 0))) :=
      (tendsto_const_nhds.add h_inv).div (tendsto_const_nhds.add h_ll) (by norm_num)
    norm_num at h_comb
    refine h_comb.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hx
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog_ge1
    rw [Real.log_mul hx_pos.ne' hlog_pos.ne']
    field_simp [hlog_pos.ne']
  obtain ⟨A, hA⟩ :=
    eventually_atTop.mp (h_lim_a.eventually (Ici_mem_nhds (by linarith : 1 - ξ / 8 < 1)))
  let a : ℝ := max (Real.exp 1) A
  have ha_exp : Real.exp 1 ≤ a := le_max_left _ _
  have ha_gt2 : 2 < a := lt_of_lt_of_le Real.exp_one_gt_two ha_exp
  have ha_gt1 : 1 < a := one_lt_two.trans ha_gt2
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt1
  have hloga_ge1 : 1 ≤ Real.log a := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ha_exp
  have ha_bound : ∀ x : ℝ, a ≤ x → (1 - ξ / 8) * Real.log (x * Real.log x) ≤ Real.log x + 1 := by
    intro x hx
    have hxA : A ≤ x := (le_max_right _ _).trans hx
    have hx_pos : 0 < x := ha_pos.trans_le hx
    have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx)
    have hx1 : 1 < x := ha_gt1.trans_le hx
    have hux_gt1 : 1 < x * Real.log x :=
      hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlogx)
    exact (le_div_iff₀ (Real.log_pos hux_gt1)).mp (hA x hxA)
  have h_ll_zero : Tendsto (fun η : ℝ ↦ Real.log (Real.log (1 / η)) / Real.log (1 / η))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_div_rpow_one_atTop.comp tendsto_log_inv_atTop
  have h_eta2_log : Tendsto (fun η : ℝ ↦ η ^ 2 * Real.log (1 / η)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_log_div_rpow_two_atTop.comp tendsto_inv_one_div_atTop).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    dsimp only [Function.comp_apply]
    field_simp [hη_pos.ne']
  let I₁ : ℝ := a * (a * Real.log a)
  have h_term1_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      I₁ ≤ (ξ / 4) / (η ^ 2 * Real.log (1 / η)) := by
    have hI₁ : 0 < I₁ := by
      have : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga_ge1
      positivity
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0,
      h_eta2_log.eventually (Iic_mem_nhds (div_pos (by linarith : 0 < ξ / 4) hI₁))]
      with η hη hlog hsmall
    have hpos : 0 < η ^ 2 * Real.log (1 / η) := mul_pos (sq_pos_of_pos hη) hlog
    rw [le_div_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left (mem_Iic.mp hsmall) hI₁.le
    rwa [mul_div_cancel₀ _ hI₁.ne'] at hmul
  have h_mid_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      η * a * Real.log a ≤ 1 / (Real.log (1 / η)) ^ 2 := by
    have h_prod : Tendsto (fun y : ℝ ↦ (Real.log y) ^ 2 / y) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
      have h2 := h1.pow 2
      norm_num at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y hy
      rw [div_pow, ← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hy.le]
      norm_num
    have h_lim := (h_prod.comp tendsto_inv_one_div_atTop).const_mul (a * Real.log a)
    rw [mul_zero] at h_lim
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 1,
      h_lim.eventually (Iic_mem_nhds one_pos)] with η hη hlog hsmall
    have hη_pos : 0 < η := hη
    have hlog2_pos : 0 < (Real.log (1 / η)) ^ 2 := sq_pos_of_pos (zero_lt_one.trans hlog)
    rw [le_div_iff₀ hlog2_pos]
    dsimp only [Function.comp_apply] at hsmall
    have hrew : a * Real.log a * ((Real.log (1 / η)) ^ 2 / (1 / η)) =
        (η * a * Real.log a) * (Real.log (1 / η)) ^ 2 := by
      field_simp [hη_pos.ne']
    rw [← hrew]
    exact hsmall
  let C_mid : ℝ := 1 / ((1 - ξ / 8) * Real.log (a * Real.log a))
  have h_aloga_gt1 : 1 < a * Real.log a := by nlinarith
  have hC_mid_pos : 0 < C_mid :=
    div_pos one_pos (mul_pos (by linarith) (Real.log_pos h_aloga_gt1))
  have h_term2_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      C_mid / (Real.log (1 / η)) ^ 2 ≤ (ξ / 4) / Real.log (1 / η) := by
    filter_upwards [tendsto_log_inv_atTop.eventually_ge_atTop (4 * C_mid / ξ)] with η hlog
    have hlog_pos : 0 < Real.log (1 / η) := lt_of_lt_of_le (by positivity) hlog
    rw [sq, div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    rw [div_le_iff₀ hlog_pos]
    have hmul := (div_le_iff₀ hξ0).mp hlog
    linarith
  let κ : ℝ := (1 + ξ / 2) * (1 - ξ / 8)
  have hκ_gt1 : 1 < κ := by
    dsimp only [κ]
    nlinarith [sq_pos_of_pos hξ0]
  have h_term3_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      (1 / (1 - ξ / 8)) / (1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η)) ≤
        1 + ξ / 2 := by
    have h_inv_lt1 : 1 / κ < 1 := (div_lt_one (by linarith)).mpr hκ_gt1
    have h_target_pos : 0 < 1 - 1 / κ := sub_pos.mpr h_inv_lt1
    filter_upwards [h_ll_zero.eventually (Iic_mem_nhds (half_pos h_target_pos))] with η hll
    have h2ll : 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η) ≤ 1 - 1 / κ := by
      have h : Real.log (Real.log (1 / η)) / Real.log (1 / η) ≤ (1 - 1 / κ) / 2 := mem_Iic.mp hll
      rw [mul_div_assoc]
      linarith
    have hden_ge : 1 / κ ≤ 1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η) := by linarith
    have h1_κ_pos : 0 < 1 / κ := div_pos one_pos (by linarith)
    have h1_neg_pos : 0 < 1 - ξ / 8 := by linarith [hξ1]
    calc (1 / (1 - ξ / 8)) / (1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η))
        ≤ (1 / (1 - ξ / 8)) / (1 / κ) :=
          div_le_div_of_nonneg_left (div_nonneg zero_le_one h1_neg_pos.le) h1_κ_pos hden_ge
      _ = 1 + ξ / 2 := by
          dsimp only [κ]
          have hne : 1 - ξ / 8 ≠ 0 := h1_neg_pos.ne'
          have h8 : 8 - ξ ≠ 0 := by linarith [hξ1]
          field_simp [hne, h8]
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop (Real.exp 1),
    h_term1_ev, h_mid_ev, h_term2_ev, h_term3_ev] with η hη hlog_gt_e ht1 hmid ht2 ht3
  have hη_pos : 0 < η := hη
  have hlog_pos : 0 < Real.log (1 / η) := lt_trans (Real.exp_pos 1) hlog_gt_e
  have hint_full := integrableOn_mul_log_exp_Ioi hη_pos le_rfl
  have hsplit : ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) =
      (∫ x : ℝ in Ioc 1 a, x * Real.log x * Real.exp (-η * x * Real.log x)) +
        ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi ha_gt1.le)),
      Ioc_union_Ioi_eq_Ioi ha_gt1.le]
  have hpiece1 : ∫ x : ℝ in Ioc 1 a, x * Real.log x * Real.exp (-η * x * Real.log x) ≤ I₁ := by
    have hconst_le : ∫ x : ℝ in Ioc 1 a, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        ∫ _x : ℝ in Ioc 1 a, a * Real.log a := by
      refine setIntegral_mono_on (hint_full.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := zero_lt_one.trans hx.1
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx.1.le
      have hexp_le1 : Real.exp (-η * x * Real.log x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ η * x * Real.log x := by positivity
        linarith
      calc x * Real.log x * Real.exp (-η * x * Real.log x)
          ≤ x * Real.log x * 1 := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hx_pos.le hlog_nn)
        _ = x * Real.log x := mul_one _
        _ ≤ a * Real.log a :=
          mul_le_mul hx.2 (Real.log_le_log hx_pos hx.2) hlog_nn ha_pos.le
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ha_gt1.le, smul_eq_mul] at hconst_le
    have hsub_le : (a - 1) * (a * Real.log a) ≤ a * (a * Real.log a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hconst_le.trans hsub_le
  have hpiece2_cov :
      ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        (1 / ((1 - ξ / 8) * η ^ 2)) *
          ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) := by
    rw [← integral_change_of_vars_mul_log hη_pos ha_exp, ← integral_const_mul]
    refine setIntegral_mono_on (hint_full.mono_set (Ioi_subset_Ioi ha_gt1.le)) ?_
      measurableSet_Ioi fun x hx ↦ ?_
    · have hbase2 := (hint_full.mono_set (Ioi_subset_Ioi ha_gt1.le)).const_mul (2 / (1 - ξ / 8))
      have hcont2 : ContinuousOn
          (fun x : ℝ ↦ 1 / ((1 - ξ / 8) * η ^ 2) *
            ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
              Real.log (x * Real.log x)) * (η * (Real.log x + 1)))) (Ioi a) := by
        refine continuousOn_const.mul ?_
        refine ((((continuousOn_const.mul continuousOn_id).mul
          (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')).mul
          (Real.continuous_exp.comp_continuousOn ?_)).div ?_ ?_).mul ?_
        · exact ((continuousOn_const.mul continuousOn_id).mul
            (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')).neg
        · refine Real.continuousOn_log.comp
            (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')) ?_
          intro x hx
          have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos (mem_Ioi.mp hx).le)
          exact (mul_pos (ha_pos.trans hx) (lt_of_lt_of_le zero_lt_one hlogx)).ne'
        · intro x hx
          have hx_pos : 0 < x := ha_pos.trans hx
          have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx.le)
          have hx1 : 1 < x := ha_gt1.trans hx
          have hux_gt1 : 1 < x * Real.log x :=
            hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlogx)
          exact (Real.log_pos hux_gt1).ne'
        · exact continuousOn_const.mul
            ((Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne').add continuousOn_const)
      refine hbase2.mono' (hcont2.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := ha_pos.trans hx
      have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx.le)
      have hx1 : 1 < x := ha_gt1.trans hx
      have hux_gt1 : 1 < x * Real.log x :=
        hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlogx)
      have hlog_ux : Real.log x ≤ Real.log (x * Real.log x) :=
        Real.log_le_log hx_pos (le_mul_of_one_le_right hx_pos.le hlogx)
      have hlog_ux_pos : 0 < Real.log (x * Real.log x) := Real.log_pos hux_gt1
      have hrew : 1 / ((1 - ξ / 8) * η ^ 2) *
          ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
            Real.log (x * Real.log x)) * (η * (Real.log x + 1))) =
          ((Real.log x + 1) / ((1 - ξ / 8) * Real.log (x * Real.log x))) *
            (x * Real.log x * Real.exp (-η * x * Real.log x)) := by
        have hneg : -(η * x * Real.log x) = -η * x * Real.log x := by ring
        rw [hneg]
        field_simp [hη_pos.ne', (by linarith : 1 - ξ / 8 ≠ 0), hlog_ux_pos.ne']
      have hval_nn : 0 ≤ x * Real.log x * Real.exp (-η * x * Real.log x) :=
        mul_nonneg (mul_nonneg hx_pos.le (by linarith)) (Real.exp_pos _).le
      have hrat_nn : 0 ≤ (Real.log x + 1) / ((1 - ξ / 8) * Real.log (x * Real.log x)) :=
        div_nonneg (by linarith) (mul_nonneg (by linarith) hlog_ux_pos.le)
      rw [hrew, Real.norm_of_nonneg (mul_nonneg hrat_nn hval_nn)]
      refine mul_le_mul_of_nonneg_right ?_ hval_nn
      rw [div_le_div_iff₀ (mul_pos (by linarith) hlog_ux_pos) (by linarith)]
      nlinarith
    · have hx_pos : 0 < x := ha_pos.trans hx
      have hlogx : 1 ≤ Real.log x := hloga_ge1.trans (Real.log_le_log ha_pos hx.le)
      have hx1 : 1 < x := ha_gt1.trans hx
      have hux_gt1 : 1 < x * Real.log x :=
        hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlogx)
      have hlog_ux_pos : 0 < Real.log (x * Real.log x) := Real.log_pos hux_gt1
      have hbound_x := ha_bound x hx.le
      have hratio_ge : 1 ≤ (Real.log x + 1) / ((1 - ξ / 8) * Real.log (x * Real.log x)) :=
        (one_le_div (mul_pos (by linarith) hlog_ux_pos)).mpr hbound_x
      have hrew : 1 / ((1 - ξ / 8) * η ^ 2) *
          ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
            Real.log (x * Real.log x)) * (η * (Real.log x + 1))) =
          ((Real.log x + 1) / ((1 - ξ / 8) * Real.log (x * Real.log x))) *
            (x * Real.log x * Real.exp (-η * x * Real.log x)) := by
        have hneg : -(η * x * Real.log x) = -η * x * Real.log x := by ring
        rw [hneg]
        field_simp [hη_pos.ne', (by linarith : 1 - ξ / 8 ≠ 0), hlog_ux_pos.ne']
      rw [hrew]
      have hval_nn : 0 ≤ x * Real.log x * Real.exp (-η * x * Real.log x) :=
        mul_nonneg (mul_nonneg hx_pos.le (by linarith)) (Real.exp_pos _).le
      exact le_mul_of_one_le_left hval_nn hratio_ge
  let z₀ : ℝ := η * a * Real.log a
  let M_η : ℝ := 1 / (Real.log (1 / η)) ^ 2
  have hz₀_pos : 0 < z₀ := mul_pos (mul_pos hη_pos ha_pos) (lt_of_lt_of_le zero_lt_one hloga_ge1)
  have hz₀_le_M : z₀ ≤ M_η := hmid
  have hint_z := integrableOn_z_exp_div_log hη_pos ha_exp
  have hz_split :
      ∫ z : ℝ in Ioi z₀, z * Real.exp (-z) / Real.log (z / η) =
        (∫ z : ℝ in Ioc z₀ M_η, z * Real.exp (-z) / Real.log (z / η)) +
          ∫ z : ℝ in Ioi M_η, z * Real.exp (-z) / Real.log (z / η) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_z.mono_set Ioc_subset_Ioi_self) (hint_z.mono_set (Ioi_subset_Ioi hz₀_le_M)),
      Ioc_union_Ioi_eq_Ioi hz₀_le_M]
  have hlog_aloga_pos : 0 < Real.log (a * Real.log a) := Real.log_pos h_aloga_gt1
  have hz_part1 :
      ∫ z : ℝ in Ioc z₀ M_η, z * Real.exp (-z) / Real.log (z / η) ≤
        M_η / Real.log (a * Real.log a) := by
    have hle_const : ∫ z : ℝ in Ioc z₀ M_η, z * Real.exp (-z) / Real.log (z / η) ≤
        ∫ _z : ℝ in Ioc z₀ M_η, 1 / Real.log (a * Real.log a) := by
      refine setIntegral_mono_on (hint_z.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun z hz ↦ ?_
      have hz_pos : 0 < z := hz₀_pos.trans hz.1
      have hze_le1 : z * Real.exp (-z) ≤ 1 := by
        have h1 := Real.add_one_le_exp z
        have h2 : (z + 1) * Real.exp (-z) ≤ Real.exp z * Real.exp (-z) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
        have h3 : 0 ≤ Real.exp (-z) := (Real.exp_pos _).le
        linarith
      have hz_div : a * Real.log a ≤ z / η := by
        rw [le_div_iff₀ hη_pos]
        have : z₀ < z := hz.1
        dsimp only [z₀] at this
        linarith
      have hlog_ge : Real.log (a * Real.log a) ≤ Real.log (z / η) :=
        Real.log_le_log (by positivity) hz_div
      have hnum_nn : 0 ≤ z * Real.exp (-z) := mul_nonneg hz_pos.le (Real.exp_pos _).le
      exact (div_le_div_of_nonneg_left hnum_nn hlog_aloga_pos hlog_ge).trans
        (div_le_div_of_nonneg_right hze_le1 hlog_aloga_pos.le)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hz₀_le_M, smul_eq_mul] at hle_const
    have hsub_le : (M_η - z₀) * (1 / Real.log (a * Real.log a)) ≤
        M_η / Real.log (a * Real.log a) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hlog_aloga_pos.le
    exact hle_const.trans hsub_le
  have hlog_M_pos : 0 < Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)) := by
    have hu_pos : 0 < Real.log (1 / η) / 2 := half_pos hlog_pos
    have hlu := Real.log_le_sub_one_of_pos hu_pos
    have hlog_div : Real.log (Real.log (1 / η) / 2) = Real.log (Real.log (1 / η)) - Real.log 2 :=
      Real.log_div hlog_pos.ne' two_ne_zero
    linarith [Real.log_two_lt_d9]
  have hz_part2 :
      ∫ z : ℝ in Ioi M_η, z * Real.exp (-z) / Real.log (z / η) ≤
        1 / (Real.log (1 / η) - 2 * Real.log (Real.log (1 / η))) := by
    have hle_dom :
        ∫ z : ℝ in Ioi M_η, z * Real.exp (-z) / Real.log (z / η) ≤
          ∫ z : ℝ in Ioi M_η,
            (1 / (Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)))) *
              (z * Real.exp (-z)) := by
      refine setIntegral_mono_on (hint_z.mono_set (Ioi_subset_Ioi hz₀_le_M))
        ((integrableOn_mul_exp_neg_Ioi_zero.mono_set
          (Ioi_subset_Ioi (hz₀_pos.le.trans hz₀_le_M))).const_mul _)
        measurableSet_Ioi fun z hz ↦ ?_
      have hz_gt_M : M_η < z := hz
      have hz_pos : 0 < z := (hz₀_pos.le.trans hz₀_le_M).trans_lt hz_gt_M
      have hlog_M_eq : Real.log (M_η / η) =
          Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)) := by
        dsimp only [M_η]
        have hrew : 1 / (Real.log (1 / η)) ^ 2 / η = (1 / η) / (Real.log (1 / η)) ^ 2 := by ring
        rw [hrew, Real.log_div (one_div_pos.mpr hη_pos).ne' (sq_pos_of_pos hlog_pos).ne',
          Real.log_pow, Nat.cast_two]
      have hlog_ge : Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)) ≤ Real.log (z / η) := by
        rw [← hlog_M_eq]
        exact Real.log_le_log (div_pos (hz₀_pos.trans_le hz₀_le_M) hη_pos)
          (div_le_div_of_nonneg_right hz_gt_M.le hη_pos.le)
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hz_pos.le (Real.exp_pos _).le) hlog_M_pos hlog_ge
    rw [integral_const_mul] at hle_dom
    have hint_le_one : ∫ z : ℝ in Ioi M_η, z * Real.exp (-z) ≤ 1 := by
      rw [← integral_mul_exp_neg_Ioi_zero]
      refine setIntegral_mono_set integrableOn_mul_exp_neg_Ioi_zero ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        exact mul_nonneg (mem_Ioi.mp hz).le (Real.exp_pos _).le
      · exact Filter.Eventually.of_forall fun z hz ↦ lt_of_le_of_lt (hz₀_pos.le.trans hz₀_le_M) hz
    exact hle_dom.trans (mul_le_of_le_one_right (div_nonneg zero_le_one hlog_M_pos.le) hint_le_one)
  have hp2_total :
      ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        ((ξ / 4) + (1 + ξ / 2)) / (η ^ 2 * Real.log (1 / η)) := by
    have h1 : (1 / ((1 - ξ / 8) * η ^ 2)) * (M_η / Real.log (a * Real.log a)) =
        (C_mid / (Real.log (1 / η)) ^ 2) / η ^ 2 := by
      dsimp only [C_mid, M_η]
      field_simp [hη_pos.ne', hlog_pos.ne', (by linarith : 1 - ξ / 8 ≠ 0), hlog_aloga_pos.ne']
    have h2 : (C_mid / (Real.log (1 / η)) ^ 2) / η ^ 2 ≤
        (ξ / 4) / (η ^ 2 * Real.log (1 / η)) := by
      have h2' := div_le_div_of_nonneg_right ht2 (sq_nonneg η)
      refine h2'.trans_eq ?_
      field_simp [hη_pos.ne', hlog_pos.ne']
    have h3 : (1 / ((1 - ξ / 8) * η ^ 2)) *
        (1 / (Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)))) =
        ((1 / (1 - ξ / 8)) / (1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η))) /
          (η ^ 2 * Real.log (1 / η)) := by
      have hsub_eq : Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)) =
          Real.log (1 / η) * (1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η)) := by
        field_simp [hlog_pos.ne']
      rw [hsub_eq]
      field_simp [hη_pos.ne', hlog_pos.ne', (by linarith : 1 - ξ / 8 ≠ 0)]
    have h4 : ((1 / (1 - ξ / 8)) / (1 - 2 * Real.log (Real.log (1 / η)) / Real.log (1 / η))) /
        (η ^ 2 * Real.log (1 / η)) ≤ (1 + ξ / 2) / (η ^ 2 * Real.log (1 / η)) :=
      div_le_div_of_nonneg_right ht3 (mul_nonneg (sq_nonneg η) hlog_pos.le)
    have hinv_nn : 0 ≤ 1 / ((1 - ξ / 8) * η ^ 2) :=
      div_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg η))
    calc ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x)
        ≤ (1 / ((1 - ξ / 8) * η ^ 2)) *
            ∫ z : ℝ in Ioi z₀, z * Real.exp (-z) / Real.log (z / η) := hpiece2_cov
      _ = (1 / ((1 - ξ / 8) * η ^ 2)) *
            ((∫ z : ℝ in Ioc z₀ M_η, z * Real.exp (-z) / Real.log (z / η)) +
              ∫ z : ℝ in Ioi M_η, z * Real.exp (-z) / Real.log (z / η)) := by rw [hz_split]
      _ ≤ (1 / ((1 - ξ / 8) * η ^ 2)) *
            (M_η / Real.log (a * Real.log a) +
              1 / (Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hz_part1 hz_part2) hinv_nn
      _ = (1 / ((1 - ξ / 8) * η ^ 2)) * (M_η / Real.log (a * Real.log a)) +
            (1 / ((1 - ξ / 8) * η ^ 2)) *
              (1 / (Real.log (1 / η) - 2 * Real.log (Real.log (1 / η)))) := mul_add _ _ _
      _ ≤ (ξ / 4) / (η ^ 2 * Real.log (1 / η)) + (1 + ξ / 2) / (η ^ 2 * Real.log (1 / η)) := by
          rw [h1, h3]
          exact add_le_add h2 h4
      _ = ((ξ / 4) + (1 + ξ / 2)) / (η ^ 2 * Real.log (1 / η)) := (add_div _ _ _).symm
  calc ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x)
      = (∫ x : ℝ in Ioc 1 a, x * Real.log x * Real.exp (-η * x * Real.log x)) +
          ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) := hsplit
    _ ≤ (ξ / 4) / (η ^ 2 * Real.log (1 / η)) +
          ((ξ / 4) + (1 + ξ / 2)) / (η ^ 2 * Real.log (1 / η)) :=
        add_le_add (hpiece1.trans ht1) hp2_total
    _ = (1 + ξ) / (η ^ 2 * Real.log (1 / η)) := by ring

/-- **Improper integral upper bound**:
for every $\xi > 0$, eventually as $\eta \to 0^+$,
$\int_1^\infty x \log x \, e^{-\eta x \log x} \, dx \le \frac{1 + \xi}{\eta^2 \log(1 / \eta)}$. -/
theorem eventually_integral_mul_log_exp_le {ξ : ℝ} (hξ0 : 0 < ξ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        (1 + ξ) / (η ^ 2 * Real.log (1 / η)) := by
  let ξ' : ℝ := min ξ (1 / 2)
  have hξ'0 : 0 < ξ' := lt_min hξ0 (by norm_num)
  have hξ'1 : ξ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 0,
    eventually_integral_mul_log_exp_le_of_lt_one hξ'0 hξ'1] with η _hη hlog hle
  refine hle.trans (div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg η) hlog.le))
  linarith [min_le_left ξ (1 / 2)]

/-- **Improper integral lower bound** (Section 5, line 593): for every $\xi > 0$, eventually as
$\eta \to 0^+$,
$\frac{1 - \xi}{\eta^2 \log(1 / \eta)} \le \int_1^\infty x \log x \, e^{-\eta x \log x} \, dx$. -/
theorem eventually_le_integral_mul_log_exp {ξ : ℝ} (hξ0 : 0 < ξ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      (1 - ξ) / (η ^ 2 * Real.log (1 / η)) ≤
        ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) := by
  let a : ℝ := Real.exp (Real.exp 1)
  have ha_gt_e : Real.exp 1 < a := Real.exp_lt_exp.mpr (by linarith [Real.exp_one_gt_two])
  have ha_pos : 0 < a := Real.exp_pos _
  have hloga_eq : Real.log a = Real.exp 1 := Real.log_exp _
  have ha_gt2 : 2 < a := lt_trans Real.exp_one_gt_two ha_gt_e
  have h_aloga_gt1 : 1 < a * Real.log a := by
    rw [hloga_eq]
    nlinarith [Real.exp_one_gt_two]
  have ha_upper : ∀ x : ℝ, a ≤ x → Real.log x + 1 ≤ Real.log (x * Real.log x) := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans_le hx
    have hlogx_ge : Real.exp 1 ≤ Real.log x := by
      rw [← hloga_eq]
      exact Real.log_le_log ha_pos hx
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge
    have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hlogx_ge
    rw [Real.log_mul hx_pos.ne' hlogx_pos.ne']
    linarith
  have h_z0_zero : Tendsto (fun η : ℝ ↦ η * a * Real.log a) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ ↦ η * (a * Real.log a)) (𝓝[>] 0) (𝓝 (0 * (a * Real.log a))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
    simpa [mul_assoc] using h0
  have h_int_lim :
      Tendsto (fun η : ℝ ↦ ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)),
        z * Real.exp (-z)) (𝓝[>] 0) (𝓝 1) := by
    have h_top : Tendsto (fun η : ℝ ↦ ∫ z : ℝ in (0 : ℝ)..Real.log (1 / η), z * Real.exp (-z))
        (𝓝[>] 0) (𝓝 1) := by
      have hbase : Tendsto (fun η : ℝ ↦ ∫ z : ℝ in (0 : ℝ)..Real.log (1 / η), z * Real.exp (-z))
          (𝓝[>] 0) (𝓝 (∫ z : ℝ in Ioi 0, z * Real.exp (-z))) :=
        (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_mul_exp_neg_Ioi_zero
          tendsto_id).comp tendsto_log_inv_atTop
      simpa only [integral_mul_exp_neg_Ioi_zero] using hbase
    have h_bot : Tendsto (fun η : ℝ ↦ ∫ z : ℝ in (0 : ℝ)..(η * a * Real.log a), z * Real.exp (-z))
        (𝓝[>] 0) (𝓝 0) := by
      have hcont_prim : Continuous (fun u : ℝ ↦ ∫ z : ℝ in (0 : ℝ)..u, z * Real.exp (-z)) :=
        intervalIntegral.continuous_primitive
          (fun p q ↦
            (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable p q) 0
      have h0 := (hcont_prim.tendsto 0).comp h_z0_zero
      rw [intervalIntegral.integral_same] at h0
      exact h0
    have h_diff := h_top.sub h_bot
    rw [sub_zero] at h_diff
    refine h_diff.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      (h_z0_zero.eventually (Iio_mem_nhds one_pos)),
      (tendsto_log_inv_atTop.eventually_gt_atTop 1)] with η _hη hz0 hL
    have hz0_le_L : η * a * Real.log a ≤ Real.log (1 / η) := (mem_Iio.mp hz0).le.trans hL.le
    have hint1 : IntervalIntegrable (fun z : ℝ ↦ z * Real.exp (-z)) volume 0 (η * a * Real.log a) :=
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun z : ℝ ↦ z * Real.exp (-z)) volume
        (η * a * Real.log a) (Real.log (1 / η)) :=
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le hz0_le_L,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  have h_log_ratio :
      Tendsto (fun η : ℝ ↦ Real.log (1 / η) / Real.log (Real.log (1 / η) / η))
        (𝓝[>] 0) (𝓝 1) := by
    have h_ll : Tendsto (fun η : ℝ ↦ Real.log (Real.log (1 / η)) / Real.log (1 / η))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_div_rpow_one_atTop.comp tendsto_log_inv_atTop
    have h_inv := (tendsto_const_nhds.add h_ll).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, inv_one] at h_inv
    refine h_inv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, tendsto_log_inv_atTop.eventually_gt_atTop 1] with η hη hL
    have hη_pos : 0 < η := hη
    have hL_pos : 0 < Real.log (1 / η) := zero_lt_one.trans hL
    have hrew : Real.log (1 / η) / η = Real.log (1 / η) * (1 / η) := div_eq_mul_one_div _ _
    rw [hrew, Real.log_mul hL_pos.ne' (one_div_pos.mpr hη_pos).ne']
    have hsum_pos : 0 < Real.log (1 / η) + Real.log (Real.log (1 / η)) :=
      add_pos hL_pos (Real.log_pos hL)
    simp only [one_div] at hL_pos hsum_pos ⊢
    field_simp [hL_pos.ne', hsum_pos.ne']
    ring
  have h_prod_lim := h_log_ratio.mul h_int_lim
  rw [mul_one] at h_prod_lim
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos,
    h_z0_zero.eventually (Iio_mem_nhds one_pos),
    tendsto_log_inv_atTop.eventually_gt_atTop 1,
    h_prod_lim.eventually (Ici_mem_nhds (by linarith : 1 - ξ < 1))]
    with η hη hη_lt1 _hz0 hL hprod
  have hη_pos : 0 < η := hη
  have hL_pos : 0 < Real.log (1 / η) := zero_lt_one.trans hL
  have hz0_pos : 0 < η * a * Real.log a := by
    rw [hloga_eq]
    positivity
  have hint_full := integrableOn_mul_log_exp_Ioi hη_pos le_rfl
  have h_mono_a :
      ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) ≤
        ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) := by
    refine setIntegral_mono_set hint_full ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_gt1 : 1 < x := hx
      exact mul_nonneg (mul_nonneg (zero_lt_one.trans hx_gt1).le (Real.log_nonneg hx_gt1.le))
        (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun x hx ↦
        lt_trans (by linarith [Real.exp_one_gt_two]) (ha_gt_e.trans hx)
  have h_cov_lo :
      (1 / η ^ 2) * ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) ≤
        ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) := by
    rw [← integral_change_of_vars_mul_log hη_pos ha_gt_e.le, ← integral_const_mul]
    refine setIntegral_mono_on ?_
      (hint_full.mono_set (Ioi_subset_Ioi (by linarith [Real.exp_one_gt_two])))
      measurableSet_Ioi fun x hx ↦ ?_
    · have hbase_lo :=
        hint_full.mono_set (Ioi_subset_Ioi (by linarith [Real.exp_one_gt_two] : 1 ≤ a))
      have hcont_lo : ContinuousOn
          (fun x : ℝ ↦ 1 / η ^ 2 *
            ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
              Real.log (x * Real.log x)) * (η * (Real.log x + 1)))) (Ioi a) := by
        refine continuousOn_const.mul ?_
        refine ((((continuousOn_const.mul continuousOn_id).mul
          (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')).mul
          (Real.continuous_exp.comp_continuousOn ?_)).div ?_ ?_).mul ?_
        · exact ((continuousOn_const.mul continuousOn_id).mul
            (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')).neg
        · refine Real.continuousOn_log.comp
            (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne')) ?_
          intro x hx
          have hlogx : Real.exp 1 ≤ Real.log x :=
            hloga_eq ▸ Real.log_le_log ha_pos (mem_Ioi.mp hx).le
          exact (mul_pos (ha_pos.trans hx) (lt_of_lt_of_le (Real.exp_pos 1) hlogx)).ne'
        · intro x hx
          have hx_pos : 0 < x := ha_pos.trans hx
          have hlogx : Real.exp 1 ≤ Real.log x := hloga_eq ▸ Real.log_le_log ha_pos hx.le
          have hx1 : 1 < x := (one_lt_two.trans ha_gt2).trans hx
          have hlog1 : 1 ≤ Real.log x :=
            (by linarith [Real.exp_one_gt_two] : 1 ≤ Real.exp 1).trans hlogx
          have hux_gt1 : 1 < x * Real.log x :=
            hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlog1)
          exact (Real.log_pos hux_gt1).ne'
        · exact continuousOn_const.mul
            ((Real.continuousOn_log.mono fun x hx ↦ (ha_pos.trans hx).ne').add continuousOn_const)
      refine hbase_lo.mono' (hcont_lo.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := ha_pos.trans hx
      have hlogx : Real.exp 1 ≤ Real.log x := hloga_eq ▸ Real.log_le_log ha_pos hx.le
      have hx1 : 1 < x := (one_lt_two.trans ha_gt2).trans hx
      have hlog1 : 1 ≤ Real.log x :=
        (by linarith [Real.exp_one_gt_two] : 1 ≤ Real.exp 1).trans hlogx
      have hux_gt1 : 1 < x * Real.log x :=
        hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlog1)
      have hlog_ux_pos : 0 < Real.log (x * Real.log x) := Real.log_pos hux_gt1
      have hratio_le1 : (Real.log x + 1) / Real.log (x * Real.log x) ≤ 1 :=
        (div_le_one hlog_ux_pos).mpr (ha_upper x hx.le)
      have hrew : 1 / η ^ 2 *
          ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
            Real.log (x * Real.log x)) * (η * (Real.log x + 1))) =
          ((Real.log x + 1) / Real.log (x * Real.log x)) *
            (x * Real.log x * Real.exp (-η * x * Real.log x)) := by
        have hneg : -(η * x * Real.log x) = -η * x * Real.log x := by ring
        rw [hneg]
        field_simp [hη_pos.ne', hlog_ux_pos.ne']
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx
      have hval_nn : 0 ≤ x * Real.log x * Real.exp (-η * x * Real.log x) :=
        mul_nonneg (mul_nonneg hx_pos.le hlogx_pos.le) (Real.exp_pos _).le
      have hrat_nn : 0 ≤ (Real.log x + 1) / Real.log (x * Real.log x) :=
        div_nonneg (by linarith) hlog_ux_pos.le
      rw [hrew, Real.norm_of_nonneg (mul_nonneg hrat_nn hval_nn)]
      exact mul_le_of_le_one_left hval_nn hratio_le1
    · have hx_pos : 0 < x := ha_pos.trans hx
      have hlogx : Real.exp 1 ≤ Real.log x := hloga_eq ▸ Real.log_le_log ha_pos hx.le
      have hx1 : 1 < x := (one_lt_two.trans ha_gt2).trans hx
      have hlog1 : 1 ≤ Real.log x :=
        (by linarith [Real.exp_one_gt_two] : 1 ≤ Real.exp 1).trans hlogx
      have hux_gt1 : 1 < x * Real.log x :=
        hx1.trans_le (le_mul_of_one_le_right hx_pos.le hlog1)
      have hlog_ux_pos : 0 < Real.log (x * Real.log x) := Real.log_pos hux_gt1
      have hratio_le1 : (Real.log x + 1) / Real.log (x * Real.log x) ≤ 1 :=
        (div_le_one hlog_ux_pos).mpr (ha_upper x hx.le)
      have hrew : 1 / η ^ 2 *
          ((η * x * Real.log x * Real.exp (-(η * x * Real.log x)) /
            Real.log (x * Real.log x)) * (η * (Real.log x + 1))) =
          ((Real.log x + 1) / Real.log (x * Real.log x)) *
            (x * Real.log x * Real.exp (-η * x * Real.log x)) := by
        have hneg : -(η * x * Real.log x) = -η * x * Real.log x := by ring
        rw [hneg]
        field_simp [hη_pos.ne', hlog_ux_pos.ne']
      rw [hrew]
      have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx
      have hval_nn : 0 ≤ x * Real.log x * Real.exp (-η * x * Real.log x) :=
        mul_nonneg (mul_nonneg hx_pos.le hlogx_pos.le) (Real.exp_pos _).le
      exact mul_le_of_le_one_left hval_nn hratio_le1
  have hint_z := integrableOn_z_exp_div_log hη_pos ha_gt_e.le
  have hlog_max_pos : 0 < Real.log (Real.log (1 / η) / η) := by
    refine Real.log_pos ?_
    rw [one_lt_div hη_pos]
    exact lt_trans hη_lt1.2 hL
  have hz_restrict :
      (1 / Real.log (Real.log (1 / η) / η)) *
          (∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)), z * Real.exp (-z)) ≤
        ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) := by
    have h1 :
        ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)),
            z * Real.exp (-z) / Real.log (z / η) ≤
          ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) := by
      refine setIntegral_mono_set hint_z ?_ (Filter.Eventually.of_forall fun _ hz ↦ hz.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_div : a * Real.log a < z / η := (lt_div_iff₀ hη_pos).mpr (by linarith [mem_Ioi.mp hz])
      have hlog_pos : 0 < Real.log (z / η) :=
        (Real.log_pos h_aloga_gt1).trans (Real.log_lt_log (by positivity) hz_div)
      exact div_nonneg (mul_nonneg (hz0_pos.trans hz).le (Real.exp_pos _).le) hlog_pos.le
    have h2 :
        (1 / Real.log (Real.log (1 / η) / η)) *
            (∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)), z * Real.exp (-z)) ≤
          ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)),
            z * Real.exp (-z) / Real.log (z / η) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((integrableOn_mul_exp_neg_Ioi_zero.mono_set
          (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hz0_pos.le))).const_mul _)
        (hint_z.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun z hz ↦ ?_
      have hz_pos : 0 < z := hz0_pos.trans hz.1
      have hz_div : a * Real.log a < z / η := (lt_div_iff₀ hη_pos).mpr (by linarith [hz.1])
      have hlog_z_pos : 0 < Real.log (z / η) :=
        (Real.log_pos h_aloga_gt1).trans (Real.log_lt_log (by positivity) hz_div)
      have hlog_le : Real.log (z / η) ≤ Real.log (Real.log (1 / η) / η) :=
        Real.log_le_log (div_pos hz_pos hη_pos) (div_le_div_of_nonneg_right hz.2 hη_pos.le)
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hz_pos.le (Real.exp_pos _).le) hlog_z_pos hlog_le
    exact h2.trans h1
  have hprod_le : 1 - ξ ≤
      (Real.log (1 / η) / Real.log (Real.log (1 / η) / η)) *
        ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)), z * Real.exp (-z) := hprod
  calc (1 - ξ) / (η ^ 2 * Real.log (1 / η))
      ≤ ((Real.log (1 / η) / Real.log (Real.log (1 / η) / η)) *
          ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)), z * Real.exp (-z)) /
          (η ^ 2 * Real.log (1 / η)) :=
        div_le_div_of_nonneg_right hprod_le (mul_nonneg (sq_nonneg η) hL_pos.le)
    _ = (1 / η ^ 2) *
          ((1 / Real.log (Real.log (1 / η) / η)) *
            ∫ z : ℝ in Ioc (η * a * Real.log a) (Real.log (1 / η)), z * Real.exp (-z)) := by
        field_simp [hη_pos.ne', hL_pos.ne', hlog_max_pos.ne']
    _ ≤ (1 / η ^ 2) *
          ∫ z : ℝ in Ioi (η * a * Real.log a), z * Real.exp (-z) / Real.log (z / η) :=
        mul_le_mul_of_nonneg_left hz_restrict (by positivity)
    _ ≤ ∫ x : ℝ in Ioi a, x * Real.log x * Real.exp (-η * x * Real.log x) := h_cov_lo
    _ ≤ ∫ x : ℝ in Ioi 1, x * Real.log x * Real.exp (-η * x * Real.log x) := h_mono_a


end Papers.arxiv_2606_06068
