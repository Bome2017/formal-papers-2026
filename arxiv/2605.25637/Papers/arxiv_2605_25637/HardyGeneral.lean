module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.Examples

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# General `k ≥ 1` Hardy Integrability and Upper Bound

This module establishes the `k ≥ 1` integrability, logarithmic `L²` identities, and explicit
upper bound `√2 / (k - 1)!` for the singular Hardy weight `ρ(x) = 1 / x^k` on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2605_25637.l2_cauchy_schwarz_unit`: interval Cauchy–Schwarz inequality on
  `[0, 1]`.
* `Papers.arxiv_2605_25637.intervalIntegrable_log_sq_zero_one`,
  `Papers.arxiv_2605_25637.memLp_neg_log_zero_one`,
  `Papers.arxiv_2605_25637.integral_log_sq_zero_one`,
  `Papers.arxiv_2605_25637.intervalIntegrable_neg_log_sub_one_sq_zero_one`, and
  `Papers.arxiv_2605_25637.integral_neg_log_sub_one_sq_zero_one`: logarithmic `L²` integrability
  and exact integral values on `(0, 1)`.
* `Papers.arxiv_2605_25637.hardy_weight_integrableOn`: for every `k ≥ 1` and `u ∈ H^k_0(0, 1)`,
  `|u(x)| / x^k ∈ L^1(0, 1)`.
* `Papers.arxiv_2605_25637.tendsto_hardy_truncated_integral`: convergence of truncated Hardy
  integrals `∫_{1/(n+2)}^1 |u(x)| / x^k dx` to `∫_0^1 |u(x)| / x^k dx`.
* `Papers.arxiv_2605_25637.hardy_inequality_general`: for every `u ∈ H^k_0(0, 1)`,
  `∫_0^1 |u(x)| / x^k dx ≤ (√2 / (k - 1)!) ‖u^{(k)}‖_{L^2(0, 1)}`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 1, Example 4 (lines 243–248), singular Hardy weight `ρ(x) = 1 / x^k`, integrability on
    `(0, 1)`, and general `k ≥ 1` upper bound `C(k) ≤ √2 / (k - 1)!`.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped ContDiff Topology

private lemma zero_le_one_hg : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_hg : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_hg]
  exact left_mem_Icc.mpr zero_le_one_hg

private lemma mem_uIcc_hg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_hg]
  exact hx

/-- Interval Cauchy–Schwarz inequality on `[0, 1]` for real functions in `L²(0, 1)`. -/
theorem l2_cauchy_schwarz_unit {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hg : IntervalIntegrable (fun x => g x ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x => |f x| * |g x|) volume 0 1) :
    ∫ x in (0 : ℝ)..1, |f x| * |g x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, f x ^ 2) *
        Real.sqrt (∫ x in (0 : ℝ)..1, g x ^ 2) := by
  let Sf := ∫ t in (0 : ℝ)..1, f t ^ 2
  let Sg := ∫ t in (0 : ℝ)..1, g t ^ 2
  have hSf_nn : 0 ≤ Sf := intervalIntegral.integral_nonneg zero_le_one_hg fun _ _ => sq_nonneg _
  have hSg_nn : 0 ≤ Sg := intervalIntegral.integral_nonneg zero_le_one_hg fun _ _ => sq_nonneg _
  have hquad : 0 ≤ ∫ x in (0 : ℝ)..1,
      (Sf * g x ^ 2 + Sg * f x ^ 2 - 2 * Real.sqrt Sf * Real.sqrt Sg * (|f x| * |g x|)) := by
    refine intervalIntegral.integral_nonneg zero_le_one_hg fun x _ => ?_
    have hsq : 0 ≤ (Real.sqrt Sf * |g x| - Real.sqrt Sg * |f x|) ^ 2 := sq_nonneg _
    have hlin : (Real.sqrt Sf * |g x| - Real.sqrt Sg * |f x|) ^ 2 =
        (Real.sqrt Sf) ^ 2 * |g x| ^ 2 + (Real.sqrt Sg) ^ 2 * |f x| ^ 2 -
          2 * Real.sqrt Sf * Real.sqrt Sg * (|f x| * |g x|) := by ring
    rw [hlin, Real.sq_sqrt hSf_nn, Real.sq_sqrt hSg_nn, sq_abs, sq_abs] at hsq
    exact hsq
  rw [intervalIntegral.integral_sub ((hg.const_mul Sf).add (hf.const_mul Sg))
      (hfg.const_mul (2 * Real.sqrt Sf * Real.sqrt Sg)),
    intervalIntegral.integral_add (hg.const_mul Sf) (hf.const_mul Sg),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hquad
  change 0 ≤ Sf * Sg + Sg * Sf - 2 * Real.sqrt Sf * Real.sqrt Sg * _ at hquad
  have hrw : Sf * Sg + Sg * Sf =
      2 * (Real.sqrt Sf * Real.sqrt Sg) * (Real.sqrt Sf * Real.sqrt Sg) := by
    have : (Real.sqrt Sf * Real.sqrt Sg) ^ 2 = Sf * Sg := by
      rw [mul_pow, Real.sq_sqrt hSf_nn, Real.sq_sqrt hSg_nn]
    linarith
  by_cases h0 : Real.sqrt Sf * Real.sqrt Sg = 0
  · rcases mul_eq_zero.mp h0 with hSf0 | hSg0
    · have hSf_z : Sf = 0 := by
        have := congrArg (· ^ 2) hSf0
        simpa [Real.sq_sqrt hSf_nn] using this
      have h_ae : (fun x => |f x| * |g x|) =ᵐ[volume.restrict (Ioc 0 1)] fun _ => (0 : ℝ) := by
        have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun x => f x ^ 2 :=
          Filter.Eventually.of_forall fun _ => sq_nonneg _
        have hi : IntegrableOn (fun x => f x ^ 2) (Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp hf
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
          (by rw [← intervalIntegral.integral_of_le zero_le_one_hg]; exact hSf_z)
        filter_upwards [hae0] with x hx
        have hfx : f x = 0 := sq_eq_zero_iff.mp hx
        simp [hfx]
      rw [intervalIntegral.integral_of_le zero_le_one_hg, integral_congr_ae h_ae, integral_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have hSg_z : Sg = 0 := by
        have := congrArg (· ^ 2) hSg0
        simpa [Real.sq_sqrt hSg_nn] using this
      have h_ae : (fun x => |f x| * |g x|) =ᵐ[volume.restrict (Ioc 0 1)] fun _ => (0 : ℝ) := by
        have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)] fun x => g x ^ 2 :=
          Filter.Eventually.of_forall fun _ => sq_nonneg _
        have hi : IntegrableOn (fun x => g x ^ 2) (Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp hg
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp
          (by rw [← intervalIntegral.integral_of_le zero_le_one_hg]; exact hSg_z)
        filter_upwards [hae0] with x hx
        have hgx : g x = 0 := sq_eq_zero_iff.mp hx
        simp [hgx]
      rw [intervalIntegral.integral_of_le zero_le_one_hg, integral_congr_ae h_ae, integral_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hpos_p : 0 < Real.sqrt Sf * Real.sqrt Sg :=
      lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm h0)
    nlinarith

/-! ### Logarithmic integrability and integrals on `(0, 1)` -/

/-- Square-integrability of `log t` on `[0, 1]`. -/
theorem intervalIntegrable_log_sq_zero_one :
    IntervalIntegrable (fun t : ℝ => (Real.log t) ^ 2) volume 0 1 := by
  have hrpow : IntegrableOn (fun t : ℝ => 16 * t ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume := by
    have hi := (intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul 16
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg]
  refine hrpow.mono' ((Real.measurable_log.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hlog_le : -Real.log t ≤ 4 * t ^ (-1 / 4 : ℝ) := by
    have h1 : Real.log (t ^ (-1 / 4 : ℝ)) ≤ t ^ (-1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht.1 _)
    rw [Real.log_rpow ht.1 (-1 / 4)] at h1
    linarith
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
  have habs_le : |Real.log t| ≤ 4 * t ^ (-1 / 4 : ℝ) := by
    rw [abs_of_nonpos hlog_nonpos]
    exact hlog_le
  have hsq : (Real.log t) ^ 2 ≤ 16 * t ^ (-1 / 2 : ℝ) := by
    have hpow : |Real.log t| ^ 2 ≤ (4 * t ^ (-1 / 4 : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (Real.log t),
        Real.rpow_nonneg ht.1.le (-1 / 4 : ℝ)]) habs_le
    rw [sq_abs] at hpow
    have hpow_eq : (4 * t ^ (-1 / 4 : ℝ)) ^ 2 = 16 * t ^ (-1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_two (t ^ (-1 / 4 : ℝ)), ← Real.rpow_mul ht.1.le]
      norm_num
    exact hpow.trans_eq hpow_eq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsq

/-- Membership of `-log t` in `L²(0, 1)`. -/
theorem memLp_neg_log_zero_one :
    MemLp (fun t : ℝ => -Real.log t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hint_Ioc : IntegrableOn (fun t : ℝ => (-Real.log t) ^ 2) (Ioc (0 : ℝ) 1) volume := by
    simpa only [neg_sq] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp
        intervalIntegrable_log_sq_zero_one
  have hint_Ioo : IntegrableOn (fun t : ℝ => (-Real.log t) ^ 2) (Ioo (0 : ℝ) 1) volume :=
    hint_Ioc.mono_set Ioo_subset_Ioc_self
  exact (memLp_two_iff_integrable_sq
    Real.measurable_log.neg.aestronglyMeasurable).2 hint_Ioo

/-- Exact integral value `∫_0^1 (log t)^2 dt = 2`. -/
theorem integral_log_sq_zero_one :
    ∫ t in (0 : ℝ)..1, (Real.log t) ^ 2 = 2 := by
  let F : ℝ → ℝ := fun t => t * (Real.log t) ^ 2 - 2 * t * Real.log t + 2 * t
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F ((Real.log t) ^ 2) t := fun t ht => by
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.1.ne'
    have hlog_sq : HasDerivAt (fun s => (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
      have h := (hasDerivAt_pow 2 (Real.log t)).comp t hlog
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h
    have h1 : HasDerivAt (fun s => s * (Real.log s) ^ 2)
        (1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) t :=
      (hasDerivAt_id' t).mul hlog_sq
    have h2 : HasDerivAt (fun s => (2 * s) * Real.log s)
        ((2 * 1) * Real.log t + (2 * t) * t⁻¹) t :=
      ((hasDerivAt_id' t).const_mul 2).mul hlog
    have h12 : HasDerivAt (fun s => s * (Real.log s) ^ 2 - 2 * s * Real.log s)
        ((1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) -
          ((2 * 1) * Real.log t + (2 * t) * t⁻¹)) t := by
      convert h1.sub h2 using 1
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
    have h123 : HasDerivAt F
        ((1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) -
          ((2 * 1) * Real.log t + (2 * t) * t⁻¹) + 2 * 1) t :=
      h12.add h3
    have hval : (1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) -
        ((2 * 1) * Real.log t + (2 * t) * t⁻¹) + 2 * 1 = (Real.log t) ^ 2 := by
      field_simp [ht.1.ne']
      ring
    rwa [hval] at h123
  have h0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ => (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).pow 2
      simpa only [zero_pow (by decide : 2 ≠ 0)] using h
    have ht2 : Tendsto (fun t : ℝ => 2 * Real.negMulLog t) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto Real.negMulLog (𝓝[>] (0 : ℝ)) (𝓝 (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [Real.negMulLog_zero, mul_zero] using h.const_mul 2
    have ht3 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] (0 : ℝ)) (𝓝 (2 * (0 : ℝ))) :=
        ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using h
    have hsum : Tendsto (fun t : ℝ =>
        (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 + 2 * Real.negMulLog t + 2 * t)
        (𝓝[>] 0) (𝓝 (0 + 0 + 0)) := (ht1.add ht2).add ht3
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ∈ Ioi (0 : ℝ) at ht
    have hsq_t : (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 = t * (Real.log t) ^ 2 := by
      rw [mul_pow, ← Real.rpow_two (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul ht.le]
      norm_num
      ring
    rw [hsq_t, Real.negMulLog_def]
    dsimp only [F]
    ring
  have h1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    have hcont : ContinuousAt F 1 := by
      have hc1 : ContinuousAt (fun t : ℝ => t * (Real.log t) ^ 2) 1 :=
        continuousAt_id.mul ((Real.continuousAt_log one_ne_zero).pow 2)
      have hc2 : ContinuousAt (fun t : ℝ => 2 * t * Real.log t) 1 :=
        (continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log one_ne_zero)
      exact (hc1.sub hc2).add (continuousAt_const.mul continuousAt_id)
    have hF1 : F 1 = 2 := by simp [F]
    rw [← hF1]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    intervalIntegrable_log_sq_zero_one h0 h1
  simpa only [sub_zero] using hint

private lemma intervalIntegrable_log_zero_one :
    IntervalIntegrable Real.log volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_hg]
  have h1 : Integrable (fun t : ℝ => -(-Real.log t)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_neg_log_zero_one.integrable (by norm_num)).neg
  exact h1.congr (Filter.Eventually.of_forall fun t => neg_neg (Real.log t))

/-- Interval integrability of `(-log t - 1)^2` on `[0, 1]`. -/
theorem intervalIntegrable_neg_log_sub_one_sq_zero_one :
    IntervalIntegrable (fun t : ℝ => (-Real.log t - 1) ^ 2) volume 0 1 := by
  have heq : (fun t : ℝ => (-Real.log t - 1) ^ 2) =
      fun t : ℝ => (Real.log t) ^ 2 + 2 * Real.log t + 1 := by
    ext t
    ring
  rw [heq]
  exact (intervalIntegrable_log_sq_zero_one.add (intervalIntegrable_log_zero_one.const_mul 2)).add
    intervalIntegrable_const

/-- Exact integral value `∫_0^1 (-log t - 1)^2 dt = 1`. -/
theorem integral_neg_log_sub_one_sq_zero_one :
    ∫ t in (0 : ℝ)..1, (-Real.log t - 1) ^ 2 = 1 := by
  have heq : (fun t : ℝ => (-Real.log t - 1) ^ 2) =
      fun t : ℝ => (Real.log t) ^ 2 + 2 * Real.log t + 1 := by
    ext t
    ring
  rw [heq, intervalIntegral.integral_add
      (intervalIntegrable_log_sq_zero_one.add (intervalIntegrable_log_zero_one.const_mul 2))
      intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_log_sq_zero_one
      (intervalIntegrable_log_zero_one.const_mul 2),
    intervalIntegral.integral_const_mul, integral_log_sq_zero_one, integral_log_from_zero,
    Real.log_one, mul_zero, zero_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul]
  norm_num

/-! ### General `k ≥ 1` Hardy integrability and upper bound -/

private lemma abs_cauchyKernelIntegral_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |cauchyKernelIntegral f n x| ≤
      (x ^ n / (n.factorial : ℝ)) * ∫ t in (0 : ℝ)..x, |f t| := by
  induction n generalizing x with
  | zero =>
    rw [cauchyKernelIntegral_zero_order, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul]
    exact intervalIntegral.abs_integral_le_integral_abs hx.1
  | succ n ih =>
    rw [cauchyKernelIntegral_succ_eq_integral hf n hx]
    have hx_sub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 :=
      uIcc_subset_uIcc zero_mem_uIcc_hg (mem_uIcc_hg hx)
    have h_abs_int : IntervalIntegrable (fun t => |f t|) volume 0 x :=
      (hf.mono_set hx_sub).abs
    let I := ∫ t in (0 : ℝ)..x, |f t|
    have hI_nn : 0 ≤ I :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ => abs_nonneg _
    have hc_cont : Continuous (fun s : ℝ => s ^ n / (n.factorial : ℝ) * I) := by fun_prop
    have hc_int : IntervalIntegrable (fun s : ℝ => s ^ n / (n.factorial : ℝ) * I) volume 0 x :=
      hc_cont.intervalIntegrable 0 x
    have h_kern_cont : ContinuousOn (fun s => cauchyKernelIntegral f n s) (Icc (0 : ℝ) 1) :=
      cauchyKernelIntegral_continuousOn hf n
    have h_kern_int : IntervalIntegrable (fun s => cauchyKernelIntegral f n s) volume 0 x :=
      (h_kern_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    calc
      |∫ s in (0 : ℝ)..x, cauchyKernelIntegral f n s|
        ≤ ∫ s in (0 : ℝ)..x, |cauchyKernelIntegral f n s| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ s in (0 : ℝ)..x, s ^ n / (n.factorial : ℝ) * I := by
          refine intervalIntegral.integral_mono_on hx.1 h_kern_int.abs hc_int fun s hs => ?_
          have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
          have hmono : ∫ t in (0 : ℝ)..s, |f t| ≤ I :=
            intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
              (Filter.Eventually.of_forall fun _ => abs_nonneg _) h_abs_int
          exact (ih hs_icc).trans (mul_le_mul_of_nonneg_left hmono
            (div_nonneg (pow_nonneg hs.1 n) (Nat.cast_nonneg _)))
      _ = (∫ s in (0 : ℝ)..x, s ^ n) / (n.factorial : ℝ) * I := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
      _ = (x ^ (n + 1) / ((n + 1).factorial : ℝ)) * I := by
          rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
          push_cast
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hn1, hfac]

private lemma abs_div_pow_le_of_inH1k0 {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |u x| / x ^ k ≤
      (1 / ((k - 1).factorial : ℝ)) *
        (x ^ (-1 / 2 : ℝ) *
          Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2)) := by
  have hk1 : 1 ≤ k := hu.hk
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hu_abs := abs_cauchyKernelIntegral_le (hu.intervalIntegrable_iteratedDeriv (j := k) le_rfl)
    (k - 1) hx_icc
  rw [← inH1k0_eqOn_cauchyKernelIntegral hu hx_icc] at hu_abs
  have hcs_x : ∫ t in (0 : ℝ)..x, |iteratedDerivWithin k u (Icc (0 : ℝ) 1) t| ≤
      Real.sqrt x * Real.sqrt (∫ t in (0 : ℝ)..1,
        (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2) := by
    have hsq_x := hu.intervalIntegrable_top_sq.mono_set
      (uIcc_subset_uIcc zero_mem_uIcc_hg (mem_uIcc_hg hx_icc))
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq
      (g := fun t => |iteratedDerivWithin k u (Icc (0 : ℝ) 1) t|) hx.1.le
      (by simpa only [sq_abs] using hsq_x)
    have hmono : ∫ t in (0 : ℝ)..x, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2.le
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hu.intervalIntegrable_top_sq
    rw [sub_zero] at hcs
    simp only [sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _))
  have hrpow_id : x ^ (k - 1) * Real.sqrt x / x ^ k = x ^ (-1 / 2 : ℝ) := by
    have hk_eq : x ^ k = x ^ (k - 1) * x := by
      nth_rw 1 [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    have hxk_ne : x ^ (k - 1) ≠ 0 := pow_ne_zero _ hx.1.ne'
    have hsqrt : Real.sqrt x / x = x ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx.1]
      norm_num
    rw [hk_eq, mul_div_mul_left _ _ hxk_ne, hsqrt]
  have hfac_nonneg : 0 ≤ x ^ (k - 1) / ((k - 1).factorial : ℝ) :=
    div_nonneg (pow_nonneg hx.1.le _) (Nat.cast_nonneg _)
  calc
    |u x| / x ^ k
      ≤ ((x ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (Real.sqrt x * Real.sqrt (∫ t in (0 : ℝ)..1,
            (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2))) / x ^ k :=
        div_le_div_of_nonneg_right (hu_abs.trans (mul_le_mul_of_nonneg_left hcs_x hfac_nonneg))
          (pow_nonneg hx.1.le k)
    _ = (1 / ((k - 1).factorial : ℝ)) *
          ((x ^ (k - 1) * Real.sqrt x / x ^ k) *
            Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2)) := by
        ring
    _ = (1 / ((k - 1).factorial : ℝ)) *
          (x ^ (-1 / 2 : ℝ) *
            Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2)) := by
        rw [hrpow_id]

/-- For every `k ≥ 1` and `u ∈ H^k_0(0, 1)`, the Hardy integrand `|u(x)| / x^k` is integrable
on `(0, 1)`. -/
theorem hardy_weight_integrableOn {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    IntegrableOn (fun x => |u x| / x ^ k) (Ioo (0 : ℝ) 1) volume := by
  let E := Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) t) ^ 2)
  have hdom : IntegrableOn (fun x : ℝ => (1 / ((k - 1).factorial : ℝ)) * (x ^ (-1 / 2 : ℝ) * E))
      (Ioo (0 : ℝ) 1) volume := by
    have hi := ((intervalIntegral.intervalIntegrable_rpow'
      (a := (0 : ℝ)) (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).mul_const E).const_mul
      (1 / ((k - 1).factorial : ℝ))
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp hi).mono_set
      Ioo_subset_Ioc_self
  have hcont : ContinuousOn (fun x : ℝ => |u x| / x ^ k) (Ioo (0 : ℝ) 1) := by
    have hu_cont : ContinuousOn u (Ioo (0 : ℝ) 1) := by
      have h := hu.continuousOn_iteratedDeriv hu.hk
      simp only [iteratedDerivWithin_zero] at h
      exact h.mono Ioo_subset_Icc_self
    exact hu_cont.abs.div (continuousOn_id.pow k) fun x hx => pow_ne_zero k hx.1.ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg hx.1.le k))]
  exact abs_div_pow_le_of_inH1k0 hu hx

/-- Convergence of truncated Hardy integrals `∫_{1/(n+2)}^1 |u(x)| / x^k dx` to
`∫_0^1 |u(x)| / x^k dx` as `n → ∞`. -/
theorem tendsto_hardy_truncated_integral {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    Tendsto (fun n : ℕ => ∫ x in (1 / ((n : ℝ) + 2))..1, |u x| / x ^ k) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, |u x| / x ^ k)) := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_lt1 : ∀ n, eps n < 1 := fun n => by
    dsimp [eps]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h_int_ioo := hardy_weight_integrableOn hu
  let F : ℕ → ℝ → ℝ := fun n => (Ioi (eps n)).indicator (fun x => |u x| / x ^ k)
  have hF_eq : ∀ n, ∫ x in (eps n)..1, |u x| / x ^ k = ∫ x in Ioo (0 : ℝ) 1, F n x := fun n => by
    have he0 : 0 < eps n := heps_pos n
    have he1 : eps n ≤ 1 := (heps_lt1 n).le
    rw [intervalIntegral.integral_of_le he1, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · by_cases hxe : eps n < x
      · have hx_e1 : x ∈ Ioo (eps n) 1 := ⟨hxe, hx.2⟩
        simp [F, Set.indicator, hx, hx_e1, hxe]
      · have hx_not : x ∉ Ioo (eps n) 1 := fun h => hxe h.1
        simp [F, Set.indicator, hx, hx_not, hxe]
    · have hx_not : x ∉ Ioo (eps n) 1 := fun h => hx ⟨lt_trans he0 h.1, h.2⟩
      simp [hx, hx_not]
  have hF_lim : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (|u x| / x ^ k)) := by
    intro x hx
    have hev : ∀ᶠ n in atTop, eps n < x := by
      have hlim : Tendsto eps atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => 1 / ((↑(n + 1) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun n => ?_
        dsimp only [eps]
        push_cast
        ring
      exact hlim.eventually (Iio_mem_nhds hx.1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [F, hn]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
    h_int_ioo.aestronglyMeasurable.indicator (measurableSet_Ioi (a := eps n))
  have h_dct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x => |u x| / x ^ k)
    hF_meas
    h_int_ioo
    (fun n => by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      dsimp only [F]
      rw [Set.indicator_apply]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg hx.1.le k))]
      · rw [norm_zero]
        exact div_nonneg (abs_nonneg _) (pow_nonneg hx.1.le k))
    (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact hF_lim x hx)
  have h_lim_eq : ∫ x in (0 : ℝ)..1, |u x| / x ^ k = ∫ x in Ioo (0 : ℝ) 1, |u x| / x ^ k := by
    rw [intervalIntegral.integral_of_le zero_le_one_hg, integral_Ioc_eq_integral_Ioo]
  rw [h_lim_eq]
  simpa only [← hF_eq] using h_dct

/-- General `k ≥ 1` Hardy inequality: for every `u ∈ H^k_0(0, 1)`,
`∫_0^1 |u(x)| / x^k dx ≤ (√2 / (k - 1)!) * (∫_0^1 (u^{(k)}(x))^2 dx)^{1/2}`. -/
theorem hardy_inequality_general {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ∫ x in (0 : ℝ)..1, |u x| / x ^ k ≤
      (Real.sqrt 2 / ((k - 1).factorial : ℝ)) *
        Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) := by
  let u' : ℝ → ℝ := iteratedDerivWithin k u (Icc (0 : ℝ) 1)
  let c : ℝ := ((k - 1).factorial : ℝ)⁻¹
  have hc_nn : 0 ≤ c := by positivity
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_lt1 : ∀ n, eps n < 1 := fun n => by
    dsimp [eps]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heps_bound : ∀ n,
      ∫ x in (eps n)..1, |u x| / x ^ k ≤
        c * ∫ t in (0 : ℝ)..1, |u' t| * (-Real.log t) := fun n => by
    let e := eps n
    have he0 : 0 < e := heps_pos n
    have he1 : e ≤ 1 := (heps_lt1 n).le
    let F : ℝ → ℝ → ℝ := fun x t => if t ≤ x then x⁻¹ * |u' t| else 0
    have hpt : ∀ x ∈ Icc e 1,
        |u x| / x ^ k ≤ c * ∫ t in (0 : ℝ)..1, F x t := fun x hx => by
      have hx0 : 0 < x := lt_of_lt_of_le he0 hx.1
      have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx.2⟩
      have hu_abs := abs_cauchyKernelIntegral_le
        (hu.intervalIntegrable_iteratedDeriv (j := k) le_rfl) (k - 1) hx_icc
      rw [← inH1k0_eqOn_cauchyKernelIntegral hu hx_icc] at hu_abs
      have hint_Fx : IntervalIntegrable (F x) volume 0 1 := by
        have hu'_int : IntegrableOn (fun t => |u' t|) (Ioc 0 1) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp
            (hu.intervalIntegrable_iteratedDeriv (j := k) le_rfl).abs
        have hprod_int : IntegrableOn (fun t => x⁻¹ * |u' t|) (Ioc 0 1) volume :=
          hu'_int.const_mul x⁻¹
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg]
        exact (hprod_int.indicator (measurableSet_Iic (a := x))).congr
          (Filter.Eventually.of_forall fun t => by simp [F, Set.indicator])
      have h0x_F : ∫ t in (0 : ℝ)..x, x⁻¹ * |u' t| = ∫ t in (0 : ℝ)..x, F x t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hx0.le] at ht
          simp [F, ht.2]
      have hx1_F : 0 ≤ ∫ t in x..1, F x t := by
        refine intervalIntegral.integral_nonneg hx.2 fun t _ => ?_
        dsimp only [F]
        split_ifs
        · exact mul_nonneg (inv_nonneg.mpr hx0.le) (abs_nonneg _)
        · exact le_rfl
      have h_split := intervalIntegral.integral_add_adjacent_intervals
        (hint_Fx.mono_set (uIcc_subset_uIcc zero_mem_uIcc_hg (mem_uIcc_hg hx_icc)))
        (hint_Fx.mono_set (uIcc_subset_uIcc (mem_uIcc_hg hx_icc)
          (mem_uIcc_hg (right_mem_Icc.mpr zero_le_one_hg))))
      have hk1 := hu.hk
      have hpow_xk : x ^ (k - 1) / x ^ k = x⁻¹ := by
        have hk_eq : x ^ k = x ^ (k - 1) * x := by
          nth_rw 1 [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        rw [hk_eq]
        field_simp [hx0.ne']
      have hdiv_bound : |u x| / x ^ k ≤ c * ∫ t in (0 : ℝ)..x, x⁻¹ * |u' t| := by
        calc
          |u x| / x ^ k
            ≤ ((x ^ (k - 1) / ((k - 1).factorial : ℝ)) *
                ∫ t in (0 : ℝ)..x, |u' t|) / x ^ k :=
              div_le_div_of_nonneg_right hu_abs (pow_nonneg hx0.le k)
          _ = c * (x ^ (k - 1) / x ^ k) * ∫ t in (0 : ℝ)..x, |u' t| := by
              dsimp only [c]
              ring
          _ = c * ∫ t in (0 : ℝ)..x, x⁻¹ * |u' t| := by
              rw [hpow_xk, intervalIntegral.integral_const_mul]
              ring
      calc
        |u x| / x ^ k
          ≤ c * ∫ t in (0 : ℝ)..x, x⁻¹ * |u' t| := hdiv_bound
        _ = c * ∫ t in (0 : ℝ)..x, F x t := by rw [h0x_F]
        _ ≤ c * ((∫ t in (0 : ℝ)..x, F x t) + ∫ t in x..1, F x t) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx1_F) hc_nn
        _ = c * ∫ t in (0 : ℝ)..1, F x t := by rw [h_split]
    have hint_lhs : IntervalIntegrable (fun x => |u x| / x ^ k) volume e 1 := by
      have h_ioc : IntegrableOn (fun x => |u x| / x ^ k) (Ioc (0 : ℝ) 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg).mp
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_hg).mpr
            (hardy_weight_integrableOn hu))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le he1).mpr
        (h_ioc.mono_set (Ioc_subset_Ioc_left he0.le))
    have hint_F_int : Integrable F.uncurry
        ((volume.restrict (uIoc e 1)).prod (volume.restrict (uIoc 0 1))) := by
      have hx_inv : Integrable (fun x : ℝ => x⁻¹) (volume.restrict (uIoc e 1)) := by
        rw [uIoc_of_le he1]
        change IntegrableOn (fun x : ℝ => x⁻¹) (Ioc e 1) volume
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le he1]
        have hcont_inv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc e 1) :=
          continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le he0 hx.1).ne'
        exact hcont_inv.intervalIntegrable_of_Icc he1
      have ht_u' : Integrable (fun t : ℝ => |u' t|) (volume.restrict (uIoc 0 1)) := by
        rw [uIoc_of_le zero_le_one_hg]
        change IntegrableOn (fun t : ℝ => |u' t|) (Ioc 0 1) volume
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg]
        exact (hu.intervalIntegrable_iteratedDeriv (j := k) le_rfl).abs
      have hprod_int := hx_inv.mul_prod ht_u'
      have hm_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        (isClosed_le continuous_snd continuous_fst).measurableSet
      refine (hprod_int.indicator hm_set).congr (Filter.Eventually.of_forall fun p => ?_)
      simp [Function.uncurry, F, Set.indicator]
    have hint_F_prod : IntegrableOn F.uncurry (uIoc e 1 ×ˢ uIoc 0 1) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hint_F_int
    have h_swap := MeasureTheory.intervalIntegral_intervalIntegral_swap hint_F_prod
    have h_inner_t : ∀ t ∈ Ioc (0 : ℝ) 1,
        ∫ x in e..1, F x t ≤ |u' t| * (-Real.log t) := fun t ht => by
      let m := max e t
      have hem : e ≤ m := le_max_left e t
      have hm1 : m ≤ 1 := max_le he1 ht.2
      have htm : t ≤ m := le_max_right e t
      have hm0 : 0 < m := lt_of_lt_of_le he0 hem
      have h_inv_int : IntervalIntegrable (fun x : ℝ => x⁻¹) volume m 1 := by
        have hcont_inv : ContinuousOn (fun x : ℝ => x⁻¹) (Icc m 1) :=
          continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hm0 hx.1).ne'
        exact hcont_inv.intervalIntegrable_of_Icc hm1
      have hint_em : ∫ x in e..m, F x t = 0 := by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc e m → (0 : ℝ) = F x t := by
          filter_upwards [volume.ae_ne m] with x hxm hmem
          rw [uIoc_of_le hem] at hmem
          have hlt : x < m := lt_of_le_of_ne hmem.2 hxm
          by_cases hte : t ≤ e
          · have hm_eq : m = e := max_eq_left hte
            rw [hm_eq] at hlt
            exfalso
            linarith [hmem.1]
          · have hm_eq : m = t := max_eq_right (le_of_not_ge hte)
            rw [hm_eq] at hlt
            simp [F, hlt.not_ge]
        rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      have hint_m1 : ∫ x in m..1, F x t = |u' t| * (-Real.log m) := by
        have hcongr : ∫ x in m..1, F x t = |u' t| * ∫ x in m..1, x⁻¹ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [uIcc_of_le hm1] at hx
          simp [F, htm.trans hx.1, mul_comm]
        rw [hcongr, integral_inv_of_pos hm0 zero_lt_one, one_div, Real.log_inv]
      have h_F_int : IntervalIntegrable (fun x => F x t) volume e 1 := by
        have hae_em : IntervalIntegrable (fun x => F x t) volume e m :=
          (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              filter_upwards [volume.ae_ne m] with x hxm hmem
              rw [uIoc_of_le hem] at hmem
              have hlt : x < m := lt_of_le_of_ne hmem.2 hxm
              by_cases hte : t ≤ e
              · have hm_eq : m = e := max_eq_left hte
                rw [hm_eq] at hlt
                exfalso
                linarith [hmem.1]
              · have hm_eq : m = t := max_eq_right (le_of_not_ge hte)
                rw [hm_eq] at hlt
                simp [F, hlt.not_ge]))
        have hae_m1 : IntervalIntegrable (fun x => F x t) volume m 1 :=
          (h_inv_int.mul_const |u' t|).congr fun x hx => by
            rw [uIoc_of_le hm1] at hx
            simp [F, htm.trans hx.1.le]
        exact hae_em.trans hae_m1
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (h_F_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le he1]; exact ⟨hem, hm1⟩)))
        (h_F_int.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le he1]; exact ⟨hem, hm1⟩) right_mem_uIcc))
      rw [← hsp, hint_em, zero_add, hint_m1]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log ht.1 htm)) (abs_nonneg _)
    have hint_rhs_F : IntervalIntegrable (fun x => c * ∫ t in (0 : ℝ)..1, F x t) volume e 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le he1]
      have h1 := hint_F_int.integral_prod_left.const_mul c
      rw [uIoc_of_le he1] at h1
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [uIoc_of_le zero_le_one_hg, intervalIntegral.integral_of_le zero_le_one_hg,
        Function.uncurry]
    have hint_swap_rhs : IntervalIntegrable (fun t => ∫ x in e..1, F x t) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_hg]
      have h1 := hint_F_int.integral_prod_right
      rw [uIoc_of_le zero_le_one_hg] at h1
      refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [uIoc_of_le he1, intervalIntegral.integral_of_le he1, Function.uncurry]
    have hint_log_prod : IntervalIntegrable (fun t => |u' t| * (-Real.log t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_hg]
      exact hu.memLp_top.abs.integrable_mul memLp_neg_log_zero_one
    calc
      ∫ x in e..1, |u x| / x ^ k
        ≤ ∫ x in e..1, c * ∫ t in (0 : ℝ)..1, F x t :=
          intervalIntegral.integral_mono_on he1 hint_lhs hint_rhs_F fun x hx => hpt x hx
      _ = c * ∫ x in e..1, ∫ t in (0 : ℝ)..1, F x t :=
          intervalIntegral.integral_const_mul _ _
      _ = c * ∫ t in (0 : ℝ)..1, ∫ x in e..1, F x t := by rw [h_swap]
      _ ≤ c * ∫ t in (0 : ℝ)..1, |u' t| * (-Real.log t) := by
          refine mul_le_mul_of_nonneg_left ?_ hc_nn
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one_hg
            hint_swap_rhs hint_log_prod ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [volume.ae_ne 0] with t ht0 ht
          exact h_inner_t t ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩
  have hcs_log : ∫ t in (0 : ℝ)..1, |u' t| * (-Real.log t) ≤
      Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) := by
    have hlog_prod : IntervalIntegrable (fun t => |u' t| * |-Real.log t|) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_hg]
      exact hu.memLp_top.abs.integrable_mul memLp_neg_log_zero_one.abs
    have hcongr : ∫ t in (0 : ℝ)..1, |u' t| * (-Real.log t) =
        ∫ t in (0 : ℝ)..1, |u' t| * |-Real.log t| := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 0] with t ht0 hmem
      rw [uIoc_of_le zero_le_one_hg] at hmem
      have hpos : 0 < t := lt_of_le_of_ne hmem.1.le ht0.symm
      rw [abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hmem.2))]
    have hsq_log : IntervalIntegrable (fun t => (-Real.log t) ^ 2) volume 0 1 := by
      simpa only [neg_sq] using intervalIntegrable_log_sq_zero_one
    have hint_log2 : ∫ t in (0 : ℝ)..1, (-Real.log t) ^ 2 = 2 := by
      simpa only [neg_sq] using integral_log_sq_zero_one
    rw [hcongr]
    exact (l2_cauchy_schwarz_unit hu.intervalIntegrable_top_sq hsq_log hlog_prod).trans_eq
      (by rw [hint_log2, mul_comm])
  have h_all : ∀ n, ∫ x in (eps n)..1, |u x| / x ^ k ≤
      (Real.sqrt 2 / ((k - 1).factorial : ℝ)) *
        Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) := fun n => by
    calc
      ∫ x in (eps n)..1, |u x| / x ^ k
        ≤ c * ∫ t in (0 : ℝ)..1, |u' t| * (-Real.log t) := heps_bound n
      _ ≤ c * (Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_log hc_nn
      _ = (Real.sqrt 2 / ((k - 1).factorial : ℝ)) *
            Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) := by
          dsimp only [c]
          ring
  exact le_of_tendsto (tendsto_hardy_truncated_integral hu) (Filter.Eventually.of_forall h_all)

end Papers.arxiv_2605_25637
