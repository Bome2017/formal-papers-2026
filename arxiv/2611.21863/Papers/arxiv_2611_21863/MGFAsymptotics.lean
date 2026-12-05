module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sie Hendrata Dharmawan (Hendrata Dharmawan) and Peter Chin, "When Is Membership Graded?
Identifiability and Resolution Limits of a Graded Gaussian Mixture Model", arXiv:2611.21863 (v1),
https://arxiv.org/abs/2611.21863. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2611_21863.Model

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# MGF Asymptotics for the Graded Two-Component Gaussian Mixture Model

This module formalizes the second-order moment generating function expansion (`lem:mgf2`) in
Section 3 (`\label{sec:ident}`) and Appendix A (`\label{app:ident}`) of Dharmawan and Chin,
*When Is Membership Graded? Identifiability and Resolution Limits of a Graded Gaussian Mixture
Model* (`arXiv:2611.21863v1`).

## Main declarations

* `Papers.arxiv_2611_21863.isBigO_log_mgf_g2m2Measure`: second-order asymptotic expansion of
  `log M(z)` in the two-type model (`lem:mgf2`).

## Source correspondence

* `sections/identifiability.tex` (`lem:mgf2`).
* `sections/appendix_proofs.tex` (proof of `lem:mgf2`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2611_21863

/-! ### Elementary analytic bounds and Gamma tail estimates -/

private lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have h := Complex.exp_bound_sq (0 : ℂ) (x : ℂ) (by simpa [Complex.norm_real] using hx)
  rw [zero_add, Complex.exp_zero, smul_eq_mul, mul_one, ← Complex.ofReal_exp,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa using h

private lemma abs_one_sub_rpow_sub_le (a : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    |(1 - y) ^ (a - 1) - (1 - (a - 1) * y)| ≤
      |a - 1| * |a - 2| * max 1 ((2 : ℝ) ^ (3 - a)) * y ^ 2 := by
  rcases eq_or_lt_of_le hy0 with rfl | hypos
  · simp
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (a - 1)
  let f' : ℝ → ℝ := fun t ↦ -(a - 1) * (1 - t) ^ (a - 2)
  let f'' : ℝ → ℝ := fun t ↦ (a - 1) * (a - 2) * (1 - t) ^ (a - 3)
  have hf_cont : ContinuousOn f (Icc 0 y) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    linarith [ht.2, hy1]
  have hf_deriv : ∀ t ∈ Ioo 0 y, HasDerivAt f (f' t) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hy1]
    have h := (Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl h1t)).comp t
      ((hasDerivAt_id t).const_sub 1)
    refine h.congr_deriv ?_
    simp [f']
    ring
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope f f' hypos hf_cont hf_deriv
  have hfc : f y - (1 - (a - 1) * y) = (f' c - f' 0) * y := by
    have h1 : (f y - f 0) / (y - 0) = f' c := hmc.symm
    have h2 : f y - 1 = f' c * y := by
      rw [sub_zero] at h1
      simpa [f] using (div_eq_iff hypos.ne').mp h1
    simp only [f, f', sub_zero, Real.one_rpow, mul_one] at h2 ⊢
    linarith
  have hcpos : 0 < c := hc.1
  have hcy : c ≤ y := hc.2.le
  have hf'_cont : ContinuousOn f' (Icc 0 c) := by
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_)
    linarith [ht.2, hcy, hy1]
  have hf'_deriv : ∀ t ∈ Ioo 0 c, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hcy, hy1]
    have h := (Real.hasDerivAt_rpow_const (p := a - 2) (Or.inl h1t)).comp t
      ((hasDerivAt_id t).const_sub 1)
    refine (h.const_mul (-(a - 1))).congr_deriv ?_
    simp [f'']
    ring
  obtain ⟨d, hd, hmd⟩ := exists_hasDerivAt_eq_slope f' f'' hcpos hf'_cont hf'_deriv
  have hfd : f' c - f' 0 = f'' d * c := by
    have h1 : (f' c - f' 0) / (c - 0) = f'' d := hmd.symm
    rw [sub_zero] at h1
    exact (div_eq_iff hcpos.ne').mp h1
  have hd_mem : 1 - d ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hd.2, hcy, hy1], by linarith [hd.1]⟩
  have hpow : |(1 - d) ^ (a - 3)| ≤ max 1 ((2 : ℝ) ^ (3 - a)) := by
    have hnn : 0 ≤ (1 - d) ^ (a - 3) := Real.rpow_nonneg (by linarith [hd_mem.1]) _
    rw [abs_of_nonneg hnn]
    rcases le_or_gt (a - 3) 0 with hexp | hexp
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : (1 - d) ^ (a - 3) ≤ (1 / 2 : ℝ) ^ (a - 3) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hd_mem.1 hexp
      have h2 : (1 / 2 : ℝ) ^ (a - 3) = (2 : ℝ) ^ (3 - a) := by
        rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub]
      rwa [h2] at h1
    · refine le_trans ?_ (le_max_left _ _)
      exact Real.rpow_le_one (by linarith [hd_mem.1]) hd_mem.2 hexp.le
  rw [hfc, hfd, abs_mul, abs_mul, abs_of_pos hcpos, abs_of_pos hypos]
  calc
    |f'' d| * c * y = |a - 1| * |a - 2| * |(1 - d) ^ (a - 3)| * c * y := by
        simp [f'', abs_mul, mul_assoc]
    _ ≤ |a - 1| * |a - 2| * max 1 ((2 : ℝ) ^ (3 - a)) * y * y := by
        gcongr
    _ = |a - 1| * |a - 2| * max 1 ((2 : ℝ) ^ (3 - a)) * y ^ 2 := by ring

private lemma isBigO_log_one_add_sub {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun z ↦ Real.log (1 + u z) - u z) =O[atTop] fun z ↦ u z ^ 2 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
  rw [Real.dist_eq, sub_zero] at hz
  have hlt : |-u z| < 1 := by rw [abs_neg]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, sub_neg_eq_add,
    abs_neg] at hlog
  rw [add_comm (-u z), ← sub_eq_add_neg] at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  have hden : (1 / 2 : ℝ) ≤ 1 - |u z| := by linarith
  calc
    |Real.log (1 + u z) - u z| ≤ |u z| ^ 2 / (1 - |u z|) := by simpa [pow_two] using hlog
    _ ≤ |u z| ^ 2 / (1 / 2) := by gcongr
    _ = 2 * u z ^ 2 := by rw [sq_abs]; ring

private lemma isBigO_log_one_add_sub_sub {u : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    (fun z ↦ Real.log (1 + u z) - (u z - u z ^ 2 / 2)) =O[atTop] fun z ↦ |u z| ^ 3 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
  rw [Real.dist_eq, sub_zero] at hz
  have hlt : |-u z| < 1 := by rw [abs_neg]; linarith
  have hlog := Real.abs_log_sub_add_sum_range_le hlt 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one,
    Nat.cast_zero, Nat.cast_one, div_one, sub_neg_eq_add, abs_neg] at hlog
  have hid : -u z + (-u z) ^ (1 + 1) / (1 + 1) + Real.log (1 + u z) =
      Real.log (1 + u z) - (u z - u z ^ 2 / 2) := by ring
  rw [hid] at hlog
  have h3 : 0 ≤ |u z| ^ 3 := pow_nonneg (abs_nonneg _) 3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3]
  have hden : (1 / 2 : ℝ) ≤ 1 - |u z| := by linarith
  calc
    |Real.log (1 + u z) - (u z - u z ^ 2 / 2)| ≤ |u z| ^ 3 / (1 - |u z|) := hlog
    _ ≤ |u z| ^ 3 / (1 / 2) := by gcongr
    _ = 2 * |u z| ^ 3 := by ring

private lemma integrableOn_exp_neg_mul_rpow {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * τ) * τ ^ (s - 1)) (Ioi 0) := by
  have hconv := Real.GammaIntegral_convergent hs
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1))
    0 hc).mpr (by simpa [mul_zero] using hconv)
  have heq : IntegrableOn (fun τ : ℝ ↦ Real.exp (-c * τ) * (c * τ) ^ (s - 1)) (Ioi 0) := by
    simpa [mul_comm, neg_mul] using h
  refine IntegrableOn.congr_fun (heq.const_mul (c ^ (-(s - 1)))) ?_ measurableSet_Ioi
  intro τ (hτ : 0 < τ)
  dsimp only
  rw [Real.mul_rpow hc.le hτ.le]
  have hcan : c ^ (-(s - 1)) * c ^ (s - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-c * τ) * τ ^ (s - 1)) * hcan

private lemma isLittleO_exp_neg_mul_atTop_rpow {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun z : ℝ ↦ Real.exp (-c * z)) =o[atTop] fun z ↦ z ^ p := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-p) c hc
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [Real.rpow_neg hz.le, inv_mul_eq_div]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz hp0
    exact absurd hp0 (Real.rpow_pos_of_pos hz p).ne'


/-! ### Asymmetric model MGF asymptotics (`lem:mgf2`) -/

private lemma abs_one_sub_rpow_le (a : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1)| ≤ C := by
  refine ⟨max 1 ((2 : ℝ) ^ (1 - a)), by positivity, fun y hy0 hy1 ↦ ?_⟩
  have h1y : 1 / 2 ≤ 1 - y := by linarith
  have hnn : 0 ≤ (1 - y) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
  rw [abs_of_nonneg hnn]
  rcases le_or_gt (a - 1) 0 with hexp | hexp
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : (1 - y) ^ (a - 1) ≤ (1 / 2 : ℝ) ^ (a - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1y hexp
    have h2 : (1 / 2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (1 - a) := by
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_sub]
    rwa [h2] at h1
  · refine le_trans ?_ (le_max_left _ _)
    exact Real.rpow_le_one (by linarith) (by linarith) hexp.le

private lemma abs_one_sub_rpow_sub_one_le (a : ℝ) :
    ∃ C > 0, ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1) - 1| ≤ C * y := by
  let C₀ : ℝ := |a - 1| * |a - 2| * max 1 ((2 : ℝ) ^ (3 - a))
  refine ⟨C₀ / 2 + |a - 1| + 1, by positivity, fun y hy0 hy1 ↦ ?_⟩
  have hb := abs_one_sub_rpow_sub_le a hy0 hy1
  have hy2 : y ^ 2 ≤ y / 2 := by nlinarith
  calc
    |(1 - y) ^ (a - 1) - 1| = |((1 - y) ^ (a - 1) - (1 - (a - 1) * y)) - (a - 1) * y| := by
        ring_nf
    _ ≤ |(1 - y) ^ (a - 1) - (1 - (a - 1) * y)| + |(a - 1) * y| := abs_sub _ _
    _ ≤ C₀ * y ^ 2 + |a - 1| * y := by
        gcongr
        rw [abs_mul, abs_of_nonneg hy0]
    _ ≤ C₀ * (y / 2) + |a - 1| * y := by gcongr
    _ = (C₀ / 2 + |a - 1|) * y := by ring
    _ ≤ (C₀ / 2 + |a - 1| + 1) * y := by nlinarith

private lemma isLittleO_exp_neg_sqrt_atTop {c : ℝ} (hc : 0 < c) (p : ℝ) :
    (fun z : ℝ ↦ Real.exp (-c * Real.sqrt z)) =o[atTop] fun z ↦ z ^ p := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨max b 0 ^ 2, fun x hx ↦
      le_trans (le_max_left b 0)
        ((Real.sqrt_le_sqrt hx).trans_eq' (Real.sqrt_sq (le_max_right b 0)))⟩
  have hcomp := (isLittleO_exp_neg_mul_atTop_rpow hc (2 * p)).comp_tendsto hsqrt_top
  refine hcomp.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hz.le]
  congr 1
  ring

/-- Integrability of the unnormalized Beta kernel `y ↦ y ^ (b - 1) * (1 - y) ^ (a - 1)`
on `(0, 1)`. -/
theorem integrableOn_betaKernel_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ y ^ (b - 1) * (1 - y) ^ (a - 1)) (Ioo (0 : ℝ) 1) := by
  let _ := isProbabilityMeasureBeta hb ha
  have hint : Integrable (fun y : ℝ ↦ betaPDFReal b a y * 1) :=
    (TauCeti.Probability.integrable_betaMeasure_iff hb ha).mp (integrable_const (1 : ℝ))
  have hint_on : IntegrableOn (fun y : ℝ ↦ betaPDFReal b a y * 1) (Ioo (0 : ℝ) 1) :=
    hint.integrableOn
  refine IntegrableOn.congr_fun (hint_on.const_mul (ProbabilityTheory.beta b a)) ?_
    measurableSet_Ioo
  intro y (hy : 0 < y ∧ y < 1)
  simp only [betaPDFReal, hy, and_self, ↓reduceIte, mul_one, one_div, ← mul_assoc,
    mul_inv_cancel₀ (beta_pos hb ha).ne', one_mul]

private lemma integrableOn_betaKernel_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ y ^ (b - 1) * (1 - y) ^ (a - 1)) (Ioc (0 : ℝ) 1) :=
  (integrableOn_betaKernel_Ioo ha hb).congr_set_ae Ioo_ae_eq_Ioc.symm

private lemma mgf_g2m2Measure_eq_split {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z =
      (ProbabilityTheory.beta a b)⁻¹ * Real.exp (μ₁ * z + σ₁ ^ 2 * z ^ 2 / 2) *
        ((∫ y in Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) * y +
            ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * z ^ 2 * y ^ 2) *
            (y ^ (b - 1) * (1 - y) ^ (a - 1))) +
         (∫ y in Ioc (1 / 2 : ℝ) 1,
          Real.exp (-(σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) * y +
            ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * z ^ 2 * y ^ 2) *
            (y ^ (b - 1) * (1 - y) ^ (a - 1)))) := by
  let Δ : ℝ := μ₁ - μ₂
  let q : ℝ := (σ₁ ^ 2 + σ₂ ^ 2) / 2
  let T : ℝ := μ₁ * z + σ₁ ^ 2 * z ^ 2 / 2
  let B : ℝ := σ₁ ^ 2 * z ^ 2 + Δ * z
  have hmgf := mgf_g2m2Measure (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb z
  rw [hmgf, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb]
  simp only [smul_eq_mul, one_div, coe_condVar]
  have hIoc : (∫ u in Ioo (0 : ℝ) 1, (u ^ (a - 1) * (1 - u) ^ (b - 1)) *
      Real.exp (z * (u * μ₁ + (1 - u) * μ₂) +
        z ^ 2 * (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) / 2)) =
      ∫ u in (0 : ℝ)..1, (u ^ (a - 1) * (1 - u) ^ (b - 1)) *
        Real.exp (z * (u * μ₁ + (1 - u) * μ₂) +
          z ^ 2 * (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) / 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ ↦ (u ^ (a - 1) * (1 - u) ^ (b - 1)) *
      Real.exp (z * (u * μ₁ + (1 - u) * μ₂) +
        z ^ 2 * (u ^ 2 * σ₁ ^ 2 + (1 - u) ^ 2 * σ₂ ^ 2) / 2))
    (a := 0) (b := 1) 1
  norm_num at hsub
  rw [hIoc, ← hsub, intervalIntegral.integral_of_le zero_le_one]
  have hcongr :
      (∫ y in Ioc (0 : ℝ) 1,
        (1 - y) ^ (a - 1) * y ^ (b - 1) *
          Real.exp (z * ((1 - y) * μ₁ + y * μ₂) +
            z ^ 2 * ((1 - y) ^ 2 * σ₁ ^ 2 + y ^ 2 * σ₂ ^ 2) / 2)) =
      Real.exp T * ∫ y in Ioc (0 : ℝ) 1,
        Real.exp (-B * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    have hexp_eq : z * ((1 - y) * μ₁ + y * μ₂) +
        z ^ 2 * ((1 - y) ^ 2 * σ₁ ^ 2 + y ^ 2 * σ₂ ^ 2) / 2 =
        T + (-B * y + q * z ^ 2 * y ^ 2) := by
      simp only [T, B, q, Δ]
      ring
    rw [hexp_eq, Real.exp_add]
    ring
  rw [hcongr]
  have hM : ∃ M : ℝ, ∀ y ∈ Ioc (0 : ℝ) 1,
      Real.exp (-B * y + q * z ^ 2 * y ^ 2) ≤ M := by
    refine ⟨Real.exp (|B| + |q * z ^ 2|), fun y hy ↦ Real.exp_le_exp.mpr ?_⟩
    have hy0 : 0 ≤ y := hy.1.le
    have hy1 : y ≤ 1 := hy.2
    have h1 : -B * y ≤ |B| := by
      calc -B * y = -(B * y) := by ring
        _ ≤ |B * y| := neg_le_abs _
        _ = |B| * |y| := abs_mul _ _
        _ = |B| * y := by rw [abs_of_nonneg hy0]
        _ ≤ |B| * 1 := by gcongr
        _ = |B| := mul_one _
    have h2 : q * z ^ 2 * y ^ 2 ≤ |q * z ^ 2| := by
      calc q * z ^ 2 * y ^ 2 ≤ |q * z ^ 2| * y ^ 2 := by
            gcongr; exact le_abs_self _
        _ ≤ |q * z ^ 2| * 1 := by gcongr; nlinarith
        _ = |q * z ^ 2| := mul_one _
    linarith
  obtain ⟨M, hM⟩ := hM
  have hint_all : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-B * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)))
      (Ioc (0 : ℝ) 1) := by
    refine ((integrableOn_betaKernel_Ioc ha hb).const_mul M).mono' ?_ ?_
    · exact ((Measurable.mul (by fun_prop) (by fun_prop)) : Measurable fun y : ℝ ↦
        Real.exp (-B * y + q * z ^ 2 * y ^ 2) *
          (y ^ (b - 1) * (1 - y) ^ (a - 1))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 ≤ y := hy.1.le
      have hy1 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
      have hk : 0 ≤ y ^ (b - 1) * (1 - y) ^ (a - 1) :=
        mul_nonneg (Real.rpow_nonneg hy0 _) (Real.rpow_nonneg hy1 _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hk)]
      exact mul_le_mul_of_nonneg_right (hM y hy) hk
  have hint_L : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-B * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)))
      (Ioc (0 : ℝ) (1 / 2)) :=
    hint_all.mono_set (Ioc_subset_Ioc_right (by norm_num))
  have hint_R : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-B * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)))
      (Ioc (1 / 2 : ℝ) 1) :=
    hint_all.mono_set (Ioc_subset_Ioc_left (by norm_num))
  have hunion : Ioc (0 : ℝ) (1 / 2) ∪ Ioc (1 / 2 : ℝ) 1 = Ioc (0 : ℝ) 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
    hint_L hint_R]
  have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h12, ← mul_assoc]

private lemma asym_far_isLittleO {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hlex : σ₂ < σ₁ ∨ (σ₁ = σ₂ ∧ μ₂ < μ₁)) :
    (fun z : ℝ ↦ (σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) ^ b *
      ∫ y in Ioc (1 / 2 : ℝ) 1,
        Real.exp (-(σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) * y +
          ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * z ^ 2 * y ^ 2) *
          (y ^ (b - 1) * (1 - y) ^ (a - 1))) =o[atTop]
      fun z ↦ z ^ (-4 : ℝ) := by
  let Δ : ℝ := μ₁ - μ₂
  let q : ℝ := (σ₁ ^ 2 + σ₂ ^ 2) / 2
  let B : ℝ → ℝ := fun z ↦ σ₁ ^ 2 * z ^ 2 + Δ * z
  have hfar_exp : ∃ c₀ > 0, ∀ᶠ z in atTop, ∀ y ∈ Ioc (1 / 2 : ℝ) 1,
      -B z * y + q * z ^ 2 * y ^ 2 ≤ -c₀ * z := by
    rcases hlex with hσ | ⟨rfl, hμ⟩
    · refine ⟨(σ₁ ^ 2 - σ₂ ^ 2) / 8, by nlinarith, ?_⟩
      filter_upwards [eventually_ge_atTop (max 1 (4 * |Δ| / (σ₁ ^ 2 - σ₂ ^ 2)))] with z hz y hy
      have hz1 : 1 ≤ z := le_trans (le_max_left _ _) hz
      have hzΔ : 4 * |Δ| / (σ₁ ^ 2 - σ₂ ^ 2) ≤ z := le_trans (le_max_right _ _) hz
      have hdiff_pos : 0 < σ₁ ^ 2 - σ₂ ^ 2 := by nlinarith
      have hquad : σ₁ ^ 2 - σ₂ ^ 2 ≤ σ₁ ^ 2 * (2 - y) - σ₂ ^ 2 * y := by
        nlinarith [hy.1, hy.2, sq_nonneg σ₁, sq_nonneg σ₂]
      have hbr : z * (σ₁ ^ 2 - σ₂ ^ 2) / 4 ≤
          z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₂ ^ 2 * y) / 2 := by
        have h1 : -z * |Δ| ≤ z * Δ := by
          have := neg_abs_le Δ
          nlinarith
        have h2 : z * |Δ| ≤ z ^ 2 * (σ₁ ^ 2 - σ₂ ^ 2) / 4 := by
          have := (div_le_iff₀ hdiff_pos).mp hzΔ
          nlinarith
        have h3 : z ^ 2 * (σ₁ ^ 2 - σ₂ ^ 2) / 2 ≤
            z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₂ ^ 2 * y) / 2 := by
          gcongr
        have h4 : z * (σ₁ ^ 2 - σ₂ ^ 2) / 4 ≤ z ^ 2 * (σ₁ ^ 2 - σ₂ ^ 2) / 4 := by
          have : z ≤ z ^ 2 := by nlinarith
          nlinarith
        linarith
      have hid : -B z * y + q * z ^ 2 * y ^ 2 =
          -y * (z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₂ ^ 2 * y) / 2) := by
        dsimp only [B, q, Δ]; ring
      rw [hid]
      have hpos_br : 0 ≤ z * (σ₁ ^ 2 - σ₂ ^ 2) / 4 := by positivity
      have hmul : (1 / 2 : ℝ) * (z * (σ₁ ^ 2 - σ₂ ^ 2) / 4) ≤
          y * (z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₂ ^ 2 * y) / 2) :=
        mul_le_mul hy.1.le hbr hpos_br (by linarith [hy.1])
      linarith
    · have hΔ_pos : 0 < Δ := sub_pos.mpr hμ
      refine ⟨Δ / 2, by linarith, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz y hy
      have hquad : 0 ≤ σ₁ ^ 2 * (2 - y) - σ₁ ^ 2 * y := by nlinarith [hy.2, sq_nonneg σ₁]
      have hbr : z * Δ ≤ z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₁ ^ 2 * y) / 2 := by
        linarith [mul_nonneg (div_nonneg (sq_nonneg z) two_pos.le) hquad]
      have hid : -B z * y + q * z ^ 2 * y ^ 2 =
          -y * (z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₁ ^ 2 * y) / 2) := by
        dsimp only [B, q, Δ]; ring
      rw [hid]
      have hmul : (1 / 2 : ℝ) * (z * Δ) ≤
          y * (z * Δ + z ^ 2 * (σ₁ ^ 2 * (2 - y) - σ₁ ^ 2 * y) / 2) :=
        mul_le_mul hy.1.le hbr (mul_nonneg hz hΔ_pos.le) (by linarith [hy.1])
      linarith
  obtain ⟨c₀, hc₀, hfar_ev⟩ := hfar_exp
  let K : ℝ := ∫ y in Ioc (1 / 2 : ℝ) 1, y ^ (b - 1) * (1 - y) ^ (a - 1)
  have hK_int : IntegrableOn (fun y : ℝ ↦ y ^ (b - 1) * (1 - y) ^ (a - 1)) (Ioc (1 / 2 : ℝ) 1) :=
    (integrableOn_betaKernel_Ioc ha hb).mono_set (Ioc_subset_Ioc_left (by norm_num))
  have hK_nn : 0 ≤ K := setIntegral_nonneg measurableSet_Ioc fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
  have hB_le : ∀ᶠ z in atTop, 0 < B z ∧ B z ≤ 2 * σ₁ ^ 2 * z ^ 2 := by
    filter_upwards [eventually_gt_atTop (max 0 (|Δ| / σ₁ ^ 2 + 1))] with z hz
    have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hzΔ : |Δ| < σ₁ ^ 2 * z := by
      have : |Δ| / σ₁ ^ 2 + 1 < z := lt_of_le_of_lt (le_max_right _ _) hz
      nlinarith [(div_lt_iff₀ (sq_pos_of_pos hσ₁)).mp (by linarith : |Δ| / σ₁ ^ 2 < z)]
    have hΔz : |Δ * z| ≤ σ₁ ^ 2 * z ^ 2 := by
      rw [abs_mul, abs_of_pos hz0]
      nlinarith
    have h1 : 0 < B z := by
      dsimp only [B]
      have hstrict : |Δ * z| < σ₁ ^ 2 * z ^ 2 := by
        rw [abs_mul, abs_of_pos hz0]
        exact (mul_lt_mul_of_pos_right hzΔ hz0).trans_eq (by ring)
      linarith [neg_abs_le (Δ * z)]
    have h2 : B z ≤ 2 * σ₁ ^ 2 * z ^ 2 := by
      dsimp only [B]
      linarith [le_abs_self (Δ * z)]
    exact ⟨h1, h2⟩
  have hbound : ∀ᶠ z in atTop,
      ‖B z ^ b * ∫ y in Ioc (1 / 2 : ℝ) 1,
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))‖ ≤
        (2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z)) := by
    filter_upwards [hfar_ev, hB_le, eventually_gt_atTop (0 : ℝ)] with z hz_far ⟨hB0, hB2⟩ hz0
    have hint_f : IntegrableOn
        (fun y : ℝ ↦ Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)))
        (Ioc (1 / 2 : ℝ) 1) := by
      refine (hK_int.const_mul (Real.exp (-c₀ * z))).mono' ?_ ?_
      · exact (by fun_prop : Measurable fun y : ℝ ↦
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) *
            (y ^ (b - 1) * (1 - y) ^ (a - 1))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hk : 0 ≤ y ^ (b - 1) * (1 - y) ^ (a - 1) :=
          mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
            (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hk)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hz_far y hy)) hk
    have hmono :
        (∫ y in Ioc (1 / 2 : ℝ) 1,
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) ≤
        Real.exp (-c₀ * z) * K := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_f (hK_int.const_mul _) measurableSet_Ioc fun y hy ↦ ?_
      have hk : 0 ≤ y ^ (b - 1) * (1 - y) ^ (a - 1) :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hz_far y hy)) hk
    have hnn : 0 ≤ ∫ y in Ioc (1 / 2 : ℝ) 1,
        Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)) :=
      setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _))
    have hBr : B z ^ b ≤ (2 * σ₁ ^ 2) ^ b * z ^ (2 * b) := by
      calc B z ^ b ≤ (2 * σ₁ ^ 2 * z ^ 2) ^ b := Real.rpow_le_rpow hB0.le hB2 hb.le
        _ = (2 * σ₁ ^ 2) ^ b * (z ^ 2) ^ b := Real.mul_rpow (by positivity) (sq_nonneg z)
        _ = (2 * σ₁ ^ 2) ^ b * z ^ (2 * b) := by
            rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz0.le, Nat.cast_ofNat]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hB0.le b) hnn)]
    calc B z ^ b * ∫ y in Ioc (1 / 2 : ℝ) 1,
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))
      ≤ ((2 * σ₁ ^ 2) ^ b * z ^ (2 * b)) * (Real.exp (-c₀ * z) * K) :=
          mul_le_mul hBr hmono hnn (by positivity)
      _ = (2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z)) := by ring
  have hlo : (fun z : ℝ ↦ (2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z))) =o[atTop]
      fun z ↦ z ^ (-4 : ℝ) := by
    have h2 : (fun z : ℝ ↦ z ^ (2 * b) * Real.exp (-c₀ * z)) =o[atTop]
        fun z ↦ z ^ (2 * b) * z ^ (-4 - 2 * b) :=
      (isBigO_refl (fun z : ℝ ↦ z ^ (2 * b)) atTop).mul_isLittleO
        (isLittleO_exp_neg_mul_atTop_rpow hc₀ (-4 - 2 * b))
    have h2' := h2.const_mul_left ((2 * σ₁ ^ 2) ^ b * K)
    refine h2'.trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [← Real.rpow_add hz]
    simp [add_sub_cancel]
  have hbd_bigO : (fun z : ℝ ↦ B z ^ b * ∫ y in Ioc (1 / 2 : ℝ) 1,
      Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) =O[atTop]
      fun z : ℝ ↦ (2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with z hz hz0
    rw [one_mul]
    calc ‖B z ^ b * _‖ ≤ (2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z)) := hz
      _ = ‖(2 * σ₁ ^ 2) ^ b * K * (z ^ (2 * b) * Real.exp (-c₀ * z))‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg hz0.le _) (Real.exp_pos _).le))]
  exact hbd_bigO.trans_isLittleO hlo

private lemma asym_near_term1 {a b C₀ C₁ C₂ C_B C_κ Bz κz z : ℝ}
    (hb : 0 < b) (hz0 : 0 < z) (hB_pos : 0 < Bz) (hκ_nn : 0 ≤ κz)
    (hBinv_le : Bz⁻¹ ≤ C_B * z ^ (-2 : ℝ)) (hκ_le : κz ≤ C_κ * z ^ (-2 : ℝ))
    (hκ_bd : C_κ ≤ z) (hz_rpow : 2 * C_B ≤ z ^ (3 / 2 : ℝ)) (hsqrt_lt : Real.sqrt z ≤ Bz / 2)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hpow_bd : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1)| ≤ C₀)
    (hpow_one : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1) - 1| ≤ C₂ * y)
    (hpow_sub : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1) - (1 - (a - 1) * y)| ≤ C₁ * y ^ 2)
    (hint_g : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1) *
      (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))) (Ioc 0 (Bz / 2)))
    (hint_a : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1) *
      (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))) (Ioi 0)) :
    ‖∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) *
      ((Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)))‖ ≤
      (C_κ ^ 2 * C₀ * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 3)) +
        C_κ * C₂ * C_B * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 2)) +
        C₁ * C_B ^ 2 * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 1))) * z ^ (-4 : ℝ) := by
  have hint2 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b + 1)) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow one_pos (by linarith : 0 < b + 2)
    simpa [neg_one_mul, show b + 2 - 1 = b + 1 by ring] using h
  have hint3 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b + 2)) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow one_pos (by linarith : 0 < b + 3)
    simpa [neg_one_mul, show b + 3 - 1 = b + 2 by ring] using h
  have hint4 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b + 3)) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow one_pos (by linarith : 0 < b + 4)
    simpa [neg_one_mul, show b + 4 - 1 = b + 3 by ring] using h
  have hC_B : 0 ≤ C_B := by
    have : 0 ≤ Bz⁻¹ := inv_nonneg.mpr hB_pos.le
    have : 0 ≤ C_B * z ^ (-2 : ℝ) := this.trans hBinv_le
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hz0 _)
  have hC_κ : 0 ≤ C_κ := by
    have : 0 ≤ C_κ * z ^ (-2 : ℝ) := hκ_nn.trans hκ_le
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hz0 _)
  have hdom : ∀ τ ∈ Ioc 0 (Real.sqrt z),
      ‖Real.exp (-τ) * τ ^ (b - 1) *
        ((Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
          (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)))‖ ≤
      z ^ (-4 : ℝ) * (C_κ ^ 2 * C₀ * (Real.exp (-τ) * τ ^ (b + 3)) +
        C_κ * C₂ * C_B * (Real.exp (-τ) * τ ^ (b + 2)) +
        C₁ * C_B ^ 2 * (Real.exp (-τ) * τ ^ (b + 1))) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ_sq : τ ^ 2 ≤ z := by
      have : τ ≤ Real.sqrt z := hτ.2
      nlinarith [Real.sq_sqrt hz0.le]
    have hκτ2 : |κz * τ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hκ_nn (sq_nonneg τ))]
      calc κz * τ ^ 2 ≤ (C_κ * z ^ (-2 : ℝ)) * z :=
            mul_le_mul hκ_le hτ_sq (sq_nonneg τ) (by positivity)
        _ = C_κ / z := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le,
              Real.rpow_natCast]
            have hz' : z ≠ 0 := hz0.ne'; field_simp [hz']
        _ ≤ 1 := (div_le_one hz0).mpr hκ_bd
    have hτB : τ / Bz ≤ 1 / 2 := by
      calc τ / Bz = τ * Bz⁻¹ := div_eq_mul_inv _ _
        _ ≤ Real.sqrt z * (C_B * z ^ (-2 : ℝ)) := by gcongr; exact hτ.2
        _ = C_B / z ^ (3 / 2 : ℝ) := by
            have hcan : z ^ (1 / 2 : ℝ) * (z ^ (2 : ℕ))⁻¹ = (z ^ (3 / 2 : ℝ))⁻¹ := by
              rw [← Real.rpow_natCast z 2, ← Real.rpow_neg hz0.le, ← Real.rpow_add hz0]
              have hexp : (1 / 2 : ℝ) + -(2 : ℕ) = -(3 / 2 : ℝ) := by norm_num
              rw [hexp, Real.rpow_neg hz0.le]
            rw [Real.sqrt_eq_rpow, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hz0.le, Real.rpow_natCast]
            calc z ^ (1 / 2 : ℝ) * (C_B * (z ^ (2 : ℕ))⁻¹)
              = C_B * (z ^ (1 / 2 : ℝ) * (z ^ (2 : ℕ))⁻¹) := by ring
              _ = C_B * (z ^ (3 / 2 : ℝ))⁻¹ := by rw [hcan]
              _ = C_B / z ^ (3 / 2 : ℝ) := (div_eq_mul_inv _ _).symm
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hz0 _)]
            linarith
    have hsplit_err : (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)) =
        (Real.exp (κz * τ ^ 2) - 1 - κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1) +
        κz * τ ^ 2 * ((1 - τ / Bz) ^ (a - 1) - 1) +
        ((1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz)) := by ring
    have he1 := abs_exp_sub_one_sub_le hκτ2
    have he2 := hpow_bd (τ / Bz) (div_nonneg hτ0.le hB_pos.le) hτB
    have he3 := hpow_one (τ / Bz) (div_nonneg hτ0.le hB_pos.le) hτB
    have he4 := hpow_sub (τ / Bz) (div_nonneg hτ0.le hB_pos.le) hτB
    have hz_m4 : (z ^ (-2 : ℝ)) ^ 2 = z ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast (z ^ (-2 : ℝ)) 2, ← Real.rpow_mul hz0.le, Nat.cast_ofNat]
      norm_num
    have ht1 : |(Real.exp (κz * τ ^ 2) - 1 - κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)| ≤
        z ^ (-4 : ℝ) * (C_κ ^ 2 * C₀ * τ ^ 4) := by
      rw [abs_mul]
      calc |Real.exp (κz * τ ^ 2) - 1 - κz * τ ^ 2| * |(1 - τ / Bz) ^ (a - 1)|
        ≤ (κz * τ ^ 2) ^ 2 * C₀ := mul_le_mul he1 he2 (abs_nonneg _) (sq_nonneg _)
        _ ≤ (C_κ * z ^ (-2 : ℝ) * τ ^ 2) ^ 2 * C₀ := by gcongr
        _ = (z ^ (-2 : ℝ)) ^ 2 * (C_κ ^ 2 * C₀ * τ ^ 4) := by ring
        _ = z ^ (-4 : ℝ) * (C_κ ^ 2 * C₀ * τ ^ 4) := by rw [hz_m4]
    have ht2 : |κz * τ ^ 2 * ((1 - τ / Bz) ^ (a - 1) - 1)| ≤
        z ^ (-4 : ℝ) * (C_κ * C₂ * C_B * τ ^ 3) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hκ_nn (sq_nonneg τ))]
      calc κz * τ ^ 2 * |(1 - τ / Bz) ^ (a - 1) - 1|
        ≤ (C_κ * z ^ (-2 : ℝ) * τ ^ 2) * (C₂ * (τ * Bz⁻¹)) := by
            rw [← div_eq_mul_inv]; exact mul_le_mul (by gcongr) he3 (abs_nonneg _) (by positivity)
        _ ≤ (C_κ * z ^ (-2 : ℝ) * τ ^ 2) * (C₂ * (τ * (C_B * z ^ (-2 : ℝ)))) := by gcongr
        _ = (z ^ (-2 : ℝ)) ^ 2 * (C_κ * C₂ * C_B * τ ^ 3) := by ring
        _ = z ^ (-4 : ℝ) * (C_κ * C₂ * C_B * τ ^ 3) := by rw [hz_m4]
    have ht3 : |(1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz)| ≤
        z ^ (-4 : ℝ) * (C₁ * C_B ^ 2 * τ ^ 2) := by
      have hid4 : (1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz) =
          (1 - τ / Bz) ^ (a - 1) - (1 - (a - 1) * (τ / Bz)) := by ring
      have he4' : |(1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz)| ≤ C₁ * (τ * Bz⁻¹) ^ 2 := by
        rw [hid4, ← div_eq_mul_inv]
        exact he4
      calc |(1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz)|
        ≤ C₁ * (τ * Bz⁻¹) ^ 2 := he4'
        _ ≤ C₁ * (τ * (C_B * z ^ (-2 : ℝ))) ^ 2 := by gcongr
        _ = (z ^ (-2 : ℝ)) ^ 2 * (C₁ * C_B ^ 2 * τ ^ 2) := by ring
        _ = z ^ (-4 : ℝ) * (C₁ * C_B ^ 2 * τ ^ 2) := by rw [hz_m4]
    have h_err_bd : |(Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))| ≤
        z ^ (-4 : ℝ) * (C_κ ^ 2 * C₀ * τ ^ 4 + C_κ * C₂ * C_B * τ ^ 3 +
          C₁ * C_B ^ 2 * τ ^ 2) := by
      rw [hsplit_err]
      have htri : |(Real.exp (κz * τ ^ 2) - 1 - κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1) +
          κz * τ ^ 2 * ((1 - τ / Bz) ^ (a - 1) - 1) +
          ((1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz))| ≤
          |(Real.exp (κz * τ ^ 2) - 1 - κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)| +
          |κz * τ ^ 2 * ((1 - τ / Bz) ^ (a - 1) - 1)| +
          |(1 - τ / Bz) ^ (a - 1) - 1 + (a - 1) * (τ / Bz)| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have hτ4 : τ ^ (b - 1) * τ ^ 4 = τ ^ (b + 3) := by
      rw [← Real.rpow_natCast τ 4, ← Real.rpow_add hτ0, Nat.cast_ofNat]; congr 1; ring
    have hτ3 : τ ^ (b - 1) * τ ^ 3 = τ ^ (b + 2) := by
      rw [← Real.rpow_natCast τ 3, ← Real.rpow_add hτ0, Nat.cast_ofNat]; congr 1; ring
    have hτ2 : τ ^ (b - 1) * τ ^ 2 = τ ^ (b + 1) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ0, Nat.cast_ofNat]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hτ0.le _))]
    calc Real.exp (-τ) * τ ^ (b - 1) *
          |Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1) - (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))|
      ≤ Real.exp (-τ) * τ ^ (b - 1) * (z ^ (-4 : ℝ) *
          (C_κ ^ 2 * C₀ * τ ^ 4 + C_κ * C₂ * C_B * τ ^ 3 + C₁ * C_B ^ 2 * τ ^ 2)) := by gcongr
      _ = z ^ (-4 : ℝ) * (C_κ ^ 2 * C₀ * (Real.exp (-τ) * (τ ^ (b - 1) * τ ^ 4)) +
          C_κ * C₂ * C_B * (Real.exp (-τ) * (τ ^ (b - 1) * τ ^ 3)) +
          C₁ * C_B ^ 2 * (Real.exp (-τ) * (τ ^ (b - 1) * τ ^ 2))) := by ring
      _ = _ := by rw [hτ4, hτ3, hτ2]
  have hint_dom : IntegrableOn (fun τ : ℝ ↦ z ^ (-4 : ℝ) *
      (C_κ ^ 2 * C₀ * (Real.exp (-τ) * τ ^ (b + 3)) +
        C_κ * C₂ * C_B * (Real.exp (-τ) * τ ^ (b + 2)) +
        C₁ * C_B ^ 2 * (Real.exp (-τ) * τ ^ (b + 1)))) (Ioi 0) :=
    (((hint4.const_mul _).add (hint3.const_mul _)).add (hint2.const_mul _)).const_mul _
  have hsub_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1) *
      ((Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)))) (Ioc 0 (Real.sqrt z)) :=
    ((hint_g.mono_set (Ioc_subset_Ioc_right hsqrt_lt)).sub
      (hint_a.mono_set Ioc_subset_Ioi_self)).congr_fun
      (fun τ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have h_eq_rhs : ∫ τ in Ioi (0 : ℝ), z ^ (-4 : ℝ) *
      (C_κ ^ 2 * C₀ * (Real.exp (-τ) * τ ^ (b + 3)) +
        C_κ * C₂ * C_B * (Real.exp (-τ) * τ ^ (b + 2)) +
        C₁ * C_B ^ 2 * (Real.exp (-τ) * τ ^ (b + 1))) =
      (C_κ ^ 2 * C₀ * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 3)) +
        C_κ * C₂ * C_B * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 2)) +
        C₁ * C_B ^ 2 * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 1))) * z ^ (-4 : ℝ) := by
    have hadd1 := integral_add ((hint4.const_mul (C_κ ^ 2 * C₀)).add
      (hint3.const_mul (C_κ * C₂ * C_B))) (hint2.const_mul (C₁ * C_B ^ 2))
    have hadd2 := integral_add (hint4.const_mul (C_κ ^ 2 * C₀))
      (hint3.const_mul (C_κ * C₂ * C_B))
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    rw [integral_const_mul, hadd1, hadd2]
    ring
  calc ‖∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) *
        ((Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
          (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)))‖
    ≤ ∫ τ in Ioc 0 (Real.sqrt z), ‖Real.exp (-τ) * τ ^ (b - 1) *
        ((Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)) -
          (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioc 0 (Real.sqrt z), z ^ (-4 : ℝ) *
          (C_κ ^ 2 * C₀ * (Real.exp (-τ) * τ ^ (b + 3)) +
            C_κ * C₂ * C_B * (Real.exp (-τ) * τ ^ (b + 2)) +
            C₁ * C_B ^ 2 * (Real.exp (-τ) * τ ^ (b + 1))) :=
        setIntegral_mono_on hsub_int.norm (hint_dom.mono_set Ioc_subset_Ioi_self)
          measurableSet_Ioc hdom
    _ ≤ ∫ τ in Ioi (0 : ℝ), z ^ (-4 : ℝ) *
          (C_κ ^ 2 * C₀ * (Real.exp (-τ) * τ ^ (b + 3)) +
            C_κ * C₂ * C_B * (Real.exp (-τ) * τ ^ (b + 2)) +
            C₁ * C_B ^ 2 * (Real.exp (-τ) * τ ^ (b + 1))) := by
        refine setIntegral_mono_set hint_dom ?_ Ioc_subset_Ioi_self.eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact mul_nonneg (Real.rpow_nonneg hz0.le _) (add_nonneg (add_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _)))
          (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))))
          (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))))
    _ = _ := h_eq_rhs

private lemma asym_near_term2 {a b C₀ Bz κz z : ℝ}
    (hb : 0 < b) (hz0 : 0 < z) (hB_pos : 0 < Bz) (hκ_nn : 0 ≤ κz) (hκ_max : κz * (Bz / 2) ≤ 3 / 4)
    (hC₀ : 0 ≤ C₀) (hpow_bd : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → |(1 - y) ^ (a - 1)| ≤ C₀)
    (hint_g : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1) *
      (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))) (Ioc 0 (Bz / 2))) :
    ‖∫ τ in Ioc (Real.sqrt z) (Bz / 2), Real.exp (-τ) * τ ^ (b - 1) *
      (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))‖ ≤
      C₀ * (∫ τ in Ioi 0, Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) *
        Real.exp (-(1 / 8) * Real.sqrt z) := by
  have hint_half : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (by norm_num) hb
  have hdom2 : ∀ τ ∈ Ioc (Real.sqrt z) (Bz / 2),
      ‖Real.exp (-τ) * τ ^ (b - 1) * (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))‖ ≤
      C₀ * Real.exp (-(1 / 8) * Real.sqrt z) * (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans (by positivity) hτ.1
    have hκτ : κz * τ ≤ 3 / 4 := (mul_le_mul_of_nonneg_left hτ.2 hκ_nn).trans hκ_max
    have hκτ2 : κz * τ ^ 2 ≤ 3 / 4 * τ := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκτ hτ0.le
    have hg_bd : |Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)| ≤ Real.exp (3 / 4 * τ) * C₀ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hκτ2)
        (hpow_bd (τ / Bz) (div_nonneg hτ0.le hB_pos.le)
          ((div_le_iff₀ hB_pos).mpr (by linarith [hτ.2])))
        (abs_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hτ0.le _)]
    calc Real.exp (-τ) * τ ^ (b - 1) * |Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1)|
      ≤ Real.exp (-τ) * τ ^ (b - 1) * (Real.exp (3 / 4 * τ) * C₀) := by gcongr
      _ = C₀ * (Real.exp (-τ + 3 / 4 * τ) * τ ^ (b - 1)) := by rw [Real.exp_add]; ring
      _ ≤ C₀ * (Real.exp (-(1 / 8) * Real.sqrt z + -(1 / 8) * τ) * τ ^ (b - 1)) := by
          have hexp : Real.exp (-τ + 3 / 4 * τ) ≤
              Real.exp (-(1 / 8) * Real.sqrt z + -(1 / 8) * τ) :=
            Real.exp_le_exp.mpr (by linarith [hτ.1])
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp
            (Real.rpow_nonneg hτ0.le _)) hC₀
      _ = C₀ * Real.exp (-(1 / 8) * Real.sqrt z) *
          (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) := by rw [Real.exp_add]; ring
  have hint2 : IntegrableOn (fun τ : ℝ ↦
      C₀ * Real.exp (-(1 / 8) * Real.sqrt z) *
        (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1))) (Ioi 0) :=
    hint_half.const_mul _
  calc ‖∫ τ in Ioc (Real.sqrt z) (Bz / 2), Real.exp (-τ) * τ ^ (b - 1) *
        (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))‖
    ≤ ∫ τ in Ioc (Real.sqrt z) (Bz / 2), ‖Real.exp (-τ) * τ ^ (b - 1) *
        (Real.exp (κz * τ ^ 2) * (1 - τ / Bz) ^ (a - 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioc (Real.sqrt z) (Bz / 2), C₀ * Real.exp (-(1 / 8) * Real.sqrt z) *
          (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) :=
        setIntegral_mono_on (hint_g.mono_set (Ioc_subset_Ioc_left (by positivity))).norm
          (hint2.mono_set ((Ioc_subset_Ioc_left (by positivity)).trans Ioc_subset_Ioi_self))
          measurableSet_Ioc hdom2
    _ ≤ ∫ τ in Ioi (0 : ℝ), C₀ * Real.exp (-(1 / 8) * Real.sqrt z) *
          (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) := by
        refine setIntegral_mono_set hint2 ?_
          ((Ioc_subset_Ioc_left (by positivity)).trans Ioc_subset_Ioi_self).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact mul_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))
    _ = _ := by rw [integral_const_mul]; ring

private lemma asym_near_term3 {a b C_B C_κ Bz κz z : ℝ}
    (hb : 0 < b) (hz1 : 1 < z) (hB_pos : 0 < Bz) (hκ_nn : 0 ≤ κz)
    (hBinv_le : Bz⁻¹ ≤ C_B * z ^ (-2 : ℝ)) (hκ_le : κz ≤ C_κ * z ^ (-2 : ℝ))
    (hint_a : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1) *
      (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))) (Ioi 0)) :
    ‖∫ τ in Ioi (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) *
      (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))‖ ≤
      ((∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) +
        C_κ * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
        |a - 1| * C_B * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ b)) *
        Real.exp (-(1 / 2) * Real.sqrt z) := by
  have hz0 : 0 < z := by linarith
  have hC_B : 0 ≤ C_B := nonneg_of_mul_nonneg_left
    ((inv_nonneg.mpr hB_pos.le).trans hBinv_le) (Real.rpow_pos_of_pos hz0 _)
  have hC_κ : 0 ≤ C_κ := nonneg_of_mul_nonneg_left (hκ_nn.trans hκ_le) (Real.rpow_pos_of_pos hz0 _)
  have hint_half2 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (by norm_num) hb
  have hint_half2τ : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 2) * τ) * τ ^ b) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 < b + 1)
    simpa [add_sub_cancel] using h
  have hint_half2τ2 :
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 < b + 2)
    simpa [show b + 2 - 1 = b + 1 by ring] using h
  have hz_m2 : z ^ (-2 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hz0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1.le (by norm_num))
  have hdom3 : ∀ τ ∈ Ioi (Real.sqrt z),
      ‖Real.exp (-τ) * τ ^ (b - 1) * (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))‖ ≤
      Real.exp (-(1 / 2) * Real.sqrt z) *
        (Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
          C_κ * (Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
          |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * τ ^ b)) := by
    intro τ (hτ : Real.sqrt z < τ)
    have hτ0 : 0 < τ := lt_trans (by positivity) hτ
    have hτ2 : τ ^ (b - 1) * τ ^ 2 = τ ^ (b + 1) := by
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ0, Nat.cast_ofNat]; congr 1; ring
    have hτ1 : τ ^ (b - 1) * τ = τ ^ b := by
      conv_lhs => rhs; rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ0, sub_add_cancel]
    have ha_bd : |1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)| ≤ 1 + C_κ * τ ^ 2 + |a - 1| * C_B * τ := by
      have htri : |1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)| ≤
          1 + κz * τ ^ 2 + |a - 1| * (τ * Bz⁻¹) := by
        calc |1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)|
          ≤ |1 + κz * τ ^ 2| + |(a - 1) * (τ / Bz)| := abs_sub _ _
          _ ≤ (|(1 : ℝ)| + |κz * τ ^ 2|) + |a - 1| * |τ / Bz| := by
              rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
          _ = 1 + κz * τ ^ 2 + |a - 1| * (τ * Bz⁻¹) := by
              rw [abs_one, abs_of_nonneg (mul_nonneg hκ_nn (sq_nonneg τ)),
                abs_of_nonneg (div_nonneg hτ0.le hB_pos.le), div_eq_mul_inv]
      have h1 : κz * τ ^ 2 ≤ C_κ * τ ^ 2 := by
        calc κz * τ ^ 2 ≤ C_κ * z ^ (-2 : ℝ) * τ ^ 2 := by gcongr
          _ ≤ C_κ * 1 * τ ^ 2 := by gcongr
          _ = C_κ * τ ^ 2 := by ring
      have h2 : |a - 1| * (τ * Bz⁻¹) ≤ |a - 1| * C_B * τ := by
        calc |a - 1| * (τ * Bz⁻¹) ≤ |a - 1| * (τ * (C_B * z ^ (-2 : ℝ))) := by gcongr
          _ ≤ |a - 1| * (τ * (C_B * 1)) := by gcongr
          _ = |a - 1| * C_B * τ := by ring
      linarith
    have hexp_le : Real.exp (-τ) ≤
        Real.exp (-(1 / 2) * Real.sqrt z) * Real.exp (-(1 / 2) * τ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.rpow_nonneg hτ0.le _)]
    calc Real.exp (-τ) * τ ^ (b - 1) * |1 + κz * τ ^ 2 - (a - 1) * (τ / Bz)|
      ≤ (Real.exp (-(1 / 2) * Real.sqrt z) * Real.exp (-(1 / 2) * τ)) *
          τ ^ (b - 1) * (1 + C_κ * τ ^ 2 + |a - 1| * C_B * τ) := by gcongr
      _ = Real.exp (-(1 / 2) * Real.sqrt z) *
          (Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
            C_κ * (Real.exp (-(1 / 2) * τ) * (τ ^ (b - 1) * τ ^ 2)) +
            |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * (τ ^ (b - 1) * τ))) := by ring
      _ = _ := by rw [hτ2, hτ1]
  have hint3 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 2) * Real.sqrt z) *
      (Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
        C_κ * (Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
        |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * τ ^ b))) (Ioi 0) :=
    ((hint_half2.add (hint_half2τ2.const_mul _)).add (hint_half2τ.const_mul _)).const_mul _
  have h_eq_rhs : Real.exp (-(1 / 2) * Real.sqrt z) *
      ∫ τ in Ioi (0 : ℝ),
        Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
          C_κ * (Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
          |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * τ ^ b) =
      ((∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) +
        C_κ * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
        |a - 1| * C_B * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ b)) *
        Real.exp (-(1 / 2) * Real.sqrt z) := by
    have hadd1 := integral_add (hint_half2.add (hint_half2τ2.const_mul C_κ))
      (hint_half2τ.const_mul (|a - 1| * C_B))
    have hadd2 := integral_add hint_half2 (hint_half2τ2.const_mul C_κ)
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
    rw [hadd1, hadd2]
    ring
  calc ‖∫ τ in Ioi (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) *
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))‖
    ≤ ∫ τ in Ioi (Real.sqrt z), ‖Real.exp (-τ) * τ ^ (b - 1) *
        (1 + κz * τ ^ 2 - (a - 1) * (τ / Bz))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Ioi (Real.sqrt z), Real.exp (-(1 / 2) * Real.sqrt z) *
          (Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
            C_κ * (Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
            |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * τ ^ b)) :=
        setIntegral_mono_on (hint_a.mono_set (Ioi_subset_Ioi (by positivity))).norm
          (hint3.mono_set (Ioi_subset_Ioi (by positivity))) measurableSet_Ioi hdom3
    _ ≤ ∫ τ in Ioi (0 : ℝ), Real.exp (-(1 / 2) * Real.sqrt z) *
          (Real.exp (-(1 / 2) * τ) * τ ^ (b - 1) +
            C_κ * (Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
            |a - 1| * C_B * (Real.exp (-(1 / 2) * τ) * τ ^ b)) := by
        refine setIntegral_mono_set hint3 ?_ (Ioi_subset_Ioi (by positivity)).eventuallySubset
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        exact mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))
          (mul_nonneg hC_κ (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))))
          (mul_nonneg (mul_nonneg (abs_nonneg _) hC_B)
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _))))
    _ = _ := by rw [integral_const_mul, h_eq_rhs]

private lemma asym_near_isBigO {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hlex : σ₂ < σ₁ ∨ (σ₁ = σ₂ ∧ μ₂ < μ₁)) :
    (fun z : ℝ ↦ (σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) ^ b *
        (∫ y in Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) * y +
            ((σ₁ ^ 2 + σ₂ ^ 2) / 2) * z ^ 2 * y ^ 2) *
            (y ^ (b - 1) * (1 - y) ^ (a - 1))) -
      Real.Gamma b * (1 + (((σ₁ ^ 2 + σ₂ ^ 2) / 2) * z ^ 2 /
          (σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z) ^ 2) * b * (b + 1) -
        (a - 1) * b / (σ₁ ^ 2 * z ^ 2 + (μ₁ - μ₂) * z))) =O[atTop]
      fun z ↦ z ^ (-4 : ℝ) := by
  let Δ : ℝ := μ₁ - μ₂
  let q : ℝ := (σ₁ ^ 2 + σ₂ ^ 2) / 2
  let B : ℝ → ℝ := fun z ↦ σ₁ ^ 2 * z ^ 2 + Δ * z
  let κ : ℝ → ℝ := fun z ↦ q * z ^ 2 / B z ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ σ₁ ^ 2 := by
    rcases hlex with hσ | ⟨rfl, _⟩
    · dsimp only [q]; nlinarith
    · dsimp only [q]; ring_nf; rfl
  have hB_bounds : ∀ᶠ z in atTop, σ₁ ^ 2 / 2 * z ^ 2 ≤ B z ∧
      1 < Real.sqrt z ∧ Real.sqrt z < B z / 2 ∧
      q * z ^ 2 / (2 * B z) ≤ 3 / 4 := by
    have hB_ratio : Tendsto (fun z : ℝ ↦ B z / z ^ 2) atTop (𝓝 (σ₁ ^ 2)) := by
      have h : Tendsto (fun z : ℝ ↦ σ₁ ^ 2 + Δ / z) atTop (𝓝 (σ₁ ^ 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hz' : z ≠ 0 := hz.ne'
      dsimp only [B]
      field_simp [hz']
    have hq_ratio : Tendsto (fun z : ℝ ↦ q * z ^ 2 / (2 * B z)) atTop (𝓝 (q / (2 * σ₁ ^ 2))) := by
      have h : Tendsto (fun z : ℝ ↦ q / (2 * (B z / z ^ 2))) atTop (𝓝 (q / (2 * σ₁ ^ 2))) :=
        tendsto_const_nhds.div (hB_ratio.const_mul 2) (by positivity)
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      have hz' : z ≠ 0 := hz.ne'
      field_simp [hz']
    have hsqrt_div : Tendsto (fun z : ℝ ↦ Real.sqrt z / z ^ 2) atTop (𝓝 0) := by
      have ht : Tendsto (fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast z 2, ← Real.rpow_sub hz, Nat.cast_ofNat]
      norm_num
    filter_upwards [hB_ratio.eventually (Ioi_mem_nhds (by linarith [sq_pos_of_pos hσ₁] :
        σ₁ ^ 2 / 2 < σ₁ ^ 2)),
      hq_ratio.eventually (Iio_mem_nhds (by
        have hq12 : q / (2 * σ₁ ^ 2) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        linarith : q / (2 * σ₁ ^ 2) < 3 / 4)),
      hsqrt_div.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < σ₁ ^ 2 / 4)),
      eventually_gt_atTop (1 : ℝ)] with z hB1 hq1 hsq1 hz1
    have hz0 : 0 < z := by linarith
    have hB_lo : σ₁ ^ 2 / 2 * z ^ 2 ≤ B z := (le_div_iff₀ (sq_pos_of_pos hz0)).mp hB1.le
    have hsqrt_gt1 : 1 < Real.sqrt z := (Real.lt_sqrt_of_sq_lt (by nlinarith : 1 ^ 2 < z))
    have hsqrt_lt : Real.sqrt z < B z / 2 := by
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hz0)).mp hsq1
      linarith
    exact ⟨hB_lo, hsqrt_gt1, hsqrt_lt, hq1.le⟩
  let C₁ : ℝ := |a - 1| * |a - 2| * max 1 ((2 : ℝ) ^ (3 - a))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hpow_sub : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      |(1 - y) ^ (a - 1) - (1 - (a - 1) * y)| ≤ C₁ * y ^ 2 :=
    fun y hy0 hy1 ↦ abs_one_sub_rpow_sub_le a hy0 hy1
  obtain ⟨C₂, hC₂, hpow_one⟩ := abs_one_sub_rpow_sub_one_le a
  obtain ⟨C₀, hC₀, hpow_bd⟩ := abs_one_sub_rpow_le a
  have hint_exp1 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b - 1)) (Ioi 0) := by
    simpa [neg_one_mul] using integrableOn_exp_neg_mul_rpow one_pos hb
  have hint_expτ : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ b) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow one_pos (by linarith : 0 < b + 1)
    simpa [neg_one_mul, add_sub_cancel] using h
  have hint_expτ2 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (b + 1)) (Ioi 0) := by
    have h := integrableOn_exp_neg_mul_rpow one_pos (by linarith : 0 < b + 2)
    simpa [neg_one_mul, show b + 2 - 1 = b + 1 by ring] using h
  have hint_half : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow (by norm_num) hb
  let C_B : ℝ := 2 / σ₁ ^ 2
  let C_κ : ℝ := 4 * q / σ₁ ^ 4
  let C_err : ℝ := C_κ ^ 2 * C₀ * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 3)) +
    C_κ * C₂ * C_B * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 2)) +
    C₁ * C_B ^ 2 * (∫ τ in Ioi 0, Real.exp (-τ) * τ ^ (b + 1))
  have hmain_bound : ∀ᶠ z in atTop,
      ‖B z ^ b * (∫ y in Ioc (0 : ℝ) (1 / 2),
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) -
        Real.Gamma b * (1 + κ z * b * (b + 1) - (a - 1) * b / B z)‖ ≤
        C_err * z ^ (-4 : ℝ) +
        C₀ * (∫ τ in Ioi 0, Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) *
          Real.exp (-(1 / 8) * Real.sqrt z) +
        ((∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) +
          C_κ * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
          |a - 1| * C_B * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ b)) *
          Real.exp (-(1 / 2) * Real.sqrt z) := by
    filter_upwards [hB_bounds,
      eventually_gt_atTop (max 1 (max C_κ ((2 * C_B) ^ (2 / 3 : ℝ))))] with z
      ⟨hB_lo, _, hsqrt_lt, hq_le34⟩ hz_big
    have hz1 : 1 < z := lt_of_le_of_lt (le_max_left _ _) hz_big
    have hz0 : 0 < z := by linarith
    have hB_pos : 0 < B z := lt_of_lt_of_le (by positivity) hB_lo
    have hκ_nn : 0 ≤ κ z := by dsimp only [κ]; positivity
    have hBinv_le : (B z)⁻¹ ≤ C_B * z ^ (-2 : ℝ) := by
      have h1 : (B z)⁻¹ ≤ (σ₁ ^ 2 / 2 * z ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hB_lo
      refine h1.trans_eq ?_
      dsimp only [C_B]
      rw [mul_inv, inv_div, Real.rpow_neg hz0.le, ← Real.rpow_natCast z 2, Nat.cast_ofNat,
        Real.rpow_two]
    have hκ_le : κ z ≤ C_κ * z ^ (-2 : ℝ) := by
      have hBsq : (σ₁ ^ 2 / 2 * z ^ 2) ^ 2 ≤ B z ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB_lo 2
      calc κ z = q * z ^ 2 / B z ^ 2 := rfl
        _ ≤ q * z ^ 2 / (σ₁ ^ 2 / 2 * z ^ 2) ^ 2 := by gcongr
        _ = C_κ * z ^ (-2 : ℝ) := by
            dsimp only [C_κ]
            rw [Real.rpow_neg hz0.le, ← Real.rpow_natCast z 2, Nat.cast_ofNat, Real.rpow_two]
            have hz' : z ≠ 0 := hz0.ne'
            have hσ' : σ₁ ≠ 0 := hσ₁.ne'
            field_simp [hz', hσ']
            ring
    have hsub_y : B z ^ b * (∫ y in Ioc (0 : ℝ) (1 / 2),
        Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) =
        ∫ τ in Ioc (0 : ℝ) (B z / 2),
          Real.exp (-τ) * τ ^ (b - 1) *
            (Real.exp (κ z * τ ^ 2) * (1 - τ / B z) ^ (a - 1)) := by
      have h1 := intervalIntegral.integral_comp_mul_left
        (fun τ : ℝ ↦ Real.exp (-B z * τ + q * z ^ 2 * τ ^ 2) *
          (τ ^ (b - 1) * (1 - τ) ^ (a - 1)))
        (a := 0) (b := B z / 2) (inv_ne_zero hB_pos.ne')
      rw [mul_zero] at h1
      have hint1 : (∫ y in Ioc (0 : ℝ) (1 / 2),
          Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) =
          (B z)⁻¹ * ∫ τ in Ioc (0 : ℝ) (B z / 2),
            Real.exp (-B z * ((B z)⁻¹ * τ) + q * z ^ 2 * ((B z)⁻¹ * τ) ^ 2) *
              (((B z)⁻¹ * τ) ^ (b - 1) * (1 - (B z)⁻¹ * τ) ^ (a - 1)) := by
        have hB' : B z ≠ 0 := hB_pos.ne'
        have hhalf : (B z)⁻¹ * (B z / 2) = 1 / 2 := by
          calc (B z)⁻¹ * (B z / 2) = (B z)⁻¹ * B z / 2 := by ring
            _ = 1 / 2 := by rw [inv_mul_cancel₀ hB']
        rw [hhalf] at h1
        calc (∫ y in Ioc (0 : ℝ) (1 / 2),
            Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)))
          = ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
              Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1)) :=
              (intervalIntegral.integral_of_le (by norm_num)).symm
          _ = (B z)⁻¹ * (B z * ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
              Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))) :=
              (inv_mul_cancel_left₀ hB' _).symm
          _ = (B z)⁻¹ * ∫ τ in (0 : ℝ)..(B z / 2),
                Real.exp (-B z * ((B z)⁻¹ * τ) + q * z ^ 2 * ((B z)⁻¹ * τ) ^ 2) *
                  (((B z)⁻¹ * τ) ^ (b - 1) * (1 - (B z)⁻¹ * τ) ^ (a - 1)) := by
              rw [smul_eq_mul, inv_inv] at h1
              rw [h1]
          _ = (B z)⁻¹ * ∫ τ in Ioc (0 : ℝ) (B z / 2),
                Real.exp (-B z * ((B z)⁻¹ * τ) + q * z ^ 2 * ((B z)⁻¹ * τ) ^ 2) *
                  (((B z)⁻¹ * τ) ^ (b - 1) * (1 - (B z)⁻¹ * τ) ^ (a - 1)) := by
              rw [intervalIntegral.integral_of_le (by positivity)]
      rw [hint1, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ0 : 0 ≤ τ := hτ.1.le
      rw [Real.mul_rpow (inv_nonneg.mpr hB_pos.le) hτ0]
      have hBcan : B z ^ b * ((B z)⁻¹ * ((B z)⁻¹ ^ (b - 1))) = 1 := by
        rw [Real.inv_rpow hB_pos.le, ← Real.rpow_neg hB_pos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hB_pos, ← Real.rpow_add hB_pos]
        ring_nf
        rw [Real.rpow_zero]
      have hexp_arg : -B z * ((B z)⁻¹ * τ) + q * z ^ 2 * ((B z)⁻¹ * τ) ^ 2 =
          -τ + κ z * τ ^ 2 := by
        have hB' : B z ≠ 0 := hB_pos.ne'
        dsimp only [κ]
        field_simp [hB']
      have h1m : 1 - (B z)⁻¹ * τ = 1 - τ / B z := by ring
      rw [hexp_arg, h1m, Real.exp_add]
      linear_combination (Real.exp (-τ) * Real.exp (κ z * τ ^ 2) * τ ^ (b - 1) *
        (1 - τ / B z) ^ (a - 1)) * hBcan
    rw [hsub_y]
    let g : ℝ → ℝ := fun τ ↦ Real.exp (κ z * τ ^ 2) * (1 - τ / B z) ^ (a - 1)
    let approx : ℝ → ℝ := fun τ ↦ 1 + κ z * τ ^ 2 - (a - 1) * (τ / B z)
    have hgamma_id : Real.Gamma b * (1 + κ z * b * (b + 1) - (a - 1) * b / B z) =
        ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (b - 1) * approx τ := by
      have hg1 : ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (b - 1) = Real.Gamma b :=
        (Real.Gamma_eq_integral hb).symm
      have hg2 : ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * τ ^ b = b * Real.Gamma b := by
        have h := (Real.Gamma_eq_integral (by linarith : 0 < b + 1)).symm
        rw [Real.Gamma_add_one hb.ne'] at h
        simpa [add_sub_cancel] using h
      have hg3 : ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (b + 1) = b * (b + 1) * Real.Gamma b := by
        have h := (Real.Gamma_eq_integral (by linarith : 0 < b + 2)).symm
        rw [show b + 2 = (b + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
          Real.Gamma_add_one hb.ne'] at h
        have h' : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (b + 1) =
            b * (b + 1) * Real.Gamma b := by
          simpa [show b + 2 - 1 = b + 1 by ring] using h.trans (by ring)
        exact h'
      have hid_fn : ∀ τ ∈ Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (b - 1) * approx τ =
          Real.exp (-τ) * τ ^ (b - 1) + κ z * (Real.exp (-τ) * τ ^ (b + 1)) -
            ((a - 1) / B z) * (Real.exp (-τ) * τ ^ b) := by
        intro τ (hτ : 0 < τ)
        have hτ2 : τ ^ (b - 1) * τ ^ 2 = τ ^ (b + 1) := by
          rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ, Nat.cast_ofNat]; congr 1; ring
        have hτ1 : τ ^ (b - 1) * τ = τ ^ b := by
          conv_lhs => rhs; rw [← Real.rpow_one τ]
          rw [← Real.rpow_add hτ, sub_add_cancel]
        dsimp only [approx]
        linear_combination Real.exp (-τ) * (κ z * hτ2 - ((a - 1) / B z) * hτ1)
      have hsub1 := integral_sub (hint_exp1.add (hint_expτ2.const_mul (κ z)))
        (hint_expτ.const_mul ((a - 1) / B z))
      have hadd1 := integral_add hint_exp1 (hint_expτ2.const_mul (κ z))
      simp only [Pi.add_apply, integral_const_mul] at hsub1 hadd1
      rw [setIntegral_congr_fun measurableSet_Ioi hid_fn, hsub1, hadd1, hg1, hg2, hg3]
      ring
    have hκ_max : κ z * (B z / 2) ≤ 3 / 4 := by
      have hB' : B z ≠ 0 := hB_pos.ne'
      calc κ z * (B z / 2) = q * z ^ 2 / (2 * B z) := by
            dsimp only [κ]; field_simp [hB']
        _ ≤ 3 / 4 := hq_le34
    have hint_g : IntegrableOn (fun τ ↦ Real.exp (-τ) * τ ^ (b - 1) * g τ)
        (Ioc 0 (B z / 2)) := by
      refine ((hint_half.mono_set Ioc_subset_Ioi_self).const_mul C₀).mono' ?_ ?_
      · exact (by fun_prop : Measurable fun τ : ℝ ↦
          Real.exp (-τ) * τ ^ (b - 1) * g τ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ0 : 0 < τ := hτ.1
        have hκτ : κ z * τ ≤ 3 / 4 :=
          (mul_le_mul_of_nonneg_left hτ.2 hκ_nn).trans hκ_max
        have hκτ2 : κ z * τ ^ 2 ≤ 3 / 4 * τ := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hκτ hτ0.le
        have hg_le : |g τ| ≤ Real.exp (3 / 4 * τ) * C₀ := by
          dsimp only [g]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_exp.mpr hκτ2)
            (hpow_bd (τ / B z) (div_nonneg hτ0.le hB_pos.le)
              ((div_le_iff₀ hB_pos).mpr (by linarith [hτ.2])))
            (abs_nonneg _) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (Real.rpow_nonneg hτ0.le _)]
        calc Real.exp (-τ) * τ ^ (b - 1) * |g τ|
          ≤ Real.exp (-τ) * τ ^ (b - 1) * (Real.exp (3 / 4 * τ) * C₀) := by gcongr
          _ = C₀ * (Real.exp (-τ + 3 / 4 * τ) * τ ^ (b - 1)) := by rw [Real.exp_add]; ring
          _ ≤ C₀ * (Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) := by gcongr; linarith [hτ.1]
    have hint_approx : IntegrableOn (fun τ ↦ Real.exp (-τ) * τ ^ (b - 1) * approx τ) (Ioi 0) := by
      refine ((hint_exp1.add (hint_expτ2.const_mul (κ z))).sub
        (hint_expτ.const_mul ((a - 1) / B z))).congr_fun ?_ measurableSet_Ioi
      intro τ (hτ : 0 < τ)
      have hτ2 : τ ^ (b - 1) * τ ^ 2 = τ ^ (b + 1) := by
        rw [← Real.rpow_natCast τ 2, ← Real.rpow_add hτ, Nat.cast_ofNat]; congr 1; ring
      have hτ1 : τ ^ (b - 1) * τ = τ ^ b := by
        conv_lhs => rhs; rw [← Real.rpow_one τ]
        rw [← Real.rpow_add hτ, sub_add_cancel]
      dsimp only [approx]
      simp only [Pi.sub_apply, Pi.add_apply]
      linear_combination -(Real.exp (-τ) * (κ z * hτ2 - ((a - 1) / B z) * hτ1))
    rw [hgamma_id]
    have hsplit_g : (∫ τ in Ioc 0 (B z / 2), Real.exp (-τ) * τ ^ (b - 1) * g τ) =
        (∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * g τ) +
        (∫ τ in Ioc (Real.sqrt z) (B z / 2), Real.exp (-τ) * τ ^ (b - 1) * g τ) := by
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
          (hint_g.mono_set (Ioc_subset_Ioc_right hsqrt_lt.le))
          (hint_g.mono_set (Ioc_subset_Ioc_left (by positivity))),
        Ioc_union_Ioc_eq_Ioc (by positivity) hsqrt_lt.le]
    have hsplit_a : (∫ τ in Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (b - 1) * approx τ) =
        (∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ) +
        (∫ τ in Ioi (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ) := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_approx.mono_set Ioc_subset_Ioi_self)
          (hint_approx.mono_set (Ioi_subset_Ioi (by positivity))),
        Ioc_union_Ioi_eq_Ioi (by positivity)]
    rw [hsplit_g, hsplit_a]
    have hdiff_eq :
        ((∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * g τ) +
          (∫ τ in Ioc (Real.sqrt z) (B z / 2), Real.exp (-τ) * τ ^ (b - 1) * g τ)) -
        ((∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ) +
          (∫ τ in Ioi (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ)) =
        (∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * (g τ - approx τ)) +
        (∫ τ in Ioc (Real.sqrt z) (B z / 2), Real.exp (-τ) * τ ^ (b - 1) * g τ) -
        (∫ τ in Ioi (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ) := by
      have hsub_int : (∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * g τ) -
          (∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * approx τ) =
          ∫ τ in Ioc 0 (Real.sqrt z), Real.exp (-τ) * τ ^ (b - 1) * (g τ - approx τ) := by
        rw [← integral_sub (hint_g.mono_set (Ioc_subset_Ioc_right hsqrt_lt.le))
          (hint_approx.mono_set Ioc_subset_Ioi_self)]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
        ring
      linear_combination hsub_int
    rw [hdiff_eq]
    have hκ_bd : C_κ ≤ z :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hz_big.le
    have hz_rpow : 2 * C_B ≤ z ^ (3 / 2 : ℝ) := by
      have hB_bd : (2 * C_B) ^ (2 / 3 : ℝ) < z :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz_big
      have h1 : ((2 * C_B) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ z ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hB_bd.le (by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h1
    have ht1 := asym_near_term1 hb hz0 hB_pos hκ_nn hBinv_le hκ_le hκ_bd hz_rpow hsqrt_lt.le
      hC₀.le hC₁_nn hC₂.le hpow_bd hpow_one hpow_sub hint_g hint_approx
    have ht2 := asym_near_term2 hb hz0 hB_pos hκ_nn hκ_max hC₀.le hpow_bd hint_g
    have ht3 := asym_near_term3 hb hz1 hB_pos hκ_nn hBinv_le hκ_le hint_approx
    have htri := le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add ht1 ht2)) ht3)
    exact htri
  have hsqrt1_o : (fun z : ℝ ↦ C₀ * (∫ τ in Ioi 0, Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) *
      Real.exp (-(1 / 8) * Real.sqrt z)) =O[atTop] fun z ↦ z ^ (-4 : ℝ) :=
    ((isLittleO_exp_neg_sqrt_atTop (by norm_num : (0 : ℝ) < 1 / 8) (-4)).const_mul_left _).isBigO
  have hsqrt2_o : (fun z : ℝ ↦ ((∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) +
      C_κ * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
      |a - 1| * C_B * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ b)) *
      Real.exp (-(1 / 2) * Real.sqrt z)) =O[atTop] fun z ↦ z ^ (-4 : ℝ) :=
    ((isLittleO_exp_neg_sqrt_atTop (by norm_num : (0 : ℝ) < 1 / 2) (-4)).const_mul_left _).isBigO
  have hmain_o : (fun z : ℝ ↦ C_err * z ^ (-4 : ℝ)) =O[atTop] fun z ↦ z ^ (-4 : ℝ) :=
    (isBigO_refl _ _).const_mul_left C_err
  have hsum_o := (hmain_o.add hsqrt1_o).add hsqrt2_o
  refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans hsum_o
  filter_upwards [hmain_bound, eventually_gt_atTop (0 : ℝ)] with z hbd hz0
  have hint_nn : ∀ c s : ℝ, 0 ≤ ∫ τ in Ioi (0 : ℝ), Real.exp (c * τ) * τ ^ s := fun _ _ ↦
    setIntegral_nonneg measurableSet_Ioi fun _ hτ ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _)
  have hi1 := hint_nn (-1) (b + 3)
  have hi2 := hint_nn (-1) (b + 2)
  have hi3 := hint_nn (-1) (b + 1)
  have hi4 := hint_nn (-(1 / 8)) (b - 1)
  have hi5 := hint_nn (-(1 / 2)) (b - 1)
  have hi6 := hint_nn (-(1 / 2)) (b + 1)
  have hi7 := hint_nn (-(1 / 2)) b
  simp only [neg_one_mul] at hi1 hi2 hi3
  have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
  have hnn : 0 ≤ C_err * z ^ (-4 : ℝ) +
      C₀ * (∫ τ in Ioi 0, Real.exp (-(1 / 8) * τ) * τ ^ (b - 1)) *
        Real.exp (-(1 / 8) * Real.sqrt z) +
      ((∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b - 1)) +
        C_κ * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ (b + 1)) +
        |a - 1| * C_B * (∫ τ in Ioi 0, Real.exp (-(1 / 2) * τ) * τ ^ b)) *
        Real.exp (-(1 / 2) * Real.sqrt z) := by positivity
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbd

/-- **Second-order tail of the MGF in the general two-type model (`lem:mgf2`):** for
`a, b, σ₁, σ₂ > 0` with `(σ₁, μ₁)` exceeding `(σ₂, μ₂)` lexicographically, as `z → +∞`,
`log M(z) = σ₁² z² / 2 + μ₁ z - 2 b log z + C₀ + C₁ / z + C₂ / z² + O(z⁻³)`. -/
theorem isBigO_log_mgf_g2m2Measure {μ₁ μ₂ σ₁ σ₂ a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hlex : σ₂ < σ₁ ∨ (σ₁ = σ₂ ∧ μ₂ < μ₁)) :
    (fun z : ℝ ↦ Real.log (mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z) -
      (σ₁ ^ 2 * z ^ 2 / 2 + μ₁ * z - 2 * b * Real.log z +
        (Real.log (Real.Gamma b / ProbabilityTheory.beta a b) - b * Real.log (σ₁ ^ 2)) +
        (-b * (μ₁ - μ₂) / σ₁ ^ 2) / z +
        (b * (μ₁ - μ₂) ^ 2 / (2 * σ₁ ^ 4) +
          b * (b + 1) * (σ₁ ^ 2 + σ₂ ^ 2) / (2 * σ₁ ^ 4) - (a - 1) * b / σ₁ ^ 2) / z ^ 2)) =O[atTop]
      fun z ↦ z ^ (-3 : ℝ) := by
  let Δ : ℝ := μ₁ - μ₂
  let q : ℝ := (σ₁ ^ 2 + σ₂ ^ 2) / 2
  let T : ℝ → ℝ := fun z ↦ μ₁ * z + σ₁ ^ 2 * z ^ 2 / 2
  let B : ℝ → ℝ := fun z ↦ σ₁ ^ 2 * z ^ 2 + Δ * z
  let κ : ℝ → ℝ := fun z ↦ q * z ^ 2 / B z ^ 2
  let I_near : ℝ → ℝ := fun z ↦ ∫ y in Ioc (0 : ℝ) (1 / 2),
    Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))
  let I_far : ℝ → ℝ := fun z ↦ ∫ y in Ioc (1 / 2 : ℝ) 1,
    Real.exp (-B z * y + q * z ^ 2 * y ^ 2) * (y ^ (b - 1) * (1 - y) ^ (a - 1))
  let u : ℝ → ℝ := fun z ↦ B z ^ b * (I_near z + I_far z) / Real.Gamma b - 1
  have h_rpow4_3 : (fun z : ℝ ↦ z ^ (-4 : ℝ)) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hz0.le _), abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hnear := asym_near_isBigO (a := a) hb hσ₁ hσ₂ hlex
  have hfar := (asym_far_isLittleO ha hb hσ₁ hσ₂ hlex).isBigO
  have hu_base : (fun z ↦ u z - (κ z * b * (b + 1) - (a - 1) * b / B z)) =O[atTop]
      fun z ↦ z ^ (-4 : ℝ) := by
    have hsum : (fun z ↦ (B z ^ b * (I_near z + I_far z)) -
        Real.Gamma b * (1 + κ z * b * (b + 1) - (a - 1) * b / B z)) =O[atTop]
        fun z ↦ z ^ (-4 : ℝ) := by
      have := hnear.add hfar
      refine this.congr_left fun z ↦ ?_
      dsimp only [I_near, I_far]
      ring
    have hdiv := hsum.const_mul_left (Real.Gamma b)⁻¹
    refine hdiv.congr_left fun z ↦ ?_
    have hΓ : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    dsimp only [u]
    field_simp [hΓ]
    ring
  have hB_lo : ∀ᶠ z in atTop, σ₁ ^ 2 / 2 * z ^ 2 ≤ B z := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * |Δ| / σ₁ ^ 2))] with z hz
    have hz0 : 0 < z := lt_of_le_of_lt (le_max_left _ _) hz
    have hzΔ : 2 * |Δ| / σ₁ ^ 2 < z := lt_of_le_of_lt (le_max_right _ _) hz
    have h1 : 2 * |Δ| < σ₁ ^ 2 * z := by
      have := (div_lt_iff₀ (sq_pos_of_pos hσ₁)).mp hzΔ
      linarith
    have h2 : |Δ * z| ≤ σ₁ ^ 2 / 2 * z ^ 2 := by
      rw [abs_mul, abs_of_pos hz0]; nlinarith
    dsimp only [B]
    linarith [neg_abs_le (Δ * z)]
  have hBinv_o : (fun z ↦ (B z)⁻¹ - 1 / (σ₁ ^ 2 * z ^ 2)) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    refine IsBigO.of_bound (2 * |Δ| / σ₁ ^ 4) ?_
    filter_upwards [hB_lo, eventually_gt_atTop (0 : ℝ)] with z hB hz0
    have hB_pos : 0 < B z := lt_of_lt_of_le (by positivity) hB
    have hσ' : σ₁ ≠ 0 := hσ₁.ne'
    have hz' : z ≠ 0 := hz0.ne'
    have hid : (B z)⁻¹ - 1 / (σ₁ ^ 2 * z ^ 2) = -Δ * z / (σ₁ ^ 2 * z ^ 2 * B z) := by
      have hB_fac : B z = z * (z * σ₁ ^ 2 + Δ) := by dsimp only [B]; ring
      have hlin : z * σ₁ ^ 2 + Δ ≠ 0 := right_ne_zero_of_mul (hB_fac ▸ hB_pos.ne')
      rw [hB_fac]
      field_simp [hlin, hσ', hz']
      ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hz0,
      abs_of_pos (mul_pos (mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hz0)) hB_pos),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    calc |Δ| * z / (σ₁ ^ 2 * z ^ 2 * B z)
      ≤ |Δ| * z / (σ₁ ^ 2 * z ^ 2 * (σ₁ ^ 2 / 2 * z ^ 2)) := by gcongr
      _ = (2 * |Δ| / σ₁ ^ 4) * z ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
          field_simp [hσ', hz']
  have hq_pos : 0 < q := by positivity
  have hκ_o : (fun z ↦ κ z - q / (σ₁ ^ 4 * z ^ 2)) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    refine IsBigO.of_bound (q * (8 * |Δ| / σ₁ ^ 6 + 4 * Δ ^ 2 / σ₁ ^ 8)) ?_
    filter_upwards [hB_lo, eventually_ge_atTop (1 : ℝ)] with z hB hz1
    have hz0 : 0 < z := by linarith
    have hB_pos : 0 < B z := lt_of_lt_of_le (by positivity) hB
    have hσ' : σ₁ ≠ 0 := hσ₁.ne'
    have hz' : z ≠ 0 := hz0.ne'
    have hid : κ z - q / (σ₁ ^ 4 * z ^ 2) =
        q * (-(2 * σ₁ ^ 2 * Δ * z ^ 3 + Δ ^ 2 * z ^ 2)) / (σ₁ ^ 4 * z ^ 2 * B z ^ 2) := by
      have hB' : B z ≠ 0 := hB_pos.ne'
      dsimp only [κ]
      rw [div_sub_div _ _ (pow_ne_zero 2 hB')
        (mul_ne_zero (pow_ne_zero 4 hσ') (pow_ne_zero 2 hz'))]
      congr 1
      · dsimp only [B]; ring
      · ring
    rw [hid, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hq_pos, abs_neg,
      abs_of_pos (mul_pos (mul_pos (pow_pos hσ₁ 4) (sq_pos_of_pos hz0)) (sq_pos_of_pos hB_pos)),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    have hnum : |2 * σ₁ ^ 2 * Δ * z ^ 3 + Δ ^ 2 * z ^ 2| ≤
        (2 * σ₁ ^ 2 * |Δ| + Δ ^ 2) * z ^ 3 := by
      have h1 : |2 * σ₁ ^ 2 * Δ * z ^ 3| = 2 * σ₁ ^ 2 * |Δ| * z ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hσ₁),
          abs_of_pos (pow_pos hz0 3)]
      have h2 : |Δ ^ 2 * z ^ 2| ≤ Δ ^ 2 * z ^ 3 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg Δ), abs_of_pos (sq_pos_of_pos hz0)]
        have : z ^ 2 ≤ z ^ 3 := by nlinarith
        gcongr
      calc |2 * σ₁ ^ 2 * Δ * z ^ 3 + Δ ^ 2 * z ^ 2|
        ≤ |2 * σ₁ ^ 2 * Δ * z ^ 3| + |Δ ^ 2 * z ^ 2| := abs_add_le _ _
        _ ≤ 2 * σ₁ ^ 2 * |Δ| * z ^ 3 + Δ ^ 2 * z ^ 3 := add_le_add h1.le h2
        _ = (2 * σ₁ ^ 2 * |Δ| + Δ ^ 2) * z ^ 3 := by ring
    have hden : σ₁ ^ 4 * z ^ 2 * (σ₁ ^ 2 / 2 * z ^ 2) ^ 2 ≤ σ₁ ^ 4 * z ^ 2 * B z ^ 2 := by
      have hBsq : (σ₁ ^ 2 / 2 * z ^ 2) ^ 2 ≤ B z ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB 2
      gcongr
    calc q * |2 * σ₁ ^ 2 * Δ * z ^ 3 + Δ ^ 2 * z ^ 2| / (σ₁ ^ 4 * z ^ 2 * B z ^ 2)
      ≤ q * ((2 * σ₁ ^ 2 * |Δ| + Δ ^ 2) * z ^ 3) /
          (σ₁ ^ 4 * z ^ 2 * (σ₁ ^ 2 / 2 * z ^ 2) ^ 2) := by gcongr
      _ = q * (8 * |Δ| / σ₁ ^ 6 + 4 * Δ ^ 2 / σ₁ ^ 8) * z ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast]
          field_simp [hσ', hz']
          ring
  let K : ℝ := b * (b + 1) * (σ₁ ^ 2 + σ₂ ^ 2) / (2 * σ₁ ^ 4) - (a - 1) * b / σ₁ ^ 2
  have hu_K : (fun z ↦ u z - K / z ^ 2) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    have h1 := hu_base.trans h_rpow4_3
    have h2 := (hκ_o.const_mul_left (b * (b + 1))).sub (hBinv_o.const_mul_left ((a - 1) * b))
    have hsum := h1.add h2
    refine hsum.congr_left fun z ↦ ?_
    dsimp only [K, q]
    ring
  have hu_2 : u =O[atTop] fun z ↦ z ^ (-2 : ℝ) := by
    have hK_o : (fun z : ℝ ↦ K / z ^ 2) =O[atTop] fun z ↦ z ^ (-2 : ℝ) := by
      refine IsBigO.of_bound |K| ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hz), Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hz.le _), Real.rpow_neg hz.le,
        ← Real.rpow_natCast z 2, Nat.cast_ofNat, div_eq_mul_inv]
    have h3_2 : (fun z : ℝ ↦ z ^ (-3 : ℝ)) =O[atTop] fun z ↦ z ^ (-2 : ℝ) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
      have hz0 : 0 < z := by linarith
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hz0.le _), abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
      exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
    simpa using (hu_K.trans h3_2).add hK_o
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    hu_2.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  have hlog_u : (fun z ↦ Real.log (1 + u z) - K / z ^ 2) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
    have hsq : (fun z ↦ u z ^ 2) =O[atTop] fun z ↦ z ^ (-4 : ℝ) := by
      have hm := hu_2.mul hu_2
      refine hm.congr' (Eventually.of_forall fun z ↦ by ring) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← Real.rpow_add hz]
      norm_num
    have hlog1 := ((isBigO_log_one_add_sub hu_tendsto).trans hsq).trans h_rpow4_3
    simpa using hlog1.add hu_K
  let v : ℝ → ℝ := fun z ↦ Δ / (σ₁ ^ 2 * z)
  have hv_1 : v =O[atTop] fun z ↦ z ^ (-1 : ℝ) := by
    refine IsBigO.of_bound (|Δ| / σ₁ ^ 2) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hσ₁), abs_of_pos hz,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hz.le _), Real.rpow_neg hz.le,
      Real.rpow_one, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  have hv_tendsto : Tendsto v atTop (𝓝 0) :=
    hv_1.trans_tendsto (tendsto_rpow_neg_atTop one_pos)
  have hlog_v : (fun z ↦ -b * Real.log (1 + v z) -
      ((-b * Δ / σ₁ ^ 2) / z + (b * Δ ^ 2 / (2 * σ₁ ^ 4)) / z ^ 2)) =O[atTop]
      fun z ↦ z ^ (-3 : ℝ) := by
    have hcube : (fun z ↦ |v z| ^ 3) =O[atTop] fun z ↦ z ^ (-3 : ℝ) := by
      have hm := ((hv_1.abs_left).mul (hv_1.abs_left)).mul (hv_1.abs_left)
      refine hm.congr' (Eventually.of_forall fun z ↦ by ring) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← Real.rpow_add hz, ← Real.rpow_add hz]
      norm_num
    have h1 := ((isBigO_log_one_add_sub_sub hv_tendsto).trans hcube).const_mul_left (-b)
    refine h1.congr_left fun z ↦ ?_
    dsimp only [v]
    have hσ' : σ₁ ≠ 0 := hσ₁.ne'
    field_simp [hσ']
    ring
  have hlog_mgf_eq : ∀ᶠ z in atTop,
      Real.log (mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z) =
        σ₁ ^ 2 * z ^ 2 / 2 + μ₁ * z - 2 * b * Real.log z +
          (Real.log (Real.Gamma b / ProbabilityTheory.beta a b) - b * Real.log (σ₁ ^ 2)) -
          b * Real.log (1 + v z) + Real.log (1 + u z) := by
    filter_upwards [hB_lo,
      hu_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      hv_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_gt_atTop (0 : ℝ)] with z hB hu_ball hv_ball hz0
    have hB_pos : 0 < B z := lt_of_lt_of_le (by positivity) hB
    have hu1 : 0 < 1 + u z := by
      rw [Real.dist_eq, sub_zero, abs_lt] at hu_ball; linarith
    have hv1 : 0 < 1 + v z := by
      rw [Real.dist_eq, sub_zero, abs_lt] at hv_ball; linarith
    have hsplit := mgf_g2m2Measure_eq_split (μ₁ := μ₁) (μ₂ := μ₂) (σ₁ := σ₁) (σ₂ := σ₂) ha hb z
    have hI_eq : I_near z + I_far z = Real.Gamma b * B z ^ (-b) * (1 + u z) := by
      dsimp only [u]
      have hΓ : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
      have hcan : B z ^ (-b) * B z ^ b = 1 := by
        rw [← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero]
      have hid : 1 + (B z ^ b * (I_near z + I_far z) / Real.Gamma b - 1) =
          B z ^ b * (I_near z + I_far z) / Real.Gamma b := by ring
      rw [hid]
      field_simp [hΓ]
      linear_combination (I_near z + I_far z) * hcan.symm
    have hmgf_eq : mgf id (g2m2Measure μ₁ μ₂ σ₁ σ₂ a b) z =
        (Real.Gamma b / ProbabilityTheory.beta a b) * Real.exp (T z) * B z ^ (-b) * (1 + u z) := by
      rw [hsplit]
      change (ProbabilityTheory.beta a b)⁻¹ * Real.exp (T z) * (I_near z + I_far z) = _
      rw [hI_eq]
      ring
    have hB_eq : B z = σ₁ ^ 2 * z ^ 2 * (1 + v z) := by
      dsimp only [B, v]
      have hσ' : σ₁ ≠ 0 := hσ₁.ne'
      field_simp [hσ']
    have hΓβ_pos : 0 < Real.Gamma b / ProbabilityTheory.beta a b :=
      div_pos (Real.Gamma_pos_of_pos hb) (beta_pos ha hb)
    rw [hmgf_eq, Real.log_mul (mul_pos (mul_pos hΓβ_pos (Real.exp_pos _))
        (Real.rpow_pos_of_pos hB_pos _)).ne' hu1.ne',
      Real.log_mul (mul_pos hΓβ_pos (Real.exp_pos _)).ne' (Real.rpow_pos_of_pos hB_pos _).ne',
      Real.log_mul hΓβ_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_rpow hB_pos,
      hB_eq, Real.log_mul (mul_pos (sq_pos_of_pos hσ₁) (sq_pos_of_pos hz0)).ne' hv1.ne',
      Real.log_mul (sq_pos_of_pos hσ₁).ne' (sq_pos_of_pos hz0).ne',
      Real.log_pow z 2, Nat.cast_ofNat]
    dsimp only [T]
    ring
  have hcomb := hlog_v.add hlog_u
  refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hlog_mgf_eq] with z hz
  rw [hz]
  dsimp only [K, Δ]
  ring


end Papers.arxiv_2611_21863

end
