/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.Witnesses

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypothesis-Necessity and Remark Witnesses for `arXiv:2602.06824v3`

Formal hypothesis-necessity counterexamples and remark witnesses supporting
`preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`):
1. `local_L0L1_unbounded_exp_step_counterexample`: `HasLocalL0L1HessianBound` alone does not
   ensure integrability along unbounded Exponential steps, illustrating why `arXiv:2602.06824v3`
   uses global pointwise `(L_0, L_1)` smoothness (`HasPointwiseL0L1HessianBound`) together with
   `q L_1 ρ η ≤ 1 / 2`.
2. `local_L0L1_descent_inequality_counterexample`: even when `f` is bounded below and integrable
   along Exponential steps with `η ≤ 1 / (2 C_s ρ L_1)`, `HasLocalL0L1HessianBound` alone does
   not yield the Appendix C.7 descent inequality.
3. `batched_stein_error_counterexample`: formalizes Appendix C.8 Remark `\label{rem:app:no-batch}`
   (`appendix_body.tex:1581–1594`), showing on `f(x) = x^2 / 2` with exact oracles that the
   RanSOM-E path residual equals `(η - s_{j-1}) d_{j-1}` (with `E[‖e_1‖] = 1 / e` at `η = 1,
   β = 1/2` for every `B ≥ 1`), so no bound vanishing as `B → ∞` can hold.
4. `norm_compatibility_one_sided_counterexample`: one-sided dual-norm compatibility
   `‖u‖_* ≤ κ ‖u‖_2` alone does not yield `‖H d‖_2 ≤ κ ‖H‖_{op} N(d)`, demonstrating the
   necessity of two-sided `HasNormCompatibility`.
5. `init_drift_doubling_counterexample`: witnesses why `min{1, 1/(β T)}` vs `1/(β T)` coupling
   without dominating `C_init_mom / (T β)` requires retaining the extra transient term/prefactor
   in unconstrained RanSOM-E convergence.
6. `ransomb_init_drift_doubling_counterexample`: constrained RanSOM-B analogue showing why
   without dominating `C_init_mom ≤ C_init_gap * β` the initialization drift doubles at `η = 1`,
   justifying the explicit transient prefactor in `\label{thm:app:conv-b}` /
   `\label{thm:betasom_convergence}`.
7. `betaMeasure_one_steinWeight_mean`: verifies Appendix C.3 Remark `\label{rem:app:stein-weight}`
   (`appendix_body.tex:400–402`) that `E[(1 - s) / K] = η` for `s ~ Beta(1, 1 / η - 1)`.
8. `uniform_stein_identity_counterexample`: formalizes Appendix C.3 Remark
   `\label{rem:app:stein-weight}` (`appendix_body.tex:406–411`) via `s ~ Uniform([1, 2])` and a
   smooth monotone spline on `[0, 1]`, showing the necessity of `f_s > 0` a.e. on `{\bar F_s > 0}`.

## Main declarations

- `local_L0L1_unbounded_exp_step_counterexample`
- `local_L0L1_descent_inequality_counterexample`
- `batched_stein_error_counterexample`
- `norm_compatibility_one_sided_counterexample`
- `init_drift_doubling_counterexample`
- `ransomb_init_drift_doubling_counterexample`
- `betaMeasure_one_steinWeight_mean`
- `uniform_stein_identity_counterexample`

## Source correspondence

Supports Section 3.1, Section 4.1, Section 4.4, and Appendix
C.2–C.3, C.7, C.8, and C.10–C.11
of `preprint.tex` and `appendix_body.tex` (`arXiv:2602.06824v3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### 1. Unbounded-step `(L_0, L_1)` smoothness counterexamples -/

section LocalL0L1Counterexamples

private lemma geomOpNorm_smulRight_one_le {C : ℝ} (hC : 0 ≤ C) :
    geomOpNorm (normSeminorm ℝ ℝ) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) C) ≤ C := by
  let H : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) C
  have hH_norm : ‖H‖ ≤ C := by
    rw [ContinuousLinearMap.opNorm_le_iff hC]
    intro v
    simp [H, Real.norm_of_nonneg hC, mul_comm]
  refine csSup_le ⟨0, ⟨0, 0, by simp, by simp, by simp⟩⟩ ?_
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hu' : ‖u‖ ≤ 1 := hu
  have hv' : ‖v‖ ≤ 1 := hv
  calc
    inner ℝ (H u) v ≤ ‖H u‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ (‖H‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v)
    _ ≤ (C * 1) * 1 := mul_le_mul (mul_le_mul hH_norm hu' (norm_nonneg u) hC)
      hv' (norm_nonneg v) (mul_nonneg hC zero_le_one)
    _ = C := by ring

/-- **Hypothesis-Necessity Witness (Unbounded-Step `(L_0, L_1)` Integrability)**:
on `E = ℝ` with `f(x) = exp x`, `fStar = 0`, `N = normSeminorm ℝ ℝ`, `L_0 = 0`, `L_1 = exp 1`,
`ρ = 1`, and `κ = 1`, `f` satisfies `IsWellDefinedObjective f 0`, `0 ≤ L_0`, `0 < L_1`, `0 < ρ`,
`HasNormCompatibility N 1`, and the weaker local condition `HasLocalL0L1HessianBound N L_0 L_1 f`
everywhere on `ℝ`, and `d = 1` solves `IsBallLmo N 1 (-1) 1`, yet for any `η ≥ 1` the expected
post-step objective `∫ s, f (0 + s • 1) ∂(expMeasure (1 / η))` fails to be integrable. This
demonstrates why `arXiv:2602.06824v3` assumes pointwise `(L_0, L_1)` smoothness
(`HasPointwiseL0L1HessianBound`) together with the sharp MGF stepsize
condition `q L_1 ρ η ≤ 1 / 2`. -/
theorem local_L0L1_unbounded_exp_step_counterexample :
    ∃ (f : ℝ → ℝ) (N : Seminorm ℝ ℝ) (L₀ L₁ ρ fStar : ℝ) (x m d : ℝ),
      IsWellDefinedObjective f fStar ∧
      0 ≤ L₀ ∧ 0 < L₁ ∧ 0 < ρ ∧
      HasNormCompatibility N 1 ∧
      HasLocalL0L1HessianBound N L₀ L₁ f ∧
      IsBallLmo N ρ m d ∧
      ∀ η : ℝ, 1 ≤ η →
        ¬ Integrable (fun s : ℝ ↦ f (x + s • d)) (ProbabilityTheory.expMeasure (1 / η)) := by
  refine ⟨Real.exp, normSeminorm ℝ ℝ, 0, Real.exp 1, 1, 0, 0, -1, 1,
    fun z ↦ (Real.exp_pos z).le, le_rfl, Real.exp_pos 1, zero_lt_one,
    hasNormCompatibility_normSeminorm, ?_, ?_, ?_⟩
  · have hgrad_eq : gradient Real.exp = Real.exp := by
      ext z
      have hd : HasGradientAt Real.exp (Real.exp z) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert (Real.hasDerivAt_exp z).hasFDerivAt using 1
        ext; simp
      exact hd.gradient
    refine ⟨le_rfl, (Real.exp_pos 1).le, Real.contDiff_exp, fun x y hxy ↦ ?_⟩
    rw [hgrad_eq, zero_add, dualNorm_normSeminorm, Real.norm_of_nonneg (Real.exp_pos x).le]
    have hxy_abs : |x - y| ≤ 1 := by
      have hNxy : normSeminorm ℝ ℝ (x - y) = |x - y| := rfl
      rw [hNxy] at hxy
      have hL₁_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      nlinarith [abs_nonneg (x - y)]
    have hyx : y - x ≤ 1 := (le_abs_self (y - x)).trans (by rwa [abs_sub_comm])
    have hexp_le : Real.exp y ≤ Real.exp 1 * Real.exp x := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hf : fderiv ℝ Real.exp y =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp y) :=
      (Real.hasDerivAt_exp y).hasFDerivAt.fderiv
    rw [hf]
    exact (geomOpNorm_smulRight_one_le (Real.exp_pos y).le).trans hexp_le
  · refine ⟨by simp, ?_⟩
    rw [dualNorm_normSeminorm]
    simp
  · intro η hη hint
    have hη_pos : 0 < η := zero_lt_one.trans_le hη
    have hr_pos : 0 < 1 / η := one_div_pos.2 hη_pos
    have hfun : (fun s : ℝ ↦ Real.exp (0 + s • (1 : ℝ))) = fun s : ℝ ↦ Real.exp (1 * s) := by
      ext s; simp
    rw [hfun] at hint
    have hmem : (1 : ℝ) ∈ integrableExpSet id (ProbabilityTheory.expMeasure (1 / η)) := hint
    rw [TauCeti.Probability.integrableExpSet_id_expMeasure hr_pos, Set.mem_Iio] at hmem
    have h1 : 1 < 1 / η := hmem
    rw [lt_one_div zero_lt_one hη_pos, div_one] at h1
    linarith

private lemma intervalIntegral_pos_of_zero_on_Icc01 {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ t : ℝ, 0 ≤ φ t) (hφ_zero : ∀ t ∈ Icc (0 : ℝ) 1, φ t = 0)
    {x : ℝ} (hx : 1 < x) (hφ_pos : ∀ t ∈ Ioc (1 : ℝ) x, 0 < φ t) :
    0 < ∫ t in (0 : ℝ)..x, φ t := by
  have hsplit : (∫ t in (0 : ℝ)..x, φ t) =
      (∫ t in (0 : ℝ)..1, φ t) + ∫ t in (1 : ℝ)..x, φ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 0 1) (hφ_cont.intervalIntegrable 1 x)).symm
  have hleft : ∫ t in (0 : ℝ)..1, φ t = 0 := by
    have hcongr : EqOn φ (fun _ ↦ (0 : ℝ)) (uIcc 0 1) := fun t ht ↦
      hφ_zero t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hright : 0 < ∫ t in (1 : ℝ)..x, φ t := by
    rw [intervalIntegral.integral_of_le hx.le, setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ hφ_nn) (hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    have hsub : Ioc (1 : ℝ) x ⊆ Function.support φ ∩ Ioc 1 x :=
      fun t ht ↦ ⟨ne_of_gt (hφ_pos t ht), ht⟩
    have hpos : 0 < volume (Ioc (1 : ℝ) x) := by
      rw [Real.volume_Ioc, ENNReal.ofReal_pos]; linarith
    exact hpos.trans_le (measure_mono hsub)
  linarith

private def bumpHess (y : ℝ) : ℝ :=
  1 + max 0 (min 1 (y - 1))

private lemma continuous_bumpHess : Continuous bumpHess :=
  continuous_const.add
    (continuous_const.max (continuous_const.min (continuous_id.sub continuous_const)))

private lemma one_le_bumpHess (y : ℝ) : 1 ≤ bumpHess y :=
  le_add_of_nonneg_right (le_max_left _ _)

private lemma bumpHess_le_two (y : ℝ) : bumpHess y ≤ 2 := by
  have h : max 0 (min 1 (y - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  linarith [show bumpHess y = 1 + max 0 (min 1 (y - 1)) from rfl]

private lemma bumpHess_eq_one_of_le_one {y : ℝ} (hy : y ≤ 1) : bumpHess y = 1 := by
  have hmin : min 1 (y - 1) ≤ 0 := (min_le_right _ _).trans (sub_nonpos.2 hy)
  simp [bumpHess, max_eq_left hmin]

private lemma one_lt_bumpHess_of_one_lt {y : ℝ} (hy : 1 < y) : 1 < bumpHess y := by
  have hmin : 0 < min 1 (y - 1) := lt_min zero_lt_one (sub_pos.2 hy)
  linarith [(lt_max_of_lt_right hmin : 0 < max 0 (min 1 (y - 1))),
    show bumpHess y = 1 + max 0 (min 1 (y - 1)) from rfl]

private lemma bumpHess_le_of_one_lt {y : ℝ} (hy : 1 < y) : bumpHess y ≤ y := by
  have hmax : max 0 (min 1 (y - 1)) ≤ y - 1 := max_le (sub_nonneg.2 hy.le) (min_le_right _ _)
  linarith [show bumpHess y = 1 + max 0 (min 1 (y - 1)) from rfl]

private def bumpGrad (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..t, bumpHess y

private lemma hasDerivAt_bumpGrad (t : ℝ) : HasDerivAt bumpGrad (bumpHess t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_bumpHess.intervalIntegrable 0 t)
    (continuous_bumpHess.stronglyMeasurableAtFilter volume (𝓝 t))
    continuous_bumpHess.continuousAt

private lemma continuous_bumpGrad : Continuous bumpGrad :=
  Differentiable.continuous fun t ↦ (hasDerivAt_bumpGrad t).differentiableAt

private lemma bumpGrad_eq_self_of_le_one {t : ℝ} (ht : t ≤ 1) : bumpGrad t = t := by
  have hcongr : EqOn bumpHess (fun _ ↦ (1 : ℝ)) (uIcc 0 t) := fun _ hy ↦
    bumpHess_eq_one_of_le_one (hy.2.trans (max_le zero_le_one ht))
  rw [bumpGrad, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_one]

private lemma le_bumpGrad_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ bumpGrad t := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
    (continuous_const.intervalIntegrable 0 t) (continuous_bumpHess.intervalIntegrable 0 t)
    fun y _ ↦ one_le_bumpHess y
  simpa [bumpGrad] using hmono

private lemma lt_bumpGrad_of_one_lt {t : ℝ} (ht : 1 < t) : t < bumpGrad t := by
  have h0 : bumpGrad t - t = ∫ y in (0 : ℝ)..t, (bumpHess y - 1) := by
    rw [bumpGrad, intervalIntegral.integral_sub (continuous_bumpHess.intervalIntegrable 0 t)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hcont : Continuous (fun y : ℝ ↦ bumpHess y - 1) :=
    continuous_bumpHess.sub continuous_const
  have hpos := intervalIntegral_pos_of_zero_on_Icc01 hcont
    (fun y ↦ sub_nonneg.2 (one_le_bumpHess y))
    (fun y hy ↦ by rw [bumpHess_eq_one_of_le_one hy.2, sub_self]) ht
    (fun y hy ↦ sub_pos.2 (one_lt_bumpHess_of_one_lt hy.1))
  linarith

private def bumpObj (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, bumpGrad t

private lemma hasDerivAt_bumpObj (x : ℝ) : HasDerivAt bumpObj (bumpGrad x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_bumpGrad.intervalIntegrable 0 x)
    (continuous_bumpGrad.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_bumpGrad.continuousAt

private lemma continuous_bumpObj : Continuous bumpObj :=
  Differentiable.continuous fun x ↦ (hasDerivAt_bumpObj x).differentiableAt

private lemma gradient_bumpObj : gradient bumpObj = bumpGrad := by
  ext x
  rw [gradient_eq_deriv, (hasDerivAt_bumpObj x).deriv, RCLike.conj_to_real]

private lemma contDiff_two_bumpObj : ContDiff ℝ 2 bumpObj := by
  have hderiv_grad : deriv bumpGrad = bumpHess := by
    ext y; exact (hasDerivAt_bumpGrad y).deriv
  have hgrad_c1 : ContDiff ℝ 1 bumpGrad := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_bumpGrad y).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [hderiv_grad, contDiff_zero]
    exact continuous_bumpHess
  have hderiv_obj : deriv bumpObj = bumpGrad := by
    ext x; exact (hasDerivAt_bumpObj x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_bumpObj x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [hderiv_obj]

private lemma bumpObj_eq_half_sq_of_le_one {x : ℝ} (hx : x ≤ 1) :
    bumpObj x = (1 / 2 : ℝ) * x ^ 2 := by
  have hcongr : EqOn bumpGrad (fun t : ℝ ↦ t) (uIcc 0 x) := fun _ ht ↦
    bumpGrad_eq_self_of_le_one (ht.2.trans (max_le zero_le_one hx))
  rw [bumpObj, intervalIntegral.integral_congr hcongr, integral_id]
  ring

private lemma half_sq_le_bumpObj (x : ℝ) : (1 / 2 : ℝ) * x ^ 2 ≤ bumpObj x := by
  rcases le_or_gt x 1 with hx | hx
  · exact (bumpObj_eq_half_sq_of_le_one hx).ge
  · have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 x :=
      continuous_id.intervalIntegrable 0 x
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ x)
      hid (continuous_bumpGrad.intervalIntegrable 0 x) fun t ht ↦ le_bumpGrad_of_nonneg ht.1
    rw [integral_id] at hmono
    change (x ^ 2 - 0 ^ 2) / 2 ≤ bumpObj x at hmono
    linarith

private lemma bumpObj_le_sq (x : ℝ) : bumpObj x ≤ x ^ 2 := by
  rcases le_or_gt x 1 with hx | hx
  · rw [bumpObj_eq_half_sq_of_le_one hx]
    nlinarith [sq_nonneg x]
  · have hbd : ∀ t ∈ Icc (0 : ℝ) x, bumpGrad t ≤ 2 * t := fun t ht ↦ by
      have hmono' := intervalIntegral.integral_mono_on (μ := volume) ht.1
        (continuous_bumpHess.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)
        fun y _ ↦ bumpHess_le_two y
      simpa [bumpGrad, mul_comm] using hmono'
    have hlin : IntervalIntegrable (fun t : ℝ ↦ 2 * t) volume 0 x :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 x
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ x)
      (continuous_bumpGrad.intervalIntegrable 0 x) hlin hbd
    rw [intervalIntegral.integral_const_mul (μ := volume), integral_id] at hmono
    change bumpObj x ≤ 2 * ((x ^ 2 - 0 ^ 2) / 2) at hmono
    linarith

private lemma half_sq_lt_bumpObj_of_one_lt {x : ℝ} (hx : 1 < x) :
    (1 / 2 : ℝ) * x ^ 2 < bumpObj x := by
  have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 x :=
    continuous_id.intervalIntegrable 0 x
  have h0 : bumpObj x - (1 / 2 : ℝ) * x ^ 2 = ∫ t in (0 : ℝ)..x, (bumpGrad t - t) := by
    rw [bumpObj, intervalIntegral.integral_sub (continuous_bumpGrad.intervalIntegrable 0 x) hid,
      integral_id]
    ring
  have hcont : Continuous (fun t : ℝ ↦ bumpGrad t - t) :=
    continuous_bumpGrad.sub continuous_id
  have hpos := intervalIntegral_pos_of_zero_on_Icc01 hcont
    (fun t ↦ ?_) (fun t ht ↦ by rw [bumpGrad_eq_self_of_le_one ht.2, sub_self]) hx
    (fun t ht ↦ sub_pos.2 (lt_bumpGrad_of_one_lt ht.1))
  · linarith
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [bumpGrad_eq_self_of_le_one ht1, sub_self]
    · exact sub_nonneg.2 (le_bumpGrad_of_nonneg (by linarith))

private lemma hasLocalL0L1_bumpObj :
    HasLocalL0L1HessianBound (normSeminorm ℝ ℝ) 1 1 bumpObj := by
  refine ⟨zero_le_one, zero_le_one, contDiff_two_bumpObj, fun x y hxy ↦ ?_⟩
  have hxy_abs : |x - y| ≤ 1 := by
    change (1 : ℝ) * |x - y| ≤ 1 at hxy
    linarith
  have hfderiv : fderiv ℝ (gradient bumpObj) y =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bumpHess y) := by
    rw [gradient_bumpObj]
    exact (hasDerivAt_bumpGrad y).hasFDerivAt.fderiv
  have hop_le : geomOpNorm (normSeminorm ℝ ℝ) (fderiv ℝ (gradient bumpObj) y) ≤ bumpHess y := by
    rw [hfderiv]
    exact geomOpNorm_smulRight_one_le (zero_le_one.trans (one_le_bumpHess y))
  have hdual : 1 + 1 * dualNorm (normSeminorm ℝ ℝ) (gradient bumpObj x) = 1 + |bumpGrad x| := by
    rw [dualNorm_normSeminorm, gradient_bumpObj, Real.norm_eq_abs, one_mul]
  rw [hdual]
  refine hop_le.trans ?_
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [bumpHess_eq_one_of_le_one hy1]
    linarith [abs_nonneg (bumpGrad x)]
  · have hyx : y - 1 ≤ x := by
      have h1 : y - x ≤ 1 := (le_abs_self (y - x)).trans (abs_sub_comm x y ▸ hxy_abs)
      linarith
    have hxg : x ≤ bumpGrad x := le_bumpGrad_of_nonneg (by linarith)
    exact (bumpHess_le_of_one_lt hy1).trans (by linarith [le_abs_self (bumpGrad x)])

private lemma integrable_bumpObj_exp4 :
    Integrable bumpObj (ProbabilityTheory.expMeasure (1 / (1 / 4 : ℝ))) := by
  refine (TauCeti.Probability.integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 1 / (1 / 4 : ℝ))
    2).mono' continuous_bumpObj.aestronglyMeasurable ?_
  refine ae_of_all _ fun s ↦ ?_
  rw [Real.norm_of_nonneg ((mul_nonneg (by norm_num) (sq_nonneg s)).trans (half_sq_le_bumpObj s))]
  exact bumpObj_le_sq s

/-- **Hypothesis-Necessity Witness (Local vs. Pointwise `(L_0, L_1)` Descent)**:
on `E = ℝ` with the `ContDiff ℝ 2` nonnegative convex quadratic-growth objective `f = bumpObj`
(`f''(y) = 1 + max 0 (min 1 (y - 1))`, `f'(0) = 0`, `f(0) = 0`), `N = normSeminorm ℝ ℝ`, `κ = 1`,
`L_0 = 1`, `L_1 = 1`, `ρ = 1`, `C_s = 2`, `x = 0`, `m = 0`, `d = 1`, and `η = 1 / 4`, `f` satisfies
`IsWellDefinedObjective f 0`, the weaker global local bound `HasLocalL0L1HessianBound N 1 1 f`,
`IsBallLmo N 1 0 1`, `η ≤ 1 / (2 * C_s * ρ * L_1)` (`1/4 ≤ 1/4`, matching `q L_1 ρ η ≤ 1/2` in
`\label{eq:app:stepsize-mgf}` at `q = 2`), and integrability of `s ↦ f (x + s • d)` under
`expMeasure (1 / η)` — yet the descent bound fails strictly because `(1 / 2) s^2 ≤ f(s)`
everywhere and `(1 / 2) s^2 < f(s)` for `s > 1`, showing why Appendix C.7 requires
`HasPointwiseL0L1HessianBound`
rather than `HasLocalL0L1HessianBound`. -/
theorem local_L0L1_descent_inequality_counterexample :
    ∃ (f : ℝ → ℝ) (N : Seminorm ℝ ℝ) (κ L₀ L₁ ρ C_s x m d η : ℝ),
      κ = 1 ∧
      HasNormCompatibility N 1 ∧
      0 < L₀ ∧ 0 < L₁ ∧ 0 < ρ ∧ 0 < η ∧
      C_s = descentConst (∫ s, s ^ 2 ∂(ProbabilityTheory.expMeasure (1 / η))) η ∧
      IsWellDefinedObjective f 0 ∧
      HasLocalL0L1HessianBound N L₀ L₁ f ∧
      IsBallLmo N ρ m d ∧
      η ≤ 1 / (2 * C_s * ρ * L₁) ∧
      Integrable (fun s : ℝ ↦ f (x + s • d)) (ProbabilityTheory.expMeasure (1 / η)) ∧
      -(ρ * η / 2) * dualNorm N (gradient f x) + 2 * ρ * κ * η * ‖m - gradient f x‖ +
          (C_s * ρ ^ 2 * L₀ / 2) * η ^ 2 <
        ∫ s, f (x + s • d) ∂(ProbabilityTheory.expMeasure (1 / η)) - f x := by
  have hrew : (fun s : ℝ ↦ bumpObj ((0 : ℝ) + s • (1 : ℝ))) = bumpObj := by ext s; simp
  refine ⟨bumpObj, normSeminorm ℝ ℝ, 1, 1, 1, 1, 2, 0, 0, 1, 1 / 4,
    rfl, hasNormCompatibility_normSeminorm, one_pos, one_pos, one_pos, by norm_num,
    (expMeasure_descentConst (by norm_num : (0 : ℝ) < 1 / 4)).symm,
    fun z ↦ (mul_nonneg (by norm_num) (sq_nonneg z)).trans (half_sq_le_bumpObj z),
    hasLocalL0L1_bumpObj, ⟨by simp, by rw [dualNorm_normSeminorm]; simp⟩, by norm_num,
    by simpa only [hrew] using integrable_bumpObj_exp4, ?_⟩
  have hfx0 : bumpObj 0 = 0 := by simpa using bumpObj_eq_half_sq_of_le_one zero_le_one
  have hgrad0 : gradient bumpObj 0 = 0 := by
    rw [gradient_bumpObj]
    simpa using bumpGrad_eq_self_of_le_one zero_le_one
  rw [hrew, hfx0, hgrad0, dualNorm_normSeminorm, norm_zero, sub_self, norm_zero]
  have hlhs : -(1 * (1 / 4 : ℝ) / 2) * 0 + 2 * 1 * 1 * (1 / 4) * 0 +
      (2 * 1 ^ 2 * 1 / 2) * (1 / 4) ^ 2 = 1 / 16 := by norm_num
  rw [hlhs, sub_zero]
  have hr4 : (0 : ℝ) < 1 / (1 / 4 : ℝ) := by norm_num
  have hint_sq : Integrable (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
      (ProbabilityTheory.expMeasure (1 / (1 / 4 : ℝ))) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr4 2).const_mul (1 / 2 : ℝ)
  have hsq_val : ∫ s : ℝ, (1 / 2 : ℝ) * s ^ 2 ∂(ProbabilityTheory.expMeasure (1 / (1 / 4 : ℝ))) =
      1 / 16 := by
    rw [integral_const_mul, TauCeti.Probability.integral_sq_expMeasure hr4]
    norm_num
  have hpos_diff : 0 < ∫ s : ℝ, (bumpObj s - (1 / 2 : ℝ) * s ^ 2)
      ∂(ProbabilityTheory.expMeasure (1 / (1 / 4 : ℝ))) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun s ↦ sub_nonneg.2 (half_sq_le_bumpObj s))
      (integrable_bumpObj_exp4.sub hint_sq)]
    have hsub : Ioi (1 : ℝ) ⊆ Function.support (fun s : ℝ ↦ bumpObj s - (1 / 2 : ℝ) * s ^ 2) :=
      fun s hs ↦ ne_of_gt (sub_pos.2 (half_sq_lt_bumpObj_of_one_lt hs))
    have hmeas_pos : (0 : ENNReal) < (ProbabilityTheory.expMeasure (1 / (1 / 4 : ℝ))) (Ioi 1) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure hr4 1,
        ite_eq_left_iff.mpr (fun h ↦ absurd zero_le_one h), ENNReal.ofReal_pos]
      exact Real.exp_pos _
    exact hmeas_pos.trans_le (measure_mono hsub)
  rw [integral_sub integrable_bumpObj_exp4 hint_sq, hsq_val] at hpos_diff
  linarith

end LocalL0L1Counterexamples

/-! ### 2. Batch scaling on Stein discretization error -/

section BatchScalingCounterexample

private def stein1DState : ℕ → (ℕ → ℝ) → ℝ × ℝ
  | 0, _ => (1, 1)
  | t + 1, ω =>
    let prev := stein1DState t ω
    let dt := l2BallLmo 1 prev.2
    let xNext := prev.1 + ω t • dt
    let mNext := (1 - (1 / 2 : ℝ)) • (prev.2 + (1 : ℝ) • dt) + (1 / 2 : ℝ) • xNext
    (xNext, mNext)

private lemma measurable_stein1DState (t : ℕ) :
    Measurable[coordFiltration t] (stein1DState t) := by
  induction t with
  | zero =>
    change Measurable[coordFiltration 0] (fun _ ↦ _)
    exact measurable_const
  | succ k ih =>
    have ih' : Measurable[coordFiltration (k + 1)] (stein1DState k) :=
      ih.mono (coordFiltration.mono (Nat.le_succ k)) le_rfl
    have hxt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (stein1DState k ω).1) :=
      measurable_fst.comp ih'
    have hmt : Measurable[coordFiltration (k + 1)] (fun ω ↦ (stein1DState k ω).2) :=
      measurable_snd.comp ih'
    have hdt : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ l2BallLmo 1 (stein1DState k ω).2) :=
      (measurable_l2BallLmo (E := ℝ) 1).comp hmt
    have hst : Measurable[coordFiltration (k + 1)] (fun ω : ℕ → ℝ ↦ ω k) :=
      coordFiltration_measurable_eval (Nat.lt_succ_self k)
    have hxNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (stein1DState k ω).1 + ω k • l2BallLmo 1 (stein1DState k ω).2) :=
      hxt.add (hst.smul hdt)
    have hmNext : Measurable[coordFiltration (k + 1)]
        (fun ω ↦ (1 - (1 / 2 : ℝ)) •
          ((stein1DState k ω).2 + (1 : ℝ) • l2BallLmo 1 (stein1DState k ω).2) +
          (1 / 2 : ℝ) • ((stein1DState k ω).1 + ω k • l2BallLmo 1 (stein1DState k ω).2)) :=
      ((hmt.add (hdt.const_smul (1 : ℝ))).const_smul (1 - (1 / 2 : ℝ))).add
        (hxNext.const_smul (1 / 2 : ℝ))
    exact hxNext.prodMk hmNext

private def stein1DTraj :
    RanSomeTrajectory (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1))
      coordFiltration (normSeminorm ℝ ℝ) 1 (fun _ ↦ 1) (1 / 2) where
  x t ω := (stein1DState t ω).1
  m t ω := (stein1DState t ω).2
  d t ω := l2BallLmo 1 (stein1DState t ω).2
  s t ω := ω t
  gBar t ω := (stein1DState t ω).1
  hBar t ω := l2BallLmo 1 (stein1DState (t - 1) ω).2
  x_adapted t := (measurable_fst.comp (measurable_stein1DState t)).stronglyMeasurable
  m_adapted t := (measurable_snd.comp (measurable_stein1DState t)).stronglyMeasurable
  d_adapted t :=
    ((measurable_l2BallLmo (E := ℝ) 1).comp
      (measurable_snd.comp (measurable_stein1DState t))).stronglyMeasurable
  s_adapted t := coordFiltration_measurable_eval (Nat.lt_succ_self t)
  gBar_adapted t :=
    (measurable_fst.comp (measurable_stein1DState (t + 1))).stronglyMeasurable
  hBar_adapted t := by
    have hm := (measurable_l2BallLmo (E := ℝ) 1).comp
      (measurable_snd.comp (measurable_stein1DState t))
    exact (hm.mono (coordFiltration.mono (Nat.le_succ t)) le_rfl).stronglyMeasurable
  lmo_spec t ω := isBallLmo_l2BallLmo zero_le_one (stein1DState t ω).2
  step_law t := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    simpa only [div_one] using
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) t).hasLaw
  step_indep t := by
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    exact coordFiltration_indep_eval t
  x_step _ _ := rfl
  m_step _ _ := rfl

private lemma integral_abs_sub_one_expMeasure_one :
    ∫ s : ℝ, |s - 1| ∂(ProbabilityTheory.expMeasure 1) = 2 / Real.exp 1 := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have hint_full : IntegrableOn (fun s : ℝ ↦ (1 * Real.exp (-(1 * s))) • |s - 1|)
      (Ioi 0) volume := by
    have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure 1) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 0
    have h1 : Integrable (fun s : ℝ ↦ s) (ProbabilityTheory.expMeasure 1) := by
      simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
    have hdom : Integrable (fun s : ℝ ↦ s + 1) (ProbabilityTheory.expMeasure 1) := h1.add h0
    have habs_int : Integrable (fun s : ℝ ↦ |s - 1|) (ProbabilityTheory.expMeasure 1) := by
      refine hdom.mono' (continuous_id.sub continuous_const).abs.aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with s hs
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      exact ⟨by linarith, by linarith⟩
    rwa [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one] at habs_int
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Ioc_disjoint_Ioi le_rfl
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi
    (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hleft : ∫ s in Ioc (0 : ℝ) 1, (1 * Real.exp (-(1 * s))) • |s - 1| = 1 / Real.exp 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
        (1 * Real.exp (-(1 * s))) • |s - 1| = Real.exp (-s) * (1 - s) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      rw [one_mul, one_mul, smul_eq_mul, abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t)) (Real.exp (-s) * (1 - s)) s := by
      intro s _
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-s) * (-1)) s :=
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
      have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
      convert hid.mul hexp using 1
      ring
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s) * (1 - s)) :=
      (Real.continuous_exp.comp continuous_neg).mul (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [Real.exp_neg, one_div]
  have hright : ∫ s in Ioi (1 : ℝ), (1 * Real.exp (-(1 * s))) • |s - 1| = 1 / Real.exp 1 := by
    have hcongr : EqOn (fun s : ℝ ↦ (1 * Real.exp (-(1 * s))) • |s - 1|)
        (fun s : ℝ ↦ Real.exp (-1) * ((1 * Real.exp (-(1 * (s - 1)))) • (s - 1))) (Ioi 1) := by
      intro s hs
      have hs1 : 0 < s - 1 := sub_pos.2 hs
      simp only [one_mul, smul_eq_mul, abs_of_pos hs1]
      rw [show -s = -1 + -(s - 1) by ring, Real.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hshift : ∫ s in Ioi (1 : ℝ), (1 * Real.exp (-(1 * (s - 1)))) • (s - 1) =
        ∫ u in Ioi (0 : ℝ), (1 * Real.exp (-(1 * u))) • u := by
      have hind1 : ∫ s, (Ioi (1 : ℝ)).indicator
          (fun t : ℝ ↦ (1 * Real.exp (-(1 * (t - 1)))) • (t - 1)) s =
          ∫ s, (Ioi (0 : ℝ)).indicator
            (fun u : ℝ ↦ (1 * Real.exp (-(1 * u))) • u) (s - 1) := by
        congr 1; ext s
        simp only [Set.indicator, mem_Ioi, sub_pos]
      rw [← integral_indicator measurableSet_Ioi, hind1,
        MeasureTheory.integral_sub_right_eq_self, integral_indicator measurableSet_Ioi]
    rw [hshift, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one,
      TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one, mul_one, Real.exp_neg,
      one_div]
  rw [hleft, hright]
  ring

/-- **Remark Witness (Unbatched Path Residual, Appendix C.8 `\label{rem:app:no-batch}`)**:
formalizes `appendix_body.tex:1581–1594`: on `E = ℝ` with the
deterministic quadratic `f(x) = (1/2) x^2` (`L_0 = 1`, `L_1 = 0`), exact gradient and HVP oracles
(`σ_g = α_g = σ_h = α_h = 0`), `ρ = 1`, `κ = 1`, `η = 1`, `β = 1/2`, and exact initial momentum
`x_0 = m_0 = 1` (`e_0 = 0`), the path residual gives `e_1(ω) = (1/2) (ω_0 - 1)` independently of
the mini-batch size `B`, so `E[‖e_1‖] = 1 / e` for every `B ≥ 1`. Consequently, no bound decaying
as `B^(-(q-1)/q)` (such as the earlier draft bound noted in `\label{rem:app:no-batch}`) can hold,
explaining why the path residual remains unbatched in `arXiv:2602.06824v3`. -/
theorem batched_stein_error_counterexample :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ inferInstance)
      (f : ℝ → ℝ) (N : Seminorm ℝ ℝ)
      (traj : RanSomeTrajectory P ℱ N 1 (fun _ ↦ 1) (1 / 2)),
      IsWellDefinedObjective f 0 ∧
      HasNormCompatibility N 1 ∧
      HasGlobalHessianBound N 1 f ∧
      (∀ ω, traj.m 0 ω - gradient f (traj.x 0 ω) = 0) ∧
      (∀ B : ℕ, 1 ≤ B →
        HasAffineHeavyTailedNoise P ℱ N f 2 2 0 0 0 0 B
          traj.s traj.x traj.d traj.gBar traj.hBar ∧
        ∫ ω, ‖traj.m 1 ω - gradient f (traj.x 1 ω)‖ ∂P = 1 / Real.exp 1) ∧
      (∀ C_δ : ℝ, 0 < C_δ → ∃ B : ℕ, 1 ≤ B ∧
        2 * 1 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * C_δ /
          ((2 : ℝ) ^ (1 / 2 : ℝ) * (B : ℝ) ^ ((2 - 1 : ℝ) / 2)) * 1 <
          ∫ ω, ‖traj.m 1 ω - gradient f (traj.x 1 ω)‖ ∂P) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let P := Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let N := normSeminorm ℝ ℝ
  let traj := stein1DTraj
  have he1_val : ∀ ω, traj.m 1 ω - gradient f (traj.x 1 ω) = (1 / 2 : ℝ) * (ω 0 - 1) := by
    intro ω
    have hd0 : l2BallLmo 1 (1 : ℝ) = -1 := by
      rw [l2BallLmo_of_ne_zero one_ne_zero]; norm_num
    have hx1 : traj.x 1 ω = 1 - ω 0 := by
      change 1 + ω 0 • l2BallLmo 1 (1 : ℝ) = 1 - ω 0
      rw [hd0]
      simp [sub_eq_add_neg]
    have hm1 : traj.m 1 ω = (1 / 2 : ℝ) * (1 - ω 0) := by
      change (1 - (1 / 2 : ℝ)) • ((1 : ℝ) + (1 : ℝ) • l2BallLmo 1 (1 : ℝ)) +
        (1 / 2 : ℝ) • (1 + ω 0 • l2BallLmo 1 (1 : ℝ)) = (1 / 2 : ℝ) * (1 - ω 0)
      rw [hd0]
      simp only [smul_eq_mul]
      ring
    rw [hm1, gradient_half_norm_sq, hx1]
    ring
  have hint_e1 : ∫ ω, ‖traj.m 1 ω - gradient f (traj.x 1 ω)‖ ∂P = 1 / Real.exp 1 := by
    have hfun : (fun ω ↦ ‖traj.m 1 ω - gradient f (traj.x 1 ω)‖) =
        fun ω ↦ (1 / 2 : ℝ) * |ω 0 - 1| := by
      ext ω
      rw [he1_val ω, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hfun, integral_const_mul]
    have hmp : MeasurePreserving (Function.eval 0) P (ProbabilityTheory.expMeasure 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) 0
    have hcomp : ∫ ω, |ω 0 - 1| ∂P = ∫ s : ℝ, |s - 1| ∂(ProbabilityTheory.expMeasure 1) :=
      hmp.hasLaw.integral_comp (continuous_id.sub continuous_const).abs.aestronglyMeasurable
    rw [hcomp, integral_abs_sub_one_expMeasure_one]
    ring
  refine ⟨P, inferInstance, coordFiltration, f, N, traj, ?_, hasNormCompatibility_normSeminorm,
    hasGlobalHessianBound_half_norm_sq, ?_, ?_, ?_⟩
  · intro x; positivity
  · intro ω
    change (1 : ℝ) - gradient f 1 = 0
    rw [gradient_half_norm_sq, sub_self]
  · intro B hB
    refine ⟨zero_residual_affine_noise one_lt_two le_rfl one_lt_two le_rfl hB
      (fun t ω ↦ by
        change (stein1DState (t + 1) ω).1 - gradient f (stein1DState (t + 1) ω).1 = 0
        rw [gradient_half_norm_sq, sub_self])
      (fun t ω ↦ by
        change l2BallLmo 1 (stein1DState t ω).2 -
          fderiv ℝ (gradient f) (stein1DState (t + 1) ω).1
            (l2BallLmo 1 (stein1DState t ω).2) = 0
        rw [fderiv_gradient_half_norm_sq, ContinuousLinearMap.id_apply, sub_self]), hint_e1⟩
  · intro C_δ hCδ
    let K : ℝ := 2 * 1 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * C_δ / (2 : ℝ) ^ (1 / 2 : ℝ) * 1
    have hKpos : 0 < K := by dsimp [K]; positivity
    let B : ℕ := max 1 (Nat.ceil ((K * Real.exp 1) ^ 2) + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hB1)
    have hB_gt : (K * Real.exp 1) ^ 2 < (B : ℝ) := by
      have hceil : (K * Real.exp 1) ^ 2 ≤ Nat.ceil ((K * Real.exp 1) ^ 2) := Nat.le_ceil _
      have hle : ((Nat.ceil ((K * Real.exp 1) ^ 2) + 1 : ℕ) : ℝ) ≤ (B : ℝ) :=
        Nat.cast_le.2 (le_max_right 1 (Nat.ceil ((K * Real.exp 1) ^ 2) + 1))
      push_cast at hle
      linarith
    have hsqrt_gt : K * Real.exp 1 < Real.sqrt (B : ℝ) := by
      have h1 : Real.sqrt ((K * Real.exp 1) ^ 2) < Real.sqrt (B : ℝ) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hB_gt
      rwa [Real.sqrt_sq (mul_nonneg hKpos.le (Real.exp_pos 1).le)] at h1
    refine ⟨B, hB1, ?_⟩
    rw [hint_e1]
    have hrew : 2 * 1 * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * C_δ /
        ((2 : ℝ) ^ (1 / 2 : ℝ) * (B : ℝ) ^ ((2 - 1 : ℝ) / 2)) * 1 =
        K / Real.sqrt (B : ℝ) := by
      dsimp [K]
      rw [show ((2 - 1 : ℝ) / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      ring
    rw [hrew, div_lt_div_iff₀ (Real.sqrt_pos.2 hBpos) (Real.exp_pos 1), one_mul]
    exact hsqrt_gt

end BatchScalingCounterexample

/-! ### 3. Two-sided norm compatibility counterexample -/

section NormCompatibilityCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def l1Seminorm2 : Seminorm ℝ E2 where
  toFun x := |x.ofLp 0| + |x.ofLp 1|
  map_zero' := by simp
  add_le' x y := by
    simp only [PiLp.add_apply]
    linarith [abs_add_le (x.ofLp 0) (y.ofLp 0), abs_add_le (x.ofLp 1) (y.ofLp 1)]
  neg' x := by simp
  smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    ring

private def rankOneAllOnes : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 0 + x.ofLp 1, x.ofLp 0 + x.ofLp 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp <;> ring }

/-- **Hypothesis-Necessity Witness (Two-Sided Norm Compatibility)**:
on `E = EuclideanSpace ℝ (Fin 2)` equipped with the definite `L₁`-norm `N(x) = |x_0| + |x_1|`, the
one-sided dual bound `dualNorm N u ≤ 1 * ‖u‖` holds for all `u ∈ E` (since `‖u‖_∞ ≤ ‖u‖_2`), yet
for the symmetric rank-one linear operator `H(x_0, x_1) = (x_0 + x_1, x_0 + x_1)` and `d = (1, 0)`
we have `N d = 1` and `geomOpNorm N H ≤ 1`, whereas `‖H d‖ = √2 > 1 * geomOpNorm N H * N d`. This
demonstrates why two-sided `HasNormCompatibility N κ` — requiring both `dualNorm N u ≤ κ ‖u‖`
and `N x ≤ κ ‖x‖` (equivalently
`κ⁻¹ ‖u‖ ≤ dualNorm N u ≤ κ ‖u‖`) — is needed to control `‖H d‖_2` via `geomOpNorm N H * N d`. -/
theorem norm_compatibility_one_sided_counterexample :
    ∃ (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (d : EuclideanSpace ℝ (Fin 2)),
      (∀ x : EuclideanSpace ℝ (Fin 2), N x = 0 → x = 0) ∧
      (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), dualNorm N u ≤ 1 * ‖u‖) ∧
      N d = 1 ∧
      geomOpNorm N H ≤ 1 ∧
      1 * geomOpNorm N H * N d < ‖H d‖ := by
  let N := l1Seminorm2
  let H := rankOneAllOnes
  let d : E2 := WithLp.toLp 2 ![1, 0]
  have hN_def : ∀ x : E2, N x = 0 → x = 0 := by
    intro x hx
    change |x.ofLp 0| + |x.ofLp 1| = 0 at hx
    have hx0 : x.ofLp 0 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)])
    have hx1 : x.ofLp 1 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)])
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  have hH_symm : (H : E2 →ₗ[ℝ] E2).IsSymmetric := by
    intro u v
    have hHu0 : (H u).ofLp 0 = u.ofLp 0 + u.ofLp 1 := rfl
    have hHu1 : (H u).ofLp 1 = u.ofLp 0 + u.ofLp 1 := rfl
    have hHv0 : (H v).ofLp 0 = v.ofLp 0 + v.ofLp 1 := rfl
    have hHv1 : (H v).ofLp 1 = v.ofLp 0 + v.ofLp 1 := rfl
    change inner ℝ (H u) v = inner ℝ u (H v)
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hHu0, hHu1, hHv0, hHv1]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hNd : N d = 1 := by
    change |(WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 0| +
      |(WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)).ofLp 1| = 1; simp
  have hop : geomOpNorm N H ≤ 1 := by
    refine csSup_le ⟨0, ⟨0, 0, by simp, by simp, by simp⟩⟩ ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    have hu_sum : |u.ofLp 0 + u.ofLp 1| ≤ 1 := (abs_add_le (u.ofLp 0) (u.ofLp 1)).trans hu
    have hH0 : (H u).ofLp 0 = u.ofLp 0 + u.ofLp 1 := rfl
    have hH1 : (H u).ofLp 1 = u.ofLp 0 + u.ofLp 1 := rfl
    rw [PiLp.inner_apply, Fin.sum_univ_two, hH0, hH1]
    have hb (t : ℝ) : inner ℝ (u.ofLp 0 + u.ofLp 1) t ≤ |t| :=
      (le_abs_self _).trans <| by
        rw [RCLike.inner_apply, conj_trivial, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg t) hu_sum
    exact (add_le_add (hb (v.ofLp 0)) (hb (v.ofLp 1))).trans hv
  refine ⟨N, H, d, hN_def, hH_symm, ?_, hNd, hop, ?_⟩
  · intro u
    refine dualNorm_le_of_forall fun x hx ↦ ?_
    have hcoord (i : Fin 2) : |u.ofLp i| ≤ ‖u‖ := by
      have hsq : |u.ofLp i| ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs]
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg |u.ofLp 1|)
        · exact le_add_of_nonneg_left (sq_nonneg |u.ofLp 0|)
      nlinarith [abs_nonneg (u.ofLp i), norm_nonneg u]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hb (i : Fin 2) : inner ℝ (u.ofLp i) (x.ofLp i) ≤ |x.ofLp i| * ‖u‖ :=
      (le_abs_self _).trans <| by
        rw [RCLike.inner_apply, conj_trivial, abs_mul]
        exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
    calc
      inner ℝ (u.ofLp 0) (x.ofLp 0) + inner ℝ (u.ofLp 1) (x.ofLp 1) ≤
          (|x.ofLp 0| + |x.ofLp 1|) * ‖u‖ := by linarith [hb 0, hb 1]
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg u)
  · have hHd : ‖H d‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (H d).ofLp 0 = 1 := by change (1 : ℝ) + 0 = 1; ring
      have h1 : (H d).ofLp 1 = 1 := by change (1 : ℝ) + 0 = 1; ring
      rw [h0, h1]; norm_num
    rw [hNd, hHd]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith

end NormCompatibilityCounterexample

/-! ### 4. Initialization drift doubling counterexamples -/

section InitDriftCounterexample

/-- **Hypothesis-Necessity Witness (Initialization Drift Coupling for RanSOM-E)**:
when `C_init_mom / (T * β) = C_init_gap / (T * η)` and `η = η_bar` dominates (`p = q = 2`,
`T = 1`, `C_init_gap = C_init_mom = c₁ = c₂ = C_smooth = C_cond = β_init = 1`,
`η_bar = 1 / 100`, `G_avg = 200`), the sum `C_init_gap / (T * η) + C_init_mom / (T * β)` equals
`200`, strictly exceeding the `(2, 2, 2, 1, 1)` prefactor bound and its three-term `(2, 2, 1)`
truncation (`≤ 109`). This witnesses why coupling `min{1, 1/(β T)}` vs `1/(β T)` without dominating
`C_init_mom / (T β)` requires retaining the extra transient term/prefactor (cf.
`ransome_convergence_general` and Appendix C.10 `\label{thm:app:conv-e}`). -/
theorem init_drift_doubling_counterexample :
    ∃ (p q C_init_gap C_init_mom c₁ c₂ C_smooth C_cond η_bar β_init : ℝ) (T : ℕ),
      1 ≤ T ∧ 1 < p ∧ 1 < q ∧ 0 < C_init_gap ∧ 0 < C_init_mom ∧ 0 < c₁ ∧ 0 < c₂ ∧
      0 < C_smooth ∧ 0 < C_cond ∧ 0 < η_bar ∧ 0 < β_init ∧
      let A := (p - 1) / p
      let K := 1 / q
      let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
      let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
      let η₂ := (C_init_gap * C_cond ^ A / (c₁ * (T : ℝ))) ^ (1 / (1 + A))
      let η₃ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
      let η := min η₁ (min η₂ (min η₃ (min η_bar (C_cond * β_init))))
      let β := max ((c₂ * η / c₁) ^ (1 / (A + K))) (η / C_cond)
      ∃ G_avg : ℝ,
        G_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * β) +
          c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η ∧
        C_init_mom / ((T : ℝ) * β) ≤ C_init_gap / ((T : ℝ) * η) ∧
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
            (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
          2 * (C_init_gap * c₁ ^ (1 / A) * C_cond⁻¹) ^ (A / (1 + A)) *
            (T : ℝ) ^ (-((p - 1) / (2 * p - 1))) +
          2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
          (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) +
          (C_init_gap / (β_init * C_cond)) * (T : ℝ) ^ (-1 : ℝ) < G_avg ∧
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
            (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
          2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
          (C_init_gap / η_bar) * (T : ℝ) ^ (-1 : ℝ) < G_avg := by
  refine ⟨2, 2, 1, 1, 1, 1, 1, 1, 1 / 100, 1, 1, le_rfl, one_lt_two, one_lt_two,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, by norm_num, one_pos, ?_⟩
  dsimp only
  have h12_ge : (1 / 100 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
    (show (1 / 100 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) by norm_num).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num))
  have hrpow_bd : (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  refine ⟨200, ?_, ?_, ?_, ?_⟩
  · norm_num
    rw [min_eq_right h12_ge]
    have hnn : (0 : ℝ) ≤
        (1 / 100 : ℝ) ^ (1 / 2 : ℝ) + 1 / 100 * (1 / 100 : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / 100 := by
      positivity
    linarith
  · norm_num
  · norm_num; linarith
  · norm_num; linarith

/-- **Hypothesis-Necessity Witness (Initialization Drift Coupling for RanSOM-B)**:
when `C_init_mom = C_init_gap * β` and `η = 1` dominates (`p = q = 2`, `T = 1`,
`C_init_gap = C_init_mom = 16`, `c₁ = c₂ = C_smooth = 1`, `Gap_avg = 33`), the sum
`C_init_gap / (T * η) + C_init_mom / (T * η * β)` equals `32` (`Gap_avg ≤ 35`), strictly
exceeding the `(2, 2, 1)` prefactor bound `32`. This witnesses why coupling `min{1, 1/(β T)}` vs
`1/(β T)` without dominating `C_init_mom ≤ C_init_gap * β` requires the extra transient
term/prefactor (cf. `ransomb_convergence_general`, Appendix C.11 `\label{thm:app:conv-b}`, and
`\label{thm:betasom_convergence}`). -/
theorem ransomb_init_drift_doubling_counterexample :
    ∃ (p q C_init_gap C_init_mom c₁ c₂ C_smooth : ℝ) (T : ℕ),
      1 ≤ T ∧ 1 < p ∧ 1 < q ∧ 0 < C_init_gap ∧ 0 < C_init_mom ∧ 0 < c₁ ∧ 0 < c₂ ∧
      0 < C_smooth ∧
      let A := (p - 1) / p
      let K := 1 / q
      let C_mom := (c₁ ^ K * c₂ ^ A) ^ (1 / (A + K))
      let η₁ := (C_init_gap / (2 * C_mom * (T : ℝ))) ^ ((A + K) / (2 * A + K))
      let η₂ := Real.sqrt (C_init_gap / (C_smooth * (T : ℝ)))
      let η := min η₁ (min η₂ 1)
      let β := (c₂ * η / c₁) ^ (1 / (A + K))
      ∃ Gap_avg : ℝ,
        Gap_avg ≤ C_init_gap / ((T : ℝ) * η) + C_init_mom / ((T : ℝ) * η * β) +
          c₁ * β ^ A + c₂ * η * β ^ (-K) + C_smooth * η ∧
        C_init_mom ≤ C_init_gap * β ∧
        2 * C_init_gap * (C_init_gap / (2 * C_mom)) ^ (-(A + K) / (2 * A + K)) *
            (T : ℝ) ^ (-(q * (p - 1) / (2 * q * (p - 1) + p))) +
          2 * Real.sqrt (C_init_gap * C_smooth) * (T : ℝ) ^ (-(1 / 2 : ℝ)) +
          C_init_gap / (T : ℝ) < Gap_avg := by
  refine ⟨2, 2, 16, 16, 1, 1, 1, 1, le_rfl, one_lt_two, one_lt_two,
    by norm_num, by norm_num, one_pos, one_pos, one_pos, ?_⟩
  dsimp only
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨33, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num; rw [hsqrt16]; norm_num

end InitDriftCounterexample

/-! ### 5. Unified Stein weight and support-density necessity -/

section SteinWeightRemarks

/-- **Remark Witness (Beta Stein-Weight Mean, Appendix C.3 `\label{rem:app:stein-weight}`)**:
for `0 < η < 1` and `K = 1 / η - 1`, the RanSOM-B Stein weight `w(s) = (1 - s) / K` under
`s ~ Beta(1, K)` satisfies `E[w(s)] = η` (`appendix_body.tex:400–402`), matching the mean step size
(and deterministic RanSOM-E weight) `η`. -/
theorem betaMeasure_one_steinWeight_mean {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    let K := 1 / η - 1
    ∫ s, (1 - s) / K ∂(ProbabilityTheory.betaMeasure 1 K) = η := by
  intro K
  have hK : 0 < K := sub_pos.2 (one_lt_one_div hη0 hη1)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 K) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hK
  have hs_int : Integrable (fun s : ℝ ↦ s) (ProbabilityTheory.betaMeasure 1 K) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one hK 1
  have hrew : (fun s : ℝ ↦ (1 - s) / K) = fun s : ℝ ↦ (1 - s) * K⁻¹ := by
    ext s; rw [div_eq_mul_inv]
  rw [hrew, integral_mul_const, integral_sub (integrable_const 1) hs_int, integral_const,
    probReal_univ, one_smul, betaMeasure_one_first_moment hη0 hη1, ← div_eq_mul_inv,
    div_eq_iff hK.ne']
  dsimp [K]
  field_simp [hη0.ne']

private def hermiteSpline (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private def hermiteSplineDeriv (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then 6 * t * (1 - t) else 0

private lemma hermiteSpline_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    hermiteSpline s = 0 := by
  simp [hermiteSpline, hs]

private lemma hermiteSpline_eq_poly_of_mem_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    hermiteSpline s = 3 * s ^ 2 - 2 * s ^ 3 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0_lt
  · simp [hermiteSpline]
  · simp [hermiteSpline, not_le.2 hs0_lt, hs1]

private lemma hermiteSpline_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    hermiteSpline s = 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs1_lt
  · norm_num [hermiteSpline]
  · simp [hermiteSpline, not_le.2 (zero_lt_one.trans hs1_lt), not_le.2 hs1_lt]

private lemma hermiteSplineDeriv_eq_clamped (t : ℝ) :
    hermiteSplineDeriv t = 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) := by
  dsimp [hermiteSplineDeriv]
  split_ifs with h
  · rw [min_eq_right h.2, max_eq_right h.1]
  · rcases lt_or_ge t 0 with ht0 | ht0
    · rw [min_eq_right (ht0.le.trans zero_le_one), max_eq_left ht0.le]
      ring
    · have ht1 : 1 < t := lt_of_not_ge fun h1 ↦ h ⟨ht0, h1⟩
      rw [min_eq_left ht1.le, max_eq_right zero_le_one]
      ring

private lemma continuous_hermiteSplineDeriv : Continuous hermiteSplineDeriv := by
  have hclamp : Continuous (fun t : ℝ ↦ max 0 (min 1 t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have heq : hermiteSplineDeriv =
      fun t : ℝ ↦ 6 * max 0 (min 1 t) * (1 - max 0 (min 1 t)) :=
    funext hermiteSplineDeriv_eq_clamped
  rw [heq]
  exact (continuous_const.mul hclamp).mul (continuous_const.sub hclamp)

private lemma hasDerivAt_cubicHermitePoly (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t := by
  have h1 := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
  convert h1 using 1
  ring

private lemma hasDerivAt_hermiteSpline (t : ℝ) :
    HasDerivAt hermiteSpline (hermiteSplineDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hd : hermiteSplineDeriv t = 0 := by simp [hermiteSplineDeriv, not_le.2 ht0]
    rw [hd]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.mono (Iio_mem_nhds ht0) fun s hs ↦
      hermiteSpline_eq_zero_of_nonpos (le_of_lt hs)
  · have hd : hermiteSplineDeriv 0 = 0 := by simp [hermiteSplineDeriv]
    rw [hd]
    have hleft : HasDerivWithinAt hermiteSpline 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hs ↦ hermiteSpline_eq_zero_of_nonpos hs)
        (hermiteSpline_eq_zero_of_nonpos le_rfl)
    have hpoly : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Ici 0) 0 := by
      simpa using (hasDerivAt_cubicHermitePoly 0).hasDerivWithinAt
    have hnhds : Ici (0 : ℝ) ∩ Iio 1 ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds zero_lt_one)
    have hright : HasDerivWithinAt hermiteSpline 0 (Ici 0) 0 :=
      hpoly.congr_of_eventuallyEq
        (Filter.Eventually.mono hnhds fun s hs ↦ hermiteSpline_eq_poly_of_mem_Icc hs.1 hs.2.le)
        (hermiteSpline_eq_poly_of_mem_Icc le_rfl zero_le_one)
    exact hasDerivWithinAt_univ.1 ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸ hleft.union hright)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hd : hermiteSplineDeriv t = 6 * t * (1 - t) := by
        simp [hermiteSplineDeriv, ht0.le, ht1.le]
      rw [hd]
      refine (hasDerivAt_cubicHermitePoly t).congr_of_eventuallyEq ?_
      exact Filter.Eventually.mono (Ioo_mem_nhds ht0 ht1) fun s hs ↦
        hermiteSpline_eq_poly_of_mem_Icc hs.1.le hs.2.le
    · have hd : hermiteSplineDeriv 1 = 0 := by simp [hermiteSplineDeriv]
      rw [hd]
      have hpoly : HasDerivWithinAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) 0 (Iic 1) 1 := by
        simpa using (hasDerivAt_cubicHermitePoly 1).hasDerivWithinAt
      have hnhds : Iic (1 : ℝ) ∩ Ioi 0 ∈ 𝓝[Iic (1 : ℝ)] 1 :=
        inter_mem_nhdsWithin (Iic 1) (Ioi_mem_nhds zero_lt_one)
      have hleft : HasDerivWithinAt hermiteSpline 0 (Iic 1) 1 :=
        hpoly.congr_of_eventuallyEq
          (Filter.Eventually.mono hnhds fun s hs ↦ hermiteSpline_eq_poly_of_mem_Icc hs.2.le hs.1)
          (hermiteSpline_eq_poly_of_mem_Icc zero_le_one le_rfl)
      have hright : HasDerivWithinAt hermiteSpline 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr
          (fun _ hs ↦ hermiteSpline_eq_one_of_one_le hs)
          (hermiteSpline_eq_one_of_one_le le_rfl)
      exact hasDerivWithinAt_univ.1 ((Set.Iic_union_Ici (a := (1 : ℝ))) ▸ hleft.union hright)
    · have hd : hermiteSplineDeriv t = 0 := by simp [hermiteSplineDeriv, not_le.2 ht1]
      rw [hd]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      exact Filter.Eventually.mono (Ioi_mem_nhds ht1) fun s hs ↦
        hermiteSpline_eq_one_of_one_le (le_of_lt hs)

/-- **Remark Witness (Uniform `[1, 2]` Counterexample to Unweighted Stein Identity,
Appendix C.3 `\label{rem:app:stein-weight}`)**:
formalizes `appendix_body.tex:406–411`: for `s ~ Uniform([1, 2])` (`μ = volume.restrict (Icc 1 2)`)
and the `C¹` monotone cubic Hermite spline `g` increasing from `0` to `1` on `[0, 1]` and constant
`1` on `[1, ∞)`, we have `E[g(s) - g(0)] = 1` whereas `E[w(s) g'(s)] = 0` for every weight
function `w : ℝ → ℝ` (because `g' = 0` on `[1, 2]`), demonstrating why the Stein identity requires
`f_s > 0` a.e. on `{\bar F_s > 0}`. -/
theorem uniform_stein_identity_counterexample :
    let μ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1
    let g' : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t ≤ 1 then 6 * t * (1 - t) else 0
    IsProbabilityMeasure μ ∧
      ContDiff ℝ 1 g ∧
      (∀ t : ℝ, HasDerivAt g (g' t) t) ∧
      Continuous g' ∧
      Monotone g ∧
      ∫ s, (g s - g 0) ∂μ = 1 ∧
      ∀ w : ℝ → ℝ, ∫ s, w s * g' s ∂μ = 0 := by
  intro μ g g'
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]; norm_num⟩
  have hc1 : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1 hermiteSpline
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_hermiteSpline t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv hermiteSpline = hermiteSplineDeriv from
      funext fun t ↦ (hasDerivAt_hermiteSpline t).deriv, contDiff_zero]
    exact continuous_hermiteSplineDeriv
  have hmono : Monotone g := by
    change Monotone hermiteSpline
    refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_hermiteSpline t).differentiableAt)
      fun t ↦ ?_
    rw [(hasDerivAt_hermiteSpline t).deriv]
    dsimp [hermiteSplineDeriv]
    split_ifs with ht
    · nlinarith [ht.1, ht.2]
    · exact le_rfl
  have hlhs : ∫ s, (g s - g 0) ∂μ = 1 := by
    have hg0 : g 0 = 0 := hermiteSpline_eq_zero_of_nonpos le_rfl
    have hae : (fun s : ℝ ↦ g s - g 0) =ᵐ[μ] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [hg0, sub_zero]
      exact hermiteSpline_eq_one_of_one_le hs.1
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hrhs : ∀ w : ℝ → ℝ, ∫ s, w s * g' s ∂μ = 0 := by
    intro w
    have hae : (fun s : ℝ ↦ w s * g' s) =ᵐ[μ] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hg' : g' s = 0 := by
        dsimp [g']
        split_ifs with h
        · have hs1 : s = 1 := le_antisymm h.2 hs.1
          rw [hs1]; ring
        · rfl
      rw [hg', mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  exact ⟨hprob, hc1, hasDerivAt_hermiteSpline, continuous_hermiteSplineDeriv, hmono, hlhs, hrhs⟩

end SteinWeightRemarks

end Papers.arxiv_2602_06824
