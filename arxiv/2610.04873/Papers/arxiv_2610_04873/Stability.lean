module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip J. Elias, Qiyu Sun, Nader Motee,
   "From Hamilton-Jacobi-Bellman to Riccati via Carleman: The Scalar Case", arXiv:2610.04873
   (v1), https://arxiv.org/abs/2610.04873. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import Papers.arxiv_2610_04873.ClosedForm

import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Value Function Positivity, Closed-Loop Stability, HJB Verification, and Cauchy Estimates

This module completes the formalization of Section 2 of Philip J. Elias, Qiyu Sun, and Nader Motee,
*From Hamilton--Jacobi--Bellman to Riccati via Carleman: The Scalar Case* (`arXiv:2610.04873v1`,
`2026-10-04`):

1. Differentiability and strict positive definiteness of `V(x) = ∫_0^x V_x(s) ds`.
2. Linearization of the closed-loop dynamics at `0`, strict Lyapunov decrease of `x(t)^2`, and
   exponential asymptotic stability under `u^*`.
3. Finite-horizon HJB identity, closed-loop Lyapunov dissipation, and infinite-horizon verification
   of optimality `V(x_0) = inf_u J(x_0, u)`.
4. Cauchy estimates for the Maclaurin coefficients `v_k` of `V_x` on `(-ρ, ρ)`.

## Main declarations

* `Papers.«arxiv-2610.04873».hasDerivAt_hjbValueFun`,
  `Papers.«arxiv-2610.04873».hasDerivWithinAt_hjbValueFun_Icc`,
  `Papers.«arxiv-2610.04873».mul_hjbValueDeriv_pos_of_q_pos`,
  `Papers.«arxiv-2610.04873».hjbValueFun_pos`: differentiability and positivity of `hjbValueFun`.
* `Papers.«arxiv-2610.04873».hasDerivAt_closedLoopRhs_zero`,
  `Papers.«arxiv-2610.04873».closedLoop_sq_strictAnti`,
  `Papers.«arxiv-2610.04873».closedLoop_abs_exp_decay`,
  `Papers.«arxiv-2610.04873».closedLoop_tendsto_zero`: closed-loop exponential stability.
* `Papers.«arxiv-2610.04873».hasDerivWithinAt_hjbValueFun_closedLoop`,
  `Papers.«arxiv-2610.04873».hjb_finiteHorizon_identity`,
  `Papers.«arxiv-2610.04873».costFunctional_hjbOptimalControl_eq`,
  `Papers.«arxiv-2610.04873».hjb_verification_opt`: HJB verification and optimality.
* `Papers.«arxiv-2610.04873».cauchy_bound_of_hasFPowerSeriesOnBall`,
  `Papers.«arxiv-2610.04873».exists_cauchy_bound_hjbCoeff`: Cauchy bounds for `hjbCoeff`.

## Source correspondence

* `root.tex`, Section 2 (`\label{sec:problem}`):
  value function `V(x) = inf_u J(x, u)` and lines 300–319 (`\eqref{Vx.expansion}`–`\eqref{vk.def}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval NNReal

namespace Papers.arxiv_2610_04873

section ValueFunction

/-- On any open interval `Ioo a b` containing `0` where `f, g, q` are continuous and `g ≠ 0`
(with `f, g, q` analytic at `0`), `hjbValueFun f g q r` has derivative `hjbValueDeriv f g q r`. -/
theorem hasDerivAt_hjbValueFun {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {a b x : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b)
    (hf_c : ContinuousOn f (Ioo a b)) (hg_c : ContinuousOn g (Ioo a b))
    (hq_c : ContinuousOn q (Ioo a b)) (hg_ne : ∀ y ∈ Ioo a b, g y ≠ 0) (hx : x ∈ Ioo a b) :
    HasDerivAt (hjbValueFun f g q r) (hjbValueDeriv f g q r x) x := by
  have hcont : ContinuousOn (hjbValueDeriv f g q r) (Ioo a b) :=
    continuousOn_hjbValueDeriv r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c hg_ne
  have hsub : uIcc 0 x ⊆ Ioo a b := by
    intro y hy
    rcases mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h0.1.trans_le h1, h2.trans_lt hx.2⟩
    · exact ⟨hx.1.trans_le h1, h2.trans_lt h0.2⟩
  have hint : IntervalIntegrable (hjbValueDeriv f g q r) volume 0 x :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (hjbValueDeriv f g q r) (𝓝 x) :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hca : ContinuousAt (hjbValueDeriv f g q r) x :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds hx)
  have hfun : (fun u ↦ ∫ s in (0 : ℝ)..u, hjbValueDeriv f g q r s) = hjbValueFun f g q r :=
    funext fun y ↦ (hjbValueFun_def f g q r y).symm
  simpa only [hfun] using intervalIntegral.integral_hasDerivAt_right hint hmeas hca

/-- On any compact interval `Icc a b` containing `0` where `f, g, q` are continuous and `g ≠ 0`
(with `f, g, q` analytic at `0`), `hjbValueFun f g q r` has derivative within `Icc a b` equal to
`hjbValueDeriv f g q r`. -/
theorem hasDerivWithinAt_hjbValueFun_Icc {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {a b x : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (hjbValueFun f g q r) (hjbValueDeriv f g q r x) (Icc a b) x := by
  have hcont : ContinuousOn (hjbValueDeriv f g q r) (Icc a b) :=
    continuousOn_hjbValueDeriv r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c hg_ne
  have hfun : (fun u ↦ ∫ s in (0 : ℝ)..u, hjbValueDeriv f g q r s) = hjbValueFun f g q r :=
    funext fun y ↦ (hjbValueFun_def f g q r y).symm
  rcases eq_or_lt_of_le (ha.trans hb) with hab_eq | hab
  · have hxa : x = a := le_antisymm (hx.2.trans_eq hab_eq.symm) hx.1
    subst hxa
    have hIcc : Icc x x = {x} := Icc_self x
    rw [← hab_eq, hIcc, hasDerivWithinAt_iff_isLittleO]
    simp
  · have hint : IntervalIntegrable (hjbValueDeriv f g q r) volume 0 x :=
      (hcont.mono (uIcc_subset_Icc ⟨ha, hb⟩ hx)).intervalIntegrable
    have hmeas_oo : AEStronglyMeasurable (hjbValueDeriv f g q r) (volume.restrict (Ioo a b)) :=
      (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rcases hx.1.eq_or_lt with hax_eq | hax
    · have hmeas : StronglyMeasurableAtFilter (hjbValueDeriv f g q r) (𝓝[>] x) :=
        ⟨Ioo a b, by rw [← hax_eq]; exact Ioo_mem_nhdsGT hab, hmeas_oo⟩
      have hca : ContinuousWithinAt (hjbValueDeriv f g q r) (Ioi x) x :=
        (hcont x hx).mono_left (nhdsWithin_le_iff.2
          (by rw [← hax_eq]; exact mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self))
      have hd : HasDerivWithinAt (hjbValueFun f g q r) (hjbValueDeriv f g q r x) (Ici x) x := by
        simpa only [hfun] using intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hca
      exact hd.mono (by rw [← hax_eq]; exact Icc_subset_Ici_self)
    · rcases hx.2.eq_or_lt with hxb_eq | hxb
      · have hmeas_oc :
            AEStronglyMeasurable (hjbValueDeriv f g q r) (volume.restrict (Ioc a b)) :=
          (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        have hmeas : StronglyMeasurableAtFilter (hjbValueDeriv f g q r) (𝓝[≤] x) :=
          ⟨Ioc a b, by rw [hxb_eq]; exact Ioc_mem_nhdsLE hab, hmeas_oc⟩
        have hca : ContinuousWithinAt (hjbValueDeriv f g q r) (Iic x) x :=
          (hcont x hx).mono_left (nhdsWithin_le_iff.2
            (by rw [hxb_eq]; exact mem_of_superset (Ioc_mem_nhdsLE hab) Ioc_subset_Icc_self))
        have hd : HasDerivWithinAt (hjbValueFun f g q r) (hjbValueDeriv f g q r x) (Iic x) x := by
          simpa only [hfun] using intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hca
        exact hd.mono (by rw [hxb_eq]; exact Icc_subset_Iic_self)
      · have hmeas : StronglyMeasurableAtFilter (hjbValueDeriv f g q r) (𝓝 x) :=
          (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hax, hxb⟩
        have hca : ContinuousAt (hjbValueDeriv f g q r) x :=
          (hcont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ⟨hax, hxb⟩)
        have hd : HasDerivAt (hjbValueFun f g q r) (hjbValueDeriv f g q r x) x := by
          simpa only [hfun] using intervalIntegral.integral_hasDerivAt_right hint hmeas hca
        exact hd.hasDerivWithinAt

/-- Continuity of `hjbValueFun f g q r` on `Icc a b` (`a ≤ 0 ≤ b`) where `f, g, q` are continuous
and `g ≠ 0`. -/
theorem continuousOn_hjbValueFun {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0) :
    ContinuousOn (hjbValueFun f g q r) (Icc a b) := fun _ hx ↦
  (hasDerivWithinAt_hjbValueFun_Icc r hf0 hq0 hq1 hf_an hg_an hq_an ha hb
    hf_c hg_c hq_c hg_ne hx).continuousWithinAt

/-- Strict positivity `0 < x * hjbValueDeriv f g q r x` wherever `0 < q x`, `g x ≠ 0`, `0 < r`. -/
theorem mul_hjbValueDeriv_pos_of_q_pos {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {x : ℝ} (hqx : 0 < q x) (hgx : g x ≠ 0) :
    0 < x * hjbValueDeriv f g q r x := by
  have hx0 : x ≠ 0 := fun hx ↦ by subst hx; linarith
  have hmul : x ^ 2 * carlemanL f g q r x = f x ^ 2 + r⁻¹ * q x * g x ^ 2 :=
    sq_mul_carlemanL r hf0 hq0 hq1 hf hg hq x
  have hL_nn : 0 ≤ carlemanL f g q r x := by
    have h1 : 0 ≤ x ^ 2 * carlemanL f g q r x := by rw [hmul]; positivity
    exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_ne_zero hx0)
  have hsq : f x ^ 2 < (x * Real.sqrt (carlemanL f g q r x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hL_nn, hmul]
    have hpos : 0 < r⁻¹ * q x * g x ^ 2 :=
      mul_pos (mul_pos (inv_pos.2 hr) hqx) (sq_pos_of_ne_zero hgx)
    linarith
  have habs : |f x| < |x * Real.sqrt (carlemanL f g q r x)| := sq_lt_sq.1 hsq
  have hLsqrt : 0 ≤ Real.sqrt (carlemanL f g q r x) := Real.sqrt_nonneg _
  have hmul_pos : 0 < x * f x + x ^ 2 * Real.sqrt (carlemanL f g q r x) := by
    have h1 : |x * f x| < x ^ 2 * Real.sqrt (carlemanL f g q r x) := by
      rw [abs_mul]
      calc |x| * |f x| < |x| * |x * Real.sqrt (carlemanL f g q r x)| :=
            mul_lt_mul_of_pos_left habs (abs_pos.2 hx0)
        _ = |x| * (|x| * Real.sqrt (carlemanL f g q r x)) := by
            rw [abs_mul, abs_of_nonneg hLsqrt]
        _ = x ^ 2 * Real.sqrt (carlemanL f g q r x) := by
            rw [← mul_assoc, ← abs_mul, ← sq, abs_sq]
    linarith [neg_abs_le (x * f x)]
  rw [hjbValueDeriv_def]
  have hfrac :
      x * (2 * r * (f x + x * Real.sqrt (carlemanL f g q r x)) / g x ^ 2) =
        2 * r * (x * f x + x ^ 2 * Real.sqrt (carlemanL f g q r x)) / g x ^ 2 := by ring
  rw [hfrac]
  exact div_pos (mul_pos (by linarith) hmul_pos) (sq_pos_of_ne_zero hgx)

private lemma eventually_pos_q_nhdsNE {q : ℝ → ℝ}
    (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hq2 : 0 < taylorCoeff q 2) (hq_an : AnalyticAt ℝ q 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < q s := by
  let q₂ : ℝ → ℝ := dslope (dslope q 0) 0
  have hq₂_an : AnalyticAt ℝ q₂ 0 := (hq_an.dslope 0).dslope 0
  have hq₂_0 : q₂ 0 = taylorCoeff q 2 := by
    change dslope (dslope q 0) 0 0 = taylorCoeff q 2
    rw [← taylorCoeff_zero (dslope (dslope q 0) 0), taylorCoeff_dslope, taylorCoeff_dslope]
  have hq₂_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < q₂ s :=
    hq₂_an.continuousAt.eventually (by rw [hq₂_0]; exact Ioi_mem_nhds hq2)
  have hsq : ∀ s : ℝ, q s = s ^ 2 * q₂ s := fun s ↦ by
    have h1 : s * dslope q 0 s = q s := by
      simpa [sub_zero, hq0, smul_eq_mul] using sub_smul_dslope q 0 s
    have h2 : s * q₂ s = dslope q 0 s := by
      simpa [q₂, sub_zero, dslope_same, hq1, smul_eq_mul] using sub_smul_dslope (dslope q 0) 0 s
    calc q s = s * dslope q 0 s := h1.symm
      _ = s * (s * q₂ s) := by rw [h2]
      _ = s ^ 2 * q₂ s := by ring
  filter_upwards [hq₂_pos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
  rw [hsq s]
  exact mul_pos (sq_pos_of_ne_zero hs0) hs

/-- **Positive definiteness of the value function**: under `r > 0`, `q_2 > 0`, `q ≥ 0`, and `g ≠ 0`
on `Icc a b` (`a ≤ 0 ≤ b`), `hjbValueFun f g q r x > 0` for all `x ∈ Icc a b` with `x ≠ 0`. -/
theorem hjbValueFun_pos {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hq2 : 0 < taylorCoeff q 2)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {a b x : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0) (hx : x ∈ Icc a b) (hx0 : x ≠ 0) :
    0 < hjbValueFun f g q r x := by
  have hcont : ContinuousOn (hjbValueDeriv f g q r) (Icc a b) :=
    continuousOn_hjbValueDeriv r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c hg_ne
  have hq_nhds := eventually_pos_q_nhdsNE hq0 hq1 hq2 hq_an
  rw [hjbValueFun_def]
  rcases hx0.lt_or_gt with hx_neg | hx_pos
  · have hsub : Icc x 0 ⊆ Icc a b := Icc_subset_Icc hx.1 hb
    have hlt_le_ne : (𝓝[<] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h
    obtain ⟨c, hqc, hc_mem⟩ :=
      ((hq_nhds.filter_mono hlt_le_ne).and (Ioo_mem_nhdsLT hx_neg)).exists
    have hc_ab : c ∈ Icc a b := hsub ⟨hc_mem.1.le, hc_mem.2.le⟩
    have hc_mul : 0 < c * hjbValueDeriv f g q r c :=
      mul_hjbValueDeriv_pos_of_q_pos hr hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt hqc (hg_ne c hc_ab)
    have hc_neg : hjbValueDeriv f g q r c < 0 := by nlinarith [hc_mem.2]
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos hx_neg (hcont.mono hsub).neg (fun s hs ↦ ?_)
      ⟨c, ⟨hc_mem.1.le, hc_mem.2.le⟩, neg_pos.2 hc_neg⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hs_neg
    · simp [hjbValueDeriv_at_zero r hf0]
    · have hs_ab : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2⟩
      have hs_mul : 0 ≤ s * hjbValueDeriv f g q r s :=
        mul_hjbValueDeriv_nonneg hr hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
          hq_an.differentiableAt (hq_nn s hs_ab)
      have hs_le : hjbValueDeriv f g q r s ≤ 0 := by nlinarith
      exact neg_nonneg.2 hs_le
  · have hsub : Icc 0 x ⊆ Icc a b := Icc_subset_Icc ha hx.2
    have hgt_le_ne : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h
    obtain ⟨c, hqc, hc_mem⟩ :=
      ((hq_nhds.filter_mono hgt_le_ne).and (Ioo_mem_nhdsGT hx_pos)).exists
    have hc_ab : c ∈ Icc a b := hsub ⟨hc_mem.1.le, hc_mem.2.le⟩
    have hc_mul : 0 < c * hjbValueDeriv f g q r c :=
      mul_hjbValueDeriv_pos_of_q_pos hr hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt hqc (hg_ne c hc_ab)
    have hc_pos : 0 < hjbValueDeriv f g q r c := by nlinarith [hc_mem.1]
    refine intervalIntegral.integral_pos hx_pos (hcont.mono hsub) (fun s hs ↦ ?_)
      ⟨c, ⟨hc_mem.1.le, hc_mem.2.le⟩, hc_pos⟩
    have hs_ab : s ∈ Icc a b := hsub ⟨hs.1.le, hs.2⟩
    have hs_mul : 0 ≤ s * hjbValueDeriv f g q r s :=
      mul_hjbValueDeriv_nonneg hr hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt (hq_nn s hs_ab)
    nlinarith [hs.1]

end ValueFunction

section ClosedLoopStability

/-- Derivative of `-x * √(l(x))` at `0` equals `-√Δ`. -/
theorem hasDerivAt_neg_mul_sqrt_carlemanL_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    HasDerivAt (fun x ↦ -x * Real.sqrt (carlemanL f g q r x))
      (-Real.sqrt (hamDelta f g q r)) 0 := by
  have hLcont : ContinuousAt (fun x ↦ Real.sqrt (carlemanL f g q r x)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (analyticAt_carlemanL r hf hg hq).continuousAt
  have hLneg : ContinuousAt (fun x ↦ -Real.sqrt (carlemanL f g q r x)) 0 := hLcont.neg
  rw [hasDerivAt_iff_tendsto_slope, ← carlemanL_zero r hf0 hq0 hq1 hf hg hq]
  refine (hLneg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ∈ ({0} : Set ℝ)ᶜ)
  rw [slope_def_field]
  simp only [neg_zero, zero_mul, sub_zero]
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (mem_compl_singleton_iff.1 hx)]

/-- The optimal closed-loop right-hand side `f(x) + g(x) u^*(x)` has linearization `-√Δ` at
the origin. -/
theorem hasDerivAt_closedLoopRhs_zero {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0) (hg0 : g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    HasDerivAt (fun x ↦ f x + g x * hjbOptimalControl f g q r x)
      (-Real.sqrt (hamDelta f g q r)) 0 := by
  have hbase := hasDerivAt_neg_mul_sqrt_carlemanL_zero r hf0 hq0 hq1 hf hg hq
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually_ne hg0] with x hgx
  exact closedLoop_hjbOptimalControl_eq r hgx

/-- Along any optimal closed-loop trajectory staying in a region `S` where `g ≠ 0`, `t ↦ x(t)^2`
is monotone nonincreasing. -/
theorem closedLoop_sq_antitoneOn {f g q : ℝ → ℝ} {r : ℝ}
    {I S : Set ℝ} (hI : Convex ℝ I) {x : ℝ → ℝ} (hx_c : ContinuousOn x I)
    (hx_S : ∀ t ∈ I, x t ∈ S) (hg_ne : ∀ y ∈ S, g y ≠ 0)
    (hx_ode : ∀ t ∈ interior I,
      HasDerivWithinAt x (f (x t) + g (x t) * hjbOptimalControl f g q r (x t))
        (interior I) t) :
    AntitoneOn (fun t ↦ x t ^ 2) I := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hI (hx_c.pow 2)
    (f' := fun t ↦ -2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t)))
    (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · have hmem : x t ∈ S := hx_S t (interior_subset ht)
    have hsq := (hx_ode t ht).pow 2
    rw [closedLoop_hjbOptimalControl_eq r (hg_ne (x t) hmem)] at hsq
    exact hsq.congr_deriv (by ring)
  · have hnonneg : 0 ≤ 2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t)) := by positivity
    linarith

/-- Along any nonzero segment of an optimal closed-loop trajectory in a region `S` where `q ≥ 0`,
`g ≠ 0`, and detectability holds, `t ↦ x(t)^2` (hence `|x(t)|`) is strictly decreasing. -/
theorem closedLoop_sq_strictAnti {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (hq : DifferentiableAt ℝ q 0)
    {I S : Set ℝ} (hI : Convex ℝ I) {x : ℝ → ℝ} (hx_c : ContinuousOn x I)
    (hx_S : ∀ t ∈ I, x t ∈ S) (hx_ne : ∀ t ∈ interior I, x t ≠ 0)
    (hq_nn : ∀ y ∈ S, 0 ≤ q y) (hg_ne : ∀ y ∈ S, g y ≠ 0)
    (hdet : ∀ y ∈ S, f y = 0 → q y = 0 → y = 0)
    (hx_ode : ∀ t ∈ interior I,
      HasDerivWithinAt x (f (x t) + g (x t) * hjbOptimalControl f g q r (x t))
        (interior I) t) :
    StrictAntiOn (fun t ↦ x t ^ 2) I ∧ StrictAntiOn (fun t ↦ |x t|) I := by
  have hsq : StrictAntiOn (fun t ↦ x t ^ 2) I := by
    refine strictAntiOn_of_hasDerivWithinAt_neg hI (hx_c.pow 2)
      (f' := fun t ↦ -2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t)))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hmem : x t ∈ S := hx_S t (interior_subset ht)
      have hderiv := (hx_ode t ht).pow 2
      rw [closedLoop_hjbOptimalControl_eq r (hg_ne (x t) hmem)] at hderiv
      exact hderiv.congr_deriv (by ring)
    · have hmem : x t ∈ S := hx_S t (interior_subset ht)
      have hLpos : 0 < carlemanL f g q r (x t) :=
        carlemanL_pos_of_ne_zero hr hf0 hq0 hq1 hf hg hq (hx_ne t ht)
          (hq_nn (x t) hmem) (hg_ne (x t) hmem) (hdet (x t) hmem)
      have hpos : 0 < 2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t)) :=
        mul_pos (mul_pos two_pos (sq_pos_of_ne_zero (hx_ne t ht))) (Real.sqrt_pos.2 hLpos)
      linarith
  refine ⟨hsq, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  have hlt2 : x t₂ ^ 2 < x t₁ ^ 2 := hsq ht₁ ht₂ hlt
  rw [← sq_abs (x t₂), ← sq_abs (x t₁)] at hlt2
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hlt2

private lemma exists_pos_min_carlemanL_Icc {f g q : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0) (hdet : ∀ y ∈ Icc a b, f y = 0 → q y = 0 → y = 0) :
    ∃ Lmin : ℝ, 0 < Lmin ∧ ∀ y ∈ Icc a b, Lmin ≤ carlemanL f g q r y := by
  have hLcont : ContinuousOn (carlemanL f g q r) (Icc a b) :=
    continuousOn_carlemanL r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, ha, hb⟩ hLcont
  have hy₀_pos : 0 < carlemanL f g q r y₀ := by
    rcases eq_or_ne y₀ 0 with rfl | hy₀0
    · rw [carlemanL_zero r hf0 hq0 hq1 hf_an hg_an hq_an]
      exact hamDelta_pos hr hq2 hg0
    · exact carlemanL_pos_of_ne_zero hr hf0 hq0 hq1 hf_an.differentiableAt hg_an.differentiableAt
        hq_an.differentiableAt hy₀0 (hq_nn y₀ hy₀) (hg_ne y₀ hy₀) (hdet y₀ hy₀)
  exact ⟨carlemanL f g q r y₀, hy₀_pos, fun y hy ↦ hy₀_min hy⟩

/-- **Exponential asymptotic stability on a compact interval around `0`**: if an optimal closed-loop
trajectory stays in `[a, b]` (`a ≤ 0 ≤ b`) where `q ≥ 0`, `g ≠ 0`, and detectability holds, then
`|x(t)| ≤ |x(0)| exp(-μ t)` for some `μ > 0`, and hence `x(t) → 0` as `t → ∞`. -/
theorem closedLoop_abs_exp_decay {f g q : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0) (hdet : ∀ y ∈ Icc a b, f y = 0 → q y = 0 → y = 0)
    {x : ℝ → ℝ} (hx_c : ContinuousOn x (Ici 0)) (hx_ab : ∀ t ≥ 0, x t ∈ Icc a b)
    (hx_ode : ∀ t ≥ 0,
      HasDerivWithinAt x (f (x t) + g (x t) * hjbOptimalControl f g q r (x t)) (Ici t) t) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ t ≥ 0, |x t| ≤ |x 0| * Real.exp (-μ * t)) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨Lmin, hLpos, hLmin⟩ := exists_pos_min_carlemanL_Icc hr hf0 hq0 hq1 hq2 hg0
    hf_an hg_an hq_an ha hb hf_c hg_c hq_c hq_nn hg_ne hdet
  let μ : ℝ := Real.sqrt Lmin
  have hμ : 0 < μ := Real.sqrt_pos.2 hLpos
  have hV_c : ContinuousOn (fun t ↦ x t ^ 2) (Ici 0) := hx_c.pow 2
  have hV_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x s ^ 2)
        (-2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t))) (Ici t) t := by
    intro t ht
    have hd := (hx_ode t ht).pow 2
    rw [closedLoop_hjbOptimalControl_eq r (hg_ne (x t) (hx_ab t ht))] at hd
    exact hd.congr_deriv (by ring)
  have hV_le : ∀ t ∈ Ici (0 : ℝ),
      -2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t)) ≤ -(2 * μ) * (x t ^ 2) := by
    intro t ht
    have hsq_rt : μ ≤ Real.sqrt (carlemanL f g q r (x t)) :=
      Real.sqrt_le_sqrt (hLmin (x t) (hx_ab t ht))
    nlinarith [sq_nonneg (x t)]
  have hbound : ∀ t ≥ 0, |x t| ≤ |x 0| * Real.exp (-μ * t) := by
    intro t ht
    have hV_exp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_c hV_d hV_le ht
    rw [sub_zero] at hV_exp
    have hsq_rhs : (|x 0| * Real.exp (-μ * t)) ^ 2 = x 0 ^ 2 * Real.exp (-(2 * μ) * t) := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
      congr 2; ring
    have hsq_le : |x t| ^ 2 ≤ (|x 0| * Real.exp (-μ * t)) ^ 2 := by
      rw [sq_abs, hsq_rhs]
      exact hV_exp
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  refine ⟨μ, hμ, hbound, ?_⟩
  have hlim : Tendsto (fun t ↦ |x 0| * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ)
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hexp.const_mul |x 0|
  exact (tendsto_zero_iff_abs_tendsto_zero x).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t ↦ abs_nonneg (x t))
      (eventually_ge_atTop (0 : ℝ) |>.mono hbound))

/-- **Local asymptotic stability and positive invariance on `[-R, R]`**: starting from any
`|x(0)| ≤ R` inside a neighborhood `[-R, R]` where `q ≥ 0`, `g ≠ 0`, and detectability holds,
the optimal closed-loop trajectory remains in `[-R, R]` for all `t ≥ 0` and decays exponentially
to `0`. -/
theorem closedLoop_ball_exp_decay {f g q : ℝ → ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (hf_c : ContinuousOn f (Icc (-R) R)) (hg_c : ContinuousOn g (Icc (-R) R))
    (hq_c : ContinuousOn q (Icc (-R) R)) (hq_nn : ∀ y ∈ Icc (-R) R, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc (-R) R, g y ≠ 0) (hdet : ∀ y ∈ Icc (-R) R, f y = 0 → q y = 0 → y = 0)
    {x : ℝ → ℝ} (hx_c : ContinuousOn x (Ici 0)) (hx0 : |x 0| ≤ R)
    (hx_ode : ∀ t ≥ 0, |x t| ≤ R →
      HasDerivWithinAt x (f (x t) + g (x t) * hjbOptimalControl f g q r (x t)) (Ici t) t) :
    ∃ μ : ℝ, 0 < μ ∧ (∀ t ≥ 0, |x t| ≤ R) ∧
      (∀ t ≥ 0, |x t| ≤ |x 0| * Real.exp (-μ * t)) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨Lmin, hLpos, hLmin⟩ := exists_pos_min_carlemanL_Icc hr hf0 hq0 hq1 hq2 hg0
    hf_an hg_an hq_an (neg_nonpos.2 hR.le) hR.le hf_c hg_c hq_c hq_nn hg_ne hdet
  let μ : ℝ := Real.sqrt Lmin
  have hμ : 0 < μ := Real.sqrt_pos.2 hLpos
  have hB : 0 < R ^ 2 := sq_pos_of_pos hR
  have hV0 : x 0 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (x 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) hx0
  have hV_c : ContinuousOn (fun t ↦ x t ^ 2) (Ici 0) := hx_c.pow 2
  have hV_d : ∀ t ≥ 0, |x t| ≤ R →
      HasDerivWithinAt (fun s ↦ x s ^ 2)
        (-2 * x t ^ 2 * Real.sqrt (carlemanL f g q r (x t))) (Ici t) t := by
    intro t ht hxt
    have hx_mem : x t ∈ Icc (-R) R := abs_le.1 hxt
    have hd := (hx_ode t ht hxt).pow 2
    rw [closedLoop_hjbOptimalControl_eq r (hg_ne (x t) hx_mem)] at hd
    exact hd.congr_deriv (by ring)
  have hinv : ∀ t ≥ 0, |x t| ≤ R := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ R < |x t|}
    have hSne : S.Nonempty := hnot
    have hSbd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ : ℝ := sInf S
    have ht₀0 : 0 ≤ t₀ := le_csInf hSne fun _ ht ↦ ht.1
    have hx_le_Ico : ∀ t ∈ Ico 0 t₀, |x t| ≤ R := by
      intro t ht
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (csInf_le hSbd ⟨ht.1, hgt⟩) ht.2
    have hx_le_t₀ : |x t₀| ≤ R := by
      rcases ht₀0.eq_or_lt with ht₀_eq | ht₀_pos
      · rw [← ht₀_eq]
        exact hx0
      · have hcont_abs : ContinuousWithinAt (fun t ↦ |x t|) (Ici 0) t₀ := (hx_c t₀ ht₀0).abs
        have hle_lt : 𝓝[<] t₀ ≤ 𝓝[Ici 0] t₀ :=
          nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT ht₀_pos) fun _ hy ↦ hy.1.le)
        have hlim : Tendsto (fun t ↦ |x t|) (𝓝[<] t₀) (𝓝 |x t₀|) :=
          hcont_abs.tendsto.mono_left hle_lt
        have hev : ∀ᶠ t in 𝓝[<] t₀, |x t| ≤ R :=
          Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_pos) fun t ht ↦
            hx_le_Ico t ⟨ht.1.le, ht.2⟩
        exact le_of_tendsto hlim hev
    have hclose : ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ), |x t| ≤ R := by
      rcases lt_or_eq_of_le hx_le_t₀ with hlt | heq
      · have hcont_abs : ContinuousWithinAt (fun t ↦ |x t|) (Ici t₀) t₀ :=
          (hx_c t₀ ht₀0).mono (Ici_subset_Ici.2 ht₀0) |>.abs
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
          (hcont_abs.tendsto (Iio_mem_nhds hlt))
        refine ⟨δ, hδ, fun t ht ↦ (hball ⟨?_, ht.1⟩).le⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2]
      · have hVd₀ := hV_d t₀ ht₀0 hx_le_t₀
        have hL_ge : μ ≤ Real.sqrt (carlemanL f g q r (x t₀)) :=
          Real.sqrt_le_sqrt (hLmin (x t₀) (abs_le.1 hx_le_t₀))
        have hV'neg : -2 * x t₀ ^ 2 * Real.sqrt (carlemanL f g q r (x t₀)) < 0 := by
          have hxsq : x t₀ ^ 2 = R ^ 2 := by rw [← sq_abs, heq]
          nlinarith [sq_pos_of_pos hR]
        have hsl : Tendsto (slope (fun s ↦ x s ^ 2) t₀) (𝓝[>] t₀)
            (𝓝 (-2 * x t₀ ^ 2 * Real.sqrt (carlemanL f g q r (x t₀)))) := by
          have h0 := hasDerivWithinAt_iff_tendsto_slope.1 hVd₀
          exact h0.mono_left (nhdsWithin_mono t₀ fun y (hy : t₀ < y) ↦ ⟨hy.le, hy.ne'⟩)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hsl (Iio_mem_nhds hV'neg))
        refine ⟨δ, hδ, fun t ht ↦ ?_⟩
        rcases ht.1.eq_or_lt with hteq | hlt
        · rw [← hteq]
          exact hx_le_t₀
        · have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.2 hlt)]
            linarith [ht.2]
          have hslope : slope (fun s ↦ x s ^ 2) t₀ t < 0 := hball ⟨hdist, hlt⟩
          rw [slope_def_field, div_neg_iff] at hslope
          have hnum : x t ^ 2 - x t₀ ^ 2 < 0 := by
            rcases hslope with ⟨_, h2⟩ | ⟨h1, _⟩
            · linarith [sub_pos.2 hlt]
            · exact h1
          have hxsq : x t ^ 2 < R ^ 2 := by
            have : x t₀ ^ 2 = R ^ 2 := by rw [← sq_abs, heq]
            linarith
          rw [← sq_abs] at hxsq
          exact (lt_of_pow_lt_pow_left₀ 2 hR.le hxsq).le
    obtain ⟨δ, hδ, hIco⟩ := hclose
    have hlb : t₀ + δ ∈ lowerBounds S := by
      intro t ht
      by_contra hlt
      push Not at hlt
      rcases lt_or_ge t t₀ with htt₀ | htt₀
      · exact absurd ht.2 (not_lt_of_ge (hx_le_Ico t ⟨ht.1, htt₀⟩))
      · exact absurd ht.2 (not_lt_of_ge (hIco t ⟨htt₀, hlt⟩))
    linarith [le_csInf hSne hlb]
  obtain ⟨μ', hμ', hbd, hlim⟩ := closedLoop_abs_exp_decay hr hf0 hq0 hq1 hq2 hg0 hf_an hg_an
    hq_an (neg_nonpos.2 hR.le) hR.le hf_c hg_c hq_c hq_nn hg_ne hdet hx_c
    (fun t ht ↦ abs_le.1 (hinv t ht)) (fun t ht ↦ hx_ode t ht (hinv t ht))
  exact ⟨μ', hμ', hinv, hbd, hlim⟩

/-- Chain rule for `hjbValueFun f g q r (x t)` along any differentiable trajectory inside `Icc a b`.
-/
theorem hasDerivWithinAt_hjbValueFun_closedLoop {f g q : ℝ → ℝ} (r : ℝ)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0)
    {x u : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hxs : ∀ τ ∈ s, x τ ∈ Icc a b) (ht : t ∈ s)
    (hx_d : HasDerivWithinAt x (f (x t) + g (x t) * u t) s t) :
    HasDerivWithinAt (fun τ ↦ hjbValueFun f g q r (x τ))
      (hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t)) s t := by
  have hV := hasDerivWithinAt_hjbValueFun_Icc r hf0 hq0 hq1 hf_an hg_an hq_an ha hb
    hf_c hg_c hq_c hg_ne (hxs t ht)
  exact hV.comp t hx_d hxs

/-- **Finite-horizon HJB verification identity**: along any admissible trajectory on `[0, T]` inside
`[a, b]`,
`V(x(0)) - V(x(T)) + ∫_0^T r (u(t) - u^*(x(t)))^2 dt = ∫_0^T (q(x(t)) + r u(t)^2) dt`. -/
theorem hjb_finiteHorizon_identity {f g q : ℝ → ℝ} {r a b T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0)
    {x u : ℝ → ℝ} (hx_c : ContinuousOn x (Icc 0 T))
    (hx_ab : ∀ t ∈ Icc 0 T, x t ∈ Icc a b)
    (hx_ode : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t) + g (x t) * u t) (Ici t) t)
    (hJ_int : IntervalIntegrable (fun t ↦ costIntegrand q r (x t) (u t)) volume 0 T) :
    IntervalIntegrable (fun t ↦ r * (u t - hjbOptimalControl f g q r (x t)) ^ 2) volume 0 T ∧
      hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T) +
          ∫ t in (0 : ℝ)..T, r * (u t - hjbOptimalControl f g q r (x t)) ^ 2 =
        ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t) := by
  have hVx_c : ContinuousOn (fun t ↦ hjbValueFun f g q r (x t)) (Icc 0 T) :=
    (continuousOn_hjbValueFun r hf0 hq0 hq1 hf_an hg_an hq_an ha hb hf_c hg_c hq_c hg_ne).comp
      hx_c hx_ab
  have hVd : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt (fun τ ↦ hjbValueFun f g q r (x τ))
        (hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t)) (Ioi t) t := by
    intro t ht
    have hIoo_mem : Ioo t T ∈ 𝓝[>] t := Ioo_mem_nhdsGT ht.2
    have hsub : Ioo t T ⊆ Ici t := fun _ hy ↦ hy.1.le
    have hx_d : HasDerivWithinAt x (f (x t) + g (x t) * u t) (Ioo t T) t :=
      (hx_ode t ⟨ht.1.le, ht.2⟩).mono hsub
    have hV_t : HasDerivWithinAt (hjbValueFun f g q r)
        (hjbValueDeriv f g q r (x t)) (Icc a b) (x t) :=
      hasDerivWithinAt_hjbValueFun_Icc r hf0 hq0 hq1 hf_an hg_an hq_an ha hb
        hf_c hg_c hq_c hg_ne (hx_ab t (Ioo_subset_Icc_self ht))
    have hcomp : HasDerivWithinAt (fun τ ↦ hjbValueFun f g q r (x τ))
        (hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t)) (Ioo t T) t :=
      hV_t.comp t hx_d fun τ hτ ↦ hx_ab τ ⟨ht.1.le.trans hτ.1.le, hτ.2.le⟩
    exact hcomp.mono_of_mem_nhdsWithin hIoo_mem
  have hident : ∀ t ∈ Icc 0 T,
      r * (u t - hjbOptimalControl f g q r (x t)) ^ 2 =
        hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t) +
          costIntegrand q r (x t) (u t) := by
    intro t ht
    have hmem := hx_ab t ht
    have hsq := hjbMinExpr_eq_hjbMinVal_add_sq (f := f) (g := g) (q := q) hr.ne'
      (x t) (hjbValueDeriv f g q r (x t)) (u t)
    have hres := hjbResidual_hjbValueDeriv_eq_zero hr hf0 hq0 hq1
      hf_an.differentiableAt hg_an.differentiableAt hq_an.differentiableAt
      (hq_nn (x t) hmem) (hg_ne (x t) hmem)
    rw [hjbMinVal_eq_hjbResidual, hres, zero_add, hjbFeedbackFromDeriv_hjbValueDeriv hr.ne'
      (hg_ne (x t) hmem)] at hsq
    rw [hjbMinExpr_def] at hsq
    rw [costIntegrand_def]
    linarith
  have hVd_int : IntervalIntegrable
      (fun t ↦ hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t)) volume 0 T := by
    have hVd_meas : AEStronglyMeasurable
        (fun t ↦ hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t))
        (volume.restrict (Ioc 0 T)) := by
      have hderiv_meas : AEStronglyMeasurable (fun t ↦ derivWithin x (Ici t) t)
          (volume.restrict (Ioc 0 T)) :=
        (aestronglyMeasurable_derivWithin_Ici (f := x) (μ := volume)).mono_measure
          Measure.restrict_le_self
      have hV_c : ContinuousOn (fun t ↦ hjbValueDeriv f g q r (x t)) (Icc 0 T) :=
        (continuousOn_hjbValueDeriv r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c hg_ne).comp
          hx_c hx_ab
      have hV_meas : AEStronglyMeasurable (fun t ↦ hjbValueDeriv f g q r (x t))
          (volume.restrict (Ioc 0 T)) :=
        (hV_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hfg_ae : (fun t ↦ derivWithin x (Ici t) t) =ᵐ[volume.restrict (Ioc 0 T)]
          fun t ↦ f (x t) + g (x t) * u t := by
        have hneT : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ≠ T := by
          rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
          have hsub : {t : ℝ | ¬ t ≠ T} ∩ Ioc 0 T ⊆ {T} := fun t ht ↦ by simpa using ht.1
          exact measure_mono_null hsub (measure_singleton T)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hneT] with t ht hne
        have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, lt_of_le_of_ne ht.2 hne⟩
        exact (hx_ode t ht_ico).derivWithin (uniqueDiffWithinAt_Ici t)
      exact hV_meas.mul (hderiv_meas.congr hfg_ae)
    have hV_c : ContinuousOn (fun y ↦ |hjbValueDeriv f g q r y|) (Icc a b) :=
      (continuousOn_hjbValueDeriv r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c hg_ne).abs
    obtain ⟨yV, _, hyV⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ha, hb⟩ hV_c
    obtain ⟨yf, _, hyf⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ha, hb⟩ hf_c.abs
    obtain ⟨yg, _, hyg⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ha, hb⟩ hg_c.abs
    let CV : ℝ := |hjbValueDeriv f g q r yV|
    let Cf : ℝ := |f yf|
    let Cg : ℝ := |g yg|
    have hCf0 : 0 ≤ Cf := abs_nonneg _
    have hCg0 : 0 ≤ Cg := abs_nonneg _
    let B : ℝ → ℝ := fun t ↦ CV * (Cf + Cg) + (CV * Cg * r⁻¹) * costIntegrand q r (x t) (u t)
    have hB_int : IntervalIntegrable B volume 0 T :=
      intervalIntegrable_const.add (hJ_int.const_mul (CV * Cg * r⁻¹))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hB_int ⊢
    refine hB_int.mono' hVd_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_icc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    have hx_mem : x t ∈ Icc a b := hx_ab t ht_icc
    have hVx_le : |hjbValueDeriv f g q r (x t)| ≤ CV := hyV hx_mem
    have hfx_le : |f (x t)| ≤ Cf := hyf hx_mem
    have hgx_le : |g (x t)| ≤ Cg := hyg hx_mem
    have hq_pos : 0 ≤ q (x t) := hq_nn (x t) hx_mem
    have hu_sq : u t ^ 2 ≤ r⁻¹ * costIntegrand q r (x t) (u t) := by
      rw [costIntegrand_def, ← mul_le_mul_iff_left₀ hr]
      have h1 : r * u t ^ 2 ≤ q (x t) + r * u t ^ 2 := by linarith
      have h2 : r * (r⁻¹ * (q (x t) + r * u t ^ 2)) = q (x t) + r * u t ^ 2 := by
        field_simp [hr.ne']
      linarith
    have hu_le : |u t| ≤ 1 + r⁻¹ * costIntegrand q r (x t) (u t) := by
      have h1 : |u t| ≤ 1 + u t ^ 2 := by
        have hsq : 0 ≤ (|u t| - 1) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (u t)]
      linarith
    have hfg_le : |f (x t) + g (x t) * u t| ≤
        Cf + Cg * (1 + r⁻¹ * costIntegrand q r (x t) (u t)) := by
      calc |f (x t) + g (x t) * u t|
          ≤ |f (x t)| + |g (x t)| * |u t| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ Cf + Cg * (1 + r⁻¹ * costIntegrand q r (x t) (u t)) := by gcongr
    rw [Real.norm_eq_abs, abs_mul]
    calc |hjbValueDeriv f g q r (x t)| * |f (x t) + g (x t) * u t|
        ≤ CV * (Cf + Cg * (1 + r⁻¹ * costIntegrand q r (x t) (u t))) := by gcongr
      _ = B t := by dsimp [B]; ring
  have hdiff_int : IntervalIntegrable
      (fun t ↦ r * (u t - hjbOptimalControl f g q r (x t)) ^ 2) volume 0 T := by
    refine (hVd_int.add hJ_int).congr ?_
    intro t ht
    rw [uIoc_of_le hT] at ht
    exact (hident t (Ioc_subset_Icc_self ht)).symm
  refine ⟨hdiff_int, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hVx_c hVd hVd_int
  have hint_eq :
      ∫ t in (0 : ℝ)..T, r * (u t - hjbOptimalControl f g q r (x t)) ^ 2 =
        (∫ t in (0 : ℝ)..T, hjbValueDeriv f g q r (x t) * (f (x t) + g (x t) * u t)) +
          ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t) := by
    rw [← intervalIntegral.integral_add hVd_int hJ_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    exact hident t ht
  linarith

/-- **Optimality of the closed-loop HJB cost**: for the optimal control `u(t) = u^*(x(t))` along
a trajectory staying in `[a, b]` and converging to `0`, `J(x(0), u^*) = V(x(0))`. -/
theorem costFunctional_hjbOptimalControl_eq {f g q : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0)
    {x : ℝ → ℝ} (hx_c : ContinuousOn x (Ici 0)) (hx_ab : ∀ t ≥ 0, x t ∈ Icc a b)
    (hx_ode : ∀ t ≥ 0,
      HasDerivWithinAt x (f (x t) + g (x t) * hjbOptimalControl f g q r (x t)) (Ici t) t)
    (hx_lim : Tendsto x atTop (𝓝 0)) :
    IntegrableOn (fun t ↦ costIntegrand q r (x t) (hjbOptimalControl f g q r (x t))) (Ioi 0) ∧
      costFunctional q r x (fun t ↦ hjbOptimalControl f g q r (x t)) =
        hjbValueFun f g q r (x 0) := by
  let u : ℝ → ℝ := fun t ↦ hjbOptimalControl f g q r (x t)
  have hL_c : ContinuousOn (carlemanL f g q r) (Icc a b) :=
    continuousOn_carlemanL r hf0 hq0 hq1 hf_an hg_an hq_an hf_c hg_c hq_c
  have hu_c : ContinuousOn (hjbOptimalControl f g q r) (Icc a b) := by
    have hdef : hjbOptimalControl f g q r =
        fun y ↦ -(f y + y * Real.sqrt (carlemanL f g q r y)) / g y :=
      funext (hjbOptimalControl_def f g q r)
    rw [hdef]
    fun_prop (disch := exact hg_ne)
  have hcost_c : ContinuousOn (fun t ↦ costIntegrand q r (x t) (u t)) (Ici 0) := by
    have hcost_eq : (fun t ↦ costIntegrand q r (x t) (u t)) =
        fun t ↦ q (x t) + r * u t ^ 2 :=
      funext fun t ↦ costIntegrand_def q r (x t) (u t)
    rw [hcost_eq]
    refine (hq_c.comp hx_c hx_ab).add (continuousOn_const.mul ?_)
    exact (hu_c.comp hx_c hx_ab).pow 2
  have hint_T : ∀ T ≥ 0,
      IntervalIntegrable (fun t ↦ costIntegrand q r (x t) (u t)) volume 0 T := fun T hT ↦
    (hcost_c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
  have hid_T : ∀ T ≥ 0,
      ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t) =
        hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T) := by
    intro T hT
    have hid := (hjb_finiteHorizon_identity hr hT hf0 hq0 hq1 hf_an hg_an hq_an ha hb
      hf_c hg_c hq_c hq_nn hg_ne (hx_c.mono Icc_subset_Ici_self)
      (fun t ht ↦ hx_ab t ht.1) (fun t ht ↦ hx_ode t ht.1) (hint_T T hT)).2
    have hzero : ∫ t in (0 : ℝ)..T, r * (u t - hjbOptimalControl f g q r (x t)) ^ 2 = 0 := by
      simp [u]
    linarith
  have hcont_V : ContinuousOn (hjbValueFun f g q r) (Icc a b) :=
    continuousOn_hjbValueFun r hf0 hq0 hq1 hf_an hg_an hq_an ha hb hf_c hg_c hq_c hg_ne
  have hlim_V : Tendsto (fun T ↦ hjbValueFun f g q r (x T)) atTop (𝓝 0) := by
    have h0 : Tendsto x atTop (𝓝[Icc a b] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hx_ab t ht)
    have hc : Tendsto (fun T ↦ hjbValueFun f g q r (x T)) atTop (𝓝 (hjbValueFun f g q r 0)) :=
      (hcont_V 0 ⟨ha, hb⟩).tendsto.comp h0
    rwa [hjbValueFun_zero] at hc
  have hnorm_lim : Tendsto
      (fun T ↦ ∫ t in (0 : ℝ)..T, ‖costIntegrand q r (x t) (u t)‖)
      atTop (𝓝 (hjbValueFun f g q r (x 0))) := by
    have heq : ∀ᶠ T in atTop,
        (∫ t in (0 : ℝ)..T, ‖costIntegrand q r (x t) (u t)‖) =
          hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hcongr : ∫ t in (0 : ℝ)..T, ‖costIntegrand q r (x t) (u t)‖ =
          ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT] at ht
        rw [Real.norm_of_nonneg]
        rw [costIntegrand_def]
        exact add_nonneg (hq_nn (x t) (hx_ab t ht.1)) (mul_nonneg hr.le (sq_nonneg _))
      rw [hcongr, hid_T T hT]
    have hsub : Tendsto (fun T ↦ hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T))
        atTop (𝓝 (hjbValueFun f g q r (x 0) - 0)) := tendsto_const_nhds.sub hlim_V
    rw [sub_zero] at hsub
    exact hsub.congr' (heq.mono fun _ h ↦ h.symm)
  have hion : IntegrableOn (fun t ↦ costIntegrand q r (x t) (u t)) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (hjbValueFun f g q r (x 0)) 0
      (fun i ↦ by
        change IntegrableOn (fun t ↦ costIntegrand q r (x t) (u t)) (Ioc 0 i) volume
        by_cases hi : 0 ≤ i
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hi).1 (hint_T i hi)
        · rw [Ioc_eq_empty (not_le.1 hi).not_gt]
          exact integrableOn_empty)
      tendsto_id hnorm_lim
  refine ⟨hion, ?_⟩
  have hlim_int : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t))
      atTop (𝓝 (costFunctional q r x u)) := by
    have hfun : (fun t ↦ q (x t) + r * u t ^ 2) = fun t ↦ costIntegrand q r (x t) (u t) :=
      funext fun t ↦ (costIntegrand_def q r (x t) (u t)).symm
    rw [costFunctional_def, hfun]
    exact intervalIntegral_tendsto_integral_Ioi 0 hion tendsto_id
  have hlim_sub : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t))
      atTop (𝓝 (hjbValueFun f g q r (x 0))) := by
    have h1 := tendsto_const_nhds (x := hjbValueFun f g q r (x 0)) |>.sub hlim_V
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hid_T T hT).symm
  exact tendsto_nhds_unique hlim_int hlim_sub

/-- **Infinite-horizon HJB verification theorem**: for every admissible control `u` steering
`x(t) → 0` inside `[a, b]` with finite cost, `V(x(0)) ≤ J(x(0), u)`. -/
theorem hjb_verification_opt {f g q : ℝ → ℝ} {r a b : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hf_an : AnalyticAt ℝ f 0) (hg_an : AnalyticAt ℝ g 0) (hq_an : AnalyticAt ℝ q 0)
    (ha : a ≤ 0) (hb : 0 ≤ b)
    (hf_c : ContinuousOn f (Icc a b)) (hg_c : ContinuousOn g (Icc a b))
    (hq_c : ContinuousOn q (Icc a b)) (hq_nn : ∀ y ∈ Icc a b, 0 ≤ q y)
    (hg_ne : ∀ y ∈ Icc a b, g y ≠ 0)
    {x u : ℝ → ℝ} (hx_c : ContinuousOn x (Ici 0)) (hx_ab : ∀ t ≥ 0, x t ∈ Icc a b)
    (hx_ode : ∀ t ≥ 0, HasDerivWithinAt x (f (x t) + g (x t) * u t) (Ici t) t)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hJ_int : IntegrableOn (fun t ↦ costIntegrand q r (x t) (u t)) (Ioi 0)) :
    hjbValueFun f g q r (x 0) ≤ costFunctional q r x u := by
  have hle_T : ∀ T ≥ 0,
      hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T) ≤
        ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t) := by
    intro T hT
    have hJT : IntervalIntegrable (fun t ↦ costIntegrand q r (x t) (u t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (hJ_int.mono_set Ioc_subset_Ioi_self)
    have hid := (hjb_finiteHorizon_identity hr hT hf0 hq0 hq1 hf_an hg_an hq_an ha hb
      hf_c hg_c hq_c hq_nn hg_ne (hx_c.mono Icc_subset_Ici_self)
      (fun t ht ↦ hx_ab t ht.1) (fun t ht ↦ hx_ode t ht.1) hJT).2
    have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..T, r * (u t - hjbOptimalControl f g q r (x t)) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity
    linarith
  have hcont_V : ContinuousOn (hjbValueFun f g q r) (Icc a b) :=
    continuousOn_hjbValueFun r hf0 hq0 hq1 hf_an hg_an hq_an ha hb hf_c hg_c hq_c hg_ne
  have hlim_V : Tendsto (fun T ↦ hjbValueFun f g q r (x T)) atTop (𝓝 0) := by
    have h0 : Tendsto x atTop (𝓝[Icc a b] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hx_ab t ht)
    have hc : Tendsto (fun T ↦ hjbValueFun f g q r (x T)) atTop (𝓝 (hjbValueFun f g q r 0)) :=
      (hcont_V 0 ⟨ha, hb⟩).tendsto.comp h0
    rwa [hjbValueFun_zero] at hc
  have hlim_lhs : Tendsto (fun T ↦ hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T))
      atTop (𝓝 (hjbValueFun f g q r (x 0))) := by
    simpa using tendsto_const_nhds.sub hlim_V
  have hlim_rhs : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t))
      atTop (𝓝 (costFunctional q r x u)) := by
    have hfun : (fun t ↦ q (x t) + r * u t ^ 2) = fun t ↦ costIntegrand q r (x t) (u t) :=
      funext fun t ↦ (costIntegrand_def q r (x t) (u t)).symm
    rw [costFunctional_def, hfun]
    exact intervalIntegral_tendsto_integral_Ioi 0 hJ_int tendsto_id
  have hdiff_ev : ∀ᶠ T in atTop,
      0 ≤ (∫ t in (0 : ℝ)..T, costIntegrand q r (x t) (u t)) -
        (hjbValueFun f g q r (x 0) - hjbValueFun f g q r (x T)) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ sub_nonneg.2 (hle_T T hT)
  have hdiff : 0 ≤ costFunctional q r x u - hjbValueFun f g q r (x 0) :=
    ge_of_tendsto (hlim_rhs.sub hlim_lhs) hdiff_ev
  linarith

/-- **Cauchy coefficient estimate**: if `φ` has a power series on the open ball of radius `R` at
`0` and `0 < ρ` satisfies `ENNReal.ofReal ρ < R`, then `|taylorCoeff φ k| ≤ M ρ^{-k}` for all
`k : ℕ`, with `M = ∑' j, ‖p j‖ * ρ^j ≥ 0`. -/
theorem cauchy_bound_of_hasFPowerSeriesOnBall {φ : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {R : ℝ≥0∞} (hp : HasFPowerSeriesOnBall φ p 0 R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ENNReal.ofReal ρ < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |taylorCoeff φ k| ≤ M * ρ ^ (-(k : ℤ)) := by
  let r₀ : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hr₀ : (r₀ : ℝ≥0∞) < p.radius := by
    have : (r₀ : ℝ≥0∞) = ENNReal.ofReal ρ := (ENNReal.ofReal_eq_coe_nnreal hρ.le).symm
    rw [this]
    exact hρR.trans_le hp.r_le
  have hsum : Summable fun k : ℕ ↦ ‖p k‖ * ρ ^ k := p.summable_norm_mul_pow hr₀
  refine ⟨∑' j : ℕ, ‖p j‖ * ρ ^ j, tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
  have hle : ‖p k‖ * ρ ^ k ≤ ∑' j : ℕ, ‖p j‖ * ρ ^ j :=
    hsum.le_tsum k fun _ _ ↦ by positivity
  rw [taylorCoeff_eq_of_hasFPowerSeriesAt hp.hasFPowerSeriesAt k,
    coeff_norm_eq_formalMultilinearSeries_norm]
  rw [zpow_neg, zpow_natCast, le_mul_inv_iff₀ (pow_pos hρ k)]
  exact hle

/-- **Existence of Cauchy estimates for `hjbCoeff`**: under the standing hypotheses at the origin,
there exist `ρ > 0` and `M ≥ 0` such that `hjbValueDeriv` has a convergent power series on `(-ρ, ρ)`
and `|hjbCoeff f g q r k| ≤ M ρ^{-k}` for all `k : ℕ`. -/
theorem exists_cauchy_bound_hjbCoeff {f g q : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hq0 : q 0 = 0) (hq1 : deriv q 0 = 0)
    (hq2 : 0 < taylorCoeff q 2) (hg0 : taylorCoeff g 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (hq : AnalyticAt ℝ q 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesOnBall (hjbValueDeriv f g q r) p 0 (ENNReal.ofReal ρ) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, |hjbCoeff f g q r k| ≤ M * ρ ^ (-(k : ℤ)) := by
  obtain ⟨p, R, hp⟩ := analyticAt_hjbValueDeriv hr hf0 hq0 hq1 hq2 hg0 hf hg hq
  obtain ⟨r₀, hr₀_pos, hr₀R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr₀_real : 0 < (r₀ : ℝ) := NNReal.coe_pos.2 (ENNReal.ofReal_pos.1 (by
    simpa [ENNReal.ofReal_coe_nnreal] using hr₀_pos))
  let ρ : ℝ := (r₀ : ℝ) / 2
  have hρ_pos : 0 < ρ := half_pos hr₀_real
  have hρ_lt_r₀ : ENNReal.ofReal ρ < (r₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀_real).2 (half_lt_self hr₀_real)
  have hρ_lt_R : ENNReal.ofReal ρ < R := hρ_lt_r₀.trans hr₀R
  obtain ⟨M, hM0, hM⟩ := cauchy_bound_of_hasFPowerSeriesOnBall hp hρ_pos hρ_lt_R
  exact ⟨ρ, hρ_pos, p, hp.mono (ENNReal.ofReal_pos.2 hρ_pos) hρ_lt_R.le, M, hM0,
    fun k ↦ by simpa [hjbCoeff_def] using hM k⟩

end ClosedLoopStability

end Papers.arxiv_2610_04873
