module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Valtancoli, "On the analytic
   continuation of the Riemann zeta function", arXiv:2605.28610,
   https://arxiv.org/abs/2605.28610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2605_28610.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step-Function Integral Representations and Analytic Continuation of `\zeta(s)`

This module formalizes Section 2 and the analytic-continuation step of Sections 3–9 of
Paolo Valtancoli, *On the analytic continuation of the Riemann zeta function* (`arXiv:2605.28610`).
Starting from the Dirichlet series `\zeta(s) = \sum_{n=1}^\infty n^{-s}` on `\mathrm{Re}\, s > 1`,
we derive by repeated integration by parts the order-`p` step-function integral representation,
subtract the Bernoulli polynomial `f_p(x)` to isolate the `1`-periodic Bernoulli remainder, and
prove by complex analytic continuation the integral formula on `\mathrm{Re}\, s > -(p - 1)`.

## Main declarations

* `integral_Ioi_sub_pow_div_cpow`: single-term integration-by-parts identity
  `((s)_p / (p - 1)!) \int_n^\infty (x - n)^{p - 1} x^{-(s + p)} dx = n^{-s}` for
  `\mathrm{Re}\, s > 0`.
* `riemannZeta_eq_tsum_integral_step`: order-`p` step-function sum-integral identity on
  `\mathrm{Re}\, s > 1` (equations `(2.2)`–`(2.4)` on their exact convergence domain).
* `riemannZeta_eq_integral_stepPowerSum`: swapped integral representation for `\mathrm{Re}\, s > 1`.
* `integral_bernoulliSubPoly_div_cpow`: evaluation of the subtracted polynomial integral as
  `1 / (s - 1) + Q_p(s)` for `\mathrm{Re}\, s > 1`.
* `integral_periodicBernoulliRemainder_eq_tsum`: conversion of the periodic Bernoulli integral on
  `(1, \infty)` into a sum of `[0, 1]` integrals for `\mathrm{Re}\, s > -(p - 1)`.
* `riemannZeta_eq_integral_continuation`: analytic continuation of `\zeta(s)` to
  `\{s \in \mathbb{C} \mid -(p - 1) < \mathrm{Re}\, s \land s \neq 1\}`.

## Source correspondence

Corresponds to Section 2 (`Riemann.tex`, equations `(2.1)`–`(2.4)`), the subtracted-integral step
of Section 3 (equations `(3.1)`–`(3.5)`), Section 4 (equation `(4.4)`), and the corresponding
general step for all `p \ge 1`.

## Formalization Notes

In `Riemann.tex`, equations `(2.2)`–`(2.4)` (and `(3.1)`, `(4.1)`, `(5.1)`, `(6.1)`, `(7.1)`,
`(8.1)`, `(9.1)`) write `\mathrm{Re}\, s > -(p - 1)` on the unsubtracted sum of step-function
integrals, and `(3.3)` writes `\mathrm{Re}\, s > 0` on `\int_1^\infty x / x^{s+1} dx`. Those
unsubtracted expressions converge only for `\mathrm{Re}\, s > 1`; the full half-plane
`\mathrm{Re}\, s > -(p - 1)` (`s \neq 1`) holds after subtracting `f_p(x)` and evaluating its
integral explicitly (`riemannZeta_eq_integral_continuation`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_28610

open scoped Nat BigOperators Topology
open MeasureTheory Set Filter Complex intervalIntegral

/-! ### Part 1: Single-term step-function integrals by integration by parts -/

private lemma cpow_ofReal_norm {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ‖(x : ℂ) ^ w‖ = x ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx w

private lemma continuousOn_ofReal_cpow_Ioi {c : ℝ} (hc : 0 < c) (w : ℂ) :
    ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ w) (Ioi c) := by
  intro x hx
  have hxpos : 0 < x := lt_trans hc hx
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hxpos)
  exact ((continuousAt_cpow_const hslit).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma integrableOn_sub_pow_div_cpow (k : ℕ) {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun x : ℝ ↦ ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) (Ioi c) := by
  have hint_dom : IntegrableOn (fun x : ℝ ↦ x ^ (-(s.re + 1))) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  refine hint_dom.mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun x : ℝ ↦ ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) (Ioi c) := by
      refine ContinuousOn.div ?_ (continuousOn_ofReal_cpow_Ioi hc _) fun x hx ↦ ?_
      · exact ((Complex.continuous_ofReal.sub continuous_const).pow k).continuousOn
      · have hxpos : 0 < x := lt_trans hc hx
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans hc hx
    have hsub_nonneg : 0 ≤ x - c := sub_nonneg.mpr (le_of_lt hx)
    have hsub_le : x - c ≤ x := by linarith
    have hnorm_num : ‖((x : ℂ) - (c : ℂ)) ^ k‖ = (x - c) ^ k := by
      rw [norm_pow, show ((x : ℂ) - (c : ℂ)) = ((x - c : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nonneg]
    have hre : (s + ((k + 1 : ℕ) : ℂ)).re = s.re + (k : ℝ) + 1 := by
      simp [add_assoc]
    rw [norm_div, hnorm_num, cpow_ofReal_norm hxpos, hre]
    have hpow_le : (x - c) ^ k ≤ x ^ k := pow_le_pow_left₀ hsub_nonneg hsub_le k
    calc
      (x - c) ^ k / x ^ (s.re + (k : ℝ) + 1)
        ≤ x ^ k / x ^ (s.re + (k : ℝ) + 1) :=
          div_le_div_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hxpos) _)
      _ = x ^ (-(s.re + 1)) := by
          rw [← Real.rpow_natCast x k, ← Real.rpow_sub hxpos]
          congr 1
          ring

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (w : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).cpow_const hslit
  simpa using h1.comp_ofReal

private lemma integral_Ioi_sub_pow_div_cpow_step (k : ℕ) {c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioi c, ((x - c) ^ (k + 1) : ℂ) / (x : ℂ) ^ (s + ((k + 2 : ℕ) : ℂ)) =
      (((k + 1 : ℕ) : ℂ) / (s + ((k + 1 : ℕ) : ℂ))) *
        ∫ x in Ioi c, ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)) := by
  have hsk1_ne : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  let F : ℝ → ℂ := fun x ↦
    -((x - c) ^ (k + 1) : ℂ) / ((s + ((k + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)))
  let f1 : ℝ → ℂ := fun x ↦ ((x - c) ^ (k + 1) : ℂ) / (x : ℂ) ^ (s + ((k + 2 : ℕ) : ℂ))
  let f2 : ℝ → ℂ := fun x ↦
    (((k + 1 : ℕ) : ℂ) / (s + ((k + 1 : ℕ) : ℂ))) *
      (((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)))
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f1 x - f2 x) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hc hx
    have hpow_ne : (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)))
    have h1 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - (c : ℂ)) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * ((x : ℂ) - (c : ℂ)) ^ k) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - c) 1 x := (hasDerivAt_id x).sub_const c
      have hreal : HasDerivAt (fun t : ℝ ↦ (t - c) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (x - c) ^ k) x := by
        simpa [Function.comp_def] using (hasDerivAt_pow (k + 1) (x - c)).comp x hsub
      simpa [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul] using hreal.ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ))))
        (-(s + ((k + 1 : ℕ) : ℂ)) * (x : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)) - 1)) x :=
      hasDerivAt_ofReal_cpow_const hxpos _
    have hF_eq : F = fun t : ℝ ↦
        (-(1 / (s + ((k + 1 : ℕ) : ℂ)))) *
          (((t : ℂ) - (c : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)))) := by
      ext t
      simp only [F, Complex.cpow_neg, div_eq_mul_inv, mul_inv]
      ring
    rw [hF_eq]
    have hprod := (h1.mul h2).const_mul (-(1 / (s + ((k + 1 : ℕ) : ℂ))))
    convert hprod using 1
    have hcpow2 : (x : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)) - 1) =
        ((x : ℂ) ^ (s + ((k + 2 : ℕ) : ℂ)))⁻¹ := by
      rw [← Complex.cpow_neg]
      congr 1
      push_cast
      ring
    have hcpow1 : (x : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ))) =
        ((x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)))⁻¹ := Complex.cpow_neg _ _
    simp only [f1, f2]
    rw [hcpow1, hcpow2]
    field_simp [hsk1_ne, hpow_ne]
    ring
  have hint1 : IntegrableOn f1 (Ioi c) := integrableOn_sub_pow_div_cpow (k + 1) hc hs
  have hint2 : IntegrableOn f2 (Ioi c) :=
    (integrableOn_sub_pow_div_cpow k hc hs).const_mul _
  have htend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ (‖s + ((k + 1 : ℕ) : ℂ)‖)⁻¹ * x ^ (-s.re)) ?_ ?_
    · filter_upwards [eventually_gt_atTop c] with x hx
      have hxpos : 0 < x := lt_trans hc hx
      have hsub_nn : 0 ≤ x - c := sub_nonneg.mpr (le_of_lt hx)
      have hsub_le : x - c ≤ x := by linarith
      simp only [F, norm_div, norm_neg, norm_mul, cpow_ofReal_norm hxpos]
      have hre : (s + ((k + 1 : ℕ) : ℂ)).re = s.re + ((k + 1 : ℕ) : ℝ) := by simp
      have hnum : ‖((x : ℂ) - (c : ℂ)) ^ (k + 1)‖ = (x - c) ^ (k + 1) := by
        rw [norm_pow, show ((x : ℂ) - (c : ℂ)) = ((x - c : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsub_nn]
      rw [hnum, hre]
      have hpow : (x - c) ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ hsub_nn hsub_le (k + 1)
      have hden_pos : 0 < ‖s + ((k + 1 : ℕ) : ℂ)‖ * x ^ (s.re + ((k + 1 : ℕ) : ℝ)) :=
        mul_pos (norm_pos_iff.mpr hsk1_ne) (Real.rpow_pos_of_pos hxpos _)
      calc
        (x - c) ^ (k + 1) / (‖s + ((k + 1 : ℕ) : ℂ)‖ * x ^ (s.re + ((k + 1 : ℕ) : ℝ)))
          ≤ x ^ (k + 1) / (‖s + ((k + 1 : ℕ) : ℂ)‖ * x ^ (s.re + ((k + 1 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_right hpow (le_of_lt hden_pos)
        _ = (‖s + ((k + 1 : ℕ) : ℂ)‖)⁻¹ * (x ^ (k + 1) / x ^ (s.re + ((k + 1 : ℕ) : ℝ))) := by
            rw [div_mul_eq_div_div, div_eq_inv_mul]
            ring
        _ = (‖s + ((k + 1 : ℕ) : ℂ)‖)⁻¹ * x ^ (-s.re) := by
            congr 1
            rw [← Real.rpow_natCast x (k + 1), ← Real.rpow_sub hxpos]
            congr 1
            ring
    · have h0 : Tendsto (fun x : ℝ ↦ x ^ (-s.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hs
      simpa using h0.const_mul (‖s + ((k + 1 : ℕ) : ℂ)‖)⁻¹
  have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
  have hFc : F c = 0 := by simp [F]
  rw [hFc, sub_zero, MeasureTheory.integral_sub hint1 hint2] at hFTC
  have hmul : ∫ x in Ioi c, f2 x =
      (((k + 1 : ℕ) : ℂ) / (s + ((k + 1 : ℕ) : ℂ))) *
        ∫ x in Ioi c, ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)) :=
    MeasureTheory.integral_const_mul _ _
  exact (sub_eq_zero.mp hFTC).trans hmul

/-- Single-term integration-by-parts formula on `(c, \infty)`:
for `p \ge 1`, `c > 0`, and `\mathrm{Re}\, s > 0`,
`((s)_p / (p - 1)!) \int_c^\infty (x - c)^{p - 1} / x^{s + p} dx = c^{-s}`. -/
theorem integral_Ioi_sub_pow_div_cpow {p : ℕ} (hp : 1 ≤ p) {c : ℝ} (hc : 0 < c)
    {s : ℂ} (hs : 0 < s.re) :
    (ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ) *
      ∫ x in Ioi c, ((x - c) ^ (p - 1) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) = (c : ℂ) ^ (-s) := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
    have hre : (-(s + 1)).re < -1 := by simp; linarith
    have heq : (fun x : ℝ ↦ (1 : ℂ) / (x : ℂ) ^ (s + 1)) = fun x : ℝ ↦ (x : ℂ) ^ (-(s + 1)) := by
      ext x; rw [one_div, Complex.cpow_neg]
    rw [heq, integral_Ioi_cpow_of_lt hre hc]
    have hs_ne : s ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs
    have harg : -(s + 1) + 1 = -s := by ring
    rw [harg]
    field_simp [hs_ne]
  | succ p hp ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hstep := integral_Ioi_sub_pow_div_cpow_step k hc hs
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hcast2 : (s + ((k + 1 + 1 : ℕ) : ℂ)) = (s + ((k + 2 : ℕ) : ℂ)) := by push_cast; ring
    rw [hcast2, hstep]
    have hpoch : (ascPochhammer ℂ (k + 1 + 1)).eval s =
        (ascPochhammer ℂ (k + 1)).eval s * (s + ((k + 1 : ℕ) : ℂ)) := by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast]
    have hfact : ((k + 1)! : ℂ) = ((k + 1 : ℕ) : ℂ) * (k ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsk_ne : s + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hkf_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul_eq :
        (ascPochhammer ℂ (k + 1 + 1)).eval s / ((k + 1)! : ℂ) *
          ((((k + 1 : ℕ) : ℂ) / (s + ((k + 1 : ℕ) : ℂ))) *
            ∫ x in Ioi c, ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) =
        (ascPochhammer ℂ (k + 1)).eval s / (k ! : ℂ) *
          ∫ x in Ioi c, ((x - c) ^ k : ℂ) / (x : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ)) := by
      rw [hpoch, hfact]
      field_simp [hsk_ne, hk1_ne, hkf_ne]
    rw [hmul_eq]
    exact ih

/-- Equivalence between the Heaviside integral over `(1, \infty)` and the integral over
`(c, \infty)` for `c \ge 1`. -/
lemma integral_Ioi_one_heaviside_eq (p : ℕ) {c : ℝ} (hc : 1 ≤ c) (s : ℂ) :
    ∫ x in Ioi (1 : ℝ),
        (((x - c) ^ (p - 1) * heaviside (x - c) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) =
      ∫ x in Ioi c, ((x - c) ^ (p - 1) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) := by
  have hsub : Ioi c ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi hc
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hxc
  by_cases h1 : x ∈ Ioi (1 : ℝ)
  · by_cases h2 : x ∈ Ioi c
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        heaviside_of_nonneg (sub_nonneg.mpr (le_of_lt h2)), mul_one]
      push_cast
      rfl
    · have hlt : x < c := lt_of_le_of_ne (not_lt.mp h2) hxc
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        heaviside_of_neg (sub_neg.mpr hlt), mul_zero, Complex.ofReal_zero, zero_div]
  · have h2 : x ∉ Ioi c := fun hx ↦ h1 (hsub hx)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Order-`p` step-function integral-sum representation of `\zeta(s)` on `\mathrm{Re}\, s > 1`
(equations `(2.2)`–`(2.4)` on their exact convergence half-plane). -/
theorem riemannZeta_eq_tsum_integral_step {p : ℕ} (hp : 1 ≤ p) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ) *
        ∑' n : ℕ, ∫ x in Ioi (1 : ℝ),
          (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
            heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hc1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hc0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [integral_Ioi_one_heaviside_eq p hc1 s,
    integral_Ioi_sub_pow_div_cpow hp hc0 (by linarith : 0 < s.re)]
  simp only [Complex.cpow_neg, one_div]
  push_cast
  rfl

private lemma ascPochhammer_eval_real_prod (p : ℕ) (x : ℝ) :
    (ascPochhammer ℝ p).eval x = ∏ j ∈ Finset.range p, (x + (j : ℝ)) := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ, ih]

private lemma ascPochhammer_eval_ofReal (p : ℕ) (x : ℝ) :
    (ascPochhammer ℂ p).eval (x : ℂ) = (((ascPochhammer ℝ p).eval x : ℝ) : ℂ) := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_natCast, ih]
    push_cast
    rfl

private lemma summable_nat_add_one_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  have h1 := (Real.summable_nat_rpow_inv.mpr hr).comp_injective Nat.succ_injective
  refine h1.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

/-- Swapped integral representation `\zeta(s) = ((s)_p / (p - 1)!) \int_1^\infty S_p(x)/x^{s+p} dx`
on `\mathrm{Re}\, s > 1`. -/
theorem riemannZeta_eq_integral_stepPowerSum {p : ℕ} (hp : 1 ≤ p) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ) *
        ∫ x in Ioi (1 : ℝ), (stepPowerSum p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) := by
  rw [riemannZeta_eq_tsum_integral_step hp hs]
  congr 1
  let F : ℕ → ℝ → ℂ := fun n x ↦
    (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
      heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ (s + (p : ℂ))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    have hc1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hc0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hint_n : IntegrableOn
        (fun x : ℝ ↦ ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
        (Ioi ((n + 1 : ℕ) : ℝ)) := by
      have h := integrableOn_sub_pow_div_cpow (p - 1) hc0 (by linarith : 0 < s.re)
      have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp
      simpa [hp_eq] using h
    have hdom : Integrable
        (Set.indicator (Ioi ((n + 1 : ℕ) : ℝ))
          (fun x : ℝ ↦ ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) : ℂ) / (x : ℂ) ^ (s + (p : ℂ))))
        (volume.restrict (Ioi (1 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Ioi_subset_Ioi hc1)]
      exact hint_n
    refine hdom.congr ?_
    have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (1 : ℝ))), x ≠ ((n + 1 : ℕ) : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ((n + 1 : ℕ) : ℝ))] with x hx _
      exact hx
    filter_upwards [hne] with x hxc
    by_cases h2 : x ∈ Ioi ((n + 1 : ℕ) : ℝ)
    · rw [Set.indicator_of_mem h2]
      simp only [F, heaviside_of_nonneg (sub_nonneg.mpr (le_of_lt h2)), mul_one]
      push_cast; rfl
    · have hlt : x < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_ne (not_lt.mp h2) hxc
      rw [Set.indicator_of_notMem h2]
      simp only [F, heaviside_of_neg (sub_neg.mpr hlt), mul_zero, Complex.ofReal_zero, zero_div]
  have hF_norm : ∀ n : ℕ,
      ∫ x in Ioi (1 : ℝ), ‖F n x‖ =
        (((p - 1)! : ℝ) / (ascPochhammer ℝ p).eval s.re) * (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    intro n
    have hc1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hc0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hreal_eq : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
        ‖F n x‖ = ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
          heaviside (x - ((n + 1 : ℕ) : ℝ))) / x ^ (s.re + (p : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := lt_trans zero_lt_one hx
      simp only [F, norm_div, Complex.norm_real, Real.norm_eq_abs, cpow_ofReal_norm hxpos]
      have hre : (s + (p : ℂ)).re = s.re + (p : ℝ) := by simp
      rw [hre]
      congr 1
      by_cases hge : ((n + 1 : ℕ) : ℝ) ≤ x
      · rw [heaviside_of_nonneg (sub_nonneg.mpr hge), mul_one,
          abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hge) _)]
      · rw [heaviside_of_neg (sub_neg.mpr (not_le.mp hge)), mul_zero, abs_zero]
    rw [MeasureTheory.integral_congr_ae hreal_eq]
    have hC := integral_Ioi_sub_pow_div_cpow hp hc0 (s := (s.re : ℂ)) (by simpa using by linarith)
    have hC2 := integral_Ioi_one_heaviside_eq p hc1 (s.re : ℂ)
    rw [← hC2] at hC
    have hpoch_pos : 0 < (ascPochhammer ℝ p).eval s.re := by
      rw [ascPochhammer_eval_real_prod]
      exact Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hpoch_ne : (ascPochhammer ℝ p).eval s.re ≠ 0 := ne_of_gt hpoch_pos
    have hfact_ne : ((p - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hint_real : ∫ x in Ioi (1 : ℝ),
        (((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
          heaviside (x - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) / (x : ℂ) ^ ((s.re : ℂ) + (p : ℂ)) =
      ((∫ x in Ioi (1 : ℝ),
        ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
          heaviside (x - ((n + 1 : ℕ) : ℝ))) / x ^ (s.re + (p : ℝ)) : ℝ) : ℂ) := by
      trans ∫ x in Ioi (1 : ℝ),
        ((((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
          heaviside (x - ((n + 1 : ℕ) : ℝ))) / x ^ (s.re + (p : ℝ)) : ℝ) : ℂ)
      · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := lt_trans zero_lt_one hx
        rw [Complex.ofReal_div, Complex.ofReal_cpow (le_of_lt hxpos)]
        push_cast
        rfl
      · exact _root_.integral_ofReal
    rw [ascPochhammer_eval_ofReal, hint_real] at hC
    have hC_re := congr_arg Complex.re hC
    have hrhs_re :
        (((((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s.re : ℂ))).re) = ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (le_of_lt hc0), Complex.ofReal_re]
    rw [hrhs_re] at hC_re
    have hlhs_re : (((((ascPochhammer ℝ p).eval s.re : ℝ) : ℂ) / ((p - 1)! : ℂ)) *
        ((∫ x in Ioi (1 : ℝ),
          ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
            heaviside (x - ((n + 1 : ℕ) : ℝ))) / x ^ (s.re + (p : ℝ)) : ℝ) : ℂ)).re =
        ((ascPochhammer ℝ p).eval s.re / ((p - 1)! : ℝ)) *
          ∫ x in Ioi (1 : ℝ),
            ((x - ((n + 1 : ℕ) : ℝ)) ^ (p - 1) *
              heaviside (x - ((n + 1 : ℕ) : ℝ))) / x ^ (s.re + (p : ℝ)) := by
      have hdiv : ((((ascPochhammer ℝ p).eval s.re : ℝ) : ℂ) / ((p - 1)! : ℂ)) =
          (((ascPochhammer ℝ p).eval s.re / ((p - 1)! : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hdiv, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs_re] at hC_re
    field_simp [hpoch_ne, hfact_ne] at hC_re ⊢
    linarith
  have hF_sum : Summable fun n : ℕ ↦ ∫ x in Ioi (1 : ℝ), ‖F n x‖ := by
    simp_rw [hF_norm]
    exact (summable_nat_add_one_rpow_neg hs).mul_left _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [hswap]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [F, stepPowerSum_def, tsum_div_const]
  rw [Complex.ofReal_tsum]

/-! ### Part 2: Subtracting `f_p(x)` and converting the periodic remainder to a `[0, 1]` sum -/

/-- Evaluation of the Bernoulli subtraction polynomial integral on `\mathrm{Re}\, s > 1`:
`((s)_p / (p - 1)!) \int_1^\infty f_p(x) / x^{s + p} dx = 1 / (s - 1) + Q_p(s)`. -/
theorem integral_bernoulliSubPoly_div_cpow {p : ℕ} (hp : 1 ≤ p) {s : ℂ} (hs : 1 < s.re) :
    (ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ) *
      ∫ x in Ioi (1 : ℝ), (bernoulliSubPoly p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) =
    1 / (s - 1) + zetaRationalPoly p s := by
  have hfun : ∀ x ∈ Ioi (1 : ℝ),
      (bernoulliSubPoly p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) =
        (1 / (p : ℂ)) * ∑ j ∈ Finset.Icc 1 p,
          ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) *
            (x : ℂ) ^ ((j : ℂ) - (s + (p : ℂ))) := by
    intro x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [bernoulliSubPoly_eq_sum p x]
    push_cast
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)),
      Complex.cpow_natCast]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun,
    MeasureTheory.integral_const_mul]
  have hint_j : ∀ j ∈ Finset.Icc 1 p,
      IntegrableOn (fun x : ℝ ↦ ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) *
        (x : ℂ) ^ ((j : ℂ) - (s + (p : ℂ)))) (Ioi (1 : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hre : ((j : ℂ) - (s + (p : ℂ))).re < -1 := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.add_re]
      have : (j : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hj.2
      linarith
    exact (integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint_j]
  have heval_j : ∀ j ∈ Finset.Icc 1 p,
      ∫ x in Ioi (1 : ℝ), ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) *
        (x : ℂ) ^ ((j : ℂ) - (s + (p : ℂ))) =
      ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) / (s + ((p - j : ℕ) : ℂ) - 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hre : ((j : ℂ) - (s + (p : ℂ))).re < -1 := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.add_re]
      have : (j : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hj.2
      linarith
    rw [MeasureTheory.integral_const_mul, integral_Ioi_cpow_of_lt hre zero_lt_one]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have hden : (j : ℂ) - (s + (p : ℂ)) + 1 = -(s + ((p - j : ℕ) : ℂ) - 1) := by
      rw [Nat.cast_sub hj.2]
      ring
    rw [hden, neg_div_neg_eq, mul_one_div]
  rw [Finset.sum_congr rfl heval_j]
  have hbij :
      ∑ j ∈ Finset.Icc 1 p,
        ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) / (s + ((p - j : ℕ) : ℂ) - 1) =
      ∑ r ∈ Finset.range p,
        ((p.choose r : ℂ) * ((bernoulli r : ℚ) : ℂ)) / (s + (r : ℂ) - 1) := by
    refine Finset.sum_bij (fun j _ ↦ p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      exact ⟨p - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.choose_symm hj.2]
  rw [hbij]
  have hfact_eq : (ascPochhammer ℂ p).eval s / ((p - 1)! : ℂ) * (1 / (p : ℂ)) =
      (ascPochhammer ℂ p).eval s / (p ! : ℂ) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hqf : (q ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp [hq1, hqf]
  rw [← mul_assoc, hfact_eq]
  refine ascPochhammer_mul_sum_bernoulli_div_eq hp fun r _ ↦ ?_
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re,
    Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) r]

/-- Integrability of the subtracted polynomial term `f_p(x) / x^{s + p}` on `(1, \infty)` for
`\mathrm{Re}\, s > 1`. -/
lemma integrableOn_bernoulliSubPoly_div_cpow (p : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliSubPoly p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      (Ioi (1 : ℝ)) := by
  have hfun : EqOn (fun x : ℝ ↦ (bernoulliSubPoly p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      (fun x : ℝ ↦ (1 / (p : ℂ)) * ∑ j ∈ Finset.Icc 1 p,
        ((p.choose j : ℂ) * ((bernoulli (p - j) : ℚ) : ℂ)) *
          (x : ℂ) ^ ((j : ℂ) - (s + (p : ℂ)))) (Ioi (1 : ℝ)) := by
    intro x hx
    dsimp only
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [bernoulliSubPoly_eq_sum p x]
    push_cast
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_div_assoc, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)),
      Complex.cpow_natCast]
  refine IntegrableOn.congr_fun ?_ hfun.symm measurableSet_Ioi
  refine (integrable_finsetSum _ fun j hj ↦ ?_).const_mul _
  rw [Finset.mem_Icc] at hj
  have hre : ((j : ℂ) - (s + (p : ℂ))).re < -1 := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.add_re]
    have : (j : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hj.2
    linarith
  exact (integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _

/-- Integrability of the `1`-periodic Bernoulli remainder divided by `x^{s + p}` on `(1, \infty)`
for all `\mathrm{Re}\, s > -(p - 1)`. -/
lemma integrableOn_periodicBernoulliRemainder_div_cpow {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    IntegrableOn (fun x : ℝ ↦ (periodicBernoulliRemainder p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      (Ioi (1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  have hre_lt : -(s.re + (p : ℝ)) < -1 := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
    linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ (C / (p : ℝ)) * x ^ (-(s.re + (p : ℝ)))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hre_lt zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · have hmeas_rem : Measurable (periodicBernoulliRemainder p) := by
      have hfun : periodicBernoulliRemainder p =
          fun x : ℝ ↦ ((bernoulli p : ℝ) - bernoulliFun p (Int.fract x)) / (p : ℝ) :=
        funext (periodicBernoulliRemainder_def p)
      rw [hfun]
      exact (measurable_const.sub ((continuous_bernoulliFun p).measurable.comp
        measurable_fract)).div_const _
    have hmeas_num : AEStronglyMeasurable
        (fun x : ℝ ↦ (periodicBernoulliRemainder p x : ℂ)) (volume.restrict (Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp hmeas_rem).aestronglyMeasurable
    have hmeas_den : AEStronglyMeasurable
        (fun x : ℝ ↦ ((x : ℂ) ^ (s + (p : ℂ)))⁻¹) (volume.restrict (Ioi (1 : ℝ))) :=
      ((continuousOn_ofReal_cpow_Ioi zero_lt_one _).inv₀ fun x hx ↦
        Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hx))))
      ).aestronglyMeasurable measurableSet_Ioi
    exact (hmeas_num.mul hmeas_den).congr (ae_of_all _ fun x ↦ by simp [div_eq_mul_inv])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, cpow_ofReal_norm hxpos]
    have hre : (s + (p : ℂ)).re = s.re + (p : ℝ) := by simp
    have habsp : |(p : ℝ)| = (p : ℝ) := abs_of_nonneg (Nat.cast_nonneg p)
    rw [hre, periodicBernoulliRemainder_def, abs_div, habsp]
    have hfr : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
    have hbd : |(bernoulli p : ℝ) - bernoulliFun p (Int.fract x)| ≤ C := by
      simpa [iteratedBernoulliAntideriv_zero] using hC (Int.fract x) hfr
    have hdiv_le : |(bernoulli p : ℝ) - bernoulliFun p (Int.fract x)| / (p : ℝ) ≤ C / (p : ℝ) :=
      div_le_div_of_nonneg_right hbd (Nat.cast_nonneg p)
    calc
      |(bernoulli p : ℝ) - bernoulliFun p (Int.fract x)| / (p : ℝ) / x ^ (s.re + (p : ℝ))
        ≤ (C / (p : ℝ)) / x ^ (s.re + (p : ℝ)) :=
          div_le_div_of_nonneg_right hdiv_le (Real.rpow_nonneg (le_of_lt hxpos) _)
      _ = (C / (p : ℝ)) * x ^ (-(s.re + (p : ℝ))) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hxpos)]

/-- Conversion of the periodic Bernoulli integral over `(1, \infty)` into a series of `[0, 1]`
integrals for all `\mathrm{Re}\, s > -(p - 1)`. -/
theorem integral_periodicBernoulliRemainder_eq_tsum {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) :
    ∫ x in Ioi (1 : ℝ), (periodicBernoulliRemainder p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) =
      (1 / (p : ℂ)) * ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
        (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) := by
  have hunion : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      refine ⟨⌈x⌉₊ - 2, ?_, ?_⟩
      · have h2 : 2 ≤ ⌈x⌉₊ := by
          have : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
          omega
        have hsub : ⌈x⌉₊ - 2 + 1 = ⌈x⌉₊ - 1 := by omega
        rw [hsub]
        exact Nat.lt_ceil.mp (show ⌈x⌉₊ - 1 < ⌈x⌉₊ by omega)
      · have h2 : 2 ≤ ⌈x⌉₊ := by
          have : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
          omega
        have hadd : ⌈x⌉₊ - 2 + 2 = ⌈x⌉₊ := by omega
        rw [hadd]
        exact Nat.le_ceil x
    · rintro ⟨n, hn1, _⟩
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith
  have hdisj :
      Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : ((m + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)
      linarith [hxm.2, hxn.1]
    · have : ((n + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
      linarith [hxn.2, hxm.1]
  have hint := integrableOn_periodicBernoulliRemainder_div_cpow hp hs
  rw [hunion] at hint ⊢
  rw [MeasureTheory.integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj hint, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hle_n : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
  have hshift :
      ∫ x in Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        (periodicBernoulliRemainder p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)) =
      ∫ t in Ioc (0 : ℝ) 1,
        (periodicBernoulliRemainder p (t + ((n + 1 : ℕ) : ℝ)) : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) := by
    rw [← intervalIntegral.integral_of_le hle_n, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦ (periodicBernoulliRemainder p x : ℂ) / (x : ℂ) ^ (s + (p : ℂ)))
      ((n + 1 : ℕ) : ℝ) (a := (0 : ℝ)) (b := 1)
    have hb : 1 + ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [zero_add, hb] at hcomp
    exact hcomp.symm
  rw [hshift, intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      (periodicBernoulliRemainder p (t + ((n + 1 : ℕ) : ℝ)) : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) =
      (1 / (p : ℂ)) * ((((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))) := by
    have hne1 : ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ≠ (1 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht _
      exact ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with t ht ht1
    rw [periodicBernoulliRemainder_add_nat, periodicBernoulliRemainder_def]
    have hfr : Int.fract t = t :=
      Int.fract_eq_self.mpr ⟨le_of_lt ht.1, lt_of_le_of_ne ht.2 ht1⟩
    rw [hfr]
    push_cast
    ring
  exact MeasureTheory.integral_congr_ae hae

/-! ### Part 3: Holomorphicity and analytic continuation to `\mathrm{Re}\, s > -(p - 1)` -/

/-- Each term `s ↦ \int_0^1 (B_p(0) - B_p(t)) / (t + n + 1)^{s + p} dt` is an entire function
of `s : ℂ`. -/
lemma differentiable_bernoulliIntervalIntegral (p n : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ t in (0 : ℝ)..1,
      (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s t ↦
    (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
      ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    -((((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) *
      (Real.log (t + ((n + 1 : ℕ) : ℝ)) : ℂ)) /
      ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  have hbound_val : ∃ B : ℝ, ∀ s ∈ Metric.ball s₀ 1, ∀ t ∈ Ioc (0 : ℝ) 1, ‖F' s t‖ ≤ B := by
    refine ⟨C * Real.log ((n + 2 : ℕ) : ℝ) *
      ((n + 2 : ℕ) : ℝ) ^ (|s₀.re| + 1 + (p : ℝ)), ?_⟩
    intro s hs t ht
    have hpos : 1 ≤ t + ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      linarith [ht.1]
    have hpos0 : 0 < t + ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hpos
    have hle2 : t + ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast; linarith [ht.2]
    have hbdC : |(bernoulli p : ℝ) - bernoulliFun p t| ≤ C := by
      simpa [iteratedBernoulliAntideriv_zero] using hC t ⟨le_of_lt ht.1, ht.2⟩
    have hlog_nn : 0 ≤ Real.log (t + ((n + 1 : ℕ) : ℝ)) := Real.log_nonneg hpos
    have hlog_le : Real.log (t + ((n + 1 : ℕ) : ℝ)) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_le_log hpos0 hle2
    have hre_bound : -(s.re + (p : ℝ)) ≤ |s₀.re| + 1 + (p : ℝ) := by
      have hdist : |s.re - s₀.re| < 1 := by
        have h1 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have h2 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        linarith
      have h3 : -(s.re) ≤ |s₀.re| + 1 := by
        have := (abs_lt.mp hdist).1
        have := neg_le_abs s₀.re
        linarith
      linarith
    have hrpow_le : (t + ((n + 1 : ℕ) : ℝ)) ^ (-(s.re + (p : ℝ))) ≤
        ((n + 2 : ℕ) : ℝ) ^ (|s₀.re| + 1 + (p : ℝ)) := by
      calc
        (t + ((n + 1 : ℕ) : ℝ)) ^ (-(s.re + (p : ℝ)))
          ≤ (t + ((n + 1 : ℕ) : ℝ)) ^ (|s₀.re| + 1 + (p : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hpos hre_bound
        _ ≤ ((n + 2 : ℕ) : ℝ) ^ (|s₀.re| + 1 + (p : ℝ)) :=
            Real.rpow_le_rpow (le_of_lt hpos0) hle2 (by positivity)
    simp only [F', norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      cpow_ofReal_norm hpos0]
    have hre : (s + (p : ℂ)).re = s.re + (p : ℝ) := by simp
    rw [hre, abs_of_nonneg hlog_nn, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hpos0)]
    have h1 : |(bernoulli p : ℝ) - bernoulliFun p t| * Real.log (t + ((n + 1 : ℕ) : ℝ)) ≤
        C * Real.log ((n + 2 : ℕ) : ℝ) :=
      mul_le_mul hbdC hlog_le hlog_nn hC0
    exact mul_le_mul h1 hrpow_le (Real.rpow_nonneg (le_of_lt hpos0) _)
      (mul_nonneg hC0 (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))))
  obtain ⟨B, hB⟩ := hbound_val
  have heq : (fun s : ℂ ↦ ∫ t in (0 : ℝ)..1, F s t) =
      fun s : ℂ ↦ ∫ t in Ioc (0 : ℝ) 1, F s t := by
    ext s; exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  have hcont_den : ∀ s : ℂ, ContinuousOn
      (fun t : ℝ ↦ ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))) (Icc (0 : ℝ) 1) := by
    intro s t ht
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    have hslit : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simpa using hpos)
    have hadd : ContinuousAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_id.add continuous_const).continuousAt)
    have hcp : ContinuousAt (fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ))) t :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (s + (p : ℂ)))
        (f := fun u : ℝ ↦ ((u + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))
        (continuousAt_cpow_const hslit) hadd
    exact hcp.continuousWithinAt
  have hne_den : ∀ (s : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) ≠ 0 := by
    intro s t ht
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)))
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (Icc (0 : ℝ) 1) := by
    intro s
    refine ContinuousOn.div ?_ (hcont_den s) (hne_den s)
    exact Complex.continuous_ofReal.continuousOn.comp
      ((continuous_const.sub (continuous_bernoulliFun p)).continuousOn) (Set.mapsTo_univ _ _)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    exact ((hcont_F s).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F s₀) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((hcont_F s₀).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F' s₀) (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.div ?_ (hcont_den s₀) (hne_den s₀)
      refine ContinuousOn.neg (ContinuousOn.mul ?_ ?_)
      · exact Complex.continuous_ofReal.continuousOn.comp
          ((continuous_const.sub (continuous_bernoulliFun p)).continuousOn) (Set.mapsTo_univ _ _)
      · intro t ht
        have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          linarith [ht.1]
        have hadd : ContinuousAt (fun u : ℝ ↦ u + ((n + 1 : ℕ) : ℝ)) t :=
          (continuous_id.add continuous_const).continuousAt
        have hlog : ContinuousAt (fun u : ℝ ↦ Real.log (u + ((n + 1 : ℕ) : ℝ))) t :=
          ContinuousAt.comp (g := Real.log) (f := fun u : ℝ ↦ u + ((n + 1 : ℕ) : ℝ))
            (Real.continuousAt_log (ne_of_gt hpos)) hadd
        exact (Complex.continuous_ofReal.continuousAt.comp hlog).continuousWithinAt
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound_ae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball s₀ 1, ‖F' s t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht s hs
    exact hB s hs t ht
  have hB_int : Integrable (fun _ : ℝ ↦ B) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (by simp)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun z ↦ F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht s _
    have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [ht.1]
    have hne : ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    have hpow_d : HasDerivAt
        (fun z : ℂ ↦ ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(z + (p : ℂ))))
        (Complex.exp (Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-(s + (p : ℂ)))) *
          (Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-1))) s := by
      have harg : (fun z : ℂ ↦ ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(z + (p : ℂ)))) =
          fun z : ℂ ↦
            Complex.exp (Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-(z + (p : ℂ)))) := by
        ext z; exact Complex.cpow_def_of_ne_zero hne _
      rw [harg]
      have hlin : HasDerivAt
          (fun z : ℂ ↦ Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-(z + (p : ℂ))))
          (Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-1)) s :=
        (((hasDerivAt_id s).add_const (p : ℂ)).neg).const_mul _
      exact hlin.cexp
    have hF_rw : (fun z : ℂ ↦ F z t) = fun z : ℂ ↦
        (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) *
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(z + (p : ℂ))) := by
      ext z; simp only [F, Complex.cpow_neg, div_eq_mul_inv]
    rw [hF_rw]
    have hmul := hpow_d.const_mul (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ)
    convert hmul using 1
    have hexp_eq :
        Complex.exp (Complex.log ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (-(s + (p : ℂ)))) =
        (((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)))⁻¹ := by
      rw [← Complex.cpow_def_of_ne_zero hne, Complex.cpow_neg]
    simp only [F']
    rw [hexp_eq, ← Complex.ofReal_log (le_of_lt hpos)]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound_ae hB_int hdiff).2.differentiableAt

/-- The series of `[0, 1]` Bernoulli integrals is holomorphic on
`\{s \in \mathbb{C} \mid -(p - 1) < \mathrm{Re}\, s\}`. -/
lemma differentiableOn_tsum_bernoulliIntervalIntegral {p : ℕ} (hp : 1 ≤ p) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
        (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)))
      {s : ℂ | -((p - 1 : ℕ) : ℝ) < s.re} := by
  intro s₀ hs₀
  simp only [Set.mem_ofPred_eq] at hs₀
  let ε : ℝ := (s₀.re + ((p - 1 : ℕ) : ℝ)) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let U : Set ℂ := {s : ℂ | -((p - 1 : ℕ) : ℝ) + ε < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_mem : s₀ ∈ U := by
    simp only [U, Set.mem_ofPred_eq, ε]
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedBernoulliAntideriv_zero p
  have hu : Summable (fun n : ℕ ↦ C * ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε))) :=
    (summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + ε)).mul_left C
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖∫ t in (0 : ℝ)..1, (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
        ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (w + (p : ℂ))‖ ≤
        C * ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)) := by
    intro n w hw
    simp only [U, Set.mem_ofPred_eq] at hw
    have hw_exp : 1 + ε ≤ w.re + (p : ℝ) := by
      have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp, Nat.cast_one]
      linarith
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
          ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (w + (p : ℂ))‖ ≤
          C * ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpos : 0 < t + ((n + 1 : ℕ) : ℝ) := by linarith [ht.1]
      have hge : ((n + 1 : ℕ) : ℝ) ≤ t + ((n + 1 : ℕ) : ℝ) := by linarith [ht.1]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, cpow_ofReal_norm hpos]
      have hre : (w + (p : ℂ)).re = w.re + (p : ℝ) := by simp
      rw [hre]
      have hbdC : |(bernoulli p : ℝ) - bernoulliFun p t| ≤ C := by
        simpa [iteratedBernoulliAntideriv_zero] using hC t ⟨le_of_lt ht.1, ht.2⟩
      have hden_ge : ((n + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ (t + ((n + 1 : ℕ) : ℝ)) ^ (w.re + (p : ℝ)) := by
        calc
          ((n + 1 : ℕ) : ℝ) ^ (1 + ε)
            ≤ (t + ((n + 1 : ℕ) : ℝ)) ^ (1 + ε) :=
              Real.rpow_le_rpow (by positivity) hge (by linarith)
          _ ≤ (t + ((n + 1 : ℕ) : ℝ)) ^ (w.re + (p : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (le_trans hn1 hge) hw_exp
      calc
        |(bernoulli p : ℝ) - bernoulliFun p t| / (t + ((n + 1 : ℕ) : ℝ)) ^ (w.re + (p : ℝ))
          ≤ C / ((n + 1 : ℕ) : ℝ) ^ (1 + ε) := by
            exact div_le_div₀ hC0 hbdC (Real.rpow_pos_of_pos (by positivity) _) hden_ge
        _ = C * ((n + 1 : ℕ) : ℝ) ^ (-(1 + ε)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using hle
  have hdiffU := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n ↦ (differentiable_bernoulliIntervalIntegral p n).differentiableOn) hU_open hbound
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀_mem)).differentiableWithinAt

/-- The punctured right half-plane `\{s \in \mathbb{C} \mid a < \mathrm{Re}\, s \land s \neq 1\}`
is preconnected. -/
private lemma isPreconnected_halfPlane_compl_one (a : ℝ) :
    IsPreconnected {s : ℂ | a < s.re ∧ s ≠ 1} := by
  let S : Set ℂ := {s : ℂ | a < s.re ∧ s ≠ 1}
  let w₀ : ℂ := ((max a 1 + 1 : ℝ) : ℂ)
  have hw₀ : w₀ ∈ S := by
    refine ⟨?_, ?_⟩
    · simp only [w₀, Complex.ofReal_re]
      linarith [le_max_left a 1]
    · intro h1
      have hre := congr_arg Complex.re h1
      simp only [w₀, Complex.ofReal_re, Complex.one_re] at hre
      linarith [le_max_right a 1]
  have hjoin_seg : ∀ {u v : ℂ}, u ∈ S → v ∈ S →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v ≠ 1) →
      JoinedIn S u v := by
    intro u v hu hv hne
    refine ⟨⟨⟨fun t : Set.Icc (0 : ℝ) 1 ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v,
      by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
    refine ⟨?_, hne t.1 t.2⟩
    change a < (((1 - (t : ℝ) : ℝ) : ℂ) * u + ((t : ℝ) : ℂ) * v).re
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    rcases eq_or_lt_of_le ht0 with htz | htpos
    · rw [← htz, sub_zero, one_mul, zero_mul, add_zero]
      exact hu.1
    · nlinarith [hu.1, hv.1]
  have hjoin_w₀ : ∀ z ∈ S, JoinedIn S z w₀ := by
    intro z hz
    by_cases him : z.im ≠ 0
    · refine hjoin_seg hz hw₀ fun t ht h1 ↦ ?_
      have h1im := congr_arg Complex.im h1
      simp only [w₀, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, mul_zero, Complex.one_im] at h1im
      have ht1 : (t : ℝ) = 1 := by
        rcases mul_eq_zero.mp h1im with h | h
        · linarith
        · exact absurd h him
      rw [ht1] at h1
      simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul,
        zero_add] at h1
      exact hw₀.2 h1
    · push Not at him
      by_cases hgt : 1 < z.re
      · refine hjoin_seg hz hw₀ fun t ht h1 ↦ ?_
        have h1re := congr_arg Complex.re h1
        simp only [w₀, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.one_re] at h1re
        have hwre : 1 < max a 1 + 1 := by linarith [le_max_right a 1]
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · linarith
        · nlinarith
      · have hlt : z.re < 1 := by
          refine lt_of_le_of_ne (not_lt.mp hgt) ?_
          intro heq
          apply hz.2
          exact Complex.ext heq (by simpa using him)
        let z' : ℂ := z + Complex.I
        have hz' : z' ∈ S := by
          refine ⟨by simpa [z'] using hz.1, ?_⟩
          intro h1
          have h1im := congr_arg Complex.im h1
          simp [z', him] at h1im
        have hj1 : JoinedIn S z z' := by
          refine hjoin_seg hz hz' fun t ht h1 ↦ ?_
          have h1re := congr_arg Complex.re h1
          simp only [z', Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, zero_mul, sub_zero, add_zero, Complex.one_re] at h1re
          linarith
        have hj2 : JoinedIn S z' w₀ := by
          refine hjoin_seg hz' hw₀ fun t ht h1 ↦ ?_
          have h1im := congr_arg Complex.im h1
          simp only [z', w₀, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_im, zero_mul, add_zero, mul_zero, Complex.one_im, him] at h1im
          have ht1 : t = 1 := by linarith
          rw [ht1] at h1
          simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul,
            zero_add] at h1
          exact hw₀.2 h1
        exact hj1.trans hj2
  have hpc : IsPathConnected S := ⟨w₀, hw₀, fun z hz ↦ (hjoin_w₀ z hz).symm⟩
  exact hpc.isConnected.isPreconnected

/-- Master analytic continuation of `\zeta(s)` to `\mathrm{Re}\, s > -(p - 1)` (`s \neq 1`):
`\zeta(s) = 1 / (s - 1) + Q_p(s) + ((s)_p / p!) \sum_{n=1}^\infty \int_0^1 (B_p(0) - B_p(t)) /`
`(t + n)^{s + p} dt`. -/
theorem riemannZeta_eq_integral_continuation {p : ℕ} (hp : 1 ≤ p) {s : ℂ}
    (hs : -((p - 1 : ℕ) : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + zetaRationalPoly p s +
        (ascPochhammer ℂ p).eval s / (p ! : ℂ) *
          ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
            (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
              ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (s + (p : ℂ)) := by
  let U : Set ℂ := {z : ℂ | -((p - 1 : ℕ) : ℝ) < z.re ∧ z ≠ 1}
  let G : ℂ → ℂ := fun z ↦
    1 / (z - 1) + zetaRationalPoly p z +
      (ascPochhammer ℂ p).eval z / (p ! : ℂ) *
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (z + (p : ℂ))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn : IsPreconnected U := isPreconnected_halfPlane_compl_one _
  have hzeta_an : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun z hz ↦ hz.2
  have hG_diff : DifferentiableOn ℂ G U := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / (z - 1)) U := by
      intro z hz
      exact ((differentiableAt_const (1 : ℂ)).div
        ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz.2)).differentiableWithinAt
    have h2 : DifferentiableOn ℂ (zetaRationalPoly p) U :=
      (differentiable_zetaRationalPoly p).differentiableOn
    have h3 : DifferentiableOn ℂ (fun z : ℂ ↦ (ascPochhammer ℂ p).eval z / (p ! : ℂ)) U :=
      ((Polynomial.differentiable _).div_const _).differentiableOn
    have h4 : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑' n : ℕ, ∫ t in (0 : ℝ)..1,
          (((bernoulli p : ℝ) - bernoulliFun p t : ℝ) : ℂ) /
            ((t + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (z + (p : ℂ))) U :=
      (differentiableOn_tsum_bernoulliIntervalIntegral hp).mono fun z hz ↦ hz.1
    exact (h1.add h2).add (h3.mul h4)
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    refine ⟨?_, by norm_num⟩
    have h2re : ((2 : ℂ)).re = 2 := by norm_num
    rw [h2re]
    linarith [Nat.cast_nonneg (α := ℝ) (p - 1)]
  have heq_right : ∀ z : ℂ, 1 < z.re → riemannZeta z = G z := by
    intro z hz
    have hz_half : -((p - 1 : ℕ) : ℝ) < z.re := by
      linarith [Nat.cast_nonneg (α := ℝ) (p - 1)]
    rw [riemannZeta_eq_integral_stepPowerSum hp hz]
    have hint_sub := integrableOn_bernoulliSubPoly_div_cpow p hz
    have hint_rem := integrableOn_periodicBernoulliRemainder_div_cpow hp hz_half
    have hsplit :
        ∫ x in Ioi (1 : ℝ), (stepPowerSum p x : ℂ) / (x : ℂ) ^ (z + (p : ℂ)) =
          (∫ x in Ioi (1 : ℝ), (bernoulliSubPoly p x : ℂ) / (x : ℂ) ^ (z + (p : ℂ))) +
          (∫ x in Ioi (1 : ℝ),
            (periodicBernoulliRemainder p x : ℂ) / (x : ℂ) ^ (z + (p : ℂ))) := by
      rw [← MeasureTheory.integral_add hint_sub hint_rem]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 ≤ x := le_of_lt (lt_trans zero_lt_one hx)
      have hpt := stepPowerSum_sub_bernoulliSubPoly_eq hp hx0
      have hpt' : stepPowerSum p x = bernoulliSubPoly p x + periodicBernoulliRemainder p x := by
        linarith
      rw [hpt', Complex.ofReal_add, add_div]
    rw [hsplit, mul_add, integral_bernoulliSubPoly_div_cpow hp hz,
      integral_periodicBernoulliRemainder_eq_tsum hp hz_half]
    simp only [G]
    congr 1
    rw [← mul_assoc]
    congr 1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hqf : (q ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp [hq1, hqf]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = G z := by
    have hopen_gt : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_gt : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), riemannZeta z = G z := by
      filter_upwards [nhdsWithin_le_nhds (hopen_gt.mem_nhds h2_gt)] with z hz
      exact heq_right z hz
    exact hev.frequently
  exact hzeta_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn h2_mem hfreq ⟨hs, hs1⟩

end Papers.arxiv_2605_28610
