module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.ArchimedeanDensity

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Dilogarithm Evaluations for the Archimedean Densities

This module derives the dilogarithm identities and exact closed-form evaluations for the additive
real density $J(\lambda)$, the difference real density $K(\lambda)$, and the full Archimedean
density $\sigma_\infty(\lambda)$ in Chapman and Mudgal's paper *Counting solutions to the
quadratic determinant equation* (`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- `hasSum_realDilog`, `realDilog_eq_neg_integral`, `continuousOn_realDilog`, `realDilog_zero`,
  `realDilog_one`, `realDilog_add_one_sub`, `realDilog_half`: power-series and integral
  representations, continuity, special values, and Euler's reflection identity for $\mathrm{Li}_2$
  on $[0, 1]$ (`\eqref{eqn5.4}`, `\ref{lem5.4}`).
- `addRealDensity_eq_of_mem_Ioo`, `addRealDensity_one`, `addRealDensity_eq_of_mem_Ioo_one_two`,
  `addRealDensity_eq_zero_of_not_mem_Ioo`, `addRealDensity_pos_of_mem_Ioo`,
  `not_addRealDensity_half_eq_paper`: exact closed-form evaluation of $J(\lambda)$ (`\ref{lem5.5}`)
  and counterexample refuting the paper's $-\mathrm{Li}_2(\lambda)$ term on $(0, 1)$.
- `diffRealDensity_zero`, `diffRealDensity_eq_of_abs_mem_Ioo`,
  `not_diffRealDensity_half_eq_paper`: exact closed-form evaluation of $K(\lambda)$ (`\ref{lem5.6}`)
  and counterexample refuting the paper's sign/coefficient error on $0 < |\lambda| < 1$.
- `sigmaInf_eq_of_mem_Ioo`, `sigmaInf_one`, `sigmaInf_eq_of_mem_Ioo_one_two`, `sigmaInf_zero`,
  `sigmaInf_pos_and_le`, `not_sigmaInf_half_eq_paper`, `not_sigmaInf_shift_bound_at_one`: exact
  closed-form evaluation and bounds for $\sigma_\infty(\lambda)$ (`\ref{prop1.5}`), counterexample
  refuting the paper's $(0, 1)$ formula, and counterexample showing $N \ge 2$ is necessary in
  Lemma `\ref{lem7.1}`.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 1 (`\ref{prop1.5}`): `sigmaInf_eq_of_mem_Ioo`, `sigmaInf_one`,
  `sigmaInf_eq_of_mem_Ioo_one_two`, `sigmaInf_zero`, `sigmaInf_pos_and_le`.
- Section 5.2 (`\eqref{eqn5.4}`, `\ref{lem5.4}`, `\ref{lem5.5}`): `hasSum_realDilog`,
  `realDilog_eq_neg_integral`, `continuousOn_realDilog`, `realDilog_zero`, `realDilog_one`,
  `realDilog_add_one_sub`, `realDilog_half`, `addRealDensity_eq_of_mem_Ioo`,
  `addRealDensity_one`, `addRealDensity_eq_of_mem_Ioo_one_two`,
  `addRealDensity_eq_zero_of_not_mem_Ioo`.
- Section 5.3 (`\ref{lem5.6}`): `diffRealDensity_zero`, `diffRealDensity_eq_of_abs_mem_Ioo`.
- Section 5.4 (`\ref{prop1.5}` proof) & Section 7 (`\ref{lem7.1}`): `sigmaInf_pos_and_le`,
  `not_sigmaInf_shift_bound_at_one`.
-/

public section

namespace Papers.arxiv_2605_15434

open MeasureTheory Set Filter
open scoped Topology

/-! ### Equation (5.4) and Lemma 5.4: Real Dilogarithm Properties -/

section RealDilogarithm

/-- Power-series representation $\mathrm{Li}_2(x) = \sum_{n=0}^{\infty} \frac{x^{n+1}}{(n+1)^2}$
for $x \in [-1, 1]$. -/
theorem hasSum_realDilog {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (realDilog x) := by
  rw [realDilog_def]
  have hnorm : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two (z := (x : ℂ)) hnorm)
  refine h.congr_fun fun n ↦ ?_
  have hcast : (((x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ)) =
      (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2) := by push_cast; rfl
  simp only [Complex.reCLM_apply, ← hcast, Complex.ofReal_re]

private lemma intervalIntegrable_neg_log_one_sub_div :
    IntervalIntegrable (fun t : ℝ ↦ -Real.log (1 - t) / t) volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log (1 - t) / t) (Set.Ioo (0 : ℝ) 1) :=
    ((Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ne_of_gt (by dsimp; linarith [ht.2])).neg).div continuous_id.continuousOn
      fun t ht ↦ ht.1.ne'
  have hlog : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have hmaj : IntervalIntegrable (fun t : ℝ ↦ 2 - 2 * Real.log (1 - t)) volume 0 1 :=
    (intervalIntegrable_const (c := 2)).sub (hlog.const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmaj ⊢
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hmaj ⊢
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun t ht ↦ ?_
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hlog_nonpos : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith [ht.1])
  rw [Real.norm_of_nonneg (div_nonneg (neg_nonneg.mpr hlog_nonpos) ht.1.le)]
  by_cases ht_half : t ≤ 1 / 2
  · have hbound : -Real.log (1 - t) ≤ t * 2 := by
      have h1 := Real.one_sub_inv_le_log_of_pos h1t
      have hinv : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1t zero_lt_two]; linarith
      have hmul : t * (1 - t)⁻¹ ≤ t * 2 := mul_le_mul_of_nonneg_left hinv ht.1.le
      have hdiff : 1 - (1 - t)⁻¹ = -(t * (1 - t)⁻¹) := by
        field_simp [h1t.ne']; ring
      linarith
    have hdiv : -Real.log (1 - t) / t ≤ 2 := (div_le_iff₀ ht.1).mpr (by linarith)
    linarith
  · push Not at ht_half
    have hdiv : -Real.log (1 - t) / t ≤ -2 * Real.log (1 - t) := by
      rw [div_eq_mul_inv]
      have hinv : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht.1 zero_lt_two]; linarith
      nlinarith [neg_nonneg.mpr hlog_nonpos]
    linarith

private lemma intervalIntegrable_realDilog_complex {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))
      volume 0 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div (ContinuousOn.neg fun t ht ↦ ?_) Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
    have htx : 0 < 1 - t * x := by
      rcases le_total 0 x with hx0 | hx0
      · nlinarith [ht.1, ht.2, hx.2]
      · nlinarith [ht.1, ht.2, hx.1]
    have hmem : 1 - (t : ℂ) * (x : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]; exact htx)
    exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * (x : ℂ))
      (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)).continuousWithinAt
  have hmaj : IntervalIntegrable (fun t : ℝ ↦ |x| + (-Real.log (1 - t) / t)) volume 0 1 :=
    (intervalIntegrable_const (c := |x|)).add intervalIntegrable_neg_log_one_sub_div
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmaj ⊢
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hmaj ⊢
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun t ht ↦ ?_
  have htx : 0 < 1 - t * x := by
    rcases le_total 0 x with hx0 | hx0
    · nlinarith [ht.1, ht.2, hx.2]
    · nlinarith [ht.1, ht.2, hx.1]
  have hlogC : Complex.log (1 - (t : ℂ) * (x : ℂ)) = (Real.log (1 - t * x) : ℂ) := by
    have h1 : 1 - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_log htx.le]
  have hnorm : ‖(-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)‖ =
      |Real.log (1 - t * x)| / t := by
    rw [hlogC, norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1]
  rw [hnorm]
  rcases le_total 0 x with hx0 | hx0
  · have hle0 : Real.log (1 - t * x) ≤ 0 := Real.log_nonpos htx.le (by nlinarith [ht.1])
    have hmono : -Real.log (1 - t * x) ≤ -Real.log (1 - t) :=
      neg_le_neg (Real.log_le_log (by linarith [ht.2]) (by nlinarith [ht.1, hx.2]))
    rw [abs_of_nonpos hle0]
    have hdiv : -Real.log (1 - t * x) / t ≤ -Real.log (1 - t) / t :=
      div_le_div_of_nonneg_right hmono ht.1.le
    linarith [abs_nonneg x]
  · have hge0 : 0 ≤ Real.log (1 - t * x) := Real.log_nonneg (by nlinarith [ht.1])
    have hle_sub : Real.log (1 - t * x) ≤ -t * x := by
      linarith [Real.log_le_sub_one_of_pos htx]
    rw [abs_of_nonneg hge0]
    have hdiv : Real.log (1 - t * x) / t ≤ |x| := by
      rw [div_le_iff₀ ht.1, abs_of_nonpos hx0]
      linarith
    have hnonneg : 0 ≤ -Real.log (1 - t) / t :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith [ht.2]) (by linarith [ht.1])))
        ht.1.le
    linarith

/-- Integral representation $\mathrm{Li}_2(x) = -\int_0^x \frac{\log(1 - t)}{t}\,dt$
for $x \in [-1, 1]$. -/
theorem realDilog_eq_neg_integral {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    realDilog x = -∫ t in (0 : ℝ)..x, Real.log (1 - t) / t := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [realDilog_def, Complex.ofReal_zero, TauCeti.Polylog.polylog_zero, Complex.zero_re,
      intervalIntegral.integral_same, neg_zero]
  · rw [realDilog_def, TauCeti.Polylog.polylog_two_eq_integral, ← Complex.reCLM_apply]
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_realDilog_complex hx)
    rw [← hcomm]
    have hsub := intervalIntegral.mul_integral_comp_mul_right
      (f := fun u : ℝ ↦ -Real.log (1 - u) / u) (a := (0 : ℝ)) (b := 1) x
    rw [zero_mul, one_mul] at hsub
    have heq_int : (∫ t in (0 : ℝ)..1,
        Complex.reCLM ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ))) =
        (∫ t in (0 : ℝ)..1, (-Real.log (1 - t * x) / (t * x))) * x := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume 0, Measure.ae_ne volume 1] with t ht0 ht1 ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      have htx : 0 < 1 - t * x := by
        rcases le_total 0 x with hp | hn
        · nlinarith [ht_oo.1, ht_oo.2, hx.2]
        · nlinarith [ht_oo.1, ht_oo.2, hx.1]
      have hlogC : Complex.log (1 - (t : ℂ) * (x : ℂ)) = (Real.log (1 - t * x) : ℂ) := by
        have h1 : 1 - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, ← Complex.ofReal_log htx.le]
      have hre : Complex.reCLM ((-Complex.log (1 - (t : ℂ) * (x : ℂ))) / (t : ℂ)) =
          -Real.log (1 - t * x) / t := by
        rw [hlogC]
        have hcast : (((-Real.log (1 - t * x) / t : ℝ) : ℂ)) =
            (-(Real.log (1 - t * x) : ℂ)) / (t : ℂ) := by push_cast; rfl
        rw [← hcast, Complex.reCLM_apply, Complex.ofReal_re]
      rw [hre]; field_simp [ht0, hx0]
    rw [heq_int, mul_comm, hsub]
    simp_rw [neg_div, intervalIntegral.integral_neg]

/-- Continuity of $\mathrm{Li}_2$ on $[0, 1]$ . -/
theorem continuousOn_realDilog : ContinuousOn realDilog (Set.Icc 0 1) := by
  rw [show realDilog = Complex.re ∘ TauCeti.Polylog.polylog 2 ∘ Complex.ofReal from
    funext realDilog_def]
  have hmaps : MapsTo (fun x : ℝ ↦ (x : ℂ)) (Set.Icc 0 1) (Metric.closedBall 0 1) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx.1]
    exact hx.2
  exact Complex.continuous_re.comp_continuousOn
    (TauCeti.Polylog.continuousOn_polylog_two_closedBall.comp
      Complex.continuous_ofReal.continuousOn hmaps)

/-- Special value $\mathrm{Li}_2(0) = 0$ . -/
theorem realDilog_zero : realDilog 0 = 0 := by
  rw [realDilog_def, Complex.ofReal_zero, TauCeti.Polylog.polylog_zero, Complex.zero_re]

/-- Special value $\mathrm{Li}_2(1) = \zeta(2)$ . -/
theorem realDilog_one : realDilog 1 = (riemannZeta 2).re := by
  rw [realDilog_def, Complex.ofReal_one, TauCeti.Polylog.polylog_two_one, re_riemannZeta_two]
  have hcast : (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) = (Real.pi ^ 2 / 6 : ℂ) := by push_cast; rfl
  rw [← hcast, Complex.ofReal_re]

/-- Euler's reflection identity $\mathrm{Li}_2(x) + \mathrm{Li}_2(1 - x) =
\zeta(2) - \log x \log(1 - x)$ on $[0, 1]$ . -/
theorem realDilog_add_one_sub {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    realDilog x + realDilog (1 - x) = (riemannZeta 2).re - Real.log x * Real.log (1 - x) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [realDilog_zero, realDilog_one]
  by_cases hx1 : x = 1
  · subst hx1; simp [realDilog_zero, realDilog_one]
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  have h1x_pos : 0 < 1 - x := by linarith [lt_of_le_of_ne hx.2 hx1]
  have h1 : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx_pos)
  have h2 : 1 - (x : ℂ) ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; exact h1x_pos)
  have href := congr_arg Complex.re (TauCeti.Polylog.polylog_two_add_polylog_two_one_sub h1 h2)
  have h1x_cast : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have hpi_cast : (Real.pi ^ 2 / 6 : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.add_re, Complex.sub_re, h1x_cast, hpi_cast, Complex.ofReal_re,
    ← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_log h1x_pos.le, ← Complex.ofReal_mul] at href
  rw [realDilog_def, realDilog_def, href, re_riemannZeta_two]

private lemma log_one_div (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

/-- Special value $\mathrm{Li}_2(1/2) = \frac{1}{2}(\zeta(2) - (\log 2)^2)$ . -/
theorem realDilog_half : realDilog (1 / 2) = ((riemannZeta 2).re - (Real.log 2) ^ 2) / 2 := by
  have h := realDilog_add_one_sub (x := 1 / 2) (by constructor <;> norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, log_one_div] at h
  linarith [show (-Real.log 2) * (-Real.log 2) = (Real.log 2) ^ 2 by ring]

end RealDilogarithm

/-! ### Calculus Toolkit for Iterated Real-Density Integrals -/

section DensityCalculus

private lemma aestronglyMeasurable_div_mul {f : ℝ → ℝ} (hf : Measurable f) (α : ℝ)
    (s : Set ℝ) :
    AEStronglyMeasurable (fun β : ℝ ↦ f β / (α * β)) (volume.restrict s) :=
  (hf.div (measurable_const.mul measurable_id)).aestronglyMeasurable

private lemma integrable_Ioo_prod_of_le_min {G : ℝ → ℝ → ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    (hG_bound : ∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ G α β ∧ G α β ≤ min α β) :
    Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hr : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioo 0 1) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (-1 / 2 : ℝ) * p.2 ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hr.mul_prod hr
  refine hprod.mono' (hG_meas.div (measurable_fst.mul measurable_snd)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine ae_of_all _ fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_
  dsimp only at hα hβ ⊢
  obtain ⟨h0le, hle_min⟩ := hG_bound α β hα.1 hβ.1
  rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos hα.1 hβ.1).le),
    ← abs_of_nonneg (div_nonneg h0le (mul_pos hα.1 hβ.1).le),
    ← abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hα.1.le _) (Real.rpow_nonneg hβ.1.le _)),
    ← sq_le_sq]
  have hsq : (min α β) ^ 2 ≤ α * β := by
    nlinarith [min_le_left α β, min_le_right α β, le_min hα.1.le hβ.1.le]
  have h1' : (min α β / (α * β)) ^ 2 ≤ (α * β)⁻¹ := by
    rw [div_pow]; exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq
      (by rw [sq]; field_simp [hα.1.ne', hβ.1.ne'])
  have h2' : (α ^ (-1 / 2 : ℝ) * β ^ (-1 / 2 : ℝ)) ^ 2 = (α * β)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hα.1.le, ← Real.rpow_mul hβ.1.le]
    norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]; field_simp [hα.1.ne', hβ.1.ne']
  exact (pow_le_pow_left₀ (div_nonneg h0le (mul_pos hα.1 hβ.1).le)
    (div_le_div_of_nonneg_right hle_min (mul_pos hα.1 hβ.1).le) 2).trans
    (h1'.trans_eq h2'.symm)

private lemma integrableOn_Ioo_sq_of_le_min {G : ℝ → ℝ → ℝ}
    (hG_meas : Measurable (Function.uncurry G))
    (hG_bound : ∀ α β : ℝ, 0 < α → 0 < β → 0 ≤ G α β ∧ G α β ≤ min α β) :
    IntegrableOn (fun α : ℝ ↦ ∫ β in Set.Ioo (0 : ℝ) 1, G α β / (α * β)) (Set.Ioo 0 1) :=
  (integrable_Ioo_prod_of_le_min hG_meas hG_bound).integral_prod_left

private lemma hasDerivAt_realDilog {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt realDilog (-Real.log (1 - t) / t) t := by
  have h1t : 0 < 1 - t := by linarith
  have hslit : 1 - (t : ℂ) ∈ Complex.slitPlane := Or.inl (by
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; exact h1t)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  rw [show realDilog = fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (s : ℂ)).re from
    funext realDilog_def]
  have hd_poly : HasDerivAt (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 (s : ℂ))
      (-Complex.log (1 - (t : ℂ)) / (t : ℂ)) t := by
    have h := ((TauCeti.Polylog.hasDerivAt_polylog_two hslit htC).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    simpa [Function.comp_def] using h
  have hd : HasDerivAt (fun s : ℝ ↦ (TauCeti.Polylog.polylog 2 (s : ℂ)).re)
      (-Complex.log (1 - (t : ℂ)) / (t : ℂ)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_poly
  refine hd.congr_deriv ?_
  have h1 : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (((-Real.log (1 - t) / t : ℝ) : ℂ)) =
      (-(Real.log (1 - t) : ℂ)) / (t : ℂ) := by push_cast; rfl
  rw [h1, ← Complex.ofReal_log h1t.le, ← h2, Complex.ofReal_re]

private lemma integral_Ioo_eq_of_ftc {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (hf_int : IntervalIntegrable f volume a b) :
    (∫ x in Set.Ioo a b, f x) = F b - F a := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hf_int

private lemma integral_Ioo_split_point {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntegrableOn f (Set.Ioo a b)) :
    (∫ x in Set.Ioo a b, f x) = (∫ x in Set.Ioo a c, f x) + (∫ x in Set.Ioo c b, f x) := by
  have hiv : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hac.trans hcb)).mpr
      (by rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc])
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← intervalIntegral.integral_of_le (hac.trans hcb),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hiv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩))))
      (hiv.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hac, hcb⟩)))),
    intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcb]

private lemma integrableOn_log_Ioo {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn Real.log (Set.Ioo 0 b) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := b))

private lemma integrableOn_inv_Ioo {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo eta 1) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le heta1).mp
    (intervalIntegral.intervalIntegrable_inv
      (fun x hx ↦ (heta0.trans_le (Set.uIcc_of_le heta1 ▸ hx).1).ne') continuousOn_id)

private lemma integral_Ioo_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, x⁻¹) = Real.log b - Real.log a := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']

private lemma integral_Ioo_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, Real.log x) = (b * Real.log b - b) - (a * Real.log a - a) :=
  integral_Ioo_eq_of_ftc hab
    (Real.continuous_mul_log.sub continuous_id).continuousOn
    (fun x hx ↦ ((Real.hasDerivAt_mul_log (ha.trans_lt hx.1).ne').sub
      (hasDerivAt_id x)).congr_deriv (by ring))
    (intervalIntegral.intervalIntegrable_log' (a := a) (b := b))

private lemma integral_Ioo_log_sub_left {c a b : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ x in Set.Ioo a b, Real.log (c - x)) =
      -((c - b) * Real.log (c - b) - (c - b)) - (-((c - a) * Real.log (c - a) - (c - a))) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -((c - x) * Real.log (c - x) - (c - x))) (Set.Icc a b) :=
    ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
      (continuous_const.sub continuous_id)).neg.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ -((c - t) * Real.log (c - t) - (c - t))) (Real.log (c - x)) x := by
    intro x hx
    have hcx : c - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hx.2.trans_le hbc))
    have hlin : HasDerivAt (fun t : ℝ ↦ c - t) (-1) x :=
      ((hasDerivAt_const x c).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
    exact ((((Real.hasDerivAt_mul_log hcx).comp x hlin).sub hlin).neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log (c - x)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := c - a) (b := c - b)).comp_sub_left c
  exact integral_Ioo_eq_of_ftc hab hcont hderiv hint

private lemma integral_Ioo_log_sub_right {c a b : ℝ} (hca : c ≤ a) (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, Real.log (x - c)) =
      ((b - c) * Real.log (b - c) - (b - c)) - ((a - c) * Real.log (a - c) - (a - c)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x - c) * Real.log (x - c) - (x - c)) (Set.Icc a b) :=
    ((Real.continuous_mul_log.comp (continuous_id.sub continuous_const)).sub
      (continuous_id.sub continuous_const)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ (t - c) * Real.log (t - c) - (t - c)) (Real.log (x - c)) x := by
    intro x hx
    have hxc : x - c ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hca.trans_lt hx.1))
    have hlin : HasDerivAt (fun t : ℝ ↦ t - c) 1 x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x c)).congr_deriv (by norm_num)
    exact (((Real.hasDerivAt_mul_log hxc).comp x hlin).sub hlin).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log (x - c)) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)).comp_sub_right c
  exact integral_Ioo_eq_of_ftc hab hcont hderiv hint

private lemma integral_Ioo_log_div_self {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, Real.log x / x) = ((Real.log b) ^ 2 - (Real.log a) ^ 2) / 2 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ 2 / 2) (Set.Icc a b) :=
    ((Real.continuousOn_log.mono fun x (hx : x ∈ Set.Icc a b) ↦
      (ha.trans_le hx.1).ne').pow 2).div_const 2
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 / 2) (Real.log x / x) x := fun x hx ↦ by
    refine (((Real.hasDerivAt_log (ha.trans hx.1).ne').pow 2).div_const 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log x / x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (Real.continuousOn_log.mono fun x (hx : x ∈ Set.uIcc a b) ↦
      (ha.trans_le (by rwa [Set.uIcc_of_le hab] at hx : x ∈ Set.Icc a b).1).ne').div
      continuousOn_id fun x (hx : x ∈ Set.uIcc a b) ↦
        (ha.trans_le (by rwa [Set.uIcc_of_le hab] at hx : x ∈ Set.Icc a b).1).ne'
  rw [integral_Ioo_eq_of_ftc hab hcont hderiv hint]; ring

private lemma intervalIntegrable_log_one_sub_div :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t) / t) volume 0 1 := by
  refine intervalIntegrable_neg_log_one_sub_div.neg.congr_ae ?_
  filter_upwards with t
  simp only [Pi.neg_apply]; ring

private lemma intervalIntegrable_log_one_sub_div_div {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x / c) / x) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u) / u) volume (a / c) (b / c) :=
    intervalIntegrable_log_one_sub_div.mono_set (Set.uIcc_subset_uIcc
      (by rw [Set.uIcc_of_le zero_le_one]
          exact ⟨div_nonneg ha hc.le, (div_le_one hc).mpr (hab.trans hbc)⟩)
      (by rw [Set.uIcc_of_le zero_le_one]
          exact ⟨div_nonneg (ha.trans hab) hc.le, (div_le_one hc).mpr hbc⟩))
  have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x * c⁻¹) / (x * c⁻¹)) volume a b := by
    have hcomp := h1.comp_mul_right (c := c⁻¹)
    rwa [show (a / c) / c⁻¹ = a by field_simp [hc.ne'],
      show (b / c) / c⁻¹ = b by field_simp [hc.ne']] at hcomp
  refine (h2.const_mul c⁻¹).congr_ae ?_
  filter_upwards with x
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [div_eq_mul_inv x c]; field_simp [hx0, hc.ne']

private lemma integrableOn_Ioo_log_one_sub_div_div {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - x / c) / x) (Set.Ioo a b) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_log_one_sub_div_div hc ha hab hbc)

private lemma integral_Ioo_log_one_sub_div_div {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ x in Set.Ioo a b, Real.log (1 - x / c) / x) = realDilog (a / c) - realDilog (b / c) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ -realDilog (x / c)) (Set.Icc a b) :=
    (continuousOn_realDilog.comp (continuous_id.div_const c).continuousOn
      fun x (hx : x ∈ Set.Icc a b) ↦
        ⟨div_nonneg (ha.trans hx.1) hc.le, (div_le_one hc).mpr (hx.2.trans hbc)⟩).neg
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ -realDilog (t / c)) (Real.log (1 - x / c) / x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (ha.trans_lt hx.1).ne'
    have hd := (hasDerivAt_realDilog (div_pos (ha.trans_lt hx.1) hc)
      ((div_lt_one hc).mpr (hx.2.trans_le hbc))).comp x ((hasDerivAt_id x).div_const c)
    refine hd.neg.congr_deriv ?_
    field_simp [hx0, hc.ne']
  rw [integral_Ioo_eq_of_ftc hab hcont hderiv
    (intervalIntegrable_log_one_sub_div_div hc ha hab hbc)]
  ring

private lemma intervalIntegrable_log_one_sub_lam_div {lam a b : ℝ} (hlam : 0 < lam)
    (ha : lam ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - lam / x) / x) volume a b := by
  have ha_pos : 0 < a := hlam.trans_le ha
  have hlog1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (x - lam)) volume a b := by
    simpa using
      (intervalIntegral.intervalIntegrable_log' (a := a - lam) (b := b - lam)).comp_sub_right lam
  have hlog2 : IntervalIntegrable Real.log volume a b :=
    intervalIntegral.intervalIntegrable_log' (a := a) (b := b)
  have hinv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.uIcc a b) :=
    continuousOn_inv₀.mono fun x (hx : x ∈ Set.uIcc a b) ↦
      (ha_pos.trans_le (by rwa [Set.uIcc_of_le hab] at hx : x ∈ Set.Icc a b).1).ne'
  refine ((hlog1.sub hlog2).mul_continuousOn hinv).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun x hx ↦ ?_
  rw [Set.uIoc_of_le hab] at hx
  have hx_pos : 0 < x := ha_pos.trans hx.1
  have hxl_pos : 0 < x - lam := sub_pos.mpr (ha.trans_lt hx.1)
  change (Real.log (x - lam) - Real.log x) * x⁻¹ = Real.log (1 - lam / x) / x
  rw [← Real.log_div hxl_pos.ne' hx_pos.ne',
    show (x - lam) / x = 1 - lam / x by field_simp [hx_pos.ne'], ← div_eq_mul_inv]

private lemma integrableOn_Ioo_log_one_sub_lam_div {lam a b : ℝ} (hlam : 0 < lam)
    (ha : lam ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - lam / x) / x) (Set.Ioo a b) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    (intervalIntegrable_log_one_sub_lam_div hlam ha hab)

private lemma integral_Ioo_log_one_sub_lam_div {lam a b : ℝ} (hlam : 0 < lam)
    (ha : lam ≤ a) (hab : a ≤ b) :
    (∫ x in Set.Ioo a b, Real.log (1 - lam / x) / x) =
      realDilog (lam / b) - realDilog (lam / a) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ realDilog (lam / x)) (Set.Icc a b) :=
    continuousOn_realDilog.comp
      (continuousOn_const.div continuousOn_id fun x (hx : x ∈ Set.Icc a b) ↦
        (hlam.trans_le (ha.trans hx.1)).ne')
      fun x (hx : x ∈ Set.Icc a b) ↦
        ⟨div_nonneg hlam.le (hlam.trans_le (ha.trans hx.1)).le,
          (div_le_one (hlam.trans_le (ha.trans hx.1))).mpr (ha.trans hx.1)⟩
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ realDilog (lam / t)) (Real.log (1 - lam / x) / x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hlam.trans (ha.trans_lt hx.1)
    have hd := (hasDerivAt_realDilog (div_pos hlam hx_pos)
      ((div_lt_one hx_pos).mpr (ha.trans_lt hx.1))).comp x
      ((hasDerivAt_const x lam).div (hasDerivAt_id x) hx_pos.ne')
    refine hd.congr_deriv ?_
    field_simp [hx_pos.ne', hlam.ne']; ring
  rw [integral_Ioo_eq_of_ftc hab hcont hderiv
    (intervalIntegrable_log_one_sub_lam_div hlam ha hab)]

end DensityCalculus

/-! ### Lemma 5.5: Exact Formula for the Additive Real Density $J(\lambda)$ -/

section AddRealDensityFormula

private lemma addKernel_bound_helper {lam α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ max 0 (min β lam - max 0 (lam - α)) ∧
      max 0 (min β lam - max 0 (lam - α)) ≤ min α β :=
  ⟨le_max_left _ _, max_le (le_min hα.le hβ.le)
    (le_min (by linarith [min_le_right β lam, le_max_right (0 : ℝ) (lam - α)])
      (by linarith [min_le_left β lam, le_max_left (0 : ℝ) (lam - α)]))⟩

private lemma addRealDensity_eq_of_Ioc_zero_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    addRealDensity lam =
      lam * ((Real.log lam) ^ 2 - 2 * Real.log lam + 2 - (riemannZeta 2).re) := by
  rw [addRealDensity_def]
  simp_rw [volume_real_Ioc_inter_sub_Ioc]
  let g : ℝ → ℝ := fun α ↦ ∫ β in Set.Ioo (0 : ℝ) 1,
    max 0 (min β lam - max 0 (lam - α)) / (α * β)
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    integrableOn_Ioo_sq_of_le_min (by fun_prop) fun _ _ ha hb ↦ addKernel_bound_helper ha hb
  change ∫ α in Set.Ioo (0 : ℝ) 1, g α = _
  rw [integral_Ioo_split_point h0.le h1 hg_int]
  have hI1 : (∫ α in Set.Ioo lam 1, g α) = lam * ((Real.log lam) ^ 2 - Real.log lam) := by
    have hpt : ∀ α ∈ Set.Ioo lam 1, g α = lam * (1 - Real.log lam) * α⁻¹ := fun α hα ↦ by
      dsimp only [g]
      have hint_b : IntegrableOn
          (fun β : ℝ ↦ max 0 (min β lam - max 0 (lam - α)) / (α * β)) (Set.Ioo 0 1) := by
        refine IntegrableOn.of_bound measure_Ioo_lt_top
          (aestronglyMeasurable_div_mul (by fun_prop) α _) α⁻¹
          (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦ ?_)
        have h0le : 0 ≤ max 0 (min β lam - max 0 (lam - α)) := le_max_left _ _
        have hle_b : max 0 (min β lam - max 0 (lam - α)) ≤ β :=
          max_le hβ.1.le (by linarith [min_le_left β lam, le_max_left (0 : ℝ) (lam - α)])
        rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos (h0.trans hα.1) hβ.1).le)]
        exact (div_le_div_of_nonneg_right hle_b (mul_pos (h0.trans hα.1) hβ.1).le).trans_eq
          (by field_simp [(h0.trans hα.1).ne', hβ.1.ne'])
      rw [integral_Ioo_split_point h0.le h1 hint_b]
      have hmax0 : max (0 : ℝ) (lam - α) = 0 := max_eq_left (by linarith [hα.1])
      have hb1 : (∫ β in Set.Ioo (0 : ℝ) lam,
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) = lam * α⁻¹ := by
        have hcongr : (∫ β in Set.Ioo (0 : ℝ) lam,
            max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
            ∫ _ in Set.Ioo (0 : ℝ) lam, α⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
          rw [min_eq_left hβ.2.le, hmax0, sub_zero, max_eq_right hβ.1.le]
          field_simp [(h0.trans hα.1).ne', hβ.1.ne']
        rw [hcongr, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal h0.le]
      have hb2 : (∫ β in Set.Ioo lam 1,
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) = -lam * Real.log lam * α⁻¹ := by
        have hcongr : (∫ β in Set.Ioo lam 1,
            max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
            ∫ β in Set.Ioo lam 1, (lam * α⁻¹) * β⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
          rw [min_eq_right hβ.1.le, hmax0, sub_zero, max_eq_right h0.le]
          field_simp [(h0.trans hα.1).ne', (h0.trans hβ.1).ne']
        rw [hcongr, integral_const_mul, integral_Ioo_inv h0 h1, Real.log_one, zero_sub]
        ring
      rw [hb1, hb2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, integral_Ioo_inv h0 h1,
      Real.log_one, zero_sub]
    ring
  have hI2 : (∫ α in Set.Ioo (0 : ℝ) lam, g α) =
      2 * lam - lam * Real.log lam - lam * (riemannZeta 2).re := by
    have hpt : ∀ α ∈ Set.Ioo (0 : ℝ) lam,
        g α = 1 - Real.log (lam - α) + lam * (Real.log (1 - α / lam) / α) := fun α hα ↦ by
      dsimp only [g]
      have hlam_a : 0 < lam - α := by linarith [hα.2]
      have hint_b : IntegrableOn
          (fun β : ℝ ↦ max 0 (min β lam - max 0 (lam - α)) / (α * β)) (Set.Ioo 0 1) := by
        refine IntegrableOn.of_bound measure_Ioo_lt_top
          (aestronglyMeasurable_div_mul (by fun_prop) α _) α⁻¹
          (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦ ?_)
        have h0le : 0 ≤ max 0 (min β lam - max 0 (lam - α)) := le_max_left _ _
        have hle_b : max 0 (min β lam - max 0 (lam - α)) ≤ β :=
          max_le hβ.1.le (by linarith [min_le_left β lam, le_max_left (0 : ℝ) (lam - α)])
        rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos hα.1 hβ.1).le)]
        exact (div_le_div_of_nonneg_right hle_b (mul_pos hα.1 hβ.1).le).trans_eq
          (by field_simp [hα.1.ne', hβ.1.ne'])
      rw [integral_Ioo_split_point hlam_a.le (by linarith [hα.1]) hint_b,
        integral_Ioo_split_point (by linarith [hα.1]) h1
          (hint_b.mono_set (Set.Ioo_subset_Ioo_left hlam_a.le))]
      have hb0 : (∫ β in Set.Ioo (0 : ℝ) (lam - α),
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ by
          rw [max_eq_left (by linarith [min_le_left β lam, le_max_right (0 : ℝ) (lam - α), hβ.2]),
            zero_div]
      have hb1 : (∫ β in Set.Ioo (lam - α) lam,
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
          1 - (lam / α - 1) * (Real.log lam - Real.log (lam - α)) := by
        have hcongr : (∫ β in Set.Ioo (lam - α) lam,
            max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
            ∫ β in Set.Ioo (lam - α) lam, (α⁻¹ - ((lam - α) / α) * β⁻¹) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
          rw [min_eq_left hβ.2.le, max_eq_right hlam_a.le, max_eq_right (by linarith [hβ.1])]
          field_simp [hα.1.ne', (hlam_a.trans hβ.1).ne']
        have hint_1 : IntegrableOn (fun _ : ℝ ↦ α⁻¹) (Set.Ioo (lam - α) lam) :=
          integrableOn_const (by simp [Real.volume_Ioo])
        have hint_2 : IntegrableOn (fun β : ℝ ↦ ((lam - α) / α) * β⁻¹)
            (Set.Ioo (lam - α) lam) :=
          ((integrableOn_inv_Ioo (eta := lam - α) hlam_a (by linarith [hα.1, h1])).mono_set
            (Set.Ioo_subset_Ioo_right h1)).const_mul ((lam - α) / α)
        rw [hcongr, integral_sub hint_1 hint_2, setIntegral_const, smul_eq_mul,
          MeasureTheory.measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith [hα.1]),
          integral_const_mul, integral_Ioo_inv hlam_a (by linarith [hα.1])]
        have h1' : (lam - (lam - α)) * α⁻¹ = 1 := by field_simp [hα.1.ne']; ring
        have h2' : (lam - α) / α = lam / α - 1 := by field_simp [hα.1.ne']
        rw [h1', h2']
      have hb2 : (∫ β in Set.Ioo lam 1,
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) = -Real.log lam := by
        have hcongr : (∫ β in Set.Ioo lam 1,
            max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
            ∫ β in Set.Ioo lam 1, β⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
          rw [min_eq_right hβ.1.le, max_eq_right hlam_a.le, sub_sub_cancel,
            max_eq_right hα.1.le]
          field_simp [hα.1.ne', (h0.trans hβ.1).ne']
        rw [hcongr, integral_Ioo_inv h0 h1, Real.log_one, zero_sub]
      rw [hb0, zero_add, hb1, hb2]
      have hlog_sub : Real.log (lam - α) = Real.log lam + Real.log (1 - α / lam) := by
        have heq : lam - α = lam * (1 - α / lam) := by field_simp [h0.ne']
        rw [heq, Real.log_mul h0.ne' (by
          rw [sub_ne_zero]; exact ne_of_gt ((div_lt_one h0).mpr hα.2))]
      rw [hlog_sub]; field_simp [hα.1.ne']; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]
    have hi1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 lam) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hi2 : IntegrableOn (fun α : ℝ ↦ Real.log (lam - α)) (Set.Ioo 0 lam) := by
      have hiv : IntervalIntegrable (fun α : ℝ ↦ Real.log (lam - α)) volume 0 lam := by
        simpa using
          (intervalIntegral.intervalIntegrable_log' (a := lam - 0) (b := lam - lam)).comp_sub_left
            lam
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le).mp hiv
    have hi12 : IntegrableOn (fun α : ℝ ↦ 1 - Real.log (lam - α)) (Set.Ioo 0 lam) :=
      hi1.sub hi2
    have hi3 : IntegrableOn (fun α : ℝ ↦ lam * (Real.log (1 - α / lam) / α)) (Set.Ioo 0 lam) :=
      (integrableOn_Ioo_log_one_sub_div_div h0 le_rfl h0.le le_rfl).const_mul lam
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal h0.le,
      integral_Ioo_log_sub_left h0.le le_rfl,
      integral_Ioo_log_one_sub_div_div h0 le_rfl h0.le le_rfl,
      zero_div, div_self h0.ne', realDilog_zero, realDilog_one]
    simp only [sub_self, zero_mul, sub_zero, neg_zero]
    ring
  rw [hI1, hI2]; ring

/-- Closed-form evaluation of $J(\lambda)$ for $\lambda \in (0, 1)$. -/
theorem addRealDensity_eq_of_mem_Ioo {lam : ℝ} (h : lam ∈ Set.Ioo 0 1) :
    addRealDensity lam =
      lam * ((Real.log lam) ^ 2 - 2 * Real.log lam + 2 - (riemannZeta 2).re) :=
  addRealDensity_eq_of_Ioc_zero_one h.1 h.2.le

/-- Special value $J(1) = 2 - \zeta(2)$. -/
theorem addRealDensity_one : addRealDensity 1 = 2 - (riemannZeta 2).re := by
  have h := addRealDensity_eq_of_Ioc_zero_one zero_lt_one le_rfl
  simpa using h

/-- Closed-form evaluation of $J(\lambda)$ for $\lambda \in (1, 2)$. -/
theorem addRealDensity_eq_of_mem_Ioo_one_two {lam : ℝ} (h : lam ∈ Set.Ioo 1 2) :
    addRealDensity lam =
      2 + 2 * (lam - 1) * (Real.log (lam - 1) - 1) +
        lam * ((riemannZeta 2).re - (Real.log lam) ^ 2 - 2 * realDilog (1 / lam)) := by
  rw [addRealDensity_def]
  simp_rw [volume_real_Ioc_inter_sub_Ioc]
  have hlam0 : 0 < lam := zero_lt_one.trans h.1
  have hlm1_pos : 0 < lam - 1 := by linarith [h.1]
  have hlm1_lt1 : lam - 1 < 1 := by linarith [h.2]
  let g : ℝ → ℝ := fun α ↦ ∫ β in Set.Ioo (0 : ℝ) 1,
    max 0 (min β lam - max 0 (lam - α)) / (α * β)
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    integrableOn_Ioo_sq_of_le_min (by fun_prop) fun _ _ ha hb ↦ addKernel_bound_helper ha hb
  change ∫ α in Set.Ioo (0 : ℝ) 1, g α = _
  rw [integral_Ioo_split_point hlm1_pos.le hlm1_lt1.le hg_int]
  have hI0 : (∫ α in Set.Ioo (0 : ℝ) (lam - 1), g α) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦
      setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ by
        rw [max_eq_left
          (by linarith [min_le_left β lam, le_max_right (0 : ℝ) (lam - α), hα.2, hβ.2]), zero_div]
  have hpt : ∀ α ∈ Set.Ioo (lam - 1) 1,
      g α = 1 - (lam - 1) * α⁻¹ - Real.log (lam - α) +
        lam * (Real.log lam * α⁻¹ + Real.log (1 - α / lam) / α) := fun α hα ↦ by
    dsimp only [g]
    have hα_pos : 0 < α := hlm1_pos.trans hα.1
    have hlam_a : 0 < lam - α := by linarith [hα.2]
    have hlam_a1 : lam - α < 1 := by linarith [hα.1]
    have hint_b : IntegrableOn
        (fun β : ℝ ↦ max 0 (min β lam - max 0 (lam - α)) / (α * β)) (Set.Ioo 0 1) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (aestronglyMeasurable_div_mul (by fun_prop) α _) α⁻¹
        (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦ ?_)
      have h0le : 0 ≤ max 0 (min β lam - max 0 (lam - α)) := le_max_left _ _
      have hle_b : max 0 (min β lam - max 0 (lam - α)) ≤ β :=
        max_le hβ.1.le (by linarith [min_le_left β lam, le_max_left (0 : ℝ) (lam - α)])
      rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos hα_pos hβ.1).le)]
      exact (div_le_div_of_nonneg_right hle_b (mul_pos hα_pos hβ.1).le).trans_eq
        (by field_simp [hα_pos.ne', hβ.1.ne'])
    rw [integral_Ioo_split_point hlam_a.le hlam_a1.le hint_b]
    have hb0 : (∫ β in Set.Ioo (0 : ℝ) (lam - α),
        max 0 (min β lam - max 0 (lam - α)) / (α * β)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun β hβ ↦ by
        rw [max_eq_left (by linarith [min_le_left β lam, le_max_right (0 : ℝ) (lam - α), hβ.2]),
          zero_div]
    have hb1 : (∫ β in Set.Ioo (lam - α) 1,
        max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
        (1 - (lam - α)) * α⁻¹ + ((lam - α) / α) * Real.log (lam - α) := by
      have hcongr : (∫ β in Set.Ioo (lam - α) 1,
          max 0 (min β lam - max 0 (lam - α)) / (α * β)) =
          ∫ β in Set.Ioo (lam - α) 1, (α⁻¹ - ((lam - α) / α) * β⁻¹) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
        rw [min_eq_left (by linarith [hβ.2, h.1]), max_eq_right hlam_a.le,
          max_eq_right (by linarith [hβ.1])]
        field_simp [hα_pos.ne', (hlam_a.trans hβ.1).ne']
      have hint_1 : IntegrableOn (fun _ : ℝ ↦ α⁻¹) (Set.Ioo (lam - α) 1) :=
        integrableOn_const (by simp [Real.volume_Ioo])
      have hint_2 : IntegrableOn (fun β : ℝ ↦ ((lam - α) / α) * β⁻¹)
          (Set.Ioo (lam - α) 1) :=
        (integrableOn_inv_Ioo hlam_a hlam_a1.le).const_mul ((lam - α) / α)
      rw [hcongr, integral_sub hint_1 hint_2, setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlam_a1.le),
        integral_const_mul, integral_Ioo_inv hlam_a hlam_a1.le, Real.log_one, zero_sub]
      ring
    rw [hb0, zero_add, hb1]
    have hlog_sub : Real.log (lam - α) = Real.log lam + Real.log (1 - α / lam) := by
      have heq : lam - α = lam * (1 - α / lam) := by field_simp [hlam0.ne']
      rw [heq, Real.log_mul hlam0.ne' (by
        rw [sub_ne_zero]; exact ne_of_gt ((div_lt_one hlam0).mpr (by linarith [hα.2, h.1])))]
    have hcoeff : (lam - α) / α = lam / α - 1 := by field_simp [hα_pos.ne']
    rw [hcoeff, sub_mul, one_mul, hlog_sub]; field_simp [hα_pos.ne']; ring
  rw [hI0, zero_add, setIntegral_congr_fun measurableSet_Ioo hpt]
  have hi1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (lam - 1) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hi2 : IntegrableOn (fun α : ℝ ↦ (lam - 1) * α⁻¹) (Set.Ioo (lam - 1) 1) :=
    (integrableOn_inv_Ioo hlm1_pos hlm1_lt1.le).const_mul (lam - 1)
  have hi3 : IntegrableOn (fun α : ℝ ↦ Real.log (lam - α)) (Set.Ioo (lam - 1) 1) := by
    have hiv : IntervalIntegrable (fun α : ℝ ↦ Real.log (lam - α)) volume (lam - 1) 1 := by
      simpa using
        (intervalIntegral.intervalIntegrable_log' (a := lam - (lam - 1))
          (b := lam - 1)).comp_sub_left lam
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlm1_lt1.le).mp hiv
  have h4b : IntegrableOn (fun α : ℝ ↦ Real.log (1 - α / lam) / α) (Set.Ioo (lam - 1) 1) :=
    integrableOn_Ioo_log_one_sub_div_div hlam0 hlm1_pos.le hlm1_lt1.le h.1.le
  have h4a : IntegrableOn (fun α : ℝ ↦ Real.log lam * α⁻¹) (Set.Ioo (lam - 1) 1) :=
    (integrableOn_inv_Ioo hlm1_pos hlm1_lt1.le).const_mul (Real.log lam)
  have hi12 : IntegrableOn (fun α : ℝ ↦ 1 - (lam - 1) * α⁻¹) (Set.Ioo (lam - 1) 1) :=
    hi1.sub hi2
  have hi123 : IntegrableOn (fun α : ℝ ↦ 1 - (lam - 1) * α⁻¹ - Real.log (lam - α))
      (Set.Ioo (lam - 1) 1) := hi12.sub hi3
  have h4ab : IntegrableOn (fun α : ℝ ↦ Real.log lam * α⁻¹ + Real.log (1 - α / lam) / α)
      (Set.Ioo (lam - 1) 1) := h4a.add h4b
  rw [integral_add hi123 (h4ab.const_mul lam),
    integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_add h4a h4b, integral_const_mul,
    setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlm1_lt1.le),
    integral_Ioo_inv hlm1_pos hlm1_lt1.le,
    integral_Ioo_log_sub_left hlm1_lt1.le (by linarith),
    integral_Ioo_log_one_sub_div_div hlam0 hlm1_pos.le hlm1_lt1.le h.1.le]
  have href := realDilog_add_one_sub (x := 1 / lam)
    ⟨div_nonneg zero_le_one hlam0.le, (div_le_one hlam0).mpr h.1.le⟩
  have h1_sub : 1 - 1 / lam = (lam - 1) / lam := by field_simp [hlam0.ne']
  rw [h1_sub] at href
  have hlog_inv : Real.log (1 / lam) = -Real.log lam := log_one_div lam
  have hlog_div : Real.log ((lam - 1) / lam) = Real.log (lam - 1) - Real.log lam :=
    Real.log_div hlm1_pos.ne' hlam0.ne'
  rw [hlog_inv, hlog_div] at href
  simp only [Real.log_one, zero_sub, sub_sub_cancel]
  linear_combination lam * href

/-- Vanishing $J(\lambda) = 0$ outside $(0, 2)$. -/
theorem addRealDensity_eq_zero_of_not_mem_Ioo {lam : ℝ} (h : lam ∉ Set.Ioo 0 2) :
    addRealDensity lam = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with hle0 | hge2
  · exact addRealDensity_eq_zero_of_le_zero hle0
  · exact addRealDensity_eq_zero_of_two_le hge2

/-- Strict positivity $0 < J(\lambda)$ for all $\lambda \in (0, 2)$. -/
theorem addRealDensity_pos_of_mem_Ioo {lam : ℝ} (h : lam ∈ Set.Ioo 0 2) :
    0 < addRealDensity lam := by
  rw [addRealDensity_def]
  simp_rw [volume_real_Ioc_inter_sub_Ioc]
  let c : ℝ := lam / 2
  have hc0 : 0 < c := half_pos h.1
  have hc1 : c < 1 := by dsimp only [c]; linarith [h.2]
  let d : ℝ := (1 - c) / 2
  have hd0 : 0 < d := half_pos (by linarith)
  let a : ℝ := c + d
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by dsimp only [a, d]; linarith
  let δ : ℝ := min d c
  have hδ0 : 0 < δ := lt_min hd0 hc0
  have hδ_le_d : δ ≤ d := min_le_left d c
  have hδ_le_c : δ ≤ c := min_le_right d c
  have ha_eq : a = c + d := rfl
  have h2c : 2 * c = lam := by dsimp only [c]; ring
  have hint : Integrable (fun p : ℝ × ℝ ↦
      max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2))
      ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) :=
    integrable_Ioo_prod_of_le_min (by fun_prop) fun _ _ ha hb ↦ addKernel_bound_helper ha hb
  rw [← integral_prod (fun p : ℝ × ℝ ↦ max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2))
    hint, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsub : Set.Ioo a 1 ×ˢ Set.Ioo a 1 ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 :=
    Set.prod_mono (Set.Ioo_subset_Ioo_left ha0.le) (Set.Ioo_subset_Ioo_left ha0.le)
  have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦
      max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2)) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmono1 : δ * ((1 - a) * (1 - a)) ≤
      ∫ p in Set.Ioo a 1 ×ˢ Set.Ioo a 1,
        max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2) := by
    have hconst : (∫ _ in Set.Ioo a 1 ×ˢ Set.Ioo a 1, δ) = δ * ((1 - a) * (1 - a)) := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioo, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha1.le)]
      ring
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne))
      (hint_on.mono_set hsub)
      (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_
    dsimp only at hα hβ ⊢
    have hmin_ge : c + δ ≤ min β lam :=
      le_min (by linarith [hβ.1, ha_eq, hδ_le_d]) (by linarith [h2c, hδ_le_c])
    have hmax_le : max 0 (lam - α) ≤ c :=
      max_le hc0.le (by linarith [hα.1, ha_eq, hd0, h2c])
    have hnum : δ ≤ max 0 (min β lam - max 0 (lam - α)) :=
      le_trans (by linarith) (le_max_right _ _)
    have hden : α * β ≤ 1 := by nlinarith [ha0.trans hα.1, hα.2, ha0.trans hβ.1, hβ.2]
    calc δ = δ / 1 := (div_one δ).symm
      _ ≤ max 0 (min β lam - max 0 (lam - α)) / (α * β) :=
          div_le_div₀ (le_max_left _ _) hnum (mul_pos (ha0.trans hα.1) (ha0.trans hβ.1)) hden
  have hmono2 : (∫ p in Set.Ioo a 1 ×ˢ Set.Ioo a 1,
        max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2)) ≤
      ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1,
        max 0 (min p.2 lam - max 0 (lam - p.1)) / (p.1 * p.2) := by
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_mono_of_nonneg (ae_of_all _ fun p ↦ by
      simp only [Set.indicator_apply]; split_ifs with hp
      · exact div_nonneg (le_max_left _ _)
          (mul_nonneg (ha0.trans hp.1.1).le (ha0.trans hp.2.1).le)
      · exact le_rfl)
      (hint_on.integrable_indicator (measurableSet_Ioo.prod measurableSet_Ioo))
      (ae_of_all _ fun p ↦ ?_)
    simp only [Set.indicator_apply]
    by_cases h1 : p ∈ Set.Ioo a 1 ×ˢ Set.Ioo a 1 <;>
      by_cases h2 : p ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 <;>
      simp only [h1, h2, ↓reduceIte, le_rfl]
    · exact False.elim (h2 (hsub h1))
    · exact div_nonneg (le_max_left _ _) (mul_nonneg h2.1.1.le h2.2.1.le)
  have hpos_prod : 0 < δ * ((1 - a) * (1 - a)) :=
    mul_pos hδ0 (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr ha1))
  linarith

/-- Counterexample at $\lambda = 1/2$ showing $J(1/2)$ differs from the unrescaled
dilogarithm formula
(where $-\mathrm{Li}_2(\lambda)$ appears instead of $-\zeta(2)$). -/
theorem not_addRealDensity_half_eq_paper :
    addRealDensity (1 / 2) ≠
      (1 / 2 : ℝ) * ((Real.log (1 / 2)) ^ 2 - 2 * Real.log (1 / 2) + 2 - realDilog (1 / 2)) := by
  rw [addRealDensity_eq_of_mem_Ioo (by constructor <;> norm_num), realDilog_half]
  have hpi : 0 < (riemannZeta 2).re := re_riemannZeta_two_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog
  intro heq
  linarith

end AddRealDensityFormula

/-! ### Lemma 5.6: Exact Formula for the Difference Real Density $K(\lambda)$ -/

section DiffRealDensityFormula

/-- Special value $K(0) = 2$. -/
theorem diffRealDensity_zero : diffRealDensity 0 = 2 := by
  rw [diffRealDensity_def]
  simp_rw [volume_real_Icc_inter_Icc]
  have hpt : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (∫ β in Set.Ioo (0 : ℝ) 1, max 0 (min α (β + 0) - max 0 0) / (α * β)) =
        1 - Real.log α := fun α hα ↦ by
    have hint_b : IntegrableOn
        (fun β : ℝ ↦ max 0 (min α (β + 0) - max 0 0) / (α * β)) (Set.Ioo 0 1) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (aestronglyMeasurable_div_mul (by fun_prop) α _) α⁻¹
        (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦ ?_)
      have h0le : 0 ≤ max 0 (min α (β + 0) - max 0 0) := le_max_left _ _
      have hle_b : max 0 (min α (β + 0) - max 0 0) ≤ β :=
        max_le hβ.1.le (by linarith [min_le_right α (β + 0), le_max_left (0 : ℝ) 0])
      rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos hα.1 hβ.1).le)]
      exact (div_le_div_of_nonneg_right hle_b (mul_pos hα.1 hβ.1).le).trans_eq
        (by field_simp [hα.1.ne', hβ.1.ne'])
    rw [integral_Ioo_split_point hα.1.le hα.2.le hint_b]
    have hb1 : (∫ β in Set.Ioo (0 : ℝ) α,
        max 0 (min α (β + 0) - max 0 0) / (α * β)) = 1 := by
      have hcongr : (∫ β in Set.Ioo (0 : ℝ) α,
          max 0 (min α (β + 0) - max 0 0) / (α * β)) =
          ∫ _ in Set.Ioo (0 : ℝ) α, α⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
        rw [add_zero, max_self, sub_zero, min_eq_right hβ.2.le, max_eq_right hβ.1.le]
        field_simp [hα.1.ne', hβ.1.ne']
      rw [hcongr, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal hα.1.le, mul_inv_cancel₀ hα.1.ne']
    have hb2 : (∫ β in Set.Ioo α 1,
        max 0 (min α (β + 0) - max 0 0) / (α * β)) = -Real.log α := by
      have hcongr : (∫ β in Set.Ioo α 1,
          max 0 (min α (β + 0) - max 0 0) / (α * β)) =
          ∫ β in Set.Ioo α 1, β⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
        rw [add_zero, max_self, sub_zero, min_eq_left hβ.1.le, max_eq_right hα.1.le]
        field_simp [hα.1.ne', (hα.1.trans hβ.1).ne']
      rw [hcongr, integral_Ioo_inv hα.1 hα.2.le, Real.log_one, zero_sub]
    rw [hb1, hb2]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_sub (integrableOn_const (by simp [Real.volume_Ioo]))
      (integrableOn_log_Ioo zero_le_one),
    setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, integral_Ioo_log le_rfl zero_le_one]
  simp only [Real.log_one, mul_zero, zero_sub]
  ring

private lemma diffRealDensity_eq_of_mem_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    diffRealDensity lam =
      lam * (realDilog lam - (riemannZeta 2).re - (1 / 2 : ℝ) * (Real.log lam) ^ 2) +
        lam * Real.log lam + (1 - lam) * (-Real.log (1 - lam) + 2) := by
  rw [diffRealDensity_def]
  simp_rw [volume_real_Icc_inter_Icc]
  let g : ℝ → ℝ := fun α ↦ ∫ β in Set.Ioo (0 : ℝ) 1,
    max 0 (min α (β + lam) - max 0 lam) / (α * β)
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    integrableOn_Ioo_sq_of_le_min (by fun_prop) fun α β hα hβ ↦
      ⟨le_max_left _ _, max_le (le_min hα.le hβ.le)
        (le_min (by linarith [min_le_left α (β + lam), le_max_left (0 : ℝ) lam])
          (by linarith [min_le_right α (β + lam), le_max_right (0 : ℝ) lam]))⟩
  change ∫ α in Set.Ioo (0 : ℝ) 1, g α = _
  rw [integral_Ioo_split_point h0.le h1.le hg_int]
  have hI0 : (∫ α in Set.Ioo (0 : ℝ) lam, g α) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦
      setIntegral_eq_zero_of_forall_eq_zero fun β _ ↦ by
        rw [max_eq_left (by linarith [min_le_left α (β + lam), le_max_right (0 : ℝ) lam, hα.2]),
          zero_div]
  have hpt : ∀ α ∈ Set.Ioo lam 1,
      g α = 1 - lam * α⁻¹ - Real.log (α - lam) +
        lam * (Real.log α / α + Real.log (1 - lam / α) / α) := fun α hα ↦ by
    dsimp only [g]
    have hα_pos : 0 < α := h0.trans hα.1
    have ha_lam : 0 < α - lam := by linarith [hα.1]
    have ha_lam1 : α - lam < 1 := by linarith [hα.2]
    have hint_b : IntegrableOn
        (fun β : ℝ ↦ max 0 (min α (β + lam) - max 0 lam) / (α * β)) (Set.Ioo 0 1) := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top
        (aestronglyMeasurable_div_mul (by fun_prop) α _) α⁻¹
        (ae_restrict_of_forall_mem measurableSet_Ioo fun β hβ ↦ ?_)
      have h0le : 0 ≤ max 0 (min α (β + lam) - max 0 lam) := le_max_left _ _
      have hle_b : max 0 (min α (β + lam) - max 0 lam) ≤ β :=
        max_le hβ.1.le (by linarith [min_le_right α (β + lam), le_max_right (0 : ℝ) lam])
      rw [Real.norm_of_nonneg (div_nonneg h0le (mul_pos hα_pos hβ.1).le)]
      exact (div_le_div_of_nonneg_right hle_b (mul_pos hα_pos hβ.1).le).trans_eq
        (by field_simp [hα_pos.ne', hβ.1.ne'])
    rw [integral_Ioo_split_point ha_lam.le ha_lam1.le hint_b]
    have hb1 : (∫ β in Set.Ioo (0 : ℝ) (α - lam),
        max 0 (min α (β + lam) - max 0 lam) / (α * β)) = 1 - lam * α⁻¹ := by
      have hcongr : (∫ β in Set.Ioo (0 : ℝ) (α - lam),
          max 0 (min α (β + lam) - max 0 lam) / (α * β)) =
          ∫ _ in Set.Ioo (0 : ℝ) (α - lam), α⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
        rw [min_eq_right (by linarith [hβ.2]), max_eq_right h0.le,
          add_sub_cancel_right, max_eq_right hβ.1.le]
        field_simp [hα_pos.ne', hβ.1.ne']
      rw [hcongr, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal ha_lam.le]
      field_simp [hα_pos.ne']
    have hb2 : (∫ β in Set.Ioo (α - lam) 1,
        max 0 (min α (β + lam) - max 0 lam) / (α * β)) =
        -(1 - lam * α⁻¹) * Real.log (α - lam) := by
      have hcongr : (∫ β in Set.Ioo (α - lam) 1,
          max 0 (min α (β + lam) - max 0 lam) / (α * β)) =
          ∫ β in Set.Ioo (α - lam) 1, ((α - lam) / α) * β⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun β hβ ↦ ?_
        rw [min_eq_left (by linarith [hβ.1]), max_eq_right h0.le, max_eq_right ha_lam.le]
        field_simp [hα_pos.ne', (ha_lam.trans hβ.1).ne']
      rw [hcongr, integral_const_mul, integral_Ioo_inv ha_lam ha_lam1.le, Real.log_one, zero_sub]
      have hcoeff : (α - lam) / α = 1 - lam * α⁻¹ := by field_simp [hα_pos.ne']
      rw [hcoeff]; ring
    rw [hb1, hb2]
    have hlog_sub : Real.log (α - lam) = Real.log α + Real.log (1 - lam / α) := by
      have heq : α - lam = α * (1 - lam / α) := by field_simp [hα_pos.ne']
      rw [heq, Real.log_mul hα_pos.ne' (by
        rw [sub_ne_zero]; exact ne_of_gt ((div_lt_one hα_pos).mpr hα.1))]
    rw [hlog_sub]; ring
  rw [hI0, zero_add, setIntegral_congr_fun measurableSet_Ioo hpt]
  have hi1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo lam 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hi2 : IntegrableOn (fun α : ℝ ↦ lam * α⁻¹) (Set.Ioo lam 1) :=
    (integrableOn_inv_Ioo h0 h1.le).const_mul lam
  have hi3 : IntegrableOn (fun α : ℝ ↦ Real.log (α - lam)) (Set.Ioo lam 1) := by
    have hiv : IntervalIntegrable (fun α : ℝ ↦ Real.log (α - lam)) volume lam 1 := by
      simpa using
        (intervalIntegral.intervalIntegrable_log' (a := lam - lam)
          (b := 1 - lam)).comp_sub_right lam
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mp hiv
  have hi4a : IntegrableOn (fun α : ℝ ↦ Real.log α / α) (Set.Ioo lam 1) := by
    have hc : ContinuousOn (fun α : ℝ ↦ Real.log α / α) (Set.Icc lam 1) :=
      (Real.continuousOn_log.mono fun α (hα : α ∈ Set.Icc lam 1) ↦
        (h0.trans_le hα.1).ne').div continuousOn_id
        fun α (hα : α ∈ Set.Icc lam 1) ↦ (h0.trans_le hα.1).ne'
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hc.intervalIntegrable_of_Icc h1.le).1
  have hi4b : IntegrableOn (fun α : ℝ ↦ Real.log (1 - lam / α) / α) (Set.Ioo lam 1) :=
    integrableOn_Ioo_log_one_sub_lam_div h0 le_rfl h1.le
  have hi12 : IntegrableOn (fun α : ℝ ↦ 1 - lam * α⁻¹) (Set.Ioo lam 1) := hi1.sub hi2
  have hi123 : IntegrableOn (fun α : ℝ ↦ 1 - lam * α⁻¹ - Real.log (α - lam))
      (Set.Ioo lam 1) := hi12.sub hi3
  have hi4ab : IntegrableOn (fun α : ℝ ↦ Real.log α / α + Real.log (1 - lam / α) / α)
      (Set.Ioo lam 1) := hi4a.add hi4b
  rw [integral_add hi123 (hi4ab.const_mul lam),
    integral_sub hi12 hi3, integral_sub hi1 hi2, integral_const_mul,
    integral_const_mul, integral_add hi4a hi4b,
    setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le),
    integral_Ioo_inv h0 h1.le,
    integral_Ioo_log_sub_right le_rfl h1.le,
    integral_Ioo_log_div_self h0 h1.le,
    integral_Ioo_log_one_sub_lam_div h0 le_rfl h1.le,
    div_one, div_self h0.ne', realDilog_one]
  simp only [Real.log_one, sub_self, zero_mul, sub_zero, zero_sub]
  ring

/-- Closed-form evaluation of $K(\lambda)$ for $0 < |\lambda| < 1$. -/
theorem diffRealDensity_eq_of_abs_mem_Ioo {lam : ℝ} (h0 : lam ≠ 0) (h1 : |lam| < 1) :
    diffRealDensity lam =
      |lam| * (realDilog |lam| - (riemannZeta 2).re - (1 / 2 : ℝ) * (Real.log |lam|) ^ 2) +
        |lam| * Real.log |lam| + (1 - |lam|) * (-Real.log (1 - |lam|) + 2) := by
  rcases lt_trichotomy lam 0 with hn | rfl | hp
  · rw [← diffRealDensity_neg, abs_of_neg hn]
    exact diffRealDensity_eq_of_mem_Ioo (neg_pos.mpr hn) (by rwa [abs_of_neg hn] at h1)
  · exact False.elim (h0 rfl)
  · rw [abs_of_pos hp]
    exact diffRealDensity_eq_of_mem_Ioo hp (by rwa [abs_of_pos hp] at h1)

/-- Counterexample at $\lambda = 1/2$ refuting the $+\frac{1}{2}\log^2\lambda$ and
$(1-\lambda)\lambda\log\lambda$ expression for $K(\lambda)$. -/
theorem not_diffRealDensity_half_eq_paper :
    diffRealDensity (1 / 2) ≠
      (1 / 2 : ℝ) *
        (realDilog (1 / 2) - (riemannZeta 2).re + (1 / 2 : ℝ) * (Real.log (1 / 2)) ^ 2) +
        (1 - 1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (1 / 2) - Real.log (1 - 1 / 2) + 2) := by
  rw [diffRealDensity_eq_of_abs_mem_Ioo (by norm_num) (by norm_num),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), log_one_div]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog
  intro heq
  linarith

end DiffRealDensityFormula

/-! ### Proposition 1.5 and Lemma 7.1 Boundary Counterexample -/

section SigmaInfFormula

/-- Closed-form evaluation of $\sigma_\infty(\lambda)$ on $(0, 1)$. -/
theorem sigmaInf_eq_of_mem_Ioo {lam : ℝ} (h : lam ∈ Set.Ioo 0 1) :
    sigmaInf lam =
      16 - 8 * lam - 8 * (1 - lam) * Real.log (1 - lam) +
        8 * lam * realDilog lam - 12 * lam * (riemannZeta 2).re := by
  rw [sigmaInf_eq_four_add_eight h.1.le, addRealDensity_eq_of_mem_Ioo h,
    diffRealDensity_eq_of_abs_mem_Ioo h.1.ne' (by rw [abs_of_pos h.1]; exact h.2),
    abs_of_pos h.1]
  ring

/-- Special value $\sigma_\infty(1) = 8 - 4\zeta(2)$. -/
theorem sigmaInf_one : sigmaInf 1 = 8 - 4 * (riemannZeta 2).re := by
  rw [sigmaInf_eq_four_add_eight zero_le_one, addRealDensity_one,
    diffRealDensity_eq_zero_of_one_le_abs (by norm_num)]
  ring

/-- Closed-form evaluation of $\sigma_\infty(\lambda)$ on $(1, 2)$. -/
theorem sigmaInf_eq_of_mem_Ioo_one_two {lam : ℝ} (h : lam ∈ Set.Ioo 1 2) :
    sigmaInf lam =
      8 + 8 * (lam - 1) * (Real.log (lam - 1) - 1) +
        4 * lam * ((riemannZeta 2).re - (Real.log lam) ^ 2 - 2 * realDilog (1 / lam)) := by
  rw [sigmaInf_eq_four_add_eight (zero_le_one.trans h.1.le), addRealDensity_eq_of_mem_Ioo_one_two h,
    diffRealDensity_eq_zero_of_one_le_abs
      (by rw [abs_of_pos (zero_lt_one.trans h.1)]; exact h.1.le)]
  ring

/-- Special value $\sigma_\infty(0) = 16$. -/
theorem sigmaInf_zero : sigmaInf 0 = 16 := by
  rw [sigmaInf_eq_four_add_eight le_rfl, addRealDensity_eq_zero_of_le_zero le_rfl,
    diffRealDensity_zero]
  ring

/-- Strict positivity and upper bound $0 < \sigma_\infty(\lambda) \le 48$ for all
$\lambda \in [0, 2)$. -/
theorem sigmaInf_pos_and_le {lam : ℝ} (h : lam ∈ Set.Ico 0 2) :
    0 < sigmaInf lam ∧ sigmaInf lam ≤ 48 := by
  refine ⟨?_, sigmaInf_le_fortyeight lam⟩
  rcases eq_or_lt_of_le h.1 with rfl | hpos
  · rw [sigmaInf_zero]; norm_num
  · rw [sigmaInf_eq_four_add_eight h.1]
    linarith [addRealDensity_pos_of_mem_Ioo ⟨hpos, h.2⟩, diffRealDensity_nonneg lam]

/-- Counterexample at $\lambda = 1/2$ refuting the uncancelled $\log\lambda$ expression for
$\sigma_\infty(\lambda)$ on $(0, 1)$. -/
theorem not_sigmaInf_half_eq_paper :
    sigmaInf (1 / 2) ≠
      16 - 8 * (1 - 1 / 2 : ℝ) * Real.log (1 - 1 / 2) +
        4 * (1 / 2 : ℝ) * (realDilog (1 / 2) - 2 * (1 + (riemannZeta 2).re) -
          2 * (1 / 2 : ℝ) * Real.log (1 / 2) +
          2 * (1 - 1 / 2 : ℝ) * (Real.log (1 / 2)) ^ 2) := by
  rw [sigmaInf_eq_of_mem_Ioo (by constructor <;> norm_num), realDilog_half, log_one_div]
  have hpi : 0 < (riemannZeta 2).re := re_riemannZeta_two_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog
  intro heq
  linarith

/-- Counterexample showing the $(\log N)^2$ shift bound for $\sigma_\infty$ requires $N \ge 2$:
at $N = 1$, $\lambda = 0$, and
$\Delta = 1$, the right-hand side vanishes ($\log 1 = 0$) whereas
$|\sigma_\infty(1) - \sigma_\infty(0)| = 8 + 4\zeta(2) > 0$. -/
theorem not_sigmaInf_shift_bound_at_one :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      ∀ Δ : ℤ, -(N : ℤ) ^ 2 ≤ Δ → Δ ≤ (N : ℤ) ^ 2 →
        |sigmaInf (lam + (Δ : ℝ) / (N : ℝ) ^ 2) - sigmaInf lam| ≤
          C * ((|(Δ : ℝ)| * (Real.log N) ^ 2) / (N : ℝ) ^ 2) := by
  rintro ⟨C, _, hC⟩
  have h := hC 1 le_rfl 0 ⟨le_rfl, by norm_num⟩ 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, one_pow, div_one, zero_add, Int.cast_one, abs_one,
    Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sigmaInf_one, sigmaInf_zero] at h
  have hpi : 0 < (riemannZeta 2).re := re_riemannZeta_two_pos
  rw [abs_of_neg (by linarith)] at h
  linarith

end SigmaInfFormula

end Papers.arxiv_2605_15434
