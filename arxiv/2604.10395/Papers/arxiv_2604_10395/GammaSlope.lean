module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "A remark on the comparison
   of the sum and the maximum of positive random variables", arXiv:2604.10395,
   https://arxiv.org/abs/2604.10395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic Gamma Slope, Scaling Constants, and Threshold Analysis

This module formalizes the analytic properties of the logarithmic Gamma slope
$h(x) = \frac{\log \Gamma(x + 1)}{x}$ ($x > 0$), the scaling ratio
$C_{\alpha, n} = \frac{\Gamma(n\alpha + 1)^{1/(n\alpha)}}{\Gamma(\alpha + 1)^{1/\alpha}}$,
and the threshold parameter $N(\alpha, \beta)$ from Kazuki Okamura,
"A remark on the comparison of the sum and the maximum of positive random variables"
(`arXiv:2604.10395v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_10395.gammaLogSlope`: the function $h(x) = \log \Gamma(x + 1) / x$, with
  `gammaLogSlope_def`, `gammaLogSlope_one`, `gammaLogSlope_two`, `gammaLogSlope_nat`,
  `gammaLogSlope_pos`, `gammaLogSlope_neg`, `continuousOn_gammaLogSlope`,
  `hasDerivAt_gammaLogSlope`, and `differentiableAt_gammaLogSlope`.
* `Papers.arxiv_2604_10395.strictMonoOn_gammaLogSlope` and
  `Papers.arxiv_2604_10395.strictConvexOn_gammaLogSlope_exp`: strict monotonicity of $h$ on
  $(0, \infty)$ and strict convexity of $g(x) = h(e^x)$ on $\mathbb{R}$.
* `Papers.arxiv_2604_10395.constScale`: the scaling constant $C_{\alpha, n}$, with
  `constScale_def`, `constScale_pos`, `constScale_one_alpha`, `constScale_one_three`,
  `log_constScale`, `one_lt_constScale`, and `constScale_rpow_neg_lt_iff`.
* `Papers.arxiv_2604_10395.slopeRatio`: the normalized increment
  $a_n = (h(n\alpha) - h(\alpha)) / \log n$, with `slopeRatio_lt_one`,
  `log_add_gammaLogSlope_sub_pos`, `tendsto_slopeRatio`, `slopeRatio_strictMonoOn`,
  `strictMono_slopeRatio`, `exists_threshold_beta_lt`, and `thresholdN`.
* `Papers.arxiv_2604_10395.beta_lt_of_le_one`,
  `Papers.arxiv_2604_10395.beta_lt_iff_three_le_of_one_two`: exact threshold remarks for
  $\beta \in (0, 1]$ and $(\alpha, \beta) = (1, 2)$.

## Source correspondence

* `disprove-AV-arXiv-v3.tex`:
  * Section 1 (`h(x)`): `gammaLogSlope`, `gammaLogSlope_def`.
  * Section 1 remarks (lines 107–111): `beta_lt_iff_three_le_of_one_two`, `beta_lt_of_le_one`,
    `log_add_gammaLogSlope_sub_pos`.
  * Section 2 (`C_{α,n}`): `constScale`, `constScale_def`, `constScale_one_alpha`,
    `constScale_one_three`, `log_constScale`, `constScale_rpow_neg_lt_iff`.
  * Lemma `lem:property-digamma` (i)–(ii): `strictMonoOn_gammaLogSlope`,
    `strictConvexOn_gammaLogSlope_exp`.
  * Proposition `prop:h-increase` (i)–(iii): `slopeRatio`, `slopeRatio_lt_one`,
    `tendsto_slopeRatio`, `strictMono_slopeRatio`, `exists_threshold_beta_lt`, `thresholdN`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2604_10395

/-! ### Logarithmic Gamma slope `h(x)` -/

/-- The logarithmic Gamma slope `h(x) = log (Gamma (x + 1)) / x` for `x > 0`
(totalized by division by `0` at `x = 0`). -/
@[expose]
def gammaLogSlope (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1)) / x

/-- Definitional unfolding of `gammaLogSlope`. -/
theorem gammaLogSlope_def (x : ℝ) :
    gammaLogSlope x = Real.log (Real.Gamma (x + 1)) / x :=
  rfl

@[simp, grind =]
theorem gammaLogSlope_one : gammaLogSlope 1 = 0 := by
  simp [gammaLogSlope_def, one_add_one_eq_two]

@[simp, grind =]
theorem gammaLogSlope_two : gammaLogSlope 2 = Real.log 2 / 2 := by
  rw [gammaLogSlope_def, show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

/-- At integers `n : ℕ`, `gammaLogSlope n = log (n!) / n`. -/
theorem gammaLogSlope_nat (n : ℕ) :
    gammaLogSlope n = Real.log (n.factorial : ℝ) / n := by
  rw [gammaLogSlope_def, Real.Gamma_nat_eq_factorial]

private theorem add_one_ne_neg_nat {x : ℝ} (hx : -1 < x) (m : ℕ) : x + 1 ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem add_one_add_nat_ne_zero {x : ℝ} (hx : -1 < x) (k : ℕ) : x + 1 + k ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `gammaLogSlope` is continuous on `(0, ∞)`. -/
theorem continuousOn_gammaLogSlope : ContinuousOn gammaLogSlope (Set.Ioi 0) := by
  have hcont_num : ContinuousOn (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1))) (Set.Ioi 0) := by
    intro x hx
    have hx1 : -1 < x := by linarith [mem_Ioi.mp hx]
    have hd := (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hx1)).comp x
      ((hasDerivAt_id' x).add_const 1)
    exact hd.continuousAt.continuousWithinAt
  exact hcont_num.div continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne'

/-- Explicit derivative of `gammaLogSlope` on `(0, ∞)`. -/
theorem hasDerivAt_gammaLogSlope {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaLogSlope
      ((x * Real.digamma (x + 1) - Real.log (Real.Gamma (x + 1))) / x ^ 2) x := by
  have hx1 : -1 < x := by linarith
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u + 1))) (Real.digamma (x + 1)) x := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hx1)).comp x ((hasDerivAt_id' x).add_const 1)
  have hdiv := hnum.div (hasDerivAt_id' x) hx.ne'
  refine hdiv.congr_deriv ?_
  simp only [mul_one, mul_comm (Real.digamma (x + 1)) x]

/-- `gammaLogSlope` is differentiable at every `x > 0`. -/
theorem differentiableAt_gammaLogSlope {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ gammaLogSlope x :=
  (hasDerivAt_gammaLogSlope hx).differentiableAt

/-! ### Lemma: monotonicity of `h` and strict convexity of `x ↦ h (exp x)` -/

/-- `log (Gamma (x + 1))` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_log_Gamma_add_one :
    StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1))) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.Gamma (x + 1))) (Set.Ici 0) := by
    intro x hx
    have hx1 : -1 < x := by linarith [mem_Ici.mp hx]
    have hd := (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hx1)).comp x
      ((hasDerivAt_id' x).add_const 1)
    exact hd.continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hy_pos : 0 < y := mem_Ioi.mp hy
  have hdx : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u + 1))) (Real.digamma (x + 1)) x := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat (by linarith))).comp x
        ((hasDerivAt_id' x).add_const 1)
  have hdy : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u + 1))) (Real.digamma (y + 1)) y := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat (by linarith))).comp y
        ((hasDerivAt_id' y).add_const 1)
  rw [hdx.deriv, hdy.deriv]
  exact Real.strictMonoOn_digamma_Ioi (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith))
    (by linarith)

/-- `gammaLogSlope` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_gammaLogSlope : StrictMonoOn gammaLogSlope (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsec := strictConvexOn_log_Gamma_add_one.secant_strict_mono (by simp)
    (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) (mem_Ioi.mp hx).ne'
    (mem_Ioi.mp hy).ne' hxy
  simpa only [zero_add, Real.Gamma_one, Real.log_one, sub_zero, gammaLogSlope_def] using hsec

/-- `gammaLogSlope x > 0` for `x > 1`. -/
theorem gammaLogSlope_pos {x : ℝ} (hx : 1 < x) : 0 < gammaLogSlope x := by
  rw [← gammaLogSlope_one]
  exact strictMonoOn_gammaLogSlope zero_lt_one (zero_lt_one.trans hx) hx

/-- `gammaLogSlope x < 0` for `0 < x < 1`. -/
theorem gammaLogSlope_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : gammaLogSlope x < 0 := by
  rw [← gammaLogSlope_one]
  exact strictMonoOn_gammaLogSlope hx0 zero_lt_one hx1

private def rho (t : ℝ) : ℝ := t / (Real.exp t - 1)

private def qFunc (s : ℝ) : ℝ := s * Real.polygamma 1 (s + 1)

private theorem rho_pos {t : ℝ} (ht : 0 < t) : 0 < rho t := by
  have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  exact div_pos ht (sub_pos.mpr hexp)

private theorem rho_lt_one {t : ℝ} (ht : 0 < t) : rho t < 1 := by
  have hexp : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht.ne']
  rw [rho, div_lt_one (by linarith)]
  linarith

private theorem strictAntiOn_rho_Ioi : StrictAntiOn rho (Set.Ioi 0) := by
  have hcont : ContinuousOn rho (Set.Ioi 0) := by
    refine continuousOn_id.div (Real.continuous_exp.continuousOn.sub continuousOn_const) ?_
    intro t ht
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mem_Ioi.mp ht))).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hden : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos)).ne'
  have hd : HasDerivAt rho
      ((1 * (Real.exp t - 1) - t * Real.exp t) / (Real.exp t - 1) ^ 2) t :=
    (hasDerivAt_id' t).div ((Real.hasDerivAt_exp t).sub_const 1) hden
  rw [hd.deriv]
  have hexp_neg : 1 - t < Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne')
  have hmul : (1 - t) * Real.exp t < 1 := by
    have h := mul_lt_mul_of_pos_right hexp_neg (Real.exp_pos t)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hnum : 1 * (Real.exp t - 1) - t * Real.exp t < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero hden)

private theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t) : 0 < ∫ t in Set.Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 :=
      inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

private theorem integrableOn_exp_neg_Ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
    (fun u _ ↦ by simp) measurableSet_Ioi

private theorem integral_exp_neg_Ioi : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
  have h := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) 0
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp
  rw [hcongr, h]
  norm_num

private theorem integrableOn_exp_neg_mul_rho {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * rho (u / s)) (Set.Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ Real.exp (-u) * rho (u / s)) := by
    change Measurable (fun u : ℝ ↦ Real.exp (-u) * ((u / s) / (Real.exp (u / s) - 1)))
    fun_prop
  refine integrableOn_exp_neg_Ioi.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hus : 0 < u / s := div_pos hu hs
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (rho_pos hus))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (rho_lt_one hus).le

private theorem qFunc_eq_integral {s : ℝ} (hs : 0 < s) :
    qFunc s = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * rho (u / s) := by
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * rho (u / s)) 0 hs
  rw [mul_zero, smul_eq_mul] at hscale
  have hpoly := Real.neg_one_pow_mul_polygamma_eq_integral (le_refl 1) (by linarith : 0 < s + 1)
  norm_num only at hpoly
  rw [one_mul] at hpoly
  rw [← hscale, qFunc, hpoly]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [mul_div_cancel_left₀ r hs.ne', rho]
  have h1 : Real.exp r - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)).ne'
  have hrew : Real.exp (-(s + 1) * r) = Real.exp (- (s * r)) * Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1m : 1 - Real.exp (-r) = Real.exp (-r) * (Real.exp r - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [pow_one, hrew, h1m]
  field_simp [h1, (Real.exp_pos (-r)).ne']

private theorem qFunc_zero : qFunc 0 = 0 := by
  simp [qFunc]

private theorem qFunc_pos {s : ℝ} (hs : 0 < s) : 0 < qFunc s := by
  have hp := Real.neg_one_pow_mul_polygamma_pos (m := 1) (le_refl 1) (by linarith : 0 < s + 1)
  norm_num only at hp
  rw [one_mul] at hp
  exact mul_pos hs hp

private theorem qFunc_lt_one {s : ℝ} (hs : 0 < s) : qFunc s < 1 := by
  have hint_diff : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (1 - rho (u / s))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi.sub (integrableOn_exp_neg_mul_rho hs)).congr_fun
      (fun u _ ↦ by dsimp; ring) measurableSet_Ioi
  have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (1 - rho (u / s)) :=
    setIntegral_Ioi_pos hint_diff fun u hu ↦
      mul_pos (Real.exp_pos _) (sub_pos.mpr (rho_lt_one (div_pos (mem_Ioi.mp hu) hs)))
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (1 - rho (u / s)) = 1 - qFunc s := by
    have heq : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (1 - rho (u / s)) =
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u)) -
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * rho (u / s) := by
      rw [← integral_sub integrableOn_exp_neg_Ioi (integrableOn_exp_neg_mul_rho hs)]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [heq, integral_exp_neg_Ioi, ← qFunc_eq_integral hs]
  linarith

private theorem strictMonoOn_qFunc_Ici : StrictMonoOn qFunc (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  rcases eq_or_lt_of_le (mem_Ici.mp hs₁) with rfl | hs₁_pos
  · rw [qFunc_zero]
    exact qFunc_pos h12
  · have hs₂_pos : 0 < s₂ := hs₁_pos.trans h12
    have hint_diff : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-u) * rho (u / s₂) - Real.exp (-u) * rho (u / s₁)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_rho hs₂_pos).sub (integrableOn_exp_neg_mul_rho hs₁_pos)
    have hpos : 0 < ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-u) * rho (u / s₂) - Real.exp (-u) * rho (u / s₁)) := by
      refine setIntegral_Ioi_pos hint_diff fun u (hu : 0 < u) ↦ sub_pos.mpr ?_
      refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
      exact strictAntiOn_rho_Ioi (div_pos hu hs₂_pos) (div_pos hu hs₁_pos)
        (div_lt_div_of_pos_left hu hs₁_pos h12)
    have hsplit : ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-u) * rho (u / s₂) - Real.exp (-u) * rho (u / s₁)) = qFunc s₂ - qFunc s₁ := by
      rw [integral_sub (integrableOn_exp_neg_mul_rho hs₂_pos)
        (integrableOn_exp_neg_mul_rho hs₁_pos),
        ← qFunc_eq_integral hs₂_pos, ← qFunc_eq_integral hs₁_pos]
    linarith

private theorem continuousOn_qFunc_Ici : ContinuousOn qFunc (Set.Ici 0) := by
  have hpoly : ContinuousOn (fun s : ℝ ↦ Real.polygamma 1 (s + 1)) (Set.Ici 0) :=
    (Real.contDiffOn_polygamma_Ioi 1).continuousOn.comp
      (continuous_id.add continuous_const).continuousOn fun s hs ↦ by
        simp only [mem_Ioi]
        linarith [mem_Ici.mp hs]
  exact continuousOn_id.mul hpoly

private theorem integral_qFunc_eq {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, qFunc s = t * Real.digamma (t + 1) - Real.log (Real.Gamma (t + 1)) := by
  let F : ℝ → ℝ := fun u ↦ u * Real.digamma (u + 1) - Real.log (Real.Gamma (u + 1))
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt F (qFunc u) u := by
    intro u hu
    rw [uIcc_of_le ht] at hu
    have hu1 : -1 < u := by linarith [hu.1]
    have hdig_diff : DifferentiableAt ℝ Real.digamma (u + 1) := by
      rw [← funext Real.polygamma_zero]
      exact Real.differentiableAt_polygamma 0 (add_one_add_nat_ne_zero hu1)
    have hdig_deriv : HasDerivAt (fun v : ℝ ↦ Real.digamma (v + 1))
        (Real.polygamma 1 (u + 1)) u := by
      have hd := (hdig_diff.hasDerivAt).comp u ((hasDerivAt_id' u).add_const 1)
      simpa only [Function.comp_def, mul_one, Real.polygamma_one] using hd
    have hlog_deriv : HasDerivAt (fun v : ℝ ↦ Real.log (Real.Gamma (v + 1)))
        (Real.digamma (u + 1)) u := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_log_Gamma (add_one_ne_neg_nat hu1)).comp u ((hasDerivAt_id' u).add_const 1)
    have hF : HasDerivAt F
        ((1 * Real.digamma (u + 1) + u * Real.polygamma 1 (u + 1)) - Real.digamma (u + 1)) u :=
      ((hasDerivAt_id' u).mul hdig_deriv).sub hlog_deriv
    refine hF.congr_deriv ?_
    simp only [one_mul, add_sub_cancel_left, qFunc]
  have hint : IntervalIntegrable qFunc volume 0 t :=
    (continuousOn_qFunc_Ici.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl))).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    simp [F]
  rwa [hF0, sub_zero] at hftc

private theorem hasDerivAt_gammaLogSlope_exp (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ gammaLogSlope (Real.exp u))
      ((∫ s in (0 : ℝ)..Real.exp x, qFunc s) / Real.exp x) x := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hcomp := (hasDerivAt_gammaLogSlope hexp_pos).comp x (Real.hasDerivAt_exp x)
  refine hcomp.congr_deriv ?_
  rw [integral_qFunc_eq hexp_pos.le]
  field_simp [hexp_pos.ne']

private theorem deriv_gammaLogSlope_exp_lt_one (x : ℝ) :
    deriv (fun u : ℝ ↦ gammaLogSlope (Real.exp u)) x < 1 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [(hasDerivAt_gammaLogSlope_exp x).deriv, div_lt_one hexp_pos]
  have hlt : ∫ s in (0 : ℝ)..Real.exp x, qFunc s < ∫ _ in (0 : ℝ)..Real.exp x, (1 : ℝ) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hexp_pos
      (continuousOn_qFunc_Ici.mono Icc_subset_Ici_self) continuousOn_const ?_ ?_
    · intro s hs
      exact (qFunc_lt_one hs.1).le
    · refine ⟨0, ⟨le_rfl, hexp_pos.le⟩, ?_⟩
      rw [qFunc_zero]
      exact zero_lt_one
  simpa using hlt

/-- `g(x) = gammaLogSlope (exp x)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_gammaLogSlope_exp :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ gammaLogSlope (Real.exp x)) := by
  have hcont : Continuous (fun x : ℝ ↦ gammaLogSlope (Real.exp x)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gammaLogSlope_exp x).continuousAt
  refine StrictMono.strictConvexOn_univ_of_deriv hcont ?_
  intro x₁ x₂ hx12
  rw [(hasDerivAt_gammaLogSlope_exp x₁).deriv, (hasDerivAt_gammaLogSlope_exp x₂).deriv]
  set t₁ := Real.exp x₁
  set t₂ := Real.exp x₂
  have ht₁ : 0 < t₁ := Real.exp_pos x₁
  have ht₂ : 0 < t₂ := Real.exp_pos x₂
  have ht12 : t₁ < t₂ := Real.exp_lt_exp.mpr hx12
  have hI1 : ∫ s in (0 : ℝ)..t₁, qFunc s < t₁ * qFunc t₁ := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht₁
      (continuousOn_qFunc_Ici.mono Icc_subset_Ici_self) continuousOn_const
      (fun s hs ↦ (strictMonoOn_qFunc_Ici.monotoneOn hs.1.le ht₁.le hs.2))
      ⟨0, ⟨le_rfl, ht₁.le⟩, by rw [qFunc_zero]; exact qFunc_pos ht₁⟩
    simpa [smul_eq_mul, mul_comm] using hlt
  have hI2 : (t₂ - t₁) * qFunc t₁ ≤ ∫ s in t₁..t₂, qFunc s := by
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ qFunc t₁) volume t₁ t₂ :=
      intervalIntegrable_const
    have hint_q : IntervalIntegrable qFunc volume t₁ t₂ :=
      (continuousOn_qFunc_Ici.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁.le))).intervalIntegrable_of_Icc ht12.le
    have hle := intervalIntegral.integral_mono_on ht12.le hint_c hint_q
      fun s hs ↦ strictMonoOn_qFunc_Ici.monotoneOn ht₁.le (ht₁.le.trans hs.1) hs.1
    simpa [smul_eq_mul, mul_comm] using hle
  have hadd : ∫ s in (0 : ℝ)..t₂, qFunc s =
      (∫ s in (0 : ℝ)..t₁, qFunc s) + ∫ s in t₁..t₂, qFunc s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_qFunc_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁.le)
      ((continuousOn_qFunc_Ici.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁.le))).intervalIntegrable_of_Icc
          ht12.le)).symm
  rw [div_lt_div_iff₀ ht₁ ht₂, hadd, add_mul]
  nlinarith

/-! ### Scaling constant `C_{α, n}` and normalized increment `a_n` -/

/-- The scaling constant `C_{α, n} = Γ(nα + 1)^{1/(nα)} / Γ(α + 1)^{1/α}`. -/
@[expose]
def constScale (α : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) * α + 1) ^ (((n : ℝ) * α)⁻¹) / Real.Gamma (α + 1) ^ α⁻¹

/-- Definitional unfolding of `constScale`. -/
theorem constScale_def (α : ℝ) (n : ℕ) :
    constScale α n =
      Real.Gamma ((n : ℝ) * α + 1) ^ (((n : ℝ) * α)⁻¹) / Real.Gamma (α + 1) ^ α⁻¹ :=
  rfl

/-- Positivity of `constScale α n` for `α > 0` and `n ≥ 1`. -/
theorem constScale_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    0 < constScale α n := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma ((n : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [constScale_def]
  exact div_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- At `α = 1`, `constScale 1 n = (n!) ^ (1 / n)`. -/
theorem constScale_one_alpha (n : ℕ) :
    constScale 1 n = (n.factorial : ℝ) ^ ((n : ℝ)⁻¹) := by
  rw [constScale_def, mul_one, one_add_one_eq_two, Real.Gamma_two, Real.one_rpow, div_one,
    Real.Gamma_nat_eq_factorial]

/-- Specialization `C_{1, 3} = 6 ^ (1 / 3)`. -/
theorem constScale_one_three : constScale 1 3 = (6 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [constScale_one_alpha 3]
  norm_num [Nat.factorial]

/-- Logarithmic relation `log (constScale α n) = h(nα) - h(α)` for `α > 0` and `n ≥ 1`. -/
theorem log_constScale {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (constScale α n) = gammaLogSlope (n * α) - gammaLogSlope α := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma ((n : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [constScale_def, Real.log_div (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2, gammaLogSlope_def, gammaLogSlope_def,
    div_eq_inv_mul, div_eq_inv_mul]

/-- Strict inequality `1 < C_{α, n}` for `α > 0` and `n ≥ 2`. -/
theorem one_lt_constScale {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    1 < constScale α n := by
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < constScale α n := constScale_pos hα hn1
  rw [← Real.log_pos_iff hpos.le, log_constScale hα hn1, sub_pos]
  have hnα : α < (n : ℝ) * α := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact strictMonoOn_gammaLogSlope (mem_Ioi.mpr hα) (mem_Ioi.mpr (by positivity)) hnα

/-- The normalized logarithmic Gamma slope increment `a_n = (h(nα) - h(α)) / log n`. -/
@[expose]
def slopeRatio (α : ℝ) (n : ℕ) : ℝ :=
  (gammaLogSlope (n * α) - gammaLogSlope α) / Real.log n

/-- Definitional unfolding of `slopeRatio`. -/
theorem slopeRatio_def (α : ℝ) (n : ℕ) :
    slopeRatio α n = (gammaLogSlope (n * α) - gammaLogSlope α) / Real.log n :=
  rfl

/-- Proposition `prop:h-increase` (i), bound: `slopeRatio α n < 1` for `α > 0` and `n ≥ 2`. -/
theorem slopeRatio_lt_one {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    slopeRatio α n < 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a := Real.log α
  set b := Real.log ((n : ℝ) * α)
  have hab : a < b := Real.log_lt_log hα (by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith)
  have hba : b - a = Real.log n := by
    dsimp [a, b]
    rw [Real.log_mul hn_pos.ne' hα.ne']
    ring
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ gammaLogSlope (Real.exp x)) := fun x ↦
    (hasDerivAt_gammaLogSlope_exp x).differentiableAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ gammaLogSlope (Real.exp x))
    (fun x ↦ deriv (fun u : ℝ ↦ gammaLogSlope (Real.exp u)) x) hab
    hdiff.continuous.continuousOn (fun x _ ↦ (hdiff x).hasDerivAt)
  have hslope : slopeRatio α n =
      (gammaLogSlope (Real.exp b) - gammaLogSlope (Real.exp a)) / (b - a) := by
    rw [slopeRatio_def, hba, Real.exp_log (mul_pos hn_pos hα), Real.exp_log hα]
  rw [hslope, ← hc]
  exact deriv_gammaLogSlope_exp_lt_one c

/-- Positivity of the denominator `log n + h(α) - h(nα)` for `α > 0` and `n ≥ 2`. -/
theorem log_add_gammaLogSlope_sub_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.log n + gammaLogSlope α - gammaLogSlope (n * α) := by
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_n : 0 < Real.log n := Real.log_pos hn_gt1
  have hlt := slopeRatio_lt_one hα hn
  rw [slopeRatio_def, div_lt_one hlog_n] at hlt
  linarith

/-- Equivalence between `\eqref{eq:beta-n-relation}` and `C_{α, n}^{-β} < n^{1 - β}` for `α > 0`
and `n ≥ 2`. -/
theorem constScale_rpow_neg_lt_iff {α : ℝ} (hα : 0 < α) (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    constScale α n ^ (-β) < (n : ℝ) ^ (1 - β) ↔
      β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hC_pos : 0 < constScale α n := constScale_pos hα hn1
  have hD_pos : 0 < Real.log n + gammaLogSlope α - gammaLogSlope (n * α) :=
    log_add_gammaLogSlope_sub_pos hα hn
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hC_pos _) (Real.rpow_pos_of_pos hn_pos _),
    Real.log_rpow hC_pos, Real.log_rpow hn_pos, log_constScale hα hn1, lt_div_iff₀ hD_pos]
  constructor <;> intro h <;> linarith

/-- Proposition `prop:h-increase` (i), limit: `Tendsto (slopeRatio α) atTop (𝓝 1)` for `α > 0`. -/
theorem tendsto_slopeRatio {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (slopeRatio α) Filter.atTop (𝓝 1) := by
  have h_ratio_one : Filter.Tendsto (fun x : ℝ ↦ (x + 1) / x) Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + x⁻¹) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have h_asymp : Filter.Tendsto (fun x : ℝ ↦ gammaLogSlope x - Real.log x)
      Filter.atTop (𝓝 (-1)) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1) / x) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) Filter.atTop (𝓝 0) :=
        h0.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
      have hprod := h1.mul h_ratio_one
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : x + 1 ≠ 0 := by linarith
      field_simp [hx.ne', hx1]
    have hlog_diff : Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1) - Real.log x)
        Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + x⁻¹) Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_inv_atTop_zero
      rw [add_zero] at h1
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply]
      rw [show 1 + x⁻¹ = (x + 1) / x by field_simp [hx.ne'], Real.log_div (by linarith) hx.ne']
    have h_low : ∀ᶠ x : ℝ in Filter.atTop,
        Real.log (2 * Real.pi) / (2 * x) + (1 / 2) * (Real.log (x + 1) / x) - (x + 1) / x +
          (Real.log (x + 1) - Real.log x) <
          gammaLogSlope x - Real.log x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : 0 < x + 1 := by linarith
      have hst := Real.sqrt_two_pi_mul_rpow_lt_Gamma hx1
      have hlog := Real.log_lt_log (by positivity) hst
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos hx1 _).ne',
        Real.log_sqrt (by positivity), Real.log_rpow hx1, Real.log_exp] at hlog
      have hdiv := div_lt_div_of_pos_right hlog hx
      rw [gammaLogSlope_def]
      calc
        Real.log (2 * Real.pi) / (2 * x) + 1 / 2 * (Real.log (x + 1) / x) - (x + 1) / x +
            (Real.log (x + 1) - Real.log x)
          = (Real.log (2 * Real.pi) / 2 + (x + 1 - 1 / 2) * Real.log (x + 1) + -(x + 1)) / x -
              Real.log x := by
            field_simp [hx.ne']; ring
        _ < Real.log (Real.Gamma (x + 1)) / x - Real.log x := by linarith
    have h_upp : ∀ᶠ x : ℝ in Filter.atTop,
        gammaLogSlope x - Real.log x <
          Real.log (2 * Real.pi) / (2 * x) + (1 / 2) * (Real.log (x + 1) / x) - (x + 1) / x +
            1 / (12 * x * (x + 1)) + (Real.log (x + 1) - Real.log x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : 0 < x + 1 := by linarith
      have hst := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hx1
      have hlog := Real.log_lt_log (Real.Gamma_pos_of_pos hx1) hst
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos hx1 _).ne',
        Real.log_sqrt (by positivity), Real.log_rpow hx1, Real.log_exp, Real.log_exp] at hlog
      have hdiv := div_lt_div_of_pos_right hlog hx
      rw [gammaLogSlope_def]
      calc
        Real.log (Real.Gamma (x + 1)) / x - Real.log x
          < (Real.log (2 * Real.pi) / 2 + (x + 1 - 1 / 2) * Real.log (x + 1) + -(x + 1) +
              1 / (12 * (x + 1))) / x - Real.log x := by linarith
        _ = Real.log (2 * Real.pi) / (2 * x) + 1 / 2 * (Real.log (x + 1) / x) - (x + 1) / x +
              1 / (12 * x * (x + 1)) + (Real.log (x + 1) - Real.log x) := by
            field_simp [hx.ne', hx1.ne']; ring
    have h_inv_2x : Filter.Tendsto (fun x : ℝ ↦ Real.log (2 * Real.pi) / (2 * x))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    have h_inv_12 : Filter.Tendsto (fun x : ℝ ↦ 1 / (12 * x * (x + 1))) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_mul_atTop₀
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id))
    have ht_low : Filter.Tendsto (fun x : ℝ ↦
        Real.log (2 * Real.pi) / (2 * x) + (1 / 2) * (Real.log (x + 1) / x) - (x + 1) / x +
          (Real.log (x + 1) - Real.log x)) Filter.atTop (𝓝 (-1)) := by
      convert ((h_inv_2x.add (hlog_div.const_mul (1 / 2))).sub h_ratio_one).add hlog_diff using 1
      norm_num
    have ht_upp : Filter.Tendsto (fun x : ℝ ↦
        Real.log (2 * Real.pi) / (2 * x) + (1 / 2) * (Real.log (x + 1) / x) - (x + 1) / x +
          1 / (12 * x * (x + 1)) + (Real.log (x + 1) - Real.log x)) Filter.atTop (𝓝 (-1)) := by
      convert (((h_inv_2x.add (hlog_div.const_mul (1 / 2))).sub h_ratio_one).add h_inv_12).add
        hlog_diff using 1
      norm_num
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_upp
      (h_low.mono fun _ h ↦ h.le) (h_upp.mono fun _ h ↦ h.le)
  have h_nat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * α) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hα
  have h_sub : Filter.Tendsto (fun n : ℕ ↦ gammaLogSlope ((n : ℝ) * α) - Real.log ((n : ℝ) * α))
      Filter.atTop (𝓝 (-1)) := h_asymp.comp h_nat
  have h_log_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h_term1 : Filter.Tendsto
      (fun n : ℕ ↦ (gammaLogSlope ((n : ℝ) * α) - Real.log ((n : ℝ) * α)) / Real.log n)
      Filter.atTop (𝓝 0) :=
    h_sub.div_atTop h_log_nat
  have h_term2 : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log α - gammaLogSlope α) / Real.log n) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_log_nat
  have h_sum : Filter.Tendsto (fun n : ℕ ↦
      1 + (gammaLogSlope ((n : ℝ) * α) - Real.log ((n : ℝ) * α)) / Real.log n +
        (Real.log α - gammaLogSlope α) / Real.log n) Filter.atTop (𝓝 (1 + 0 + 0)) :=
    (tendsto_const_nhds.add h_term1).add h_term2
  rw [add_zero, add_zero] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [slopeRatio_def, Real.log_mul hn_pos.ne' hα.ne']
  field_simp [hlog_n]
  ring

/-- Proposition `prop:h-increase` (ii): `slopeRatio α` is strictly increasing on `[2, ∞)`. -/
theorem slopeRatio_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (slopeRatio α) (Set.Ici 2) := by
  intro m hm n hn hmn
  have hm2 : 2 ≤ m := mem_Ici.mp hm
  have hn2 : 2 ≤ n := mem_Ici.mp hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_r2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hn_r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hsec := strictConvexOn_gammaLogSlope_exp.secant_strict_mono (mem_univ (Real.log α))
    (mem_univ (Real.log ((m : ℝ) * α))) (mem_univ (Real.log ((n : ℝ) * α)))
    (Real.log_lt_log hα (by nlinarith)).ne'
    (Real.log_lt_log hα (by nlinarith)).ne'
    (Real.log_lt_log (mul_pos hm_pos hα) (by gcongr))
  rw [Real.exp_log (mul_pos hm_pos hα), Real.exp_log (mul_pos hn_pos hα), Real.exp_log hα,
    Real.log_mul hm_pos.ne' hα.ne', Real.log_mul hn_pos.ne' hα.ne'] at hsec
  simpa only [add_sub_cancel_right, slopeRatio_def] using hsec

/-- `fun n ↦ slopeRatio α (n + 2)` is strictly increasing on `ℕ`. -/
theorem strictMono_slopeRatio {α : ℝ} (hα : 0 < α) :
    StrictMono (fun n : ℕ ↦ slopeRatio α (n + 2)) := by
  intro m n hmn
  exact slopeRatio_strictMonoOn hα (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)

private theorem beta_lt_iff_one_sub_inv_lt_slopeRatio {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {n : ℕ} (hn : 2 ≤ n) :
    β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) ↔
      1 - 1 / β < slopeRatio α n := by
  have hD : 0 < Real.log n + gammaLogSlope α - gammaLogSlope (n * α) :=
    log_add_gammaLogSlope_sub_pos hα hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [lt_div_iff₀ hD, slopeRatio_def, lt_div_iff₀ hlog]
  constructor <;> intro h
  · have h1 : (β - 1) * Real.log n < β * (gammaLogSlope (n * α) - gammaLogSlope α) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hβ)
    have hrew1 : β⁻¹ * ((β - 1) * Real.log n) = (1 - 1 / β) * Real.log n := by
      field_simp [hβ.ne']
    have hrew2 : β⁻¹ * (β * (gammaLogSlope (n * α) - gammaLogSlope α)) =
        gammaLogSlope (n * α) - gammaLogSlope α := by
      field_simp [hβ.ne']
    linarith
  · have h1 := mul_lt_mul_of_pos_left h hβ
    have hrew : β * ((1 - 1 / β) * Real.log n) = (β - 1) * Real.log n := by
      field_simp [hβ.ne']
    linarith

/-- Proposition `prop:h-increase` (iii): for `α, β > 0`, there exists a threshold `N ≥ 2` such
that `\eqref{eq:beta-n-relation}` holds if and only if `N ≤ n`. -/
theorem exists_threshold_beta_lt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ N ≥ 2, ∀ n : ℕ,
      (β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) ↔ N ≤ n) := by
  have hlim := tendsto_slopeRatio hα
  have hlt : 1 - 1 / β < 1 := by
    have : 0 < 1 / β := one_div_pos.mpr hβ
    linarith
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 - 1 / β < slopeRatio α n :=
    hlim.eventually (Ioi_mem_nhds hlt)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let P : ℕ → Prop := fun n ↦
    2 ≤ n ∧ β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α))
  classical
  have hex : ∃ n, P n := by
    refine ⟨max M 2, le_max_right _ _, ?_⟩
    exact (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ (le_max_right M 2)).mpr
      (hM (max M 2) (le_max_left M 2))
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun n ↦ ?_⟩
  constructor
  · intro hn_lt
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one, Real.log_zero,
        Real.log_one, zero_div] at hn_lt <;> linarith
    exact Nat.find_min' hex ⟨hn2, hn_lt⟩
  · intro hle
    have hN2 : 2 ≤ Nat.find hex := (Nat.find_spec hex).1
    have hN_lt : β < Real.log (Nat.find hex) /
        (Real.log (Nat.find hex) + gammaLogSlope α - gammaLogSlope ((Nat.find hex) * α)) :=
      (Nat.find_spec hex).2
    have hN_sr := (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hN2).mp hN_lt
    have hn2 : 2 ≤ n := hN2.trans hle
    have hmono : slopeRatio α (Nat.find hex) ≤ slopeRatio α n :=
      (slopeRatio_strictMonoOn hα).monotoneOn hN2 hn2 hle
    exact (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hn2).mpr (hN_sr.trans_le hmono)

/-- The canonical threshold integer `N(α, β) ≥ 2` from Proposition `prop:h-increase` (iii)
(defaulting to `2` outside `0 < α ∧ 0 < β`). -/
def thresholdN (α β : ℝ) : ℕ :=
  by
    classical
    exact if h : 0 < α ∧ 0 < β then Nat.find (exists_threshold_beta_lt h.1 h.2) else 2

/-- `2 ≤ thresholdN α β`. -/
theorem two_le_thresholdN (α β : ℝ) : 2 ≤ thresholdN α β := by
  classical
  rw [thresholdN]
  split_ifs with h
  · exact (Nat.find_spec (exists_threshold_beta_lt h.1 h.2)).1
  · exact le_rfl

/-- Characterization of `thresholdN α β` for `α, β > 0`. -/
theorem beta_lt_iff_thresholdN_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) ↔
      thresholdN α β ≤ n := by
  classical
  have hspec := Nat.find_spec (exists_threshold_beta_lt hα hβ)
  have heq : thresholdN α β = Nat.find (exists_threshold_beta_lt hα hβ) := by
    rw [thresholdN]
    split_ifs with h
    · rfl
    · exact absurd ⟨hα, hβ⟩ h
  rw [heq]
  exact hspec.2 n

/-- Uniqueness characterization for `thresholdN α β`. -/
theorem thresholdN_eq_of_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ}
    (hiff : ∀ n : ℕ,
      (β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) ↔ N ≤ n)) :
    thresholdN α β = N := by
  have h1 : thresholdN α β ≤ N := (beta_lt_iff_thresholdN_le hα hβ N).mp ((hiff N).mpr le_rfl)
  have h2 : N ≤ thresholdN α β := (hiff (thresholdN α β)).mp
    ((beta_lt_iff_thresholdN_le hα hβ (thresholdN α β)).mpr le_rfl)
  exact le_antisymm h1 h2

/-! ### Remarks for `β ≤ 1` and `(α, β) = (1, 2)` -/

/-- Remark (Section 1): for `α > 0`, `β ≤ 1`, and `n ≥ 2`, `\eqref{eq:beta-n-relation}` always
holds. -/
theorem beta_lt_of_le_one {α β : ℝ} (hα : 0 < α) (hβ : β ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_r2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hD : 0 < Real.log n + gammaLogSlope α - gammaLogSlope (n * α) :=
    log_add_gammaLogSlope_sub_pos hα hn
  have hmono : gammaLogSlope α < gammaLogSlope ((n : ℝ) * α) :=
    strictMonoOn_gammaLogSlope hα (mul_pos hn_pos hα) (by nlinarith)
  rw [lt_div_iff₀ hD]
  nlinarith

/-- For `α > 0` and `0 < β ≤ 1`, `thresholdN α β = 2`. -/
theorem thresholdN_eq_two_of_le_one {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    thresholdN α β = 2 := by
  refine thresholdN_eq_of_iff hα hβ0 fun n ↦ ⟨fun h ↦ ?_, fun hn ↦ beta_lt_of_le_one hα hβ1 hn⟩
  by_contra hlt2
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one, Real.log_zero,
    Real.log_one, zero_div] at h <;> linarith

private theorem beta_lt_iff_cleared {α β : ℝ} (hα : 0 < α) {m : ℕ} (hm : 2 ≤ m) :
    (β < Real.log m / (Real.log m + gammaLogSlope α - gammaLogSlope (m * α)) ↔
      (β - 1) * ((m : ℝ) * α) * Real.log m <
        β * Real.log (Real.Gamma ((m : ℝ) * α + 1)) -
          β * (m : ℝ) * Real.log (Real.Gamma (α + 1))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmα_pos : 0 < (m : ℝ) * α := mul_pos hm_pos hα
  have hD : 0 < Real.log m + gammaLogSlope α - gammaLogSlope ((m : ℝ) * α) :=
    log_add_gammaLogSlope_sub_pos hα hm
  rw [lt_div_iff₀ hD, gammaLogSlope_def, gammaLogSlope_def]
  have heq1 : (β - 1) * ((m : ℝ) * α) * Real.log m <
      β * Real.log (Real.Gamma ((m : ℝ) * α + 1)) -
        β * (m : ℝ) * Real.log (Real.Gamma (α + 1)) ↔
      ((m : ℝ) * α) * ((β - 1) * Real.log m) <
        ((m : ℝ) * α) * (β * (Real.log (Real.Gamma ((m : ℝ) * α + 1)) / ((m : ℝ) * α) -
          Real.log (Real.Gamma (α + 1)) / α)) := by
    constructor <;> intro h
    · convert h using 1 <;> field_simp [hm_pos.ne', hα.ne']
    · convert h using 1 <;> field_simp [hm_pos.ne', hα.ne']
  rw [heq1, mul_lt_mul_iff_right₀ hmα_pos]
  constructor <;> intro h <;> linarith

private theorem threshold_eq_of_cleared {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ}
    (hN : 2 ≤ N)
    (h_prev : 2 < N →
      β * Real.log (Real.Gamma (((N - 1 : ℕ) : ℝ) * α + 1)) -
        β * ((N - 1 : ℕ) : ℝ) * Real.log (Real.Gamma (α + 1)) ≤
        (β - 1) * (((N - 1 : ℕ) : ℝ) * α) * Real.log (N - 1 : ℕ))
    (h_succ :
      (β - 1) * ((N : ℝ) * α) * Real.log N <
        β * Real.log (Real.Gamma ((N : ℝ) * α + 1)) -
          β * (N : ℝ) * Real.log (Real.Gamma (α + 1))) :
    ∀ n : ℕ,
      (β < Real.log n / (Real.log n + gammaLogSlope α - gammaLogSlope (n * α)) ↔ N ≤ n) := by
  have hN_cond : β < Real.log N / (Real.log N + gammaLogSlope α - gammaLogSlope (N * α)) :=
    (beta_lt_iff_cleared hα hN).mpr h_succ
  have hN_sr := (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hN).mp hN_cond
  intro n
  constructor
  · intro hn_lt
    have hn2 : 2 ≤ n := by
      by_contra hlt2
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one, Real.log_zero,
        Real.log_one, zero_div] at hn_lt <;> linarith
    by_contra hltN
    have hn_lt_N : n < N := Nat.lt_of_not_le hltN
    have h2N : 2 < N := lt_of_le_of_lt hn2 hn_lt_N
    have hn_le_prev : n ≤ N - 1 := Nat.le_pred_of_lt hn_lt_N
    have hprev2 : 2 ≤ N - 1 := by omega
    have hmono : slopeRatio α n ≤ slopeRatio α (N - 1) :=
      (slopeRatio_strictMonoOn hα).monotoneOn hn2 hprev2 hn_le_prev
    have hn_sr := (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hn2).mp hn_lt
    have hprev_sr : 1 - 1 / β < slopeRatio α (N - 1) := hn_sr.trans_le hmono
    have hprev_lt := (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hprev2).mpr hprev_sr
    have hprev_cl := (beta_lt_iff_cleared hα hprev2).mp hprev_lt
    linarith [h_prev h2N]
  · intro hle
    have hn2 : 2 ≤ n := hN.trans hle
    have hmono : slopeRatio α N ≤ slopeRatio α n :=
      (slopeRatio_strictMonoOn hα).monotoneOn hN hn2 hle
    exact (beta_lt_iff_one_sub_inv_lt_slopeRatio hα hβ hn2).mpr (hN_sr.trans_le hmono)

/-- Remark (Section 1): for `α = 1` and `β = 2`, `\eqref{eq:beta-n-relation}` is equivalent to
`3 ≤ n`. -/
theorem beta_lt_iff_three_le_of_one_two (n : ℕ) :
    (2 : ℝ) < Real.log n / (Real.log n + gammaLogSlope 1 - gammaLogSlope (n * 1)) ↔ 3 ≤ n := by
  refine threshold_eq_of_cleared one_pos two_pos (N := 3) (by norm_num) ?_ ?_ n
  · intro _
    norm_num [Real.Gamma_two, Real.Gamma_nat_eq_factorial, Nat.factorial]
  · norm_num [Real.Gamma_two, Real.Gamma_nat_eq_factorial, Nat.factorial]
    have hlog : Real.log (27 : ℝ) < Real.log 36 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h36 : Real.log (36 : ℝ) = 2 * Real.log 6 := by
      rw [show (36 : ℝ) = 6 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith

/-- For `α = 1` and `β = 2`, `thresholdN 1 2 = 3`. -/
theorem thresholdN_one_two : thresholdN 1 2 = 3 :=
  thresholdN_eq_of_iff one_pos two_pos fun n ↦ by
    simpa only [mul_one] using beta_lt_iff_three_le_of_one_two n

/-! ### Rigorous numerical verification of Table 1 (`tab:CI3`) -/

private abbrev Iv (v lo hi : ℝ) : Prop := lo < v ∧ v < hi

private abbrev Lg (w lo hi : ℝ) : Prop := Iv (Real.log (Real.Gamma w)) lo hi

private def mulIvLo (k : ℤ) (lo hi : ℝ) : ℝ :=
  if 0 ≤ k then (k : ℝ) * lo else (k : ℝ) * hi

private def mulIvHi (k : ℤ) (lo hi : ℝ) : ℝ :=
  if 0 ≤ k then (k : ℝ) * hi else (k : ℝ) * lo

private theorem mulIv_bounds {k : ℤ} {v lo hi : ℝ} (hv1 : lo < v) (hv2 : v < hi) :
    mulIvLo k lo hi ≤ (k : ℝ) * v ∧ (k : ℝ) * v ≤ mulIvHi k lo hi := by
  rw [mulIvLo, mulIvHi]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨mul_le_mul_of_nonneg_left hv1.le hkR, mul_le_mul_of_nonneg_left hv2.le hkR⟩
  · have hkR : (k : ℝ) < 0 := by exact_mod_cast Int.not_le.mp hk
    exact ⟨mul_le_mul_of_nonpos_left hv2.le hkR.le, mul_le_mul_of_nonpos_left hv1.le hkR.le⟩

private abbrev LogTermLo (q : ℝ) (a b c : ℤ) : ℝ :=
  let u := q * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  let x := (u - 1) / (u + 1)
  mulIvLo a (6931471803 / 10 ^ 10) (6931471808 / 10 ^ 10) +
    mulIvLo b (10986122885 / 10 ^ 10) (10986122888 / 10 ^ 10) +
    mulIvLo c (16094379123 / 10 ^ 10) (16094379126 / 10 ^ 10) +
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) - 2 * |x| ^ 7 / (1 - x ^ 2)

private abbrev LogTermHi (q : ℝ) (a b c : ℤ) : ℝ :=
  let u := q * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  let x := (u - 1) / (u + 1)
  mulIvHi a (6931471803 / 10 ^ 10) (6931471808 / 10 ^ 10) +
    mulIvHi b (10986122885 / 10 ^ 10) (10986122888 / 10 ^ 10) +
    mulIvHi c (16094379123 / 10 ^ 10) (16094379126 / 10 ^ 10) +
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) + 2 * |x| ^ 7 / (1 - x ^ 2)

private abbrev LogCheck (q : ℝ) (a b c : ℤ) (lo hi : ℝ) : Prop :=
  lo < LogTermLo q a b c ∧ LogTermHi q a b c < hi

private theorem log_bounds {q lo hi : ℝ} (hq : 0 < q) (a b c : ℤ) (h : LogCheck q a b c lo hi) :
    Iv (Real.log q) lo hi := by
  rcases h with ⟨hlo, hhi⟩
  dsimp [LogTermLo, LogTermHi] at hlo hhi
  set u := q * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  set x := (u - 1) / (u + 1)
  have hu : 0 < u := by positivity
  have hx_abs : |x| < 1 := by
    rw [abs_lt]
    exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith,
      by rw [div_lt_iff₀ (by linarith)]; linarith⟩
  have hu_eq : (1 + x) / (1 - x) = u := by
    have hu1 : u + 1 ≠ 0 := by linarith
    dsimp [x]; field_simp [hu1]; ring
  have hsum := Real.sum_range_sub_log_div_le hx_abs 3
  rw [hu_eq] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  norm_num at hsum
  have hsum2 : |Real.log u - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)| ≤ 2 * |x| ^ 7 / (1 - x ^ 2) := by
    have heq1 : Real.log u - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5) =
        2 * (1 / 2 * Real.log u - (x + x ^ 3 / 3 + x ^ 5 / 5)) := by ring
    rw [heq1, abs_mul, abs_of_pos two_pos]
    calc
      2 * |1 / 2 * Real.log u - (x + x ^ 3 / 3 + x ^ 5 / 5)|
        ≤ 2 * (|x| ^ 7 / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left hsum zero_le_two
      _ = 2 * |x| ^ 7 / (1 - x ^ 2) := by ring
  obtain ⟨hu_lo, hu_hi⟩ := abs_sub_le_iff.mp hsum2
  have hlog_q : Real.log q =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 + Real.log u := by
    have h2 : (2 : ℝ) ^ (-a) ≠ 0 := (zpow_pos two_pos _).ne'
    have h3 : (3 : ℝ) ^ (-b) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    have h5 : (5 : ℝ) ^ (-c) ≠ 0 := (zpow_pos (by norm_num) _).ne'
    dsimp [u]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hq.ne' h2) h3) h5,
      Real.log_mul (mul_ne_zero hq.ne' h2) h3, Real.log_mul hq.ne' h2,
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
    push_cast; ring
  have h2 := mulIv_bounds (k := a) Real.log_two_gt_d9 Real.log_two_lt_d9
  have h3 := mulIv_bounds (k := b) Real.log_three_gt_d9 Real.log_three_lt_d9
  have h5 := mulIv_bounds (k := c) Real.log_five_gt_d9 Real.log_five_lt_d9
  norm_num only at h2 h3 h5
  exact ⟨by linarith, by linarith⟩

private theorem log_pi_bounds :
    Iv (Real.log Real.pi) (114472988 / 10 ^ 8) (114472989 / 10 ^ 8) := by
  have h1 : (314159265 / 10 ^ 8 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have h2 : Real.pi < (314159266 / 10 ^ 8 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hb1 := log_bounds (q := 314159265 / 10 ^ 8) (by norm_num) 0 1 0
    (lo := 114472988 / 10 ^ 8) (hi := 114472989 / 10 ^ 8)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
  have hb2 := log_bounds (q := 314159266 / 10 ^ 8) (by norm_num) 0 1 0
    (lo := 114472988 / 10 ^ 8) (hi := 114472989 / 10 ^ 8)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
  exact ⟨hb1.1.trans (Real.log_lt_log (by norm_num) h1),
    (Real.log_lt_log Real.pi_pos h2).trans hb2.2⟩

private theorem log_two_pi_bounds :
    Iv (Real.log (2 * Real.pi)) (183787706 / 10 ^ 8) (183787708 / 10 ^ 8) := by
  rw [Iv, Real.log_mul two_ne_zero Real.pi_ne_zero]
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hp := log_pi_bounds
  dsimp [Iv] at hp
  exact ⟨by linarith, by linarith⟩

private theorem Gamma_add_nat_of_pos {w : ℝ} (hw : 0 < w) (k : ℕ) :
    Real.Gamma (w + k) = (∏ j ∈ Finset.range k, (w + j)) * Real.Gamma w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hwk, ih, Finset.prod_range_succ]; ring

private theorem log_Gamma_stirling_bounds {w lwLo lwHi lo hi : ℝ} (hw : 1 ≤ w)
    (hlw : Iv (Real.log w) lwLo lwHi)
    (hlo : lo < (w - 1 / 2) * lwLo - w + (183787706 / 10 ^ 8 : ℝ) / 2 +
      1 / (12 * w) - 1 / (360 * w ^ 3))
    (hhi : (w - 1 / 2) * lwHi - w + (183787708 / 10 ^ 8 : ℝ) / 2 + 1 / (12 * w) < hi) :
    Lg w lo hi := by
  have hw_pos : 0 < w := by linarith
  have hw_half : 0 < w - 1 / 2 := by linarith
  have hlog := Real.log_Gamma_eq_binetMu hw_pos
  have hmu_hi := Real.binetMu_lt_inv_twelve_mul hw_pos
  have h2 := Real.neg_one_pow_mul_binetMu_sub_sum_pos hw_pos 2
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at h2
  norm_num at h2
  have hmu_lo : 1 / (12 * w) - 1 / (360 * w ^ 3) < Real.binetMu w := by
    have heq : 1 / 6 / (2 * w) + -(1 / 30) / (12 * w ^ 3) =
        1 / (12 * w) - 1 / (360 * w ^ 3) := by ring
    linarith
  have h2pi := log_two_pi_bounds
  dsimp [Iv] at hlw h2pi
  have hm1 := mul_lt_mul_of_pos_left hlw.1 hw_half
  have hm2 := mul_lt_mul_of_pos_left hlw.2 hw_half
  exact ⟨by linarith, by linarith⟩

private theorem log_Gamma_one_half_bounds : Lg (1 / 2) (5723649 / 10 ^ 7) (5723650 / 10 ^ 7) := by
  rw [Lg, Iv, Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le]
  have hp := log_pi_bounds
  dsimp [Iv] at hp
  exact ⟨by linarith, by linarith⟩

private theorem log_Gamma_one_fourth_bounds :
    Lg (1 / 4) (12880223 / 10 ^ 7) (12880232 / 10 ^ 7) := by
  have hP : (77647378206234378194143115625 / 1099511627776 : ℝ) =
      ∏ j ∈ Finset.range 20, ((1 / 4 : ℝ) + j) := by norm_num [Finset.prod_range_succ]
  have hlP := log_bounds (q := 77647378206234378194143115625 / 1099511627776)
    (by norm_num) 27 8 7 (lo := 3879608806 / 10 ^ 8) (hi := 3879608809 / 10 ^ 8)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
  have hlw := log_bounds (q := 81 / 4) (by norm_num) 2 0 1
    (lo := 300815479 / 10 ^ 8) (hi := 300815480 / 10 ^ 8)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
  have hg81 := log_Gamma_stirling_bounds (w := 81 / 4) (by norm_num) hlw
    (lo := 400841104 / 10 ^ 7) (hi := 400841112 / 10 ^ 7) (by norm_num) (by norm_num)
  have hP_pos : (0 : ℝ) < 77647378206234378194143115625 / 1099511627776 := by norm_num
  have hgam := Gamma_add_nat_of_pos (by norm_num : (0 : ℝ) < 1 / 4) 20
  rw [← hP, show (1 / 4 : ℝ) + (20 : ℕ) = 81 / 4 by norm_num] at hgam
  have hlog : Real.log (Real.Gamma (81 / 4)) =
      Real.log (77647378206234378194143115625 / 1099511627776) +
        Real.log (Real.Gamma (1 / 4)) := by
    rw [hgam, Real.log_mul hP_pos.ne'
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne']
  dsimp [Lg, Iv] at hlP hg81 ⊢
  exact ⟨by linarith, by linarith⟩

private theorem log_Gamma_three_fourths_bounds :
    Lg (3 / 4) (2032802 / 10 ^ 7) (2032813 / 10 ^ 7) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4) = Real.pi / 4 by ring,
    Real.sin_pi_div_four] at href
  have hprod : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    rw [href]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]; ring_nf; rw [Real.sq_sqrt zero_le_two]
  have hlog : Real.log (Real.Gamma (1 / 4)) + Real.log (Real.Gamma (3 / 4)) =
      Real.log Real.pi + Real.log 2 / 2 := by
    rw [← Real.log_mul (Real.Gamma_pos_of_pos (by norm_num)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne', hprod,
      Real.log_mul Real.pi_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne',
      Real.log_sqrt zero_le_two]
  have hpi := log_pi_bounds
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h14 := log_Gamma_one_fourth_bounds
  dsimp [Lg, Iv] at hpi h14 ⊢
  exact ⟨by linarith, by linarith⟩

private theorem lg_nat (k : ℕ) (w : ℝ) (a b c : ℤ) {lo hi : ℝ}
    (hcond : w = (k : ℝ) + 1 ∧ LogCheck (k.factorial : ℝ) a b c lo hi) : Lg w lo hi := by
  rw [Lg, hcond.1, Real.Gamma_nat_eq_factorial]
  exact log_bounds (Nat.cast_pos.mpr (Nat.factorial_pos k)) a b c hcond.2

private theorem lg_shift {r : ℝ} (hr : 0 < r) (k : ℕ) (w P : ℝ) (a b c : ℤ) (lpLo lpHi : ℝ)
    {rpLo rpHi lo hi : ℝ} (hGr : Lg r rpLo rpHi)
    (hcond : w = r + k ∧ P = ∏ j ∈ Finset.range k, (r + j) ∧ 0 < P ∧
      LogCheck P a b c lpLo lpHi ∧ lo < rpLo + lpLo ∧ rpHi + lpHi < hi) : Lg w lo hi := by
  rcases hcond with ⟨hw, hP, hP_pos, h_ivP, hlo, hhi⟩
  have hlP := log_bounds hP_pos a b c h_ivP
  dsimp [Lg, Iv] at hGr hlP
  rw [Lg, Iv, hw, Gamma_add_nat_of_pos hr k, ← hP,
    Real.log_mul hP_pos.ne' (Real.Gamma_pos_of_pos hr).ne']
  exact ⟨by linarith, by linarith⟩

private theorem lg_stirling (w : ℝ) (a b c : ℤ) (lwLo lwHi : ℝ) {lo hi : ℝ}
    (hcond : 1 ≤ w ∧ LogCheck w a b c lwLo lwHi ∧
      lo < (w - 1 / 2) * lwLo - w + (183787706 / 10 ^ 8 : ℝ) / 2 +
        1 / (12 * w) - 1 / (360 * w ^ 3) ∧
      (w - 1 / 2) * lwHi - w + (183787708 / 10 ^ 8 : ℝ) / 2 + 1 / (12 * w) < hi) :
    Lg w lo hi :=
  log_Gamma_stirling_bounds hcond.1 (log_bounds (by linarith) a b c hcond.2.1)
    hcond.2.2.1 hcond.2.2.2

private theorem cleared_lt_of_bounds {α β m gaLo gaHi gmLo gmHi lmLo lmHi : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hβ0 : 0 < β) (hβ1 : 1 < β)
    (hga : Lg (α + 1) gaLo gaHi) (hgm : Lg (m * α + 1) gmLo gmHi) (hlm : Iv (Real.log m) lmLo lmHi)
    (hgap : (β - 1) * (m * α) * lmHi < β * gmLo - β * m * gaHi) :
    (β - 1) * (m * α) * Real.log m <
      β * Real.log (Real.Gamma (m * α + 1)) - β * m * Real.log (Real.Gamma (α + 1)) := by
  dsimp [Lg, Iv] at hga hgm hlm
  have h1 := mul_lt_mul_of_pos_left hlm.2 (by positivity : 0 < (β - 1) * (m * α))
  have h2 := mul_lt_mul_of_pos_left hgm.1 hβ0
  have h3 := mul_lt_mul_of_pos_left hga.2 (by positivity : 0 < β * m)
  linarith

private theorem cleared_le_of_bounds {α β m gaLo gaHi gmLo gmHi lmLo lmHi : ℝ}
    (hα : 0 < α) (hm : 0 < m) (hβ0 : 0 < β) (hβ1 : 1 < β)
    (hga : Lg (α + 1) gaLo gaHi) (hgm : Lg (m * α + 1) gmLo gmHi) (hlm : Iv (Real.log m) lmLo lmHi)
    (hgap : β * gmHi - β * m * gaLo ≤ (β - 1) * (m * α) * lmLo) :
    β * Real.log (Real.Gamma (m * α + 1)) - β * m * Real.log (Real.Gamma (α + 1)) ≤
      (β - 1) * (m * α) * Real.log m := by
  dsimp [Lg, Iv] at hga hgm hlm
  have h1 := mul_lt_mul_of_pos_left hlm.1 (by positivity : 0 < (β - 1) * (m * α))
  have h2 := mul_lt_mul_of_pos_left hgm.2 hβ0
  have h3 := mul_lt_mul_of_pos_left hga.1 (by positivity : 0 < β * m)
  linarith

private theorem threshold_two_of_cleared_bounds
    {α β wA w2 gaLo gaHi g2Lo g2Hi l2Lo l2Hi : ℝ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : 1 < β)
    (hga : Lg wA gaLo gaHi) (hg2 : Lg w2 g2Lo g2Hi) (hl2 : Iv (Real.log 2) l2Lo l2Hi)
    (hcond : wA = α + 1 ∧ w2 = (2 : ℝ) * α + 1 ∧
      (β - 1) * (2 * α) * l2Hi < β * g2Lo - β * 2 * gaHi) : thresholdN α β = 2 := by
  rcases hcond with ⟨hwA, hw2, hgap⟩
  rw [hwA] at hga; rw [hw2] at hg2
  refine thresholdN_eq_of_iff hα hβ0 (threshold_eq_of_cleared hα hβ0 le_rfl
    (fun h ↦ absurd h (by norm_num)) ?_)
  simpa using cleared_lt_of_bounds hα two_pos hβ0 hβ1 hga hg2 hl2 hgap

private theorem threshold_of_cleared_bounds
    {α β wA wP wS gaLo gaHi gmPLo gmPHi lmPLo lmPHi gmSLo gmSHi lmSLo lmSHi : ℝ} {M N : ℕ}
    (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : 1 < β) (hM2 : 2 ≤ M)
    (hga : Lg wA gaLo gaHi) (hgmP : Lg wP gmPLo gmPHi) (hlmP : Iv (Real.log M) lmPLo lmPHi)
    (hgmS : Lg wS gmSLo gmSHi) (hlmS : Iv (Real.log N) lmSLo lmSHi)
    (hcond : M + 1 = N ∧ wA = α + 1 ∧ wP = (M : ℝ) * α + 1 ∧ wS = (N : ℝ) * α + 1 ∧
      β * gmPHi - β * M * gaLo ≤ (β - 1) * (M * α) * lmPLo ∧
      (β - 1) * (N * α) * lmSHi < β * gmSLo - β * N * gaHi) : thresholdN α β = N := by
  rcases hcond with ⟨hMN, hwA, hwP, hwS, hgapP, hgapS⟩
  have hN2 : 2 ≤ N := by omega
  have hNM : N - 1 = M := by omega
  rw [hwA] at hga; rw [hwP] at hgmP; rw [hwS] at hgmS
  refine thresholdN_eq_of_iff hα hβ0 (threshold_eq_of_cleared hα hβ0 hN2 ?_ ?_)
  · intro _; rw [hNM]
    exact cleared_le_of_bounds hα (by exact_mod_cast (by omega : 0 < M)) hβ0 hβ1
      hga hgmP hlmP hgapP
  · exact cleared_lt_of_bounds hα (by exact_mod_cast (by omega : 0 < N)) hβ0 hβ1
      hga hgmS hlmS hgapS

private theorem threshold_two_of_le {α β₁ β₂ : ℝ} (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂)
    (h2 : thresholdN α β₂ = 2) : thresholdN α β₁ = 2 := by
  refine thresholdN_eq_of_iff hα hβ₁ fun n ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · by_contra hlt2
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl <;> simp only [Nat.cast_zero, Nat.cast_one, Real.log_zero,
      Real.log_one, zero_div] at hn <;> linarith
  · have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
    exact hβ₁₂.trans_lt ((beta_lt_iff_thresholdN_le hα hβ₂ n).mpr (h2 ▸ hn))

private theorem lm_2 : Iv (Real.log 2) (693147 / 10 ^ 6) (173287 / 250000) :=
  log_bounds (by norm_num) 1 0 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_3 : Iv (Real.log 3) (274653 / 250000) (1098613 / 10 ^ 6) :=
  log_bounds (by norm_num) 0 1 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_4 : Iv (Real.log 4) (693147 / 500000) (277259 / 200000) :=
  log_bounds (by norm_num) 2 0 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_5 : Iv (Real.log 5) (1609437 / 10 ^ 6) (804719 / 500000) :=
  log_bounds (by norm_num) 0 0 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_6 : Iv (Real.log 6) (1791759 / 10 ^ 6) (22397 / 12500) :=
  log_bounds (by norm_num) 1 1 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_7 : Iv (Real.log 7) (194591 / 10 ^ 5) (1945911 / 10 ^ 6) :=
  log_bounds (by norm_num) 2 (-1) 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_8 : Iv (Real.log 8) (2079441 / 10 ^ 6) (1039721 / 500000) :=
  log_bounds (by norm_num) 3 0 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_9 : Iv (Real.log 9) (274653 / 125000) (87889 / 40000) :=
  log_bounds (by norm_num) 0 2 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_10 : Iv (Real.log 10) (460517 / 200000) (1151293 / 500000) :=
  log_bounds (by norm_num) 1 0 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_11 : Iv (Real.log 11) (479579 / 200000) (299737 / 125000) :=
  log_bounds (by norm_num) 1 3 (-1) (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_12 : Iv (Real.log 12) (1242453 / 500000) (2484907 / 10 ^ 6) :=
  log_bounds (by norm_num) 2 1 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_22 : Iv (Real.log 22) (1545521 / 500000) (3091043 / 10 ^ 6) :=
  log_bounds (by norm_num) (-1) 2 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_23 : Iv (Real.log 23) (1567747 / 500000) (627099 / 200000) :=
  log_bounds (by norm_num) (-1) 2 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_24 : Iv (Real.log 24) (3178053 / 10 ^ 6) (1589027 / 500000) :=
  log_bounds (by norm_num) 0 0 2 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_33 : Iv (Real.log 33) (3496507 / 10 ^ 6) (874127 / 250000) :=
  log_bounds (by norm_num) 2 (-1) 2 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_34 : Iv (Real.log 34) (88159 / 25000) (3526361 / 10 ^ 6) :=
  log_bounds (by norm_num) 2 2 0 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_59 : Iv (Real.log 59) (4077537 / 10 ^ 6) (2038769 / 500000) :=
  log_bounds (by norm_num) 2 1 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_60 : Iv (Real.log 60) (511793 / 125000) (818869 / 200000) :=
  log_bounds (by norm_num) 2 1 1 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_116 : Iv (Real.log 116) (475359 / 10 ^ 5) (4753591 / 10 ^ 6) :=
  log_bounds (by norm_num) (-1) 2 2 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_117 : Iv (Real.log 117) (4762173 / 10 ^ 6) (2381087 / 500000) :=
  log_bounds (by norm_num) 0 0 3 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_355 : Iv (Real.log 355) (5872117 / 10 ^ 6) (2936059 / 500000) :=
  log_bounds (by norm_num) 0 1 3 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lm_356 : Iv (Real.log 356) (587493 / 10 ^ 5) (5874931 / 10 ^ 6) :=
  log_bounds (by norm_num) 0 1 3 (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_5_4 : Lg (5 / 4) (-49137 / 500000) (-9827 / 10 ^ 5) :=
  lg_shift (by norm_num) 1 (5 / 4) (1 / 4) (-2) 0 0
    (-433217 / 312500) (-13862943 / 10 ^ 7) log_Gamma_one_fourth_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_3_2 : Lg (3 / 2) (-7549 / 62500) (-120781 / 10 ^ 6) :=
  lg_shift (by norm_num) 1 (3 / 2) (1 / 2) (-1) 0 0
    (-433217 / 625000) (-6931471 / 10 ^ 7) log_Gamma_one_half_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_7_4 : Lg (7 / 4) (-84403 / 10 ^ 6) (-84399 / 10 ^ 6) :=
  lg_shift (by norm_num) 1 (7 / 4) (3 / 4) (-2) 1 0
    (-2876821 / 10 ^ 7) (-143841 / 500000) log_Gamma_three_fourths_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_2 : Lg (2) (-1 / 10 ^ 8) (1 / 10 ^ 8) := by
  norm_num [Lg, Iv, Real.Gamma_two]
private theorem lg_9_4 : Lg (9 / 4) (12487 / 10 ^ 5) (62437 / 500000) :=
  lg_shift (by norm_num) 2 (9 / 4) (5 / 16) 0 (-1) 0
    (-11631509 / 10 ^ 7) (-2907877 / 2500000) log_Gamma_one_fourth_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_5_2 : Lg (5 / 2) (284681 / 10 ^ 6) (71171 / 250000) :=
  lg_shift (by norm_num) 2 (5 / 2) (3 / 4) (-2) 1 0
    (-2876821 / 10 ^ 7) (-143841 / 500000) log_Gamma_one_half_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_11_4 : Lg (11 / 4) (118803 / 250000) (475217 / 10 ^ 6) :=
  lg_shift (by norm_num) 2 (11 / 4) (21 / 16) 2 (-1) 0
    (2719337 / 10 ^ 7) (1359669 / 5000000) log_Gamma_three_fourths_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_3 : Lg (3) (693147 / 10 ^ 6) (173287 / 250000) :=
  lg_nat 2 (3) 1 0 0
    (by norm_num [Nat.factorial, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_13_4 : Lg (13 / 4) (4679 / 5000) (233951 / 250000) :=
  lg_shift (by norm_num) 3 (13 / 4) (45 / 64) 1 (-1) 0
    (-1761103 / 5000000) (-704441 / 2000000) log_Gamma_one_fourth_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_7_2 : Lg (7 / 2) (300243 / 250000) (48039 / 40000) :=
  lg_shift (by norm_num) 3 (7 / 2) (15 / 8) 1 0 0
    (3143043 / 5000000) (6286087 / 10 ^ 7) log_Gamma_one_half_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_4 : Lg (4) (1791759 / 10 ^ 6) (22397 / 12500) :=
  lg_nat 3 (4) 1 1 0
    (by norm_num [Nat.factorial, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_19_4 : Lg (19 / 4) (2808569 / 10 ^ 6) (2808573 / 10 ^ 6) :=
  lg_shift (by norm_num) 4 (19 / 4) (3465 / 256) (-1) 3 0
    (3256613 / 1250000) (5210581 / 2000000) log_Gamma_three_fourths_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_5 : Lg (5) (3178053 / 10 ^ 6) (1589027 / 500000) :=
  lg_nat 4 (5) 0 0 2
    (by norm_num [Nat.factorial, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_11_2 : Lg (11 / 2) (989453 / 250000) (494727 / 125000) :=
  lg_shift (by norm_num) 5 (11 / 2) (945 / 32) 1 1 1
    (3385449 / 10 ^ 6) (33854491 / 10 ^ 7) log_Gamma_one_half_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_6 : Lg (6) (4787491 / 10 ^ 6) (1196873 / 250000) :=
  lg_nat 5 (6) 0 0 3
    (by norm_num [Nat.factorial, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_7 : Lg (7) (6579251 / 10 ^ 6) (1644813 / 250000) :=
  lg_nat 6 (7) 1 1 3
    (by norm_num [Nat.factorial, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_31_4 : Lg (31 / 4) (501591 / 62500) (401273 / 50000) :=
  lg_shift (by norm_num) 7 (31 / 4) (40883535 / 16384) 2 0 4
    (39110887 / 5000000) (3128871 / 400000) log_Gamma_three_fourths_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_17_2 : Lg (17 / 2) (4774633 / 500000) (9549269 / 10 ^ 6) :=
  lg_shift (by norm_num) 8 (17 / 2) (2027025 / 256) (-1) 0 6
    (89769023 / 10 ^ 7) (1402641 / 156250) log_Gamma_one_half_bounds
    (by norm_num [Finset.prod_range_succ, LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_37_4 : Lg (37 / 4) (5571699 / 500000) (5571703 / 500000) :=
  lg_stirling (37 / 4) 0 2 0 (4449247 / 2000000) (5561559 / 2500000)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_19_2 : Lg (19 / 2) (11689331 / 10 ^ 6) (5844669 / 500000) :=
  lg_stirling (19 / 2) 1 0 1 (22512917 / 10 ^ 7) (11256459 / 5000000)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_39_4 : Lg (39 / 4) (12242203 / 10 ^ 6) (1224221 / 10 ^ 5) :=
  lg_stirling (39 / 4) 1 0 1 (355823 / 156250) (22772673 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_12 : Lg (12) (8751153 / 500000) (2187789 / 125000) :=
  lg_stirling (12) 2 1 0 (12424533 / 5000000) (24849067 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_25_2 : Lg (25 / 2) (3746869 / 200000) (18734351 / 10 ^ 6) :=
  lg_stirling (25 / 2) (-1) 0 2 (12628643 / 5000000) (25257287 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_13 : Lg (13) (4996803 / 250000) (9993609 / 500000) :=
  lg_stirling (13) (-1) 0 2 (25649493 / 10 ^ 7) (12824747 / 5000000)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_35_2 : Lg (35 / 2) (4010139 / 125000) (32081117 / 10 ^ 6) :=
  lg_stirling (35 / 2) 1 2 0 (3577751 / 1250000) (28622009 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_73_4 : Lg (73 / 4) (1069451 / 31250) (34222437 / 10 ^ 6) :=
  lg_stirling (73 / 4) 1 2 0 (580833 / 200000) (29041651 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_30 : Lg (30) (14251407 / 200000) (71257041 / 10 ^ 6) :=
  lg_stirling (30) 1 1 1 (34011973 / 10 ^ 7) (17005987 / 5000000)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_121_4 : Lg (121 / 4) (72104201 / 10 ^ 6) (72104207 / 10 ^ 6) :=
  lg_stirling (121 / 4) 1 1 1 (34094961 / 10 ^ 7) (17047481 / 5000000)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_61_2 : Lg (61 / 2) (72953467 / 10 ^ 6) (72953473 / 10 ^ 6) :=
  lg_stirling (61 / 2) 1 1 1 (17088633 / 5000000) (34177267 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_31 : Lg (31) (14931647 / 200000) (74658241 / 10 ^ 6) :=
  lg_stirling (31) 1 1 1 (1073121 / 312500) (34339873 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_359_4 : Lg (359 / 4) (62505923 / 200000) (156264813 / 500000) :=
  lg_stirling (359 / 4) 1 2 1 (1124257 / 250000) (44970281 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])
private theorem lg_90 : Lg (90) (156826411 / 500000) (156826417 / 500000) :=
  lg_stirling (90) 1 2 1 (2812381 / 625000) (44998097 / 10 ^ 7)
    (by norm_num [LogCheck, LogTermLo, LogTermHi, mulIvLo, mulIvHi])

/-- Table 1 (`tab:CI3`), row `α = 1 / 4`. -/
theorem table1_alpha_one_fourth :
    thresholdN (1 / 4) 1 = 2 ∧ thresholdN (1 / 4) (3 / 2) = 7 ∧
      thresholdN (1 / 4) 2 = 34 ∧ thresholdN (1 / 4) (5 / 2) = 117 ∧
      thresholdN (1 / 4) 3 = 356 := by
  refine ⟨thresholdN_eq_two_of_le_one (by norm_num) one_pos le_rfl, ?_, ?_, ?_, ?_⟩
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_4 lg_5_2 lm_6 lg_11_4 lm_7 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_4 lg_37_4 lm_33 lg_19_2 lm_34 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_4 lg_30 lm_116 lg_121_4 lm_117 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_4 lg_359_4 lm_355 lg_90 lm_356 (by norm_num)

/-- Table 1 (`tab:CI3`), row `α = 1 / 2`. -/
theorem table1_alpha_one_half :
    thresholdN (1 / 2) 1 = 2 ∧ thresholdN (1 / 2) (3 / 2) = 2 ∧
      thresholdN (1 / 2) 2 = 9 ∧ thresholdN (1 / 2) (5 / 2) = 24 ∧
      thresholdN (1 / 2) 3 = 60 := by
  refine ⟨thresholdN_eq_two_of_le_one (by norm_num) one_pos le_rfl, ?_, ?_, ?_, ?_⟩
  · exact threshold_two_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num)
      lg_3_2 lg_2 lm_2 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_3_2 lg_5 lm_8 lg_11_2 lm_9 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_3_2 lg_25_2 lm_23 lg_13 lm_24 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_3_2 lg_61_2 lm_59 lg_31 lm_60 (by norm_num)

/-- Table 1 (`tab:CI3`), row `α = 3 / 4`. -/
theorem table1_alpha_three_fourths :
    thresholdN (3 / 4) 1 = 2 ∧ thresholdN (3 / 4) (3 / 2) = 2 ∧
      thresholdN (3 / 4) 2 = 4 ∧ thresholdN (3 / 4) (5 / 2) = 10 ∧
      thresholdN (3 / 4) 3 = 23 := by
  refine ⟨thresholdN_eq_two_of_le_one (by norm_num) one_pos le_rfl, ?_, ?_, ?_, ?_⟩
  · exact threshold_two_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num)
      lg_7_4 lg_5_2 lm_2 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_7_4 lg_13_4 lm_3 lg_4 lm_4 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_7_4 lg_31_4 lm_9 lg_17_2 lm_10 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_7_4 lg_35_2 lm_22 lg_73_4 lm_23 (by norm_num)

/-- Table 1 (`tab:CI3`), row `α = 1`. -/
theorem table1_alpha_one :
    thresholdN 1 1 = 2 ∧ thresholdN 1 (3 / 2) = 2 ∧ thresholdN 1 2 = 3 ∧
      thresholdN 1 (5 / 2) = 6 ∧ thresholdN 1 3 = 12 := by
  refine ⟨thresholdN_eq_two_of_le_one one_pos one_pos le_rfl, ?_, thresholdN_one_two, ?_, ?_⟩
  · exact threshold_two_of_cleared_bounds one_pos (by norm_num) (by norm_num)
      lg_2 lg_3 lm_2 (by norm_num)
  · exact threshold_of_cleared_bounds one_pos (by norm_num) (by norm_num) (by norm_num)
      lg_2 lg_6 lm_5 lg_7 lm_6 (by norm_num)
  · exact threshold_of_cleared_bounds one_pos (by norm_num) (by norm_num) (by norm_num)
      lg_2 lg_12 lm_11 lg_13 lm_12 (by norm_num)

/-- Table 1 (`tab:CI3`), row `α = 5 / 4`. -/
theorem table1_alpha_five_fourths :
    thresholdN (5 / 4) 1 = 2 ∧ thresholdN (5 / 4) (3 / 2) = 2 ∧
      thresholdN (5 / 4) 2 = 2 ∧ thresholdN (5 / 4) (5 / 2) = 4 ∧
      thresholdN (5 / 4) 3 = 7 := by
  have h2 : thresholdN (5 / 4) 2 = 2 :=
    threshold_two_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num)
      lg_9_4 lg_7_2 lm_2 (by norm_num)
  refine ⟨thresholdN_eq_two_of_le_one (by norm_num) one_pos le_rfl,
    threshold_two_of_le (by norm_num) (by norm_num) (by norm_num) h2, h2, ?_, ?_⟩
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_9_4 lg_19_4 lm_3 lg_6 lm_4 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_9_4 lg_17_2 lm_6 lg_39_4 lm_7 (by norm_num)

/-- Table 1 (`tab:CI3`), row `α = 3 / 2`. -/
theorem table1_alpha_three_halves :
    thresholdN (3 / 2) 1 = 2 ∧ thresholdN (3 / 2) (3 / 2) = 2 ∧
      thresholdN (3 / 2) 2 = 2 ∧ thresholdN (3 / 2) (5 / 2) = 3 ∧
      thresholdN (3 / 2) 3 = 5 := by
  have h2 : thresholdN (3 / 2) 2 = 2 :=
    threshold_two_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num)
      lg_5_2 lg_4 lm_2 (by norm_num)
  refine ⟨thresholdN_eq_two_of_le_one (by norm_num) one_pos le_rfl,
    threshold_two_of_le (by norm_num) (by norm_num) (by norm_num) h2, h2, ?_, ?_⟩
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_2 lg_4 lm_2 lg_11_2 lm_3 (by norm_num)
  · exact threshold_of_cleared_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lg_5_2 lg_7 lm_4 lg_17_2 lm_5 (by norm_num)

/-- Table 1 (`tab:CI3`): all 30 values of `thresholdN α β` for
`α ∈ {1/4, 1/2, 3/4, 1, 5/4, 3/2}` and `β ∈ {1, 3/2, 2, 5/2, 3}`. -/
theorem table1_CI3 :
    (thresholdN (1 / 4) 1 = 2 ∧ thresholdN (1 / 4) (3 / 2) = 7 ∧
      thresholdN (1 / 4) 2 = 34 ∧ thresholdN (1 / 4) (5 / 2) = 117 ∧
      thresholdN (1 / 4) 3 = 356) ∧
    (thresholdN (1 / 2) 1 = 2 ∧ thresholdN (1 / 2) (3 / 2) = 2 ∧
      thresholdN (1 / 2) 2 = 9 ∧ thresholdN (1 / 2) (5 / 2) = 24 ∧
      thresholdN (1 / 2) 3 = 60) ∧
    (thresholdN (3 / 4) 1 = 2 ∧ thresholdN (3 / 4) (3 / 2) = 2 ∧
      thresholdN (3 / 4) 2 = 4 ∧ thresholdN (3 / 4) (5 / 2) = 10 ∧
      thresholdN (3 / 4) 3 = 23) ∧
    (thresholdN 1 1 = 2 ∧ thresholdN 1 (3 / 2) = 2 ∧
      thresholdN 1 2 = 3 ∧ thresholdN 1 (5 / 2) = 6 ∧
      thresholdN 1 3 = 12) ∧
    (thresholdN (5 / 4) 1 = 2 ∧ thresholdN (5 / 4) (3 / 2) = 2 ∧
      thresholdN (5 / 4) 2 = 2 ∧ thresholdN (5 / 4) (5 / 2) = 4 ∧
      thresholdN (5 / 4) 3 = 7) ∧
    (thresholdN (3 / 2) 1 = 2 ∧ thresholdN (3 / 2) (3 / 2) = 2 ∧
      thresholdN (3 / 2) 2 = 2 ∧ thresholdN (3 / 2) (5 / 2) = 3 ∧
      thresholdN (3 / 2) 3 = 5) :=
  ⟨table1_alpha_one_fourth, table1_alpha_one_half, table1_alpha_three_fourths,
    table1_alpha_one, table1_alpha_five_fourths, table1_alpha_three_halves⟩

end Papers.arxiv_2604_10395
