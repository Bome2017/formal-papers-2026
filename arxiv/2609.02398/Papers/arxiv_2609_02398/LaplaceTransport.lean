module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.ConvexOrder.IntegratedSurvival
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2609_02398.Hinge
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Laplace.Affine

/-!
# Moment-Generating Function Transport and Laplace Benchmark Stop-Loss Bounds

This module formalizes MGF transport under convex order and the properties of the centered
Laplace benchmark (`dfn:laplace`, `lem:stoploss`, `eqn:lb`, `lem:transport`) for
`arXiv:2609.02398v1`:

1. Extended exponential-moment transport (`lem:transport`): representation of `∫⁻ x, exp (l * x) ∂μ`
   via the Laplace-weighted stop-loss integral for `l > 0`, monotonicity of `ℝ≥0∞`-valued
   exponential moments, and `mgf` monotonicity under `IsConvexOrderLe`.
2. Benchmark Laplace properties (`dfn:laplace`): unit mean absolute deviation `∫ |x| ∂L = 1`,
   exact MGF `1 / (1 - λ ^ 2)` on `|λ| < 1`, and scaling `(laplaceMeasure 0 1).map (b * ·)`.
3. Explicit Laplace stop-loss transform (`lem:stoploss`, `eqn:explicit`), derivative on `[0, ∞)`,
   positivity/trivial bounds, and the supporting tangent-line lower bound (`eqn:lb`).

## Main declarations

* `lintegral_exp_mul_eq_lintegral_callPriceMeasure`,
  `lintegral_exp_mul_le_of_isConvexOrderLe`,
  `mgf_le_of_isConvexOrderLe`
* `laplaceMeasure_map_const_mul`, `integral_abs_laplaceMeasure_zero`,
  `mgf_id_laplaceMeasure_zero_one`
* `callPriceMeasure_laplaceMeasure_eq`,
  `hasDerivWithinAt_callPriceMeasure_laplaceMeasure`,
  `hasDerivWithinAt_callPriceMeasure_laplaceMeasure_zero`,
  `hasDerivAt_callPriceMeasure_laplaceMeasure`,
  `callPriceMeasure_laplaceMeasure_ge_max`,
  `callPriceMeasure_laplaceMeasure_ge_tangent`

## Source correspondence

Read against `sections/intro.tex` and
`sections/app_se.tex` (`arXiv:2609.02398v1`):

* `\label{dfn:laplace}`: `laplaceMeasure_map_const_mul`, `integral_abs_laplaceMeasure_zero`,
  `mgf_id_laplaceMeasure_zero_one`.
* `\label{lem:transport}`: `lintegral_exp_mul_eq_lintegral_callPriceMeasure`,
  `lintegral_exp_mul_le_of_isConvexOrderLe`, `mgf_le_of_isConvexOrderLe`.
* `\label{lem:stoploss}` and `\label{eqn:explicit}`: `callPriceMeasure_laplaceMeasure_eq`,
  `hasDerivWithinAt_callPriceMeasure_laplaceMeasure`,
  `hasDerivWithinAt_callPriceMeasure_laplaceMeasure_zero`,
  `hasDerivAt_callPriceMeasure_laplaceMeasure`,
  `callPriceMeasure_laplaceMeasure_ge_max`.
* `\label{eqn:lb}`: `callPriceMeasure_laplaceMeasure_ge_tangent`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### Moment generating function transport (`lem:transport`) -/

section MGFTransport

private lemma lintegral_callPayoff_mul_exp_eq {l : ℝ} (hl : 0 < l) (x : ℝ) :
    ENNReal.ofReal (l ^ 2) * ∫⁻ t, ENNReal.ofReal (callPayoff t x * Real.exp (l * t)) =
      ENNReal.ofReal (Real.exp (l * x)) := by
  let h : ℝ → ℝ := fun u ↦ max u 0 * Real.exp (-(l * u))
  have hh_int : Integrable h volume := by
    have hIic : IntegrableOn h (Set.Iic 0) volume :=
      (integrableOn_zero (s := Set.Iic 0)).congr_fun (fun u (hu : u ≤ 0) ↦ by
        simp [h, max_eq_right hu]) measurableSet_Iic
    have hIoi : IntegrableOn h (Set.Ioi 0) volume :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hl).congr_fun
        (fun u (hu : 0 < u) ↦ by simp [h, max_eq_left hu.le]) measurableSet_Ioi
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have hh_val : ∫ u, h u = 1 / l ^ 2 := by
    have h0 : ∫ u in Set.Iic (0 : ℝ), h u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u (hu : u ≤ 0) ↦ by simp [h, max_eq_right hu]
    have hpos : ∫ u in Set.Ioi (0 : ℝ), h u = 1 / l ^ 2 := by
      have hi := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 hl
      simpa [pow_one, Nat.factorial_one, Nat.cast_one] using
        (setIntegral_congr_fun measurableSet_Ioi (fun u (hu : 0 < u) ↦ by
          dsimp only [h]; rw [max_eq_left hu.le, pow_one])).trans hi
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hh_int.integrableOn hh_int.integrableOn, h0, hpos, zero_add]
  have hcomp : (fun t : ℝ ↦ callPayoff t x * Real.exp (l * t)) =
      fun t ↦ Real.exp (l * x) * h (x - t) := by
    ext t
    simp only [callPayoff_apply, h]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hsub_int : Integrable (fun t : ℝ ↦ callPayoff t x * Real.exp (l * t)) volume := by
    rw [hcomp]
    exact (hh_int.comp_sub_left x).const_mul _
  have hsub_val : ∫ t : ℝ, callPayoff t x * Real.exp (l * t) =
      Real.exp (l * x) * (1 / l ^ 2) := by
    rw [hcomp, integral_const_mul, integral_sub_left_eq_self h volume x, hh_val]
  rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (ae_of_all _ fun t ↦ mul_nonneg (callPayoff_nonneg t x) (Real.exp_pos _).le),
    hsub_val, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hl0 : l ≠ 0 := hl.ne'
  field_simp

/-- **MGF stop-loss transport identity**: for any Borel probability measure `μ` on `ℝ` with
integrable identity and any `0 < l`,
`∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂μ =
  ENNReal.ofReal (l ^ 2) * ∫⁻ t, ENNReal.ofReal (callPriceMeasure μ t * Real.exp (l * t))`. -/
theorem lintegral_exp_mul_eq_lintegral_callPriceMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂μ =
      ENNReal.ofReal (l ^ 2) * ∫⁻ t, ENNReal.ofReal (callPriceMeasure μ t * Real.exp (l * t)) := by
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (l * x))) =
      fun x ↦ ENNReal.ofReal (l ^ 2) * ∫⁻ t, ENNReal.ofReal (callPayoff t x * Real.exp (l * t)) :=
    funext fun x ↦ (lintegral_callPayoff_mul_exp_eq hl x).symm
  have hm : Measurable (Function.uncurry fun x t : ℝ ↦
      ENNReal.ofReal (callPayoff t x * Real.exp (l * t))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [callPayoff_apply]
    fun_prop
  have hm_int : Measurable (fun x : ℝ ↦ ∫⁻ t, ENNReal.ofReal (callPayoff t x * Real.exp (l * t))) :=
    hm.lintegral_prod_right'
  rw [hpt, lintegral_const_mul _ hm_int]
  congr 1
  exact (lintegral_lintegral_swap (f := fun x t : ℝ ↦
      ENNReal.ofReal (callPayoff t x * Real.exp (l * t))) hm.aemeasurable).trans
    (lintegral_congr fun t ↦ by
      have hmul : (fun x : ℝ ↦ ENNReal.ofReal (callPayoff t x * Real.exp (l * t))) =
          fun x ↦ ENNReal.ofReal (callPayoff t x) * ENNReal.ofReal (Real.exp (l * t)) :=
        funext fun x ↦ ENNReal.ofReal_mul (callPayoff_nonneg t x)
      rw [hmul, lintegral_mul_const _ (f := fun x ↦ ENNReal.ofReal (callPayoff t x))
          (ENNReal.measurable_ofReal.comp
            (lipschitzWith_one_callPayoff_right t).continuous.measurable),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_callPayoff_of_integrable_id hμ t)
          (ae_of_all _ fun x ↦ callPayoff_nonneg t x),
        ← callPriceMeasure_apply, ← ENNReal.ofReal_mul (callPriceMeasure_nonneg μ t)])

/-- **Extended exponential-moment monotonicity under convex order**: if `IsConvexOrderLe μ ν` holds
for probability measures `μ, ν` on `ℝ`, then for every `l : ℝ`,
`∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂μ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (l * y)) ∂ν`. -/
theorem lintegral_exp_mul_le_of_isConvexOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsConvexOrderLe μ ν) (l : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (l * y)) ∂ν := by
  rcases lt_trichotomy l 0 with hl | rfl | hl
  · have hl_pos : 0 < -l := neg_pos.mpr hl
    have : IsProbabilityMeasure (μ.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have : IsProbabilityMeasure (ν.map Neg.neg) :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have hneg := isConvexOrderLe_map_neg h
    have hrewrite : ∀ (ξ : Measure ℝ),
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂ξ =
          ∫⁻ x, ENNReal.ofReal (Real.exp ((-l) * x)) ∂(ξ.map Neg.neg) := fun ξ ↦ by
      rw [lintegral_map (by fun_prop) measurable_neg]
      refine lintegral_congr fun x ↦ ?_
      rw [neg_mul, mul_neg, neg_neg]
    rw [hrewrite μ, hrewrite ν,
      lintegral_exp_mul_eq_lintegral_callPriceMeasure hneg.integrable_left hl_pos,
      lintegral_exp_mul_eq_lintegral_callPriceMeasure hneg.integrable_right hl_pos]
    exact mul_le_mul_right (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hneg.callPriceMeasure_le t) (Real.exp_pos _).le)) _
  · simp [measure_univ]
  · rw [lintegral_exp_mul_eq_lintegral_callPriceMeasure h.integrable_left hl,
      lintegral_exp_mul_eq_lintegral_callPriceMeasure h.integrable_right hl]
    exact mul_le_mul_right (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (h.callPriceMeasure_le t) (Real.exp_pos _).le)) _

/-- **MGF transport under convex order**: if `IsConvexOrderLe μ ν` holds for probability measures
`μ, ν` on `ℝ` and `y ↦ Real.exp (l * y)` is `ν`-integrable, then `x ↦ Real.exp (l * x)` is
`μ`-integrable and `mgf id μ l ≤ mgf id ν l`. -/
theorem mgf_le_of_isConvexOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsConvexOrderLe μ ν) {l : ℝ} (hν : Integrable (fun y ↦ Real.exp (l * y)) ν) :
    Integrable (fun x ↦ Real.exp (l * x)) μ ∧ mgf id μ l ≤ mgf id ν l := by
  have hle := lintegral_exp_mul_le_of_isConvexOrderLe h l
  have hν_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (l * y)) ∂ν < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hμ_int : Integrable (fun x ↦ Real.exp (l * x)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp (lt_of_le_of_lt hle hν_lt).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hμ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hν (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)] at hle
  exact ⟨hμ_int, hle⟩

end MGFTransport

/-! ### Laplace benchmark moments, scaling, and stop-loss bounds (`dfn:laplace`, `lem:stoploss`) -/

section LaplaceStopLoss

/-- Scaling of the centered unit Laplace measure: for `b ≠ 0`, pushforward by `x ↦ c * x` gives
`TauCeti.Probability.laplaceMeasure 0 (|c| * b)`. -/
theorem laplaceMeasure_map_const_mul {b c : ℝ} (hc : c ≠ 0) :
    (TauCeti.Probability.laplaceMeasure 0 b).map (fun x ↦ c * x) =
      TauCeti.Probability.laplaceMeasure 0 (|c| * b) := by
  simpa using TauCeti.Probability.laplaceMeasure_map_affine 0 b 0 hc

/-- First absolute moment of the centered Laplace measure (`dfn:laplace`):
`∫ y, |y| ∂(laplaceMeasure 0 b) = b` for `0 < b` (so `∫ y, |y| ∂(laplaceMeasure 0 1) = 1`). -/
theorem integral_abs_laplaceMeasure_zero {b : ℝ} (hb : 0 < b) :
    ∫ y : ℝ, |y| ∂TauCeti.Probability.laplaceMeasure 0 b = b := by
  simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 1

/-- Explicit moment generating function of the standard Laplace measure (`dfn:laplace`):
for `|l| < 1`, `mgf id (laplaceMeasure 0 1) l = (1 - l ^ 2)⁻¹`. -/
theorem mgf_id_laplaceMeasure_zero_one {l : ℝ} (hl : |l| < 1) :
    mgf id (TauCeti.Probability.laplaceMeasure 0 1) l = (1 - l ^ 2)⁻¹ := by
  have hl' : l ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := by
    rw [inv_one]; exact abs_lt.mp hl
  simpa using TauCeti.Probability.mgf_id_laplaceMeasure 0 hl'

/-- **Explicit Laplace stop-loss transform**: for `0 < b` and `0 ≤ t`,
`callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t = (b / 2) * Real.exp (-t / b)`. -/
theorem callPriceMeasure_laplaceMeasure_eq {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t = (b / 2) * Real.exp (-t / b) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  rw [callPriceMeasure_eq_setIntegral_survivalFun
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) 0) t]
  have hsurv : Set.EqOn (survivalFun (TauCeti.Probability.laplaceMeasure 0 b))
      (fun s ↦ (1 / 2) * Real.exp (-b⁻¹ * s)) (Set.Ioi t) := fun s (hs : t < s) ↦ by
    rw [survivalFun_eq_measureReal_Ioi,
      TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (ht.trans hs.le), sub_zero]
    have hexp : -s / b = -b⁻¹ * s := by ring
    rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsurv, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) t]
  have hb0 : b ≠ 0 := hb.ne'
  have hexp : -b⁻¹ * t = -t / b := by ring
  rw [hexp]
  field_simp

/-- Right-sided derivative of the Laplace stop-loss transform on `[0, ∞)`: for `0 < b` and
`0 ≤ t`, `HasDerivWithinAt (callPriceMeasure (laplaceMeasure 0 b)) (-1 / 2 * Real.exp (-t / b))
(Set.Ici 0) t`. -/
theorem hasDerivWithinAt_callPriceMeasure_laplaceMeasure {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    HasDerivWithinAt (callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b))
      (-1 / 2 * Real.exp (-t / b)) (Set.Ici 0) t := by
  have hb0 : b ≠ 0 := hb.ne'
  have hd : HasDerivAt (fun s : ℝ ↦ (b / 2) * Real.exp (-s / b))
      (-1 / 2 * Real.exp (-t / b)) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s / b) (-1 / b) t := by
      simpa using ((hasDerivAt_id t).neg.div_const b)
    refine ((hd1.exp).const_mul (b / 2)).congr_deriv ?_
    field_simp
  refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (callPriceMeasure_laplaceMeasure_eq hb ht)
  exact callPriceMeasure_laplaceMeasure_eq hb hs

/-- Right-hand derivative of the Laplace stop-loss transform at `0` on `[0, ∞)` is `-1 / 2`. -/
theorem hasDerivWithinAt_callPriceMeasure_laplaceMeasure_zero {b : ℝ} (hb : 0 < b) :
    HasDerivWithinAt (callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b))
      (-1 / 2) (Set.Ici 0) 0 := by
  simpa using hasDerivWithinAt_callPriceMeasure_laplaceMeasure hb le_rfl

/-- Derivative of the Laplace stop-loss transform at `t > 0`:
`HasDerivAt (callPriceMeasure (laplaceMeasure 0 b)) (-1 / 2 * Real.exp (-t / b)) t`. -/
theorem hasDerivAt_callPriceMeasure_laplaceMeasure {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b))
      (-1 / 2 * Real.exp (-t / b)) t := by
  have hd := hasDerivWithinAt_callPriceMeasure_laplaceMeasure hb ht.le
  exact hd.hasDerivAt (Ici_mem_nhds ht)

/-- Trivial and strict positivity bounds for the Laplace stop-loss transform: for `0 < b` and all
`t : ℝ`, `max 0 (-t) ≤ callPriceMeasure (laplaceMeasure 0 b) t` and
`0 < callPriceMeasure (laplaceMeasure 0 b) t`. -/
theorem callPriceMeasure_laplaceMeasure_ge_max {b : ℝ} (hb : 0 < b) (t : ℝ) :
    max 0 (-t) ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t ∧
      0 < callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hj := callPayoff_integral_le_callPriceMeasure
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) 0) t
  rw [TauCeti.Probability.integral_id_laplaceMeasure hb 0, callPayoff_apply, zero_sub] at hj
  have hmax : max 0 (-t) ≤ callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t := by
    rwa [max_comm]
  refine ⟨hmax, ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · rw [callPriceMeasure_laplaceMeasure_eq hb ht]
    exact mul_pos (half_pos hb) (Real.exp_pos _)
  · exact (lt_of_lt_of_le (neg_pos.mpr ht) (le_max_right 0 (-t))).trans_le hmax

/-- **Laplace stop-loss tangent bound** (`eqn:lb`): for `0 < b`, `p ∈ Set.Ioc 0 (1 / 2)`, and all
`t : ℝ`,
`b * (p * (1 + Real.log (1 / (2 * p)))) - p * t ≤ callPriceMeasure (laplaceMeasure 0 b) t`. -/
theorem callPriceMeasure_laplaceMeasure_ge_tangent {b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Set.Ioc 0 (1 / 2)) (t : ℝ) :
    b * (p * (1 + Real.log (1 / (2 * p)))) - p * t ≤
      callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hp0 : 0 < p := hp.1
  have hp_le : p ≤ 1 / 2 := hp.2
  have hlog_nn : 0 ≤ Real.log (1 / (2 * p)) :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < 2 * p)).mpr (by linarith))
  let tp : ℝ := b * Real.log (1 / (2 * p))
  have htp_nn : 0 ≤ tp := mul_nonneg hb.le hlog_nn
  have hval : callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) tp = b * p := by
    rw [callPriceMeasure_laplaceMeasure_eq hb htp_nn]
    have hdiv : -tp / b = -Real.log (1 / (2 * p)) := by
      simp only [tp]; field_simp [hb.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (2 * p)), one_div, inv_inv]
    ring
  have hd_within : HasDerivWithinAt (callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b))
      (-p) (Set.Ioi tp) tp := by
    have hd := (hasDerivWithinAt_callPriceMeasure_laplaceMeasure hb htp_nn).mono
      (Set.Ioi_subset_Ici htp_nn)
    have hdiv : -tp / b = -Real.log (1 / (2 * p)) := by
      simp only [tp]; field_simp [hb.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log (by positivity : 0 < 1 / (2 * p)), one_div, inv_inv] at hd
    exact hd.congr_deriv (by ring)
  have hconv := convexOn_callPriceMeasure
    (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) 0)
  have hsup : callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) tp + (-p) * (t - tp) ≤
      callPriceMeasure (TauCeti.Probability.laplaceMeasure 0 b) t := by
    rw [← hd_within.derivWithin (uniqueDiffWithinAt_Ioi tp)]
    exact convexOn_support_le_of_rightDeriv hconv tp t
  rw [hval] at hsup
  linarith [show b * (p * (1 + Real.log (1 / (2 * p)))) - p * t = b * p + (-p) * (t - tp) by
    simp only [tp]; ring]

end LaplaceStopLoss

end Papers.arxiv_2609_02398
