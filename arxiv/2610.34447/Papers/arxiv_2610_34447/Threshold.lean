module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Auxiliary
public import Papers.arxiv_2610_34447.Defs
public import Papers.arxiv_2610_34447.RadonMeasure
public import Papers.arxiv_2610_34447.ThresholdBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2610_34447.Convexity
import Papers.arxiv_2610_34447.EulerLagrange
import Papers.arxiv_2610_34447.Existence
import Papers.arxiv_2610_34447.Structure

/-!
# Height Integral Formula and Improved Nonexistence Threshold (`arXiv:2610.34447`, §§1 & 4)

This module formalizes the height representation formula for sign-changing minimizers, the upper
bound on attainable heights, and the improved nonexistence threshold (Theorem 2) of Marius Müller,
*An Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`), proved under standard Lean
axioms:

* `Papers.arxiv_2610_34447.shapeParamB`, `Papers.arxiv_2610_34447.shapeParamS`: the
  reparametrized shape parameters `b = c^2 / (1 - 2 a)^2` and
  `s = G⁻¹(c / 2) * (1 + (1 / θ) * (c^2 / (1 - 2 a)^2))`, together with positivity, geometric
  interpretations `b = v_u(a)^2` and `s = |u'(0)|`, and unique retrieval of `(a, c)` from
  `(b, s)`.
* `Papers.arxiv_2610_34447.height_eq_thresholdIntegral`: the height `h` of a two-zero minimizer
  equals `thresholdIntegral θ b s`.
* `Papers.arxiv_2610_34447.height_lt_improvedThreshold_of_isMinimizer` and
  `Papers.arxiv_2610_34447.height_le_improvedThreshold_of_isMinimizer`: for `θ > c₀^2`, any
  height `h > 0` admitting a minimizer satisfies `h < improvedThreshold θ` (hence
  `h ≤ improvedThreshold θ`).
* `Papers.arxiv_2610_34447.theorem_improved_nonexistence_threshold`: for `θ > c₀^2`, the
  improved threshold `h_* = improvedThreshold θ` is strictly positive, precludes minimizers for
  every `h ≥ h_*`, and satisfies `h_* < (1 / √θ) * (8 / c₀^2)`.

## Main declarations

* `Papers.arxiv_2610_34447.shapeParamB`, `Papers.arxiv_2610_34447.shapeParamS`
* `Papers.arxiv_2610_34447.shapeParamB_pos`, `Papers.arxiv_2610_34447.shapeParamS_pos`
* `Papers.arxiv_2610_34447.auxGInv_half_eq_of_shapeParam`,
  `Papers.arxiv_2610_34447.shapeParam_retrieve_c`,
  `Papers.arxiv_2610_34447.shapeParam_retrieve_a`
* `Papers.arxiv_2610_34447.shapeParamB_eq_vuCont_sq`,
  `Papers.arxiv_2610_34447.shapeParamS_eq_abs_derivFun_zero`
* `Papers.arxiv_2610_34447.height_eq_thresholdIntegral`
* `Papers.arxiv_2610_34447.height_lt_improvedThreshold_of_isMinimizer`,
  `Papers.arxiv_2610_34447.height_le_improvedThreshold_of_isMinimizer`
* `Papers.arxiv_2610_34447.theorem_improved_nonexistence_threshold`

## Source correspondence

* `AltCaffarelliElastica.tex`, §§1 & 4:
  * Eq.  (lines 1024–1027): `shapeParamB`, `shapeParamS`,
    `auxGInv_half_eq_of_shapeParam`, `shapeParam_retrieve_c`, `shapeParam_retrieve_a`,
    `shapeParamB_eq_vuCont_sq`, `shapeParamS_eq_abs_derivFun_zero`.
  * Proposition 4.1 (, , lines 1029–1081):
    `height_eq_thresholdIntegral`.
  * Corollary 4.2 (, , lines 1089–1101):
    `height_lt_improvedThreshold_of_isMinimizer`, `height_le_improvedThreshold_of_isMinimizer`.
  * Theorem 2 (, lines 237–242 & 1201–1203):
    `theorem_improved_nonexistence_threshold`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Reparametrized shape parameters `b` and `s` -/

/-- Shape parameter `b = c^2 / (1 - 2 a)^2` associated to `(a, c)`. -/
def shapeParamB (a c : ℝ) : ℝ :=
  c ^ 2 / (1 - 2 * a) ^ 2

/-- Definitional formula for `Papers.arxiv_2610_34447.shapeParamB`. -/
theorem shapeParamB_def (a c : ℝ) :
    shapeParamB a c = c ^ 2 / (1 - 2 * a) ^ 2 := by
  rw [shapeParamB]

/-- Shape parameter `s = G⁻¹(c / 2) * (1 + (1 / θ) * (c^2 / (1 - 2 a)^2))` associated to
`(θ, a, c)`. -/
def shapeParamS (θ a c : ℝ) : ℝ :=
  auxGInv (c / 2) * (1 + (1 / θ) * (c ^ 2 / (1 - 2 * a) ^ 2))

/-- Definitional formula for `Papers.arxiv_2610_34447.shapeParamS`. -/
theorem shapeParamS_def (θ a c : ℝ) :
    shapeParamS θ a c = auxGInv (c / 2) * (1 + (1 / θ) * (c ^ 2 / (1 - 2 * a) ^ 2)) := by
  rw [shapeParamS]

/-- Strict positivity `0 < shapeParamB a c` for `a ∈ (0, 1 / 2)` and `c ∈ (0, c₀)`. -/
theorem shapeParamB_pos {a c : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hc : c ∈ Ioo (0 : ℝ) c0) :
    0 < shapeParamB a c := by
  rw [shapeParamB_def]
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  exact div_pos (sq_pos_of_pos hc.1) (sq_pos_of_pos hlen)

/-- Strict positivity `0 < shapeParamS θ a c` for `0 < θ`, `a ∈ (0, 1 / 2)`, and `c ∈ (0, c₀)`. -/
theorem shapeParamS_pos {θ a c : ℝ} (hθ : 0 < θ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0) : 0 < shapeParamS θ a c := by
  rw [shapeParamS_def]
  have hGinv : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  have hb : 0 < c ^ 2 / (1 - 2 * a) ^ 2 := shapeParamB_pos ha hc
  exact mul_pos hGinv (by positivity)

/-- Inversion relation `G⁻¹(c / 2) = θ * s / (θ + b)`. -/
theorem auxGInv_half_eq_of_shapeParam {θ a c : ℝ} (hθ : 0 < θ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0) :
    auxGInv (c / 2) = θ * shapeParamS θ a c / (θ + shapeParamB a c) := by
  have hb : 0 < shapeParamB a c := shapeParamB_pos ha hc
  have hsum : θ + shapeParamB a c ≠ 0 := (add_pos hθ hb).ne'
  rw [shapeParamS_def, ← shapeParamB_def]
  field_simp [hθ.ne', hsum]

/-- Retrieval formula `c = 2 * G(θ * s / (θ + b))`. -/
theorem shapeParam_retrieve_c {θ a c : ℝ} (hθ : 0 < θ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0) :
    c = 2 * auxG (θ * shapeParamS θ a c / (θ + shapeParamB a c)) := by
  rw [← auxGInv_half_eq_of_shapeParam hθ ha hc]
  have hmem : c / 2 ∈ Ioo (-c0 / 2) (c0 / 2) := ⟨by linarith [hc.1, c0_pos], by linarith [hc.2]⟩
  rw [auxG_auxGInv hmem]
  ring

/-- Retrieval formula `a = 1 / 2 - (1 / √b) * G(θ * s / (θ + b))`. -/
theorem shapeParam_retrieve_a {θ a c : ℝ} (hθ : 0 < θ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0) :
    a = 1 / 2 - (1 / Real.sqrt (shapeParamB a c)) *
      auxG (θ * shapeParamS θ a c / (θ + shapeParamB a c)) := by
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  have hsqrt : Real.sqrt (shapeParamB a c) = c / (1 - 2 * a) := by
    rw [shapeParamB_def, ← div_pow, Real.sqrt_sq (div_pos hc.1 hlen).le]
  have hG : auxG (θ * shapeParamS θ a c / (θ + shapeParamB a c)) = c / 2 := by
    have hc_eq := shapeParam_retrieve_c hθ ha hc
    linarith
  rw [hsqrt, hG]
  field_simp [hc.1.ne', hlen.ne']
  ring

/-- Geometric interpretation `shapeParamB a c = v_u(a)^2` for a two-zero minimizer. -/
theorem shapeParamB_eq_vuCont_sq {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    shapeParamB a c = vuCont u a ^ 2 := by
  have hvu := (shape_param_formulas hθ hh hmin ha hc huc).2.2.2.1
  rw [hvu, shapeParamB_def, div_pow]

/-- Geometric interpretation `shapeParamS θ a c = |u'(0)|` for a two-zero minimizer. -/
theorem shapeParamS_eq_abs_derivFun_zero {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    shapeParamS θ a c = |derivFun u 0| := by
  have hd0 := derivFun_zero_eq hθ hh hmin ha hZ hc huc
  have hs_pos : 0 < shapeParamS θ a c := shapeParamS_pos hθ ha hc
  have hneg : derivFun u 0 = -shapeParamS θ a c := by
    rw [hd0, shapeParamS_def]
    ring
  rw [hneg, abs_neg, abs_of_pos hs_pos]

/-! ### Height representation formula -/

private lemma continuous_uIntegrand' (s : ℝ) :
    Continuous
      (fun u : ℝ ↦ s ^ 2 * (1 - u ^ 2) / (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ)) := by
  have h1 : Continuous (fun u : ℝ ↦ 1 - u ^ 2) := continuous_const.sub (continuous_pow 2)
  have hnum : Continuous (fun u : ℝ ↦ s ^ 2 * (1 - u ^ 2)) := continuous_const.mul h1
  have hbase : Continuous (fun u : ℝ ↦ 1 + s ^ 2 * (1 - u ^ 2) ^ 2) :=
    continuous_const.add (continuous_const.mul (h1.pow 2))
  have hden : Continuous (fun u : ℝ ↦ (1 + s ^ 2 * (1 - u ^ 2) ^ 2) ^ (5 / 4 : ℝ)) :=
    hbase.rpow_const fun _ ↦ Or.inl (by positivity)
  exact hnum.div hden fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Height representation formula for a two-zero minimizer `u` in terms of its reparametrized
shape parameters `b = shapeParamB a c` and `s = shapeParamS θ a c`. -/
theorem height_eq_thresholdIntegral {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    h = thresholdIntegral θ (shapeParamB a c) (shapeParamS θ a c) := by
  set b := shapeParamB a c
  set s := shapeParamS θ a c
  have hb : 0 < b := shapeParamB_pos ha hc
  have hs : 0 < s := shapeParamS_pos hθ ha hc
  have hθb : 0 < θ + b := add_pos hθ hb
  have hGinv : auxGInv (c / 2) = θ * s / (θ + b) := auxGInv_half_eq_of_shapeParam hθ ha hc
  have hZne : ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}).Nonempty := ⟨a, by rw [hZ]; simp⟩
  have hd2_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv2Cont u x :=
    deriv2Cont_pos_of_zero_set_nonempty hθ hh hmin hZne
  have ha0 : valFun u a = 0 := by
    have hmem : a ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ]; simp
    exact hmem.2
  have hu0 : valFun u 0 = h := hmin.1.2.1
  have hdu0 : derivFun u 0 = -s := by
    rw [derivFun_zero_eq hθ hh hmin ha hZ hc huc, show s = shapeParamS θ a c from rfl,
      shapeParamS_def]
    ring
  have hdua : derivFun u a = -(θ * s / (θ + b)) := by
    rw [(shape_param_formulas hθ hh hmin ha hc huc).2.2.1, hGinv]
  have hdu_mono : StrictMonoOn (derivFun u) (Icc (0 : ℝ) a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 a) (continuous_derivFun u).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, ha.2]⟩
    have hd : HasDerivAt (derivFun u) (deriv2Cont u x) x :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x
        (Ioo_subset_Icc_self hx01)).hasDerivAt (Icc_mem_nhds hx01.1 hx01.2)
    rw [hd.deriv]
    exact hd2_pos x hx01
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (1 + derivFun u x / s)
  have hr0 : r 0 = 0 := by
    dsimp only [r]
    rw [hdu0, show (1 : ℝ) + -s / s = 0 by field_simp [hs.ne']; ring, Real.sqrt_zero]
  have hra : r a = Real.sqrt (b / (θ + b)) := by
    dsimp only [r]
    rw [hdua]
    congr 1
    field_simp [hs.ne', hθb.ne']
    ring
  have hr_cont : Continuous r :=
    (continuous_const.add ((continuous_derivFun u).div_const s)).sqrt
  have hr_deriv : ∀ x ∈ Ioo (0 : ℝ) a,
      HasDerivAt r ((Real.sqrt (θ + b) / (2 * s)) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, ha.2]⟩
    have hdu_gt : -s < derivFun u x := by
      rw [← hdu0]
      exact hdu_mono (left_mem_Icc.2 ha.1.le) (Ioo_subset_Icc_self hx) hx.1
    have harg_pos : 0 < 1 + derivFun u x / s := by
      have : -1 < derivFun u x / s := by
        rw [lt_div_iff₀ hs]
        linarith
      linarith
    have hr_pos : 0 < r x := Real.sqrt_pos.2 harg_pos
    have hvu_sq : vuCont u x ^ 2 = (θ + b) * (1 + derivFun u x / s) := by
      have hsq := vuCont_sq_eq_on_left hθ hh hmin ha hZ hc huc x (Ioo_subset_Icc_self hx)
      rw [hsq, ← shapeParamB_def, show shapeParamB a c = b from rfl, hGinv]
      field_simp [hθ.ne', hs.ne', hθb.ne']
      ring
    have hw_pos : 0 < (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hvu_pos : 0 < vuCont u x := by
      rw [vuCont_def, ← deriv2Cont_def]
      exact div_pos (hd2_pos x hx01) hw_pos
    have hvu_eq : vuCont u x = Real.sqrt (θ + b) * r x := by
      rw [← Real.sqrt_sq hvu_pos.le, hvu_sq, Real.sqrt_mul hθb.le]
    have hd2_eq : deriv2Cont u x =
        Real.sqrt (θ + b) * r x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by
      rw [← hvu_eq, vuCont_def, ← deriv2Cont_def, div_mul_cancel₀ _ hw_pos.ne']
    have hd_du : HasDerivAt (derivFun u) (deriv2Cont u x) x :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x
        (Ioo_subset_Icc_self hx01)).hasDerivAt (Icc_mem_nhds hx01.1 hx01.2)
    have hd_arg : HasDerivAt (fun t ↦ 1 + derivFun u t / s) (deriv2Cont u x / s) x :=
      (hd_du.div_const s).const_add 1
    refine (hd_arg.sqrt harg_pos.ne').congr_deriv ?_
    change deriv2Cont u x / s / (2 * r x) =
      Real.sqrt (θ + b) / (2 * s) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
    rw [hd2_eq]
    field_simp [hs.ne', hr_pos.ne']
  let g : ℝ → ℝ := fun t ↦ s ^ 2 * (1 - t ^ 2) / (1 + s ^ 2 * (1 - t ^ 2) ^ 2) ^ (5 / 4 : ℝ)
  have hg_cont : Continuous g := continuous_uIntegrand' s
  let H : ℝ → ℝ := fun w ↦ (2 / Real.sqrt (θ + b)) * ∫ t in (0 : ℝ)..w, g t
  have hH_deriv : ∀ w : ℝ, HasDerivAt H ((2 / Real.sqrt (θ + b)) * g w) w := fun w ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 w)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 w)) hg_cont.continuousAt).const_mul _
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.2 fun w ↦ (hH_deriv w).continuousAt
  let Φ : ℝ → ℝ := fun x ↦ valFun u x + H (r x)
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) a) :=
    ((continuous_valFun u).add (hH_cont.comp hr_cont)).continuousOn
  have hΦ_deriv : ∀ x ∈ Ioo (0 : ℝ) a, HasDerivAt Φ 0 x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, ha.2]⟩
    have hdu_gt : -s < derivFun u x := by
      rw [← hdu0]
      exact hdu_mono (left_mem_Icc.2 ha.1.le) (Ioo_subset_Icc_self hx) hx.1
    have harg_nn : 0 ≤ 1 + derivFun u x / s := by
      have : -1 < derivFun u x / s := by
        rw [lt_div_iff₀ hs]
        linarith
      linarith
    have hdu_expr : derivFun u x = -s * (1 - r x ^ 2) := by
      dsimp only [r]
      rw [Real.sq_sqrt harg_nn]
      field_simp [hs.ne']
      ring
    have hd_val : HasDerivAt (valFun u) (derivFun u x) x := hasDerivAt_valFun u hx01
    have hd_comp : HasDerivAt (fun t ↦ H (r t))
        (((2 / Real.sqrt (θ + b)) * g (r x)) *
          ((Real.sqrt (θ + b) / (2 * s)) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))) x :=
      (hH_deriv (r x)).comp x (hr_deriv x hx)
    refine (hd_val.add hd_comp).congr_deriv ?_
    have hsq_eq : s ^ 2 * (1 - r x ^ 2) ^ 2 = derivFun u x ^ 2 := by
      rw [hdu_expr]
      ring
    have hw_ne : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hsqrt_ne : Real.sqrt (θ + b) ≠ 0 := (Real.sqrt_pos.2 hθb).ne'
    dsimp only [g]
    rw [hsq_eq]
    have hcancel : ((2 / Real.sqrt (θ + b)) *
        (s ^ 2 * (1 - r x ^ 2) / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ))) *
        ((Real.sqrt (θ + b) / (2 * s)) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) =
        s * (1 - r x ^ 2) := by
      field_simp [hsqrt_ne, hs.ne', hw_ne]
    rw [hcancel, hdu_expr]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1.le hΦ_cont hΦ_deriv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hΦ_eq : Φ 0 = Φ a := by linarith
  have hΦ0 : Φ 0 = h := by
    simp only [Φ, H, hu0, hr0, intervalIntegral.integral_same, mul_zero, add_zero]
  have hΦa : Φ a = thresholdIntegral θ b s := by
    simp only [Φ, H, ha0, hra, zero_add]
    exact (thresholdIntegral_eq_u_sub hθ hb).symm
  rw [← hΦ0, hΦ_eq, hΦa]

/-! ### Energy lower bound and Corollary on attainable heights -/

private lemma posMeasure_eq_one_of_zero_set_empty {θ h : ℝ} (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u)
    (hemp : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = ∅) :
    posMeasure u = 1 := by
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < valFun u x := by
    intro x hx
    by_contra hle
    push Not at hle
    have h0_mem : (0 : ℝ) ∈ Icc (valFun u x) (valFun u 0) := by
      rw [hmin.1.2.1]
      exact ⟨hle, hh.le⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1.le
      ((continuous_valFun u).continuousOn.mono (Icc_subset_Icc le_rfl hx.2.le)) h0_mem
    have hy0_lt : 0 < y := lt_of_le_of_ne hy.1 fun h0 ↦ by
      rw [← h0, hmin.1.2.1] at hy0
      linarith
    have hy_mem : y ∈ {t ∈ Ioo (0 : ℝ) 1 | valFun u t = 0} :=
      ⟨⟨hy0_lt, hy.2.trans_lt hx.2⟩, hy0⟩
    rw [hemp] at hy_mem
    exact hy_mem
  have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) 1 := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hpos x hx⟩⟩
  rw [posMeasure_def, hset, Real.volume_real_Ioo_of_le zero_le_one, sub_zero]

private lemma posMeasure_eq_two_mul_of_two_zeros {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {u : W22Unit}
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hpos : ∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1, 0 < valFun u x)
    (hneg : ∀ x ∈ Ioo a (1 - a), valFun u x < 0) :
    posMeasure u = 2 * a := by
  have hua : valFun u a = 0 := by
    have : a ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ]; simp
    exact this.2
  have hu1a : valFun u (1 - a) = 0 := by
    have : 1 - a ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ]; simp
    exact this.2
  have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1 := by
    ext x
    constructor
    · rintro ⟨hx01, hxpos⟩
      rcases lt_trichotomy x a with hlt | rfl | hgt
      · exact Or.inl ⟨hx01.1, hlt⟩
      · linarith [hua]
      · rcases lt_trichotomy x (1 - a) with hlt2 | rfl | hgt2
        · linarith [hneg x ⟨hgt, hlt2⟩]
        · linarith [hu1a]
        · exact Or.inr ⟨hgt2, hx01.2⟩
    · intro hx
      refine ⟨?_, hpos x hx⟩
      rcases hx with hxL | hxR
      · exact ⟨hxL.1, by linarith [hxL.2, ha.2]⟩
      · exact ⟨by linarith [hxR.1, ha.2], hxR.2⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ioo (1 - a) 1) :=
    Set.disjoint_left.2 fun _ hxL hxR ↦ by linarith [hxL.2, hxR.1, ha.2]
  rw [posMeasure_def, hset, measureReal_union hdisj measurableSet_Ioo (by simp) (by simp),
    Real.volume_real_Ioo_of_le ha.1.le, Real.volume_real_Ioo_of_le (by linarith [ha.1])]
  ring

private lemma bendingEnergy_ge_middle_of_two_zeros {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hvuM : ∀ x ∈ Icc a (1 - a), vuCont u x = c / (1 - 2 * a)) :
    (1 - 2 * a) * shapeParamB a c ≤ bendingEnergy u := by
  have hae_vu : vuFun u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] vuCont u :=
    vuFun_ae_eq_vuCont_of_isMinimizer hθ hh hmin
  have hae_sq :
      (fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ vuCont u x ^ 2 := by
    filter_upwards [hae_vu] with x hx
    rw [← hx, vuFun_def, div_pow]
    congr 1
    rw [← Real.rpow_natCast ((1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hB_eq : bendingEnergy u = ∫ x in Ioo (0 : ℝ) 1, vuCont u x ^ 2 := by
    rw [bendingEnergy_def]
    exact integral_congr_ae hae_sq
  have hint : IntegrableOn (fun x ↦ vuCont u x ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_bendingEnergy_integrand u).congr_fun_ae hae_sq
  have hsub : Ioo a (1 - a) ⊆ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo ha.1.le (by linarith [ha.1])
  have hmono : ∫ x in Ioo a (1 - a), vuCont u x ^ 2 ≤ ∫ x in Ioo (0 : ℝ) 1, vuCont u x ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  have hmid : ∫ x in Ioo a (1 - a), vuCont u x ^ 2 = (1 - 2 * a) * shapeParamB a c := by
    have hcongr : ∫ x in Ioo a (1 - a), vuCont u x ^ 2 =
        ∫ _ in Ioo a (1 - a), shapeParamB a c :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [hvuM x (Ioo_subset_Icc_self hx), shapeParamB_def, div_pow]
    rw [hcongr, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (by linarith [ha.2])]
    ring
  linarith

/-- Strict upper bound on heights admitting a minimizer when `c₀^2 < θ`. -/
theorem height_lt_improvedThreshold_of_isMinimizer {θ h : ℝ} (hθ : c0 ^ 2 < θ) (hh : 0 < h)
    (hex : ∃ u : W22Unit, IsMinimizer θ h u) :
    h < improvedThreshold θ := by
  have hθ_pos : 0 < θ := by nlinarith [c0_pos]
  obtain ⟨u, hmin⟩ := hex
  have hE_lt : altCaffarelliEnergy θ u < θ := by
    have hEq := (isMinimizer_iff_eq_infEnergy hθ_pos.le).1 hmin
    have hle := infEnergy_le_min_theta_c0Sq hθ_pos hh
    have hmin_le : min θ (c0 ^ 2) ≤ c0 ^ 2 := min_le_right θ (c0 ^ 2)
    linarith [hEq.2]
  rcases zero_set_dichotomy hθ_pos hh hmin with hemp | ⟨a, ha, hZ, hpos_outer, hneg_mid⟩
  · have hpm := posMeasure_eq_one_of_zero_set_empty hh hmin hemp
    have hB_nn := bendingEnergy_nonneg u
    rw [altCaffarelliEnergy_def, hpm, mul_one] at hE_lt
    linarith
  · obtain ⟨c, hc, huc_Icc, hvu_mid, _, _, _⟩ :=
      exists_shape_param_of_two_zeros hθ_pos hh hmin ha hZ
    have hpm := posMeasure_eq_two_mul_of_two_zeros ha hZ hpos_outer hneg_mid
    have hB_ge := bendingEnergy_ge_middle_of_two_zeros hθ_pos hh hmin ha hvu_mid
    have hb_lt : shapeParamB a c < θ := by
      have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
      rw [altCaffarelliEnergy_def, hpm] at hE_lt
      nlinarith
    have hh_eq := height_eq_thresholdIntegral hθ_pos hh hmin ha hZ hc
      fun x hx ↦ huc_Icc x (Ioo_subset_Icc_self hx)
    rw [hh_eq]
    exact thresholdIntegral_lt_improvedThreshold_of_le hθ_pos
      (shapeParamB_pos ha hc) hb_lt.le (shapeParamS_pos hθ_pos ha hc)

/-- Non-strict upper bound on heights admitting a minimizer when `c₀^2 < θ`. -/
theorem height_le_improvedThreshold_of_isMinimizer {θ h : ℝ} (hθ : c0 ^ 2 < θ) (hh : 0 < h)
    (hex : ∃ u : W22Unit, IsMinimizer θ h u) :
    h ≤ improvedThreshold θ :=
  (height_lt_improvedThreshold_of_isMinimizer hθ hh hex).le

/-! ### Improved nonexistence threshold -/

/-- Improved nonexistence threshold for `c₀^2 < θ`: `h_* = improvedThreshold θ` is strictly
positive, no minimizer exists in `𝒜_sym(h)` for any `h ≥ h_*`, and
`h_* < (1 / √θ) * (8 / c₀^2)`. -/
theorem theorem_improved_nonexistence_threshold {θ : ℝ} (hθ : c0 ^ 2 < θ) :
    0 < improvedThreshold θ ∧
    (∀ h : ℝ, improvedThreshold θ ≤ h → ¬ ∃ u : W22Unit, IsMinimizer θ h u) ∧
    improvedThreshold θ < (1 / Real.sqrt θ) * (8 / c0 ^ 2) := by
  have hθ_pos : 0 < θ := by nlinarith [c0_pos]
  have hpos : 0 < improvedThreshold θ := improvedThreshold_pos hθ_pos
  refine ⟨hpos, fun h hh hex ↦ ?_, improvedThreshold_lt_inv_sqrt_mul_eight_div_c0Sq hθ_pos⟩
  exact (height_lt_improvedThreshold_of_isMinimizer hθ (hpos.trans_le hh) hex).not_ge hh

end Papers.arxiv_2610_34447
