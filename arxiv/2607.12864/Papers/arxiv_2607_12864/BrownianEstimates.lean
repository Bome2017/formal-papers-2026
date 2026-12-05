module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import PaperLib.Probability.BrownianMotion.TwoBarrierReflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.BrownianMotion.Girsanov

/-!
# Spatial Muller's Ratchet: Speed-$m$ Brownian Motion Laws and Tube Estimates

Marginal Gaussian laws, translation/reflection symmetries, heat-semigroup expectations, and
Appendix A.1 Brownian tail, interval, unit-tube, and drifted-tube estimates (`arXiv:2607.12864`):
* `hasLaw_brownianCoord`, `integral_brownianCoord_eq_heatSemigroupReal`: marginal Gaussian law and
  semigroup expectation under `brownianMeasure m x`.
* `brownian_tail_gt_le`, `brownian_tail_ge_le`, `brownian_mem_Icc_bounds`: Lemma A.2(i)–(ii).
* `brownian_stay_unit_tube_lower_bound`, `brownian_tilted_tube_lower_bound`: Lemma A.2(iii)–(iv).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_12864

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Symmetries and Marginal Gaussian Laws of Speed-$m$ Brownian Motion -/

theorem continuous_brownianCoord (t : ℝ) : Continuous (brownianCoord t) :=
  continuous_eval_const t.toNNReal
theorem measurable_brownianCoord (t : ℝ) : Measurable (brownianCoord t) :=
  ContinuousMap.measurable_eval t.toNNReal
theorem brownianCoord_of_nonpos {t : ℝ} (ht : t ≤ 0) (ω : C(ℝ≥0, ℝ)) :
    brownianCoord t ω = ω 0 := by simp [Real.toNNReal_of_nonpos ht]
@[simp] theorem brownianCoord_const_add (x t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    brownianCoord t (ContinuousMap.const ℝ≥0 x + ω) = x + brownianCoord t ω := rfl
@[simp] theorem brownianCoord_neg (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    brownianCoord t (-ω) = -brownianCoord t ω := rfl
theorem brownianCoord_scaleShiftPath (m x t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    brownianCoord t (scaleShiftPath m x ω) = x + √m * ω t.toNNReal := rfl

theorem brownianCoord_zero_ae (m x : ℝ) :
    ∀ᵐ ω ∂brownianMeasure m x, brownianCoord 0 ω = x := by
  have hm := measurableSet_eq_fun (measurable_brownianCoord 0) (measurable_const (a := x))
  rw [brownianMeasure_def, ae_map_iff (measurable_scaleShiftPath m x).aemeasurable hm]
  filter_upwards [isPreBrownianReal_eval_canonicalWienerMeasure.eval_zero_ae_eq_zero] with ω hω
  simp [hω]

private lemma continuous_const_add_path (x : ℝ) :
    Continuous (fun ω : C(ℝ≥0, ℝ) ↦ ContinuousMap.const ℝ≥0 x + ω) :=
  continuous_const.add continuous_id

/-- Pushing `brownianMeasure m 0` forward by `x + ·` yields `brownianMeasure m x`. -/
theorem brownianMeasure_eq_map_add (m x : ℝ) :
    brownianMeasure m x =
      (brownianMeasure m 0).map (fun ω ↦ ContinuousMap.const ℝ≥0 x + ω) := by
  rw [brownianMeasure_def, brownianMeasure_def,
    Measure.map_map (continuous_const_add_path x).measurable (measurable_scaleShiftPath m 0)]
  congr 1; ext ω t; simp

theorem integral_brownianMeasure_eq_integral_zero (m x : ℝ) {F : C(ℝ≥0, ℝ) → ℝ}
    (hF : AEStronglyMeasurable F (brownianMeasure m x)) :
    ∫ ω, F ω ∂brownianMeasure m x =
      ∫ ω, F (ContinuousMap.const ℝ≥0 x + ω) ∂brownianMeasure m 0 := by
  rw [brownianMeasure_eq_map_add m x] at hF ⊢
  exact integral_map (continuous_const_add_path x).measurable.aemeasurable hF

theorem brownianMeasure_real_eq_zero_add (m x : ℝ) {s : Set C(ℝ≥0, ℝ)} (hs : MeasurableSet s) :
    (brownianMeasure m x).real s =
      (brownianMeasure m 0).real {ω | ContinuousMap.const ℝ≥0 x + ω ∈ s} := by
  simp only [brownianMeasure_eq_map_add m x, measureReal_def,
    Measure.map_apply (continuous_const_add_path x).measurable hs]; rfl

private lemma map_eq_canonicalWienerMeasure_of_isPreBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : Ω → C(ℝ≥0, ℝ)} (hΦ : Measurable Φ) (hB : IsPreBrownianReal (fun t ω ↦ Φ ω t) P) :
    P.map Φ = canonicalWienerMeasure := by
  have : IsProbabilityMeasure (P.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hΦ,
    funext (ContinuousMap.evalFinset_def I)]
  exact (hB.hasLaw I).map_eq.trans
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq.symm

/-- Reflection symmetry `-W` of `brownianMeasure m 0`. -/
theorem brownianMeasure_eq_map_neg (m : ℝ) :
    (brownianMeasure m 0).map (fun ω ↦ -ω) = brownianMeasure m 0 := by
  rw [brownianMeasure_def, Measure.map_map continuous_neg.measurable
      (measurable_scaleShiftPath m 0),
    show (fun ω : C(ℝ≥0, ℝ) ↦ -ω) ∘ scaleShiftPath m 0 =
      scaleShiftPath m 0 ∘ (fun ω : C(ℝ≥0, ℝ) ↦ -ω) by ext ω t; simp,
    ← Measure.map_map (measurable_scaleShiftPath m 0) continuous_neg.measurable,
    map_eq_canonicalWienerMeasure_of_isPreBrownianReal continuous_neg.measurable
      isPreBrownianReal_eval_canonicalWienerMeasure.neg]

/-- Under `brownianMeasure m x` (`m ≥ 0`, `t ≥ 0`), `brownianCoord t` has Gaussian law
`gaussianReal x (m * t)`. -/
theorem hasLaw_brownianCoord {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (x : ℝ) :
    HasLaw (brownianCoord t) (gaussianReal x (m * t).toNNReal) (brownianMeasure m x) := by
  refine ⟨(measurable_brownianCoord t).aemeasurable, ?_⟩
  rw [brownianMeasure_def,
    Measure.map_map (measurable_brownianCoord t) (measurable_scaleShiftPath m x),
    show brownianCoord t ∘ scaleShiftPath m x =
      ((x + ·) ∘ (√m * ·)) ∘ (fun ω : C(ℝ≥0, ℝ) ↦ ω t.toNNReal) from rfl,
    ← Measure.map_map ((measurable_const_add x).comp (measurable_const_mul √m))
      (ContinuousMap.measurable_eval t.toNNReal),
    (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval t.toNNReal).map_eq,
    ← Measure.map_map (measurable_const_add x) (measurable_const_mul √m),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1; · ring
  · ext; simp [Real.sq_sqrt hm, Real.coe_toNNReal t ht,
      Real.coe_toNNReal (m * t) (mul_nonneg hm ht)]

theorem quasiMeasurePreserving_brownianCoord {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (brownianCoord t) (brownianMeasure m x) volume := by
  refine ⟨(measurable_brownianCoord t).aemeasurable, ?_⟩
  rw [(hasLaw_brownianCoord hm.le ht.le x).map_eq,
    gaussianReal_of_var_ne_zero x (Real.toNNReal_pos.mpr (mul_pos hm ht)).ne']
  exact withDensity_absolutelyContinuous volume _

/-- Pointwise agreement between `gaussianPDFReal x (m * t) y` and `gaussianKernel m t (x - y)`. -/
theorem gaussianPDFReal_eq_gaussianKernel {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x y : ℝ) :
    gaussianPDFReal x (m * t).toNNReal y = gaussianKernel m t (x - y) := by
  simp only [gaussianPDFReal_def, gaussianKernel_def, Real.coe_toNNReal (m * t) (mul_pos hm ht).le]
  rw [one_div, show 2 * π * (m * t) = 2 * π * m * t by ring,
    show -(y - x) ^ 2 / (2 * (m * t)) = -(x - y) ^ 2 / (2 * m * t) by ring]

theorem integral_brownianCoord_eq_heatSemigroupReal {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (x : ℝ) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    ∫ ω, g (brownianCoord t ω) ∂brownianMeasure m x = heatSemigroupReal m t g x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hae : (fun ω ↦ g (brownianCoord 0 ω)) =ᵐ[brownianMeasure m x] fun _ ↦ g x := by
      filter_upwards [brownianCoord_zero_ae m x] with ω hω; rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, heatSemigroupReal_zero]
  · let v : ℝ≥0 := (m * t).toNNReal
    have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hm ht_pos)).ne'
    have hlaw := (hasLaw_brownianCoord hm.le ht_pos.le x).map_eq
    have hg_g : AEStronglyMeasurable g (gaussianReal x v) := by
      rw [gaussianReal_of_var_ne_zero x hv]
      exact hg.mono_ac (withDensity_absolutelyContinuous volume _)
    rw [show ∫ ω, g (brownianCoord t ω) ∂brownianMeasure m x = ∫ y, g y ∂gaussianReal x v by
        rw [← hlaw]; exact (integral_map (measurable_brownianCoord t).aemeasurable
          (hlaw ▸ hg_g)).symm,
      gaussianReal_of_var_ne_zero x hv, integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF _ _) (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top),
      heatSemigroupReal_of_pos ht_pos]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [gaussianPDF_def, gaussianPDFReal_eq_gaussianKernel hm ht_pos x y,
        ENNReal.toReal_ofReal (gaussianKernel_nonneg m t (x - y)), smul_eq_mul, v])

theorem brownianMeasure_real_mem_eq_setIntegral {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (brownianMeasure m x).real {ω | brownianCoord t ω ∈ s} =
      ∫ y in s, gaussianKernel m t (x - y) := by
  have hind : (brownianMeasure m x).real {ω | brownianCoord t ω ∈ s} =
      ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) (brownianCoord t ω) ∂brownianMeasure m x := by
    rw [show {ω : C(ℝ≥0, ℝ) | brownianCoord t ω ∈ s} = brownianCoord t ⁻¹' s from rfl,
      ← integral_indicator_one (hs.preimage (measurable_brownianCoord t))]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
    by_cases hω : brownianCoord t ω ∈ s
    · rw [indicator_of_mem (mem_preimage.mpr hω), Pi.one_apply, indicator_of_mem hω]
    · rw [indicator_of_notMem (mt mem_preimage.mp hω), indicator_of_notMem hω]
  rw [hind, integral_brownianCoord_eq_heatSemigroupReal hm ht.le x
      (measurable_const.indicator hs).aestronglyMeasurable, heatSemigroupReal_of_pos ht,
    ← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ s <;> simp [hy])

theorem brownianMeasure_zero_real_mem_eq_setIntegral {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (brownianMeasure m 0).real {ω | brownianCoord t ω ∈ s} = ∫ y in s, gaussianKernel m t y := by
  rw [brownianMeasure_real_mem_eq_setIntegral hm ht 0 hs]
  exact setIntegral_congr_fun hs fun y _ ↦ by simp [gaussianKernel_def]

/-! ### 2. Lemma A.2(i) & (ii): Gaussian Tail and Interval Estimates -/

/-- **Lemma A.2(i)** (`\label{Paper02_elementary_gaussian_estimate_ii}`). -/
theorem brownian_tail_gt_le {m T x : ℝ} (hm : 0 < m) (hT : 0 < T) (hx : 0 < x) :
    (brownianMeasure m 0).real {ω | x < brownianCoord T ω} ≤
      (√(m * T) / (x * √(2 * π))) * exp (-(x ^ 2) / (2 * m * T)) := by
  rw [show {ω : C(ℝ≥0, ℝ) | x < brownianCoord T ω} = {ω | brownianCoord T ω ∈ Ioi x} from rfl,
    brownianMeasure_zero_real_mem_eq_setIntegral hm hT measurableSet_Ioi]
  let F : ℝ → ℝ := fun y ↦ -(√(m * T) / (x * √(2 * π))) * exp (-(y ^ 2) / (2 * m * T))
  let f' : ℝ → ℝ := fun y ↦ (y / x) * gaussianKernel m T y
  have hderiv : ∀ y ∈ Ici x, HasDerivAt F (f' y) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2) / (2 * m * T)) (-y / (m * T)) y := by
      simpa [(by ring : -(2 * y) / (2 * m * T) = -y / (m * T))] using
        ((hasDerivAt_pow 2 y).neg.div_const (2 * m * T))
    refine (h1.exp.const_mul (-(√(m * T) / (x * √(2 * π))))).congr_deriv ?_
    dsimp only [f']; rw [gaussianKernel_def]
    have hsqrt : √(2 * π * m * T) = √(2 * π) * √(m * T) := by
      rw [show 2 * π * m * T = (2 * π) * (m * T) by ring, Real.sqrt_mul (by positivity)]
    rw [hsqrt]; field_simp; rw [Real.sq_sqrt (by positivity)]
  have hf'_nn : ∀ y ∈ Ioi x, 0 ≤ f' y := fun y hy ↦
    mul_nonneg (div_nonneg (hx.trans hy).le hx.le) (gaussianKernel_nonneg m T y)
  have hquad_atBot : Tendsto (fun y : ℝ ↦ -(y ^ 2) / (2 * m * T)) atTop atBot :=
    ((Filter.tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0)
      (by positivity : 0 < 2 * m * T))).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).congr
      fun y ↦ by dsimp only [Function.comp_apply, id_eq]; ring
  have hF_top : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_exp_atBot.comp hquad_atBot).const_mul (-(√(m * T) / (x * √(2 * π))))
  have hint_K : IntegrableOn (gaussianKernel m T) (Ioi x) := by
    rw [funext (gaussianKernel_eq_heatKernel hm hT)]
    exact (TauCeti.integrable_heatKernel (by positivity)).integrableOn
  rw [← show ∫ y in Ioi x, f' y = (√(m * T) / (x * √(2 * π))) * exp (-(x ^ 2) / (2 * m * T)) by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf'_nn hF_top]; simp [F]]
  refine setIntegral_mono_on hint_K (integrableOn_Ioi_deriv_of_nonneg' hderiv hf'_nn hF_top)
    measurableSet_Ioi fun y hy ↦ ?_
  simpa [f'] using mul_le_mul_of_nonneg_right ((one_le_div hx).mpr hy.out.le)
    (gaussianKernel_nonneg m T y)

/-- Non-strict tail variant of Lemma A.2(i) (`\label{Paper02_elementary_gaussian_estimate_ii}`). -/
theorem brownian_tail_ge_le {m T x : ℝ} (hm : 0 < m) (hT : 0 < T) (hx : 0 < x) :
    (brownianMeasure m 0).real {ω | x ≤ brownianCoord T ω} ≤
      (√(m * T) / (x * √(2 * π))) * exp (-(x ^ 2) / (2 * m * T)) := by
  rw [show {ω : C(ℝ≥0, ℝ) | x ≤ brownianCoord T ω} = {ω | brownianCoord T ω ∈ Ici x} from rfl,
    brownianMeasure_zero_real_mem_eq_setIntegral hm hT measurableSet_Ici,
    integral_Ici_eq_integral_Ioi,
    ← brownianMeasure_zero_real_mem_eq_setIntegral hm hT measurableSet_Ioi]
  exact brownian_tail_gt_le hm hT hx

/-- **Lemma A.2(ii)** (`\label{Paper02_elementary_gaussian_estimate}`). -/
theorem brownian_mem_Icc_bounds {m x y t : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 < t) :
    ((y - x) / √(2 * π * m * t)) * exp (-(y ^ 2) / (2 * m * t)) ≤
        (brownianMeasure m 0).real {ω | brownianCoord t ω ∈ Icc x y} ∧
      (brownianMeasure m 0).real {ω | brownianCoord t ω ∈ Icc x y} ≤
        ((y - x) / √(2 * π * m * t)) * exp (-(x ^ 2) / (2 * m * t)) := by
  rw [brownianMeasure_zero_real_mem_eq_setIntegral hm ht measurableSet_Icc]
  let cLo : ℝ := (1 / √(2 * π * m * t)) * exp (-(y ^ 2) / (2 * m * t))
  let cHi : ℝ := (1 / √(2 * π * m * t)) * exp (-(x ^ 2) / (2 * m * t))
  have hint_K : IntegrableOn (gaussianKernel m t) (Icc x y) := by
    rw [funext (gaussianKernel_eq_heatKernel hm ht)]
    exact (TauCeti.integrable_heatKernel (by positivity)).integrableOn
  refine ⟨?_, ?_⟩
  · simpa [cLo, Real.volume_real_Icc_of_le hxy, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := cLo))
        hint_K measurableSet_Icc fun z hz ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr <| by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx.trans hz.1) hz.2 2)
            (by positivity)) (by positivity)
  · simpa [cHi, Real.volume_real_Icc_of_le hxy, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using setIntegral_mono_on hint_K
        (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := cHi))
        measurableSet_Icc fun z hz ↦ mul_le_mul_of_nonneg_left (exp_le_exp.mpr <| by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hz.1 2) (by positivity))
            (by positivity)

/-! ### 3. Lemma A.2(iii): Roberts Unit-Tube Lower Bound -/

private lemma abs_neg_one_zpow_eq_one (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, zpow_natCast, abs_pow, abs_neg, abs_one, one_pow]
  · rw [hk, zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one]
private lemma gaussianPDFReal_zero_eq {s : ℝ} (hs : 0 < s) (z : ℝ) :
    gaussianPDFReal 0 s.toNNReal z = (1 / √(2 * π * s)) * exp (-z ^ 2 / (2 * s)) := by
  have h := gaussianPDFReal_eq_gaussianKernel zero_lt_one hs 0 z
  simp only [one_mul, zero_sub, gaussianKernel_def, even_two.neg_pow] at h
  rw [h, show 2 * π * 1 * s = 2 * π * s by ring, show 2 * 1 * s = 2 * s by ring]

private lemma summable_exp_neg_mul_int_sq_aux {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
    rw [← exp_nat_mul]; apply exp_le_exp.mpr
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · norm_num
    · nlinarith [le_self_pow₀ (by exact_mod_cast hpos : (1 : ℝ) ≤ n) (by norm_num : 2 ≠ 0)]
  refine Summable.of_nat_of_neg_add_one (f := fun k : ℤ ↦ exp (-c * (k : ℝ) ^ 2)) hnat ?_
  exact ((summable_nat_add_iff 1).mpr hnat).congr fun n ↦ by congr 1; push_cast; ring

private lemma norm_tsum_le_of_le_geom {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ m : ℕ, ‖f m‖ ≤ C * (exp (-2 : ℝ)) ^ (m + 1)) :
    Summable f ∧ ‖∑' m : ℕ, f m‖ ≤ (1 / 3) * C := by
  have he2 : (4 : ℝ) ≤ exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) 2
      _ = exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_le : exp (-2 : ℝ) ≤ 1 / 4 := by rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
  have hgeom : Summable (fun m : ℕ ↦ C * (exp (-2 : ℝ)) ^ (m + 1)) := by
    simp_rw [pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (exp_pos (-2 : ℝ)).le (by linarith)).mul_left _
  have hf_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf hgeom
  refine ⟨Summable.of_norm hf_norm, ?_⟩
  have htsum_le : (∑' m : ℕ, (exp (-2 : ℝ)) ^ (m + 1)) ≤ 1 / 3 := by
    rw [show (∑' m : ℕ, (exp (-2 : ℝ)) ^ (m + 1)) = exp (-2 : ℝ) * ∑' m : ℕ, (exp (-2 : ℝ)) ^ m
      by simp_rw [pow_succ']; exact tsum_mul_left,
      tsum_geometric_of_lt_one (exp_pos _).le (by linarith), mul_inv_le_iff₀ (by linarith)]
    linarith
  calc ‖∑' m : ℕ, f m‖ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' m : ℕ, C * (exp (-2 : ℝ)) ^ (m + 1) := hf_norm.tsum_le_tsum hf hgeom
    _ = C * ∑' m : ℕ, (exp (-2 : ℝ)) ^ (m + 1) := tsum_mul_left
    _ ≤ (1 / 3) * C := by linarith [mul_le_mul_of_nonneg_left htsum_le hC]

private def driftedTubeSet (t b R r : ℝ) : Set C(ℝ≥0, ℝ) :=
  {ω | (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω - b * τ| ≤ R) ∧ |brownianCoord t ω - b * t| ≤ r}
private lemma measurableSet_driftedTube (t b R r : ℝ) : MeasurableSet (driftedTubeSet t b R r) := by
  have h1 : IsClosed {ω : C(ℝ≥0, ℝ) | ∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω - b * τ| ≤ R} := by
    rw [show {ω : C(ℝ≥0, ℝ) | ∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω - b * τ| ≤ R} =
      ⋂ τ ∈ Icc (0 : ℝ) t, {ω | |brownianCoord τ ω - b * τ| ≤ R} by ext; simp]
    exact isClosed_biInter fun τ _ ↦ isClosed_le
      (continuous_abs.comp ((continuous_brownianCoord τ).sub continuous_const)) continuous_const
  exact h1.measurableSet.inter (isClosed_le
    (continuous_abs.comp ((continuous_brownianCoord t).sub continuous_const))
    continuous_const).measurableSet

private lemma brownian_unit_tube_eq_alternating_tsum {m t r : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hr0 : 0 < r) (hr1 : r < 1) :
    (brownianMeasure m 0).real
        {ω | (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω| ≤ 1) ∧ |brownianCoord t ω| ≤ r} =
      ∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 (m * t).toNNReal).real (Icc (2 * k - r) (2 * k + r)) := by
  have hs : 0 < m * t := mul_pos hm ht; have hsq_s : 0 < √(m * t) := Real.sqrt_pos.mpr hs
  have hsq_t : 0 < √t := Real.sqrt_pos.mpr ht; let Tnn : ℝ≥0 := t.toNNReal
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun u ω ↦ (√(Tnn : ℝ))⁻¹ * ω (Tnn * u)
  have hcont : ∀ ω : C(ℝ≥0, ℝ), Continuous (fun u ↦ B u ω) := fun ω ↦ by dsimp [B]; fun_prop
  let R := unitIntervalRestrict B hcont
  have hR_law : HasLaw R stdWienerMeasure canonicalWienerMeasure :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure
      (isPreBrownianReal_eval_canonicalWienerMeasure.smul (Real.toNNReal_pos.mpr ht).ne') hcont
  let Ev : Set C(ℝ≥0, ℝ) :=
    {ω | (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω| ≤ 1) ∧ |brownianCoord t ω| ≤ r}
  have hEv_meas : MeasurableSet Ev := by
    simpa only [Ev, driftedTubeSet, zero_mul, sub_zero] using measurableSet_driftedTube t 0 1 r
  let K : Set C(unitInterval, ℝ) := {γ | ‖γ‖ ≤ 1 / √(m * t)} ∩ {γ | |γ 1| ≤ r / √(m * t)}
  have hK_meas : MeasurableSet K :=
    (isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp (continuous_eval_const (1 : unitInterval)))
        continuous_const).measurableSet
  have hrel (ω : C(ℝ≥0, ℝ)) (u : unitInterval) (c : ℝ) :
      |R ω u| ≤ c / √(m * t) ↔ |brownianCoord (t * u) (scaleShiftPath m 0 ω)| ≤ c := by
    have htime : Tnn * ⟨u.1, u.2.1⟩ = (t * (u : ℝ)).toNNReal := by
      rw [Real.toNNReal_mul ht.le]; congr 1; ext; exact (Real.coe_toNNReal u.1 u.2.1).symm
    rw [le_div_iff₀' hsq_s, unitIntervalRestrict_apply]; dsimp only [B, Tnn] at htime ⊢
    rw [htime, Real.coe_toNNReal t ht.le, brownianCoord_scaleShiftPath, zero_add, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hsq_t), abs_of_pos (Real.sqrt_pos.mpr hm), Real.sqrt_mul hm.le t,
      mul_assoc, mul_inv_cancel_left₀ hsq_t.ne']
  have hpre : scaleShiftPath m 0 ⁻¹' Ev = R ⁻¹' K := by
    ext ω; simp only [mem_preimage, Ev, K, mem_inter_iff, mem_ofPred]
    refine ⟨fun ⟨hstay, hend⟩ ↦ ⟨(ContinuousMap.norm_le (R ω) (by positivity)).mpr fun u ↦ ?_,
        by rw [hrel]; simpa using hend⟩,
      fun ⟨hnorm, hend⟩ ↦ ⟨fun τ hτ ↦ ?_, by simpa using (hrel ω 1 r).mp hend⟩⟩
    · rw [Real.norm_eq_abs, hrel]
      exact hstay _ ⟨mul_nonneg ht.le u.2.1, mul_le_of_le_one_right ht.le u.2.2⟩
    · let u : unitInterval := ⟨τ / t, div_nonneg hτ.1 ht.le, (div_le_one ht).mpr hτ.2⟩
      have hu := (ContinuousMap.norm_le (R ω) (by positivity)).mp hnorm u
      rw [Real.norm_eq_abs, hrel] at hu; simpa [u, mul_div_cancel₀ τ ht.ne'] using hu
  rw [show (brownianMeasure m 0).real Ev =
      (stdWienerMeasure : Measure C(unitInterval, ℝ)).real K by
    rw [brownianMeasure_def, measureReal_def,
      Measure.map_apply (measurable_scaleShiftPath m 0) hEv_meas, hpre,
      ← Measure.map_apply (measurable_unitIntervalRestrict hcont
        (fun _ ↦ measurable_const.mul (ContinuousMap.measurable_eval _))) hK_meas,
      hR_law.map_eq, ← measureReal_def]]
  change (stdWienerMeasure : Measure C(unitInterval, ℝ)).real
      {γ | ‖γ‖ ≤ 1 / √(m * t) ∧ |γ 1| ≤ r / √(m * t)} = _
  rw [stdWienerMeasure_norm_le_and_abs_eval_one_le (div_pos hr0 hsq_s)
      ((div_lt_div_iff_of_pos_right hsq_s).mpr hr1)]
  refine tsum_congr fun k ↦ congrArg ((-1 : ℝ) ^ k * ·) ?_
  rw [← show (gaussianReal 0 1).map (√(m * t) * ·) = gaussianReal 0 (m * t).toNNReal by
    rw [gaussianReal_map_const_mul]; congr 1; · ring
    · ext; simp [Real.sq_sqrt hs.le, Real.coe_toNNReal (m * t) hs.le]]
  simp only [measureReal_def, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  congr 2; ext u
  rw [show 2 * (k : ℝ) * (1 / √(m * t)) - r / √(m * t) = (2 * k - r) / √(m * t) by ring,
    show 2 * (k : ℝ) * (1 / √(m * t)) + r / √(m * t) = (2 * k + r) / √(m * t) by ring]
  simp only [mem_Icc, mem_preimage, div_le_iff₀' hsq_s, le_div_iff₀' hsq_s]

private lemma gaussianReal_Icc_shift_eq_setIntegral {s r : ℝ} (hs : 0 < s) (k : ℤ) :
    (gaussianReal 0 s.toNNReal).real (Icc (2 * (k : ℝ) - r) (2 * (k : ℝ) + r)) =
      ∫ y in Icc (-r) r, gaussianPDFReal 0 s.toNNReal (y + 2 * (k : ℝ)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (Real.toNNReal_pos.mpr hs).ne',
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ gaussianPDFReal_nonneg _ _ _),
    ← integral_indicator measurableSet_Icc, ← integral_add_right_eq_self
      (fun z ↦ (Icc (2 * (k : ℝ) - r) (2 * (k : ℝ) + r)).indicator
        (gaussianPDFReal 0 s.toNNReal) z) (2 * (k : ℝ)), ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hmem : y + 2 * (k : ℝ) ∈ Icc (2 * (k : ℝ) - r) (2 * (k : ℝ) + r) ↔ y ∈ Icc (-r) r := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hy : y ∈ Icc (-r) r <;> simp [hy, hmem.mpr, mt hmem.mp]

private def poissonDualTerm (s y : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (((-(((2 * (n : ℝ) - 1) ^ 2 * π ^ 2 * s) / 8) : ℝ) : ℂ) +
    ((((2 * (n : ℝ) - 1) * π * y) / 2 : ℝ) : ℂ) * Complex.I)
private def poissonDualRe (s y : ℝ) (n : ℤ) : ℝ :=
  exp (-(((2 * (n : ℝ) - 1) ^ 2 * π ^ 2 * s) / 8)) * cos (((2 * (n : ℝ) - 1) * π * y) / 2)

private lemma tsum_alternating_gaussianPDFReal_eq_cos {s : ℝ} (hs : 0 < s) (y : ℝ) :
    (∑' k : ℤ, (-1 : ℝ) ^ k * gaussianPDFReal 0 s.toNNReal (y + 2 * (k : ℝ))) =
      ∑' n : ℕ, exp (-(((2 * (n : ℝ) + 1) ^ 2 * π ^ 2 * s) / 8)) *
        cos (((2 * (n : ℝ) + 1) * π * y) / 2) := by
  have ha₀ : 0 < 2 / (π * s) := by positivity
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let a : ℂ := ((2 / (π * s) : ℝ) : ℂ); let b : ℂ := ((-y / (π * s) : ℝ) : ℂ) + Complex.I / 2
  have ha_re : 0 < a.re := by rw [Complex.ofReal_re]; exact ha₀
  let pref : ℂ := ((1 / √(2 * π * s) : ℝ) : ℂ) * Complex.exp ((-(y ^ 2 / (2 * s)) : ℝ) : ℂ)
  have hmul := congrArg (pref * ·) (Complex.tsum_exp_neg_quadratic ha_re b)
  rw [← tsum_mul_left] at hmul
  have hlhs_term (k : ℤ) : pref * Complex.exp (-π * a * (k : ℂ) ^ 2 + 2 * π * b * (k : ℂ)) =
      (((-1 : ℝ) ^ k * gaussianPDFReal 0 s.toNNReal (y + 2 * (k : ℝ)) : ℝ) : ℂ) := by
    dsimp only [pref, a, b]
    rw [mul_assoc, ← Complex.exp_add, gaussianPDFReal_zero_eq hs,
      show ((-(y ^ 2 / (2 * s)) : ℝ) : ℂ) + (-↑π * ↑(2 / (π * s)) * (k : ℂ) ^ 2 +
          2 * ↑π * (↑(-y / (π * s)) + Complex.I / 2) * (k : ℂ)) =
        ((-(y + 2 * (k : ℝ)) ^ 2 / (2 * s) : ℝ) : ℂ) + (k : ℂ) * (↑π * Complex.I) by
          push_cast; field_simp; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]; push_cast; ring
  simp_rw [hlhs_term] at hmul; rw [← Complex.ofReal_tsum] at hmul
  have hpref_a : ((1 / √(2 * π * s) : ℝ) : ℂ) * (1 / a ^ (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
    have hcpow : a ^ (1 / 2 : ℂ) = ((√(2 / (π * s)) : ℝ) : ℂ) := by
      dsimp only [a]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow ha₀.le, ← Real.sqrt_eq_rpow]
    have hreal : (1 / √(2 * π * s)) * (1 / √(2 / (π * s))) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity),
        show (2 * π * s) * (2 / (π * s)) = (2 : ℝ) ^ 2 by field_simp, Real.sqrt_sq (by norm_num)]
    rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, hreal]; norm_num
  have hrhs_eq : pref * (1 / a ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-↑π / a * ((n : ℂ) + Complex.I * b) ^ 2)) =
      (1 / 2 : ℂ) * ∑' n : ℤ, poissonDualTerm s y n := by
    rw [show ∀ X : ℂ, pref * (1 / a ^ (1 / 2 : ℂ) * X) =
        (1 / 2 : ℂ) * (Complex.exp ((-(y ^ 2 / (2 * s)) : ℝ) : ℂ) * X) from fun X ↦ by
      dsimp only [pref]; linear_combination
        Complex.exp ((-(y ^ 2 / (2 * s)) : ℝ) : ℂ) * X * hpref_a, ← tsum_mul_left]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [← Complex.exp_add, poissonDualTerm]; congr 1
    dsimp only [a, b]; push_cast; field_simp [hpi, hsC]; ring_nf
    simp only [Complex.I_sq,
      show Complex.I ^ 3 = -Complex.I by linear_combination Complex.I * Complex.I_sq,
      show Complex.I ^ 4 = 1 by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq]; ring
  rw [hrhs_eq] at hmul
  have hgZ_sum : Summable (poissonDualTerm s y) := by
    refine Summable.of_norm ?_
    have hnorm (n : ℤ) :
        ‖poissonDualTerm s y n‖ = exp (-(((2 * (n : ℝ) - 1) ^ 2 * π ^ 2 * s) / 8)) := by
      rw [poissonDualTerm, Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    simp_rw [hnorm]; have hc : 0 < π ^ 2 * s / 8 := by positivity
    refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun n ↦ ?_)
      ((summable_exp_neg_mul_int_sq_aux hc).mul_left (exp (π ^ 2 * s / 8)))
    rw [← exp_add]; apply exp_le_exp.mpr
    have hsq_ge : (n : ℝ) ^ 2 - 1 ≤ (2 * (n : ℝ) - 1) ^ 2 := by
      rcases le_or_gt n 0 with hn | hn
      · nlinarith [show (n : ℝ) ≤ 0 by exact_mod_cast hn, sq_nonneg (n : ℝ)]
      · nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn, sq_nonneg ((n : ℝ) - 1)]
    linarith [mul_le_mul_of_nonneg_left hsq_ge hc.le]
  have hre := congrArg Complex.re hmul
  rw [Complex.ofReal_re, Complex.mul_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
    show (1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, Complex.re_tsum hgZ_sum] at hre
  have hre_term (n : ℤ) : (poissonDualTerm s y n).re = poissonDualRe s y n := by
    rw [poissonDualTerm, poissonDualRe, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re,
      Complex.exp_ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre_term] at hre
  let fS : ℤ → ℝ := fun k ↦ poissonDualRe s y (k + 1)
  have hfS_sum : Summable fS := ((Complex.reCLM.summable hgZ_sum).congr hre_term).comp_injective
    (Equiv.addRight (1 : ℤ)).injective
  rw [hre, ← (Equiv.addRight (1 : ℤ)).tsum_eq (poissonDualRe s y)]
  change (1 / 2 : ℝ) * ∑' k : ℤ, fS k = _
  rw [tsum_of_nat_of_neg_add_one (f := fS) (hfS_sum.comp_injective Nat.cast_injective)
    (hfS_sum.comp_injective fun _ _ h ↦ by omega),
    show (∑' m : ℕ, fS m) = ∑' m : ℕ, exp (-(((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 * s) / 8)) *
      cos (((2 * (m : ℝ) + 1) * π * y) / 2) from
      tsum_congr fun m ↦ by dsimp only [fS, poissonDualRe]; congr 2 <;> push_cast <;> ring,
    show (∑' m : ℕ, fS (-((m : ℤ) + 1))) =
      ∑' m : ℕ, exp (-(((2 * (m : ℝ) + 1) ^ 2 * π ^ 2 * s) / 8)) *
        cos (((2 * (m : ℝ) + 1) * π * y) / 2) from tsum_congr fun m ↦ by
      dsimp only [fS, poissonDualRe]
      rw [show (2 * ((-((m : ℤ) + 1) + 1 : ℤ) : ℝ) - 1) ^ 2 = (2 * (m : ℝ) + 1) ^ 2 by
          push_cast; ring,
        show ((2 * ((-((m : ℤ) + 1) + 1 : ℤ) : ℝ) - 1) * π * y) / 2 =
          -(((2 * (m : ℝ) + 1) * π * y) / 2) by push_cast; ring, Real.cos_neg]]; ring

private def cosSeriesTerm (s y : ℝ) (n : ℕ) : ℝ :=
  exp (-(((2 * (n : ℝ) + 1) ^ 2 * π ^ 2 * s) / 8)) * cos (((2 * (n : ℝ) + 1) * π * y) / 2)

private lemma cos_series_ge_of_large_time {s y : ℝ} (hs : 1 / 4 ≤ s) (hy : |y| ≤ 2 / 3) :
    (1 / 6) * exp (-(π ^ 2 * s) / 8) ≤ ∑' n : ℕ, cosSeriesTerm s y n := by
  have hmaj (m : ℕ) :
      ‖cosSeriesTerm s y (m + 1)‖ ≤ exp (-(π ^ 2 * s) / 8) * (exp (-2 : ℝ)) ^ (m + 1) := by
    rw [cosSeriesTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans ?_
    rw [← Real.exp_nat_mul, ← exp_add]; apply exp_le_exp.mpr
    have hpi9 : (9 : ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
    have hm_quad : 8 * ((m : ℝ) + 1) ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 := by
      push_cast; nlinarith
    have hq_nn : 0 ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 := by linarith
    have hprod := mul_le_mul (mul_le_mul hm_quad hpi9 (by norm_num) hq_nn) hs (by norm_num)
      (mul_nonneg hq_nn (sq_nonneg π))
    push_cast at hprod ⊢; linarith
  obtain ⟨htail_sum, htail_bd⟩ := norm_tsum_le_of_le_geom (exp_pos _).le hmaj
  rw [← ((summable_nat_add_iff 1).mp htail_sum).sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hcos0 : 1 / 2 ≤ cos ((π * y) / 2) := by
    have hang_le : |(π * y) / 2| ≤ π / 3 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hang_le.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hang_le
    rwa [Real.cos_pi_div_three, Real.cos_abs] at hanti
  have h0_lo : (1 / 2) * exp (-(π ^ 2 * s) / 8) ≤ cosSeriesTerm s y 0 := by
    rw [cosSeriesTerm]; simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul, neg_div]
    nlinarith [(exp_pos (-(π ^ 2 * s / 8))).le]
  rw [Real.norm_eq_abs] at htail_bd; linarith [(abs_le.mp htail_bd).1]

private lemma alternating_tsum_ge_large_time {s r : ℝ} (hs : 1 / 4 ≤ s) (hr0 : 0 < r)
    (hr : r ≤ 2 / 3) :
    (1 / 3) * exp (-(π ^ 2 * s) / 8) * r ≤
      ∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 s.toNNReal).real (Icc (2 * k - r) (2 * k + r)) := by
  have hs0 : 0 < s := by linarith
  let μ : Measure ℝ := volume.restrict (Icc (-r) r); let c : ℝ := 1 / (2 * s)
  let F : ℤ → ℝ → ℝ := fun k y ↦ (-1 : ℝ) ^ k * gaussianPDFReal 0 s.toNNReal (y + 2 * (k : ℝ))
  let bnd : ℤ → ℝ := fun k ↦ (1 / √(2 * π * s)) * (exp c * exp (-c * (k : ℝ) ^ 2))
  have hbnd_sum : Summable bnd := by
    simp_rw [bnd, ← mul_assoc]
    exact (summable_exp_neg_mul_int_sq_aux (by positivity : 0 < c)).mul_left _
  have hF_le : ∀ k : ℤ, ∀ y ∈ Icc (-r) r, ‖F k y‖ ≤ bnd k := fun k y hy ↦ by
    dsimp only [F, bnd]
    rw [Real.norm_eq_abs, abs_mul, abs_neg_one_zpow_eq_one, one_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_zero_eq hs0, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity); dsimp only [c]
    have hk_sq : (k : ℝ) ^ 2 - 1 ≤ (y + 2 * (k : ℝ)) ^ 2 := by
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · nlinarith [show (k : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hk, hy.1, hy.2]
      · simp; linarith [sq_nonneg y]
      · nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk, hy.1, hy.2]
    exact (by rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_right hk_sq (by positivity) :
      -(y + 2 * (k : ℝ)) ^ 2 / (2 * s) ≤ -((k : ℝ) ^ 2 - 1) / (2 * s)).trans_eq (by ring)
  have hF_int (k : ℤ) : Integrable (F k) μ :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := bnd k)).mono'
      ((measurable_const.mul ((measurable_gaussianPDFReal _ _).comp
        (measurable_id.add_const _))).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ hF_le k y hy)
  have hF_sum : Summable (fun k : ℤ ↦ ∫ y, ‖F k y‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
      (setIntegral_mono_on (hF_int k).norm
        (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := bnd k))
        measurableSet_Icc (hF_le k)).trans_eq <| by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -r ≤ r), smul_eq_mul]
          ring) (hbnd_sum.mul_left (2 * r))
  rw [show (∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 s.toNNReal).real (Icc (2 * k - r) (2 * k + r))) =
      ∫ y in Icc (-r) r, ∑' k : ℤ, F k y from
    (tsum_congr fun k ↦ by
      rw [gaussianReal_Icc_shift_eq_setIntegral hs0 k, ← integral_const_mul]).trans
      (integral_tsum_of_summable_integral_norm hF_int hF_sum)]
  have hint_tsum : IntegrableOn (fun y ↦ ∑' k : ℤ, F k y) (Icc (-r) r) := by
    refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := ∑' k : ℤ, bnd k)).mono'
      (AEStronglyMeasurable.tsum fun k ↦ (hF_int k).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hFk_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hF_le k y hy) hbnd_sum
    exact (norm_tsum_le_tsum_norm hFk_sum).trans
      (hFk_sum.tsum_le_tsum (fun k ↦ hF_le k y hy) hbnd_sum)
  refine (le_of_eq ?_).trans (setIntegral_mono_on
    (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := (1 / 6) * exp (-(π ^ 2 * s) / 8)))
    hint_tsum measurableSet_Icc fun y hy ↦ by
      dsimp only [F]; rw [tsum_alternating_gaussianPDFReal_eq_cos hs0 y]
      exact cos_series_ge_of_large_time hs (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -r ≤ r), smul_eq_mul]; ring

private def shiftedGaussianTerm (s r : ℝ) (k : ℤ) : ℝ :=
  (-1 : ℝ) ^ k * (gaussianReal 0 s.toNNReal).real (Icc (2 * k - r) (2 * k + r))

private lemma alternating_tsum_ge_small_time {s r : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 4)
    (hr0 : 0 < r) (hr : r ≤ 2 / 3) :
    (2 / 3) * (r / √(2 * π * s)) * exp (-r ^ 2 / (2 * s)) ≤
      ∑' k : ℤ, shiftedGaussianTerm s r k := by
  let c0 : ℝ := (1 / √(2 * π * s)) * exp (-r ^ 2 / (2 * s))
  let I0_lo : ℝ := 2 * r * c0
  have hI0_lo_nn : 0 ≤ I0_lo := by positivity
  have hint_shift (k : ℤ) :
      IntegrableOn (fun y ↦ gaussianPDFReal 0 s.toNNReal (y + 2 * (k : ℝ))) (Icc (-r) r) :=
    ((integrable_gaussianPDFReal 0 s.toNNReal).comp_add_right (2 * (k : ℝ))).integrableOn
  have hI0 : I0_lo ≤ shiftedGaussianTerm s r 0 := by
    rw [shiftedGaussianTerm, zpow_zero, one_mul, gaussianReal_Icc_shift_eq_setIntegral hs0 0]
    refine (le_of_eq ?_).trans (setIntegral_mono_on
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := c0)) (hint_shift 0)
      measurableSet_Icc fun y hy ↦ ?_)
    · rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -r ≤ r), smul_eq_mul]
      dsimp only [I0_lo, c0]; ring
    · rw [gaussianPDFReal_zero_eq hs0]; simp only [Int.cast_zero, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right
        (sq_le_sq.mpr ((abs_le.mpr hy).trans_eq (abs_of_pos hr0).symm)) (by positivity)
  have hIk_bd : ∀ j : ℕ, ∀ k : ℤ, k = (j : ℤ) + 1 ∨ k = -((j : ℤ) + 1) →
      ‖shiftedGaussianTerm s r k‖ ≤ I0_lo * (exp (-2 : ℝ)) ^ (j + 1) := fun j k hk ↦ by
    rw [shiftedGaussianTerm, Real.norm_eq_abs, abs_mul, abs_neg_one_zpow_eq_one, one_mul,
      abs_of_nonneg measureReal_nonneg, gaussianReal_Icc_shift_eq_setIntegral hs0 k]
    refine (setIntegral_mono_on (hint_shift k)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := c0 * (exp (-2 : ℝ)) ^ (j + 1)))
      measurableSet_Icc fun y hy ↦ ?_).trans_eq ?_
    · rw [gaussianPDFReal_zero_eq hs0]; dsimp only [c0]
      rw [← Real.exp_nat_mul, mul_assoc (1 / √(2 * π * s)), ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      have habs_yk : 2 * ((j : ℝ) + 1) - 2 / 3 ≤ |y + 2 * (k : ℝ)| := by
        rcases hk with rfl | rfl
        · rw [abs_of_nonneg (by push_cast; linarith [hy.1])]; push_cast; linarith [hy.1]
        · rw [abs_of_nonpos (by push_cast; linarith [hy.2])]; push_cast; linarith [hy.2]
      have h1 : (2 * ((j : ℝ) + 1) - 2 / 3) ^ 2 ≤ (y + 2 * (k : ℝ)) ^ 2 := by
        rw [← sq_abs (y + 2 * (k : ℝ))]; exact pow_le_pow_left₀ (by linarith) habs_yk 2
      have hdiv : 2 * (((j + 1 : ℕ) : ℝ)) ≤ ((y + 2 * (k : ℝ)) ^ 2 - r ^ 2) / (2 * s) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * s)]; push_cast; nlinarith
      linarith [show -(y + 2 * (k : ℝ)) ^ 2 / (2 * s) =
        -r ^ 2 / (2 * s) - ((y + 2 * (k : ℝ)) ^ 2 - r ^ 2) / (2 * s) by ring]
    · rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : -r ≤ r), smul_eq_mul]
      dsimp only [I0_lo, c0]; ring
  obtain ⟨hsum_pos, hbd1⟩ := norm_tsum_le_of_le_geom hI0_lo_nn
    (f := fun j : ℕ ↦ shiftedGaussianTerm s r ((j : ℤ) + 1)) fun j ↦ hIk_bd j _ (Or.inl rfl)
  obtain ⟨hsum_neg, hbd2⟩ := norm_tsum_le_of_le_geom hI0_lo_nn
    (f := fun j : ℕ ↦ shiftedGaussianTerm s r (-((j : ℤ) + 1))) fun j ↦ hIk_bd j _ (Or.inr rfl)
  rw [tsum_of_add_one_of_neg_add_one (f := shiftedGaussianTerm s r) hsum_pos hsum_neg]
  rw [Real.norm_eq_abs] at hbd1 hbd2
  refine (le_of_eq (b := (1 / 3) * I0_lo) (by dsimp only [I0_lo, c0]; ring)).trans ?_
  linarith [(abs_le.mp hbd1).1, (abs_le.mp hbd2).1, hI0]

/-- **Lemma A.2(iii)** (`\label{Paper02_roberts_lemma}`): Roberts' unit-tube lower bound for
speed-$m$ Brownian motion. -/
theorem brownian_stay_unit_tube_lower_bound {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    ∃ C₁ > 0, ∀ t ≥ T, ∀ R ∈ Icc (0 : ℝ) 1,
      C₁ * exp (-(π ^ 2 * m * t) / 8) * min R (2 / 3) ≤
        (brownianMeasure m 0).real
          {ω | (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω| ≤ 1) ∧ |brownianCoord t ω| ≤ R} := by
  let C₁ : ℝ := min (1 / 3) ((2 / (3 * √π)) * exp (-2 / (9 * m * T)))
  refine ⟨C₁, by positivity, fun t htT R hR ↦ ?_⟩
  rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
  · rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 2 / 3), mul_zero]; exact measureReal_nonneg
  · let r : ℝ := min R (2 / 3); let s : ℝ := m * t
    have hr_pos : 0 < r := lt_min hR_pos (by norm_num); have hr_le : r ≤ 2 / 3 := min_le_right _ _
    have ht_pos : 0 < t := hT.trans_le htT; have hs_pos : 0 < s := mul_pos hm ht_pos
    have hs_ge : m * T ≤ s := mul_le_mul_of_nonneg_left htT hm.le
    refine le_trans (b := (brownianMeasure m 0).real
      {ω | (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω| ≤ 1) ∧ |brownianCoord t ω| ≤ r}) ?_
      (measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (min_le_left R (2 / 3))⟩)
    rw [brownian_unit_tube_eq_alternating_tsum hm ht_pos hr_pos (hr_le.trans_lt (by norm_num))]
    rcases le_or_gt (1 / 4 : ℝ) s with hs_lg | hs_sm
    · refine le_trans ?_ (alternating_tsum_ge_large_time hs_lg hr_pos hr_le)
      rw [show π ^ 2 * m * t = π ^ 2 * s by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le) hr_pos.le
    · refine le_trans ?_ (alternating_tsum_ge_small_time hs_pos hs_sm.le hr_pos hr_le)
      have hinv_ge : 1 / √π ≤ 1 / √(2 * π * s) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hs_sm.le]))
      have hexp_ge : exp (-2 / (9 * m * T)) ≤ exp (-r ^ 2 / (2 * s)) := by
        apply exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
        exact (div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by linarith)).trans_eq
          (by ring : (4 / 9) / (2 * (m * T)) = 2 / (9 * m * T))
      have hexp_le1 : exp (-(π ^ 2 * m * t) / 8) ≤ 1 := exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
      calc C₁ * exp (-(π ^ 2 * m * t) / 8) * r
          ≤ ((2 / (3 * √π)) * exp (-2 / (9 * m * T))) * 1 * r := mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_right _ _) hexp_le1 (exp_pos _).le (by positivity)) hr_pos.le
        _ = (2 / 3) * (r * (1 / √π)) * exp (-2 / (9 * m * T)) := by ring
        _ ≤ (2 / 3) * (r * (1 / √(2 * π * s))) * exp (-r ^ 2 / (2 * s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hinv_ge hr_pos.le) (by norm_num))
              hexp_ge (exp_pos _).le (by positivity)
        _ = (2 / 3) * (r / √(2 * π * s)) * exp (-r ^ 2 / (2 * s)) := by ring

/-! ### 4. Lemma A.2(iv): Tilted Brownian Tube Lower Bound via Girsanov -/

/-- **Lemma A.2(iv)** (`\label{Paper02_tilted_tube_BM}`): drifted Brownian tube lower bound via
Girsanov's theorem and spatial scaling to speed `m / R²`. -/
theorem brownian_tilted_tube_lower_bound {m R cStar : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hc : 0 < cStar) :
    ∃ C₂ > 0, ∀ b : ℝ, |b| ≤ cStar → ∀ r ∈ Icc (0 : ℝ) R, ∀ t ≥ 1,
      C₂ * r * exp (-(b ^ 2 * t) / (2 * m) - (π ^ 2 * m * t) / (8 * R ^ 2)) ≤
        (brownianMeasure m 0).real {ω |
          (∀ τ ∈ Icc (0 : ℝ) t, |brownianCoord τ ω - b * τ| ≤ R) ∧
            |brownianCoord t ω - b * t| ≤ r} := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    brownian_stay_unit_tube_lower_bound (by positivity : 0 < m / R ^ 2) zero_lt_one
  let C₂ : ℝ := exp (-(cStar * R / m)) * C₁ * (2 / (3 * R))
  refine ⟨C₂, by positivity, fun b hb r hr t ht1 ↦ ?_⟩
  have ht : 0 < t := zero_lt_one.trans_le ht1
  let θ : ℝ := b / √m; let Tnn : ℝ≥0 := t.toNNReal
  let P : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure; let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun u ω ↦ ω u
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural W fun u ↦ (ContinuousMap.measurable_eval u).stronglyMeasurable) W P :=
    isPreBrownianReal_eval_canonicalWienerMeasure.isFilteredPreBrownianReal_natural _
  let Q : Measure C(ℝ≥0, ℝ) := P.tilted (fun ω ↦ θ * W Tnn ω)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted (hW.integrable_exp_mul_eval θ Tnn)
  let Φ : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun u ↦ ω u - θ * (min u Tnn : ℝ≥0), by fun_prop⟩
  have hΦ_meas : Measurable Φ := (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr
    fun u _ ↦ (ContinuousMap.measurable_eval u).sub measurable_const
  have hQ_map : Q.map Φ = P := map_eq_canonicalWienerMeasure_of_isPreBrownianReal hΦ_meas
    (hW.sub_mul_min_tilted_mul_eval θ Tnn).toIsPreBrownianReal
  let A_b : Set C(ℝ≥0, ℝ) := scaleShiftPath m 0 ⁻¹' driftedTubeSet t b R r
  let A_0 : Set C(ℝ≥0, ℝ) := scaleShiftPath m 0 ⁻¹' driftedTubeSet t 0 R r
  have hAb_meas := (measurableSet_driftedTube t b R r).preimage (measurable_scaleShiftPath m 0)
  have hA0_meas := (measurableSet_driftedTube t 0 R r).preimage (measurable_scaleShiftPath m 0)
  have hpre_Φ : Φ ⁻¹' A_0 = A_b := by
    ext ω
    have hcoord_Φ : ∀ τ ∈ Icc (0 : ℝ) t, brownianCoord τ (scaleShiftPath m 0 (Φ ω)) =
        brownianCoord τ (scaleShiftPath m 0 ω) - b * τ := fun τ hτ ↦ by
      rw [brownianCoord_scaleShiftPath, brownianCoord_scaleShiftPath]
      dsimp only [Φ, ContinuousMap.coe_mk, Tnn, θ]
      rw [min_eq_left (Real.toNNReal_le_toNNReal hτ.2), Real.coe_toNNReal τ hτ.1, zero_add,
        zero_add]
      field_simp
    simp only [A_0, A_b, driftedTubeSet, zero_mul, sub_zero, mem_preimage, mem_ofPred]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun τ hτ ↦ by rw [← hcoord_Φ τ hτ]; exact h1 τ hτ,
        by rw [← hcoord_Φ t ⟨ht.le, le_rfl⟩]; exact h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun τ hτ ↦ by rw [hcoord_Φ τ hτ]; exact h1 τ hτ,
        by rw [hcoord_Φ t ⟨ht.le, le_rfl⟩]; exact h2⟩⟩
  have hQA_eq : P.real A_0 = Q.real A_b := by
    rw [← hQ_map, measureReal_def, Measure.map_apply hΦ_meas hA0_meas, hpre_Φ, ← measureReal_def]
  let M : ℝ := exp (cStar * R / m + b ^ 2 * t / (2 * m)); have hM_pos : 0 < M := exp_pos _
  have hQ_le_MP : Q.real A_b ≤ M * P.real A_b := by
    have hZ_le : ∀ ω ∈ A_b, TauCeti.Probability.exponentialMartingale θ W Tnn ω ≤ M :=
        fun ω hω ↦ by
      have hend : |√m * ω Tnn - b * t| ≤ R := by
        have h2 := hω.2; rw [brownianCoord_scaleShiftPath, zero_add] at h2; exact h2.trans hr.2
      rw [TauCeti.Probability.exponentialMartingale_def]; apply exp_le_exp.mpr
      have halg : θ * W Tnn ω - θ ^ 2 * (Tnn : ℝ) / 2 =
          (b / m) * (√m * ω Tnn - b * t) + b ^ 2 * t / (2 * m) := by
        dsimp only [θ, W, Tnn]; rw [Real.coe_toNNReal t ht.le, div_pow, Real.sq_sqrt hm.le]
        field_simp; ring_nf; rw [Real.sq_sqrt hm.le]
      have hprod_le : (b / m) * (√m * ω Tnn - b * t) ≤ cStar * R / m :=
        (le_abs_self _).trans <| by
          rw [abs_mul, abs_div, abs_of_pos hm, mul_div_right_comm]
          exact mul_le_mul (div_le_div_of_nonneg_right hb hm.le) hend (abs_nonneg _) (by positivity)
      linarith
    have hlint : Q A_b ≤ ENNReal.ofReal M * P A_b := by
      dsimp only [Q]; rw [hW.tilted_mul_eval_eq_withDensity θ Tnn, withDensity_apply _ hAb_meas]
      exact (setLIntegral_mono' hAb_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal (hZ_le ω hω)).trans_eq
        (by simp [A_b])
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A_b)) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le] at hto
  have hA0_eq : A_0 = scaleShiftPath (m / R ^ 2) 0 ⁻¹' driftedTubeSet t 0 1 (r / R) := by
    ext ω
    have hsc (τ c : ℝ) : |brownianCoord τ (scaleShiftPath (m / R ^ 2) 0 ω)| ≤ c / R ↔
        |brownianCoord τ (scaleShiftPath m 0 ω)| ≤ c := by
      rw [brownianCoord_scaleShiftPath, brownianCoord_scaleShiftPath, zero_add, zero_add,
        Real.sqrt_div hm.le, Real.sqrt_sq hR.le, div_mul_eq_mul_div, abs_div, abs_of_pos hR,
        div_le_div_iff_of_pos_right hR]
    simp only [A_0, driftedTubeSet, zero_mul, sub_zero, mem_preimage, mem_ofPred, ← hsc _ r,
      show (1 : ℝ) = R / R by rw [div_self hR.ne'], ← hsc _ R]
  have hP_A0 :
      P.real A_0 = (brownianMeasure (m / R ^ 2) 0).real (driftedTubeSet t 0 1 (r / R)) := by
    rw [brownianMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_scaleShiftPath _ 0) (measurableSet_driftedTube _ _ _ _),
      ← hA0_eq]
  have hP_Ab : P.real A_b = (brownianMeasure m 0).real (driftedTubeSet t b R r) := by
    rw [brownianMeasure_def, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_scaleShiftPath m 0) (measurableSet_driftedTube _ _ _ _)]
  have hfr : (2 / (3 * R)) * r = (2 / 3) * (r / R) := by ring
  have hmin_ge : (2 / (3 * R)) * r ≤ min (r / R) (2 / 3) :=
    le_min (by linarith [div_nonneg hr.1 hR.le]) (by linarith [(div_le_one hR).mpr hr.2])
  have hEv0_lo : C₁ * (2 / (3 * R)) * r * exp (-(π ^ 2 * m * t) / (8 * R ^ 2)) ≤ P.real A_0 := by
    rw [hP_A0]
    have hrob := hC₁ t ht1 (r / R) ⟨div_nonneg hr.1 hR.le, (div_le_one hR).mpr hr.2⟩
    simpa [driftedTubeSet] using (le_of_eq <| by
      rw [show exp (-(π ^ 2 * m * t) / (8 * R ^ 2)) =
        exp (-(π ^ 2 * (m / R ^ 2) * t) / 8) by congr 1; ring]; ring).trans
      ((mul_le_mul_of_nonneg_left hmin_ge (by positivity)).trans hrob)
  change _ ≤ (brownianMeasure m 0).real (driftedTubeSet t b R r)
  rw [← hP_Ab]
  have hdiv_MP : P.real A_0 / M ≤ P.real A_b := by
    rw [hQA_eq, div_le_iff₀' hM_pos]; exact hQ_le_MP
  have hCM : C₂ * r * exp (-(b ^ 2 * t) / (2 * m) - (π ^ 2 * m * t) / (8 * R ^ 2)) =
      (C₁ * (2 / (3 * R)) * r * exp (-(π ^ 2 * m * t) / (8 * R ^ 2))) / M := by
    rw [eq_div_iff hM_pos.ne']; dsimp only [C₂, M]
    rw [show exp (-(cStar * R / m)) * C₁ * (2 / (3 * R)) * r *
        exp (-(b ^ 2 * t) / (2 * m) - (π ^ 2 * m * t) / (8 * R ^ 2)) *
        exp (cStar * R / m + b ^ 2 * t / (2 * m)) =
      C₁ * (2 / (3 * R)) * r * (exp (-(cStar * R / m)) *
        exp (-(b ^ 2 * t) / (2 * m) - (π ^ 2 * m * t) / (8 * R ^ 2)) *
        exp (cStar * R / m + b ^ 2 * t / (2 * m))) by ring, ← exp_add, ← exp_add]
    congr 2; ring
  rw [hCM]; exact (div_le_div_of_nonneg_right hEv0_lo hM_pos.le).trans hdiv_MP

end Papers.arxiv_2607_12864
