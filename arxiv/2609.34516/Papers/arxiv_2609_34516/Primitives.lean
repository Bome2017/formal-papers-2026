module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)",
   arXiv:2609.34516 (v1), https://arxiv.org/abs/2609.34516. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_34516.SobolevSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Iterated Primitives and the Affine Rescaling Operator `T : \mathring W_2^3(0, 1) \to X`

This module constructs higher-order 1D Sobolev functions on `(a, b)` from iterated interval
integrals (`exists_wkp2_of_primitive` and `exists_wkp3_of_primitive`) and defines the affine
rescaling operator `T : \mathring W_2^3(0, 1) \to X`, `(Tu)(t) = u'((t + 1) / 2)`
(`\label{lem:reduction}`(iii)), together with its pointwise representative formula and weak
second derivative `(Tu)''(t) = \frac{1}{4} u'''((t + 1) / 2)`.

## Main declarations

* `Papers.arxiv_2609_34516.exists_wkp2_of_primitive`: constructs `w \in W^{2,2}(a, b)` with
  weak second derivative `f \in L^2(a, b)` and zero initial values at `a`.
* `Papers.arxiv_2609_34516.exists_wkp3_of_primitive`: constructs `u \in W^{3,2}(a, b)` with
  weak third derivative `h \in L^2(a, b)` and zero initial values at `a`.
* `Papers.arxiv_2609_34516.rescaleOpT`: the linear operator
  `T : \mathring W_2^3(0, 1) \toₗ[\mathbb{R}] X`.
* `Papers.arxiv_2609_34516.intervalRepresentativeL_rescaleOpT`: pointwise identity
  `(Tu)(t) = u'((t + 1) / 2)` on `[-1, 1]`.
* `Papers.arxiv_2609_34516.operatorD2_rescaleOpT_ae`: a.e. identity
  `(Tu)''(t) = (1 / 4) u'''((t + 1) / 2)` on `(-1, 1)`.

## Source correspondence

* `article.tex` (`arXiv:2609.34516v1`):
  * `\label{lem:reduction}` (part (iii)): `rescaleOpT`, `intervalRepresentativeL_rescaleOpT`,
    `operatorD2_rescaleOpT_ae`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2609_34516

open TauCeti

local instance instIsFiniteMeasureIoo {a b : ℝ} :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩

/-! ### Iterated primitive constructors for `W^{2,2}(a, b)` and `W^{3,2}(a, b)` -/

/-- Given `a < b` and `f ∈ L^2(a, b)`, the double primitive
`V(t) = \int_a^t \int_a^s f(r)\,dr\,ds` defines an element `w ∈ W^{2,2}(a, b)` with continuous
representative `V`, first derivative representative `V_1(t) = \int_a^t f(s)\,ds`, and weak second
derivative `f`. -/
theorem exists_wkp2_of_primitive {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab (Wkp.firstOrderL 1 w) t =
        ∫ s in a..t.1, ∫ r in a..s, f r) ∧
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w) t =
        ∫ r in a..t.1, f r) ∧
      sobolevDerivL a b 2 2 2 le_rfl w = hf.toLp f := by
  have hf_int : IntegrableOn f (Ioo a b) volume := hf.integrable one_le_two
  let V1 : ℝ → ℝ := fun t ↦ ∫ r in a..t, f r
  let V : ℝ → ℝ := fun t ↦ ∫ s in a..t, V1 s
  have hV1_cont : ContinuousOn V1 (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (left_mem_Icc.2 hab.le)
  have hV1_mem : MemLp V1 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV1_cont
    refine MemLp.of_bound
      ((hV1_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      M ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦
        hM x (Ioo_subset_Icc_self hx)))
  have hV1_int : IntegrableOn V1 (Ioo a b) volume := hV1_mem.integrable one_le_two
  have hV_cont : ContinuousOn V (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hV1_int
      (left_mem_Icc.2 hab.le)
  have hV_mem : MemLp V 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
    refine MemLp.of_bound
      ((hV_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      M ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦
        hM x (Ioo_subset_Icc_self hx)))
  have hd1 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ V V1 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hV1_int
  have hd2 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ V1 f 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf_int
  obtain ⟨w, hw0, hw1, hw2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn hV_mem hV1_mem hf hd1 hd2
  have hrep0 : W1p.intervalRepresentativeL hab (Wkp.firstOrderL 1 w) =
      ⟨fun t : Icc a b ↦ V t.1, hV_cont.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.firstOrderL_apply, Wkp.value_firstOrder]
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hrep1 : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 w) =
      ⟨fun t : Icc a b ↦ V1 t.1, hV1_cont.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.value_derivW1pL]
    filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    exact ht
  refine ⟨w, fun t ↦ congrArg (fun g : C(Icc a b, ℝ) ↦ g t) hrep0,
    fun t ↦ congrArg (fun g : C(Icc a b, ℝ) ↦ g t) hrep1, ?_⟩
  apply Lp.ext
  filter_upwards [sobolevDerivL_two_two_ae a b 2 w, hw2, hf.coeFn_toLp] with t ht1 ht2 ht3
  rw [ht1, ht2, ← ht3]

/-- Given `a < b` and `h ∈ L^2(a, b)`, the triple primitive defines an element `u ∈ W^{3,2}(a, b)`
with continuous representatives for `u`, `u'`, `u''` and weak third derivative `h`. -/
theorem exists_wkp3_of_primitive {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioo a b))) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3,
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab
        (sobolevDerivW1pL a b 2 3 0 (by decide) u) t =
        ∫ x in a..t.1, ∫ s in a..x, ∫ r in a..s, h r) ∧
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab
        (sobolevDerivW1pL a b 2 3 1 (by decide) u) t =
        ∫ s in a..t.1, ∫ r in a..s, h r) ∧
      (∀ t : Icc a b, W1p.intervalRepresentativeL hab
        (sobolevDerivW1pL a b 2 3 2 (by decide) u) t =
        ∫ r in a..t.1, h r) ∧
      sobolevDerivL a b 2 3 3 le_rfl u = hh.toLp h := by
  have hh_int : IntegrableOn h (Ioo a b) volume := hh.integrable one_le_two
  let u2 : ℝ → ℝ := fun x ↦ ∫ r in a..x, h r
  have hu2_cont : ContinuousOn u2 (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hh_int
      (left_mem_Icc.2 hab.le)
  have hu2_mem : MemLp u2 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu2_cont
    refine MemLp.of_bound
      ((hu2_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
      M ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦
        hM x (Ioo_subset_Icc_self hx)))
  obtain ⟨w2, hw2_0, hw2_1, hw2_2⟩ := exists_wkp2_of_primitive hab hu2_mem
  let smulOne : ℝ →L[ℝ] IteratedGradient ℝ 2 :=
    (iteratedGradientRealEquiv 2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D : Lp (IteratedGradient ℝ 2) 2 (volume.restrict (Ioo a b)) :=
    smulOne.compLpL 2 (volume.restrict (Ioo a b)) (hh.toLp h)
  have hDae : (D : ℝ → IteratedGradient ℝ 2) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ smulOne (h x) := by
    filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2) (hh.toLp h),
      hh.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  have hweak3 : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (Wkp.iteratedGradient 1 w2) D := by
    have hd2 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u2 h 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left hh_int
    have hd2_fderiv : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u2
        (fun x ↦ innerSL ℝ (h x)) := by
      refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
      have hsmul : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u2 (v • h) v := by
        convert hd2.smul_direction v using 1
        simp [smul_eq_mul]
      refine hsmul.congr_ae_deriv ?_
      filter_upwards with x
      rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply',
        conj_trivial, mul_comm]
    let smul1 : ℝ →L[ℝ] IteratedGradient ℝ 1 :=
      (iteratedGradientRealEquiv 1).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ((hd2_fderiv.clm_comp smul1).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [sobolevDerivL_two_two_ae a b 2 w2, hu2_mem.coeFn_toLp] with x hx1 hx2
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have hlin : Wkp.iteratedGradient 1 w2 x y = y • Wkp.iteratedGradient 1 w2 x 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 1 w2 x) y (1 : ℝ)
      have hsmul1 : smul1 (u2 x) y = y * (smul1 (u2 x) 1) := by
        have h1 : smul1 (u2 x) y = y • smul1 (u2 x) 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (smul1 (u2 x)) y (1 : ℝ)
        rw [h1, smul_eq_mul]
      have h1 : smul1 (u2 x) 1 = u2 x := (iteratedGradientRealEquiv 1).apply_symm_apply (u2 x)
      rw [hlin, smul_eq_mul, ← hx1, hw2_2, hx2, hsmul1, h1]
    · filter_upwards [hDae] with x hx
      refine ContinuousLinearMap.ext fun v ↦ ?_
      refine ContinuousLinearMap.ext fun y ↦ ?_
      rw [hx, ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply',
        conj_trivial, mul_comm (h x) v]
      have hv : (smulOne (h x) v) y = v * (y * h x) := by
        have h1 : smulOne (h x) v = v • smulOne (h x) 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (smulOne (h x)) v (1 : ℝ)
        have h2 : (smulOne (h x) 1) y = y • ((smulOne (h x) 1) 1) := by
          simpa only [smul_eq_mul, mul_one] using map_smul (smulOne (h x) 1) y (1 : ℝ)
        have h11 : (smulOne (h x) 1) 1 = h x :=
          (iteratedGradientRealEquiv 2).apply_symm_apply (h x)
        rw [h1, smul_apply, h2, smul_eq_mul, smul_eq_mul, h11]
      have hsmul1 : smul1 (v * h x) y = y * (v * h x) := by
        have h1 : smul1 (v * h x) y = y • smul1 (v * h x) 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (smul1 (v * h x)) y (1 : ℝ)
        have h2 : smul1 (v * h x) 1 = v * h x :=
          (iteratedGradientRealEquiv 1).apply_symm_apply (v * h x)
        rw [h1, smul_eq_mul, h2]
      rw [hv, hsmul1]
      ring
  let u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 3 := Wkp.mk 1 w2 D hweak3
  have htr2 : truncateWkpL a b 2 (by decide : 2 ≤ 3) u = w2 := by
    rw [truncateWkpL_succ_apply a b 2 (le_refl 2), truncateWkpL_refl,
      ContinuousLinearMap.id_apply, Wkp.lowerOrder_mk]
  have htr1 : truncateWkpL a b 2 (by decide : 1 ≤ 3) u = Wkp.lowerOrder 1 w2 := by
    rw [truncateWkpL_succ_apply a b 2 (by decide : 1 ≤ 2),
      truncateWkpL_succ_apply a b 2 (le_refl 1), truncateWkpL_refl,
      ContinuousLinearMap.id_apply, Wkp.lowerOrder_mk]
  have hderiv0 : sobolevDerivW1pL a b 2 3 0 (by decide) u =
      Wkp.firstOrderL 0 (Wkp.lowerOrder 1 w2) := by
    rw [sobolevDerivW1pL_apply, htr1, iteratedDerivW1pL_zero]
  have hderiv1 : sobolevDerivW1pL a b 2 3 1 (by decide) u = Wkp.derivW1pL a b 2 w2 := by
    rw [sobolevDerivW1pL_apply, htr2]
    apply W1p.ext_value
    rw [value_iteratedDerivW1pL, Wkp.value_derivW1pL, sobolevDerivL_one_two]
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro t
    have hrep : W1p.intervalRepresentativeL hab (Wkp.firstOrderL 0 (Wkp.lowerOrder 1 w2)) =
        W1p.intervalRepresentativeL hab (Wkp.firstOrderL 1 w2) := by
      rw [W1p.intervalRepresentativeL_eq_iff, Wkp.firstOrderL_apply, Wkp.value_firstOrder,
        Wkp.value_one, ← Wkp.firstOrder_one, ← Wkp.firstOrderL_apply]
      exact W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.firstOrderL 1 w2)
    rw [hderiv0, hrep, hw2_0 t]
  · intro t
    rw [hderiv1, hw2_1 t]
  · intro t
    have hrep2 : W1p.intervalRepresentativeL hab (sobolevDerivW1pL a b 2 3 2 (by decide) u) =
        ⟨fun s : Icc a b ↦ u2 s.1, hu2_cont.domRestrict⟩ := by
      rw [W1p.intervalRepresentativeL_eq_iff, value_sobolevDerivW1pL a b 2 (by decide : 2 < 3) u]
      filter_upwards [sobolevDerivL_two_three_ae a b 2 u,
        sobolevDerivL_two_two_ae a b 2 w2, hu2_mem.coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hmem
      have hlow : Wkp.lowerOrder 2 u = w2 := Wkp.lowerOrder_mk 1 w2 D hweak3
      rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem), hx1, hlow, ← hx2, hw2_2, hx3]
      rfl
    rw [hrep2]
    rfl
  · apply Lp.ext
    filter_upwards [sobolevDerivL_three_three_ae a b 2 u, hDae, hh.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, Wkp.iteratedGradient_mk 1 w2 D hweak3, hx2]
    exact ((iteratedGradientRealEquiv 2).apply_symm_apply (h x)).trans hx3.symm

/-! ### Affine rescaling map `T : \mathring W_2^3(0, 1) \to X` (`\label{lem:reduction}`(iii)) -/

private lemma memLp_comp_half_add_one {h : ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun t ↦ h ((t + 1) / 2)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  let φ : ℝ → ℝ := fun t ↦ (t + 1) * (1 / 2 : ℝ)
  have hφ : ∀ t : ℝ, (t + 1) / 2 = φ t := fun t ↦ by simp only [φ]; ring
  have hemb : MeasurableEmbedding φ :=
    ((Homeomorph.addRight (1 : ℝ)).trans
      (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num))).measurableEmbedding
  have hmap : Measure.map φ (volume.restrict (Ioo (-1 : ℝ) 1)) =
      (ENNReal.ofReal 2) • volume.restrict (Ioo (0 : ℝ) 1) := by
    have hpre : φ ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext t
      simp only [φ, mem_preimage, mem_Ioo]
      constructor <;> intro ht <;> constructor <;> linarith
    rw [← hpre, ← Measure.restrict_map hemb.measurable measurableSet_Ioo]
    have hvol : Measure.map φ volume = (ENNReal.ofReal 2) • volume := by
      have hcomp : φ = (fun y : ℝ ↦ (1 / 2 : ℝ) * y) ∘ (fun t : ℝ ↦ t + 1) := by
        ext t; simp [φ, mul_comm]
      rw [hcomp, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
        (measurePreserving_add_right volume (1 : ℝ)).map_eq,
        Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      norm_num
    rw [hvol, Measure.restrict_smul]
  have hh_map : MemLp h 2 (Measure.map φ (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [hmap]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  have hres : MemLp (fun t ↦ h (φ t)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hemb.memLp_map_measure_iff.1 hh_map
  simpa only [hφ] using hres

/-- Construction of `(Tu)(t) = u'((t + 1) / 2)` in `W^{2,2}(-1, 1)` for `u ∈ W^{3,2}(0, 1)`. -/
private theorem exists_rescaleToWkp2 (u : Wkp volume unitIoo 2 3) :
    ∃ V : Wkp volume symmIoo 2 2,
      (∀ t : Icc (-1 : ℝ) 1, W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 V) t =
        W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u)
          ⟨(t.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
            by linarith [(mem_Icc.1 t.2).2]⟩⟩) ∧
      (∀ t : Icc (-1 : ℝ) 1, W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.derivW1pL (-1) 1 2 V) t =
        (1 / 2 : ℝ) * W1p.intervalRepresentativeL zero_lt_one
          (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)
          ⟨(t.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
            by linarith [(mem_Icc.1 t.2).2]⟩⟩) ∧
      (sobolevDerivL (-1) 1 2 2 2 le_rfl V : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ (1 / 4 : ℝ) * (sobolevDerivL 0 1 2 3 3 le_rfl u : ℝ → ℝ) ((t + 1) / 2) := by
  let v0 : C(Icc (0 : ℝ) 1, ℝ) :=
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u)
  let v1 : C(Icc (0 : ℝ) 1, ℝ) :=
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)
  let V0 : ℝ → ℝ := fun t ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2))
  let V1 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * v1 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2))
  let h3 : ℝ → ℝ := sobolevDerivL 0 1 2 3 3 le_rfl u
  let V2 : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * h3 ((t + 1) / 2)
  have hV0_cont : Continuous V0 :=
    v0.continuous.comp (continuous_projIcc.comp ((continuous_id.add continuous_const).div_const 2))
  have hV1_cont : Continuous V1 :=
    continuous_const.mul
      (v1.continuous.comp
        (continuous_projIcc.comp ((continuous_id.add continuous_const).div_const 2)))
  have hV0_mem : MemLp V0 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    MemLp.of_bound hV0_cont.aestronglyMeasurable ‖v0‖ (ae_of_all _ fun _ ↦ v0.norm_coe_le_norm _)
  have hV1_mem : MemLp V1 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    MemLp.of_bound hV1_cont.aestronglyMeasurable ((1 / 2 : ℝ) * ‖v1‖)
      (ae_of_all _ fun t ↦ by
        simp only [V1, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (v1.norm_coe_le_norm _) (by norm_num))
  have hV2_mem : MemLp V2 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (memLp_comp_half_add_one (Lp.memLp _)).const_mul (1 / 4 : ℝ)
  have hV2_int : IntegrableOn V2 (Ioo (-1 : ℝ) 1) volume := hV2_mem.integrable one_le_two
  let w1 : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1 :=
    (sobolevDerivW1pL 0 1 2 3 1 (by decide) u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 1)
  let smul1 : ℝ →L[ℝ] IteratedGradient ℝ 1 :=
    (iteratedGradientRealEquiv 1).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let g2 : Lp (IteratedGradient ℝ 1) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    smul1.compLpL 2 (volume.restrict (Ioo (0 : ℝ) 1))
      (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u))
  have hw12_weak : HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (Wkp.iteratedGradient 0 w1) g2 := by
    have h0 : Wkp.iteratedGradient 0 w1 =
        W1p.value (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) := by
      rw [Wkp.iteratedGradient_zero]
      change W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u) =
        W1p.value (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)
      rw [sobolevDerivW1pL_apply 0 1 2 3 1 (by decide) u,
        gradient_iteratedDerivW1pL_succ 0 1 2 0 _,
        value_sobolevDerivW1pL 0 1 2 (by decide : 2 < 3) u]
      have htr : truncateWkpL 0 1 2 (by decide : 2 ≤ 3) u = Wkp.lowerOrder 2 u := by
        rw [truncateWkpL_succ_apply 0 1 2 (le_refl 2), truncateWkpL_refl,
          ContinuousLinearMap.id_apply]
      rw [htr]
      apply Lp.ext
      filter_upwards [sobolevDerivL_two_two_ae 0 1 2 (Wkp.lowerOrder 2 u),
        sobolevDerivL_two_three_ae 0 1 2 u] with x hx1 hx2
      rw [hx1, ← hx2]
    rw [h0]
    refine (W1p.hasWeakFDerivOn (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)).congr_ae_deriv ?_
    filter_upwards [smul1.coeFn_compLpL (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := 2)
      (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u))] with x hx
    rw [hx]
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [innerSL_apply_apply, RCLike.inner_apply', conj_trivial]
    have hsmul1 : smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x) y =
        y * (smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x) 1) := by
      have h1 : smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x) y =
          y • smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x) 1 := by
        simpa only [smul_eq_mul, mul_one] using
          map_smul (smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x))
            y (1 : ℝ)
      rw [h1, smul_eq_mul]
    have h1 : smul1 ((W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x) 1 =
        (W1p.gradient (sobolevDerivW1pL 0 1 2 3 2 (by decide) u) : ℝ → ℝ) x :=
      (iteratedGradientRealEquiv 1).apply_symm_apply _
    rw [hsmul1, h1, mul_comm]
  let w12 : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2 :=
    Wkp.mk 0 w1 g2 hw12_weak
  have hw12_low : Wkp.lowerOrder 1 w12 = sobolevDerivW1pL 0 1 2 3 1 (by decide) u :=
    Wkp.lowerOrder_mk _ _ _ _
  have hw12_deriv : Wkp.derivW1pL 0 1 2 w12 = sobolevDerivW1pL 0 1 2 3 2 (by decide) u := by
    apply W1p.ext_value
    rw [Wkp.value_derivW1pL, hw12_low]
    change W1p.gradient (sobolevDerivW1pL 0 1 2 3 1 (by decide) u) =
      W1p.value (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)
    rw [sobolevDerivW1pL_apply 0 1 2 3 1 (by decide) u,
      gradient_iteratedDerivW1pL_succ 0 1 2 0 _,
      value_sobolevDerivW1pL 0 1 2 (by decide : 2 < 3) u]
    have htr : truncateWkpL 0 1 2 (by decide : 2 ≤ 3) u = Wkp.lowerOrder 2 u := by
      rw [truncateWkpL_succ_apply 0 1 2 (le_refl 2), truncateWkpL_refl,
        ContinuousLinearMap.id_apply]
    rw [htr]
    apply Lp.ext
    filter_upwards [sobolevDerivL_two_two_ae 0 1 2 (Wkp.lowerOrder 2 u),
      sobolevDerivL_two_three_ae 0 1 2 u] with x hx1 hx2
    rw [hx1, ← hx2]
  have hrep12 : Wkp.derivIntervalRepresentativeL zero_lt_one w12 = v1 := by
    rw [Wkp.derivIntervalRepresentativeL_def, hw12_deriv]
  have hd1 : HasWeakLineDerivOn volume symmIoo V0 V1 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hV0_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hV1_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_
    have hx : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 ht).1], by linarith [(mem_Ioo.1 ht).2]⟩
    have hderiv_rep : HasDerivAt (fun s ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one s))
        (v1 ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩) ((t + 1) / 2) := by
      have hd := Wkp.hasDerivAt_intervalRepresentativeL (a := 0) (b := 1) (p := 2) zero_lt_one
        w12 hx
      rw [hw12_low, hrep12] at hd
      exact hd
    have haff : HasDerivAt (fun s : ℝ ↦ (s + 1) / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).div_const (2 : ℝ)
    have hcomp := hderiv_rep.comp t haff
    change HasDerivAt (fun s : ℝ ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one ((s + 1) / 2)))
      (v1 ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩ * (1 / 2)) t at hcomp
    have hV1t : V1 t = v1 ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩ * (1 / 2) := by
      dsimp only [V1]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx), mul_comm]
    rw [← hV1t] at hcomp
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hcomp.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd2 : HasWeakLineDerivOn volume symmIoo V1 V2 1 := by
    have hconst : HasWeakLineDerivOn volume symmIoo
        (fun t ↦ V1 (-1) + ∫ s in (-1 : ℝ)..t, V2 s) V2 1 := by
      have hadd :=
        (hasWeakLineDerivOn_const (μ := volume) (Ω := symmIoo) (v := (1 : ℝ)) (V1 (-1))).add
          (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hV2_int)
      convert hadd using 1
      ext t
      simp
    refine hconst.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hx : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
      mem_Ioo.2 ⟨by linarith [(mem_Ioo.1 ht).1], by linarith [(mem_Ioo.1 ht).2]⟩
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (Wkp.derivW1pL 0 1 2 w12)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩
    have hgrad_eq : W1p.gradient (Wkp.derivW1pL 0 1 2 w12) =
        sobolevDerivL 0 1 2 3 3 le_rfl u := by
      rw [hw12_deriv, sobolevDerivW1pL_apply 0 1 2 3 2 (by decide) u, truncateWkpL_refl,
        ContinuousLinearMap.id_apply, gradient_iteratedDerivW1pL_succ 0 1 2 1 u]
    have hint_eq : ∫ r in (0 : ℝ)..((t + 1) / 2), h3 r =
        v1 ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩ - v1 ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
      dsimp only [h3]
      rw [← hrep12, Wkp.derivIntervalRepresentativeL_def, ← hftc, hgrad_eq]
    have hcov : ∫ s in (-1 : ℝ)..t, V2 s = (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..((t + 1) / 2), h3 r := by
      have hlin : ∀ s : ℝ, V2 s = (1 / 4 : ℝ) * h3 ((1 / 2 : ℝ) * s + (1 / 2 : ℝ)) := fun s ↦ by
        dsimp only [V2]; ring_nf
      simp_rw [hlin]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add (fun r ↦ h3 r)
          (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)]
      have hpt : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) = (t + 1) / 2 := by ring
      have hpt0 : (1 / 2 : ℝ) * (-1 : ℝ) + (1 / 2 : ℝ) = 0 := by norm_num
      rw [hpt, hpt0, smul_eq_mul]
      ring
    have hV1m1 : V1 (-1) = (1 / 2 : ℝ) * v1 ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
      simp only [V1]
      norm_num
    have hV1t : V1 t = (1 / 2 : ℝ) * v1 ⟨(t + 1) / 2, Ioo_subset_Icc_self hx⟩ := by
      simp only [V1, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
    rw [hV1m1, hcov, hint_eq, hV1t]
    ring
  obtain ⟨V, hV0, hV1, hV2⟩ := Wkp.exists_two_of_hasWeakLineDerivOn hV0_mem hV1_mem hV2_mem hd1 hd2
  have hrepV0 : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V) =
      ⟨fun t : Icc (-1 : ℝ) 1 ↦ V0 t.1, hV0_cont.continuousOn.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.firstOrderL_apply, Wkp.value_firstOrder]
    filter_upwards [hV0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem)]
    exact ht
  have hrepV1 : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 V) =
      ⟨fun t : Icc (-1 : ℝ) 1 ↦ V1 t.1, hV1_cont.continuousOn.domRestrict⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff, Wkp.value_derivW1pL]
    filter_upwards [hV1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem)]
    exact ht
  refine ⟨V, ?_, ?_, ?_⟩
  · intro t
    have h := congrArg (fun g : C(Icc (-1 : ℝ) 1, ℝ) ↦ g t) hrepV0
    change W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrderL 1 V) t =
      v0 (projIcc (0 : ℝ) 1 zero_le_one ((t.1 + 1) / 2)) at h
    rw [h, projIcc_of_mem zero_le_one (mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
      by linarith [(mem_Icc.1 t.2).2]⟩)]
  · intro t
    have h := congrArg (fun g : C(Icc (-1 : ℝ) 1, ℝ) ↦ g t) hrepV1
    change W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.derivW1pL (-1) 1 2 V) t =
      (1 / 2 : ℝ) * v1 (projIcc (0 : ℝ) 1 zero_le_one ((t.1 + 1) / 2)) at h
    rw [h, projIcc_of_mem zero_le_one (mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
      by linarith [(mem_Icc.1 t.2).2]⟩)]
  · filter_upwards [sobolevDerivL_two_two_ae (-1) 1 2 V, hV2] with t ht1 ht2
    rw [ht1, ht2]

private def rescaleWkp2 (u : Wkp volume unitIoo 2 3) : Wkp volume symmIoo 2 2 :=
  Classical.choose (exists_rescaleToWkp2 u)

private lemma rescaleWkp2_rep (u : Wkp volume unitIoo 2 3) (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 (rescaleWkp2 u)) t =
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u)
      ⟨(t.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
        by linarith [(mem_Icc.1 t.2).2]⟩⟩ :=
  (Classical.choose_spec (exists_rescaleToWkp2 u)).1 t

private lemma rescaleWkp2_derivRep (u : Wkp volume unitIoo 2 3) (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.derivW1pL (-1) 1 2 (rescaleWkp2 u)) t =
    (1 / 2 : ℝ) * W1p.intervalRepresentativeL zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 2 (by decide) u)
      ⟨(t.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
        by linarith [(mem_Icc.1 t.2).2]⟩⟩ :=
  (Classical.choose_spec (exists_rescaleToWkp2 u)).2.1 t

private lemma rescaleWkp2_deriv2_ae (u : Wkp volume unitIoo 2 3) :
    (sobolevDerivL (-1) 1 2 2 2 le_rfl (rescaleWkp2 u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t ↦ (1 / 4 : ℝ) * (sobolevDerivL 0 1 2 3 3 le_rfl u : ℝ → ℝ) ((t + 1) / 2) :=
  (Classical.choose_spec (exists_rescaleToWkp2 u)).2.2

private lemma rescaleWkp2_mem_spaceX (u : zeroBoundarySobolev01 3 2) :
    rescaleWkp2 u.1 ∈ spaceX := by
  have hu0 : W1p.intervalTraceL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) = (0, 0) :=
    u.2 0 (by decide)
  have hu1 : W1p.intervalTraceL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) = (0, 0) :=
    u.2 1 (by decide)
  have hu2 : W1p.intervalTraceL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1) = (0, 0) :=
    u.2 2 (by decide)
  rw [W1p.intervalTraceL_apply] at hu0 hu1 hu2
  have h0_0 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst hu0
  have h0_1 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.snd hu0
  have h1_0 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst hu1
  have h1_1 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.snd hu1
  have h2_0 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.fst hu2
  have h2_1 : W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 2 (by decide) u.1)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := congrArg Prod.snd hu2
  refine ⟨?_, ?_, ?_⟩
  · rw [W1p.intervalTraceL_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [rescaleWkp2_rep]
      have hpt : (⟨((-1 : ℝ) + 1) / 2, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (0 : ℝ) 1) =
          ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext (by norm_num)
      rw [hpt, h1_0]
    · dsimp only
      rw [rescaleWkp2_rep]
      have hpt : (⟨((1 : ℝ) + 1) / 2, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (0 : ℝ) 1) =
          ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext (by norm_num)
      rw [hpt, h1_1]
  · rw [W1p.intervalTraceL_apply]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [rescaleWkp2_derivRep]
      have hpt : (⟨((-1 : ℝ) + 1) / 2, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (0 : ℝ) 1) =
          ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext (by norm_num)
      rw [hpt, h2_0, mul_zero]
    · dsimp only
      rw [rescaleWkp2_derivRep]
      have hpt : (⟨((1 : ℝ) + 1) / 2, mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩ : Icc (0 : ℝ) 1) =
          ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext (by norm_num)
      rw [hpt, h2_1, mul_zero]
  · let v0 : C(Icc (0 : ℝ) 1, ℝ) :=
      W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
    have hae : (Wkp.value 2 (rescaleWkp2 u.1) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun t ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2)) := by
      rw [← Wkp.value_firstOrder 1 (rescaleWkp2 u.1), ← Wkp.firstOrderL_apply]
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 u.1)), ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
        rescaleWkp2_rep u.1 ⟨t, Ioo_subset_Icc_self hmem⟩,
        projIcc_of_mem zero_le_one (mem_Icc.2 ⟨by linarith [(mem_Ioo.1 hmem).1],
          by linarith [(mem_Ioo.1 hmem).2]⟩)]
    rw [integral_congr_ae hae, ← MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hlin : ∀ t : ℝ, v0 (projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 2)) =
        v0 (projIcc (0 : ℝ) 1 zero_le_one ((1 / 2 : ℝ) * t + (1 / 2 : ℝ))) := fun t ↦ by ring_nf
    simp_rw [hlin]
    rw [intervalIntegral.integral_comp_mul_add
      (fun x ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one x)) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)]
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
      (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
    have hgrad : (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ v0 (projIcc (0 : ℝ) 1 zero_le_one x) := by
      have hg_eq : W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) =
          W1p.value (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) := by
        rw [value_sobolevDerivW1pL 0 1 2 (by decide : 1 < 3) u.1, sobolevDerivL_one_three,
          sobolevDerivW1pL_apply, iteratedDerivW1pL_zero,
          truncateWkpL_succ_apply 0 1 2 (by decide : 1 ≤ 2),
          truncateWkpL_succ_apply 0 1 2 (le_refl 1), truncateWkpL_refl,
          ContinuousLinearMap.id_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_zero]
      rw [hg_eq]
      exact W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
    have hint01 : ∫ x in (0 : ℝ)..1, v0 (projIcc (0 : ℝ) 1 zero_le_one x) = 0 := by
      have hcongr : ∫ x in (0 : ℝ)..1, v0 (projIcc (0 : ℝ) 1 zero_le_one x) =
          ∫ x in (0 : ℝ)..1,
            (W1p.gradient (sobolevDerivW1pL 0 1 2 3 0 (by decide) u.1) : ℝ → ℝ) x := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae' := (ae_restrict_iff' measurableSet_Ioo).1 hgrad
        have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.2 (by simp)
        filter_upwards [hae', hne1] with x hx hxne hxI
        rw [uIoc_of_le zero_le_one] at hxI
        exact (hx (mem_Ioo.2 ⟨hxI.1, lt_of_le_of_ne hxI.2 hxne⟩)).symm
      rw [hcongr, hftc, h0_1, h0_0, sub_self]
    norm_num [hint01]

/-- The affine rescaling operator `T : \mathring W_2^3(0, 1) →ₗ[ℝ] X`, `(Tu)(t) = u'((t + 1) / 2)`
(`\label{lem:reduction}`(iii)). -/
def rescaleOpT : zeroBoundarySobolev01 3 2 →ₗ[ℝ] spaceX where
  toFun u := ⟨rescaleWkp2 u.1, rescaleWkp2_mem_spaceX u⟩
  map_add' u w := by
    apply Subtype.ext
    apply Wkp.ext 2
    change Wkp.value 2 (rescaleWkp2 (u + w).1) =
      Wkp.value 2 (rescaleWkp2 u.1 + rescaleWkp2 w.1)
    rw [Wkp.value_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Wkp.value 2 (rescaleWkp2 u.1)) (Wkp.value 2 (rescaleWkp2 w.1)),
      W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 (u + w).1)),
      W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 u.1)),
      W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 w.1)),
      ae_restrict_mem measurableSet_Ioo] with t hadd ht1 ht2 ht3 hmem
    rw [hadd, Pi.add_apply, ← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply,
      ← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply,
      ← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply, ht1, ht2, ht3,
      projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
      rescaleWkp2_rep (u + w).1 ⟨t, Ioo_subset_Icc_self hmem⟩,
      rescaleWkp2_rep u.1 ⟨t, Ioo_subset_Icc_self hmem⟩,
      rescaleWkp2_rep w.1 ⟨t, Ioo_subset_Icc_self hmem⟩]
    change W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) (u.1 + w.1)) _ =
      W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) _ +
      W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) w.1) _
    rw [map_add, map_add, ContinuousMap.add_apply]
  map_smul' c u := by
    apply Subtype.ext
    apply Wkp.ext 2
    change Wkp.value 2 (rescaleWkp2 (c • u).1) = Wkp.value 2 (c • rescaleWkp2 u.1)
    rw [Wkp.value_smul]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (Wkp.value 2 (rescaleWkp2 u.1)),
      W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 (c • u).1)),
      W1p.value_ae_eq_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
        (Wkp.firstOrderL 1 (rescaleWkp2 u.1)),
      ae_restrict_mem measurableSet_Ioo] with t hsmul ht1 ht2 hmem
    rw [hsmul, Pi.smul_apply, ← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply,
      ← Wkp.value_firstOrder 1, ← Wkp.firstOrderL_apply, ht1, ht2,
      projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem),
      rescaleWkp2_rep (c • u).1 ⟨t, Ioo_subset_Icc_self hmem⟩,
      rescaleWkp2_rep u.1 ⟨t, Ioo_subset_Icc_self hmem⟩]
    change W1p.intervalRepresentativeL zero_lt_one
        (sobolevDerivW1pL 0 1 2 3 1 (by decide) (c • u.1)) _ =
      c • W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1) _
    rw [map_smul, map_smul, ContinuousMap.smul_apply]

/-- Pointwise evaluation of the continuous representative of `rescaleOpT u` on `[-1, 1]`. -/
theorem intervalRepresentativeL_rescaleOpT (u : zeroBoundarySobolev01 3 2) (t : Icc (-1 : ℝ) 1) :
    W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
      (Wkp.firstOrderL 1 (rescaleOpT u).1) t =
    W1p.intervalRepresentativeL zero_lt_one (sobolevDerivW1pL 0 1 2 3 1 (by decide) u.1)
      ⟨(t.1 + 1) / 2, mem_Icc.2 ⟨by linarith [(mem_Icc.1 t.2).1],
        by linarith [(mem_Icc.1 t.2).2]⟩⟩ :=
  rescaleWkp2_rep u.1 t

/-- Almost everywhere on `(-1, 1)`, `(Tu)''(t) = (1 / 4) * u'''((t + 1) / 2)`. -/
theorem operatorD2_rescaleOpT_ae (u : zeroBoundarySobolev01 3 2) :
    (operatorD2 (rescaleOpT u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun t ↦ (1 / 4 : ℝ) * (sobolevDerivL 0 1 2 3 3 le_rfl u.1 : ℝ → ℝ) ((t + 1) / 2) := by
  change (sobolevDerivL (-1) 1 2 2 2 le_rfl (rescaleWkp2 u.1) : ℝ → ℝ) =ᵐ[
    volume.restrict (Ioo (-1 : ℝ) 1)] _
  exact rescaleWkp2_deriv2_ae u.1

end Papers.arxiv_2609_34516

end
