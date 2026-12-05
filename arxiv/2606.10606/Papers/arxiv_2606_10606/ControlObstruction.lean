module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2606_10606.ConstantControls
public import Papers.arxiv_2606_10606.FrenetSystem

import PaperLib.Geometry.Sphere.Cap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spherical Fenchel Obstruction and Strong Control Obstruction

Formalization of the spherical Fenchel obstruction and the strong control obstruction against
fixed-normal-frame approximations of multiply traversed plane curves in dimensions `n ≥ 4`.

## Main declarations

* `Papers.arxiv_2606_10606.SphericalPoint`, `Papers.arxiv_2606_10606.sphericalLength`,
  `Papers.arxiv_2606_10606.spherical_fenchel_obstruction`,
  `Papers.arxiv_2606_10606.toReal_spherical_fenchel_obstruction`,
  `Papers.arxiv_2606_10606.sphericalLength_le_of_hasDerivAt`: intrinsic spherical metric space,
  rectifiable spherical arc length, and the spherical Fenchel obstruction `L(v) ≥ 2 * π`.
* `Papers.arxiv_2606_10606.strong_control_obstruction`,
  `Papers.arxiv_2606_10606.strong_control_obstruction_L1`,
  `Papers.arxiv_2606_10606.not_tendsto_last_two_controls_L1`,
  `Papers.arxiv_2606_10606.not_tendsto_last_two_controls_eLpNorm`,
  `Papers.arxiv_2606_10606.isClosedFrenetTrajectory_const_two_three_two`: lower bound
  `∫₀ᵀ √(u_{n-2}(t)² + u_{n-1}(t)²) dt ≥ 2 * π` for closed positive Frenet frames in `ℝⁿ`
  (`n ≥ 4`), `L¹` non-approximability of fixed normally framed plane curves, and a concrete
  four-dimensional closed trajectory witness.

## Source correspondence

* `NumberOfTurnsFF_Checked.tex`:
  - Section 1, `\label{thm:control-obstruction-intro}` and Section 3,
    `\label{thm:strong-control-obstruction}`:
    `strong_control_obstruction`, `strong_control_obstruction_L1`,
    `not_tendsto_last_two_controls_L1`, `not_tendsto_last_two_controls_eLpNorm`.
  - Section 3, `\label{lem:spherical-obstruction}`:
    `SphericalPoint`, `sphericalLength`, `spherical_fenchel_obstruction`,
    `toReal_spherical_fenchel_obstruction`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2606_10606

/-! ### 1. Spherical Fenchel Obstruction -/

section SphericalObstruction

/-- A point on the unit sphere `Metric.sphere (0 : E) 1` equipped with the intrinsic geodesic
(arc-length) distance `Metric.sphericalDist 1`. -/
@[ext]
structure SphericalPoint (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Underlying point on the unit sphere `Metric.sphere (0 : E) 1`. -/
  toSphere : Metric.sphere (0 : E) 1

noncomputable instance instMetricSpaceSphericalPoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : MetricSpace (SphericalPoint E) where
  dist p q := Metric.sphericalDist 1 p.toSphere q.toSphere
  dist_self p := Metric.sphericalDist_self zero_le_one p.toSphere
  dist_comm p q := Metric.sphericalDist_comm 1 p.toSphere q.toSphere
  dist_triangle p q r := Metric.sphericalDist_triangle zero_le_one p.toSphere q.toSphere r.toSphere
  eq_of_dist_eq_zero h := SphericalPoint.ext
    ((Metric.sphericalDist_eq_zero_iff zero_lt_one _ _).1 h)

private lemma continuousOn_sphericalPoint_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ℝ → Metric.sphere (0 : E) 1} {s : Set ℝ}
    (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ SphericalPoint.mk (v t)) s := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let g : ℝ → ℝ := fun t ↦ Real.arccos ⟪(v t : E), (v t₀ : E)⟫
  have hg_cont : ContinuousWithinAt g s t₀ :=
    Real.continuous_arccos.continuousAt.comp_continuousWithinAt
      ((continuousAt_subtype_val.comp_continuousWithinAt (hv t₀ ht₀)).inner
        continuousWithinAt_const)
  have hg0 : g t₀ = 0 := by
    simp only [g, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (v t₀), one_pow,
      Real.arccos_one]
  have hmem : {t | g t < ε} ∈ 𝓝[s] t₀ := hg_cont (Iio_mem_nhds (hg0 ▸ hε))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  change Metric.sphericalDist 1 (v t) (v t₀) < ε
  rw [Metric.sphericalDist_apply, one_mul, InnerProductGeometry.angle,
    norm_eq_of_mem_sphere (v t), norm_eq_of_mem_sphere (v t₀), mul_one, div_one]
  exact hδ ⟨hdist, ht⟩

/-- Intrinsic spherical arc length of a curve `v : ℝ → Metric.sphere (0 : E) 1` over `[a, b]`,
defined as the total variation `eVariationOn` in the intrinsic geodesic metric. -/
noncomputable def sphericalLength {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ → Metric.sphere (0 : E) 1) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc a b)

/-- Definitional unfolding of `sphericalLength`. -/
theorem sphericalLength_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ → Metric.sphere (0 : E) 1) (a b : ℝ) :
    sphericalLength v a b = eVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc a b) :=
  rfl

/-- **Spherical Fenchel obstruction**: if `v : ℝ → Metric.sphere (0 : E) 1` is a closed
continuous rectifiable curve on `[0, T]` (`0 < T`, `v T = v 0`) and `a : ℝ → ℝ` is integrable and
strictly positive on `[0, T]` with `∫₀ᵀ a(t) v(t) dt = 0`, then the spherical length of `v` is at
least `2 * π`. -/
theorem spherical_fenchel_obstruction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {v : ℝ → Metric.sphere (0 : E) 1} (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv_closed : v T = v 0)
    (hv_bv : BoundedVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc 0 T))
    {a : ℝ → ℝ} (ha_int : IntervalIntegrable a MeasureTheory.volume 0 T)
    (ha_pos : ∀ t ∈ Set.Icc 0 T, 0 < a t)
    (hint : (∫ t in (0 : ℝ)..T, a t • (v t : E)) = 0) :
    ENNReal.ofReal (2 * Real.pi) ≤ sphericalLength v 0 T := by
  by_contra! hlt
  let γ : ℝ → SphericalPoint E := fun t ↦ SphericalPoint.mk (v t)
  change eVariationOn γ (Set.Icc 0 T) < ENNReal.ofReal (2 * Real.pi) at hlt
  set L : ℝ := (eVariationOn γ (Set.Icc 0 T)).toReal
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  have hL_lt : L < 2 * Real.pi := by
    rw [← ENNReal.ofReal_toReal hv_bv] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff Real.two_pi_pos).1 hlt
  let s : ℝ → ℝ := variationOnFromTo γ (Set.Icc 0 T) 0
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.2 hT.le
  have hT_mem : T ∈ Set.Icc 0 T := right_mem_Icc.2 hT.le
  have hs0 : s 0 = 0 := variationOnFromTo.self γ (Set.Icc 0 T) 0
  have hsT : s T = L := by
    simp only [s, L, variationOnFromTo.eq_of_le γ (Set.Icc 0 T) hT.le, inter_self]
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := fun t ht ↦
    (hv_bv.continuousWithinAt_variationOnFromTo_iff h0_mem ht).2
      (continuousOn_sphericalPoint_of_continuousOn hv_cont t ht)
  have hmid_mem : L / 2 ∈ Set.Icc (s 0) (s T) := by
    rw [hs0, hsT]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hT.le hs_cont hmid_mem
  have hdist_le : ∀ {x y : ℝ}, x ∈ Set.Icc 0 T → y ∈ Set.Icc 0 T → x ≤ y →
      dist (γ x) (γ y) ≤ s y - s x := by
    intro x y hx hy hxy
    have hsub : Set.Icc x y ⊆ Set.Icc 0 T := Icc_subset_Icc hx.1 hy.2
    have hfin : eVariationOn γ (Set.Icc x y) ≠ ⊤ :=
      ((eVariationOn.mono γ hsub).trans_lt (lt_top_iff_ne_top.2 hv_bv)).ne
    have hed : edist (γ x) (γ y) ≤ eVariationOn γ (Set.Icc x y) :=
      eVariationOn.edist_le γ (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
    rw [edist_dist, ← ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hed
    have hvar : (eVariationOn γ (Set.Icc x y)).toReal = s y - s x := by
      rw [← inter_eq_right.2 hsub, ← variationOnFromTo.eq_of_le γ (Set.Icc 0 T) hxy]
      exact (variationOnFromTo.sub_right hv_bv.locallyBoundedVariationOn h0_mem hy hx).symm
    exact hed.trans_eq hvar
  let p : SphericalPoint E := γ 0
  let q : SphericalPoint E := γ t₀
  have hpq_sum : ∀ t ∈ Set.Icc 0 T, dist p (γ t) + dist q (γ t) < Real.pi := by
    intro t ht
    rcases le_total t t₀ with htt₀ | ht₀t
    · have h1 : dist p (γ t) ≤ s t - s 0 := hdist_le h0_mem ht ht.1
      have h2 : dist q (γ t) ≤ s t₀ - s t := by
        rw [dist_comm]
        exact hdist_le ht ht₀_mem htt₀
      linarith [hs0, ht₀_eq, hL_lt]
    · have h1 : dist q (γ t) ≤ s t - s t₀ := hdist_le ht₀_mem ht ht₀t
      have h2 : dist p (γ t) ≤ s T - s t := by
        have hpT : p = γ T := SphericalPoint.ext hv_closed.symm
        rw [hpT, dist_comm]
        exact hdist_le ht hT_mem ht.2
      linarith [hsT, ht₀_eq, hL_lt]
  let w : E := (p.toSphere : E) + (q.toSphere : E)
  have hinner_pos : ∀ t ∈ Set.Icc 0 T, 0 < ⟪(v t : E), w⟫ := by
    intro t ht
    set α : ℝ := dist p (γ t)
    set β : ℝ := dist q (γ t)
    have hα0 : 0 ≤ α := dist_nonneg
    have hβ0 : 0 ≤ β := dist_nonneg
    have hsum : α + β < Real.pi := hpq_sum t ht
    have hcos_lt : Real.cos (Real.pi - α) < Real.cos β :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    rw [Real.cos_pi_sub] at hcos_lt
    have hp_in : ⟪(v t : E), (p.toSphere : E)⟫ = Real.cos α := by
      have ha : α = InnerProductGeometry.angle (v t : E) (p.toSphere : E) := by
        change Metric.sphericalDist 1 p.toSphere (v t) = _
        rw [Metric.sphericalDist_one, InnerProductGeometry.angle_comm]
      rw [ha, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere (v t)) (norm_eq_of_mem_sphere p.toSphere)]
    have hq_in : ⟪(v t : E), (q.toSphere : E)⟫ = Real.cos β := by
      have hb : β = InnerProductGeometry.angle (v t : E) (q.toSphere : E) := by
        change Metric.sphericalDist 1 q.toSphere (v t) = _
        rw [Metric.sphericalDist_one, InnerProductGeometry.angle_comm]
      rw [hb, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere (v t)) (norm_eq_of_mem_sphere q.toSphere)]
    rw [inner_add_right, hp_in, hq_in]
    linarith
  have hv_meas : AEStronglyMeasurable (fun t ↦ (v t : E)) (volume.restrict (Set.Ioc 0 T)) :=
    ((continuous_subtype_val.comp_continuousOn hv_cont).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hsmul_int : IntervalIntegrable (fun t ↦ a t • (v t : E)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine (ha_int.1.norm).mono' (ha_int.1.aestronglyMeasurable.smul hv_meas)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, norm_eq_of_mem_sphere (v t), mul_one]
  let Lw : E →L[ℝ] ℝ := innerSL ℝ w
  have hint_zero : (∫ t in (0 : ℝ)..T, a t * ⟪(v t : E), w⟫) = 0 := by
    have hcomm := Lw.intervalIntegral_comp_comm hsmul_int
    have hsimp : (fun t ↦ Lw (a t • (v t : E))) = fun t ↦ a t * ⟪(v t : E), w⟫ := by
      ext t
      simp only [Lw, map_smul, smul_eq_mul, innerSL_apply_apply, real_inner_comm w (v t : E)]
    rw [hsimp, hint, map_zero] at hcomm
    exact hcomm
  have hint_pos : 0 < ∫ t in (0 : ℝ)..T, a t * ⟪(v t : E), w⟫ := by
    have hpos_ioc : ∀ t ∈ Set.Ioc 0 T, 0 < a t * ⟪(v t : E), w⟫ := fun t ht ↦
      mul_pos (ha_pos t (Ioc_subset_Icc_self ht)) (hinner_pos t (Ioc_subset_Icc_self ht))
    have hle : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc 0 T)]
        fun t ↦ a t * ⟪(v t : E), w⟫ :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hpos_ioc t ht).le
    have hlt_meas : volume.restrict (Set.Ioc 0 T)
        {t | (0 : ℝ) < a t * ⟪(v t : E), w⟫} ≠ 0 := by
      have hsub : Set.Ioc 0 T ⊆ {t | (0 : ℝ) < a t * ⟪(v t : E), w⟫} := fun t ht ↦ hpos_ioc t ht
      rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_right.2 hsub]
      simp [hT]
    have hcomp_int : IntervalIntegrable (fun t ↦ a t * ⟪(v t : E), w⟫) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have h1 := Lw.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
        hsmul_int)
      refine h1.congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Lw, map_smul, smul_eq_mul, innerSL_apply_apply, real_inner_comm w (v t : E)]
    simpa using intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      hT.le IntervalIntegrable.zero hcomp_int hle hlt_meas
  linarith

/-- Real-valued version of `spherical_fenchel_obstruction`:
`(sphericalLength v 0 T).toReal ≥ 2 * π`. -/
theorem toReal_spherical_fenchel_obstruction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T)
    {v : ℝ → Metric.sphere (0 : E) 1} (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hv_closed : v T = v 0)
    (hv_bv : BoundedVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc 0 T))
    {a : ℝ → ℝ} (ha_int : IntervalIntegrable a MeasureTheory.volume 0 T)
    (ha_pos : ∀ t ∈ Set.Icc 0 T, 0 < a t)
    (hint : (∫ t in (0 : ℝ)..T, a t • (v t : E)) = 0) :
    2 * Real.pi ≤ (sphericalLength v 0 T).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hv_bv).1
    (spherical_fenchel_obstruction hT hv_cont hv_closed hv_bv ha_int ha_pos hint)

private lemma local_sphericalDist_le_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x y : Metric.sphere (0 : E) 1, ‖(x : E) - (y : E)‖ ≤ r →
      Metric.sphericalDist 1 x y ≤ (1 + ε) * ‖(x : E) - (y : E)‖ := by
  have hpos : 0 < 1 - 1 / (1 + ε) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.1 Real.continuous_cos.continuousAt
    (1 - 1 / (1 + ε)) hpos
  set δ : ℝ := min (δ₀ / 2) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos Real.pi_pos)
  have hδ_pi : δ ≤ Real.pi / 2 := min_le_right _ _
  have hsin_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_pi.trans_lt (by linarith [Real.pi_pos]))
  refine ⟨2 * Real.sin δ, mul_pos zero_lt_two hsin_pos, fun x y hxy ↦ ?_⟩
  set u : ℝ := Metric.sphericalDist 1 x y / 2
  have hu0 : 0 ≤ u := div_nonneg (Metric.sphericalDist_nonneg zero_le_one x y) zero_le_two
  have hupi : u ≤ Real.pi / 2 := by
    have hle := Metric.sphericalDist_le_mul_pi zero_le_one x y
    rw [one_mul] at hle
    exact div_le_div_of_nonneg_right hle zero_le_two
  have hchord : ‖(x : E) - (y : E)‖ = 2 * Real.sin u := by
    have hsq1 : ‖(x : E) - (y : E)‖ ^ 2 = 2 * (1 - ⟪(x : E), (y : E)⟫) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using Metric.dist_sq_unitSphere_eq x y
    have hin : ⟪(x : E), (y : E)⟫ = Real.cos (2 * u) := by
      have h2u : 2 * u = InnerProductGeometry.angle (x : E) (y : E) := by
        dsimp [u]
        rw [Metric.sphericalDist_one]
        ring
      rw [h2u, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)]
    have hcos2 : 1 - Real.cos (2 * u) = 2 * Real.sin u ^ 2 := by
      have h := Real.cos_two_mul u
      have hsc := Real.sin_sq_add_cos_sq u
      linarith
    have hsq2 : ‖(x : E) - (y : E)‖ ^ 2 = (2 * Real.sin u) ^ 2 := by
      rw [hsq1, hin, hcos2]
      ring
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0 (hupi.trans (by linarith [Real.pi_pos]))
    nlinarith [norm_nonneg ((x : E) - (y : E))]
  have huδ : u ≤ δ := by
    have hsin_le : Real.sin u ≤ Real.sin δ := by linarith
    by_contra! hgt
    have hlt_sin := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hδ_pi⟩ ⟨by linarith [Real.pi_pos], hupi⟩ hgt
    linarith
  have hmvt : (1 / (1 + ε)) * (u - 0) ≤ Real.sin u - Real.sin 0 := by
    refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) u)
      Real.continuous_sin.continuousOn
      (fun z _ ↦ (Real.hasDerivAt_sin z).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (0 : ℝ) (left_mem_Icc.2 hu0) u (right_mem_Icc.2 hu0) hu0
    rw [Real.deriv_sin]
    have hz_dist : dist z 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (interior_subset hz).1]
      exact (interior_subset hz).2.trans_lt
        (huδ.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)))
    have hcos_dist := hδ₀ hz_dist
    rw [Real.dist_eq, Real.cos_zero, abs_sub_comm] at hcos_dist
    linarith [le_abs_self (1 - Real.cos z)]
  rw [sub_zero, Real.sin_zero, sub_zero] at hmvt
  have h2u : Metric.sphericalDist 1 x y = 2 * u := by
    dsimp [u]
    ring
  rw [h2u, hchord]
  have h1e : 0 ≤ 1 + ε := by linarith
  calc
    2 * u = (1 + ε) * (2 * ((1 / (1 + ε)) * u)) := by field_simp
    _ ≤ (1 + ε) * (2 * Real.sin u) := by gcongr

private lemma eVariationOn_le_mul_of_edist_le {α E F : Type*} [LinearOrder α]
    [TopologicalSpace E] [WeakPseudoEMetricSpace E] [TopologicalSpace F]
    [WeakPseudoEMetricSpace F] {f : α → E} {g : α → F} {s : Set α} {c : ℝ≥0∞}
    (hfg : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) ≤ c * edist (g x) (g y)) :
    eVariationOn f s ≤ c * eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, c * edist (g (u (i + 1))) (g (u i)) :=
        Finset.sum_le_sum fun i _ ↦ hfg _ (hus (i + 1)) _ (hus i)
    _ = c * ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ c * eVariationOn g s := by
        gcongr
        exact eVariationOn.sum_le hu hus

/-- Upper bound on intrinsic spherical arc length by the integral of the ambient derivative norm
for a `C¹` spherical curve on `[0, T]` (`0 ≤ T`). -/
theorem sphericalLength_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → Metric.sphere (0 : E) 1} {v' : ℝ → E}
    (hv_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ (v s : E)) (v' t) t)
    (hv'_cont : ContinuousOn v' (Set.Icc 0 T)) :
    sphericalLength v 0 T ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖v' t‖) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [sphericalLength]
  let w : ℝ → E := fun t ↦ (v t : E)
  let γ : ℝ → SphericalPoint E := fun t ↦ SphericalPoint.mk (v t)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := fun t ht ↦
    (hv_deriv t ht).continuousAt.continuousWithinAt
  have hw_var : eVariationOn w (Set.Icc 0 T) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..T, ‖v' t‖) := by
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hint_norm : IntervalIntegrable (fun t ↦ ‖v' t‖) volume 0 T :=
      hv'_cont.norm.intervalIntegrable_of_Icc hT_pos.le
    have hstep : ∀ i ∈ Finset.range n,
        edist (w (u (i + 1))) (w (u i)) ≤
          ENNReal.ofReal (∫ t in (u i)..(u (i + 1)), ‖v' t‖) := by
      intro i _
      have hi0 : u i ∈ Set.Icc 0 T := hus i
      have hi1 : u (i + 1) ∈ Set.Icc 0 T := hus (i + 1)
      have hle : u i ≤ u (i + 1) := hu i.le_succ
      have hsub : Set.Icc (u i) (u (i + 1)) ⊆ Set.Icc 0 T := Icc_subset_Icc hi0.1 hi1.2
      have hftc : (∫ t in (u i)..(u (i + 1)), v' t) = w (u (i + 1)) - w (u i) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hv_deriv t (hsub (Set.uIcc_of_le hle ▸ ht)))
          (hv'_cont.mono hsub |>.intervalIntegrable_of_Icc hle)
      rw [edist_dist, dist_eq_norm, ← hftc]
      exact ENNReal.ofReal_le_ofReal
        (intervalIntegral.norm_integral_le_integral_norm hle)
    have hsum_le :
        (∑ i ∈ Finset.range n, edist (w (u (i + 1))) (w (u i))) ≤
          ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in (u i)..(u (i + 1)), ‖v' t‖) :=
      Finset.sum_le_sum hstep
    have hnonneg : ∀ i ∈ Finset.range n, 0 ≤ ∫ t in (u i)..(u (i + 1)), ‖v' t‖ := fun i _ ↦
      intervalIntegral.integral_nonneg (hu i.le_succ) fun _ _ ↦ norm_nonneg _
    have hsum_int :
        (∑ i ∈ Finset.range n, ∫ t in (u i)..(u (i + 1)), ‖v' t‖) =
          ∫ t in (u 0)..(u n), ‖v' t‖ :=
      intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hint_norm.mono_set
        (by rw [Set.uIcc_of_le (hu k.le_succ), Set.uIcc_of_le hT_pos.le]
            exact Icc_subset_Icc (hus k).1 (hus (k + 1)).2)
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hsum_int] at hsum_le
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h0u0 : 0 ≤ u 0 := (hus 0).1
    have hunT : u n ≤ T := (hus n).2
    have hu0n : u 0 ≤ u n := hu (Nat.zero_le n)
    have hab1 : IntervalIntegrable (fun t ↦ ‖v' t‖) volume (u 0) (u n) :=
      hint_norm.mono_set (by rw [Set.uIcc_of_le hu0n, Set.uIcc_of_le hT_pos.le]
                             exact Icc_subset_Icc h0u0 hunT)
    have hbc1 : IntervalIntegrable (fun t ↦ ‖v' t‖) volume (u n) T :=
      hint_norm.mono_set (by rw [Set.uIcc_of_le hunT, Set.uIcc_of_le hT_pos.le]
                             exact Icc_subset_Icc (h0u0.trans hu0n) le_rfl)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hab1 hbc1
    have hnn1 : 0 ≤ ∫ t in (u n)..T, ‖v' t‖ :=
      intervalIntegral.integral_nonneg hunT fun _ _ ↦ norm_nonneg _
    have hab2 : IntervalIntegrable (fun t ↦ ‖v' t‖) volume 0 (u 0) :=
      hint_norm.mono_set (by rw [Set.uIcc_of_le h0u0, Set.uIcc_of_le hT_pos.le]
                             exact Icc_subset_Icc le_rfl (hu0n.trans hunT))
    have hbc2 : IntervalIntegrable (fun t ↦ ‖v' t‖) volume (u 0) T :=
      hint_norm.mono_set (by rw [Set.uIcc_of_le (hu0n.trans hunT), Set.uIcc_of_le hT_pos.le]
                             exact Icc_subset_Icc h0u0 le_rfl)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals hab2 hbc2
    have hnn2 : 0 ≤ ∫ t in (0 : ℝ)..(u 0), ‖v' t‖ :=
      intervalIntegral.integral_nonneg h0u0 fun _ _ ↦ norm_nonneg _
    linarith
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      sphericalLength v 0 T ≤ ENNReal.ofReal (1 + ε) * eVariationOn w (Set.Icc 0 T) := by
    intro ε hε
    obtain ⟨r, hr_pos, hr⟩ := local_sphericalDist_le_mul_norm (E := E) hε
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hw_cont)
        r hr_pos
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt (div_pos hρ_pos hT_pos)
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / ((m : ℝ) + 1) * T
    have hpts_mono : Monotone pts := by
      intro a b hab
      simp only [pts]
      gcongr
    have hpts0 : pts 0 = 0 := by simp [pts]
    have hptsm : pts (m + 1) = T := by
      simp only [pts, Nat.cast_add, Nat.cast_one]
      rw [div_self hm_ne, one_mul]
    have hpts_mem : ∀ k ≤ m + 1, pts k ∈ Set.Icc 0 T := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      have hk' : (k : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hk
      simpa [pts] using mul_le_of_le_one_left hT_pos.le hk'
    have hsub_le : ∀ k ∈ Finset.range (m + 1),
        eVariationOn γ (Set.Icc (pts k) (pts (k + 1))) ≤
          ENNReal.ofReal (1 + ε) * eVariationOn w (Set.Icc (pts k) (pts (k + 1))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine eVariationOn_le_mul_of_edist_le fun x hx y hy ↦ ?_
      have hx' : x ∈ Set.Icc 0 T := Icc_subset_Icc (hpts_mem k (by omega)).1
        (hpts_mem (k + 1) (by omega)).2 hx
      have hy' : y ∈ Set.Icc 0 T := Icc_subset_Icc (hpts_mem k (by omega)).1
        (hpts_mem (k + 1) (by omega)).2 hy
      have hdist_xy : dist x y < ρ := by
        rw [Real.dist_eq, abs_lt]
        have hlen : pts (k + 1) - pts k < ρ := by
          have heq : pts (k + 1) - pts k = (1 / ((m : ℝ) + 1)) * T := by
            simp only [pts, Nat.cast_add, Nat.cast_one]
            ring
          rw [heq, ← lt_div_iff₀ hT_pos]
          exact hm_lt
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hnorm_xy : ‖w x - w y‖ ≤ r := by
        simpa only [dist_eq_norm] using (hρ x hx' y hy' hdist_xy).le
      have hsdist := hr (v x) (v y) hnorm_xy
      rw [edist_dist, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal hsdist
    calc
      sphericalLength v 0 T
        = eVariationOn γ (Set.Icc 0 T) := rfl
      _ = eVariationOn γ (Set.Icc (pts 0) (pts (m + 1))) := by rw [hpts0, hptsm]
      _ = ∑ k ∈ Finset.range (m + 1), eVariationOn γ (Set.Icc (pts k) (pts (k + 1))) :=
          (eVariationOn.sum' γ hpts_mono).symm
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ENNReal.ofReal (1 + ε) * eVariationOn w (Set.Icc (pts k) (pts (k + 1))) :=
          Finset.sum_le_sum hsub_le
      _ = ENNReal.ofReal (1 + ε) *
            ∑ k ∈ Finset.range (m + 1), eVariationOn w (Set.Icc (pts k) (pts (k + 1))) :=
          (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (1 + ε) * eVariationOn w (Set.Icc 0 T) := by
          rw [eVariationOn.sum' w hpts_mono, hpts0, hptsm]
  have hfin_w : eVariationOn w (Set.Icc 0 T) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw_var
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε) * eVariationOn w (Set.Icc 0 T))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 + 0) * eVariationOn w (Set.Icc 0 T))) := by
    have ht1 : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 + ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (1 + 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousWithinAt
    exact ENNReal.Tendsto.mul_const ht1 (Or.inr hfin_w)
  have hle_var : sphericalLength v 0 T ≤ eVariationOn w (Set.Icc 0 T) := by
    have hle' := ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)
    simpa only [add_zero, ENNReal.ofReal_one, one_mul] using hle'
  exact hle_var.trans hw_var

end SphericalObstruction

/-! ### 2. Strong Control Obstruction and Four-Dimensional Closed Trajectory Witness -/

section ControlObstruction

/-- **Strong control obstruction**: for `n ≥ 4` and `0 < T`, any continuous positive Frenet
control `u : ℝ → Fin (n - 1) → ℝ` on `[0, T]` whose Frenet frame closes (`frenetFrame n u T = 1`)
satisfies `∫₀ᵀ √(u_{n-2}(t)² + u_{n-1}(t)²) dt ≥ 2 * π` (in 0-indexed coordinates,
`u t ⟨n - 3, _⟩` and `u t ⟨n - 2, _⟩`). -/
theorem strong_control_obstruction {n : ℕ} (hn : 4 ≤ n) {T : ℝ} (hT : 0 < T)
    {u : ℝ → Fin (n - 1) → ℝ} (hu : IsPositiveControl n u T) (hclosed : frenetFrame n u T = 1) :
    2 * Real.pi ≤
      ∫ t in (0 : ℝ)..T, Real.sqrt (u t ⟨n - 3, by omega⟩ ^ 2 + u t ⟨n - 2, by omega⟩ ^ 2) := by
  obtain ⟨hu_cont, hu_pos⟩ := hu
  let idxLast : Fin n := ⟨n - 1, by omega⟩
  let idxPen : Fin n := ⟨n - 2, by omega⟩
  let idxPrev : Fin n := ⟨n - 3, by omega⟩
  let cLast : Fin (n - 1) := ⟨n - 2, by omega⟩
  let cPrev : Fin (n - 1) := ⟨n - 3, by omega⟩
  have hlast_eq : frameVec n u idxLast T = frameVec n u idxLast 0 := by
    ext r
    simp [frameVec_apply, hclosed]
  have hpen_eq : frameVec n u idxPen T = frameVec n u idxPen 0 := by
    ext r
    simp [frameVec_apply, hclosed]
  have hint_last : (∫ t in (0 : ℝ)..T, u t cLast • frameVec n u idxPen t) = 0 := by
    have hcont_integrand : Continuous (fun t ↦ -(u t cLast • frameVec n u idxPen t)) :=
      (((continuous_apply cLast).comp hu_cont).smul (continuous_frameVec hu_cont idxPen)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_frameVec_last (by omega) hu_cont t)
      (hcont_integrand.intervalIntegrable 0 T)
    rw [hlast_eq, sub_self, intervalIntegral.integral_neg, neg_eq_zero] at hftc
    exact hftc
  let v : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦
    ⟨frameVec n u idxPen t, mem_sphere_zero_iff_norm.2 (norm_frameVec hu_cont idxPen t)⟩
  let v' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    u t cLast • frameVec n u idxLast t - u t cPrev • frameVec n u idxPrev t
  have hv_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ (v s : EuclideanSpace ℝ (Fin n)))
      (v' t) t := fun t _ ↦ hasDerivAt_frameVec_penultimate (by omega) hu_cont t
  have hv'_cont : ContinuousOn v' (Set.Icc 0 T) :=
    ((((continuous_apply cLast).comp hu_cont).smul (continuous_frameVec hu_cont idxLast)).sub
      (((continuous_apply cPrev).comp hu_cont).smul
        (continuous_frameVec hu_cont idxPrev))).continuousOn
  have hnorm_v' : ∀ t : ℝ,
      ‖v' t‖ = Real.sqrt (u t cPrev ^ 2 + u t cLast ^ 2) := by
    intro t
    have hne : idxLast ≠ idxPrev := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [idxLast, idxPrev] at hval
      omega
    have hortho : ⟪frameVec n u idxLast t, frameVec n u idxPrev t⟫ = 0 :=
      (inner_frameVec hu_cont idxLast idxPrev t).trans (ite_eq_right hne)
    have hsq : ‖v' t‖ ^ 2 = u t cPrev ^ 2 + u t cLast ^ 2 := by
      simp only [v', norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        norm_frameVec hu_cont idxLast t, norm_frameVec hu_cont idxPrev t, mul_one,
        real_inner_smul_left, real_inner_smul_right, hortho, mul_zero, sub_zero, sq_abs]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hlen := sphericalLength_le_of_hasDerivAt hT.le hv_deriv hv'_cont
  simp_rw [hnorm_v'] at hlen
  have hbv : BoundedVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc 0 T) :=
    lt_top_iff_ne_top.1 (hlen.trans_lt ENNReal.ofReal_lt_top)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    ((continuous_frameVec hu_cont idxPen).subtype_mk _).continuousOn
  have hv_closed : v T = v 0 := Subtype.ext hpen_eq
  have ha_int : IntervalIntegrable (fun t ↦ u t cLast) volume 0 T :=
    ((continuous_apply cLast).comp hu_cont).intervalIntegrable 0 T
  have ha_pos : ∀ t ∈ Set.Icc 0 T, 0 < u t cLast := fun t ht ↦ hu_pos t ht cLast
  have hob := spherical_fenchel_obstruction hT hv_cont hv_closed hbv ha_int ha_pos hint_last
  have hle_enn : ENNReal.ofReal (2 * Real.pi) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, Real.sqrt (u t cPrev ^ 2 + u t cLast ^ 2)) :=
    hob.trans hlen
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (u t cPrev ^ 2 + u t cLast ^ 2) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ Real.sqrt_nonneg _
  exact (ENNReal.ofReal_le_ofReal_iff hint_nn).1 hle_enn

/-- `L¹` integral lower bound for the last two Frenet controls:
`2 * π ≤ ∫₀ᵀ |u_{n-2}(t)| dt + ∫₀ᵀ |u_{n-1}(t)| dt`. -/
theorem strong_control_obstruction_L1 {n : ℕ} (hn : 4 ≤ n) {T : ℝ} (hT : 0 < T)
    {u : ℝ → Fin (n - 1) → ℝ} (hu : IsPositiveControl n u T) (hclosed : frenetFrame n u T = 1) :
    2 * Real.pi ≤
      (∫ t in (0 : ℝ)..T, |u t ⟨n - 3, by omega⟩|) +
        (∫ t in (0 : ℝ)..T, |u t ⟨n - 2, by omega⟩|) := by
  have hob := strong_control_obstruction hn hT hu hclosed
  obtain ⟨hu_cont, _⟩ := hu
  let cPrev : Fin (n - 1) := ⟨n - 3, by omega⟩
  let cLast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have h1 : IntervalIntegrable (fun t ↦ Real.sqrt (u t cPrev ^ 2 + u t cLast ^ 2)) volume 0 T :=
    ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)).comp
      (((continuous_apply cPrev).comp hu_cont).prodMk
        ((continuous_apply cLast).comp hu_cont))).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun t ↦ |u t cPrev|) volume 0 T :=
    ((continuous_apply cPrev).comp hu_cont).abs.intervalIntegrable 0 T
  have h3 : IntervalIntegrable (fun t ↦ |u t cLast|) volume 0 T :=
    ((continuous_apply cLast).comp hu_cont).abs.intervalIntegrable 0 T
  have hle : (∫ t in (0 : ℝ)..T, Real.sqrt (u t cPrev ^ 2 + u t cLast ^ 2)) ≤
      ∫ t in (0 : ℝ)..T, (|u t cPrev| + |u t cLast|) := by
    refine intervalIntegral.integral_mono_on hT.le h1 (h2.add h3) fun t _ ↦ ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs, sq_abs]
    nlinarith [abs_nonneg (u t cPrev), abs_nonneg (u t cLast)]
  rw [intervalIntegral.integral_add h2 h3] at hle
  exact hob.trans hle

/-- Non-approximability of fixed normally framed plane curves: no filter of positive Frenet
controls with closed Frenet frames in `ℝⁿ` (`n ≥ 4`) can have the `L¹` norms of the last two
controls converge to `0`. -/
theorem not_tendsto_last_two_controls_L1 {ι : Type*} (F : Filter ι) [Filter.NeBot F]
    {n : ℕ} (hn : 4 ≤ n) {T : ℝ} (hT : 0 < T) (u : ι → ℝ → Fin (n - 1) → ℝ)
    (hu : ∀ᶠ k in F, IsPositiveControl n (u k) T ∧ frenetFrame n (u k) T = 1) :
    ¬ Filter.Tendsto (fun k ↦
      (∫ t in (0 : ℝ)..T, |u k t ⟨n - 3, by omega⟩|) +
        (∫ t in (0 : ℝ)..T, |u k t ⟨n - 2, by omega⟩|)) F (𝓝 0) := by
  intro htend
  have hlt : ∀ᶠ k in F,
      (∫ t in (0 : ℝ)..T, |u k t ⟨n - 3, by omega⟩|) +
        (∫ t in (0 : ℝ)..T, |u k t ⟨n - 2, by omega⟩|) < Real.pi :=
    htend.eventually (gt_mem_nhds Real.pi_pos)
  obtain ⟨k, ⟨hpos_k, hclosed_k⟩, hlt_k⟩ := (hu.and hlt).exists
  have hge_k := strong_control_obstruction_L1 hn hT hpos_k hclosed_k
  linarith [Real.pi_pos]

/-- `eLpNorm` version of `not_tendsto_last_two_controls_L1` on `Set.Ioc 0 T` with `p = 1`. -/
theorem not_tendsto_last_two_controls_eLpNorm {ι : Type*} (F : Filter ι) [Filter.NeBot F]
    {n : ℕ} (hn : 4 ≤ n) {T : ℝ} (hT : 0 < T) (u : ι → ℝ → Fin (n - 1) → ℝ)
    (hu : ∀ᶠ k in F, IsPositiveControl n (u k) T ∧ frenetFrame n (u k) T = 1) :
    ¬ Filter.Tendsto (fun k ↦
      eLpNorm (fun t ↦ u k t ⟨n - 3, by omega⟩) 1 (volume.restrict (Set.Ioc 0 T)) +
        eLpNorm (fun t ↦ u k t ⟨n - 2, by omega⟩) 1 (volume.restrict (Set.Ioc 0 T))) F (𝓝 0) := by
  intro htend
  have hlt : ∀ᶠ k in F,
      eLpNorm (fun t ↦ u k t ⟨n - 3, by omega⟩) 1 (volume.restrict (Set.Ioc 0 T)) +
        eLpNorm (fun t ↦ u k t ⟨n - 2, by omega⟩) 1 (volume.restrict (Set.Ioc 0 T)) <
          ENNReal.ofReal Real.pi :=
    htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 Real.pi_pos))
  obtain ⟨k, ⟨hpos_k, hclosed_k⟩, hlt_k⟩ := (hu.and hlt).exists
  have hge_k := strong_control_obstruction_L1 hn hT hpos_k hclosed_k
  have heq : ∀ i : Fin (n - 1),
      eLpNorm (fun t ↦ u k t i) 1 (volume.restrict (Set.Ioc 0 T)) =
        ENNReal.ofReal (∫ t in (0 : ℝ)..T, |u k t i|) := by
    intro i
    have hint_i : Integrable (fun t ↦ u k t i) (volume.restrict (Set.Ioc 0 T)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1
        (((continuous_apply i).comp hpos_k.1).intervalIntegrable 0 T))
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hint_i.aestronglyMeasurable,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint_i,
      intervalIntegral.integral_of_le hT.le]
    rfl
  rw [heq ⟨n - 3, by omega⟩, heq ⟨n - 2, by omega⟩,
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff Real.pi_pos] at hlt_k
  linarith [Real.pi_pos]

/-- For a constant control `a : Fin (n - 1) → ℝ`, the Frenet frame equals the matrix exponential
`NormedSpace.exp (t • constFrenetMatrix n a)`. -/
theorem frenetFrame_const_eq_exp {n : ℕ} (a : Fin (n - 1) → ℝ) (t : ℝ) :
    frenetFrame n (fun _ ↦ a) t = NormedSpace.exp (t • constFrenetMatrix n a) := by
  let B := constFrenetMatrix n a
  have hB : frenetMatrix n a = B := by
    ext i j
    simp [frenetMatrix_apply, constFrenetMatrix_apply, B]
  let +nondep hAlgQ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B))
        (NormedSpace.exp (s • B) * frenetMatrix n a) s := by
    intro s
    have hd := hasDerivAt_exp_smul_const' B s
    have hcomm : Commute B (NormedSpace.exp (s • B)) :=
      Commute.exp_right (Commute.smul_right (Commute.refl B) s)
    rw [hcomm.eq] at hd
    rwa [hB]
  have hsol := TauCeti.eq_mul_dysonSeries (continuous_frenetMatrix (n := n) continuous_const)
    (f := fun r : ℝ ↦ NormedSpace.exp (r • B)) hderiv t
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hsol
  exact hsol.symm

private lemma continuous_exp_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Continuous (fun t : ℝ ↦ NormedSpace.exp (t • B) *ᵥ v) := by
  let +nondep _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
  have hExp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • B)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine continuous_pi fun r ↦ ?_
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun t : ℝ ↦ ∑ c ∈ s, NormedSpace.exp (t • B) r c * v c) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_pi_iff.1 (continuous_pi_iff.1 hExp r) a).mul continuous_const).add ih
  exact hsum Finset.univ

/-- For a constant control `a : Fin (n - 1) → ℝ` (`0 < n`), the base curve at `T` equals the
Euclidean embedding of `∫ t in 0..T, NormedSpace.exp (t • constFrenetMatrix n a) *ᵥ e₀`. -/
theorem frenetBaseCurve_const_eq {n : ℕ} (hn : 0 < n) (a : Fin (n - 1) → ℝ) (T : ℝ) :
    frenetBaseCurve n hn (fun _ ↦ a) T =
      (WithLp.equiv 2 (Fin n → ℝ)).symm
        (∫ t in (0 : ℝ)..T,
          NormedSpace.exp (t • constFrenetMatrix n a) *ᵥ Pi.single ⟨0, hn⟩ 1) := by
  let B := constFrenetMatrix n a
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hvec : frameVec n (fun _ ↦ a) ⟨0, hn⟩ =
      fun t ↦ e (NormedSpace.exp (t • B) *ᵥ Pi.single ⟨0, hn⟩ 1) := by
    ext t r
    rw [frameVec_apply, frenetFrame_const_eq_exp]
    simp [e, B, Matrix.mulVec_single]
  have hint_exp : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (t • B) *ᵥ Pi.single ⟨0, hn⟩ 1) volume 0 T :=
    (continuous_exp_mulVec B (Pi.single ⟨0, hn⟩ 1)).intervalIntegrable 0 T
  have hint_eq : (∫ t in (0 : ℝ)..T, frameVec n (fun _ ↦ a) ⟨0, hn⟩ t) =
      e (∫ t in (0 : ℝ)..T, NormedSpace.exp (t • B) *ᵥ Pi.single ⟨0, hn⟩ 1) := by
    rw [hvec]
    exact e.toContinuousLinearMap.intervalIntegral_comp_comm hint_exp
  rw [frenetBaseCurve_def, hint_eq]
  rfl

/-- Non-vacuity benchmark: the constant positive control `(2, 3, 2)` in `ℝ⁴` over `[0, 2π]`
generates a closed positive Frenet trajectory (`E(2π) = 1`, `γ(2π) = 0`), corresponding to the
nonresonant decorated turn vector `(1, 4)` with eigenfrequencies `1` and `4`. -/
theorem isClosedFrenetTrajectory_const_two_three_two :
    IsClosedFrenetTrajectory 4 (by omega) (fun _ ↦ ![2, 3, 2]) (2 * Real.pi) := by
  let B := constFrenetMatrix 4 ![2, 3, 2]
  have hB : B = !![(0 : ℝ), -2, 0, 0; 2, 0, -3, 0; 0, 3, 0, -2; 0, 0, 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  let p : Fin 2 → ℕ := ![1, 4]
  have hp_pos : ∀ j : Fin 2, 0 < p j := fun j ↦ by fin_cases j <;> simp [p]
  have hp_inj : Pairwise (fun i j : Fin 2 ↦ p i ≠ p j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hann : ((List.finRange 2).map fun j ↦
      B ^ 2 + ((p j : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).prod = 0 := by
    have hfr : List.finRange 2 = [0, 1] := rfl
    rw [hfr, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one, hB]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p, sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  obtain ⟨hexp, _, hint⟩ :=
    exp_two_pi_eq_one_and_integral_eq_zero_of_annihilate B p hp_pos hp_inj hann
  refine ⟨Real.two_pi_pos, ⟨continuous_const, fun _ _ i ↦ ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [frenetFrame_const_eq_exp, hexp]
  · let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm
    have hvec : frameVec 4 (fun _ ↦ ![2, 3, 2]) ⟨0, by omega⟩ =
        fun t ↦ e (NormedSpace.exp (t • B) *ᵥ Pi.single 0 1) := by
      ext t r
      rw [frameVec_apply, frenetFrame_const_eq_exp]
      simp [e, B, Matrix.mulVec_single]
    have hint_exp : IntervalIntegrable (fun t : ℝ ↦ NormedSpace.exp (t • B) *ᵥ Pi.single 0 1)
        volume 0 (2 * Real.pi) :=
      (continuous_exp_mulVec B (Pi.single 0 1)).intervalIntegrable 0 (2 * Real.pi)
    have hint_eq :
        (∫ t in (0 : ℝ)..2 * Real.pi, frameVec 4 (fun _ ↦ ![2, 3, 2]) ⟨0, by omega⟩ t) =
          e (∫ t in (0 : ℝ)..2 * Real.pi, NormedSpace.exp (t • B) *ᵥ Pi.single 0 1) := by
      rw [hvec]
      exact e.toContinuousLinearMap.intervalIntegral_comp_comm hint_exp
    rw [frenetBaseCurve_def, hint_eq, hint (Pi.single 0 1), map_zero]

end ControlObstruction

end Papers.arxiv_2606_10606
