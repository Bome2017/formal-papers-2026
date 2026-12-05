module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, "Average Chord Lengths
   in a Triangle", arXiv:2609.11370 (v1), https://arxiv.org/abs/2609.11370. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11370.Defs
public import TauCeti.Geometry.Euclidean.Circle
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import PaperLib.Geometry.Convex.RadialArea
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Radial Representation and General Interior Formula for Average Chord Lengths

This module formalizes Section 3 of Stanley Rabinowitz, *Average Chord Lengths in a Triangle*
(`arXiv:2609.11370v1`), establishing the polar-coordinate representations of the average chord
length $M_T(P)$, area $\Delta$, and electrostatic potential integral, together with the explicit
logarithmic and inverse hyperbolic tangent formulas for $M_T(P)$ at an arbitrary interior point
$P \in T$.

## Main declarations

* `rayRadius_nonneg`, `rayRadius_periodic`, `rayRadius_pos_of_mem_interior`,
  `continuous_rayRadius_of_mem_interior`, `chordLen_periodic`,
  `intervalIntegral_rayRadius_add_pi`: regularity and periodicity of $\rho_P(\theta)$ and
  $\ell_P(\theta)$.
* `avgChordLen_eq_integral_two_pi`, `integral_rayRadius_sq_eq_two_mul_area`,
  `pi_mul_avgChordLen_eq_potentialIntegral`: Lemma `lem:radial` expressing $M_T(P)$, $2\Delta$, and
  the electrostatic potential integral via $\int_0^{2\pi} \rho_P(\theta)\,d\theta$ and
  $\int_0^{2\pi} \rho_P(\theta)^2\,d\theta$.
* `integral_inv_cos`, `cot_half_mul_cot_half_eq`, `rayRadius_eq_distSideA_div_cos`,
  `avgChordLen_eq_sum_log`, `avgChordLen_eq_sum_artanh`: ray-to-side integration and Theorem
  `thm:general`.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 3 (`lem:radial`, `thm:general`).
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2609_11370

/-! ### Section 1: Properties of `rayRadius` and `chordLen` -/

section RayAndChordProperties

theorem dirVec_add_two_pi (θ : ℝ) : dirVec (θ + 2 * Real.pi) = dirVec θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem circleSphereHomeomorph_coe_eq_dirVec (θ : ℝ) :
    (TauCeti.circleSphereHomeomorph θ : Plane) = dirVec θ := by
  rw [TauCeti.circleSphereHomeomorph_coe, dirVec_def]

theorem continuous_dirVec : Continuous dirVec := by
  have h : dirVec = fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    ext θ i; fin_cases i <;> simp [dirVec_apply_zero, dirVec_apply_one]
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem continuous_dirVec_sphere :
    Continuous (fun θ : ℝ ↦ (⟨dirVec θ, mem_sphere_zero_iff_norm.mpr (norm_dirVec θ)⟩ :
      sphere (0 : Plane) 1)) :=
  continuous_dirVec.subtype_mk _

theorem rayRadius_nonneg (T : PlaneTriangle) (P : Plane) (θ : ℝ) : 0 ≤ rayRadius T P θ := by
  rw [rayRadius_def]; exact Convex.radialFun_nonneg _ _

theorem rayRadius_periodic (T : PlaneTriangle) (P : Plane) (θ : ℝ) :
    rayRadius T P (θ + 2 * Real.pi) = rayRadius T P θ := by
  rw [rayRadius_def, rayRadius_def, dirVec_add_two_pi]

/-- The topological interior of `T.closedInterior` in the plane coincides with `T.interior`. -/
theorem interior_closedInterior_eq_interior (T : PlaneTriangle) :
    interior T.closedInterior = T.interior := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨T.points, T.independent, T.affineSpan_eq_top finrank_euclideanSpace_fin⟩
  have hb_range : Set.range b = Set.range T.points := rfl
  have hb_coord : ∀ (w : Fin 3 → ℝ), ∑ i, w i = 1 → ∀ i,
      b.coord i (Finset.univ.affineCombination ℝ T.points w) = w i :=
    fun w hw i ↦ b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  rw [← T.convexHull_eq_closedInterior, ← hb_range, b.interior_convexHull]
  ext x; simp only [mem_ofPred_eq]
  constructor
  · intro hx
    have hsum : ∑ i, b.coord i x = 1 := b.sum_coord_apply_eq_one x
    have hcomb : Finset.univ.affineCombination ℝ T.points (fun i ↦ b.coord i x) = x :=
      b.affineCombination_coord_eq_self x
    rw [← hcomb, T.affineCombination_mem_interior_iff hsum]
    intro i; refine ⟨hx i, ?_⟩; rw [← hsum]
    obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
    exact Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (hx j)
      (fun k _ _ ↦ (hx k).le)
  · rintro ⟨w, hw, hw01, rfl⟩ i; rw [hb_coord w hw i]; exact (hw01 i).1

/-- For an interior point $P \in T$, the translated closed triangle
$(-P) +ᵥ T.\mathrm{closedInterior}$ is a star body in $\mathbb{R}^2$. -/
theorem isStarBody_vadd_closedInterior_of_mem_interior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) : Convex.IsStarBody ((-P) +ᵥ T.closedInterior) := by
  have hcomp : IsCompact ((-P) +ᵥ T.closedInterior) := T.isCompact_closedInterior.vadd (-P)
  have hconv : Convex ℝ ((-P) +ᵥ T.closedInterior) := by
    rw [← T.convexHull_eq_closedInterior]; exact (convex_convexHull ℝ _).vadd (-P)
  have h0 : (0 : Plane) ∈ interior ((-P) +ᵥ T.closedInterior) := by
    have hP' : P ∈ interior T.closedInterior := by rwa [interior_closedInterior_eq_interior]
    have hvadd : ((-P) +ᵥ T.closedInterior) =
        (Homeomorph.vaddConst (-P)) '' T.closedInterior := by
      ext x; simp only [mem_vadd_set, Homeomorph.vaddConst_apply, vadd_eq_add, mem_image]
      exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm y (-P) ▸ h⟩,
        fun ⟨y, hy, h⟩ ↦ ⟨y, hy, add_comm (-P) y ▸ h⟩⟩
    rw [hvadd, ← (Homeomorph.vaddConst (-P)).image_interior]
    exact ⟨P, hP', by simp⟩
  exact Convex.isStarBody_of_isCompact_convex hcomp hconv h0

theorem rayRadius_pos_of_mem_interior (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    (θ : ℝ) : 0 < rayRadius T P θ := by
  rw [rayRadius_def]
  exact (isStarBody_vadd_closedInterior_of_mem_interior T hP).radialFun_pos (dirVec_ne_zero θ)

theorem continuous_rayRadius_of_mem_interior (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    Continuous (rayRadius T P) := by
  have hstar := isStarBody_vadd_closedInterior_of_mem_interior T hP
  have hcomp : Continuous ((fun u : sphere (0 : Plane) 1 ↦
      Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) ∘
        fun θ : ℝ ↦ (⟨dirVec θ, mem_sphere_zero_iff_norm.mpr (norm_dirVec θ)⟩ :
          sphere (0 : Plane) 1)) :=
    hstar.continuous_radialFun.comp continuous_dirVec_sphere
  exact hcomp.congr fun θ ↦ by rw [rayRadius_def]; rfl

theorem chordLen_nonneg (T : PlaneTriangle) (P : Plane) (θ : ℝ) : 0 ≤ chordLen T P θ := by
  rw [chordLen_def]; exact add_nonneg (rayRadius_nonneg T P θ) (rayRadius_nonneg T P (θ + Real.pi))

theorem chordLen_periodic (T : PlaneTriangle) (P : Plane) (θ : ℝ) :
    chordLen T P (θ + Real.pi) = chordLen T P θ := by
  rw [chordLen_def, chordLen_def, add_assoc, ← two_mul, rayRadius_periodic, add_comm]

theorem intervalIntegral_rayRadius_add_pi (T : PlaneTriangle) (P : Plane) :
    ∫ θ in (0 : ℝ)..Real.pi, rayRadius T P (θ + Real.pi) =
      ∫ θ in Real.pi..(2 * Real.pi), rayRadius T P θ := by
  have h := intervalIntegral.integral_comp_add_right (fun θ ↦ rayRadius T P θ) Real.pi
    (a := 0) (b := Real.pi)
  simpa only [zero_add, ← two_mul] using h

end RayAndChordProperties

/-! ### Section 2: Lemma `lem:radial` (Polar Area, Average Chord Length, and Potential) -/

section PolarIdentities

private lemma isCompact_vadd_closedInterior (T : PlaneTriangle) (P : Plane) :
    IsCompact ((-P) +ᵥ T.closedInterior) :=
  T.isCompact_closedInterior.vadd (-P)

private lemma starConvex_vadd_closedInterior_of_mem (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) : StarConvex ℝ (0 : Plane) ((-P) +ᵥ T.closedInterior) := by
  have hconv : Convex ℝ ((-P) +ᵥ T.closedInterior) := by
    rw [← T.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _).vadd (-P)
  have h0 : (0 : Plane) ∈ (-P) +ᵥ T.closedInterior := ⟨P, hP, neg_add_cancel P⟩
  exact hconv.starConvex h0

private lemma ne_zero_of_mem_unit_sphere (u : sphere (0 : Plane) 1) : (u : Plane) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma measurable_radialFun_sphere_of_isCompact_starConvex {K : Set Plane}
    (hK : IsCompact K) (hstar : StarConvex ℝ (0 : Plane) K) (h0 : (0 : Plane) ∈ K) :
    Measurable (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) := by
  refine measurable_of_Ici fun c ↦ ?_
  refine IsClosed.measurableSet ?_
  rcases le_or_gt c 0 with hc | hc
  · have huniv : (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) ⁻¹' Ici c = Set.univ := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true]
      exact hc.trans (Convex.radialFun_nonneg K u.1)
    rw [huniv]
    exact isClosed_univ
  · have heq : (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) ⁻¹' Ici c =
        {u : sphere (0 : Plane) 1 | c • u.1 ∈ K} := by
      ext u
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
      exact (Convex.smul_mem_iff_le_radialFun hK hstar h0
        (ne_zero_of_mem_unit_sphere u) hc.le).symm
    rw [heq]
    have hsmul : Continuous fun u : sphere (0 : Plane) 1 ↦ c • (u : Plane) :=
      (continuous_const : Continuous fun _ : sphere (0 : Plane) 1 ↦ c).smul continuous_subtype_val
    exact hK.isClosed.preimage hsmul

private lemma intervalIntegrable_rayRadius_of_mem_closedInterior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) (a b : ℝ) :
    IntervalIntegrable (rayRadius T P) volume a b := by
  have hK := isCompact_vadd_closedInterior T P
  have hstar := starConvex_vadd_closedInterior_of_mem T hP
  have h0 : (0 : Plane) ∈ (-P) +ᵥ T.closedInterior := ⟨P, hP, neg_add_cancel P⟩
  have hmeas : Measurable (rayRadius T P) := by
    have hfun : rayRadius T P =
        (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) ∘
          fun θ : ℝ ↦ (⟨dirVec θ, mem_sphere_zero_iff_norm.mpr (norm_dirVec θ)⟩ :
            sphere (0 : Plane) 1) := by
      ext θ
      rw [rayRadius_def]
      rfl
    rw [hfun]
    exact (measurable_radialFun_sphere_of_isCompact_starConvex hK hstar h0).comp
      continuous_dirVec_sphere.measurable
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ max R 0) intervalIntegrable_const
    hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (rayRadius_nonneg T P θ), rayRadius_def]
  have hmem := hR (Convex.radialFun_smul_mem hK h0 (dirVec_ne_zero θ))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _),
    norm_dirVec, mul_one] at hmem
  exact hmem.trans (le_max_left R 0)

/-- Lemma `lem:radial` (first identity): for every point $P \in T$,
$M_T(P) = \frac{1}{\pi} \int_0^{2\pi} \rho_P(\theta)\,d\theta$. -/
theorem avgChordLen_eq_integral_two_pi (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) :
    avgChordLen T P = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ := by
  have hint1 : IntervalIntegrable (rayRadius T P) volume 0 Real.pi :=
    intervalIntegrable_rayRadius_of_mem_closedInterior T hP 0 Real.pi
  have hint2 : IntervalIntegrable (fun θ ↦ rayRadius T P (θ + Real.pi)) volume 0 Real.pi := by
    have h := (intervalIntegrable_rayRadius_of_mem_closedInterior T hP (0 + Real.pi)
      (Real.pi + Real.pi)).comp_add_right Real.pi
    simpa only [add_sub_cancel_right] using h
  have hint3 : IntervalIntegrable (rayRadius T P) volume Real.pi (2 * Real.pi) :=
    intervalIntegrable_rayRadius_of_mem_closedInterior T hP Real.pi (2 * Real.pi)
  rw [avgChordLen_def]
  congr 1
  simp_rw [chordLen_def]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral_rayRadius_add_pi,
    intervalIntegral.integral_add_adjacent_intervals hint1 hint3]

private lemma Ioi_inter_Ioc_zero (ρ : ℝ) : Ioi (0 : ℝ) ∩ Ioc 0 ρ = Ioc 0 ρ := by
  ext x
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private lemma smul_sphere_mem_iff_le_radialFun {K : Set Plane} (hK : IsCompact K)
    (hstar : StarConvex ℝ (0 : Plane) K) (u : sphere (0 : Plane) 1) {r : ℝ} (hr : 0 < r) :
    r • (u : Plane) ∈ K ↔ r ≤ Convex.radialFun K (u : Plane) := by
  have hu : (u : Plane) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hru0 : r • (u : Plane) ≠ 0 := smul_ne_zero hr.ne' hu
  have hnorm : ‖r • (u : Plane)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
  have hdir : r⁻¹ • (r • (u : Plane)) = (u : Plane) := by
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h := Convex.mem_iff_norm_le_radialFun hK hstar hru0
  rwa [hnorm, hdir] at h

private lemma integral_toSphere_eq_intervalIntegral (f : sphere (0 : Plane) 1 → ℝ) :
    ∫ u : sphere (0 : Plane) 1, f u ∂(volume : Measure Plane).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (TauCeti.circleSphereHomeomorph θ) := by
  have huniv : ((volume : Measure Plane).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hsimp : (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi := by
      norm_num [Real.Gamma_one]
    rw [Nat.cast_ofNat, hsimp, ENNReal.toReal_ofReal (by positivity)]
  have htoSphere : (volume : Measure Plane).toSphere =
      ENNReal.ofReal (2 * Real.pi) • TauCeti.Probability.uniformSphereMeasure Plane := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _), huniv,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [htoSphere, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul,
    ← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    TauCeti.circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]

/-- Lemma `lem:radial` (polar area identity): for every point $P \in T$,
$\int_0^{2\pi} \rho_P(\theta)^2\,d\theta = 2 \Delta(T)$. -/
theorem integral_rayRadius_sq_eq_two_mul_area (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ ^ 2 = 2 * area T := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  have hK : IsCompact K := isCompact_vadd_closedInterior T P
  have hstar := starConvex_vadd_closedInterior_of_mem T hP
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hint_ind : Integrable (K.indicator (fun _ : Plane ↦ (1 : ℝ))) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK_meas
  have hvol_eq : volume.real K = area T := by
    rw [area_def, T.volume_eq_volume_real_closedInterior (by simp)]
    simp only [measureReal_def, K]
    congr 1
    exact MeasureTheory.measure_vadd volume (-P) T.closedInterior
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (K.indicator (fun _ : Plane ↦ (1 : ℝ))) hint_ind
  rw [integral_indicator_const 1 hK_meas, smul_eq_mul, mul_one,
    finrank_euclideanSpace_fin] at hpolar
  change volume.real K = ∫ u : sphere (0 : Plane) 1,
    (∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • K.indicator (fun _ : Plane ↦ (1 : ℝ)) (r • (u : Plane)))
      ∂volume.toSphere at hpolar
  have hray (u : sphere (0 : Plane) 1) :
      (∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • K.indicator (fun _ : Plane ↦ (1 : ℝ)) (r • (u : Plane))) =
        Convex.radialFun K (u : Plane) ^ 2 / 2 := by
    set ρ : ℝ := Convex.radialFun K (u : Plane)
    have hρ_nonneg : 0 ≤ ρ := Convex.radialFun_nonneg K _
    have heq : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • K.indicator (fun _ : Plane ↦ (1 : ℝ))
        (r • (u : Plane))) ((Ioc 0 ρ).indicator (fun r : ℝ ↦ r)) (Ioi 0) := by
      intro r hr
      have hr_pos : 0 < r := hr
      dsimp only
      by_cases hle : r ≤ ρ
      · rw [indicator_of_mem ((smul_sphere_mem_iff_le_radialFun hK hstar u hr_pos).mpr hle),
          indicator_of_mem (⟨hr_pos, hle⟩ : r ∈ Ioc 0 ρ)]
        simp
      · rw [indicator_of_notMem (mt (smul_sphere_mem_iff_le_radialFun hK hstar u hr_pos).mp hle),
          indicator_of_notMem (fun (h : r ∈ Ioc 0 ρ) ↦ hle h.2)]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
      Ioi_inter_Ioc_zero, ← intervalIntegral.integral_of_le hρ_nonneg, integral_id]
    ring
  simp_rw [hray] at hpolar
  rw [integral_toSphere_eq_intervalIntegral] at hpolar
  have hθ_eq : (fun θ : ℝ ↦ Convex.radialFun K (TauCeti.circleSphereHomeomorph θ : Plane) ^ 2 / 2) =
      fun θ : ℝ ↦ rayRadius T P θ ^ 2 / 2 := by
    ext θ
    rw [circleSphereHomeomorph_coe_eq_dirVec, rayRadius_def]
  rw [hθ_eq, intervalIntegral.integral_div] at hpolar
  linarith [hvol_eq, hpolar]

/-- Lemma `lem:radial` (electrostatic potential identity): for every point $P \in T$,
$\pi M_T(P) = \int_T \|X - P\|^{-1}\,dA(X)$. -/
theorem pi_mul_avgChordLen_eq_potentialIntegral (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) :
    Real.pi * avgChordLen T P = potentialIntegral T P := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  have hK : IsCompact K := isCompact_vadd_closedInterior T P
  have hstar := starConvex_vadd_closedInterior_of_mem T hP
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  set R' : ℝ := max R 1
  have hK_sub : K ⊆ ball (0 : Plane) (R' + 1) := by
    intro y hy
    have h1 : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
    rw [mem_ball_zero_iff]
    linarith [le_max_left R 1]
  have hint_ball : IntegrableOn (fun y : Plane ↦ ‖y‖⁻¹) (ball (0 : Plane) (R' + 1)) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun r : ℝ ↦ r⁻¹) (c := (0 : Plane)) (r := R' + 1)
    simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hiff
    rw [hiff]
    have hcongr : EqOn (fun y : ℝ ↦ y * y⁻¹) (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 (R' + 1)) :=
      fun _ hy ↦ mul_inv_cancel₀ hy.1.ne'
    exact (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (R' + 1)) ≠ ⊤)).congr_fun
      hcongr.symm measurableSet_Ioo
  have hint_ind : Integrable (K.indicator (fun y : Plane ↦ ‖y‖⁻¹)) volume :=
    (hint_ball.mono_set hK_sub).integrable_indicator hK_meas
  have hpot_eq : potentialIntegral T P = ∫ y, K.indicator (fun y : Plane ↦ ‖y‖⁻¹) y ∂volume := by
    rw [potentialIntegral_def, integral_indicator hK_meas]
    have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure Plane) (-P)
    have hemb : MeasurableEmbedding (fun X : Plane ↦ (-P) + X) :=
      (Homeomorph.addLeft (-P)).measurableEmbedding
    have hpre : (fun X : Plane ↦ (-P) + X) ⁻¹' K = T.closedInterior := by
      ext X
      simp only [mem_preimage, K, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [add_left_cancel hYX.symm], fun hX ↦ ⟨X, hX, rfl⟩⟩
    have hint_pre := hmp.setIntegral_preimage_emb hemb (fun y : Plane ↦ ‖y‖⁻¹) K
    rw [← hint_pre, hpre]
    refine setIntegral_congr_fun T.measurableSet_closedInterior fun X _ ↦ ?_
    congr 1
    abel_nf
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (K.indicator (fun y : Plane ↦ ‖y‖⁻¹)) hint_ind
  rw [finrank_euclideanSpace_fin] at hpolar
  have hray (u : sphere (0 : Plane) 1) :
      (∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • K.indicator (fun y : Plane ↦ ‖y‖⁻¹) (r • (u : Plane))) =
        Convex.radialFun K (u : Plane) := by
    set ρ : ℝ := Convex.radialFun K (u : Plane)
    have hρ_nonneg : 0 ≤ ρ := Convex.radialFun_nonneg K _
    have heq : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • K.indicator (fun y : Plane ↦ ‖y‖⁻¹)
        (r • (u : Plane))) ((Ioc 0 ρ).indicator (fun _ : ℝ ↦ (1 : ℝ))) (Ioi 0) := by
      intro r hr
      have hr_pos : 0 < r := hr
      dsimp only
      by_cases hle : r ≤ ρ
      · rw [indicator_of_mem ((smul_sphere_mem_iff_le_radialFun hK hstar u hr_pos).mpr hle),
          indicator_of_mem (⟨hr_pos, hle⟩ : r ∈ Ioc 0 ρ)]
        simp [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_eq_of_mem_sphere u,
          mul_inv_cancel₀ hr_pos.ne']
      · rw [indicator_of_notMem (mt (smul_sphere_mem_iff_le_radialFun hK hstar u hr_pos).mp hle),
          indicator_of_notMem (fun (h : r ∈ Ioc 0 ρ) ↦ hle h.2)]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
      Ioi_inter_Ioc_zero, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hρ_nonneg]
  simp_rw [hray] at hpolar
  rw [integral_toSphere_eq_intervalIntegral] at hpolar
  have hθ_eq : (fun θ : ℝ ↦ Convex.radialFun K (TauCeti.circleSphereHomeomorph θ : Plane)) =
      fun θ : ℝ ↦ rayRadius T P θ := by
    ext θ
    rw [circleSphereHomeomorph_coe_eq_dirVec, rayRadius_def]
  rw [hθ_eq] at hpolar
  rw [avgChordLen_eq_integral_two_pi T hP, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul,
    hpot_eq, hpolar]

end PolarIdentities

/-! ### Section 3: Ray-to-Side Integration and Theorem `thm:general` -/

section RayToSideAndGeneral

private lemma one_add_sin_div_cos_pos {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < (1 + Real.sin φ) / Real.cos φ := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hsin : -1 < Real.sin φ := by
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl hφ.2.le hφ.1
    simpa [Real.sin_neg] using this
  exact div_pos (by linarith) hcos

private lemma hasDerivAt_log_sec_add_tan {φ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ Real.log ((1 + Real.sin t) / Real.cos t)) (Real.cos φ)⁻¹ φ := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hφ).ne'
  have hpos : (1 + Real.sin φ) / Real.cos φ ≠ 0 := (one_add_sin_div_cos_pos hφ).ne'
  have hnum : HasDerivAt (fun t ↦ 1 + Real.sin t) (Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_add 1
  have hquot : HasDerivAt (fun t ↦ (1 + Real.sin t) / Real.cos t)
      ((Real.cos φ * Real.cos φ - (1 + Real.sin φ) * (-Real.sin φ)) / Real.cos φ ^ 2) φ :=
    hnum.div (Real.hasDerivAt_cos φ) hcos
  convert hquot.log hpos using 1
  have hid : Real.cos φ * Real.cos φ - (1 + Real.sin φ) * (-Real.sin φ) = 1 + Real.sin φ := by
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have h1s : 1 + Real.sin φ ≠ 0 := by
    have hcos_pos := Real.cos_pos_of_mem_Ioo hφ
    have : 0 < 1 + Real.sin φ := (div_pos_iff_of_pos_right hcos_pos).mp (one_add_sin_div_cos_pos hφ)
    exact this.ne'
  rw [hid]
  field_simp

/-- Integral of $\sec \varphi = (\cos \varphi)^{-1}$ over $[a, b] \subset (-\pi/2, \pi/2)$. -/
theorem integral_inv_cos {a b : ℝ} (ha : a ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hb : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∫ φ in a..b, (Real.cos φ)⁻¹ =
      Real.log ((1 + Real.sin b) / Real.cos b) - Real.log ((1 + Real.sin a) / Real.cos a) := by
  have hsub : uIcc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun φ hφ ↦ ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hφ.1, lt_of_le_of_lt hφ.2 (max_lt ha.2 hb.2)⟩
  have hderiv : ∀ φ ∈ uIcc a b,
      HasDerivAt (fun t ↦ Real.log ((1 + Real.sin t) / Real.cos t)) (Real.cos φ)⁻¹ φ :=
    fun φ hφ ↦ hasDerivAt_log_sec_add_tan (hsub hφ)
  have hint : IntervalIntegrable (fun φ ↦ (Real.cos φ)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable fun φ hφ ↦ ?_
    exact Real.continuous_cos.continuousAt.continuousWithinAt.inv₀
      (Real.cos_pos_of_mem_Ioo (hsub hφ)).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma one_add_cos_div_sin_eq_inv_tan_half {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    (1 + Real.cos x) / Real.sin x = (Real.tan (x / 2))⁻¹ := by
  have hsin_half : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
  have hcos_eq : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul (x / 2), mul_div_cancel₀ x two_ne_zero]
  have hsin_eq : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul (x / 2), mul_div_cancel₀ x two_ne_zero]
  rw [Real.tan_eq_sin_div_cos, inv_div, hcos_eq, hsin_eq]
  field_simp
  ring

private lemma one_sub_cos_div_sin_eq_tan_half {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    (1 - Real.cos x) / Real.sin x = Real.tan (x / 2) := by
  have hsin_half : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne'
  have hcos_eq : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul (x / 2), mul_div_cancel₀ x two_ne_zero]
  have hsin_eq : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    rw [← Real.sin_two_mul (x / 2), mul_div_cancel₀ x two_ne_zero]
  rw [Real.tan_eq_sin_div_cos, hcos_eq, hsin_eq]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

/-- Secant integral over $[\beta - \pi/2, \pi/2 - \gamma]$ for interior base angles
$\beta, \gamma \in (0, \pi)$:
$\int_{\beta - \pi/2}^{\pi/2 - \gamma} (\cos \varphi)^{-1}\,d\varphi
  = \log(\cot(\beta/2)\cot(\gamma/2))$. -/
theorem integral_inv_cos_baseAngles {β γ : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi) :
    ∫ φ in (β - Real.pi / 2)..(Real.pi / 2 - γ), (Real.cos φ)⁻¹ =
      Real.log ((Real.tan (β / 2))⁻¹ * (Real.tan (γ / 2))⁻¹) := by
  have ha : β - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hb : Real.pi / 2 - γ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  rw [integral_inv_cos ha hb, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two,
    Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    show 1 + -Real.cos β = 1 - Real.cos β by ring,
    one_sub_cos_div_sin_eq_tan_half hβ0 hβpi, one_add_cos_div_sin_eq_inv_tan_half hγ0 hγpi]
  have htanβ : 0 < Real.tan (β / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have htanγ : 0 < Real.tan (γ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  rw [Real.log_mul (inv_pos.mpr htanβ).ne' (inv_pos.mpr htanγ).ne',
    Real.log_inv, Real.log_inv]
  ring

private lemma inv_tan_half_sq_of_law_cos {a b c x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi)
    (hb : 0 < b) (hc : 0 < c) (htri2 : b < c + a) (htri3 : c < a + b)
    (hlaw : 2 * b * c * Real.cos x = b ^ 2 + c ^ 2 - a ^ 2) :
    (Real.tan (x / 2))⁻¹ ^ 2 =
      ((a + b + c) * (b + c - a)) / ((c + a - b) * (a + b - c)) := by
  have hsin_half : Real.sin (x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hcos_half : Real.cos (x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hcos_lt : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxpi.le hx0
  have h1m : 1 - Real.cos x ≠ 0 := by linarith
  have hcos_eq : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul (x / 2), mul_div_cancel₀ x two_ne_zero]
  have hcot_sq : (Real.tan (x / 2))⁻¹ ^ 2 = (1 + Real.cos x) / (1 - Real.cos x) := by
    have hnum : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by linarith
    have hden' : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [Real.tan_eq_sin_div_cos, inv_div, div_pow, hnum, hden']
    field_simp
  have hden : (c + a - b) * (a + b - c) ≠ 0 := by
    have : 0 < c + a - b := by linarith
    have : 0 < a + b - c := by linarith
    positivity
  rw [hcot_sq, div_eq_div_iff h1m hden]
  apply mul_right_cancel₀ (by positivity : 2 * b * c ≠ 0)
  calc (1 + Real.cos x) * ((c + a - b) * (a + b - c)) * (2 * b * c)
    _ = (2 * b * c + 2 * b * c * Real.cos x) * ((c + a - b) * (a + b - c)) := by ring
    _ = (2 * b * c + (b ^ 2 + c ^ 2 - a ^ 2)) * ((c + a - b) * (a + b - c)) := by rw [hlaw]
    _ = (a + b + c) * (b + c - a) * (2 * b * c - (b ^ 2 + c ^ 2 - a ^ 2)) := by ring
    _ = (a + b + c) * (b + c - a) * (2 * b * c - 2 * b * c * Real.cos x) := by rw [hlaw]
    _ = (a + b + c) * (b + c - a) * (1 - Real.cos x) * (2 * b * c) := by ring

private lemma dist_lt_dist_add_dist_of_not_collinear {p q r : Plane}
    (h : ¬Collinear ℝ ({p, q, r} : Set Plane)) :
    dist q r < dist p q + dist p r := by
  have h_qpr : ¬Collinear ℝ ({q, p, r} : Set Plane) := by
    have hset : ({q, p, r} : Set Plane) = {p, q, r} := by ext x; simp; tauto
    rwa [hset]
  have hpq : p ≠ q := fun hpq ↦ h (by simp [hpq, collinear_pair])
  have hpr : p ≠ r := fun hpr ↦ h (by simp [hpr, collinear_pair])
  have hang_pi : ∠ q p r < Real.pi := angle_lt_pi_of_not_collinear h_qpr
  have hcos_gt : -1 < Real.cos (∠ q p r) := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg q p r) le_rfl hang_pi
  have hlc := law_cos q p r
  rw [dist_comm q p, dist_comm r p] at hlc
  have h01 : 0 < dist p q := dist_pos.mpr hpq
  have h02 : 0 < dist p r := dist_pos.mpr hpr
  have hsq : dist q r ^ 2 < (dist p q + dist p r) ^ 2 := by
    have hprod := mul_lt_mul_of_pos_left hcos_gt (mul_pos h01 h02)
    rw [sq (dist q r), hlc]
    linarith [show (dist p q + dist p r) ^ 2 = dist p q * dist p q + dist p r * dist p r +
      2 * (dist p q * dist p r) by ring,
      show 2 * dist p q * dist p r * Real.cos (∠ q p r) =
        2 * (dist p q * dist p r * Real.cos (∠ q p r)) by ring]
  exact (sq_lt_sq₀ dist_nonneg (by positivity)).mp hsq

/-- Half-angle cotangent identity in any nondegenerate triangle $pqr$ with side lengths
$a = \mathrm{dist}(q, r)$, $b_1 = \mathrm{dist}(p, q)$, $c_1 = \mathrm{dist}(p, r)$ and base
angles $\beta = \angle pqr$, $\gamma = \angle prq$:
$\cot(\beta/2)\cot(\gamma/2) = \frac{b_1 + c_1 + a}{b_1 + c_1 - a}$. -/
theorem cot_half_mul_cot_half_eq {p q r : Plane} (h : ¬Collinear ℝ ({p, q, r} : Set Plane)) :
    (Real.tan (∠ p q r / 2))⁻¹ * (Real.tan (∠ p r q / 2))⁻¹ =
      (dist p q + dist p r + dist q r) / (dist p q + dist p r - dist q r) := by
  have h_prq : ¬Collinear ℝ ({p, r, q} : Set Plane) := by simpa [Set.pair_comm] using h
  have h_qpr : ¬Collinear ℝ ({q, p, r} : Set Plane) := by
    have hset : ({q, p, r} : Set Plane) = {p, q, r} := by ext x; simp; tauto
    rwa [hset]
  have h_rqp : ¬Collinear ℝ ({r, q, p} : Set Plane) := by
    have hset : ({r, q, p} : Set Plane) = {p, q, r} := by ext x; simp; tauto
    rwa [hset]
  have htri1 : dist q r < dist p q + dist p r := dist_lt_dist_add_dist_of_not_collinear h
  have htri2 : dist p q < dist p r + dist q r := by
    have := dist_lt_dist_add_dist_of_not_collinear h_rqp
    rw [dist_comm r p, dist_comm r q, dist_comm q p, add_comm] at this
    exact this
  have htri3 : dist p r < dist q r + dist p q := by
    have := dist_lt_dist_add_dist_of_not_collinear h_qpr
    rw [dist_comm q r, dist_comm q p, dist_comm r q, add_comm] at this
    exact this
  have ha_pos : 0 < dist q r := dist_pos.mpr (fun hqr ↦ h (by simp [hqr, collinear_pair]))
  have hb₁_pos : 0 < dist p q := dist_pos.mpr (fun hpq ↦ h (by simp [hpq, collinear_pair]))
  have hc₁_pos : 0 < dist p r := dist_pos.mpr (fun hpr ↦ h (by simp [hpr, collinear_pair]))
  have hβ0 : 0 < ∠ p q r := angle_pos_of_not_collinear h
  have hβpi : ∠ p q r < Real.pi := angle_lt_pi_of_not_collinear h
  have hγ0 : 0 < ∠ p r q := angle_pos_of_not_collinear h_prq
  have hγpi : ∠ p r q < Real.pi := angle_lt_pi_of_not_collinear h_prq
  have hlawβ : 2 * dist p q * dist q r * Real.cos (∠ p q r) =
      dist p q ^ 2 + dist q r ^ 2 - dist p r ^ 2 := by
    have hlc := law_cos p q r
    rw [dist_comm r q] at hlc
    linarith
  have hlawγ : 2 * dist p r * dist q r * Real.cos (∠ p r q) =
      dist p r ^ 2 + dist q r ^ 2 - dist p q ^ 2 := by
    have hlc := law_cos p r q
    linarith
  have hβ_sq := inv_tan_half_sq_of_law_cos hβ0 hβpi hb₁_pos ha_pos (by linarith) (by linarith) hlawβ
  have hγ_sq := inv_tan_half_sq_of_law_cos hγ0 hγpi hc₁_pos ha_pos (by linarith) (by linarith) hlawγ
  have hlhs_pos : 0 < (Real.tan (∠ p q r / 2))⁻¹ * (Real.tan (∠ p r q / 2))⁻¹ :=
    mul_pos (inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)))
      (inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)))
  have hrhs_pos : 0 < (dist p q + dist p r + dist q r) / (dist p q + dist p r - dist q r) := by
    have : 0 < dist p q + dist p r - dist q r := by linarith
    positivity
  refine (sq_eq_sq₀ hlhs_pos.le hrhs_pos.le).mp ?_
  calc ((Real.tan (∠ p q r / 2))⁻¹ * (Real.tan (∠ p r q / 2))⁻¹) ^ 2
    _ = (Real.tan (∠ p q r / 2))⁻¹ ^ 2 * (Real.tan (∠ p r q / 2))⁻¹ ^ 2 := by ring
    _ = (((dist p r + dist p q + dist q r) * (dist p q + dist q r - dist p r)) /
          ((dist q r + dist p r - dist p q) * (dist p r + dist p q - dist q r))) *
        (((dist p q + dist p r + dist q r) * (dist p r + dist q r - dist p q)) /
          ((dist q r + dist p q - dist p r) * (dist p q + dist p r - dist q r))) := by
      rw [hβ_sq, hγ_sq]
    _ = ((dist p q + dist p r + dist q r) / (dist p q + dist p r - dist q r)) ^ 2 := by
      have h1 : dist q r + dist p q - dist p r ≠ 0 := by linarith
      have h2 : dist p r + dist q r - dist p q ≠ 0 := by linarith
      have h2' : dist q r + dist p r - dist p q ≠ 0 := by linarith
      have h3 : dist p q + dist p r - dist q r ≠ 0 := by linarith
      have h3' : dist p r + dist p q - dist q r ≠ 0 := by linarith
      field_simp
      ring

private lemma dirVec_linear_comb {θ₁ θ₂ θ : ℝ} :
    Real.sin (θ₂ - θ₁) • dirVec θ =
      Real.sin (θ₂ - θ) • dirVec θ₁ + Real.sin (θ - θ₁) • dirVec θ₂ := by
  ext i
  fin_cases i
  · change Real.sin (θ₂ - θ₁) * dirVec θ 0 =
      Real.sin (θ₂ - θ) * dirVec θ₁ 0 + Real.sin (θ - θ₁) * dirVec θ₂ 0
    simp only [dirVec_apply_zero, Real.sin_sub]; ring
  · change Real.sin (θ₂ - θ₁) * dirVec θ 1 =
      Real.sin (θ₂ - θ) * dirVec θ₁ 1 + Real.sin (θ - θ₁) * dirVec θ₂ 1
    simp only [dirVec_apply_one, Real.sin_sub]; ring

private lemma inner_dirVec_eq_cos_sub (θ₀ θ : ℝ) :
    ⟪dirVec θ₀, dirVec θ⟫ = Real.cos (θ - θ₀) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dirVec_apply_zero, dirVec_apply_one,
    Real.cos_sub, mul_comm]

private lemma norm_vsub_orthogonalProjection_faceOpposite_pos (T : PlaneTriangle) (i : Fin 3) :
    0 < ‖T.points i -ᵥ ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)‖ := by
  rw [norm_pos_iff, vsub_ne_zero]
  intro heq
  have hmem : T.points i ∈ affineSpan ℝ (Set.range (T.faceOpposite i).points) := by
    rw [heq]; exact SetLike.coe_mem _
  rw [Simplex.range_faceOpposite_points, Set.compl_eq_univ_sdiff] at hmem
  exact T.independent.notMem_affineSpan_sdiff i Set.univ hmem

private lemma signedInfDist_pos_of_mem_interior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) (i : Fin 3) : 0 < T.signedInfDist i P := by
  rcases hP with ⟨w, hw, hw01, rfl⟩
  rw [T.signedInfDist_affineCombination i hw]
  exact mul_pos (hw01 i).1 (norm_vsub_orthogonalProjection_faceOpposite_pos T i)

private lemma signedInfDist_vadd_smul_eq (T : PlaneTriangle) (i : Fin 3) (P : Plane)
    (v : Plane) (r : ℝ) :
    T.signedInfDist i (r • v +ᵥ P) = T.signedInfDist i P + r * (T.signedInfDist i).linear v := by
  rw [ContinuousAffineMap.map_vadd, ContinuousLinearMap.map_smul, smul_eq_mul, add_comm]; rfl

private lemma signedInfDist_linear_eq_neg_inner_normal (T : PlaneTriangle) (i : Fin 3)
    {θ₀ : ℝ} (hn : dirVec θ₀ = NormedSpace.normalize
      (((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane) -ᵥ T.points i))
    (v : Plane) :
    (T.signedInfDist i).linear v = -⟪dirVec θ₀, v⟫ := by
  have hlin : (T.signedInfDist i).linear v =
      ⟪NormedSpace.normalize (T.points i -ᵥ
        ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)), v⟫ := by
    rw [Simplex.signedInfDist, AffineSubspace.signedInfDist, signedDist_apply_linear_apply,
      Simplex.orthogonalProjectionSpan]
    congr 3
    exact (orthogonalProjection_congr
      (congrArg (affineSpan ℝ) (Simplex.range_faceOpposite_points T i)) rfl).symm
  have hneg : NormedSpace.normalize (T.points i -ᵥ
      ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)) = -dirVec θ₀ := by
    rw [hn, ← NormedSpace.normalize_neg, neg_vsub_eq_vsub_rev]
  rw [hlin, hneg, inner_neg_left]

private lemma rayRadius_eq_signedInfDist_div_cos (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {θ θ₀ : ℝ}
    (hcone : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      dirVec θ = c₁ • (T.points j -ᵥ P) + c₂ • (T.points k -ᵥ P))
    (hn : dirVec θ₀ = NormedSpace.normalize
      (((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane) -ᵥ T.points i)) :
    rayRadius T P θ = T.signedInfDist i P / Real.cos (θ - θ₀) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hdir⟩ := hcone
  have hd_pos : 0 < T.signedInfDist i P := signedInfDist_pos_of_mem_interior T hP i
  have hlin_j : (T.signedInfDist i).linear (T.points j -ᵥ P) = -T.signedInfDist i P := by
    have h := signedInfDist_vadd_smul_eq T i P (T.points j -ᵥ P) 1
    rw [one_smul, vsub_vadd, T.signedInfDist_apply_of_ne hij.symm] at h; linarith
  have hlin_k : (T.signedInfDist i).linear (T.points k -ᵥ P) = -T.signedInfDist i P := by
    have h := signedInfDist_vadd_smul_eq T i P (T.points k -ᵥ P) 1
    rw [one_smul, vsub_vadd, T.signedInfDist_apply_of_ne hik.symm] at h; linarith
  have hinner_eq : ⟪dirVec θ₀, dirVec θ⟫ = -(T.signedInfDist i).linear (dirVec θ) := by
    rw [signedInfDist_linear_eq_neg_inner_normal T i hn (dirVec θ), neg_neg]
  have hcos_eq : Real.cos (θ - θ₀) = (c₁ + c₂) * T.signedInfDist i P := by
    rw [← inner_dirVec_eq_cos_sub, hinner_eq, hdir,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hlin_j, hlin_k]; ring
  have hcos_pos : 0 < Real.cos (θ - θ₀) := by rw [hcos_eq]; positivity
  set r₀ : ℝ := (c₁ + c₂)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (by linarith)
  have hr₀_eq : r₀ = T.signedInfDist i P / Real.cos (θ - θ₀) := by
    rw [hcos_eq, mul_comm (c₁ + c₂) (T.signedInfDist i P), ← div_div,
      div_self hd_pos.ne', one_div]
  rw [← hr₀_eq, rayRadius_def]
  have hK : IsCompact ((-P) +ᵥ T.closedInterior) := isCompact_vadd_closedInterior T P
  have h0 : (0 : Plane) ∈ (-P) +ᵥ T.closedInterior :=
    ⟨P, T.interior_subset_closedInterior hP, neg_add_cancel P⟩
  let u : Fin 3 → ℝ :=
    fun m ↦ if m = j then c₁ / (c₁ + c₂) else if m = k then c₂ / (c₁ + c₂) else 0
  have hu_off : ∀ m ∈ (Finset.univ : Finset (Fin 3)), m ∉ ({j, k} : Finset (Fin 3)) → u m = 0 := by
    intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [u, hm.1, hm.2]
  have hsum_u : ∑ m : Fin 3, u m = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin 3))) hu_off,
      Finset.sum_pair hjk]
    simp only [u, ↓reduceIte, hjk.symm]
    have : c₁ + c₂ ≠ 0 := by linarith
    field_simp
  have hu_mem : ∀ m : Fin 3, u m ∈ Icc (0 : ℝ) 1 := by
    intro m; dsimp only [u]; split_ifs
    · exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hpt : r₀ • dirVec θ +ᵥ P = Finset.univ.affineCombination ℝ T.points u := by
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ u T.points hsum_u P, Finset.weightedVSubOfPoint_apply]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin 3)))
      (fun m hm1 hm2 ↦ by rw [hu_off m hm1 hm2, zero_smul]), Finset.sum_pair hjk]
    simp only [u, ↓reduceIte, hjk.symm]
    rw [hdir, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hr₀_mem : r₀ • dirVec θ ∈ (-P) +ᵥ T.closedInterior := by
    refine ⟨r₀ • dirVec θ +ᵥ P, ?_, by simp [vadd_eq_add, add_comm]⟩
    rw [hpt, T.affineCombination_mem_closedInterior_iff hsum_u]; exact hu_mem
  refine le_antisymm (csSup_le ⟨0, le_rfl, by simpa using h0⟩ ?_)
    (le_csSup (Convex.bddAbove_radialSet hK (dirVec_ne_zero θ)) ⟨hr₀_pos.le, hr₀_mem⟩)
  rintro r ⟨_, hr_mem⟩
  by_contra hgt; push Not at hgt
  rcases hr_mem with ⟨X, hX, hXP⟩
  have hX_eq : X = r • dirVec θ +ᵥ P := by
    have := congrArg (· +ᵥ P) hXP
    simpa [vadd_eq_add, add_comm, add_left_comm] using this
  rcases hX with ⟨w', hw', hw'01, rfl⟩
  have hnonneg : 0 ≤ T.signedInfDist i (Finset.univ.affineCombination ℝ T.points w') := by
    rw [T.signedInfDist_affineCombination i hw']; exact mul_nonneg (hw'01 i).1 (norm_nonneg _)
  have hval : T.signedInfDist i (r • dirVec θ +ᵥ P) < 0 := by
    rw [signedInfDist_vadd_smul_eq,
      signedInfDist_linear_eq_neg_inner_normal T i hn (dirVec θ), inner_dirVec_eq_cos_sub,
      hcos_eq]
    have h1 : 1 < r * (c₁ + c₂) := by
      have := mul_lt_mul_of_pos_right hgt (by linarith : 0 < c₁ + c₂)
      rwa [inv_mul_cancel₀ (by linarith : c₁ + c₂ ≠ 0)] at this
    nlinarith
  rw [← hX_eq] at hval; linarith

/-- On the open angular sector facing side $BC$, where $\mathrm{dirVec}\,\theta$ is a positive
linear combination of $B - P$ and $C - P$ and $\mathrm{dirVec}\,\theta_0$ is the outward unit
normal to $BC$, the radial distance is $\rho_P(\theta) = d_a(P) / \cos(\theta - \theta_0)$. -/
theorem rayRadius_eq_distSideA_div_cos (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {θ θ₀ : ℝ}
    (hcone : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      dirVec θ = c₁ • (vertB T -ᵥ P) + c₂ • (vertC T -ᵥ P))
    (hn : dirVec θ₀ = NormedSpace.normalize
      (((T.faceOpposite 0).orthogonalProjectionSpan (T.points 0) : Plane) -ᵥ T.points 0)) :
    rayRadius T P θ = distSideA T P / Real.cos (θ - θ₀) := by
  have hd_pos : 0 < T.signedInfDist 0 P := signedInfDist_pos_of_mem_interior T hP 0
  rw [distSideA_def, abs_of_pos hd_pos, vertB_def, vertC_def] at *
  exact rayRadius_eq_signedInfDist_div_cos T hP (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) hcone hn

private def toComplex : Plane →ₗᵢ[ℝ] ℂ where
  toLinearMap :=
    { toFun := fun v ↦ (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  norm_map' := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    congr 1; simp [sq]

private lemma toComplex_dirVec (θ : ℝ) : toComplex (dirVec θ) = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I]; simp [toComplex, dirVec_apply_zero, dirVec_apply_one]

private lemma dirVec_arg_toComplex {v : Plane} :
    v = ‖v‖ • dirVec (Complex.arg (toComplex v)) := by
  apply toComplex.injective
  rw [map_smul, toComplex_dirVec, Complex.real_smul, ← toComplex.norm_map,
    Complex.norm_mul_exp_arg_mul_I]

private def orient (u w : Plane) : ℝ := u 0 * w 1 - u 1 * w 0

private lemma orient_dirVec (θ₁ θ₂ : ℝ) :
    orient (dirVec θ₁) (dirVec θ₂) = Real.sin (θ₂ - θ₁) := by
  simp [orient, dirVec_apply_zero, dirVec_apply_one, Real.sin_sub]; ring

private lemma orient_smul_left (c : ℝ) (u w : Plane) : orient (c • u) w = c * orient u w := by
  simp [orient]; ring

private lemma orient_smul_right (c : ℝ) (u w : Plane) : orient u (c • w) = c * orient u w := by
  simp [orient]; ring

private lemma orient_add_right (u w₁ w₂ : Plane) :
    orient u (w₁ + w₂) = orient u w₁ + orient u w₂ := by
  simp [orient]; ring

private lemma orient_swap (u w : Plane) : orient u w = -orient w u := by
  simp [orient]; ring

private lemma orient_div_complex_im (u w : Plane) :
    (toComplex w / toComplex u).im = orient u w / ‖u‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, toComplex.norm_map]
  simp only [toComplex, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, orient, div_eq_mul_inv]
  ring

private lemma image_compl_eq_pair (T : PlaneTriangle) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.points '' {i}ᶜ = {T.points j, T.points k} := by
  ext x
  simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, rfl⟩
    have htri : m = i ∨ m = j ∨ m = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all
    rcases htri with rfl | rfl | rfl
    · exact absurd rfl hm
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨j, hij.symm, rfl⟩
    · exact ⟨k, hik.symm, rfl⟩

private lemma not_collinear_interior_face (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({P, T.points j, T.points k} : Set Plane) := by
  intro hcol
  have hne : T.points j ≠ T.points k := T.independent.injective.ne hjk
  have hP_span : P ∈ affineSpan ℝ ({T.points j, T.points k} : Set Plane) :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  rw [← image_compl_eq_pair T hij hik hjk] at hP_span
  have h0 : T.signedInfDist i P = 0 := AffineSubspace.signedInfDist_apply_of_mem _ hP_span
  exact (signedInfDist_pos_of_mem_interior T hP i).ne' h0

private lemma orient_vsub_ne_zero (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orient (T.points j -ᵥ P) (T.points k -ᵥ P) ≠ 0 := by
  intro hor
  have hcol := not_collinear_interior_face T hP hij hik hjk
  apply hcol
  set u := T.points j -ᵥ P
  set w := T.points k -ᵥ P
  have hu0 : u ≠ 0 := by
    intro h0; apply hcol
    have : P = T.points j := (vsub_eq_zero_iff_eq.mp h0).symm
    simp [this, collinear_pair]
  have hlin : ∃ c : ℝ, w = c • u := by
    by_cases hu00 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro h1; apply hu0; ext m; fin_cases m <;> simp [hu00, h1]
      have hw00 : w 0 = 0 := by
        have hor' : u 0 * w 1 - u 1 * w 0 = 0 := hor
        rw [hu00, zero_mul, zero_sub, neg_eq_zero] at hor'
        exact (mul_eq_zero.mp hor').resolve_left hu1
      refine ⟨w 1 / u 1, ?_⟩
      ext m; fin_cases m <;> simp [hu00, hw00, div_mul_cancel₀ _ hu1]
    · refine ⟨w 0 / u 0, ?_⟩
      ext m; fin_cases m
      · simp [div_mul_cancel₀ _ hu00]
      · change w 1 = (w 0 / u 0) * u 1
        have hor' : u 0 * w 1 = u 1 * w 0 := sub_eq_zero.mp hor
        field_simp; linarith
  obtain ⟨c, hc⟩ := hlin
  have hmem : T.points k ∈ affineSpan ℝ ({P, T.points j} : Set Plane) := by
    have h1 : c • (T.points j -ᵥ P) +ᵥ P ∈ affineSpan ℝ ({P, T.points j} : Set Plane) :=
      AffineMap.lineMap_mem_affineSpan_pair c P (T.points j)
    have h2 : c • (T.points j -ᵥ P) +ᵥ P = T.points k := by
      change c • u +ᵥ P = T.points k; rw [← hc]; exact vsub_vadd (T.points k) P
    rwa [h2] at h1
  have hset : ({P, T.points j, T.points k} : Set Plane) = insert (T.points k) {P, T.points j} := by
    ext x; simp; tauto
  rw [hset]
  exact collinear_insert_of_mem_affineSpan_pair hmem

private lemma angle_sub_eq_of_sin_eq_cos {P Q R : Plane}
    (hcol : ¬Collinear ℝ ({P, Q, R} : Set Plane))
    {α β θ₀ : ℝ} (hα_θ₀ : α - θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hβ_θ₀ : β - θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hdiff : β - α = ∠ Q P R)
    (hsin_β : Real.sin (∠ P Q R) = Real.cos (α - θ₀))
    (hsin_γ : Real.sin (∠ P R Q) = Real.cos (β - θ₀)) :
    α - θ₀ = ∠ P Q R - Real.pi / 2 ∧ β - θ₀ = Real.pi / 2 - ∠ P R Q := by
  have hpq : P ≠ Q := fun h ↦ hcol (by simp [h, collinear_pair])
  have hcol_qpr : ¬Collinear ℝ ({Q, P, R} : Set Plane) := by
    have hset : ({Q, P, R} : Set Plane) = {P, Q, R} := by ext x; simp; tauto
    rwa [hset]
  have hα0 : 0 < ∠ Q P R := angle_pos_of_not_collinear hcol_qpr
  have hβ0 : 0 < ∠ P Q R := angle_pos_of_not_collinear hcol
  have hβpi : ∠ P Q R < Real.pi := angle_lt_pi_of_not_collinear hcol
  have hγ0 : 0 < ∠ P R Q := angle_pos_of_not_collinear (by simpa [Set.pair_comm] using hcol)
  have hγpi : ∠ P R Q < Real.pi :=
    angle_lt_pi_of_not_collinear (by simpa [Set.pair_comm] using hcol)
  have hsum : ∠ Q P R + ∠ P Q R + ∠ P R Q = Real.pi := by
    have h := angle_add_angle_add_angle_eq_pi (p₁ := P) (p₂ := Q) R hpq.symm
    rw [angle_comm Q R P, angle_comm R P Q] at h
    linarith
  have hcos_abs {x y : ℝ} (hx : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (hy : y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hcos : Real.cos x = Real.cos y) :
      x = y ∨ x = -y := by
    have h1 : |x| ∈ Icc 0 Real.pi := ⟨abs_nonneg x, by linarith [abs_lt.mpr hx, Real.pi_pos]⟩
    have h2 : |y| ∈ Icc 0 Real.pi := ⟨abs_nonneg y, by linarith [abs_lt.mpr hy, Real.pi_pos]⟩
    exact abs_eq_abs.mp (Real.injOn_cos h1 h2 (by simpa [Real.cos_abs] using hcos))
  have ha1 := hcos_abs (y := ∠ P Q R - Real.pi / 2) hα_θ₀ ⟨by linarith, by linarith⟩
    (by rw [Real.cos_sub_pi_div_two, hsin_β])
  have hb1 := hcos_abs (y := Real.pi / 2 - ∠ P R Q) hβ_θ₀ ⟨by linarith, by linarith⟩
    (by rw [Real.cos_pi_div_two_sub, hsin_γ])
  rcases ha1 with ha1 | ha1
  · exact ⟨ha1, by linarith⟩
  · rcases hb1 with hb1 | hb1 <;> exact ⟨by linarith, by linarith⟩

private lemma inner_sq_add_inner_sq_eq_norm_sq {a b : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (x : Plane) :
    ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  have ha' : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), one_pow] at h
    simpa [sq] using h
  have hb' : b 0 ^ 2 + b 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hb
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), one_pow] at h
    simpa [sq] using h
  have hab' : a 0 * b 0 + a 1 * b 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using hab
  have hdet_sq : (a 0 * b 1 - a 1 * b 0) ^ 2 = 1 := by nlinarith
  have hnorm_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  rw [hnorm_x]
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · have ha0 : a 0 = b 1 := by linear_combination -a 0 * hdet + b 1 * ha' - a 1 * hab'
    have ha1 : a 1 = -b 0 := by linear_combination -a 1 * hdet - b 0 * ha' + a 0 * hab'
    rw [ha0, ha1]; linear_combination (x 0 ^ 2 + x 1 ^ 2) * hb'
  · have ha0 : a 0 = -b 1 := by linear_combination a 0 * hdet - b 1 * ha' + a 1 * hab'
    have ha1 : a 1 = b 0 := by linear_combination a 1 * hdet + b 0 * ha' - a 0 * hab'
    rw [ha0, ha1]; linear_combination (x 0 ^ 2 + x 1 ^ 2) * hb'

private lemma dirVec_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    dirVec (θ + 2 * Real.pi * k) = dirVec θ := by
  apply toComplex.injective
  rw [toComplex_dirVec, toComplex_dirVec]
  push_cast
  rw [add_mul, Complex.exp_add]
  have hper : Complex.exp ((2 : ℂ) * Real.pi * (k : ℂ) * Complex.I) = 1 := by
    rw [show (2 : ℂ) * Real.pi * (k : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hper, mul_one]

private lemma exists_outward_normal_angle (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {α β : ℝ} (hαβ0 : 0 < β - α) (hαβpi : β - α < Real.pi)
    (hdir_α : dirVec α = NormedSpace.normalize (T.points j -ᵥ P))
    (hdir_β : dirVec β = NormedSpace.normalize (T.points k -ᵥ P)) :
    ∃ θ₀ : ℝ,
      dirVec θ₀ = NormedSpace.normalize
        (((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane) -ᵥ T.points i) ∧
      α - θ₀ = ∠ P (T.points j) (T.points k) - Real.pi / 2 ∧
      β - θ₀ = Real.pi / 2 - ∠ P (T.points k) (T.points j) := by
  have hd_pos : 0 < T.signedInfDist i P := signedInfDist_pos_of_mem_interior T hP i
  have hcol := not_collinear_interior_face T hP hij hik hjk
  have hPQ : 0 < dist P (T.points j) :=
    dist_pos.mpr (fun h ↦ hcol (by simp [h, collinear_pair]))
  have hPR : 0 < dist P (T.points k) :=
    dist_pos.mpr (fun h ↦ hcol (by simp [h, collinear_pair]))
  have hQR : 0 < dist (T.points j) (T.points k) :=
    dist_pos.mpr (T.independent.injective.ne hjk)
  let vnorm : Plane :=
    ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane) -ᵥ T.points i
  have hvnorm_ne : vnorm ≠ 0 := by
    intro h0
    have hpos := norm_vsub_orthogonalProjection_faceOpposite_pos T i
    have hv : T.points i -ᵥ
        ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane) = 0 := by
      rw [← neg_vsub_eq_vsub_rev]; exact neg_eq_zero.mpr h0
    rw [hv, norm_zero] at hpos; exact lt_irrefl 0 hpos
  let n : Plane := NormedSpace.normalize vnorm
  have hn_norm : ‖n‖ = 1 := NormedSpace.norm_normalize hvnorm_ne
  have hlin (v : Plane) : (T.signedInfDist i).linear v = -⟪n, v⟫ := by
    have hlin' : (T.signedInfDist i).linear v =
        ⟪NormedSpace.normalize (T.points i -ᵥ
          ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)), v⟫ := by
      rw [Simplex.signedInfDist, AffineSubspace.signedInfDist, signedDist_apply_linear_apply,
        Simplex.orthogonalProjectionSpan]
      congr 3
      exact (orthogonalProjection_congr
        (congrArg (affineSpan ℝ) (Simplex.range_faceOpposite_points T i)) rfl).symm
    have hneg : NormedSpace.normalize (T.points i -ᵥ
        ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)) = -n := by
      change NormedSpace.normalize (T.points i -ᵥ
          ((T.faceOpposite i).orthogonalProjectionSpan (T.points i) : Plane)) =
        -NormedSpace.normalize vnorm
      rw [← NormedSpace.normalize_neg, neg_vsub_eq_vsub_rev]
    rw [hlin', hneg, inner_neg_left]
  have hn_dot_vec {Vpt : Plane} (hV : T.signedInfDist i Vpt = 0) :
      ⟪n, Vpt -ᵥ P⟫ = T.signedInfDist i P := by
    have h := signedInfDist_vadd_smul_eq T i P (Vpt -ᵥ P) 1
    rw [one_smul, vsub_vadd, hV, hlin] at h
    linarith
  have hn_j : ⟪n, T.points j -ᵥ P⟫ = T.signedInfDist i P :=
    hn_dot_vec (T.signedInfDist_apply_of_ne hij.symm)
  have hn_k : ⟪n, T.points k -ᵥ P⟫ = T.signedInfDist i P :=
    hn_dot_vec (T.signedInfDist_apply_of_ne hik.symm)
  have hcos_α_eq : ⟪n, dirVec α⟫ = T.signedInfDist i P / dist P (T.points j) := by
    rw [hdir_α, NormedSpace.normalize, inner_smul_right, hn_j, ← dist_eq_norm_vsub, dist_comm,
      div_eq_inv_mul]
  have hcos_β_eq : ⟪n, dirVec β⟫ = T.signedInfDist i P / dist P (T.points k) := by
    rw [hdir_β, NormedSpace.normalize, inner_smul_right, hn_k, ← dist_eq_norm_vsub, dist_comm,
      div_eq_inv_mul]
  let θ₁ : ℝ := Complex.arg (toComplex n)
  have hn_dir₁ : dirVec θ₁ = n := by
    have h := dirVec_arg_toComplex (v := n)
    rw [hn_norm, one_smul] at h
    exact h.symm
  let m : ℤ := ⌊(α - θ₁ + Real.pi) / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ₁ + 2 * Real.pi * m
  have hn_dir₀ : dirVec θ₀ = n := by
    rw [show θ₀ = θ₁ + 2 * Real.pi * m from rfl, dirVec_add_int_mul_two_pi, hn_dir₁]
  have hcos_α_pos : 0 < Real.cos (α - θ₀) := by
    rw [← inner_dirVec_eq_cos_sub, hn_dir₀, hcos_α_eq]; positivity
  have hcos_β_pos : 0 < Real.cos (β - θ₀) := by
    rw [← inner_dirVec_eq_cos_sub, hn_dir₀, hcos_β_eq]; positivity
  have hα_range : α - θ₀ ∈ Ico (-Real.pi) Real.pi := by
    have hfl : (m : ℝ) ≤ (α - θ₁ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hlt : (α - θ₁ + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [le_div_iff₀ h2pi] at hfl
    rw [div_lt_iff₀ h2pi] at hlt
    exact ⟨by linarith [show θ₀ = θ₁ + 2 * Real.pi * m from rfl],
      by linarith [show θ₀ = θ₁ + 2 * Real.pi * m from rfl]⟩
  have hα_θ₀ : α - θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      have hmem : (α - θ₀) + Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hα_range.1], by linarith⟩
      have h := Real.cos_nonneg_of_mem_Icc hmem
      rw [Real.cos_add_pi] at h
      linarith
    · by_contra hle; push Not at hle
      have hmem : (α - θ₀) - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith [hα_range.2]⟩
      have h := Real.cos_nonneg_of_mem_Icc hmem
      rw [Real.cos_sub_pi] at h
      linarith
  have hβ_θ₀ : β - θ₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by linarith [hα_θ₀.1, hαβ0], ?_⟩
    by_contra hle; push Not at hle
    have hmem : (β - θ₀) - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith [hα_θ₀.2, hαβpi]⟩
    have h := Real.cos_nonneg_of_mem_Icc hmem
    rw [Real.cos_sub_pi] at h
    linarith
  have hdiff : β - α = ∠ (T.points j) P (T.points k) := by
    refine Real.injOn_cos ⟨hαβ0.le, hαβpi.le⟩
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_
    rw [← inner_dirVec_eq_cos_sub, hdir_α, hdir_β, NormedSpace.normalize, NormedSpace.normalize,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
      ← dist_eq_norm_vsub, dist_comm (T.points j) P,
      ← dist_eq_norm_vsub, dist_comm (T.points k) P]
    field_simp
  have hsin_helper {q r : Fin 3} (hiq : i ≠ q) (hir : i ≠ r) (hqr : q ≠ r)
      (hcol' : ¬Collinear ℝ ({P, T.points q, T.points r} : Set Plane))
      (hn_q : ⟪n, T.points q -ᵥ P⟫ = T.signedInfDist i P)
      (hn_r : ⟪n, T.points r -ᵥ P⟫ = T.signedInfDist i P) :
      Real.sin (∠ P (T.points q) (T.points r)) = T.signedInfDist i P / dist P (T.points q) := by
    have hPq : 0 < dist P (T.points q) := dist_pos.mpr (fun h ↦ hcol' (by simp [h, collinear_pair]))
    have hqr_pos : 0 < dist (T.points q) (T.points r) :=
      dist_pos.mpr (T.independent.injective.ne hqr)
    have hsin_pos : 0 < Real.sin (∠ P (T.points q) (T.points r)) :=
      Real.sin_pos_of_pos_of_lt_pi (angle_pos_of_not_collinear hcol')
        (angle_lt_pi_of_not_collinear hcol')
    have hrhs_pos : 0 < T.signedInfDist i P / dist P (T.points q) := div_pos hd_pos hPq
    refine (sq_eq_sq₀ hsin_pos.le hrhs_pos.le).mp ?_
    let e : Plane := NormedSpace.normalize (T.points r -ᵥ T.points q)
    have he_ne : T.points r -ᵥ T.points q ≠ 0 :=
      vsub_ne_zero.mpr (T.independent.injective.ne hqr.symm)
    have he_norm : ‖e‖ = 1 := NormedSpace.norm_normalize he_ne
    have hne_orth : ⟪n, e⟫ = 0 := by
      have hvsub : T.points r -ᵥ T.points q = (T.points r -ᵥ P) - (T.points q -ᵥ P) :=
        (vsub_sub_vsub_cancel_right (T.points r) (T.points q) P).symm
      rw [show e = NormedSpace.normalize (T.points r -ᵥ T.points q) from rfl,
        NormedSpace.normalize, inner_smul_right, hvsub, inner_sub_right, hn_r, hn_q, sub_self,
        mul_zero]
    have hpars := inner_sq_add_inner_sq_eq_norm_sq hn_norm he_norm hne_orth (P -ᵥ T.points q)
    have h1 : ⟪n, P -ᵥ T.points q⟫ = -T.signedInfDist i P := by
      rw [← neg_vsub_eq_vsub_rev, inner_neg_right, hn_q]
    have h2 : ⟪e, P -ᵥ T.points q⟫ =
        dist P (T.points q) * Real.cos (∠ P (T.points q) (T.points r)) := by
      rw [show e = NormedSpace.normalize (T.points r -ᵥ T.points q) from rfl,
        NormedSpace.normalize, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_comm, EuclideanGeometry.angle, InnerProductGeometry.cos_angle,
        ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, dist_comm (T.points r) (T.points q)]
      have : dist (T.points q) (T.points r) ≠ 0 := hqr_pos.ne'
      have : dist P (T.points q) ≠ 0 := hPq.ne'
      field_simp
    rw [h1, h2, ← dist_eq_norm_vsub] at hpars
    have hsin_sq : Real.sin (∠ P (T.points q) (T.points r)) ^ 2 =
        1 - Real.cos (∠ P (T.points q) (T.points r)) ^ 2 := Real.sin_sq _
    rw [hsin_sq, div_pow]
    have hPq_sq : dist P (T.points q) ^ 2 ≠ 0 := pow_ne_zero 2 hPq.ne'
    rw [eq_div_iff hPq_sq]
    nlinarith
  have hcol_ikj : ¬Collinear ℝ ({P, T.points k, T.points j} : Set Plane) := by
    simpa [Set.pair_comm] using hcol
  have hsin_β : Real.sin (∠ P (T.points j) (T.points k)) = Real.cos (α - θ₀) := by
    rw [hsin_helper hij hik hjk hcol hn_j hn_k, ← hcos_α_eq, ← hn_dir₀, inner_dirVec_eq_cos_sub]
  have hsin_γ : Real.sin (∠ P (T.points k) (T.points j)) = Real.cos (β - θ₀) := by
    rw [hsin_helper hik hij hjk.symm hcol_ikj hn_k hn_j, ← hcos_β_eq, ← hn_dir₀,
      inner_dirVec_eq_cos_sub]
  obtain ⟨ha_eq, hb_eq⟩ := angle_sub_eq_of_sin_eq_cos hcol hα_θ₀ hβ_θ₀ hdiff hsin_β hsin_γ
  exact ⟨θ₀, hn_dir₀, ha_eq, hb_eq⟩

private lemma integral_rayRadius_face_eq (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {α β : ℝ} (hαβ0 : 0 < β - α) (hαβpi : β - α < Real.pi)
    (hdir_α : dirVec α = NormedSpace.normalize (T.points j -ᵥ P))
    (hdir_β : dirVec β = NormedSpace.normalize (T.points k -ᵥ P)) :
    ∫ θ in α..β, rayRadius T P θ =
      T.signedInfDist i P * Real.log
        ((dist P (T.points j) + dist P (T.points k) + dist (T.points j) (T.points k)) /
          (dist P (T.points j) + dist P (T.points k) - dist (T.points j) (T.points k))) := by
  have hcol := not_collinear_interior_face T hP hij hik hjk
  have hPQ : 0 < dist P (T.points j) :=
    dist_pos.mpr (fun h ↦ hcol (by simp [h, collinear_pair]))
  have hPR : 0 < dist P (T.points k) :=
    dist_pos.mpr (fun h ↦ hcol (by simp [h, collinear_pair]))
  have hsin_αβ : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi hαβ0 hαβpi
  obtain ⟨θ₀, hdir_θ₀, hlim_a, hlim_b⟩ :=
    exists_outward_normal_angle T hP hij hik hjk hαβ0 hαβpi hdir_α hdir_β
  have hcongr :
      EqOn (rayRadius T P) (fun θ ↦ T.signedInfDist i P / Real.cos (θ - θ₀)) (Ioo α β) := by
    intro θ hθ
    have hsin1 : 0 < Real.sin (β - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    have hsin2 : 0 < Real.sin (θ - α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    refine rayRadius_eq_signedInfDist_div_cos T hP hij hik hjk ?_ hdir_θ₀
    refine ⟨(Real.sin (β - θ) / Real.sin (β - α)) * ‖T.points j -ᵥ P‖⁻¹,
      (Real.sin (θ - α) / Real.sin (β - α)) * ‖T.points k -ᵥ P‖⁻¹, ?_, ?_, ?_⟩
    · have : 0 < ‖T.points j -ᵥ P‖ := by rw [← dist_eq_norm_vsub, dist_comm]; exact hPQ
      positivity
    · have : 0 < ‖T.points k -ᵥ P‖ := by rw [← dist_eq_norm_vsub, dist_comm]; exact hPR
      positivity
    · have hcomb := congrArg ((Real.sin (β - α))⁻¹ • ·)
        (dirVec_linear_comb (θ₁ := α) (θ₂ := β) (θ := θ))
      rw [smul_smul, inv_mul_cancel₀ hsin_αβ.ne', one_smul, smul_add, smul_smul, smul_smul,
        hdir_α, hdir_β, NormedSpace.normalize, NormedSpace.normalize, smul_smul, smul_smul] at hcomb
      simpa only [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using hcomb
  have hαβ_le : α ≤ β := sub_nonneg.mp hαβ0.le
  have hint_eq : ∫ θ in α..β, rayRadius T P θ =
      ∫ θ in α..β, T.signedInfDist i P * (Real.cos (θ - θ₀))⁻¹ := by
    rw [intervalIntegral.integral_of_le hαβ_le, intervalIntegral.integral_of_le hαβ_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by
      have h := hcongr hθ
      exact h.trans (div_eq_mul_inv _ _)
  rw [hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun φ ↦ (Real.cos φ)⁻¹) θ₀,
    hlim_a, hlim_b,
    integral_inv_cos_baseAngles (angle_pos_of_not_collinear hcol)
      (angle_lt_pi_of_not_collinear hcol)
      (angle_pos_of_not_collinear (by simpa [Set.pair_comm] using hcol))
      (angle_lt_pi_of_not_collinear (by simpa [Set.pair_comm] using hcol)),
    cot_half_mul_cot_half_eq hcol]

private noncomputable def faceLogTerm (T : PlaneTriangle) (P : Plane) (i j k : Fin 3) : ℝ :=
  T.signedInfDist i P * Real.log
    ((dist P (T.points j) + dist P (T.points k) + dist (T.points j) (T.points k)) /
      (dist P (T.points j) + dist P (T.points k) - dist (T.points j) (T.points k)))

private lemma faceLogTerm_swap (T : PlaneTriangle) (P : Plane) (i j k : Fin 3) :
    faceLogTerm T P i j k = faceLogTerm T P i k j := by
  simp only [faceLogTerm, dist_comm (T.points j) (T.points k), add_comm (dist P (T.points j))]

private lemma integral_two_pi_rayRadius_of_ccw_order (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.interior) {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h12 : i₁ ≠ i₂) (h20 : i₂ ≠ i₀)
    (hor01 : 0 < orient (T.points i₀ -ᵥ P) (T.points i₁ -ᵥ P))
    (hor12 : 0 < orient (T.points i₁ -ᵥ P) (T.points i₂ -ᵥ P))
    (hor20 : 0 < orient (T.points i₂ -ᵥ P) (T.points i₀ -ᵥ P)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ =
      faceLogTerm T P i₂ i₀ i₁ + faceLogTerm T P i₀ i₁ i₂ + faceLogTerm T P i₁ i₂ i₀ := by
  set u₀ := T.points i₀ -ᵥ P
  set u₁ := T.points i₁ -ᵥ P
  set u₂ := T.points i₂ -ᵥ P
  have hu₀ : u₀ ≠ 0 := by intro h0; rw [h0] at hor01; simp [orient] at hor01
  have hu₁ : u₁ ≠ 0 := by intro h0; rw [h0] at hor01; simp [orient] at hor01
  have hu₂ : u₂ ≠ 0 := by intro h0; rw [h0] at hor12; simp [orient] at hor12
  let θ₀ := Complex.arg (toComplex u₀)
  let δ₁ := Complex.arg (toComplex u₁ / toComplex u₀)
  let δ₂ := Complex.arg (toComplex u₂ / toComplex u₀)
  have hδ₁_im : 0 < (toComplex u₁ / toComplex u₀).im := by
    rw [orient_div_complex_im]
    exact div_pos hor01 (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
  have hδ₂_im : (toComplex u₂ / toComplex u₀).im < 0 := by
    rw [orient_div_complex_im]
    have hor02 : orient u₀ u₂ < 0 := by rw [orient_swap]; linarith
    exact div_neg_of_neg_of_pos hor02 (sq_pos_of_pos (norm_pos_iff.mpr hu₀))
  have hδ₁_pos : 0 < δ₁ := by
    have hnn : 0 ≤ δ₁ := Complex.arg_nonneg_iff.mpr hδ₁_im.le
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have him0 := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have hδ₁_lt_pi : δ₁ < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ ?_
    have him0 := (Complex.arg_eq_pi_iff.mp hpi).2
    linarith
  have hδ₂_neg : δ₂ < 0 := Complex.arg_neg_iff.mpr hδ₂_im
  have hδ₂_gt_neg_pi : -Real.pi < δ₂ := Complex.neg_pi_lt_arg _
  set α₀ := θ₀
  set α₁ := θ₀ + δ₁
  set α₂ := θ₀ + δ₂ + 2 * Real.pi
  set α₃ := θ₀ + 2 * Real.pi
  have hdir₀ : dirVec α₀ = NormedSpace.normalize u₀ := by
    have h := dirVec_arg_toComplex (v := u₀)
    calc dirVec α₀ = (‖u₀‖⁻¹ * ‖u₀‖) • dirVec (toComplex u₀).arg := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀), one_smul]
      _ = ‖u₀‖⁻¹ • (‖u₀‖ • dirVec (toComplex u₀).arg) := by rw [smul_smul]
      _ = NormedSpace.normalize u₀ := by rw [← h, NormedSpace.normalize]
  have hdir_ratio {w : Plane} (hw : w ≠ 0) {δ : ℝ}
      (hδ : δ = Complex.arg (toComplex w / toComplex u₀)) :
      dirVec (θ₀ + δ) = NormedSpace.normalize w := by
    let zq := toComplex w / toComplex u₀
    have harg_zq : zq.arg = δ := hδ.symm
    have hu₀_c : toComplex u₀ ≠ 0 := by
      rw [ne_eq, ← norm_eq_zero, toComplex.norm_map]; exact norm_ne_zero_iff.mpr hu₀
    have hzq_norm : ‖zq‖ = ‖w‖ / ‖u₀‖ := by simp [zq, toComplex.norm_map]
    have hprod : toComplex w = toComplex (‖w‖ • dirVec (θ₀ + δ)) := by
      calc toComplex w = zq * toComplex u₀ := (div_mul_cancel₀ _ hu₀_c).symm
        _ = (↑‖zq‖ * Complex.exp (δ * Complex.I)) * (↑‖u₀‖ * Complex.exp (θ₀ * Complex.I)) := by
          rw [← harg_zq, Complex.norm_mul_exp_arg_mul_I zq, ← toComplex.norm_map u₀,
            Complex.norm_mul_exp_arg_mul_I (toComplex u₀)]
        _ = ↑(‖zq‖ * ‖u₀‖) * (Complex.exp (δ * Complex.I) * Complex.exp (θ₀ * Complex.I)) := by
          rw [Complex.ofReal_mul]; ring
        _ = ↑(‖zq‖ * ‖u₀‖) * Complex.exp (↑(θ₀ + δ) * Complex.I) := by
          rw [← Complex.exp_add, Complex.ofReal_add]
          congr 2; ring
        _ = ↑‖w‖ * Complex.exp (↑(θ₀ + δ) * Complex.I) := by
          rw [hzq_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu₀)]
        _ = toComplex (‖w‖ • dirVec (θ₀ + δ)) := by
          rw [map_smul, toComplex_dirVec, Complex.real_smul]
    have hw_eq : w = ‖w‖ • dirVec (θ₀ + δ) := toComplex.injective hprod
    calc dirVec (θ₀ + δ) = (‖w‖⁻¹ * ‖w‖) • dirVec (θ₀ + δ) := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
      _ = ‖w‖⁻¹ • (‖w‖ • dirVec (θ₀ + δ)) := by rw [smul_smul]
      _ = NormedSpace.normalize w := by rw [← hw_eq, NormedSpace.normalize]
  have hdir₁ : dirVec α₁ = NormedSpace.normalize u₁ := hdir_ratio hu₁ rfl
  have hdir₂ : dirVec α₂ = NormedSpace.normalize u₂ := by
    have hper : dirVec α₂ = dirVec (θ₀ + δ₂) := by
      simp only [α₂]; exact dirVec_add_two_pi (θ₀ + δ₂)
    rw [hper]
    exact hdir_ratio hu₂ rfl
  have hdir₃ : dirVec α₃ = NormedSpace.normalize u₀ := by
    simp only [α₃]; rw [dirVec_add_two_pi]; exact hdir₀
  have h12_pos : 0 < α₂ - α₁ := by simp only [α₁, α₂]; linarith
  have h12_lt_pi : α₂ - α₁ < Real.pi := by
    have hlt2pi : α₂ - α₁ < 2 * Real.pi := by simp only [α₁, α₂]; linarith
    have hsin_pos : 0 < Real.sin (α₂ - α₁) := by
      rw [← orient_dirVec, hdir₁, hdir₂, NormedSpace.normalize, NormedSpace.normalize,
        orient_smul_left, orient_smul_right]
      have : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
      have : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂
      positivity
    by_contra hle; push Not at hle
    have hsin_le : Real.sin (α₂ - α₁) ≤ 0 := by
      have h := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : α₂ - α₁ - 2 * Real.pi ≤ 0)
        (by linarith : -Real.pi ≤ α₂ - α₁ - 2 * Real.pi)
      rwa [Real.sin_sub_two_pi] at h
    linarith
  have hcont : Continuous (rayRadius T P) := continuous_rayRadius_of_mem_interior T hP
  have hper : Function.Periodic (rayRadius T P) (2 * Real.pi) := rayRadius_periodic T P
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ =
      ∫ θ in α₀..α₃, rayRadius T P θ := by
    simpa only [zero_add, α₀, α₃] using hper.intervalIntegral_add_eq 0 θ₀
  have hsplit1 : ∫ θ in α₀..α₃, rayRadius T P θ =
      (∫ θ in α₀..α₁, rayRadius T P θ) + ∫ θ in α₁..α₃, rayRadius T P θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable α₀ α₁) (hcont.intervalIntegrable α₁ α₃)).symm
  have hsplit2 : ∫ θ in α₁..α₃, rayRadius T P θ =
      (∫ θ in α₁..α₂, rayRadius T P θ) + ∫ θ in α₂..α₃, rayRadius T P θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable α₁ α₂) (hcont.intervalIntegrable α₂ α₃)).symm
  have hi₂ := integral_rayRadius_face_eq T hP h20 h12.symm h01
    (by dsimp only [α₀, α₁]; linarith) (by dsimp only [α₀, α₁]; linarith) hdir₀ hdir₁
  have hi₀ := integral_rayRadius_face_eq T hP h01 h20.symm h12
    h12_pos h12_lt_pi hdir₁ hdir₂
  have hi₁ := integral_rayRadius_face_eq T hP h12 h01.symm h20
    (by dsimp only [α₂, α₃]; linarith) (by dsimp only [α₂, α₃]; linarith) hdir₂ hdir₃
  rw [hshift, hsplit1, hsplit2, hi₂, hi₀, hi₁]
  simp only [faceLogTerm]
  ring

/-- Theorem `thm:general` (logarithmic form): for every interior point $P \in T$,
$M_T(P) = \frac{1}{\pi} \sum_{\mathrm{cyc}} d_a \log \frac{PB + PC + a}{PB + PC - a}$. -/
theorem avgChordLen_eq_sum_log (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    avgChordLen T P = Real.pi⁻¹ *
      (distSideA T P * Real.log
         ((dist P (vertB T) + dist P (vertC T) + sideA T) /
           (dist P (vertB T) + dist P (vertC T) - sideA T)) +
       distSideB T P * Real.log
         ((dist P (vertC T) + dist P (vertA T) + sideB T) /
           (dist P (vertC T) + dist P (vertA T) - sideB T)) +
       distSideC T P * Real.log
         ((dist P (vertA T) + dist P (vertB T) + sideC T) /
           (dist P (vertA T) + dist P (vertB T) - sideC T))) := by
  rw [avgChordLen_eq_integral_two_pi T (T.interior_subset_closedInterior hP)]
  congr 1
  have hd0 : distSideA T P = T.signedInfDist 0 P := by
    rw [distSideA_def, abs_of_pos (signedInfDist_pos_of_mem_interior T hP 0)]
  have hd1 : distSideB T P = T.signedInfDist 1 P := by
    rw [distSideB_def, abs_of_pos (signedInfDist_pos_of_mem_interior T hP 1)]
  have hd2 : distSideC T P = T.signedInfDist 2 P := by
    rw [distSideC_def, abs_of_pos (signedInfDist_pos_of_mem_interior T hP 2)]
  have hrhs :
      distSideA T P * Real.log
          ((dist P (vertB T) + dist P (vertC T) + sideA T) /
            (dist P (vertB T) + dist P (vertC T) - sideA T)) +
        distSideB T P * Real.log
          ((dist P (vertC T) + dist P (vertA T) + sideB T) /
            (dist P (vertC T) + dist P (vertA T) - sideB T)) +
        distSideC T P * Real.log
          ((dist P (vertA T) + dist P (vertB T) + sideC T) /
            (dist P (vertA T) + dist P (vertB T) - sideC T)) =
      faceLogTerm T P 2 0 1 + faceLogTerm T P 0 1 2 + faceLogTerm T P 1 2 0 := by
    rw [hd0, hd1, hd2, sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def]
    simp only [faceLogTerm]
    ring
  rw [hrhs]
  obtain ⟨w, hw, hw01, hP_comb⟩ := hP
  have hP_mem : P ∈ T.interior := ⟨w, hw, hw01, hP_comb⟩
  have hsum_vec :
      w 0 • (T.points 0 -ᵥ P) + w 1 • (T.points 1 -ᵥ P) + w 2 • (T.points 2 -ᵥ P) = 0 := by
    have h1 := Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ w T.points hw P
    rw [hP_comb, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at h1
    have h2 : (w 0 • (T.points 0 -ᵥ P) + w 1 • (T.points 1 -ᵥ P) + w 2 • (T.points 2 -ᵥ P)) + P =
        0 + P := by rw [vadd_eq_add] at h1; rw [← h1, zero_add]
    exact add_right_cancel h2
  have hor01_ne : orient (T.points 0 -ᵥ P) (T.points 1 -ᵥ P) ≠ 0 :=
    orient_vsub_ne_zero T hP_mem (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have hrel0 : w 1 * orient (T.points 0 -ᵥ P) (T.points 1 -ᵥ P) +
      w 2 * orient (T.points 0 -ᵥ P) (T.points 2 -ᵥ P) = 0 := by
    have h0 : orient (T.points 0 -ᵥ P) (w 0 • (T.points 0 -ᵥ P) +
        w 1 • (T.points 1 -ᵥ P) + w 2 • (T.points 2 -ᵥ P)) = 0 := by rw [hsum_vec]; simp [orient]
    have hself : orient (T.points 0 -ᵥ P) (T.points 0 -ᵥ P) = 0 := by simp [orient]; ring
    rw [orient_add_right, orient_add_right, orient_smul_right, orient_smul_right,
      orient_smul_right, hself] at h0
    linarith
  have hrel1 : w 0 * orient (T.points 1 -ᵥ P) (T.points 0 -ᵥ P) +
      w 2 * orient (T.points 1 -ᵥ P) (T.points 2 -ᵥ P) = 0 := by
    have h0 : orient (T.points 1 -ᵥ P) (w 0 • (T.points 0 -ᵥ P) +
        w 1 • (T.points 1 -ᵥ P) + w 2 • (T.points 2 -ᵥ P)) = 0 := by rw [hsum_vec]; simp [orient]
    have hself : orient (T.points 1 -ᵥ P) (T.points 1 -ᵥ P) = 0 := by simp [orient]; ring
    rw [orient_add_right, orient_add_right, orient_smul_right, orient_smul_right,
      orient_smul_right, hself] at h0
    linarith
  rcases hor01_ne.lt_or_gt with hlt | hgt
  · have hor02 : 0 < orient (T.points 0 -ᵥ P) (T.points 2 -ᵥ P) := by
      nlinarith [(hw01 1).1, (hw01 2).1]
    have hor10 : 0 < orient (T.points 1 -ᵥ P) (T.points 0 -ᵥ P) := by rw [orient_swap]; linarith
    have hor21 : 0 < orient (T.points 2 -ᵥ P) (T.points 1 -ᵥ P) := by
      rw [orient_swap]
      have hor12 : orient (T.points 1 -ᵥ P) (T.points 2 -ᵥ P) < 0 := by
        nlinarith [(hw01 0).1, (hw01 2).1]
      linarith
    rw [integral_two_pi_rayRadius_of_ccw_order T hP_mem (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 0) hor02 hor21 hor10,
      faceLogTerm_swap T P 1 0 2, faceLogTerm_swap T P 0 2 1, faceLogTerm_swap T P 2 1 0]
    ring
  · have hor20 : 0 < orient (T.points 2 -ᵥ P) (T.points 0 -ᵥ P) := by
      rw [orient_swap]
      have hor02 : orient (T.points 0 -ᵥ P) (T.points 2 -ᵥ P) < 0 := by
        nlinarith [(hw01 1).1, (hw01 2).1]
      linarith
    have hor12 : 0 < orient (T.points 1 -ᵥ P) (T.points 2 -ᵥ P) := by
      have hor10 : orient (T.points 1 -ᵥ P) (T.points 0 -ᵥ P) < 0 := by rw [orient_swap]; linarith
      nlinarith [(hw01 0).1, (hw01 2).1]
    exact integral_two_pi_rayRadius_of_ccw_order T hP_mem (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) hgt hor12 hor20

private lemma log_ratio_eq_two_mul_artanh {a s : ℝ} (ha : 0 < a) (has : a < s) :
    Real.log ((s + a) / (s - a)) = 2 * Real.artanh (a / s) := by
  have hs : 0 < s := ha.trans has
  rw [Real.artanh_eq_half_log ⟨by linarith [div_pos ha hs], (div_le_one hs).mpr has.le⟩]
  have heq : (1 + a / s) / (1 - a / s) = (s + a) / (s - a) := by
    have hs_ne : s ≠ 0 := hs.ne'
    have hsa_ne : s - a ≠ 0 := by linarith
    field_simp
  rw [heq]; ring

/-- Theorem `thm:general` (inverse hyperbolic tangent form): for every interior point $P \in T$,
$M_T(P) = \frac{2}{\pi} \sum_{\mathrm{cyc}} d_a \mathrm{artanh} \frac{a}{PB + PC}$. -/
theorem avgChordLen_eq_sum_artanh (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    avgChordLen T P = (2 / Real.pi) *
      (distSideA T P * Real.artanh (sideA T / (dist P (vertB T) + dist P (vertC T))) +
       distSideB T P * Real.artanh (sideB T / (dist P (vertC T) + dist P (vertA T))) +
       distSideC T P * Real.artanh (sideC T / (dist P (vertA T) + dist P (vertB T)))) := by
  have ha_lt : sideA T < dist P (vertB T) + dist P (vertC T) := by
    rw [sideA_def, vertB_def, vertC_def]
    exact dist_lt_dist_add_dist_of_not_collinear
      (not_collinear_interior_face T hP (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide))
  have hb_lt : sideB T < dist P (vertC T) + dist P (vertA T) := by
    rw [sideB_def, vertC_def, vertA_def]
    exact dist_lt_dist_add_dist_of_not_collinear
      (not_collinear_interior_face T hP (i := 1) (j := 2) (k := 0)
        (by decide) (by decide) (by decide))
  have hc_lt : sideC T < dist P (vertA T) + dist P (vertB T) := by
    rw [sideC_def, vertA_def, vertB_def]
    exact dist_lt_dist_add_dist_of_not_collinear
      (not_collinear_interior_face T hP (i := 2) (j := 0) (k := 1)
        (by decide) (by decide) (by decide))
  have ha_pos : 0 < sideA T := by
    rw [sideA_def, vertB_def, vertC_def, dist_pos]; exact T.independent.injective.ne (by decide)
  have hb_pos : 0 < sideB T := by
    rw [sideB_def, vertC_def, vertA_def, dist_pos]; exact T.independent.injective.ne (by decide)
  have hc_pos : 0 < sideC T := by
    rw [sideC_def, vertA_def, vertB_def, dist_pos]; exact T.independent.injective.ne (by decide)
  rw [avgChordLen_eq_sum_log T hP, log_ratio_eq_two_mul_artanh ha_pos ha_lt,
    log_ratio_eq_two_mul_artanh hb_pos hb_lt, log_ratio_eq_two_mul_artanh hc_pos hc_lt]
  ring

end RayToSideAndGeneral

end Papers.arxiv_2609_11370
