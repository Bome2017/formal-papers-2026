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
public import Papers.arxiv_2609_11370.TriangleGeometry
public import Papers.arxiv_2609_11370.RadialAndGeneral
public import Papers.arxiv_2609_11370.Symmetrization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Dual Quermassintegral Identity and Centroid Radial-Power Extremality

This module formalizes Section 7 of Stanley Rabinowitz, *Average Chord Lengths in a
Triangle* (`arXiv:2609.11370v1`), under standard Lean axioms.

## Main declarations

* `avgChordLen_eq_dualQuermass`: identity $M_T(P) = \frac{2}{\pi} \widetilde{W}_1(T - P)$
  relating the average chord length to Lutwak's first planar dual quermassintegral.
* `integral_rayRadius_rpow_eq`, `integral_rayRadius_rpow_le_area`,
  `integral_rayRadius_centroidPt_rpow_le`: polar radial-power identity, Hölder area bound, and
  extremality of the equilateral triangle for $\int_0^{2\pi} \rho_G(\theta)^q\,d\theta$ with
  $0 < q \le 2$.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 7.
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped ENNReal EuclideanGeometry Pointwise Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_11370

/-! ### Section 1: Dual Quermassintegral Connection -/

section DualQuermassConnection

private lemma integral_toSphere_eq_intervalIntegral (f : sphere (0 : Plane) 1 → ℝ) :
    ∫ u : sphere (0 : Plane) 1, f u ∂(volume : Measure Plane).toSphere =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (TauCeti.circleSphereHomeomorph θ) := by
  have huniv : ((volume : Measure Plane).toSphere univ).toReal = 2 * Real.pi := by
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      show (2 : ℝ) * Real.pi ^ ((2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) = 2 * Real.pi by
        norm_num [Real.Gamma_one], ENNReal.toReal_ofReal Real.two_pi_pos.le]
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

/-- Section 7 identity: for every point $P \in T$, the average chord length is related to
Lutwak's first planar dual quermassintegral of $T - P$ by
$M_T(P) = \frac{2}{\pi} \widetilde{W}_1(T - P)$. -/
theorem avgChordLen_eq_dualQuermass (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.closedInterior) :
    avgChordLen T P = (2 / Real.pi) * dualQuermass 1 ((-P) +ᵥ T.closedInterior) := by
  rw [dualQuermass_def, Convex.dualMixedVolume_def, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hfun : (fun u : sphere (0 : Plane) 1 ↦
      Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1 ^ ((2 : ℝ) - 1) *
        Convex.radialFun (closedBall (0 : Plane) 1) u.1 ^ ((2 : ℝ) - ((2 : ℝ) - 1))) =
      fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1 := by
    ext u; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Convex.radialFun_closedBall zero_le_one (norm_eq_of_mem_sphere u), Real.one_rpow, mul_one]
  rw [hfun, integral_toSphere_eq_intervalIntegral]
  have hθ : (fun θ : ℝ ↦
      Convex.radialFun ((-P) +ᵥ T.closedInterior) (TauCeti.circleSphereHomeomorph θ : Plane)) =
      fun θ : ℝ ↦ rayRadius T P θ := by
    ext θ; rw [circleSphereHomeomorph_coe_eq_dirVec, rayRadius_def]
  rw [hθ, avgChordLen_eq_integral_two_pi T hP]; ring

end DualQuermassConnection

/-! ### Section 2: Polar Radial-Power Identity and Hölder Area Bound -/

section RadialPowerAndHolder

private lemma ne_zero_of_mem_unit_sphere (u : sphere (0 : Plane) 1) : (u : Plane) ≠ 0 := by
  intro h0; have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma isCompact_vadd_closedInterior (T : PlaneTriangle) (P : Plane) :
    IsCompact ((-P) +ᵥ T.closedInterior) := T.isCompact_closedInterior.vadd (-P)

private lemma starConvex_vadd_closedInterior_of_mem (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) : StarConvex ℝ (0 : Plane) ((-P) +ᵥ T.closedInterior) := by
  have hconv : Convex ℝ ((-P) +ᵥ T.closedInterior) := by
    rw [← T.convexHull_eq_closedInterior]; exact (convex_convexHull ℝ _).vadd (-P)
  exact hconv.starConvex ⟨P, hP, neg_add_cancel P⟩

private lemma smul_sphere_mem_iff_le_radialFun {K : Set Plane} (hK : IsCompact K)
    (hstar : StarConvex ℝ (0 : Plane) K) (u : sphere (0 : Plane) 1) {r : ℝ} (hr : 0 < r) :
    r • (u : Plane) ∈ K ↔ r ≤ Convex.radialFun K (u : Plane) := by
  have h := Convex.mem_iff_norm_le_radialFun hK hstar
    (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u))
  rwa [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h

private lemma integrableOn_norm_rpow_compact {K : Set Plane} (hK : IsCompact K) {q : ℝ}
    (hq : 0 < q) : IntegrableOn (fun y : Plane ↦ ‖y‖ ^ (q - 2)) K volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  set R' : ℝ := max R 1; have hR' : 0 < R' + 1 := by positivity
  have hsub : K ⊆ ball (0 : Plane) (R' + 1) := fun y hy ↦ by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp (hR hy), le_max_left R 1]
  have hball : IntegrableOn (fun y : Plane ↦ ‖y‖ ^ (q - 2)) (ball (0 : Plane) (R' + 1)) volume := by
    have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
      (f := fun r : ℝ ↦ r ^ (q - 2)) (c := (0 : Plane)) (r := R' + 1)
    simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hiff
    rw [hiff]
    have hint1 : IntegrableOn (fun r : ℝ ↦ r ^ (q - 1)) (Ioo (0 : ℝ) (R' + 1)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hR'.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R' + 1)
          (r := q - 1) (by linarith))
    refine hint1.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    calc r ^ (q - 1) = r ^ ((1 : ℝ) + (q - 2)) := by ring_nf
      _ = r * r ^ (q - 2) := by rw [Real.rpow_add hr.1 1 (q - 2), Real.rpow_one]
  exact hball.mono_set hsub

private lemma setIntegral_vadd_eq (S : Set Plane) (hS : MeasurableSet S) (P : Plane)
    (f : Plane → ℝ) :
    (∫ z in (-P) +ᵥ S, f z) = ∫ X in S, f (X - P) := by
  have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure Plane) (-P)
  have hpre : (fun X : Plane ↦ (-P) + X) ⁻¹' ((-P) +ᵥ S) = S := by
    ext X; simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [add_left_cancel hYX.symm], fun hX ↦ ⟨X, hX, rfl⟩⟩
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.addLeft (-P)).measurableEmbedding f ((-P) +ᵥ S),
    hpre]
  exact setIntegral_congr_fun hS fun X _ ↦ by congr 1; abel_nf

/-- Section 7 polar radial-power identity: for every interior point $P \in T$ and $q > 0$,
$\int_0^{2\pi} \rho_P(\theta)^q\,d\theta = q \int_T \|X - P\|^{q - 2}\,dA(X)$. -/
theorem integral_rayRadius_rpow_eq (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior)
    {q : ℝ} (hq : 0 < q) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ ^ q =
      q * ∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2) := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  have hK : IsCompact K := isCompact_vadd_closedInterior T P
  have hstar := starConvex_vadd_closedInterior_of_mem T (T.interior_subset_closedInterior hP)
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hint_ind : Integrable (K.indicator (fun y : Plane ↦ ‖y‖ ^ (q - 2))) volume :=
    (integrableOn_norm_rpow_compact hK hq).integrable_indicator hK_meas
  have hint_eq : (∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2)) =
      ∫ y, K.indicator (fun y : Plane ↦ ‖y‖ ^ (q - 2)) y ∂volume := by
    rw [integral_indicator hK_meas,
      setIntegral_vadd_eq T.closedInterior T.isCompact_closedInterior.isClosed.measurableSet]
  have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi
    (K.indicator (fun y : Plane ↦ ‖y‖ ^ (q - 2))) hint_ind
  rw [finrank_euclideanSpace_fin] at hpolar
  have hray (u : sphere (0 : Plane) 1) :
      (∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • K.indicator (fun y : Plane ↦ ‖y‖ ^ (q - 2))
        (r • (u : Plane))) = Convex.radialFun K (u : Plane) ^ q / q := by
    set ρ : ℝ := Convex.radialFun K (u : Plane)
    have hρ_nonneg : 0 ≤ ρ := Convex.radialFun_nonneg K _
    have heq : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • K.indicator (fun y : Plane ↦ ‖y‖ ^ (q - 2))
        (r • (u : Plane))) ((Ioc 0 ρ).indicator (fun r : ℝ ↦ r ^ (q - 1))) (Ioi 0) := by
      intro r hr; dsimp only
      by_cases hle : r ≤ ρ
      · rw [indicator_of_mem ((smul_sphere_mem_iff_le_radialFun hK hstar u hr).mpr hle),
          indicator_of_mem (⟨hr, hle⟩ : r ∈ Ioc 0 ρ)]
        simp only [Nat.reduceSub, pow_one, smul_eq_mul, norm_smul,
          Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
        calc r * r ^ (q - 2) = r ^ (1 : ℝ) * r ^ (q - 2) := by rw [Real.rpow_one]
          _ = r ^ ((1 : ℝ) + (q - 2)) := (Real.rpow_add hr 1 (q - 2)).symm
          _ = r ^ (q - 1) := by ring_nf
      · rw [indicator_of_notMem (mt (smul_sphere_mem_iff_le_radialFun hK hstar u hr).mp hle),
          indicator_of_notMem (fun (h : r ∈ Ioc 0 ρ) ↦ hle h.2), smul_zero]
    have hinter : Ioi (0 : ℝ) ∩ Ioc 0 ρ = Ioc 0 ρ := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc,
      hinter, ← intervalIntegral.integral_of_le hρ_nonneg,
      integral_rpow (Or.inl (by linarith : -1 < q - 1)),
      Real.zero_rpow (by linarith : q - 1 + 1 ≠ 0), sub_zero, show q - 1 + 1 = q by ring]
  simp_rw [hray] at hpolar; rw [integral_toSphere_eq_intervalIntegral] at hpolar
  have hθ_eq : (fun θ : ℝ ↦
      Convex.radialFun K (TauCeti.circleSphereHomeomorph θ : Plane) ^ q / q) =
      fun θ : ℝ ↦ rayRadius T P θ ^ q / q := by
    ext θ; rw [circleSphereHomeomorph_coe_eq_dirVec, rayRadius_def]
  rw [hθ_eq, intervalIntegral.integral_div] at hpolar
  rw [hint_eq, hpolar, mul_div_cancel₀ _ hq.ne']

private lemma measurable_rayRadius_of_mem_closedInterior (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) : Measurable (rayRadius T P) := by
  have hK := isCompact_vadd_closedInterior T P
  have hstar := starConvex_vadd_closedInterior_of_mem T hP
  have h0 : (0 : Plane) ∈ (-P) +ᵥ T.closedInterior := ⟨P, hP, neg_add_cancel P⟩
  have hmeas_sph : Measurable (fun u : sphere (0 : Plane) 1 ↦
      Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) := by
    refine measurable_of_Ici fun c ↦ IsClosed.measurableSet ?_
    rcases le_or_gt c 0 with hc | hc
    · have huniv : (fun u : sphere (0 : Plane) 1 ↦
          Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) ⁻¹' Ici c = Set.univ :=
        eq_univ_of_forall fun u ↦ hc.trans (Convex.radialFun_nonneg _ u.1)
      rw [huniv]; exact isClosed_univ
    · have heq : (fun u : sphere (0 : Plane) 1 ↦
          Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) ⁻¹' Ici c =
          {u : sphere (0 : Plane) 1 | c • u.1 ∈ (-P) +ᵥ T.closedInterior} := by
        ext u; simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
        exact (Convex.smul_mem_iff_le_radialFun hK hstar h0
          (ne_zero_of_mem_unit_sphere u) hc.le).symm
      rw [heq]; exact hK.isClosed.preimage ((continuous_const :
        Continuous fun _ : sphere (0 : Plane) 1 ↦ c).smul continuous_subtype_val)
  have hfun : rayRadius T P =
      (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun ((-P) +ᵥ T.closedInterior) u.1) ∘
        fun θ : ℝ ↦ (⟨dirVec θ, mem_sphere_zero_iff_norm.mpr (norm_dirVec θ)⟩ :
          sphere (0 : Plane) 1) := by ext θ; rw [rayRadius_def]; rfl
  rw [hfun]; exact hmeas_sph.comp continuous_dirVec_sphere.measurable

private lemma rayRadius_le_bound (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.closedInterior) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, rayRadius T P θ ≤ M := by
  have hK := isCompact_vadd_closedInterior T P
  have h0 : (0 : Plane) ∈ (-P) +ᵥ T.closedInterior := ⟨P, hP, neg_add_cancel P⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  refine ⟨max R 0, le_max_right R 0, fun θ ↦ ?_⟩
  rw [rayRadius_def]
  have hmem := hR (Convex.radialFun_smul_mem hK h0 (dirVec_ne_zero θ))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _),
    norm_dirVec, mul_one] at hmem
  exact hmem.trans (le_max_left R 0)

/-- Section 7 Hölder area bound: for every point $P \in T$ and $0 < q \le 2$,
$\int_0^{2\pi} \rho_P(\theta)^q\,d\theta \le (2\pi)^{1 - q/2} (2\Delta)^{q/2}$. -/
theorem integral_rayRadius_rpow_le_area (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.closedInterior) {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ ^ q ≤
      (2 * Real.pi) ^ (1 - q / 2) * (2 * area T) ^ (q / 2) := by
  rcases eq_or_lt_of_le hq2 with rfl | hq_lt
  · rw [show (fun θ : ℝ ↦ rayRadius T P θ ^ (2 : ℝ)) = fun θ : ℝ ↦ rayRadius T P θ ^ 2 by
        ext θ; exact Real.rpow_two _,
      integral_rayRadius_sq_eq_two_mul_area T hP, show (1 : ℝ) - 2 / 2 = 0 by norm_num,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_zero, Real.rpow_one, one_mul]
  · set p' : ℝ := 2 / q; set q' : ℝ := 2 / (2 - q)
    have hp'_gt : 1 < p' := by dsimp [p']; rw [one_lt_div hq0]; exact hq_lt
    have hq'_gt : 1 < q' := by dsimp [q']; rw [one_lt_div (by linarith)]; linarith
    have hconj : p'.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]; refine ⟨hp'_gt, ?_⟩
      dsimp [p', q']; have hq_ne : q ≠ 0 := hq0.ne'; have h2q_ne : 2 - q ≠ 0 := by linarith
      field_simp; ring
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    let f : ℝ → ℝ := fun θ ↦ rayRadius T P θ ^ q; let g : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    obtain ⟨M, _, hM⟩ := rayRadius_le_bound T hP
    have hfin : IsFiniteMeasure μ := ⟨by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top⟩
    have hf_memLp : MemLp f (ENNReal.ofReal p') μ := MemLp.of_bound
      ((measurable_rayRadius_of_mem_closedInterior T hP).pow_const q).aestronglyMeasurable (M ^ q)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (rayRadius_nonneg T P θ) q)]
        exact Real.rpow_le_rpow (rayRadius_nonneg T P θ) (hM θ) hq0.le)
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (ae_of_all _ fun θ ↦ Real.rpow_nonneg (rayRadius_nonneg T P θ) q)
      (ae_of_all _ fun _ ↦ zero_le_one) hf_memLp (memLp_const (1 : ℝ))
    have hfg_eq : (∫ θ, f θ * g θ ∂μ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ ^ q := by
      simp only [f, g, mul_one, μ, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hfp'_eq : (∫ θ, f θ ^ p' ∂μ) = 2 * area T := by
      have hpow : (fun θ : ℝ ↦ f θ ^ p') = fun θ : ℝ ↦ rayRadius T P θ ^ 2 := by
        ext θ; dsimp [f, p']
        rw [← Real.rpow_mul (rayRadius_nonneg T P θ), mul_div_cancel₀ 2 hq0.ne', Real.rpow_two]
      rw [hpow]; change ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), rayRadius T P θ ^ 2 = 2 * area T
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_rayRadius_sq_eq_two_mul_area T hP]
    have hgq'_eq : (∫ θ, g θ ^ q' ∂μ) = 2 * Real.pi := by
      simp only [g, Real.one_rpow, μ, integral_const, MeasurableSet.univ,
        Measure.restrict_apply, univ_inter, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_one]
    rw [hfg_eq, hfp'_eq, hgq'_eq, show 1 / p' = q / 2 by dsimp [p']; rw [one_div_div],
      show 1 / q' = 1 - q / 2 by dsimp [q']; rw [one_div_div]; ring,
      mul_comm ((2 * area T) ^ (q / 2)) ((2 * Real.pi) ^ (1 - q / 2))] at hholder
    exact hholder

end RadialPowerAndHolder

/-! ### Section 3: Centroid Radial-Power Maximization by the Equilateral Triangle -/

section CentroidRadialPowerExtremality

private lemma affineCombination_fin3_eq (p : Fin 3 → Plane) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ p w = w 0 • p 0 + w 1 • p 1 + w 2 • p 2 := by
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]

private lemma rpow_add_sq_interval_le {r m ρ α : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hα : α < 0) :
    (∫ t in Ioo (m - ρ) (m + ρ), (r ^ 2 + t ^ 2) ^ α) ≤
      ∫ t in Ioo (-ρ) ρ, (r ^ 2 + t ^ 2) ^ α := by
  let g : ℝ → ℝ := fun t ↦ (r ^ 2 + t ^ 2) ^ α; let h : ℝ → ℝ := fun t ↦ g t - g ρ
  have hg_cont : Continuous g := (continuous_const.add (continuous_id.pow 2)).rpow_const
    fun t ↦ Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg t)).ne'
  have hi (a b : ℝ) : Integrable ((Ioo a b).indicator h) volume :=
    ((hg_cont.sub continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hpt : (Ioo (m - ρ) (m + ρ)).indicator h ≤ (Ioo (-ρ) ρ).indicator h := by
    intro t; dsimp [h]
    by_cases h1 : t ∈ Ioo (m - ρ) (m + ρ) <;> by_cases h2 : t ∈ Ioo (-ρ) ρ
    · simp [h1, h2]
    · simp only [indicator_of_mem h1, indicator_of_notMem h2, mem_Ioo, not_and_or, not_lt] at h2 ⊢
      have habs : ρ ≤ |t| := h2.elim (fun _ ↦ le_abs.mpr (Or.inr (by linarith)))
        (fun h' ↦ le_abs.mpr (Or.inl h'))
      have hsq : ρ ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_pos hρ])
      exact sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hα.le)
    · simp only [indicator_of_notMem h1, indicator_of_mem h2]
      have hsq : t ^ 2 ≤ ρ ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_pos hρ]; exact (abs_lt.mpr h2).le)
      exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hα.le)
    · simp [h1, h2]
  have heval (a b : ℝ) (hab : b - a = 2 * ρ) :
      (∫ t, (Ioo a b).indicator h t) = (∫ t in Ioo a b, g t) - (2 * ρ) * g ρ := by
    rw [integral_indicator measurableSet_Ioo]; dsimp [h]
    rw [integral_sub (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by simp)), setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Ioo, hab, ENNReal.toReal_ofReal (by positivity)]
  have hineq := integral_mono (hi (m - ρ) (m + ρ)) (hi (-ρ) ρ) hpt
  rw [heval (m - ρ) (m + ρ) (by ring), heval (-ρ) ρ (by ring)] at hineq; linarith

private lemma volume_closedInterior_sdiff_interior_eq_zero (T : PlaneTriangle) :
    volume (T.closedInterior \ T.interior) = 0 := by
  rw [T.closedInterior_sdiff_interior, measure_iUnion_null_iff]; intro i
  refine measure_mono_null (T.faceOpposite i).closedInterior_subset_affineSpan ?_
  have hlt : Module.finrank ℝ (affineSpan ℝ (Set.range (T.faceOpposite i).points)).direction <
      Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin, direction_affineSpan]
    exact lt_of_le_of_lt
      (finrank_vectorSpan_range_le ℝ (T.faceOpposite i).points (n := 1) (by simp)) (by simp)
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  rw [htop, AffineSubspace.direction_top, finrank_top] at hlt; exact lt_irrefl _ hlt

private lemma isOpen_interior_triangle (T : PlaneTriangle) : IsOpen T.interior :=
  interior_closedInterior_eq_interior T ▸ isOpen_interior

private lemma vadd_set_eq_image_vaddConst (P : Plane) (S : Set Plane) :
    (-P) +ᵥ S = (Homeomorph.vaddConst (-P)) '' S := by
  ext z; simp only [mem_vadd_set, Homeomorph.vaddConst_apply, vadd_eq_add, mem_image]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, add_comm w (-P) ▸ h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨w, hw, add_comm (-P) w ▸ h⟩⟩

private lemma measurableSet_vadd_interior (T : PlaneTriangle) (P : Plane) :
    MeasurableSet ((-P) +ᵥ T.interior) := by
  rw [vadd_set_eq_image_vaddConst]
  exact (Homeomorph.vaddConst (-P)).measurableEmbedding.measurableSet_image.mpr
    (isOpen_interior_triangle T).measurableSet

private lemma rpow_potential_eq_lintegral_vadd_interior (T : PlaneTriangle) (P : Plane)
    {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2)) =
      ∫⁻ z in (-P) +ᵥ T.interior, ENNReal.ofReal (‖z‖ ^ (q - 2)) := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior; let U : Set Plane := (-P) +ᵥ T.interior
  have hsub : U ⊆ K := vadd_set_mono T.interior_subset_closedInterior
  have hint_U : IntegrableOn (fun z : Plane ↦ ‖z‖ ^ (q - 2)) U volume :=
    (integrableOn_norm_rpow_compact (isCompact_vadd_closedInterior T P) hq).mono_set hsub
  have hpot : (∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2)) = ∫ z in K, ‖z‖ ^ (q - 2) :=
    (setIntegral_vadd_eq T.closedInterior T.isCompact_closedInterior.isClosed.measurableSet P
      (fun z ↦ ‖z‖ ^ (q - 2))).symm
  have hdiff : K \ U = (-P) +ᵥ (T.closedInterior \ T.interior) := by
    ext z; simp only [mem_sdiff, K, U, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨⟨X, hX, h1⟩, h2⟩ ↦ ⟨X, ⟨hX, fun hXi ↦ h2 ⟨X, hXi, h1⟩⟩, h1⟩,
      fun ⟨X, ⟨hX, hXi⟩, h1⟩ ↦ ⟨⟨X, hX, h1⟩, fun ⟨Y, hYi, h2⟩ ↦
        hXi (by rwa [add_left_cancel (h1.trans h2.symm)])⟩⟩
  have hae_KU : K =ᵐ[volume] U := ae_eq_set.mpr
    ⟨by rw [hdiff, MeasureTheory.measure_vadd, volume_closedInterior_sdiff_interior_eq_zero],
     measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩
  rw [hpot, setIntegral_congr_set hae_KU, ofReal_integral_eq_lintegral_ofReal hint_U
    (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg z) _)]

private lemma lintegral_rpow_line_eq_ofReal (u : Plane) (hu : ‖u‖ = 1) (y : (ℝ ∙ u)ᗮ)
    (hy0 : y ≠ 0) (W : Set Plane) (a b q : ℝ)
    (hsec : {t : ℝ | (y : Plane) + t • u ∈ W} = Ioo a b) :
    (∫⁻ t : ℝ, W.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (q - 2))) ((y : Plane) + t • u)) =
      ENNReal.ofReal (∫ t in Ioo a b, (‖y‖ ^ 2 + t ^ 2) ^ ((q - 2) / 2)) := by
  have heq : (fun t : ℝ ↦
      W.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (q - 2))) ((y : Plane) + t • u)) =
      {t : ℝ | (y : Plane) + t • u ∈ W}.indicator
        (fun t ↦ ENNReal.ofReal ((‖y‖ ^ 2 + t ^ 2) ^ ((q - 2) / 2))) := by
    ext t; by_cases ht : (y : Plane) + t • u ∈ W
    · have hrpow : ‖(y : Plane) + t • u‖ ^ (q - 2) = (‖y‖ ^ 2 + t ^ 2) ^ ((q - 2) / 2) := by
        calc ‖(y : Plane) + t • u‖ ^ (q - 2)
          _ = (‖(y : Plane) + t • u‖ ^ (2 : ℝ)) ^ ((q - 2) / 2) := by
              rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
          _ = (‖y‖ ^ 2 + t ^ 2) ^ ((q - 2) / 2) := by
              rw [Real.rpow_two, TauCeti.norm_add_smul_sq u hu y t]
      simp [ht, hrpow]
    · simp [ht]
  rw [heq, hsec, lintegral_indicator measurableSet_Ioo]
  refine (ofReal_integral_eq_lintegral_ofReal ?_
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) _)).symm
  have hcont : Continuous fun t : ℝ ↦ (‖y‖ ^ 2 + t ^ 2) ^ ((q - 2) / 2) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun t ↦ Or.inl
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hy0)) (sq_nonneg t)).ne'
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma rpow_potential_symmTriangleA_ge (T : PlaneTriangle) (P : Plane)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    (∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2)) ≤
      ∫ X in (symmTriangleA T P).closedInterior, ‖X - P‖ ^ (q - 2) := by
  rcases eq_or_lt_of_le hq2 with rfl | hq_lt
  · rw [show (fun X : Plane ↦ ‖X - P‖ ^ ((2 : ℝ) - 2)) = fun _ ↦ (1 : ℝ) by
        ext X; rw [sub_self, Real.rpow_zero],
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← T.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      ← (symmTriangleA T P).volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      ← area_def, ← area_def, area_symmTriangleA]
  · let u := unitBC T; let hu := norm_unitBC T
    let U : Set Plane := (-P) +ᵥ T.interior
    let U' : Set Plane := (-P) +ᵥ (symmTriangleA T P).interior
    have hU_meas : NullMeasurableSet U volume :=
      (measurableSet_vadd_interior T P).nullMeasurableSet
    have hU'_eq : U' = TauCeti.steinerSymmetrization u hu U := vadd_interior_symmTriangleA T P
    have hU'_meas : NullMeasurableSet U' volume := by
      rw [hU'_eq]; exact TauCeti.nullMeasurableSet_steinerSymmetrization u hu hU_meas
    let m (W : Set Plane) (y : (ℝ ∙ u)ᗮ) : ℝ≥0∞ :=
      ∫⁻ t : ℝ, W.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (q - 2))) ((y : Plane) + t • u)
    have hformula (W : Set Plane) (hW : NullMeasurableSet W volume) :
        (∫⁻ z in W, ENNReal.ofReal (‖z‖ ^ (q - 2))) = ∫⁻ y, m W y := by
      rw [← lintegral_indicator₀ hW]; exact TauCeti.lintegral_eq_lintegral_lintegral_line u hu
        (((continuous_norm.measurable.pow_const (q - 2)).ennreal_ofReal).aemeasurable.indicator₀ hW)
    have hpotU : ENNReal.ofReal (∫ X in T.closedInterior, ‖X - P‖ ^ (q - 2)) = ∫⁻ y, m U y := by
      rw [rpow_potential_eq_lintegral_vadd_interior T P hq0, hformula U hU_meas]
    have hpotU' : ENNReal.ofReal (∫ X in (symmTriangleA T P).closedInterior, ‖X - P‖ ^ (q - 2)) =
        ∫⁻ y, m U' y := by
      rw [rpow_potential_eq_lintegral_vadd_interior (symmTriangleA T P) P hq0, hformula U' hU'_meas]
    have hcomp : ∀ y : (ℝ ∙ u)ᗮ, y ≠ 0 → m U y ≤ m U' y := by
      intro y hy0; have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hy_u : ⟪(y : Plane), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      let S : Set ℝ := {t : ℝ | (y : Plane) + t • u ∈ U}
      have hsecU' : {t : ℝ | (y : Plane) + t • u ∈ U'} = Metric.eball (0 : ℝ) (volume S / 2) := by
        ext t; change (y : Plane) + t • u ∈ U' ↔ _
        have hinner_u : ⟪u, (y : Plane) + t • u⟫ = t := by
          rw [inner_add_right, real_inner_comm (y : Plane) u, hy_u, zero_add, inner_smul_right,
            real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        have hpre : {t₁ : ℝ | (y : Plane) + t • u + t₁ • u ∈ U} = (fun t₁ : ℝ ↦ t + t₁) ⁻¹' S := by
          ext t₁; simp only [S, mem_ofPred_eq, mem_preimage, add_smul, add_assoc]
        rw [hU'_eq, TauCeti.mem_steinerSymmetrization_iff, hinner_u, hpre,
          MeasureTheory.measure_preimage_add]
      by_cases hemp : S = ∅
      · have h0 : (fun t : ℝ ↦
            U.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (q - 2))) ((y : Plane) + t • u)) =
            fun _ ↦ 0 := by
          ext t
          have ht : t ∉ S := by rw [hemp]; simp
          simp only [S, mem_ofPred_eq] at ht
          exact indicator_of_notMem ht _
        dsimp only [m]; rw [h0, lintegral_zero]; simp
      · obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hU_open : IsOpen U := by
          rw [show U = (Homeomorph.vaddConst (-P)) '' T.interior from
            vadd_set_eq_image_vaddConst _ _]
          exact (Homeomorph.vaddConst (-P)).isOpenMap _ (isOpen_interior_triangle T)
        have hU_conv : Convex ℝ U := by
          have hconv : Convex ℝ T.interior := by
            rw [← interior_closedInterior_eq_interior T, ← T.convexHull_eq_closedInterior]
            exact (convex_convexHull ℝ _).interior
          exact hconv.vadd (-P)
        have hsec_open : IsOpen S :=
          hU_open.preimage (continuous_const.add (continuous_id.smul continuous_const))
        have hsec_conv : Convex ℝ S := fun a ha b hb x y' hx hy' hxy ↦ by
          change (y : Plane) + (x * a + y' * b) • u ∈ U
          have hyxy : x • (y : Plane) + y' • (y : Plane) = (y : Plane) := by
            rw [← add_smul, hxy, one_smul]
          have hcomb : (y : Plane) + (x * a + y' * b) • u =
              x • ((y : Plane) + a • u) + y' • ((y : Plane) + b • u) := by
            calc (y : Plane) + (x * a + y' * b) • u
              _ = (x • (y : Plane) + y' • (y : Plane)) + (x • (a • u) + y' • (b • u)) := by
                  rw [hyxy, add_smul, smul_smul, smul_smul]
              _ = x • ((y : Plane) + a • u) + y' • ((y : Plane) + b • u) := by
                  rw [smul_add, smul_add]; abel
          rw [hcomb]; exact hU_conv ha hb hx hy' hxy
        have hsec_bdd : Bornology.IsBounded S := by
          obtain ⟨R, hR⟩ :=
            (isCompact_vadd_closedInterior T P).isBounded.subset_closedBall (0 : Plane)
          refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖y‖, fun t ht ↦ ?_⟩
          have hle := mem_closedBall_zero_iff.mp
            (hR (vadd_set_mono T.interior_subset_closedInterior ht))
          have htri : ‖t • u‖ ≤ ‖(y : Plane) + t • u‖ + ‖y‖ := by
            calc ‖t • u‖ = ‖((y : Plane) + t • u) - (y : Plane)‖ := by congr 1; abel
              _ ≤ ‖(y : Plane) + t • u‖ + ‖(y : Plane)‖ := norm_sub_le _ _
          rw [norm_smul, hu, mul_one] at htri; linarith
        have hsec_Ioo : S = Ioo (sInf S) (sSup S) := by
          obtain ⟨R', hR'⟩ := hsec_bdd.subset_closedBall (0 : ℝ)
          have hbdd_below : BddBelow S :=
            ⟨-R', fun t ht ↦ neg_le_of_abs_le (by simpa using mem_closedBall_zero_iff.mp (hR' ht))⟩
          have hbdd_above : BddAbove S :=
            ⟨R', fun t ht ↦ le_of_abs_le (by simpa using mem_closedBall_zero_iff.mp (hR' ht))⟩
          ext t; simp only [mem_Ioo]; constructor
          · intro ht; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsec_open t ht
            have ht_left : t - ε / 2 ∈ S := hball (a := t - ε / 2) (by
              rw [Metric.mem_ball, Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring,
                abs_neg, abs_of_pos (half_pos hε)]; linarith)
            have ht_right : t + ε / 2 ∈ S := hball (a := t + ε / 2) (by
              rw [Metric.mem_ball, Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring,
                abs_of_pos (half_pos hε)]; linarith)
            exact ⟨lt_of_le_of_lt (csInf_le hbdd_below ht_left) (by linarith),
              lt_of_lt_of_le (by linarith) (le_csSup hbdd_above ht_right)⟩
          · rintro ⟨hlt, hgt⟩
            obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ hlt
            obtain ⟨z, hz, htz⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ hgt
            exact hsec_conv.ordConnected.out hx hz ⟨hxt.le, htz.le⟩
        set a := sInf S; set b := sSup S
        have hab : a < b := by have ht₀' : t₀ ∈ Ioo a b := hsec_Ioo ▸ ht₀; exact ht₀'.1.trans ht₀'.2
        set ρ := (b - a) / 2; set mid := (a + b) / 2
        have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
        have hSU : S = Ioo (mid - ρ) (mid + ρ) := by
          rw [hsec_Ioo]; congr 1 <;> dsimp [mid, ρ] <;> ring
        have hhalf : volume S / 2 = ENNReal.ofReal ρ := by
          rw [hSU, Real.volume_Ioo, show mid + ρ - (mid - ρ) = 2 * ρ by ring,
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos zero_lt_two,
            mul_div_cancel_left₀ _ two_ne_zero]
        have hSU' : {t : ℝ | (y : Plane) + t • u ∈ U'} = Ioo (-ρ) ρ := by
          rw [hsecU', hhalf]; ext t
          simp only [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_lt_ofReal_iff hρ_pos, mem_Ioo, abs_lt]
        dsimp [m]
        rw [lintegral_rpow_line_eq_ofReal u hu y hy0 U (mid - ρ) (mid + ρ) q hSU,
          lintegral_rpow_line_eq_ofReal u hu y hy0 U' (-ρ) ρ q hSU']
        exact ENNReal.ofReal_le_ofReal
          (rpow_add_sq_interval_le hr_pos hρ_pos (by linarith : (q - 2) / 2 < 0))
    have h_ae_ne : ∀ᵐ y : (ℝ ∙ u)ᗮ ∂volume, y ≠ 0 := by
      have hnt : Nontrivial (ℝ ∙ u)ᗮ := ⟨⟨⟨normalBC T,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_unitBC_normalBC T)⟩, 0,
        fun h ↦ by
          have h1 := norm_normalBC T
          have h0 : normalBC T = 0 := congrArg Subtype.val h
          rw [h0, norm_zero] at h1; norm_num at h1⟩⟩
      rw [ae_iff]; push Not; exact measure_singleton (0 : (ℝ ∙ u)ᗮ)
    have hle_lint := lintegral_mono_ae (h_ae_ne.mono fun y hy ↦ hcomp y hy)
    rw [← hpotU, ← hpotU'] at hle_lint
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg
      (symmTriangleA T P).isCompact_closedInterior.isClosed.measurableSet
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hle_lint

private def cyc3 : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]; invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def scaleTriangle (T : PlaneTriangle) (P : Plane) (c : ℝ) (hc : 0 < c) : PlaneTriangle where
  points i := c • (T.points i - P) + P
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    have hlin :=
      (affineIndependent_iff_linearIndependent_vsub ℝ T.points (0 : Fin 3)).mp T.independent
    have heq : (fun i : {x : Fin 3 // x ≠ 0} ↦
        (c • (T.points i - P) + P) -ᵥ (c • (T.points 0 - P) + P)) =
        fun i : {x : Fin 3 // x ≠ 0} ↦ c • (T.points i -ᵥ T.points 0) := by
      ext i m; simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]; exact hlin.units_smul (fun _ ↦ Units.mk0 c hc.ne')

private lemma centroidPt_scaleTriangle (T : PlaneTriangle) (P : Plane) (c : ℝ) (hc : 0 < c) :
    centroidPt (scaleTriangle T P c hc) = c • (centroidPt T - P) + P := by
  rw [centroidPt_def, centroidPt_def, Simplex.centroid_eq_affineCombination,
    Simplex.centroid_eq_affineCombination]
  have hsum : ∑ i : Fin 3, Finset.centroidWeights ℝ (Finset.univ : Finset (Fin 3)) i = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ (by simp)
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum P,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum P,
    Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
  simp only [scaleTriangle, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, smul_comm _ c,
    ← Finset.smul_sum]

private lemma perim_scaleTriangle (T : PlaneTriangle) (P : Plane) (c : ℝ) (hc : 0 < c) :
    perim (scaleTriangle T P c hc) = c * perim T := by
  have hdist (i j : Fin 3) :
      dist ((scaleTriangle T P c hc).points i) ((scaleTriangle T P c hc).points j) =
        c * dist (T.points i) (T.points j) := by
    simp only [scaleTriangle, dist_eq_norm_sub]
    have hsub : (c • (T.points i - P) + P) - (c • (T.points j - P) + P) =
        c • (T.points i - T.points j) := by
      ext m; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg hc.le]
  simp only [perim_def, sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def, hdist]
  ring

private lemma rayRadius_scaleTriangle (T : PlaneTriangle) (P : Plane) (c : ℝ) (hc : 0 < c)
    (θ : ℝ) : rayRadius (scaleTriangle T P c hc) P θ = c * rayRadius T P θ := by
  rw [rayRadius_def, rayRadius_def]
  have hvadd :
      (-P) +ᵥ (scaleTriangle T P c hc).closedInterior = c • ((-P) +ᵥ T.closedInterior) := by
    rw [← (scaleTriangle T P c hc).convexHull_eq_closedInterior, ← T.convexHull_eq_closedInterior]
    let f : Plane →ᵃ[ℝ] Plane :=
      { toFun := fun X ↦ c • (X - P) + P, linear := c • LinearMap.id
        map_vadd' := fun X v ↦ by
          ext i; simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, vadd_eq_add,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring }
    have hrng : f '' Set.range T.points = Set.range (scaleTriangle T P c hc).points := by
      ext w; simp only [mem_image, mem_range, f, scaleTriangle, AffineMap.coe_mk]
      exact ⟨fun ⟨_, ⟨i, rfl⟩, hw⟩ ↦ ⟨i, hw⟩, fun ⟨i, hw⟩ ↦ ⟨T.points i, ⟨i, rfl⟩, hw⟩⟩
    have hcoord (X : Plane) : -P + (c • (X - P) + P) = c • (-P + X) := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [← hrng, ← f.image_convexHull (Set.range T.points)]
    ext z; simp only [mem_vadd_set, vadd_eq_add, mem_smul_set, mem_image, f, AffineMap.coe_mk]
    exact ⟨by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨-P + X, ⟨X, hX, rfl⟩, (hcoord X).symm⟩,
      by rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; exact ⟨c • (X - P) + P, ⟨X, hX, rfl⟩, hcoord X⟩⟩
  rw [hvadd, Convex.radialFun_smul_set_pos _ hc]

private lemma inner_sq_add_inner_sq_plane {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (x : Plane) :
    ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  have hsq (z : Plane) (hz : ‖z‖ = 1) : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hz
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), one_pow] at h
    simpa [sq] using h
  have ha' := hsq a ha; have hb' := hsq b hb
  have hab' : a 0 * b 0 + a 1 * b 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, mul_comm] using hab
  have hdet_sq : (a 0 * b 1 - a 1 * b 0) ^ 2 = 1 := by nlinarith
  have hnorm_x : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]; simp [sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
  rw [hnorm_x]
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · rw [show a 0 = b 1 by linear_combination -a 0 * hdet + b 1 * ha' - a 1 * hab',
      show a 1 = -b 0 by linear_combination -a 1 * hdet - b 0 * ha' + a 0 * hab']
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hb'
  · rw [show a 0 = -b 1 by linear_combination a 0 * hdet - b 1 * ha' + a 1 * hab',
      show a 1 = b 0 by linear_combination a 1 * hdet + b 0 * ha' - a 0 * hab']
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hb'

private lemma frame_decomp_BC (T : PlaneTriangle) (v : Plane) :
    v = ⟪v, unitBC T⟫ • unitBC T + ⟪v, normalBC T⟫ • normalBC T := by
  let w := v - (⟪v, unitBC T⟫ • unitBC T + ⟪v, normalBC T⟫ • normalBC T)
  have h1 : ⟪unitBC T, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_unitBC, inner_unitBC_normalBC, one_pow, mul_one, mul_zero, add_zero, sub_self,
      real_inner_comm (unitBC T) v]
  have h2 : ⟪normalBC T, w⟫ = 0 := by
    simp only [w, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_normalBC, inner_normalBC_unitBC, one_pow, mul_one, mul_zero, zero_add, sub_self,
      real_inner_comm (normalBC T) v]
  have h0 :=
    inner_sq_add_inner_sq_plane (norm_unitBC T) (norm_normalBC T) (inner_unitBC_normalBC T) w
  rw [h1, h2] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm))

private lemma equilateral_frame_coords (T : PlaneTriangle) (heq : IsEquilateral T) :
    ⟪vertA T - vertB T, unitBC T⟫ = sideA T / 2 ∧
      ⟪vertA T - vertB T, normalBC T⟫ = Real.sqrt 3 / 2 * sideA T := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp heq
  have h_orth := inner_sq_add_inner_sq_plane (norm_unitBC T) (norm_normalBC T)
    (inner_unitBC_normalBC T) (vertA T - vertB T)
  rw [real_inner_comm (vertA T - vertB T) (unitBC T),
    real_inner_comm (vertA T - vertB T) (normalBC T)] at h_orth
  have hnorm_c : ‖vertA T - vertB T‖ ^ 2 = sideA T ^ 2 := by
    rw [← dist_eq_norm_sub, ← sideC_def, ← hbc, ← hab]
  have h_orth_c := inner_sq_add_inner_sq_plane (norm_unitBC T) (norm_normalBC T)
    (inner_unitBC_normalBC T) (vertA T - vertC T)
  have hnorm_b : ‖vertA T - vertC T‖ ^ 2 = sideA T ^ 2 := by
    rw [← dist_eq_norm_sub, dist_comm, ← sideB_def, ← hab]
  have hAC : vertA T - vertC T = (vertA T - vertB T) - sideA T • unitBC T := by
    rw [unitBC_def, smul_smul, mul_inv_cancel₀ (sideA_pos T).ne', one_smul]; abel
  have hsub_u : ⟪unitBC T, vertA T - vertC T⟫ = ⟪vertA T - vertB T, unitBC T⟫ - sideA T := by
    rw [real_inner_comm, hAC, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitBC, one_pow, mul_one]
  have hsub_n : ⟪normalBC T, vertA T - vertC T⟫ = ⟪vertA T - vertB T, normalBC T⟫ := by
    rw [real_inner_comm, hAC, inner_sub_left, real_inner_smul_left, inner_unitBC_normalBC,
      mul_zero, sub_zero]
  rw [hsub_u, hsub_n] at h_orth_c
  have hx : ⟪vertA T - vertB T, unitBC T⟫ = sideA T / 2 := by
    have hlin : 2 * sideA T * ⟪vertA T - vertB T, unitBC T⟫ = sideA T ^ 2 := by linarith
    apply mul_left_cancel₀ (sideA_pos T).ne'
    linarith [show sideA T * (sideA T / 2) = sideA T ^ 2 / 2 by ring]
  have hy_nonneg : 0 ≤ ⟪vertA T - vertB T, normalBC T⟫ := by
    rw [inner_vertA_sub_vertB_normalBC]; exact (altA_pos T).le
  have hy_sq : ⟪vertA T - vertB T, normalBC T⟫ ^ 2 = (Real.sqrt 3 / 2 * sideA T) ^ 2 := by
    calc _ = 3 / 4 * sideA T ^ 2 := by rw [hx] at h_orth; linarith
      _ = (Real.sqrt 3 / 2 * sideA T) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  refine ⟨hx, (sq_eq_sq₀ hy_nonneg (by positivity [sideA_pos T])).mp hy_sq⟩

private lemma integral_rayRadius_centroidPt_rpow_eq_of_isEquilateral
    (T₁ T₂ : PlaneTriangle) (heq₁ : IsEquilateral T₁) (heq₂ : IsEquilateral T₂)
    (hperim : perim T₁ = perim T₂) {q : ℝ} (hq : 0 < q) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₁ (centroidPt T₁) θ ^ q =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₂ (centroidPt T₂) θ ^ q := by
  have ha_eq : sideA T₁ = sideA T₂ := by
    have h1 := perim_eq_three_mul_sideA_of_isEquilateral T₁ heq₁
    have h2 := perim_eq_three_mul_sideA_of_isEquilateral T₂ heq₂; linarith
  let e : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun v ↦ ⟪v, unitBC T₁⟫ • unitBC T₂ + ⟪v, normalBC T₁⟫ • normalBC T₂
      invFun := fun w ↦ ⟪w, unitBC T₂⟫ • unitBC T₁ + ⟪w, normalBC T₂⟫ • normalBC T₁
      map_add' := fun x y ↦ by simp only [inner_add_left, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun v ↦ by
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC,
          norm_normalBC, inner_unitBC_normalBC, inner_normalBC_unitBC, one_pow, mul_one, mul_zero,
          add_zero, zero_add]; exact (frame_decomp_BC T₁ v).symm
      right_inv := fun w ↦ by
        simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC,
          norm_normalBC, inner_unitBC_normalBC, inner_normalBC_unitBC, one_pow, mul_one, mul_zero,
          add_zero, zero_add]; exact (frame_decomp_BC T₂ w).symm }
  let L : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv := e
      norm_map' := fun v ↦ by
        have hsq : ‖e v‖ ^ 2 = ‖v‖ ^ 2 := by
          change ‖⟪v, unitBC T₁⟫ • unitBC T₂ + ⟪v, normalBC T₁⟫ • normalBC T₂‖ ^ 2 = ‖v‖ ^ 2
          rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_unitBC_normalBC,
            mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_unitBC,
            norm_normalBC, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          have horth := inner_sq_add_inner_sq_plane (norm_unitBC T₁) (norm_normalBC T₁)
            (inner_unitBC_normalBC T₁) v
          rwa [real_inner_comm v (unitBC T₁), real_inner_comm v (normalBC T₁)] at horth
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let f : Plane ≃ᵃⁱ[ℝ] Plane :=
    ((AffineIsometryEquiv.constVAdd ℝ Plane (-vertB T₁)).trans L.toAffineIsometryEquiv).trans
      (AffineIsometryEquiv.constVAdd ℝ Plane (vertB T₂))
  have hf_apply (X : Plane) : f X = e (X - vertB T₁) + vertB T₂ := by
    simp only [f, AffineIsometryEquiv.coe_trans, Function.comp_apply,
      AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv, L,
      LinearIsometryEquiv.coe_mk, vadd_eq_add]; rw [add_comm, neg_add_eq_sub]
  have hf_pts (i : Fin 3) : f (T₁.points i) = T₂.points i := by
    fin_cases i
    · change f (T₁.points 0) = T₂.points 0; rw [← vertA_def, ← vertA_def, hf_apply]
      obtain ⟨hx₁, hy₁⟩ := equilateral_frame_coords T₁ heq₁
      obtain ⟨hx₂, hy₂⟩ := equilateral_frame_coords T₂ heq₂
      change ⟪vertA T₁ - vertB T₁, unitBC T₁⟫ • unitBC T₂ +
          ⟪vertA T₁ - vertB T₁, normalBC T₁⟫ • normalBC T₂ + vertB T₂ = vertA T₂
      rw [hx₁, hy₁, ha_eq, ← hx₂, ← hy₂, ← frame_decomp_BC T₂ (vertA T₂ - vertB T₂), sub_add_cancel]
    · change f (T₁.points 1) = T₂.points 1
      rw [← vertB_def, ← vertB_def, hf_apply, sub_self, map_zero, zero_add]
    · change f (T₁.points 2) = T₂.points 2; rw [← vertC_def, ← vertC_def, hf_apply]
      have hC₁ : vertC T₁ - vertB T₁ = sideA T₁ • unitBC T₁ := by
        rw [unitBC_def, smul_smul, mul_inv_cancel₀ (sideA_pos T₁).ne', one_smul]
      have hC₂ : vertC T₂ - vertB T₂ = sideA T₂ • unitBC T₂ := by
        rw [unitBC_def, smul_smul, mul_inv_cancel₀ (sideA_pos T₂).ne', one_smul]
      change ⟪vertC T₁ - vertB T₁, unitBC T₁⟫ • unitBC T₂ +
          ⟪vertC T₁ - vertB T₁, normalBC T₁⟫ • normalBC T₂ + vertB T₂ = vertC T₂
      rw [hC₁, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitBC, one_pow, mul_one,
        real_inner_smul_left, inner_unitBC_normalBC, mul_zero, zero_smul, add_zero, ha_eq, ← hC₂]
      abel
  have hf_G : f (centroidPt T₁) = centroidPt T₂ := by
    rw [centroidPt_def, centroidPt_def, Simplex.centroid_eq_affineCombination,
      Simplex.centroid_eq_affineCombination]
    have hsum : ∑ i : Fin 3, Finset.centroidWeights ℝ (Finset.univ : Finset (Fin 3)) i = 1 :=
      Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ (by simp)
    change (f.toAffineEquiv.toAffineMap)
      (Finset.univ.affineCombination ℝ T₁.points (Finset.centroidWeights ℝ Finset.univ)) = _
    rw [Finset.map_affineCombination Finset.univ T₁.points (Finset.centroidWeights ℝ Finset.univ)
      hsum f.toAffineEquiv.toAffineMap]
    exact congrArg (Finset.univ.affineCombination ℝ · (Finset.centroidWeights ℝ Finset.univ))
      (funext hf_pts)
  have hf_img : f '' T₁.closedInterior = T₂.closedInterior := by
    rw [← T₁.convexHull_eq_closedInterior, ← T₂.convexHull_eq_closedInterior]
    change f.toAffineEquiv.toAffineMap '' convexHull ℝ (Set.range T₁.points) =
      convexHull ℝ (Set.range T₂.points)
    rw [f.toAffineEquiv.toAffineMap.image_convexHull]; congr 1; ext y
    simp only [mem_image, mem_range, AffineIsometryEquiv.coe_toAffineEquiv,
      AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨x, ⟨i, hi⟩, h⟩ ↦ ⟨i, (hf_pts i).symm.trans ((congrArg f hi).trans h)⟩,
      fun ⟨i, h⟩ ↦ ⟨T₁.points i, ⟨i, rfl⟩, (hf_pts i).trans h⟩⟩
  rw [integral_rayRadius_rpow_eq T₁ (centroidPt_mem_interior T₁) hq,
    integral_rayRadius_rpow_eq T₂ (centroidPt_mem_interior T₂) hq]; congr 1
  rw [← hf_img, f.measurePreserving.setIntegral_image_emb f.toHomeomorph.measurableEmbedding]
  refine setIntegral_congr_fun T₁.isCompact_closedInterior.isClosed.measurableSet fun X _ ↦ ?_
  rw [← hf_G, ← dist_eq_norm_sub, ← dist_eq_norm_sub, f.isometry.dist_eq]

private abbrev TriTriple := Plane × Plane × Plane

private def normCentTriSet (p : ℝ) : Set TriTriple :=
  {v | v.1 + v.2.1 + v.2.2 = 0 ∧ dist v.2.1 v.2.2 + dist v.2.2 v.1 + dist v.1 v.2.1 = p}

private def triRpowPot (q : ℝ) (v : TriTriple) : ℝ :=
  q * ∫ X in convexHull ℝ ({v.1, v.2.1, v.2.2} : Set Plane), ‖X‖ ^ (q - 2)

private lemma normCentTriSet_subset_closedBall {p : ℝ} {v : TriTriple}
    (hv : v ∈ normCentTriSet p) :
    v.1 ∈ closedBall (0 : Plane) p ∧ v.2.1 ∈ closedBall (0 : Plane) p ∧
      v.2.2 ∈ closedBall (0 : Plane) p := by
  rcases v with ⟨A, B, C⟩; rcases hv with ⟨hsum, hper⟩
  have hnorm3 (X Y Z : Plane) (hXYZ : X + Y + Z = 0)
      (hXY : dist X Y ≤ p) (hXZ : dist X Z ≤ p) : X ∈ closedBall (0 : Plane) p := by
    rw [mem_closedBall_zero_iff]
    have h3 : (3 : ℝ) • X = (X - Y) + (X - Z) := by
      refine sub_eq_zero.mp ?_; ext i
      have hi := congrArg (fun w : Plane ↦ w i) hXYZ
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢; linarith
    have hn : 3 * ‖X‖ ≤ 2 * p := by
      calc 3 * ‖X‖ = ‖(3 : ℝ) • X‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = ‖(X - Y) + (X - Z)‖ := by rw [h3]
        _ ≤ ‖X - Y‖ + ‖X - Z‖ := norm_add_le _ _
        _ = dist X Y + dist X Z := by rw [dist_eq_norm_sub, dist_eq_norm_sub]
        _ ≤ 2 * p := by linarith
    linarith [dist_nonneg (x := X) (y := Y), hXY]
  have hdA : dist B C ≤ p := by
    linarith [dist_nonneg (x := C) (y := A), dist_nonneg (x := A) (y := B)]
  have hdB : dist C A ≤ p := by
    linarith [dist_nonneg (x := B) (y := C), dist_nonneg (x := A) (y := B)]
  have hdC : dist A B ≤ p := by
    linarith [dist_nonneg (x := B) (y := C), dist_nonneg (x := C) (y := A)]
  exact ⟨hnorm3 A B C hsum hdC (by rwa [dist_comm]),
    hnorm3 B C A (by rw [← hsum]; abel) hdA (by rwa [dist_comm]),
    hnorm3 C A B (by rw [← hsum]; abel) hdB (by rwa [dist_comm])⟩

private lemma isCompact_normCentTriSet (p : ℝ) : IsCompact (normCentTriSet p) := by
  have hclosed : IsClosed (normCentTriSet p) := IsClosed.inter
    (isClosed_eq ((continuous_fst.add continuous_snd.fst).add continuous_snd.snd) continuous_const)
    (isClosed_eq (((continuous_snd.fst.dist continuous_snd.snd).add
      (continuous_snd.snd.dist continuous_fst)).add
      (continuous_fst.dist continuous_snd.fst)) continuous_const)
  exact IsCompact.of_isClosed_subset
    ((isCompact_closedBall 0 p).prod ((isCompact_closedBall 0 p).prod (isCompact_closedBall 0 p)))
    hclosed fun _ hv ↦ by
      obtain ⟨h1, h2, h3⟩ := normCentTriSet_subset_closedBall hv; exact ⟨h1, h2, h3⟩

private def det2 (u w : Plane) : ℝ := u 0 * w 1 - u 1 * w 0

private lemma cramer_weights_sum (X A B C : Plane) (hdet : det2 (B - A) (C - A) ≠ 0) :
    det2 (B - X) (C - X) / det2 (B - A) (C - A) +
      det2 (C - X) (A - X) / det2 (B - A) (C - A) +
      det2 (A - X) (B - X) / det2 (B - A) (C - A) = 1 := by
  rw [← add_div, ← add_div, div_eq_one_iff_eq hdet]; simp only [det2, PiLp.sub_apply]; ring

private lemma cramer_weights_comb (X A B C : Plane) (hdet : det2 (B - A) (C - A) ≠ 0) :
    (det2 (B - X) (C - X) / det2 (B - A) (C - A)) • A +
      (det2 (C - X) (A - X) / det2 (B - A) (C - A)) • B +
      (det2 (A - X) (B - X) / det2 (B - A) (C - A)) • C = X := by
  have hd : det2 (B - A) (C - A) ≠ 0 := hdet; simp only [det2, PiLp.sub_apply] at hd
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      det2, PiLp.sub_apply] <;> field_simp <;> ring

private lemma cramer_weights_unique {a b c : ℝ} {Xp Ap Bp Cp : Plane}
    (hdet : det2 (Bp - Ap) (Cp - Ap) ≠ 0)
    (hsum : a + b + c = 1) (hcomb : a • Ap + b • Bp + c • Cp = Xp) :
    det2 (Bp - Xp) (Cp - Xp) / det2 (Bp - Ap) (Cp - Ap) = a ∧
      det2 (Cp - Xp) (Ap - Xp) / det2 (Bp - Ap) (Cp - Ap) = b ∧
      det2 (Ap - Xp) (Bp - Xp) / det2 (Bp - Ap) (Cp - Ap) = c := by
  refine ⟨div_eq_of_eq_mul hdet ?_, div_eq_of_eq_mul hdet ?_, div_eq_of_eq_mul hdet ?_⟩ <;>
    simp only [det2, ← hcomb, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [show a = 1 - b - c by linarith]; ring
  · rw [show b = 1 - a - c by linarith]; ring
  · rw [show c = 1 - a - b by linarith]; ring

private lemma not_collinear_iff_det2_ne_zero (A B C : Plane) :
    ¬Collinear ℝ ({A, B, C} : Set Plane) ↔ det2 (B - A) (C - A) ≠ 0 := by
  constructor
  · intro hcol hdet; apply hcol
    have hAB : B - A ≠ 0 :=
      fun h0 ↦ hcol (by have : B = A := sub_eq_zero.mp h0; simp [this, collinear_pair])
    rw [show ({A, B, C} : Set Plane) = insert C {A, B} by ext x; simp; tauto]
    refine collinear_insert_of_mem_affineSpan_pair ?_
    have hd : (B - A) 0 * (C - A) 1 = (B - A) 1 * (C - A) 0 := sub_eq_zero.mp hdet
    have hline {r : ℝ} (hr0 : r * (B - A) 0 = (C - A) 0) (hr1 : r * (B - A) 1 = (C - A) 1) :
        C ∈ affineSpan ℝ ({A, B} : Set Plane) := by
      have hC : C = r • (B - A) + A := by
        ext i; fin_cases i <;>
          [change C 0 = r * (B - A) 0 + A 0; change C 1 = r * (B - A) 1 + A 1] <;>
          linarith [show (C - A) 0 = C 0 - A 0 from rfl, show (C - A) 1 = C 1 - A 1 from rfl]
      rw [hC, ← vsub_eq_sub, ← vadd_eq_add]; exact AffineMap.lineMap_mem_affineSpan_pair _ A B
    by_cases hu0 : (B - A) 0 = 0
    · have hu1 : (B - A) 1 ≠ 0 := fun h1 ↦ hAB (by ext i; fin_cases i <;> simp [hu0, h1])
      have hw0 : (C - A) 0 = 0 := by
        rw [hu0, zero_mul, zero_eq_mul] at hd; exact hd.resolve_left hu1
      exact hline (by rw [hu0, mul_zero, hw0]) (div_mul_cancel₀ _ hu1)
    · exact hline (div_mul_cancel₀ _ hu0)
        (by rw [div_mul_eq_mul_div, mul_comm ((C - A) 0), ← hd, mul_div_cancel_left₀ _ hu0])
  · intro hdet hcol; apply hdet
    obtain ⟨v, hpv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set Plane))).mp hcol
    obtain ⟨tB, htB⟩ := hpv B (by simp); obtain ⟨tC, htC⟩ := hpv C (by simp)
    simp only [det2, PiLp.sub_apply, htB, htC, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring

private def triOfTriple (v : TriTriple) (hv : ¬Collinear ℝ ({v.1, v.2.1, v.2.2} : Set Plane)) :
    PlaneTriangle where
  points := ![v.1, v.2.1, v.2.2]
  independent := (affineIndependent_iff_not_collinear_of_ne (p := ![v.1, v.2.1, v.2.2])
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)).mpr hv

private lemma perim_triOfTriple (v : TriTriple)
    (hv : ¬Collinear ℝ ({v.1, v.2.1, v.2.2} : Set Plane)) :
    perim (triOfTriple v hv) = dist v.2.1 v.2.2 + dist v.2.2 v.1 + dist v.1 v.2.1 := by
  rw [perim_def, sideA_def, sideB_def, sideC_def, vertA_def, vertB_def, vertC_def]; rfl

private lemma closedInterior_triOfTriple (v : TriTriple)
    (hv : ¬Collinear ℝ ({v.1, v.2.1, v.2.2} : Set Plane)) :
    (triOfTriple v hv).closedInterior = convexHull ℝ ({v.1, v.2.1, v.2.2} : Set Plane) := by
  rw [← (triOfTriple v hv).convexHull_eq_closedInterior]; congr 1; ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff, triOfTriple]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ h.elim (fun e ↦ ⟨0, e.symm⟩)
    fun h' ↦ h'.elim (fun e ↦ ⟨1, e.symm⟩) (fun e ↦ ⟨2, e.symm⟩)⟩

private lemma centroidPt_triOfTriple_eq_zero (v : TriTriple)
    (hv : ¬Collinear ℝ ({v.1, v.2.1, v.2.2} : Set Plane)) (hsum0 : v.1 + v.2.1 + v.2.2 = 0) :
    centroidPt (triOfTriple v hv) = 0 := by
  rw [centroidPt_def, Simplex.centroid_eq_affineCombination]
  have hsum : ∑ i : Fin 3, Finset.centroidWeights ℝ (Finset.univ : Finset (Fin 3)) i = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ (by simp)
  rw [affineCombination_fin3_eq _ _ hsum]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
    ← smul_add, triOfTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hsum0, smul_zero]

private lemma mem_convexHull_triple_iff {X A B C : Plane} (hdet : det2 (B - A) (C - A) ≠ 0) :
    X ∈ convexHull ℝ ({A, B, C} : Set Plane) ↔
      0 ≤ det2 (B - X) (C - X) / det2 (B - A) (C - A) ∧
      0 ≤ det2 (C - X) (A - X) / det2 (B - A) (C - A) ∧
      0 ≤ det2 (A - X) (B - X) / det2 (B - A) (C - A) := by
  have hcol := (not_collinear_iff_det2_ne_zero A B C).mpr hdet
  let T := triOfTriple (A, B, C) hcol
  rw [← closedInterior_triOfTriple (A, B, C) hcol]; change X ∈ T.closedInterior ↔ _
  constructor
  · rintro ⟨w, hw, hw01, rfl⟩
    have hcomb : w 0 • A + w 1 • B + w 2 • C = Finset.univ.affineCombination ℝ T.points w := by
      rw [affineCombination_fin3_eq _ _ hw]; rfl
    obtain ⟨h0, h1, h2⟩ := cramer_weights_unique hdet (by simpa [Fin.sum_univ_three] using hw) hcomb
    rw [h0, h1, h2]; exact ⟨(hw01 0).1, (hw01 1).1, (hw01 2).1⟩
  · rintro ⟨h0, h1, h2⟩
    let w : Fin 3 → ℝ := ![det2 (B - X) (C - X) / det2 (B - A) (C - A),
      det2 (C - X) (A - X) / det2 (B - A) (C - A),
      det2 (A - X) (B - X) / det2 (B - A) (C - A)]
    have hw : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]; exact cramer_weights_sum X A B C hdet
    have hcomb : Finset.univ.affineCombination ℝ T.points w = X := by
      rw [affineCombination_fin3_eq _ _ hw]; exact cramer_weights_comb X A B C hdet
    rw [← hcomb, T.affineCombination_mem_closedInterior_iff hw]
    intro i; fin_cases i
    · exact ⟨h0, by dsimp [w]; linarith [cramer_weights_sum X A B C hdet]⟩
    · exact ⟨h1, by dsimp [w]; linarith [cramer_weights_sum X A B C hdet]⟩
    · exact ⟨h2, by dsimp [w]; linarith [cramer_weights_sum X A B C hdet]⟩

private lemma measurableSet_convexHull_triple (A B C : Plane) :
    MeasurableSet (convexHull ℝ ({A, B, C} : Set Plane)) :=
  (by simp : ({A, B, C} : Set Plane).Finite).isCompact.convexHull.isClosed.measurableSet

private lemma measure_convexHull_triple_eq_zero_of_collinear {A B C : Plane}
    (hcol : Collinear ℝ ({A, B, C} : Set Plane)) :
    volume (convexHull ℝ ({A, B, C} : Set Plane)) = 0 := by
  refine measure_mono_null (convexHull_subset_affineSpan ({A, B, C} : Set Plane)) ?_
  obtain ⟨d, hxd⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set Plane))).mp hcol
  have hle : affineSpan ℝ ({A, B, C} : Set Plane) ≤ AffineSubspace.mk' A (ℝ ∙ d) := by
    refine affineSpan_le.mpr fun p hp ↦ ?_
    obtain ⟨r, rfl⟩ := hxd p hp; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vadd_vsub]
    exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  have hlt : Module.finrank ℝ (affineSpan ℝ ({A, B, C} : Set Plane)).direction <
      Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin]
    have hdir := AffineSubspace.direction_le hle; rw [AffineSubspace.direction_mk'] at hdir
    exact lt_of_le_of_lt
      ((Submodule.finrank_mono hdir).trans (finrank_span_le_card ({d} : Set Plane))) (by simp)
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  rw [htop, AffineSubspace.direction_top, finrank_top] at hlt; exact lt_irrefl _ hlt

private lemma abs_collinear_heron_eq_zero (tB tC : ℝ) :
    (|tB - tC| + |tC| - |tB|) * (|tC| + |tB| - |tB - tC|) *
      (|tB| + |tB - tC| - |tC|) = 0 := by
  rcases le_total 0 tB with hB | hB <;> rcases le_total 0 tC with hC | hC <;>
    rcases le_total tC tB with hBC | hBC
  all_goals
    first | rw [abs_of_nonneg (sub_nonneg.mpr hBC)] | rw [abs_of_nonpos (sub_nonpos.mpr hBC)]
    first | rw [abs_of_nonneg hC] | rw [abs_of_nonpos hC]
    first | rw [abs_of_nonneg hB] | rw [abs_of_nonpos hB]
    first
    | exact mul_eq_zero_of_left (mul_eq_zero_of_left (by linarith) _) _
    | exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (by linarith)) _
    | exact mul_eq_zero_of_right _ (by linarith)

private lemma tendsto_triRpowPot_of_collinear {p q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2)
    {u : ℕ → TriTriple} (hu_mem : ∀ n, u n ∈ normCentTriSet p)
    {A₀ B₀ C₀ : Plane} (hv_per : dist B₀ C₀ + dist C₀ A₀ + dist A₀ B₀ = p)
    (huv' : Filter.Tendsto u Filter.atTop (𝓝 (A₀, B₀, C₀)))
    (hcol : Collinear ℝ ({A₀, B₀, C₀} : Set Plane)) :
    Filter.Tendsto (fun n ↦ triRpowPot q (u n)) Filter.atTop
      (𝓝 (triRpowPot q (A₀, B₀, C₀))) := by
  rw [triRpowPot, setIntegral_measure_zero _ (measure_convexHull_triple_eq_zero_of_collinear hcol),
    mul_zero]
  have hheron_lim : Filter.Tendsto
      (fun n ↦ (p / 2) * (p / 2 - dist (u n).2.1 (u n).2.2) *
        (p / 2 - dist (u n).2.2 (u n).1) * (p / 2 - dist (u n).1 (u n).2.1))
      Filter.atTop (𝓝 0) := by
    have hcont : Continuous fun w : TriTriple ↦ (p / 2) * (p / 2 - dist w.2.1 w.2.2) *
        (p / 2 - dist w.2.2 w.1) * (p / 2 - dist w.1 w.2.1) := by fun_prop
    have hlim := hcont.continuousAt.tendsto.comp huv'
    have h0 : (p / 2) * (p / 2 - dist B₀ C₀) * (p / 2 - dist C₀ A₀) * (p / 2 - dist A₀ B₀) = 0 := by
      obtain ⟨d, hxd⟩ := (collinear_iff_of_mem (by simp : A₀ ∈ ({A₀, B₀, C₀} : Set Plane))).mp hcol
      obtain ⟨tB, htB⟩ := hxd B₀ (by simp); obtain ⟨tC, htC⟩ := hxd C₀ (by simp)
      have hBC : dist B₀ C₀ = |tB - tC| * ‖d‖ := by
        rw [htB, htC, dist_eq_norm_sub,
          show (tB • d +ᵥ A₀) - (tC • d +ᵥ A₀) = (tB - tC) • d by
            rw [vadd_eq_add, vadd_eq_add, sub_smul]; abel, norm_smul, Real.norm_eq_abs]
      have hCA : dist C₀ A₀ = |tC| * ‖d‖ := by
        rw [htC, dist_eq_norm_sub, vadd_eq_add, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
      have hAB : dist A₀ B₀ = |tB| * ‖d‖ := by
        rw [dist_comm, htB, dist_eq_norm_sub, vadd_eq_add, add_sub_cancel_right,
          norm_smul, Real.norm_eq_abs]
      have hp0 : p = (|tB - tC| + |tC| + |tB|) * ‖d‖ := by rw [← hv_per, hBC, hCA, hAB]; ring
      have hprod : (p / 2 - dist B₀ C₀) * (p / 2 - dist C₀ A₀) * (p / 2 - dist A₀ B₀) = 0 := by
        calc _ = (‖d‖ ^ 3 / 8) * ((|tB - tC| + |tC| - |tB|) * (|tC| + |tB| - |tB - tC|) *
              (|tB| + |tB - tC| - |tC|)) := by rw [hp0, hBC, hCA, hAB]; ring
          _ = 0 := by rw [abs_collinear_heron_eq_zero tB tC, mul_zero]
      linear_combination (p / 2) * hprod
    rwa [h0] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n ↦ triRpowPot q (u n))
    (g := fun _ ↦ (0 : ℝ)) (h := fun n ↦ (2 * Real.pi) ^ (1 - q / 2) *
      (2 * Real.sqrt ((p / 2) * (p / 2 - dist (u n).2.1 (u n).2.2) *
        (p / 2 - dist (u n).2.2 (u n).1) * (p / 2 - dist (u n).1 (u n).2.1))) ^ (q / 2))
    tendsto_const_nhds ?_ (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [show (0 : ℝ) = (2 * Real.pi) ^ (1 - q / 2) * (2 * Real.sqrt 0) ^ (q / 2) by
      rw [Real.sqrt_zero, mul_zero, Real.zero_rpow (by positivity), mul_zero]]
    exact Filter.Tendsto.const_mul _ (Filter.Tendsto.rpow_const
      (Filter.Tendsto.const_mul 2 (Real.continuous_sqrt.continuousAt.tendsto.comp hheron_lim))
      (Or.inr (by positivity)))
  · exact mul_nonneg hq0.le (setIntegral_nonneg (measurableSet_convexHull_triple _ _ _)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  · by_cases hcol_n : Collinear ℝ ({(u n).1, (u n).2.1, (u n).2.2} : Set Plane)
    · dsimp only [triRpowPot]
      rw [setIntegral_measure_zero _ (measure_convexHull_triple_eq_zero_of_collinear hcol_n),
        mul_zero]; positivity
    · let Tn := triOfTriple (u n) hcol_n
      have hper_Tn : perim Tn = p := (perim_triOfTriple _ hcol_n).trans (hu_mem n).2
      have hG_Tn : centroidPt Tn = 0 := centroidPt_triOfTriple_eq_zero (u n) hcol_n (hu_mem n).1
      have harea_Tn : area Tn = Real.sqrt
          ((p / 2) * (p / 2 - dist (u n).2.1 (u n).2.2) *
            (p / 2 - dist (u n).2.2 (u n).1) * (p / 2 - dist (u n).1 (u n).2.1)) := by
        have hh := area_sq_eq_heron Tn
        rw [semiperim_def, hper_Tn, sideA_def, sideB_def, sideC_def, vertA_def, vertB_def,
          vertC_def] at hh
        simp only [Tn, triOfTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one] at hh
        rw [← hh]; dsimp only [Tn, triOfTriple]; exact (Real.sqrt_sq (area_pos _).le).symm
      have hpot_eq : triRpowPot q (u n) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius Tn (centroidPt Tn) θ ^ q := by
        rw [integral_rayRadius_rpow_eq Tn (centroidPt_mem_interior Tn) hq0, triRpowPot,
          hG_Tn, closedInterior_triOfTriple]; simp only [sub_zero]
      dsimp only; rw [hpot_eq, ← harea_Tn]
      exact integral_rayRadius_rpow_le_area Tn (centroidPt_mem_closedInterior Tn) hq0 hq2

private lemma continuousOn_triRpowPot {p q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ContinuousOn (triRpowPot q) (normCentTriSet p) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u v huv ↦ ?_
  have hu_mem : ∀ n, (u n : TriTriple) ∈ normCentTriSet p := fun n ↦ (u n).2
  have huv' : Filter.Tendsto (fun n ↦ (u n : TriTriple)) Filter.atTop (𝓝 (v : TriTriple)) :=
    continuous_subtype_val.continuousAt.tendsto.comp huv
  rcases v with ⟨⟨A₀, B₀, C₀⟩, _, hv_per⟩
  change Filter.Tendsto (fun n ↦ triRpowPot q (u n : TriTriple)) Filter.atTop
    (𝓝 (triRpowPot q (A₀, B₀, C₀)))
  by_cases hcol : Collinear ℝ ({A₀, B₀, C₀} : Set Plane)
  · exact tendsto_triRpowPot_of_collinear hq0 hq2 hu_mem hv_per huv' hcol
  · let T₀ := triOfTriple (A₀, B₀, C₀) hcol
    have hdet₀ := (not_collinear_iff_det2_ne_zero A₀ B₀ C₀).mp hcol
    have hclosed_T₀ := closedInterior_triOfTriple (A₀, B₀, C₀) hcol
    have hsub_ball : ∀ n, convexHull ℝ
        ({(u n : TriTriple).1, (u n : TriTriple).2.1, (u n : TriTriple).2.2} : Set Plane) ⊆
        closedBall (0 : Plane) p := fun n ↦ convexHull_min (by
          obtain ⟨h1, h2, h3⟩ := normCentTriSet_subset_closedBall (hu_mem n)
          rintro x (rfl | rfl | rfl) <;> assumption) (convex_closedBall (0 : Plane) p)
    let bound : Plane → ℝ := (closedBall (0 : Plane) p).indicator fun X ↦ ‖X‖ ^ (q - 2)
    let F : ℕ → Plane → ℝ := fun n ↦ (convexHull ℝ ({(u n : TriTriple).1,
      (u n : TriTriple).2.1, (u n : TriTriple).2.2} : Set Plane)).indicator fun X ↦ ‖X‖ ^ (q - 2)
    let F₀ : Plane → ℝ := (convexHull ℝ ({A₀, B₀, C₀} : Set Plane)).indicator fun X ↦ ‖X‖ ^ (q - 2)
    have hcont_det : Continuous fun w : TriTriple ↦ det2 (w.2.1 - w.1) (w.2.2 - w.1) := by
      simp only [det2]; fun_prop
    have hF_ae : ∀ᵐ X ∂volume, Filter.Tendsto (fun n ↦ F n X) Filter.atTop (𝓝 (F₀ X)) := by
      have hae_diff : ∀ᵐ X ∂volume, X ∉ T₀.closedInterior \ T₀.interior := by
        rw [ae_iff]; push Not; exact volume_closedInterior_sdiff_interior_eq_zero T₀
      filter_upwards [hae_diff] with X hX
      simp only [mem_sdiff, not_and_or, not_not] at hX
      have hdet_lim := hcont_det.continuousAt.tendsto.comp huv'
      have hev_det := hdet_lim.eventually_ne hdet₀
      have hc (f g : TriTriple → Plane) (hf : Continuous f) (hg : Continuous g) :
          Continuous fun w : TriTriple ↦ det2 (f w - X) (g w - X) := by simp only [det2]; fun_prop
      have htw0 := ((hc (·.2.1) (·.2.2) continuous_snd.fst
        continuous_snd.snd).continuousAt.tendsto.comp huv').div hdet_lim hdet₀
      have htw1 := ((hc (·.2.2) (·.1) continuous_snd.snd continuous_fst).continuousAt.tendsto.comp
        huv').div hdet_lim hdet₀
      have htw2 := ((hc (·.1) (·.2.1) continuous_fst continuous_snd.fst).continuousAt.tendsto.comp
        huv').div hdet_lim hdet₀
      rcases hX with hX_out | hX_in
      · have hX_not : X ∉ convexHull ℝ ({A₀, B₀, C₀} : Set Plane) := by rwa [← hclosed_T₀]
        dsimp only [F₀]; rw [indicator_of_notMem hX_not]
        have hnot_all : ¬(0 ≤ det2 (B₀ - X) (C₀ - X) / det2 (B₀ - A₀) (C₀ - A₀) ∧
            0 ≤ det2 (C₀ - X) (A₀ - X) / det2 (B₀ - A₀) (C₀ - A₀) ∧
            0 ≤ det2 (A₀ - X) (B₀ - X) / det2 (B₀ - A₀) (C₀ - A₀)) := by
          rwa [← mem_convexHull_triple_iff hdet₀]
        have hev_neg {f : ℕ → ℝ} {l : ℝ} (hl : l < 0)
            (hf : Filter.Tendsto f Filter.atTop (𝓝 l))
            (himp : ∀ n, det2 ((u n : TriTriple).2.1 - (u n : TriTriple).1)
              ((u n : TriTriple).2.2 - (u n : TriTriple).1) ≠ 0 →
              X ∈ convexHull ℝ ({(u n : TriTriple).1, (u n : TriTriple).2.1,
                (u n : TriTriple).2.2} : Set Plane) → 0 ≤ f n) :
            ∀ᶠ n in Filter.atTop, X ∉ convexHull ℝ ({(u n : TriTriple).1,
              (u n : TriTriple).2.1, (u n : TriTriple).2.2} : Set Plane) := by
          filter_upwards [hev_det, hf.eventually (gt_mem_nhds hl)] with n hdn hln hmem
          linarith [himp n hdn hmem]
        have hev_not : ∀ᶠ n in Filter.atTop,
            X ∉ convexHull ℝ ({(u n : TriTriple).1, (u n : TriTriple).2.1,
              (u n : TriTriple).2.2} : Set Plane) := by
          simp only [not_and_or, not_le] at hnot_all
          rcases hnot_all with hw | hw | hw
          · exact hev_neg hw htw0 fun _ hdn hm ↦ ((mem_convexHull_triple_iff hdn).mp hm).1
          · exact hev_neg hw htw1 fun _ hdn hm ↦ ((mem_convexHull_triple_iff hdn).mp hm).2.1
          · exact hev_neg hw htw2 fun _ hdn hm ↦ ((mem_convexHull_triple_iff hdn).mp hm).2.2
        exact tendsto_const_nhds.congr' (hev_not.mono fun n hn ↦ (indicator_of_notMem hn _).symm)
      · have hX_in' : X ∈ convexHull ℝ ({A₀, B₀, C₀} : Set Plane) := by
          rw [← hclosed_T₀]; exact T₀.interior_subset_closedInterior hX_in
        dsimp only [F₀]; rw [indicator_of_mem hX_in']
        rcases hX_in with ⟨w, hw, hw01, hX_comb⟩
        have hcomb : w 0 • A₀ + w 1 • B₀ + w 2 • C₀ = X := by
          rw [← hX_comb, affineCombination_fin3_eq _ _ hw]; rfl
        obtain ⟨hw0, hw1, hw2⟩ := cramer_weights_unique hdet₀
          (by simpa [Fin.sum_univ_three] using hw) hcomb
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_det, htw0.eventually (lt_mem_nhds (hw0.symm ▸ (hw01 0).1)),
          htw1.eventually (lt_mem_nhds (hw1.symm ▸ (hw01 1).1)),
          htw2.eventually (lt_mem_nhds (hw2.symm ▸ (hw01 2).1))] with n hdn h0 h1 h2
        exact (indicator_of_mem ((mem_convexHull_triple_iff hdn).mpr ⟨h0.le, h1.le, h2.le⟩)
          (fun Y : Plane ↦ ‖Y‖ ^ (q - 2))).symm
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence bound
      (fun n ↦ ((continuous_norm.measurable.pow_const (q - 2)).aestronglyMeasurable).indicator
        (measurableSet_convexHull_triple _ _ _))
      ((integrableOn_norm_rpow_compact (isCompact_closedBall 0 p) hq0).integrable_indicator
        measurableSet_closedBall)
      (fun n ↦ Filter.Eventually.of_forall fun X ↦ by
        dsimp only [F, bound]
        by_cases hX : X ∈ convexHull ℝ
            ({(u n : TriTriple).1, (u n : TriTriple).2.1, (u n : TriTriple).2.2} : Set Plane)
        · rw [indicator_of_mem hX, indicator_of_mem (hsub_ball n hX),
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg X) _)]
        · rw [indicator_of_notMem hX, norm_zero]
          exact indicator_nonneg (fun Y _ ↦ Real.rpow_nonneg (norm_nonneg Y) _) X)
      hF_ae
    rw [integral_indicator (measurableSet_convexHull_triple _ _ _)] at hdom
    exact Filter.Tendsto.const_mul q
      (hdom.congr fun _ ↦ integral_indicator (measurableSet_convexHull_triple _ _ _))

/-- Section 7 extremality of the equilateral triangle for centroid radial powers: for $0 < q \le 2$,
$\int_0^{2\pi} \rho_G(\theta)^q\,d\theta$ is maximized among triangles of fixed perimeter by the
equilateral triangle. -/
theorem integral_rayRadius_centroidPt_rpow_le (T T_eq : PlaneTriangle)
    (heq : IsEquilateral T_eq) (hperim : perim T_eq = perim T)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T (centroidPt T) θ ^ q ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T_eq (centroidPt T_eq) θ ^ q := by
  set p : ℝ := perim T; have hp : 0 < p := perim_pos T
  have h_center_mem (S : PlaneTriangle) (hper : perim S = p) :
      (vertA S - centroidPt S, vertB S - centroidPt S, vertC S - centroidPt S) ∈
        normCentTriSet p := by
    refine ⟨?_, ?_⟩
    · have hv := S.centroid_vsub_eq (0 : Plane)
      rw [← centroidPt_def, Fin.sum_univ_three] at hv
      simp only [← vertA_def, ← vertB_def, ← vertC_def, vsub_eq_sub, sub_zero] at hv
      have h3 : vertA S + vertB S + vertC S = (3 : ℝ) • centroidPt S := by
        rw [hv, smul_smul]; norm_num
      ext i; have hi := congrArg (fun w : Plane ↦ w i) h3
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢; linarith
    · simp only [dist_sub_right]; rw [← sideA_def, ← sideB_def, ← sideC_def, ← perim_def]
      exact hper
  have h_center_val (S : PlaneTriangle) :
      triRpowPot q (vertA S - centroidPt S, vertB S - centroidPt S, vertC S - centroidPt S) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q := by
    rw [integral_rayRadius_rpow_eq S (centroidPt_mem_interior S) hq0, triRpowPot]; congr 1
    have himg : convexHull ℝ ({vertA S - centroidPt S, vertB S - centroidPt S,
        vertC S - centroidPt S} : Set Plane) = (-centroidPt S) +ᵥ S.closedInterior := by
      rw [← S.convexHull_eq_closedInterior]
      let f : Plane →ᵃ[ℝ] Plane :=
        { toFun := fun X ↦ X - centroidPt S, linear := LinearMap.id
          map_vadd' := fun X v ↦ by simp only [LinearMap.id_coe, id_eq, vadd_eq_add]; abel }
      have hrng : f '' Set.range S.points =
          ({vertA S - centroidPt S, vertB S - centroidPt S,
            vertC S - centroidPt S} : Set Plane) := by
        ext x; simp only [mem_image, mem_range, mem_insert_iff, mem_singleton_iff, f,
          AffineMap.coe_mk, vertA_def, vertB_def, vertC_def]
        exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ by fin_cases i <;> simp_all,
          fun h ↦ h.elim (fun e ↦ ⟨S.points 0, ⟨0, rfl⟩, e.symm⟩)
            fun h' ↦ h'.elim (fun e ↦ ⟨S.points 1, ⟨1, rfl⟩, e.symm⟩)
              (fun e ↦ ⟨S.points 2, ⟨2, rfl⟩, e.symm⟩)⟩
      rw [← hrng, ← f.image_convexHull (Set.range S.points)]
      ext z; simp only [mem_image, mem_vadd_set, vadd_eq_add, f, AffineMap.coe_mk]
      exact ⟨fun ⟨X, hX, hXz⟩ ↦ ⟨X, hX, by rw [← hXz]; abel⟩,
        fun ⟨X, hX, hXz⟩ ↦ ⟨X, hX, by rw [← hXz]; abel⟩⟩
    rw [himg,
      setIntegral_vadd_eq S.closedInterior S.isCompact_closedInterior.isClosed.measurableSet]
  obtain ⟨v_max, hv_max_mem, hv_max⟩ := (isCompact_normCentTriSet p).exists_isMaxOn
    ⟨_, h_center_mem T rfl⟩ (continuousOn_triRpowPot hq0 hq2)
  have hTeq_pos : 0 < triRpowPot q (vertA T_eq - centroidPt T_eq,
      vertB T_eq - centroidPt T_eq, vertC T_eq - centroidPt T_eq) := by
    rw [h_center_val]
    have hcont : Continuous (fun θ : ℝ ↦ rayRadius T_eq (centroidPt T_eq) θ ^ q) :=
      (continuous_rayRadius_of_mem_interior T_eq (centroidPt_mem_interior T_eq)).rpow_const
        fun θ ↦ Or.inl (rayRadius_pos_of_mem_interior T_eq (centroidPt_mem_interior T_eq) θ).ne'
    exact intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn
      (fun θ _ ↦ Real.rpow_nonneg (rayRadius_nonneg _ _ _) _)
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩,
        Real.rpow_pos_of_pos
          (rayRadius_pos_of_mem_interior T_eq (centroidPt_mem_interior T_eq) 0) _⟩
  have hv_max_pos : 0 < triRpowPot q v_max := hTeq_pos.trans_le (hv_max (h_center_mem T_eq hperim))
  have hv_max_noncol : ¬Collinear ℝ ({v_max.1, v_max.2.1, v_max.2.2} : Set Plane) := fun hcol ↦ by
    rw [triRpowPot,
      setIntegral_measure_zero _ (measure_convexHull_triple_eq_zero_of_collinear hcol),
      mul_zero] at hv_max_pos; exact lt_irrefl 0 hv_max_pos
  rcases v_max with ⟨A, B, C⟩; let T₀ := triOfTriple (A, B, C) hv_max_noncol
  have hG₀ : centroidPt T₀ = 0 :=
    centroidPt_triOfTriple_eq_zero (A, B, C) hv_max_noncol hv_max_mem.1
  have hper₀ : perim T₀ = p := (perim_triOfTriple _ hv_max_noncol).trans hv_max_mem.2
  have hval₀ : triRpowPot q (A, B, C) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀ (centroidPt T₀) θ ^ q := by
    have hv_eq : (vertA T₀ - centroidPt T₀, vertB T₀ - centroidPt T₀, vertC T₀ - centroidPt T₀) =
        (A, B, C) := by
      rw [hG₀, sub_zero, sub_zero, sub_zero]
      simp only [vertA_def, vertB_def, vertC_def, T₀, triOfTriple,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    rw [← hv_eq, h_center_val]
  have hsymmA_side {S : PlaneTriangle} (hGS : centroidPt S = 0) (hperS : perim S = p)
      (hS_max : ∀ w ∈ normCentTriSet p, triRpowPot q w ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q)
      (hS_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q) :
      sideB S = sideC S := by
    let S₁ := symmTriangleA S 0
    have hGS₁ : centroidPt S₁ = 0 := (centroidPt_symmTriangleA_of_eq S 0 hGS.symm).trans hGS
    have hperS₁_le : perim S₁ ≤ perim S := perim_symmTriangleA_le S 0
    have hperS₁_pos : 0 < perim S₁ := perim_pos S₁
    let c : ℝ := p / perim S₁
    have hc_pos : 0 < c := div_pos hp hperS₁_pos
    have hc_ge : 1 ≤ c := (one_le_div hperS₁_pos).mpr (by linarith)
    let S₂ := scaleTriangle S₁ 0 c hc_pos
    have hGS₂ : centroidPt S₂ = 0 := by
      rw [centroidPt_scaleTriangle, hGS₁, sub_zero, smul_zero, add_zero]
    have hperS₂ : perim S₂ = p := by
      dsimp only [S₂, c]; rw [perim_scaleTriangle, div_mul_cancel₀ _ hperS₁_pos.ne']
    have hS₂_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S₂ (centroidPt S₂) θ ^ q =
        c ^ q * ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S₁ (centroidPt S₁) θ ^ q := by
      rw [hGS₂, hGS₁]
      have hfun : (fun θ : ℝ ↦ rayRadius S₂ 0 θ ^ q) =
          fun θ : ℝ ↦ c ^ q * rayRadius S₁ 0 θ ^ q := by
        ext θ; dsimp only [S₂]
        rw [rayRadius_scaleTriangle, Real.mul_rpow hc_pos.le (rayRadius_nonneg S₁ 0 θ)]
      rw [hfun, intervalIntegral.integral_const_mul]
    have hS₁_ge : (∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S₁ (centroidPt S₁) θ ^ q := by
      rw [integral_rayRadius_rpow_eq S (centroidPt_mem_interior S) hq0,
        integral_rayRadius_rpow_eq S₁ (centroidPt_mem_interior S₁) hq0, hGS, hGS₁]
      exact mul_le_mul_of_nonneg_left (rpow_potential_symmTriangleA_ge S 0 hq0 hq2) hq0.le
    have hle1 := hS_max _ (h_center_mem S₂ hperS₂); rw [h_center_val, hS₂_val] at hle1
    have hle2 : c ^ q * ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius S (centroidPt S) θ ^ q :=
      (mul_le_mul_of_nonneg_left hS₁_ge (Real.rpow_nonneg hc_pos.le q)).trans hle1
    have hcq_le : c ^ q ≤ 1 := by nlinarith
    have hc_le : c ≤ 1 := by
      by_contra hgt; push Not at hgt; have : 1 < c ^ q := Real.one_lt_rpow hgt hq0; linarith
    have hc_eq : c = 1 := le_antisymm hc_le hc_ge
    dsimp only [c] at hc_eq; rw [div_eq_one_iff_eq hperS₁_pos.ne'] at hc_eq
    exact (perim_symmTriangleA_eq_iff S 0).mp (by linarith)
  have hT₀_max : ∀ w ∈ normCentTriSet p, triRpowPot q w ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀ (centroidPt T₀) θ ^ q :=
    fun w hw ↦ by rw [← hval₀]; exact hv_max hw
  have hT₀_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀ (centroidPt T₀) θ ^ q := by
    rw [← hval₀]; exact hv_max_pos
  have hbc : sideB T₀ = sideC T₀ := hsymmA_side hG₀ hper₀ hT₀_max hT₀_pos
  let T₀' := T₀.reindex cyc3.symm
  have hG₀' : centroidPt T₀' = 0 := by
    rw [centroidPt_def, Simplex.centroid_reindex, ← centroidPt_def, hG₀]
  have hsB' : sideB T₀' = sideC T₀ := by
    rw [sideB_def, sideC_def, vertC_def, vertA_def, vertA_def, vertB_def]; rfl
  have hsC' : sideC T₀' = sideA T₀ := by
    rw [sideC_def, sideA_def, vertA_def, vertB_def, vertB_def, vertC_def]; rfl
  have hper₀' : perim T₀' = p := by
    have hsA' : sideA T₀' = sideB T₀ := by
      rw [sideA_def, sideB_def, vertB_def, vertC_def, vertC_def, vertA_def]; rfl
    rw [← hper₀, perim_def, perim_def, hsA', hsB', hsC']; ring
  have hval₀'_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀' (centroidPt T₀') θ ^ q =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀ (centroidPt T₀) θ ^ q := by
    rw [integral_rayRadius_rpow_eq T₀' (centroidPt_mem_interior T₀') hq0,
      integral_rayRadius_rpow_eq T₀ (centroidPt_mem_interior T₀) hq0, hG₀', hG₀,
      Simplex.closedInterior_reindex]
  have hca : sideC T₀ = sideA T₀ := by
    have h := hsymmA_side hG₀' hper₀' (fun w hw ↦ by rw [hval₀'_eq]; exact hT₀_max w hw)
      (by rw [hval₀'_eq]; exact hT₀_pos)
    rwa [hsB', hsC'] at h
  have heq₀ : IsEquilateral T₀ := by
    rw [isEquilateral_iff]; exact ⟨hca.symm.trans hbc.symm, hbc⟩
  have hT_le : (∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T (centroidPt T) θ ^ q) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T₀ (centroidPt T₀) θ ^ q := by
    rw [← h_center_val T, ← hval₀]; exact hv_max (h_center_mem T rfl)
  exact hT_le.trans (integral_rayRadius_centroidPt_rpow_eq_of_isEquilateral T₀ T_eq heq₀ heq
    (hper₀.trans hperim.symm) hq0).le

end CentroidRadialPowerExtremality

end Papers.arxiv_2609_11370
