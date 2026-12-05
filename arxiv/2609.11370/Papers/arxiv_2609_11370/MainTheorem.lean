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

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Sharp Upper Bound for Average Chord Lengths in a Triangle

Formalization of Section 5 of Stanley Rabinowitz, *Average Chord Lengths in a Triangle*
(`arXiv:2609.11370v1`), proving Lemma `lem:area-bound`, Theorem `thm:main`
($M_T(P) \le \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$ with equality iff $T$ is equilateral and
$P$ is its center), the Section 5 corollary for the six classical centers
$I, G, K, G_e, N, M$, and the Section 5 remark giving the direct Jensen proof at $I$.

## Main declarations

* `potentialIntegral_le_two_mul_sqrt_pi_mul_area`: Lemma `lem:area-bound`.
* `homothetyTriangle`, `potentialIntegral_homothety`, `avgChordLen_eq_of_isEquilateral`:
  homothety scaling and equilateral evaluation.
* `potentialIntegral_le_of_mem_closedInterior`, `potentialIntegral_eq_iff_of_mem_closedInterior`,
  `avgChordLen_le`, `avgChordLen_eq_iff`: Theorem `thm:main` sharp upper bound and equality case.
* `avgChordLen_centers_le`, `avgChordLen_center_eq_iff`: Section 5 corollary for
  $I, G, K, G_e, N, M$.
* `jensenConst`, `jensenFun`, `deriv2_jensenFun_neg`, `strictConcaveOn_jensenFun`,
  `avgChordLen_incenterPt_le_via_jensen`: Section 5 direct Jensen proof at $I$.

## Source correspondence

* `average-chord-lengths-triangle.tex` (`arXiv:2609.11370v1`),
  Section 5 (`lem:area-bound`, `thm:main`, Corollary, and Jensen Remark).
-/

public section

noncomputable section

open Affine EuclideanGeometry MeasureTheory Metric Set
open scoped EuclideanGeometry Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2609_11370

/-! ### Section 1: Area Upper Bound (`lem:area-bound`) -/

section AreaBound

private lemma rayRadius_measurable_and_bounded (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) :
    Measurable (rayRadius T P) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ θ : ℝ, rayRadius T P θ ≤ B := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  have hK : IsCompact K := T.isCompact_closedInterior.vadd (-P)
  have hconv : Convex ℝ K := by
    dsimp only [K]; rw [← T.convexHull_eq_closedInterior]; exact (convex_convexHull ℝ _).vadd (-P)
  have h0 : (0 : Plane) ∈ K := ⟨P, hP, neg_add_cancel P⟩
  have hmeas_sph : Measurable (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) := by
    refine measurable_of_Ici fun c ↦ IsClosed.measurableSet ?_
    rcases le_or_gt c 0 with hc | hc
    · rw [show (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) ⁻¹' Ici c = Set.univ by
        ext u; simp [hc.trans (Convex.radialFun_nonneg K u.1)]]
      exact isClosed_univ
    · rw [show (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) ⁻¹' Ici c =
          {u : sphere (0 : Plane) 1 | c • u.1 ∈ K} by
        ext u; simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
        have hu0 : u.1 ≠ 0 := fun h ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h] at h1
        exact (Convex.smul_mem_iff_le_radialFun hK (hconv.starConvex h0) h0 hu0 hc.le).symm]
      exact hK.isClosed.preimage ((continuous_const (y := c)).smul continuous_subtype_val)
  have hmeas : Measurable (rayRadius T P) := by
    have hfun : rayRadius T P = (fun u : sphere (0 : Plane) 1 ↦ Convex.radialFun K u.1) ∘
        fun θ : ℝ ↦ ⟨dirVec θ, mem_sphere_zero_iff_norm.mpr (norm_dirVec θ)⟩ := by
      ext θ; rw [rayRadius_def]; rfl
    rw [hfun]; exact hmeas_sph.comp continuous_dirVec_sphere.measurable
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  refine ⟨hmeas, max R 0, le_max_right R 0, fun θ ↦ ?_⟩
  rw [rayRadius_def]
  have hmem := hR (Convex.radialFun_smul_mem hK h0 (dirVec_ne_zero θ))
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _),
    norm_dirVec, mul_one] at hmem
  exact hmem.trans (le_max_left R 0)

/-- Lemma `lem:area-bound`: for every triangle $T$ of area $\Delta$ and every point $P \in T$,
$\int_T \|X - P\|^{-1}\,dA(X) \le 2\sqrt{\pi\Delta}$. -/
theorem potentialIntegral_le_two_mul_sqrt_pi_mul_area (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ 2 * Real.sqrt (Real.pi * area T) := by
  obtain ⟨hmeas, B, hB0, hB⟩ := rayRadius_measurable_and_bounded T hP
  have hint1 : IntervalIntegrable (rayRadius T P) volume 0 (2 * Real.pi) :=
    IntervalIntegrable.mono_fun' (g := fun _ ↦ B) intervalIntegrable_const
      hmeas.aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (rayRadius_nonneg T P θ)]; exact hB θ)
  have hint2 : IntervalIntegrable (fun θ ↦ rayRadius T P θ ^ 2) volume 0 (2 * Real.pi) :=
    IntervalIntegrable.mono_fun' (g := fun _ ↦ B ^ 2) intervalIntegrable_const
      (hmeas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun θ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq₀ (rayRadius_nonneg T P θ) hB0 |>.mpr (hB θ))
  have hV_eq : potentialIntegral T P = ∫ θ in (0 : ℝ)..(2 * Real.pi), rayRadius T P θ := by
    rw [← pi_mul_avgChordLen_eq_potentialIntegral T hP, avgChordLen_eq_integral_two_pi T hP,
      ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  have hV_nonneg : 0 ≤ potentialIntegral T P := by
    rw [hV_eq]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ rayRadius_nonneg T P θ
  set c : ℝ := Real.sqrt (area T / Real.pi)
  have hc_sq : c ^ 2 = area T / Real.pi := Real.sq_sqrt (by positivity [area_pos T])
  have hdiff_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (rayRadius T P θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hexpand : (fun θ ↦ (rayRadius T P θ - c) ^ 2) =
      fun θ ↦ rayRadius T P θ ^ 2 - (2 * c * rayRadius T P θ - c ^ 2) := by ext θ; ring
  have hint_lin := (hint1.const_mul (2 * c)).sub (intervalIntegrable_const (c := c ^ 2))
  rw [hexpand, intervalIntegral.integral_sub hint2 hint_lin,
    intervalIntegral.integral_sub (hint1.const_mul (2 * c)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, integral_rayRadius_sq_eq_two_mul_area T hP, ← hV_eq] at hdiff_nonneg
  have hcs : 2 * Real.pi * c * potentialIntegral T P ≤ 4 * Real.pi * area T := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_nonneg Real.pi_pos.le
    have h1 : Real.pi * (c ^ 2 * (2 * Real.pi)) = 2 * Real.pi * area T := by
      rw [hc_sq]; field_simp [Real.pi_ne_zero]
    linarith
  have hprod := (sq_le_sq₀ (by positivity) (by positivity [area_pos T])).mpr hcs
  have h2pi_c : (2 * Real.pi * c) ^ 2 = 4 * Real.pi * area T := by
    rw [mul_pow, mul_pow, hc_sq]; field_simp [Real.pi_ne_zero]; ring
  rw [mul_pow, h2pi_c] at hprod
  refine (sq_le_sq₀ hV_nonneg (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity [area_pos T])]
  nlinarith [show 0 < 4 * Real.pi * area T by positivity [area_pos T]]

end AreaBound

/-! ### Section 2: Homothety Scaling and Equilateral Center Evaluation -/

section HomothetyAndEquilateral

/-- Homothety of a planar triangle $T$ centered at $P$ with positive scale factor $c > 0$. -/
def homothetyTriangle (P : Plane) {c : ℝ} (hc : 0 < c) (T : PlaneTriangle) : PlaneTriangle :=
  T.map (AffineMap.homothety P c) (AffineMap.homothety_injective P hc.ne')

theorem points_homothetyTriangle (P : Plane) {c : ℝ} (hc : 0 < c) (T : PlaneTriangle)
    (i : Fin 3) :
    (homothetyTriangle P hc T).points i = c • (T.points i -ᵥ P) +ᵥ P := by
  unfold homothetyTriangle; simp [AffineMap.homothety_apply]

theorem mem_closedInterior_homothetyTriangle (P : Plane) {c : ℝ} (hc : 0 < c)
    (T : PlaneTriangle) (hP : P ∈ T.closedInterior) :
    P ∈ (homothetyTriangle P hc T).closedInterior := by
  rcases hP with ⟨w, hw, hw01, hP_eq⟩
  refine ⟨w, hw, hw01, ?_⟩
  unfold homothetyTriangle
  rw [Simplex.map_points, ← Finset.univ.map_affineCombination _ _ hw, hP_eq,
    AffineMap.homothety_apply_same]

theorem perim_homothetyTriangle (P : Plane) {c : ℝ} (hc : 0 < c) (T : PlaneTriangle) :
    perim (homothetyTriangle P hc T) = c * perim T := by
  have hdist (X Y : Plane) :
      dist (c • (X -ᵥ P) +ᵥ P) (c • (Y -ᵥ P) +ᵥ P) = c * dist X Y := by
    rw [dist_eq_norm, dist_eq_norm, vadd_eq_add, vadd_eq_add, vsub_eq_sub, vsub_eq_sub,
      add_sub_add_right_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hc.le]
  rw [perim_def, perim_def, sideA_def, sideB_def, sideC_def, sideA_def, sideB_def, sideC_def,
    vertA_def, vertB_def, vertC_def, vertA_def, vertB_def, vertC_def,
    points_homothetyTriangle, points_homothetyTriangle, points_homothetyTriangle,
    hdist, hdist, hdist]
  ring

theorem rayRadius_homothetyTriangle (P : Plane) {c : ℝ} (hc : 0 < c) (T : PlaneTriangle)
    (hP : P ∈ T.closedInterior) (θ : ℝ) :
    rayRadius (homothetyTriangle P hc T) P θ = c * rayRadius T P θ := by
  let K : Set Plane := (-P) +ᵥ T.closedInterior
  let K' : Set Plane := (-P) +ᵥ (homothetyTriangle P hc T).closedInterior
  have hK : IsCompact K := T.isCompact_closedInterior.vadd (-P)
  have hK' : IsCompact K' := (homothetyTriangle P hc T).isCompact_closedInterior.vadd (-P)
  have h0 : (0 : Plane) ∈ K := ⟨P, hP, neg_add_cancel P⟩
  have h0' : (0 : Plane) ∈ K' :=
    ⟨P, mem_closedInterior_homothetyTriangle P hc T hP, neg_add_cancel P⟩
  have hscale : ∀ z : Plane, c • z ∈ K' ↔ z ∈ K := by
    have hmap (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
        Finset.univ.affineCombination ℝ (homothetyTriangle P hc T).points w =
          c • (Finset.univ.affineCombination ℝ T.points w -ᵥ P) +ᵥ P := by
      unfold homothetyTriangle
      rw [Simplex.map_points, ← Finset.univ.map_affineCombination _ _ hw, AffineMap.homothety_apply]
    intro z; simp only [K, K', mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨Y, ⟨w, hw, hw01, rfl⟩, hYz⟩
      refine ⟨Finset.univ.affineCombination ℝ T.points w,
        (T.affineCombination_mem_closedInterior_iff hw).mpr hw01, ?_⟩
      rw [hmap w hw, vadd_eq_add, add_comm (-P), add_neg_cancel_right, vsub_eq_sub, sub_eq_add_neg,
        add_comm _ (-P)] at hYz
      exact smul_right_injective Plane hc.ne' hYz
    · rintro ⟨X, ⟨w, hw, hw01, rfl⟩, rfl⟩
      refine ⟨Finset.univ.affineCombination ℝ (homothetyTriangle P hc T).points w,
        ⟨w, hw, hw01, rfl⟩, ?_⟩
      rw [hmap w hw, vadd_eq_add, add_comm (-P), add_neg_cancel_right, vsub_eq_sub, sub_eq_add_neg,
        add_comm _ (-P)]
  rw [rayRadius_def, rayRadius_def]
  change Convex.radialFun K' (dirVec θ) = c * Convex.radialFun K (dirVec θ)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, le_rfl, by simpa using h0'⟩ ?_
    rintro r ⟨hr, hr_mem⟩
    have hr' : (r / c) • dirVec θ ∈ K := by
      rw [← hscale, smul_smul, mul_div_cancel₀ r hc.ne']; exact hr_mem
    have hle := le_csSup (Convex.bddAbove_radialSet hK (dirVec_ne_zero θ))
      ⟨div_nonneg hr hc.le, hr'⟩
    rw [mul_comm]; exact (div_le_iff₀ hc).mp hle
  · have hmem : (c * Convex.radialFun K (dirVec θ)) • dirVec θ ∈ K' := by
      rw [mul_smul, hscale]; exact Convex.radialFun_smul_mem hK h0 (dirVec_ne_zero θ)
    exact le_csSup (Convex.bddAbove_radialSet hK' (dirVec_ne_zero θ))
      ⟨mul_nonneg hc.le (Convex.radialFun_nonneg K _), hmem⟩

/-- Homothety scaling of the electrostatic potential integral: enlarging $T$ about $P \in T$ by
$c > 0$ scales $\int_T \|X - P\|^{-1}\,dA(X)$ by $c$. -/
theorem potentialIntegral_homothety (P : Plane) {c : ℝ} (hc : 0 < c) (T : PlaneTriangle)
    (hP : P ∈ T.closedInterior) :
    potentialIntegral (homothetyTriangle P hc T) P = c * potentialIntegral T P := by
  have hP' := mem_closedInterior_homothetyTriangle P hc T hP
  rw [← pi_mul_avgChordLen_eq_potentialIntegral _ hP',
    ← pi_mul_avgChordLen_eq_potentialIntegral T hP,
    avgChordLen_eq_integral_two_pi _ hP', avgChordLen_eq_integral_two_pi T hP]
  simp_rw [rayRadius_homothetyTriangle P hc T hP]
  rw [intervalIntegral.integral_const_mul]; ring

private lemma dist_centroidPt_vert_of_isEquilateral (T : PlaneTriangle) (h : IsEquilateral T) :
    dist (centroidPt T) (vertA T) = sideA T / Real.sqrt 3 ∧
      dist (centroidPt T) (vertB T) = sideA T / Real.sqrt 3 ∧
      dist (centroidPt T) (vertC T) = sideA T / Real.sqrt 3 := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp h
  have hmed_eq (m : ℝ) (hm : 0 ≤ m) (h4 : 4 * m ^ 2 = 3 * sideA T ^ 2) :
      2 / 3 * m = sideA T / Real.sqrt 3 :=
    (sq_eq_sq₀ (by positivity) (by positivity [sideA_pos T])).mp
      (by rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_centroidPt_vertA]; exact hmed_eq (medA T) (medA_pos T).le
      (by have h4 := four_mul_medA_sq T; rw [← hbc, ← hab] at h4; linarith)
  · rw [dist_centroidPt_vertB]; exact hmed_eq (medB T) (medB_pos T).le
      (by have h4 := four_mul_medB_sq T; rw [← hbc, ← hab] at h4; linarith)
  · rw [dist_centroidPt_vertC]; exact hmed_eq (medC T) (medC_pos T).le
      (by have h4 := four_mul_medC_sq T; rw [← hbc, ← hab] at h4; linarith)

/-- Exact average chord length at the center of an equilateral triangle:
$M_T(G) = \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$. -/
theorem avgChordLen_eq_of_isEquilateral (T : PlaneTriangle) (h : IsEquilateral T) :
    avgChordLen T (centroidPt T) =
      (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp h
  obtain ⟨hdA, hdB, hdC⟩ := dist_centroidPt_vert_of_isEquilateral T h
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha := sideA_pos T; have ha_ne := ha.ne'; have hs_ne := hsqrt3_pos.ne'
  have hlog_ratio :
      Real.log ((sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 + sideA T) /
        (sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 - sideA T)) =
      2 * Real.log (2 + Real.sqrt 3) := by
    have hsub_pos : 0 < 2 - Real.sqrt 3 := by
      linarith [(sq_lt_sq₀ hsqrt3_pos.le (by norm_num)).mp (by linarith : Real.sqrt 3 ^ 2 < 2 ^ 2)]
    have hmul : (2 + Real.sqrt 3) ^ 2 * (2 - Real.sqrt 3) = 2 + Real.sqrt 3 := by
      nlinarith [hsqrt3_sq]
    rw [show (sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 + sideA T) /
          (sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 - sideA T) = (2 + Real.sqrt 3) ^ 2 by
        rw [show sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 + sideA T =
              sideA T * (2 + Real.sqrt 3) / Real.sqrt 3 by field_simp; ring,
          show sideA T / Real.sqrt 3 + sideA T / Real.sqrt 3 - sideA T =
              sideA T * (2 - Real.sqrt 3) / Real.sqrt 3 by field_simp; ring,
          div_div_div_cancel_right₀ hs_ne, mul_div_mul_left _ _ ha_ne,
          div_eq_iff hsub_pos.ne', hmul],
      Real.log_pow, Nat.cast_ofNat]
  have hr_eq : inrad T = sideA T / (2 * Real.sqrt 3) := by
    have hheron := area_sq_eq_heron T
    rw [area_eq_inrad_mul_semiperim T, semiperim_def, perim_def, hab.symm, hbc.symm.trans hab.symm]
      at hheron
    have ha := sideA_pos T; have ha_ne := ha.ne'
    have hsq_eq : inrad T ^ 2 = (sideA T / (2 * Real.sqrt 3)) ^ 2 := by
      field_simp at hheron ⊢; nlinarith [hsqrt3_sq]
    exact (sq_eq_sq₀ (inrad_pos T).le (by positivity)).mp hsq_eq
  rw [avgChordLen_eq_sum_log T (centroidPt_mem_interior T),
    ← incenterPt_eq_centroidPt_of_isEquilateral T h,
    distSideA_incenterPt, distSideB_incenterPt, distSideC_incenterPt,
    incenterPt_eq_centroidPt_of_isEquilateral T h, hr_eq,
    hab.symm, hbc.symm.trans hab.symm, hdA, hdB, hdC, hlog_ratio,
    perim_eq_three_mul_sideA_of_isEquilateral T h]
  have hpi_ne := Real.pi_ne_zero; have hs_ne := hsqrt3_pos.ne'
  field_simp; nlinarith [hsqrt3_sq]

/-- Exact electrostatic potential integral at the center of an equilateral triangle:
$\int_T \|X - G\|^{-1}\,dA(X) = \frac{p}{\sqrt{3}} \log(2 + \sqrt{3})$. -/
theorem potentialIntegral_eq_of_isEquilateral (T : PlaneTriangle) (h : IsEquilateral T) :
    potentialIntegral T (centroidPt T) =
      (perim T / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
  rw [← pi_mul_avgChordLen_eq_potentialIntegral T (centroidPt_mem_closedInterior T),
    avgChordLen_eq_of_isEquilateral T h]
  have hpi_ne := Real.pi_ne_zero; field_simp

end HomothetyAndEquilateral

/-! ### Section 3: Compactness and Main Sharp Bound (`thm:main`) -/

section MainTheoremProof

private def simplex3 : Set (Fin 3 → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
private lemma isCompact_simplex3 : IsCompact simplex3 := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {w : Fin 3 → ℝ | ∀ i, 0 ≤ w i} := by
      rw [show {w : Fin 3 → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin 3, {w | 0 ≤ w i} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin 3 → ℝ | ∑ i, w i = 1} :=
      isClosed_eq (by simp_rw [Fin.sum_univ_three]; fun_prop) continuous_const
    exact h1.inter h2
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun w hw ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hw.1 i), ← hw.2]
    exact Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
private def normTriSet : Set (Plane × Plane × Plane) :=
  {q | (∃ w ∈ simplex3, w 0 • q.1 + w 1 • q.2.1 + w 2 • q.2.2 = 0) ∧
    dist q.2.1 q.2.2 + dist q.2.2 q.1 + dist q.1 q.2.1 = 1}
private lemma norm_le_one_of_simplex3_comb {a b c : Plane} {wa wb wc : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (hsum : wa + wb + wc = 1)
    (hcomb : wa • a + wb • b + wc • c = 0)
    (hdb : dist a b ≤ 1) (hdc : dist a c ≤ 1) : ‖a‖ ≤ 1 := by
  have hdiff : a = wb • (a - b) + wc • (a - c) := by
    have h1 : (wa + wb + wc) • a - (wa • a + wb • b + wc • c) = wb • (a - b) + wc • (a - c) := by
      rw [add_smul, add_smul, smul_sub, smul_sub]; abel
    rw [hsum, one_smul, hcomb, sub_zero] at h1; exact h1
  calc ‖a‖ = ‖wb • (a - b) + wc • (a - c)‖ := congrArg norm hdiff
    _ ≤ ‖wb • (a - b)‖ + ‖wc • (a - c)‖ := norm_add_le _ _
    _ = wb * dist a b + wc * dist a c := by
        simp [norm_smul, Real.norm_of_nonneg hwb, Real.norm_of_nonneg hwc, dist_eq_norm]
    _ ≤ wb * 1 + wc * 1 := add_le_add (mul_le_mul_of_nonneg_left hdb hwb)
        (mul_le_mul_of_nonneg_left hdc hwc)
    _ ≤ 1 := by linarith
private lemma normTriSet_subset_closedBall :
    normTriSet ⊆
      closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1 := by
  rintro ⟨v₀, v₁, v₂⟩ ⟨⟨w, hw, hw0⟩, hperim⟩
  dsimp only at hw0 hperim
  have hd01 : dist v₀ v₁ ≤ 1 := by linarith [@dist_nonneg _ _ v₁ v₂, @dist_nonneg _ _ v₂ v₀]
  have hd12 : dist v₁ v₂ ≤ 1 := by linarith [@dist_nonneg _ _ v₂ v₀, @dist_nonneg _ _ v₀ v₁]
  have hd20 : dist v₂ v₀ ≤ 1 := by linarith [@dist_nonneg _ _ v₁ v₂, @dist_nonneg _ _ v₀ v₁]
  have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
  simp only [mem_prod, mem_closedBall_zero_iff]
  refine ⟨norm_le_one_of_simplex3_comb (a := v₀) (b := v₁) (c := v₂) (hw.1 0) (hw.1 1) (hw.1 2)
      hwsum hw0 hd01 (by rwa [dist_comm]),
    norm_le_one_of_simplex3_comb (a := v₁) (b := v₀) (c := v₂) (hw.1 1) (hw.1 0) (hw.1 2)
      (by linarith) (by rw [← hw0]; module) (by rwa [dist_comm]) hd12,
    norm_le_one_of_simplex3_comb (a := v₂) (b := v₀) (c := v₁) (hw.1 2) (hw.1 0) (hw.1 1)
      (by linarith) (by rw [← hw0]; module) hd20 (by rwa [dist_comm])⟩
private lemma isCompact_normTriSet : IsCompact normTriSet := by
  refine Metric.isCompact_of_isClosed_isBounded (isSeqClosed_iff_isClosed.mp ?_)
    ((isBounded_closedBall.prod (isBounded_closedBall.prod isBounded_closedBall)).subset
      normTriSet_subset_closedBall)
  intro u q hu hlim
  choose w hw hcomb using fun n ↦ (hu n).1
  obtain ⟨w₀, hw₀_mem, φ, hφ_mono, hw_lim⟩ := isCompact_simplex3.tendsto_subseq hw
  refine ⟨⟨w₀, hw₀_mem, ?_⟩, ?_⟩
  · have hlim_sub := hlim.comp hφ_mono.tendsto_atTop
    have hsum_tend := (((((continuous_apply 0).tendsto w₀).comp hw_lim).smul
      ((continuous_fst.tendsto q).comp hlim_sub)).add
      ((((continuous_apply 1).tendsto w₀).comp hw_lim).smul
        (((continuous_fst.comp continuous_snd).tendsto q).comp hlim_sub))).add
      ((((continuous_apply 2).tendsto w₀).comp hw_lim).smul
        (((continuous_snd.comp continuous_snd).tendsto q).comp hlim_sub))
    dsimp only [Function.comp_apply] at hsum_tend
    exact tendsto_nhds_unique (hsum_tend.congr fun n ↦ hcomb (φ n)) tendsto_const_nhds
  · have hperim_cont : Continuous fun p : Plane × Plane × Plane ↦
        dist p.2.1 p.2.2 + dist p.2.2 p.1 + dist p.1 p.2.1 :=
      ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)).add
        ((continuous_snd.comp continuous_snd).dist continuous_fst) |>.add
        (continuous_fst.dist (continuous_fst.comp continuous_snd))
    exact tendsto_nhds_unique ((hperim_cont.tendsto q).comp hlim)
      (tendsto_const_nhds.congr fun n ↦ (hu n).2.symm)
private def triHull (q : Plane × Plane × Plane) : Set Plane :=
  convexHull ℝ ({q.1, q.2.1, q.2.2} : Set Plane)
private def triPotential (q : Plane × Plane × Plane) : ℝ :=
  ∫ x in triHull q, ‖x‖⁻¹
private lemma triHull_eq_range (q : Plane × Plane × Plane) :
    triHull q = convexHull ℝ (Set.range ![q.1, q.2.1, q.2.2]) := by
  unfold triHull; congr 1
  ext x; simp only [mem_insert_iff, mem_singleton_iff, mem_range]
  exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi]⟩
private lemma mem_triHull_iff_simplex3 (q : Plane × Plane × Plane) (x : Plane) :
    x ∈ triHull q ↔ ∃ w ∈ simplex3, w 0 • q.1 + w 1 • q.2.1 + w 2 • q.2.2 = x := by
  constructor
  · intro hx
    change x ∈ {y | ∃ w ∈ simplex3, w 0 • q.1 + w 1 • q.2.1 + w 2 • q.2.2 = y}
    refine convexHull_min ?_ ?_ hx
    · intro y hy; simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨![1, 0, 0], ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩,
          by simp⟩
      · exact ⟨![0, 1, 0], ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩,
          by simp⟩
      · exact ⟨![0, 0, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]⟩,
          by simp⟩
    · rintro y₁ ⟨w₁, hw₁, rfl⟩ y₂ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
      have h1 := hw₁.2; have h2 := hw₂.2; simp only [Fin.sum_univ_three] at h1 h2
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i, ⟨fun i ↦ by positivity [hw₁.1 i, hw₂.1 i], ?_⟩, ?_⟩
      · simp only [Fin.sum_univ_three]; linear_combination a * h1 + b * h2 + hab
      · simp only [add_smul, mul_smul, smul_add]; abel
  · rintro ⟨w, hw, rfl⟩
    have hv0 : q.1 ∈ triHull q := subset_convexHull ℝ _ (mem_insert _ _)
    have hv1 : q.2.1 ∈ triHull q := subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))
    have hv2 : q.2.2 ∈ triHull q :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
    have hconv := convex_convexHull ℝ ({q.1, q.2.1, q.2.2} : Set Plane)
    have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
    rcases eq_or_lt_of_le (add_nonneg (hw.1 0) (hw.1 1)) with hs0 | hs0
    · have hw0 : w 0 = 0 := by linarith [hw.1 0, hw.1 1]
      have hw1 : w 1 = 0 := by linarith [hw.1 0, hw.1 1]
      simpa [hw0, hw1, show w 2 = 1 by linarith] using hv2
    · let y : Plane := (w 0 / (w 0 + w 1)) • q.1 + (w 1 / (w 0 + w 1)) • q.2.1
      have hy_mem : y ∈ triHull q := hconv hv0 hv1 (div_nonneg (hw.1 0) hs0.le)
        (div_nonneg (hw.1 1) hs0.le) (by field_simp [hs0.ne'])
      rw [show w 0 • q.1 + w 1 • q.2.1 + w 2 • q.2.2 = (w 0 + w 1) • y + w 2 • q.2.2 by
        dsimp only [y]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs0.ne',
          mul_div_cancel₀ _ hs0.ne']]
      exact hconv hy_mem hv2 hs0.le (hw.1 2) (by linarith)
private lemma triHull_eq_closedInterior (T : PlaneTriangle) :
    triHull (vertA T, vertB T, vertC T) = T.closedInterior := by
  rw [← T.convexHull_eq_closedInterior, triHull_eq_range]
  congr 2; ext i; fin_cases i <;> simp [vertA_def, vertB_def, vertC_def]
private lemma triPotential_eq_potentialIntegral (T : PlaneTriangle) :
    triPotential (vertA T, vertB T, vertC T) = potentialIntegral T 0 := by
  rw [triPotential, potentialIntegral_def, triHull_eq_closedInterior]; simp only [sub_zero]
private lemma volume_affineSpan_pair_eq_zero (a b : Plane) :
    volume (affineSpan ℝ ({a, b} : Set Plane) : Set Plane) = 0 := by
  have hlt : Module.finrank ℝ (affineSpan ℝ ({a, b} : Set Plane)).direction <
      Module.finrank ℝ Plane := by
    rw [finrank_euclideanSpace_fin, direction_affineSpan]
    have hle := finrank_vectorSpan_range_le ℝ ![a, b] (n := 1) (by simp)
    have hrange : Set.range ![a, b] = {a, b} := by
      ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
        by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
    rw [hrange] at hle; linarith
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  rw [htop, AffineSubspace.direction_top, finrank_top] at hlt; exact lt_irrefl _ hlt
private lemma affineSpan_tri_eq_pair_of_collinear {v₀ v₁ v₂ : Plane}
    (hcol : Collinear ℝ ({v₀, v₁, v₂} : Set Plane)) :
    affineSpan ℝ ({v₀, v₁, v₂} : Set Plane) = affineSpan ℝ ({v₁, v₂} : Set Plane) ∨
      affineSpan ℝ ({v₀, v₁, v₂} : Set Plane) = affineSpan ℝ ({v₀, v₁} : Set Plane) := by
  by_cases h01 : v₀ = v₁
  · left; congr 1; ext x; simp [h01]
  · right
    refine le_antisymm (affineSpan_le.mpr ?_)
      (affineSpan_mono ℝ fun x hx ↦ by
        simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto)
    intro x hx; simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (mem_insert _ _)
    · exact subset_affineSpan ℝ _ (mem_insert_of_mem _ rfl)
    · exact hcol.mem_affineSpan_of_mem_of_ne (mem_insert _ _)
        (mem_insert_of_mem _ (mem_insert _ _))
        (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) h01
private lemma triPotential_eq_zero_of_collinear {v₀ v₁ v₂ : Plane}
    (hcol : Collinear ℝ ({v₀, v₁, v₂} : Set Plane)) :
    triPotential (v₀, v₁, v₂) = 0 := by
  have hsub : triHull (v₀, v₁, v₂) ⊆ affineSpan ℝ ({v₀, v₁, v₂} : Set Plane) :=
    convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
  have hvol : volume (triHull (v₀, v₁, v₂)) = 0 := by
    refine measure_mono_null hsub ?_
    rcases affineSpan_tri_eq_pair_of_collinear hcol with hspan | hspan
    · rw [hspan]; exact volume_affineSpan_pair_eq_zero v₁ v₂
    · rw [hspan]; exact volume_affineSpan_pair_eq_zero v₀ v₁
  rw [triPotential, setIntegral_measure_zero _ hvol]
private lemma integrableOn_norm_inv_closedBall_one :
    IntegrableOn (fun z : Plane ↦ ‖z‖⁻¹) (closedBall (0 : Plane) 1) volume := by
  have hsub : closedBall (0 : Plane) 1 ⊆ ball (0 : Plane) 2 := by
    intro y hy; rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hy]
  have hiff := TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume)
    (f := fun r : ℝ ↦ r⁻¹) (c := (0 : Plane)) (r := 2)
  simp only [sub_zero, finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] at hiff
  refine IntegrableOn.mono_set ?_ hsub
  rw [hiff]
  exact (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 2) ≠ ⊤)).congr_fun
    (fun _ hy ↦ (mul_inv_cancel₀ hy.1.ne').symm) measurableSet_Ioo
private def det2 (a b c : Plane) : ℝ :=
  (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0

private lemma det2_ne_zero_of_not_collinear {a b c : Plane}
    (h : ¬Collinear ℝ ({a, b, c} : Set Plane)) : det2 a b c ≠ 0 := by
  intro hdet; apply h
  have hab : b - a ≠ 0 := by
    intro h0; apply h; have : b = a := sub_eq_zero.mp h0; simp [this, collinear_pair]
  have hlin : ∃ t : ℝ, c - a = t • (b - a) := by
    by_cases h0 : (b - a) 0 = 0
    · have h1 : (b - a) 1 ≠ 0 := fun h1 ↦ hab (by ext i; fin_cases i <;> simp [h0, h1])
      have hc0 : (c - a) 0 = 0 := by
        have hdet' : (b - a) 0 * (c - a) 1 - (b - a) 1 * (c - a) 0 = 0 := hdet
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet'
        exact (mul_eq_zero.mp hdet').resolve_left h1
      refine ⟨(c - a) 1 / (b - a) 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, hc0]
      · change (c - a) 1 = ((c - a) 1 / (b - a) 1) * (b - a) 1; rw [div_mul_cancel₀ _ h1]
    · refine ⟨(c - a) 0 / (b - a) 0, ?_⟩
      ext i; fin_cases i
      · change (c - a) 0 = ((c - a) 0 / (b - a) 0) * (b - a) 0; rw [div_mul_cancel₀ _ h0]
      · change (c - a) 1 = ((c - a) 0 / (b - a) 0) * (b - a) 1
        have hdet' : (b - a) 0 * (c - a) 1 = (b - a) 1 * (c - a) 0 := sub_eq_zero.mp hdet
        field_simp; linarith
  obtain ⟨t, ht⟩ := hlin
  have hmem : c ∈ affineSpan ℝ ({a, b} : Set Plane) := by
    have h1 := AffineMap.lineMap_mem_affineSpan_pair t a b
    have h2 : AffineMap.lineMap a b t = c := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, ← ht, vadd_eq_add]; abel
    rwa [h2] at h1
  have hset : ({a, b, c} : Set Plane) = insert c {a, b} := by ext x; simp; tauto
  rw [hset]; exact collinear_insert_of_mem_affineSpan_pair hmem
private lemma not_collinear_of_det2_ne_zero {a b c : Plane} (h : det2 a b c ≠ 0) :
    ¬Collinear ℝ ({a, b, c} : Set Plane) := by
  intro hcol; apply h
  by_cases hab : a = b
  · simp [det2, hab]
  · have hc := hcol.mem_affineSpan_of_mem_of_ne (mem_insert _ _)
      (mem_insert_of_mem _ (mem_insert _ _)) (mem_insert_of_mem _ (mem_insert_of_mem _ rfl)) hab
    have hsub : affineSpan ℝ ({a, b} : Set Plane) ≤
        (⊤ : AffineSubspace ℝ ℝ).map (AffineMap.lineMap a b) := by
      refine affineSpan_le.mpr ?_
      rintro x (hx1 | hx2)
      · exact ⟨0, trivial, by rw [hx1, AffineMap.lineMap_apply_zero]⟩
      · exact ⟨1, trivial, by rw [hx2, AffineMap.lineMap_apply_one]⟩
    rcases hsub hc with ⟨t, -, ht⟩
    have hc_sub : c - a = t • (b - a) := by
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
    simp [det2, hc_sub]; ring
private lemma det2_solve (a b c x : Plane) (hD : det2 a b c ≠ 0) :
    let D := det2 a b c
    let u₁ := ((x - a) 0 * (c - a) 1 - (x - a) 1 * (c - a) 0) / D
    let u₂ := ((b - a) 0 * (x - a) 1 - (b - a) 1 * (x - a) 0) / D
    (1 - u₁ - u₂) • a + u₁ • b + u₂ • c = x := by
  intro D u₁ u₂
  have hu1 : D * u₁ = (x - a) 0 * (c - a) 1 - (x - a) 1 * (c - a) 0 := mul_div_cancel₀ _ hD
  have hu2 : D * u₂ = (b - a) 0 * (x - a) 1 - (b - a) 1 * (x - a) 0 := mul_div_cancel₀ _ hD
  ext i; fin_cases i
  · apply mul_left_cancel₀ hD
    change D * (((1 - u₁ - u₂) • a + u₁ • b + u₂ • c) 0) = D * x 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show D * ((1 - u₁ - u₂) * a 0 + u₁ * b 0 + u₂ * c 0) =
      D * a 0 + (D * u₁) * (b 0 - a 0) + (D * u₂) * (c 0 - a 0) by ring, hu1, hu2]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring
  · apply mul_left_cancel₀ hD
    change D * (((1 - u₁ - u₂) • a + u₁ • b + u₂ • c) 1) = D * x 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show D * ((1 - u₁ - u₂) * a 1 + u₁ * b 1 + u₂ * c 1) =
      D * a 1 + (D * u₁) * (b 1 - a 1) + (D * u₂) * (c 1 - a 1) by ring, hu1, hu2]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring
private lemma mem_affineSpan_pair_of_comb {a b x : Plane} {s t : ℝ} (hst : s + t = 1)
    (hx : x = s • a + t • b) : x ∈ affineSpan ℝ ({a, b} : Set Plane) := by
  have hline := AffineMap.lineMap_mem_affineSpan_pair t a b
  have heq : AffineMap.lineMap a b t = x := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hx, show s = 1 - t by linarith]; module
  rwa [heq] at hline
private lemma continuousOn_triPotential_closedBall :
    ContinuousOn triPotential
      (closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1) := by
  let B := closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1
  refine Metric.continuousOn_iff.mpr fun q _ ε hε ↦ ?_
  by_contra hnot; push Not at hnot
  choose u hu_mem hu_dist hu_ge using fun n : ℕ ↦ hnot (1 / (n + 1 : ℝ)) (by positivity)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds q) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ lt_trans (hu_dist n) ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hN' : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hn
    linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN hN')]
  let g : Plane → ℝ := (closedBall (0 : Plane) 1).indicator (fun z : Plane ↦ ‖z‖⁻¹)
  let f : ℕ → Plane → ℝ := fun n ↦ (triHull (u n)).indicator (fun z : Plane ↦ ‖z‖⁻¹)
  let f₀ : Plane → ℝ := (triHull q).indicator (fun z : Plane ↦ ‖z‖⁻¹)
  have hnorm_comb {x₀ x₁ x₂ : Plane} {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) :
      ‖w 0 • x₀ + w 1 • x₁ + w 2 • x₂‖ ≤ w 0 * ‖x₀‖ + w 1 * ‖x₁‖ + w 2 * ‖x₂‖ := by
    have h0 := norm_add_le (w 0 • x₀ + w 1 • x₁) (w 2 • x₂)
    have h1 := norm_add_le (w 0 • x₀) (w 1 • x₁)
    simp only [norm_smul, Real.norm_of_nonneg (hw 0), Real.norm_of_nonneg (hw 1),
      Real.norm_of_nonneg (hw 2)] at h0 h1
    linarith
  have htriHull_sub : ∀ p ∈ B, triHull p ⊆ closedBall (0 : Plane) 1 := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩ x hx
    rw [mem_triHull_iff_simplex3] at hx; rcases hx with ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at ha hb hc ⊢
    have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
    exact (hnorm_comb hw.1).trans (by nlinarith [hw.1 0, hw.1 1, hw.1 2])
  have hmeas_tri : ∀ p : Plane × Plane × Plane, MeasurableSet (triHull p) := fun p ↦
    ((Set.toFinite ({p.1, p.2.1, p.2.2} : Set Plane)).isCompact_convexHull (𝕜 := ℝ)).measurableSet
  let E : Set Plane :=
    (affineSpan ℝ ({q.1, q.2.1} : Set Plane) : Set Plane) ∪
      (affineSpan ℝ ({q.2.1, q.2.2} : Set Plane) : Set Plane) ∪
      (affineSpan ℝ ({q.2.2, q.1} : Set Plane) : Set Plane)
  have hE_null : volume E = 0 :=
    measure_union_null (measure_union_null (volume_affineSpan_pair_eq_zero _ _)
      (volume_affineSpan_pair_eq_zero _ _)) (volume_affineSpan_pair_eq_zero _ _)
  have hae_lim : ∀ᵐ x ∂volume, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (f₀ x)) := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hE_null
    by_contra hxE; apply hx; simp only [E, mem_union, not_or] at hxE
    by_cases hxS : x ∈ triHull q
    · have hxS' := hxS; rw [mem_triHull_iff_simplex3] at hxS; rcases hxS with ⟨w, hw, hwx⟩
      have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
      have hw0_pos : 0 < w 0 := lt_of_le_of_ne (hw.1 0) fun h0 ↦ hxE.1.2
        (mem_affineSpan_pair_of_comb (s := w 1) (t := w 2) (by linarith)
          (by rw [← hwx, ← h0, zero_smul, zero_add]))
      have hw1_pos : 0 < w 1 := lt_of_le_of_ne (hw.1 1) fun h1 ↦ hxE.2
        (mem_affineSpan_pair_of_comb (s := w 2) (t := w 0) (by linarith)
          (by rw [← hwx, ← h1, zero_smul, add_zero, add_comm]))
      have hw2_pos : 0 < w 2 := lt_of_le_of_ne (hw.1 2) fun h2 ↦ hxE.1.1
        (mem_affineSpan_pair_of_comb (s := w 0) (t := w 1) (by linarith)
          (by rw [← hwx, ← h2, zero_smul, add_zero]))
      have hncol : ¬Collinear ℝ ({q.1, q.2.1, q.2.2} : Set Plane) := by
        intro hcol
        have hsub : triHull q ⊆ E := by
          let S_aff := affineSpan ℝ ({q.1, q.2.1, q.2.2} : Set Plane)
          have hmem_span : triHull q ⊆ (S_aff : Set Plane) :=
            convexHull_min (subset_affineSpan ℝ _) S_aff.convex
          rcases affineSpan_tri_eq_pair_of_collinear hcol with hspan | hspan
          · exact hmem_span.trans fun y hy ↦
              Or.inl (Or.inr (by dsimp only [S_aff] at hy; rwa [← hspan]))
          · exact hmem_span.trans fun y hy ↦
              Or.inl (Or.inl (by dsimp only [S_aff] at hy; rwa [← hspan]))
        have hxE' := hsub hxS'; simp only [E, mem_union] at hxE'; tauto
      let D : Plane × Plane × Plane → ℝ := fun p ↦ det2 p.1 p.2.1 p.2.2
      let u₁ : Plane × Plane × Plane → ℝ := fun p ↦
        ((x - p.1) 0 * (p.2.2 - p.1) 1 - (x - p.1) 1 * (p.2.2 - p.1) 0) / D p
      let u₂ : Plane × Plane × Plane → ℝ := fun p ↦
        ((p.2.1 - p.1) 0 * (x - p.1) 1 - (p.2.1 - p.1) 1 * (x - p.1) 0) / D p
      let u₀ : Plane × Plane × Plane → ℝ := fun p ↦ 1 - u₁ p - u₂ p
      have hD_ne : D q ≠ 0 := det2_ne_zero_of_not_collinear hncol
      have hx_sub : x - q.1 = w 1 • (q.2.1 - q.1) + w 2 • (q.2.2 - q.1) := by
        rw [← hwx, show w 0 = 1 - w 1 - w 2 by linarith, sub_smul, sub_smul, one_smul]; module
      have hu1_q : u₁ q = w 1 := by
        dsimp only [u₁]; rw [div_eq_iff hD_ne, hx_sub]; dsimp only [D, det2]; simp; ring
      have hu2_q : u₂ q = w 2 := by
        dsimp only [u₂]; rw [div_eq_iff hD_ne, hx_sub]; dsimp only [D, det2]; simp; ring
      have hu0_q : u₀ q = w 0 := by dsimp only [u₀]; rw [hu1_q, hu2_q]; linarith
      have hc0 (g' : Plane × Plane × Plane → Plane) (hg' : Continuous g') (i : Fin 2) :
          Continuous fun p ↦ (g' p) i :=
        (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hg')
      have hD_cont : Continuous D := by
        unfold D det2
        exact ((hc0 _ (continuous_fst.comp continuous_snd |>.sub continuous_fst) 0).mul
          (hc0 _ (continuous_snd.comp continuous_snd |>.sub continuous_fst) 1)).sub
          ((hc0 _ (continuous_fst.comp continuous_snd |>.sub continuous_fst) 1).mul
          (hc0 _ (continuous_snd.comp continuous_snd |>.sub continuous_fst) 0))
      have hu1_cont : ContinuousAt u₁ q :=
        (((hc0 _ (continuous_const.sub continuous_fst) 0).mul
          (hc0 _ (continuous_snd.comp continuous_snd |>.sub continuous_fst) 1)).sub
          ((hc0 _ (continuous_const.sub continuous_fst) 1).mul
          (hc0 _ (continuous_snd.comp continuous_snd |>.sub continuous_fst) 0))).continuousAt.div
          hD_cont.continuousAt hD_ne
      have hu2_cont : ContinuousAt u₂ q :=
        (((hc0 _ (continuous_fst.comp continuous_snd |>.sub continuous_fst) 0).mul
          (hc0 _ (continuous_const.sub continuous_fst) 1)).sub
          ((hc0 _ (continuous_fst.comp continuous_snd |>.sub continuous_fst) 1).mul
          (hc0 _ (continuous_const.sub continuous_fst) 0))).continuousAt.div
          hD_cont.continuousAt hD_ne
      have hev_mem : ∀ᶠ n in Filter.atTop, x ∈ triHull (u n) := by
        filter_upwards [(hD_cont.continuousAt.tendsto.comp hu_lim).eventually_ne hD_ne,
          ((continuousAt_const.sub hu1_cont).sub hu2_cont |>.tendsto.comp hu_lim).eventually
            (Ioi_mem_nhds (hu0_q ▸ hw0_pos)),
          (hu1_cont.tendsto.comp hu_lim).eventually (Ioi_mem_nhds (hu1_q ▸ hw1_pos)),
          (hu2_cont.tendsto.comp hu_lim).eventually (Ioi_mem_nhds (hu2_q ▸ hw2_pos))] with
          n hDn h0n h1n h2n
        dsimp only [Function.comp_apply, Pi.sub_apply] at hDn h0n h1n h2n
        rw [mem_triHull_iff_simplex3]
        refine ⟨![u₀ (u n), u₁ (u n), u₂ (u n)],
          ⟨fun i ↦ by fin_cases i <;> simp [u₀, h0n.le, h1n.le, h2n.le],
            by simp [Fin.sum_univ_three, u₀]; ring⟩,
          det2_solve (u n).1 (u n).2.1 (u n).2.2 x hDn⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_mem] with n hn
      dsimp only [f, f₀]; rw [indicator_of_mem hn, indicator_of_mem hxS']
    · have hS_comp : IsCompact (triHull q) :=
        (Set.toFinite ({q.1, q.2.1, q.2.2} : Set Plane)).isCompact_convexHull (𝕜 := ℝ)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_comp.isClosed.isOpen_compl x hxS
      have hr_dist : ∀ y ∈ triHull q, r / 2 ≤ dist x y := fun y hy ↦ by
        by_contra hlt; push Not at hlt
        exact hball (mem_ball.mpr (by rw [dist_comm]; linarith)) hy
      have hr4 : 0 < r / 4 := by positivity
      have hev_notMem : ∀ᶠ n in Filter.atTop, x ∉ triHull (u n) := by
        filter_upwards [((continuous_fst.tendsto q).comp hu_lim).eventually
            (Metric.ball_mem_nhds _ hr4),
          (((continuous_fst.comp continuous_snd).tendsto q).comp hu_lim).eventually
            (Metric.ball_mem_nhds _ hr4),
          (((continuous_snd.comp continuous_snd).tendsto q).comp hu_lim).eventually
            (Metric.ball_mem_nhds _ hr4)] with n h1 h2 h3 hxun
        dsimp only [Function.comp_apply] at h1 h2 h3
        rw [mem_triHull_iff_simplex3] at hxun; rcases hxun with ⟨w, hw, hwx⟩
        have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw.2
        let y : Plane := w 0 • q.1 + w 1 • q.2.1 + w 2 • q.2.2
        have hdiff : x - y = w 0 • ((u n).1 - q.1) + w 1 • ((u n).2.1 - q.2.1) +
            w 2 • ((u n).2.2 - q.2.2) := by
          rw [← hwx]; dsimp only [y]; rw [smul_sub, smul_sub, smul_sub]; abel
        have hxy_dist : dist x y < r / 2 := by
          rw [dist_eq_norm, hdiff]
          refine (hnorm_comb hw.1).trans_lt ?_
          simp only [← dist_eq_norm]; nlinarith [hw.1 0, hw.1 1, hw.1 2]
        linarith [hr_dist y ((mem_triHull_iff_simplex3 q y).mpr ⟨w, hw, rfl⟩)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_notMem] with n hn
      dsimp only [f, f₀]; rw [indicator_of_notMem hn, indicator_of_notMem hxS]
  have htend_int := tendsto_integral_of_dominated_convergence g
    (fun n ↦ (continuous_norm.measurable.inv.aestronglyMeasurable).indicator (hmeas_tri (u n)))
    (integrableOn_norm_inv_closedBall_one.integrable_indicator measurableSet_closedBall)
    (fun n ↦ ae_of_all _ fun x ↦ by
      dsimp only [f, g]
      by_cases hx : x ∈ triHull (u n)
      · rw [indicator_of_mem hx, indicator_of_mem (htriHull_sub (u n) (hu_mem n) hx),
          Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      · rw [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) _)
    hae_lim
  rw [integral_indicator (hmeas_tri q)] at htend_int
  have htend_q : Filter.Tendsto (fun n ↦ triPotential (u n)) Filter.atTop
      (nhds (triPotential q)) :=
    htend_int.congr' (Filter.Eventually.of_forall fun n ↦ by
      unfold triPotential; dsimp only [f]; rw [integral_indicator (hmeas_tri (u n))]; rfl)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_q ε hε
  exact absurd (hN N le_rfl) (not_lt.mpr (hu_ge N))

private def equilateralUnitTri : PlaneTriangle where
  points := ![(!₂[0, Real.sqrt 3 / 9] : Plane),
    !₂[-(1 / 6), -(Real.sqrt 3 / 18)], !₂[1 / 6, -(Real.sqrt 3 / 18)]]
  independent := by
    have hdet : det2 (!₂[0, Real.sqrt 3 / 9] : Plane)
        !₂[-(1 / 6), -(Real.sqrt 3 / 18)] !₂[1 / 6, -(Real.sqrt 3 / 18)] ≠ 0 := by
      simp only [det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      intro h0; linarith
    refine (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mpr ?_
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] using not_collinear_of_det2_ne_zero hdet

private lemma equilateralUnitTri_props :
    IsEquilateral equilateralUnitTri ∧ perim equilateralUnitTri = 1 ∧
      centroidPt equilateralUnitTri = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hside (a b c d : ℝ) (hnum : (a - b) ^ 2 + (c - d) ^ 2 = (1 / 3 : ℝ) ^ 2) :
      dist (!₂[a, c] : Plane) !₂[b, d] = 1 / 3 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [hnum, Real.sqrt_sq (by norm_num)]
  have ha : sideA equilateralUnitTri = 1 / 3 := by
    rw [sideA_def, vertB_def, vertC_def]; exact hside _ _ _ _ (by ring)
  have hb : sideB equilateralUnitTri = 1 / 3 := by
    rw [sideB_def, vertC_def, vertA_def]; exact hside _ _ _ _ (by nlinarith [hsq])
  have hc : sideC equilateralUnitTri = 1 / 3 := by
    rw [sideC_def, vertA_def, vertB_def]; exact hside _ _ _ _ (by nlinarith [hsq])
  have hG : centroidPt equilateralUnitTri = 0 := by
    rw [centroidPt_def, Simplex.centroid_eq_affineCombination,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (by simp [Finset.card_univ]) (0 : Plane),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    ext i; fin_cases i
    · simp [equilateralUnitTri, Finset.centroidWeights_apply, Finset.card_univ]
    · simp [equilateralUnitTri, Finset.centroidWeights_apply, Finset.card_univ]; ring
  exact ⟨(isEquilateral_iff _).mpr ⟨by linarith, by linarith⟩, by rw [perim_def]; linarith, hG⟩

private lemma exists_maximizer_unit_perim :
    ∃ T₀ : PlaneTriangle, (0 : Plane) ∈ T₀.closedInterior ∧ perim T₀ = 1 ∧
      ∀ T : PlaneTriangle, (0 : Plane) ∈ T.closedInterior → perim T = 1 →
        potentialIntegral T 0 ≤ potentialIntegral T₀ 0 := by
  obtain ⟨heq_u, hper_u, hG_u⟩ := equilateralUnitTri_props
  let q₀ : Plane × Plane × Plane :=
    (vertA equilateralUnitTri, vertB equilateralUnitTri, vertC equilateralUnitTri)
  have hq₀_mem : q₀ ∈ normTriSet :=
    ⟨(mem_triHull_iff_simplex3 q₀ 0).mp (by
        rw [triHull_eq_closedInterior, ← hG_u]; exact centroidPt_mem_closedInterior _),
      by simpa only [q₀, ← sideA_def, ← sideB_def, ← sideC_def, ← perim_def] using hper_u⟩
  obtain ⟨q_max, hq_max_mem, hq_max_isMax⟩ := isCompact_normTriSet.exists_isMaxOn ⟨q₀, hq₀_mem⟩
    (continuousOn_triPotential_closedBall.mono normTriSet_subset_closedBall)
  have hval_pos : 0 < triPotential q_max := by
    have h0_pos : 0 < triPotential q₀ := by
      rw [triPotential_eq_potentialIntegral, ← hG_u,
        potentialIntegral_eq_of_isEquilateral equilateralUnitTri heq_u, hper_u]
      have hlog : 0 < Real.log (2 + Real.sqrt 3) :=
        Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
      positivity
    exact lt_of_lt_of_le h0_pos (hq_max_isMax hq₀_mem)
  have hind : AffineIndependent ℝ ![q_max.1, q_max.2.1, q_max.2.2] := by
    refine (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mpr fun hcol ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hcol
    rw [triPotential_eq_zero_of_collinear hcol] at hval_pos; exact lt_irrefl 0 hval_pos
  let T₀ : PlaneTriangle := ⟨![q_max.1, q_max.2.1, q_max.2.2], hind⟩
  have hT₀_verts : (vertA T₀, vertB T₀, vertC T₀) = q_max := by
    simp only [T₀, vertA_def, vertB_def, vertC_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨T₀,
    by rw [← triHull_eq_closedInterior, hT₀_verts, mem_triHull_iff_simplex3]; exact hq_max_mem.1,
    ?_, fun T _ hperimT ↦ ?_⟩
  · rw [perim_def, sideA_def, sideB_def, sideC_def]
    simpa only [T₀, vertA_def, vertB_def, vertC_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hq_max_mem.2
  · have hqT_mem : (vertA T, vertB T, vertC T) ∈ normTriSet :=
      ⟨(mem_triHull_iff_simplex3 _ 0).mp (by rwa [triHull_eq_closedInterior]),
        by simpa only [← sideA_def, ← sideB_def, ← sideC_def, ← perim_def] using hperimT⟩
    rw [← triPotential_eq_potentialIntegral T, ← triPotential_eq_potentialIntegral T₀, hT₀_verts]
    exact hq_max_isMax hqT_mem

private lemma isEquilateral_and_eq_centroidPt_of_symm_eq (T : PlaneTriangle) (P : Plane)
    (hbc : sideB T = sideC T) (hca : sideC T = sideA T)
    (hmidA : ⟪P - midpoint ℝ (vertB T) (vertC T), unitBC T⟫ = 0)
    (hmidB : ⟪P - midpoint ℝ (vertC T) (vertA T), unitCA T⟫ = 0) :
    IsEquilateral T ∧ P = centroidPt T := by
  have heq : IsEquilateral T := by rw [isEquilateral_iff]; exact ⟨hca.symm.trans hbc.symm, hbc⟩
  have horth_axis {X Y Z : Plane} {u : Plane} (hd : 0 < dist Y Z)
      (hZY : Z - Y = dist Y Z • u) (hXY_XZ : dist Z X = dist X Y)
      (hPmid : ⟪P - midpoint ℝ Y Z, u⟫ = 0) :
      ⟪P - (3 : ℝ)⁻¹ • (X + Y + Z), u⟫ = 0 := by
    let M : Plane := midpoint ℝ Y Z
    have hM_eq : M = Y + (dist Y Z / 2) • u := by
      dsimp only [M]
      rw [midpoint_eq_smul_add, invOf_eq_inv, show Y + Z = (2 : ℝ) • Y + (Z - Y) by module, hZY]
      module
    have hXM : ⟪X - M, u⟫ = 0 := by
      have hXM_Y : X - Y = (X - M) + (dist Y Z / 2) • u := by rw [hM_eq]; module
      have hXM_Z : X - Z = (X - M) - (dist Y Z / 2) • u := by
        rw [show X - Z = (X - Y) - (Z - Y) by module, hXM_Y, hZY]; module
      have hsq_eq : dist Z X ^ 2 = dist X Y ^ 2 := congrArg (· ^ 2) hXY_XZ
      rw [dist_comm Z X, dist_eq_norm_sub, dist_eq_norm_sub, hXM_Y, hXM_Z, norm_add_sq_real,
        norm_sub_sq_real, real_inner_smul_right] at hsq_eq
      have horth2 : 2 * dist Y Z * ⟪X - M, u⟫ = 0 := by linarith
      exact (mul_eq_zero.mp horth2).resolve_left (by positivity)
    have hGM : (3 : ℝ)⁻¹ • (X + Y + Z) - M = (3 : ℝ)⁻¹ • (X - M) := by
      dsimp only [M]; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have hPG : P - (3 : ℝ)⁻¹ • (X + Y + Z) = (P - M) - ((3 : ℝ)⁻¹ • (X + Y + Z) - M) := by abel
    rw [hPG, inner_sub_left, hGM, real_inner_smul_left, hPmid, hXM, mul_zero, sub_zero]
  have hG_formula : centroidPt T = (3 : ℝ)⁻¹ • (vertA T + vertB T + vertC T) := by
    rw [centroidPt_def, Simplex.centroid_eq_affineCombination,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (by simp [Finset.card_univ]) (0 : Plane),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    ext i; simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin,
      vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, ← vertA_def, ← vertB_def,
      ← vertC_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hBC_vec : vertC T - vertB T = sideA T • unitBC T := by
    rw [unitBC_def, smul_smul, mul_inv_cancel₀ (sideA_pos T).ne', one_smul]
  have hCA_vec : vertA T - vertC T = sideB T • unitCA T := by
    rw [unitCA_def, smul_smul, mul_inv_cancel₀ (sideB_pos T).ne', one_smul]
  have hinner1 : ⟪P - centroidPt T, vertC T - vertB T⟫ = 0 := by
    rw [hBC_vec, real_inner_smul_right, hG_formula,
      horth_axis (by rw [← sideA_def]; exact sideA_pos T) (by rw [← sideA_def]; exact hBC_vec)
        (by rw [← sideB_def, ← sideC_def]; exact hbc) hmidA, mul_zero]
  have hinner2 : ⟪P - centroidPt T, vertA T - vertC T⟫ = 0 := by
    rw [hCA_vec, real_inner_smul_right, hG_formula,
      show vertA T + vertB T + vertC T = vertB T + vertC T + vertA T by abel,
      horth_axis (by rw [← sideB_def]; exact sideB_pos T) (by rw [← sideB_def]; exact hCA_vec)
        (by rw [← sideC_def, ← sideA_def]; exact hca) hmidB, mul_zero]
  have hdet_ne : det2 (vertC T) (vertB T) (vertA T) ≠ 0 := by
    refine det2_ne_zero_of_not_collinear ?_
    rw [vertA_def, vertB_def, vertC_def]
    have hset : ({T.points 2, T.points 1, T.points 0} : Set Plane) =
        {T.points 0, T.points 1, T.points 2} := by ext z; simp; tauto
    rw [hset]
    exact (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  refine ⟨heq, sub_eq_zero.mp ?_⟩
  set v : Plane := P - centroidPt T
  have heq1 : v 0 * (vertB T - vertC T) 0 + v 1 * (vertB T - vertC T) 1 = 0 := by
    have h1 : ⟪v, vertB T - vertC T⟫ = 0 := by
      rw [show vertB T - vertC T = -(vertC T - vertB T) by abel, inner_neg_right, hinner1, neg_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
    simpa [PiLp.sub_apply, mul_comm] using h1
  have heq2 : v 0 * (vertA T - vertC T) 0 + v 1 * (vertA T - vertC T) 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hinner2
    simpa [PiLp.sub_apply, mul_comm] using hinner2
  have hlin0 : det2 (vertC T) (vertB T) (vertA T) * v 0 = 0 := by
    dsimp only [det2]
    linear_combination (vertA T - vertC T) 1 * heq1 - (vertB T - vertC T) 1 * heq2
  have hlin1 : det2 (vertC T) (vertB T) (vertA T) * v 1 = 0 := by
    dsimp only [det2]
    linear_combination (vertB T - vertC T) 0 * heq2 - (vertA T - vertC T) 0 * heq1
  ext i; fin_cases i
  · exact (mul_eq_zero.mp hlin0).resolve_left hdet_ne
  · exact (mul_eq_zero.mp hlin1).resolve_left hdet_ne

private lemma isEquilateral_and_eq_centroidPt_of_isMax (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ T.closedInterior) (hpot_pos : 0 < potentialIntegral T P)
    (hmax : ∀ S : PlaneTriangle, P ∈ S.closedInterior → perim S = perim T →
      potentialIntegral S P ≤ potentialIntegral T P) :
    IsEquilateral T ∧ P = centroidPt T := by
  have hsymm_eq (S : PlaneTriangle) (hperS : perim S ≤ perim T) (hPS : P ∈ S.closedInterior)
      (hgeS : potentialIntegral T P ≤ potentialIntegral S P) :
      potentialIntegral S P = potentialIntegral T P := by
    have hlam_pos : 0 < perim T / perim S := div_pos (perim_pos T) (perim_pos S)
    have hle := hmax (homothetyTriangle P hlam_pos S)
      (mem_closedInterior_homothetyTriangle P hlam_pos S hPS)
      (by rw [perim_homothetyTriangle, div_mul_cancel₀ _ (perim_pos S).ne'])
    rw [potentialIntegral_homothety P hlam_pos S hPS] at hle
    have hlam_ge : 1 ≤ perim T / perim S := (one_le_div (perim_pos S)).mpr hperS
    have hmul_ge : potentialIntegral S P ≤ (perim T / perim S) * potentialIntegral S P := by
      nlinarith [lt_of_lt_of_le hpot_pos hgeS]
    linarith
  obtain ⟨hbc, hmidA⟩ := (potentialIntegral_symmTriangleA_eq_iff T P hP).mp
    (hsymm_eq (symmTriangleA T P) (perim_symmTriangleA_le T P)
      (mem_closedInterior_symmTriangleA T P hP) (potentialIntegral_symmTriangleA_ge T P hP))
  obtain ⟨hca, hmidB⟩ := (potentialIntegral_symmTriangleB_eq_iff T P hP).mp
    (hsymm_eq (symmTriangleB T P) (perim_symmTriangleB_le T P)
      (mem_closedInterior_symmTriangleB T P hP) (potentialIntegral_symmTriangleB_ge T P hP))
  exact isEquilateral_and_eq_centroidPt_of_symm_eq T P hbc hca hmidA hmidB

private def translateTri (T : PlaneTriangle) (P : Plane) : PlaneTriangle :=
  T.map (AffineEquiv.vaddConst ℝ (-P)).toAffineMap (AffineEquiv.vaddConst ℝ (-P)).injective

private lemma points_translateTri (T : PlaneTriangle) (P : Plane) (i : Fin 3) :
    (translateTri T P).points i = -P + T.points i := by
  change (AffineEquiv.vaddConst ℝ (-P)) (T.points i) = -P + T.points i
  simp [AffineEquiv.vaddConst_apply, add_comm]

private lemma affineCombination_translateTri (T : PlaneTriangle) (P : Plane) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ (translateTri T P).points w =
      -P + Finset.univ.affineCombination ℝ T.points w := by
  change Finset.univ.affineCombination ℝ
    ((AffineEquiv.vaddConst ℝ (-P)).toAffineMap ∘ T.points) w = _
  rw [← Finset.univ.map_affineCombination _ _ hw]; simp [AffineEquiv.vaddConst_apply, add_comm]

private lemma potentialIntegral_translateTri (T : PlaneTriangle) (P : Plane) :
    potentialIntegral (translateTri T P) 0 = potentialIntegral T P := by
  rw [potentialIntegral_def, potentialIntegral_def]
  have himg : (translateTri T P).closedInterior = (-P) +ᵥ T.closedInterior := by
    ext x; simp only [mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨w, hw, hw01, hx⟩ ↦ ⟨Finset.univ.affineCombination ℝ T.points w,
        (T.affineCombination_mem_closedInterior_iff hw).mpr hw01,
        by rw [← hx, affineCombination_translateTri T P hw]⟩,
      fun ⟨Y, ⟨w, hw, hw01, hY⟩, hx⟩ ↦
        ⟨w, hw, hw01, by rw [affineCombination_translateTri T P hw, hY, hx]⟩⟩
  have hpre : (fun X : Plane ↦ (-P) + X) ⁻¹' ((-P) +ᵥ T.closedInterior) = T.closedInterior := by
    ext X; simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨Y, hY, hYX⟩ ↦ by rwa [add_left_cancel hYX.symm], fun hX ↦ ⟨X, hX, rfl⟩⟩
  rw [himg, ← (MeasureTheory.measurePreserving_add_left (volume : Measure Plane) (-P)
    ).setIntegral_preimage_emb (Homeomorph.addLeft (-P)).measurableEmbedding
    (fun z : Plane ↦ ‖z - 0‖⁻¹) ((-P) +ᵥ T.closedInterior), hpre]
  refine setIntegral_congr_fun T.measurableSet_closedInterior fun X _ ↦ ?_
  congr 1; abel_nf

private lemma perim_translateTri (T : PlaneTriangle) (P : Plane) :
    perim (translateTri T P) = perim T := by
  rw [perim_def, perim_def, sideA_def, sideB_def, sideC_def, sideA_def, sideB_def, sideC_def,
    vertA_def, vertB_def, vertC_def, vertA_def, vertB_def, vertC_def,
    points_translateTri, points_translateTri, points_translateTri]
  simp [dist_eq_norm_sub]

/-- Theorem `thm:main` (electrostatic potential inequality on the closed triangle):
for every planar triangle $T$ and every $P \in T$,
$\int_T \|X - P\|^{-1}\,dA(X) \le \frac{p}{\sqrt{3}} \log(2 + \sqrt{3})$. -/
theorem potentialIntegral_le_of_mem_closedInterior (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.closedInterior) :
    potentialIntegral T P ≤ (perim T / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
  obtain ⟨T₀, h0T₀, hperimT₀, hmaxT₀⟩ := exists_maximizer_unit_perim
  have hT₀_bound : potentialIntegral T₀ 0 = (1 / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
    have hpot_pos : 0 < potentialIntegral T₀ 0 := by
      obtain ⟨heq_u, hper_u, hG_u⟩ := equilateralUnitTri_props
      have h0u : (0 : Plane) ∈ equilateralUnitTri.closedInterior := by
        rw [← hG_u]; exact centroidPt_mem_closedInterior _
      have hp_u : 0 < potentialIntegral equilateralUnitTri 0 := by
        rw [← hG_u, potentialIntegral_eq_of_isEquilateral equilateralUnitTri heq_u, hper_u]
        have hlog : 0 < Real.log (2 + Real.sqrt 3) :=
          Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
        positivity
      exact lt_of_lt_of_le hp_u (hmaxT₀ equilateralUnitTri h0u hper_u)
    obtain ⟨heqT₀, h0G⟩ := isEquilateral_and_eq_centroidPt_of_isMax T₀ h0T₀ hpot_pos
      (fun S h0S hperS ↦ hmaxT₀ S h0S (by linarith))
    rw [h0G, potentialIntegral_eq_of_isEquilateral T₀ heqT₀, hperimT₀]
  let T₁ := translateTri T P
  have h0T₁ : (0 : Plane) ∈ T₁.closedInterior := by
    rcases hP with ⟨w, hw, hw01, hP_eq⟩
    exact ⟨w, hw, hw01, by dsimp only [T₁]; rw [affineCombination_translateTri T P hw, hP_eq,
      neg_add_cancel]⟩
  have hc_pos : 0 < (perim T₁)⁻¹ := inv_pos.mpr (perim_pos T₁)
  have hle_T₂ : potentialIntegral (homothetyTriangle 0 hc_pos T₁) 0 ≤
      (1 / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) := by
    rw [← hT₀_bound]
    exact hmaxT₀ _ (mem_closedInterior_homothetyTriangle 0 hc_pos T₁ h0T₁)
      (by rw [perim_homothetyTriangle, inv_mul_cancel₀ (perim_pos T₁).ne'])
  rw [potentialIntegral_homothety 0 hc_pos T₁ h0T₁, potentialIntegral_translateTri,
    perim_translateTri] at hle_T₂
  have hper_pos := perim_pos T
  have hmul := mul_le_mul_of_nonneg_left hle_T₂ hper_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hper_pos.ne', one_mul] at hmul
  linarith [show perim T * ((1 / Real.sqrt 3) * Real.log (2 + Real.sqrt 3)) =
    (perim T / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) by ring]

/-- Theorem `thm:main` (equality characterization on the closed triangle):
$\int_T \|X - P\|^{-1}\,dA(X) = \frac{p}{\sqrt{3}} \log(2 + \sqrt{3})$ if and only if $T$ is
equilateral and $P$ is its center. -/
theorem potentialIntegral_eq_iff_of_mem_closedInterior (T : PlaneTriangle)
    {P : Plane} (hP : P ∈ T.closedInterior) :
    potentialIntegral T P = (perim T / Real.sqrt 3) * Real.log (2 + Real.sqrt 3) ↔
      IsEquilateral T ∧ P = centroidPt T := by
  refine ⟨fun heq ↦ ?_, fun ⟨heq, hPG⟩ ↦ ?_⟩
  · have hpot_pos : 0 < potentialIntegral T P := by
      rw [heq]
      have hlog : 0 < Real.log (2 + Real.sqrt 3) :=
        Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
      positivity [perim_pos T]
    exact isEquilateral_and_eq_centroidPt_of_isMax T hP hpot_pos fun S hPS hperS ↦ by
      have hbound := potentialIntegral_le_of_mem_closedInterior S hPS
      rw [hperS] at hbound; linarith
  · rw [hPG, potentialIntegral_eq_of_isEquilateral T heq]

/-- Theorem `thm:main`: for every triangle $T$ of perimeter $p$ and every interior point
$P \in T$,
$M_T(P) \le \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$. -/
theorem avgChordLen_le (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    avgChordLen T P ≤ (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) := by
  have hP' := T.interior_subset_closedInterior hP
  have hbound := potentialIntegral_le_of_mem_closedInterior T hP'
  rw [← pi_mul_avgChordLen_eq_potentialIntegral T hP'] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr Real.pi_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] at hmul
  linarith [show Real.pi⁻¹ * ((perim T / Real.sqrt 3) * Real.log (2 + Real.sqrt 3)) =
    (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) by ring]

/-- Theorem `thm:main` (equality characterization): for every triangle $T$ of perimeter $p$ and
every interior point $P \in T$, equality $M_T(P) = \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$
holds if and only if $T$ is equilateral and $P$ is its center. -/
theorem avgChordLen_eq_iff (T : PlaneTriangle) {P : Plane} (hP : P ∈ T.interior) :
    avgChordLen T P = (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) ↔
      IsEquilateral T ∧ P = centroidPt T := by
  have hP' := T.interior_subset_closedInterior hP
  rw [← potentialIntegral_eq_iff_of_mem_closedInterior T hP',
    ← pi_mul_avgChordLen_eq_potentialIntegral T hP']
  have hpi_ne := Real.pi_ne_zero
  refine ⟨fun h ↦ by rw [h]; field_simp,
    fun h ↦ by apply mul_left_cancel₀ hpi_ne; rw [h]; field_simp⟩

end MainTheoremProof

/-! ### Section 4: Corollary for Six Classical Triangle Centers -/

section ClassicalCentersCorollary

private lemma mem_interior_of_mem_six_centers (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ ({incenterPt T, centroidPt T, symmedianPt T,
      gergonnePt T, nagelPt T, mittenpunktPt T} : Set Plane)) :
    P ∈ T.interior := by
  simp only [mem_insert_iff, mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [incenterPt_mem_interior T, centroidPt_mem_interior T, symmedianPt_mem_interior T,
    gergonnePt_mem_interior T, nagelPt_mem_interior T, mittenpunktPt_mem_interior T]

private lemma barycentricPoint_eq_centroidPt_of_diag {T : PlaneTriangle} {u : ℝ} (hu : 0 < u) :
    barycentricPoint T u u u = centroidPt T := by
  rw [barycentricPoint_def, centroidPt_def, Simplex.centroid_eq_affineCombination]; dsimp only
  have h3u : u + u + u ≠ 0 := by linarith
  have hfrac : u / (u + u + u) = 1 / 3 := by field_simp; ring
  congr 1; ext i
  rw [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  fin_cases i <;> (dsimp; rw [hfrac]; norm_num)

private lemma eq_centroidPt_of_isEquilateral_of_mem_six_centers (T : PlaneTriangle)
    (heq : IsEquilateral T) {P : Plane}
    (hP : P ∈ ({incenterPt T, centroidPt T, symmedianPt T,
      gergonnePt T, nagelPt T, mittenpunktPt T} : Set Plane)) :
    P = centroidPt T := by
  obtain ⟨hab, hbc⟩ := (isEquilateral_iff T).mp heq
  have hb_eq : sideB T = sideA T := hab.symm
  have hc_eq : sideC T = sideA T := hbc.symm.trans hab.symm
  have ha := sideA_pos T
  have hs : semiperim T = 3 / 2 * sideA T := by rw [semiperim_def, perim_def]; linarith
  have hsub : semiperim T - sideA T = sideA T / 2 := by linarith
  simp only [mem_insert_iff, mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact incenterPt_eq_centroidPt_of_isEquilateral T heq
  · rfl
  · rw [symmedianPt_def, hb_eq, hc_eq]
    exact barycentricPoint_eq_centroidPt_of_diag (sq_pos_of_pos ha)
  · rw [gergonnePt_def]; dsimp only
    rw [hb_eq, hc_eq, hsub]; exact barycentricPoint_eq_centroidPt_of_diag (by positivity)
  · rw [nagelPt_def, hb_eq, hc_eq, hsub]
    exact barycentricPoint_eq_centroidPt_of_diag (by positivity)
  · rw [mittenpunktPt_def]; dsimp only
    rw [hb_eq, hc_eq, hsub]; exact barycentricPoint_eq_centroidPt_of_diag (by positivity)

/-- For every triangle $T$ of perimeter $p$, the average chord length through each of the six
classical centers $I, G, K, G_e, N, M$ is at most $\frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$. -/
theorem avgChordLen_centers_le (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ ({incenterPt T, centroidPt T, symmedianPt T,
      gergonnePt T, nagelPt T, mittenpunktPt T} : Set Plane)) :
    avgChordLen T P ≤ (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) :=
  avgChordLen_le T (mem_interior_of_mem_six_centers T hP)

/-- For $P \in \{I, G, K, G_e, N, M\}$, equality $M_T(P) = \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$
holds if and only if $T$ is equilateral. -/
theorem avgChordLen_center_eq_iff (T : PlaneTriangle) {P : Plane}
    (hP : P ∈ ({incenterPt T, centroidPt T, symmedianPt T,
      gergonnePt T, nagelPt T, mittenpunktPt T} : Set Plane)) :
    avgChordLen T P = (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) ↔
      IsEquilateral T := by
  rw [avgChordLen_eq_iff T (mem_interior_of_mem_six_centers T hP)]
  exact ⟨fun h ↦ h.1, fun heq ↦ ⟨heq, eq_centroidPt_of_isEquilateral_of_mem_six_centers T heq hP⟩⟩

end ClassicalCentersCorollary

/-! ### Direct Jensen Proof for the Incenter -/

section JensenIncenterRemark

/-- Constant $c = \frac{\log(2 + \sqrt{3})}{\sqrt{3}}$ in the direct Jensen proof. -/
def jensenConst : ℝ := Real.log (2 + Real.sqrt 3) / Real.sqrt 3

/-- Auxiliary concave function $h(x) = \log\cot(x/2) - c\cot x$ on $(0, \pi/2)$. -/
def jensenFun (x : ℝ) : ℝ :=
  Real.log (Real.tan (x / 2))⁻¹ - jensenConst * (Real.tan x)⁻¹

theorem jensenConst_def : jensenConst = Real.log (2 + Real.sqrt 3) / Real.sqrt 3 := by
  unfold jensenConst; rfl

theorem jensenFun_def (x : ℝ) :
    jensenFun x = Real.log (Real.tan (x / 2))⁻¹ - jensenConst * (Real.tan x)⁻¹ := by
  unfold jensenFun; rfl

/-- Evaluation at the equilateral half-angle: $h(\pi/6) = 0$. -/
theorem jensenFun_pi_div_six : jensenFun (Real.pi / 6) = 0 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := Real.tan_pi_div_six
  have hcot6 : (Real.tan (Real.pi / 6))⁻¹ = Real.sqrt 3 := by rw [htan6, one_div, inv_inv]
  have h12_mem : Real.pi / 12 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set t : ℝ := (Real.tan (Real.pi / 12))⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two h12_mem.1 h12_mem.2)
  have ht_ne_one : t ≠ 1 := fun ht1 ↦ by
    have h12_eq : Real.tan (Real.pi / 12) = 1 := by simpa [t] using congrArg (·⁻¹) ht1
    have hlt := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h12_mem.1.le
      (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2) (by linarith [Real.pi_pos])
    rw [h12_eq, Real.tan_pi_div_four] at hlt; exact lt_irrefl 1 hlt
  have hcos12_ne : Real.cos (Real.pi / 12) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [h12_mem.1], h12_mem.2⟩).ne'
  have hsin12_ne : Real.sin (Real.pi / 12) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi h12_mem.1 (by linarith [Real.pi_pos])).ne'
  have hden2 : t ^ 2 - 1 ≠ 0 := fun h0 ↦
    ht_ne_one ((sq_eq_sq₀ ht_pos.le zero_le_one).mp (by linarith))
  have hdouble : Real.tan (Real.pi / 6) = 2 * t / (t ^ 2 - 1) := by
    have hcos6_ne : Real.cos (Real.pi / 6) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.cos_two_mul] at hcos6_ne
    have hcos_sin_ne : Real.cos (Real.pi / 12) ^ 2 - Real.sin (Real.pi / 12) ^ 2 ≠ 0 :=
      fun h0 ↦ hcos6_ne (by linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)])
    rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.tan_eq_sin_div_cos,
      Real.sin_two_mul, Real.cos_two_mul, show 2 * Real.cos (Real.pi / 12) ^ 2 - 1 =
        Real.cos (Real.pi / 12) ^ 2 - Real.sin (Real.pi / 12) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)]]
    dsimp only [t]; rw [Real.tan_eq_sin_div_cos, inv_div]; field_simp
  have ht_eq : t = 2 + Real.sqrt 3 := by
    rw [htan6] at hdouble
    have hsqrt3_lt : Real.sqrt 3 < 2 := (sq_lt_sq₀ hsqrt3_pos.le (by norm_num)).mp (by linarith)
    have hcross : t ^ 2 - 1 = 2 * Real.sqrt 3 * t := by
      have h1 := (div_eq_div_iff hsqrt3_pos.ne' hden2).mp hdouble; linarith
    have hsq2 : (t - Real.sqrt 3) ^ 2 = 2 ^ 2 := by nlinarith [hsqrt3_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos_case | hneg_case <;>
      linarith [ht_pos, hsqrt3_lt]
  rw [jensenFun_def, show Real.pi / 6 / 2 = Real.pi / 12 by ring,
    show (Real.tan (Real.pi / 12))⁻¹ = t from rfl, ht_eq, hcot6,
    jensenConst_def, div_mul_cancel₀ _ hsqrt3_pos.ne', sub_self]

/-- Positivity bound $2c > 1$ for $c = \frac{\log(2 + \sqrt{3})}{\sqrt{3}}$. -/
theorem two_mul_jensenConst_gt_one : 1 < 2 * jensenConst := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 :=
    (sq_lt_sq₀ (by norm_num) hsqrt3_pos.le).mp (by linarith)
  have hsqrt3_lt : Real.sqrt 3 < 2 := (sq_lt_sq₀ hsqrt3_pos.le (by norm_num)).mp (by linarith)
  have hbase_pos : 0 < 1 - Real.sqrt 3 / 4 := by linarith
  have hexp_quarter : Real.exp (Real.sqrt 3 / 4) ≤ (1 - Real.sqrt 3 / 4)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) hbase_pos, ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(Real.sqrt 3 / 4))]
  have hexp_half : Real.exp (Real.sqrt 3 / 2) ≤ ((1 - Real.sqrt 3 / 4)⁻¹) ^ 2 := by
    rw [show Real.sqrt 3 / 2 = (2 : ℕ) * (Real.sqrt 3 / 4) by norm_num; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_quarter 2
  have hquad_lt : ((1 - Real.sqrt 3 / 4)⁻¹) ^ 2 < 2 + Real.sqrt 3 := by
    rw [inv_pow, inv_lt_comm₀ (sq_pos_of_pos hbase_pos) (by positivity),
      inv_lt_iff_one_lt_mul₀ (by positivity)]
    nlinarith [hsqrt3_sq]
  have hlog_gt : Real.sqrt 3 / 2 < Real.log (2 + Real.sqrt 3) := by
    rw [← Real.log_exp (Real.sqrt 3 / 2)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt hexp_half hquad_lt)
  rw [jensenConst_def, ← mul_div_assoc, one_lt_div hsqrt3_pos]; linarith

private lemma hasDerivAt_jensenFun {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt jensenFun (-(Real.sin x)⁻¹ + jensenConst * ((Real.sin x) ^ 2)⁻¹) x := by
  have hx1 : 0 < x := hx.1; have hx_lt : x < Real.pi / 2 := hx.2
  have hx2 : x / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos_x_ne := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩).ne'
  have hcos_x2_ne := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx2.1], hx2.2⟩).ne'
  have hsin_x2_ne :=
    (Real.sin_pos_of_pos_of_lt_pi hx2.1 (lt_trans hx2.2 (half_lt_self Real.pi_pos))).ne'
  have htan_x_ne := (Real.tan_pos_of_pos_of_lt_pi_div_two hx1 hx_lt).ne'
  have htan_x2_ne := (Real.tan_pos_of_pos_of_lt_pi_div_two hx2.1 hx2.2).ne'
  have ht2 : HasDerivAt (fun t : ℝ ↦ Real.tan (t / 2))
      (((Real.cos (x / 2)) ^ 2)⁻¹ * (1 / 2)) x := by
    simpa [Function.comp_def, one_div] using
      (Real.hasDerivAt_tan hcos_x2_ne).comp x ((hasDerivAt_id x).div_const 2)
  have ht4 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.tan (t / 2))⁻¹) (-((Real.sin x)⁻¹)) x := by
    convert (ht2.inv htan_x2_ne).log (inv_ne_zero htan_x2_ne) using 1
    dsimp only [Pi.inv_apply]
    rw [Real.tan_eq_sin_div_cos, show x = 2 * (x / 2) by ring, Real.sin_two_mul]; field_simp
  have ht5 := ((Real.hasDerivAt_tan hcos_x_ne).inv htan_x_ne).const_mul jensenConst
  rw [show jensenFun = fun t ↦ Real.log (Real.tan (t / 2))⁻¹ - jensenConst * (Real.tan t)⁻¹ from
    funext jensenFun_def]
  convert ht4.sub ht5 using 1
  rw [Real.tan_eq_sin_div_cos]; field_simp; ring

/-- Second derivative formula and strict negativity on $(0, \pi/2)$:
$h''(x) = \csc x \cot x (1 - 2c\csc x) < 0$. -/
theorem deriv2_jensenFun_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    deriv (deriv jensenFun) x =
        (Real.sin x)⁻¹ * (Real.tan x)⁻¹ * (1 - 2 * jensenConst * (Real.sin x)⁻¹) ∧
      deriv (deriv jensenFun) x < 0 := by
  have hx1 : 0 < x := hx.1; have hx_lt : x < Real.pi / 2 := hx.2
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx1 (lt_trans hx_lt (half_lt_self Real.pi_pos))
  have hcos_ne := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩).ne'
  have htan_pos : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx1 hx_lt
  let g : ℝ → ℝ := fun t ↦ -(Real.sin t)⁻¹ + jensenConst * ((Real.sin t) ^ 2)⁻¹
  have hg_nhds : deriv jensenFun =ᶠ[nhds x] g :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx1 hx_lt) fun _ ht ↦ (hasDerivAt_jensenFun ht).deriv
  have hg_deriv : HasDerivAt g
      ((Real.sin x)⁻¹ * (Real.tan x)⁻¹ * (1 - 2 * jensenConst * (Real.sin x)⁻¹)) x := by
    convert ((Real.hasDerivAt_sin x).inv hsin_pos.ne').neg.add
      ((((Real.hasDerivAt_sin x).pow 2).inv (pow_ne_zero 2 hsin_pos.ne')).const_mul jensenConst)
      using 1
    rw [Real.tan_eq_sin_div_cos, Pi.pow_apply]; have hsin_ne := hsin_pos.ne'; field_simp; ring
  have hd2_eq : deriv (deriv jensenFun) x =
      (Real.sin x)⁻¹ * (Real.tan x)⁻¹ * (1 - 2 * jensenConst * (Real.sin x)⁻¹) := by
    rw [hg_nhds.deriv_eq, hg_deriv.deriv]
  have hsin_lt_one : Real.sin x < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hx_lt
  have hcsc_gt_one : 1 < (Real.sin x)⁻¹ := (one_lt_inv₀ hsin_pos).mpr hsin_lt_one
  refine ⟨hd2_eq, hd2_eq ▸ mul_neg_of_pos_of_neg
    (mul_pos (inv_pos.mpr hsin_pos) (inv_pos.mpr htan_pos))
    (by nlinarith [two_mul_jensenConst_gt_one])⟩

/-- Strict concavity of $h(x) = \log\cot(x/2) - c\cot x$ on $(0, \pi/2)$. -/
theorem strictConcaveOn_jensenFun : StrictConcaveOn ℝ (Ioo (0 : ℝ) (Real.pi / 2)) jensenFun := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ioo (0 : ℝ) (Real.pi / 2))
    (continuousOn_of_forall_continuousAt fun _ ht ↦ (hasDerivAt_jensenFun ht).continuousAt) ?_
  intro x hx; rw [isOpen_Ioo.interior_eq] at hx; exact (deriv2_jensenFun_neg hx).2

private lemma incenterPt_eq_barycentricPoint (T : PlaneTriangle) :
    incenterPt T = barycentricPoint T (sideA T) (sideB T) (sideC T) := by
  have hp_eq : sideA T + sideB T + sideC T = perim T := by rw [perim_def]
  have hp_ne := (perim_pos T).ne'
  have hsum : ∑ i : Fin 3, ![sideA T / perim T, sideB T / perim T, sideC T / perim T] i = 1 := by
    rw [Fin.sum_univ_three]; change sideA T / _ + sideB T / _ + sideC T / _ = 1
    rw [← add_div, ← add_div, hp_eq, div_self hp_ne]
  have hmem : barycentricPoint T (sideA T) (sideB T) (sideC T) ∈
      affineSpan ℝ (Set.range T.points) := by
    rw [barycentricPoint_def, hp_eq,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum (T.points 0)]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (by rw [Finset.weightedVSubOfPoint_apply]
          exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
            (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩)
              (subset_affineSpan ℝ _ ⟨0, rfl⟩)))
      (subset_affineSpan ℝ _ ⟨0, rfl⟩)
  have hr : area T = inrad T * semiperim T := area_eq_inrad_mul_semiperim T
  have hs : perim T = 2 * semiperim T := by rw [semiperim_def]; ring
  have hs_ne := (semiperim_pos T).ne'
  have hdist : ∀ i : Fin 3,
      T.signedInfDist i (barycentricPoint T (sideA T) (sideB T) (sideC T)) = inrad T := by
    intro i
    rw [barycentricPoint_def, hp_eq, T.signedInfDist_affineCombination i hsum,
      ← dist_eq_norm_vsub, ← Simplex.altitudeFoot, ← Simplex.height]
    fin_cases i
    · have h2 := two_mul_area_eq_sideA_mul_altA T; rw [altA_def] at h2
      change sideA T / perim T * T.height 0 = inrad T; rw [hs]; field_simp; linarith
    · have h2 := two_mul_area_eq_sideB_mul_altB T; rw [altB_def] at h2
      change sideB T / perim T * T.height 1 = inrad T; rw [hs]; field_simp; linarith
    · have h2 := two_mul_area_eq_sideC_mul_altC T; rw [altC_def] at h2
      change sideC T / perim T * T.height 2 = inrad T; rw [hs]; field_simp; linarith
  rw [incenterPt_def, eq_comm]
  exact (T.exists_forall_signedInfDist_eq_iff_eq_incenter hmem).mp ⟨inrad T, hdist⟩

private lemma dist_incenterPt_vert_sq {T : PlaneTriangle} {P_v Q R : Plane} {a b c : ℝ}
    (hinc : incenterPt T = (a / perim T) • P_v + (b / perim T) • Q + (c / perim T) • R)
    (hper : a + b + c = perim T) (hPQ : dist Q P_v = c) (hPR : dist R P_v = b)
    (hQR : dist Q R = a)
    (hh : (semiperim T - a) * (semiperim T - b) * (semiperim T - c) =
      (semiperim T - sideA T) * (semiperim T - sideB T) * (semiperim T - sideC T)) :
    dist (incenterPt T) P_v ^ 2 = inrad T ^ 2 + (semiperim T - a) ^ 2 := by
  have hp_ne := (perim_pos T).ne'
  have hsub : incenterPt T -ᵥ P_v = (b / perim T) • (Q -ᵥ P_v) + (c / perim T) • (R -ᵥ P_v) := by
    have hP_v : ((a + b + c) / perim T) • P_v = P_v := by rw [hper, div_self hp_ne, one_smul]
    rw [hinc, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
    calc (a / perim T) • P_v + (b / perim T) • Q + (c / perim T) • R - P_v
      _ = (a / perim T) • P_v + (b / perim T) • Q + (c / perim T) • R -
            ((a + b + c) / perim T) • P_v := by rw [hP_v]
      _ = (b / perim T) • (Q - P_v) + (c / perim T) • (R - P_v) := by
          simp only [add_div, add_smul]; abel_nf; module
  have hinner : 2 * ⟪Q -ᵥ P_v, R -ᵥ P_v⟫ = c ^ 2 + b ^ 2 - a ^ 2 := by
    have hnorm := norm_sub_sq_real (Q -ᵥ P_v) (R -ᵥ P_v)
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub,
      ← dist_eq_norm_vsub, hPQ, hPR, hQR] at hnorm; linarith
  have hIA_sq : dist (incenterPt T) P_v ^ 2 =
      ((b / perim T) * c) ^ 2 + 2 * ((b / perim T) * (c / perim T) * ⟪Q -ᵥ P_v, R -ᵥ P_v⟫) +
        ((c / perim T) * b) ^ 2 := by
    rw [dist_eq_norm_vsub, hsub, norm_add_sq_real, norm_smul, norm_smul,
      ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hPQ, hPR, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hs_def : perim T = 2 * semiperim T := by rw [semiperim_def]; ring
  have hs_ne := (semiperim_pos T).ne'
  have hheron := area_sq_eq_heron T
  rw [area_eq_inrad_mul_semiperim T, mul_assoc (semiperim T), mul_assoc (semiperim T),
    ← hh] at hheron
  rw [hIA_sq, hs_def]; field_simp
  have h1 : (2 * semiperim T) ^ 2 * inrad T ^ 2 =
      4 * semiperim T * (semiperim T - a) * (semiperim T - b) * (semiperim T - c) := by linarith
  have h2 : (2 * semiperim T) ^ 2 * (inrad T ^ 2 + (semiperim T - a) ^ 2) =
      b ^ 2 * c ^ 2 + b * c * (2 * ⟪Q -ᵥ P_v, R -ᵥ P_v⟫) + c ^ 2 * b ^ 2 := by
    rw [mul_add, h1, hinner, show c = 2 * semiperim T - a - b by linarith]; ring
  linarith [h2]

private lemma avgChordLen_incenterPt_eq (T : PlaneTriangle) :
    avgChordLen T (incenterPt T) =
      (2 * inrad T / Real.pi) *
        (Real.log (Real.tan (angleA T / 4))⁻¹ + Real.log (Real.tan (angleB T / 4))⁻¹ +
          Real.log (Real.tan (angleC T / 4))⁻¹) := by
  have hp_eq : sideA T + (sideB T + sideC T) = perim T := by rw [perim_def]; ring
  have hinc_comb :
      incenterPt T =
        (sideA T / perim T) • vertA T + (sideB T / perim T) • vertB T +
          (sideC T / perim T) • vertC T := by
    rw [incenterPt_eq_barycentricPoint, barycentricPoint_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (by rw [Fin.sum_univ_three]; change sideA T / _ + sideB T / _ + sideC T / _ = 1
            rw [← add_div, ← add_div, ← perim_def, div_self (perim_pos T).ne']) (0 : Plane),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, ← vertA_def, ← vertB_def,
      ← vertC_def, hp_eq, add_assoc]
  have hpos_cot {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) : 0 < (Real.tan (θ / 4))⁻¹ :=
    inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
  have hcot_half {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
      (Real.tan (θ / 2))⁻¹ = ((Real.tan (θ / 4))⁻¹ ^ 2 - 1) / (2 * (Real.tan (θ / 4))⁻¹) := by
    have hsin4 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : θ / 4 < Real.pi)).ne'
    have hcos4 := (Real.cos_pos_of_mem_Ioo (x := θ / 4) ⟨by linarith, by linarith⟩).ne'
    have hsin2 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : θ / 2 < Real.pi)).ne'
    have hcos2 := (Real.cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith, by linarith⟩).ne'
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div, inv_div,
      show θ / 2 = 2 * (θ / 4) by ring, Real.sin_two_mul, Real.cos_two_mul]
    field_simp; linarith [Real.sin_sq_add_cos_sq (θ / 4)]
  have hside_cot {a b c θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hb : 0 < b) (hc : 0 < c)
      (hper : a + b + c = 2 * semiperim T) (hlaw : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos θ)
      (harea : area T = 2⁻¹ * b * c * Real.sin θ) :
      semiperim T - a = inrad T * (Real.tan (θ / 2))⁻¹ := by
    have hsin2 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith : θ / 2 < Real.pi)).ne'
    have hcos2 := (Real.cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith, by linarith⟩).ne'
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne'
    have hr := (inrad_pos T).ne'; have hs := (semiperim_pos T).ne'
    have hb_ne := hb.ne'; have hc_ne := hc.ne'; have harea_r := area_eq_inrad_mul_semiperim T
    have hcos_eq : 2 * b * c * Real.cos θ = b ^ 2 + c ^ 2 - a ^ 2 := by linarith
    have hsin_eq : b * c * Real.sin θ = 2 * inrad T * semiperim T := by linarith
    have htan : (Real.tan (θ / 2))⁻¹ = (1 + Real.cos θ) / Real.sin θ := by
      rw [Real.tan_eq_sin_div_cos, inv_div, show θ = 2 * (θ / 2) by ring,
        Real.cos_two_mul, Real.sin_two_mul]; field_simp; ring
    rw [htan]; field_simp
    apply mul_right_cancel₀ (by positivity : 2 * b * c ≠ 0)
    have hsub : b + c - a = 2 * semiperim T - 2 * a := by linarith
    rw [show (semiperim T - a) * Real.sin θ * (2 * b * c) =
        2 * (b * c * Real.sin θ) * (semiperim T - a) by ring, hsin_eq,
      show 2 * (2 * inrad T * semiperim T) * (semiperim T - a) =
        inrad T * ((a + b + c) * (b + c - a)) by rw [hper, hsub]; ring,
      show inrad T * ((a + b + c) * (b + c - a)) =
        inrad T * (2 * b * c + 2 * b * c * Real.cos θ) by rw [hcos_eq]; ring]
    ring
  have hs_per : sideA T + sideB T + sideC T = 2 * semiperim T := by
    rw [semiperim_def, perim_def]; ring
  have h_sa := hside_cot (angleA_pos T) (angleA_lt_pi T) (sideB_pos T) (sideC_pos T)
    hs_per (sideA_sq_eq T) (area_eq_half_mul_sin_angleA T)
  have h_sb := hside_cot (angleB_pos T) (angleB_lt_pi T) (sideC_pos T) (sideA_pos T)
    (by linear_combination hs_per) (sideB_sq_eq T) (area_eq_half_mul_sin_angleB T)
  have h_sc := hside_cot (angleC_pos T) (angleC_lt_pi T) (sideA_pos T) (sideB_pos T)
    (by linear_combination hs_per) (sideC_sq_eq T) (area_eq_half_mul_sin_angleC T)
  have hdist_cot {P_v : Plane} {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
      (hsq : dist (incenterPt T) P_v ^ 2 = inrad T ^ 2 + (inrad T * (Real.tan (θ / 2))⁻¹) ^ 2) :
      dist (incenterPt T) P_v =
        inrad T * (((Real.tan (θ / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (θ / 4))⁻¹)) := by
    have hu_pos := hpos_cot hθ0 hθpi; have hu_ne := hu_pos.ne'; have hr_pos := inrad_pos T
    refine (sq_eq_sq₀ dist_nonneg
      (mul_nonneg hr_pos.le (div_nonneg (by positivity) (by positivity)))).mp ?_
    rw [hsq, hcot_half hθ0 hθpi]; set u : ℝ := (Real.tan (θ / 4))⁻¹; field_simp; ring
  have hIA_eq : dist (incenterPt T) (vertA T) =
      inrad T * (((Real.tan (angleA T / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (angleA T / 4))⁻¹)) :=
    hdist_cot (angleA_pos T) (angleA_lt_pi T) (by
      rw [dist_incenterPt_vert_sq hinc_comb (by rw [perim_def]) (by rw [sideC_def, dist_comm])
        (by rw [sideB_def]) (by rw [sideA_def]) rfl, h_sa])
  have hIB_eq : dist (incenterPt T) (vertB T) =
      inrad T * (((Real.tan (angleB T / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (angleB T / 4))⁻¹)) :=
    hdist_cot (angleB_pos T) (angleB_lt_pi T) (by
      rw [dist_incenterPt_vert_sq (Q := vertC T) (R := vertA T) (a := sideB T) (b := sideC T)
        (c := sideA T) (by rw [hinc_comb]; simp only [div_eq_mul_inv]; module)
        (by rw [perim_def]; ring) (by rw [sideA_def, dist_comm]) (by rw [sideC_def])
        (by rw [sideB_def]) (by ring), h_sb])
  have hIC_eq : dist (incenterPt T) (vertC T) =
      inrad T * (((Real.tan (angleC T / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (angleC T / 4))⁻¹)) :=
    hdist_cot (angleC_pos T) (angleC_lt_pi T) (by
      rw [dist_incenterPt_vert_sq (Q := vertA T) (R := vertB T) (a := sideC T) (b := sideA T)
        (c := sideB T) (by rw [hinc_comb]; simp only [div_eq_mul_inv]; module)
        (by rw [perim_def]; ring) (by rw [sideB_def, dist_comm]) (by rw [sideA_def])
        (by rw [sideC_def]) (by ring), h_sc])
  have hcot_prod {IB IC a β γ : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
      (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
      (hIB : IB = inrad T * (((Real.tan (β / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (β / 4))⁻¹)))
      (hIC : IC = inrad T * (((Real.tan (γ / 4))⁻¹ ^ 2 + 1) / (2 * (Real.tan (γ / 4))⁻¹)))
      (ha : a = inrad T * (Real.tan (β / 2))⁻¹ + inrad T * (Real.tan (γ / 2))⁻¹) :
      Real.log ((IB + IC + a) / (IB + IC - a)) =
        Real.log (Real.tan (β / 4))⁻¹ + Real.log (Real.tan (γ / 4))⁻¹ := by
    have hu_pos := hpos_cot hβ0 hβpi; have hv_pos := hpos_cot hγ0 hγpi
    rw [show (IB + IC + a) / (IB + IC - a) = (Real.tan (β / 4))⁻¹ * (Real.tan (γ / 4))⁻¹ by
        rw [hIB, hIC, ha, hcot_half hβ0 hβpi, hcot_half hγ0 hγpi]
        set u : ℝ := (Real.tan (β / 4))⁻¹; set v : ℝ := (Real.tan (γ / 4))⁻¹
        have hr_ne := (inrad_pos T).ne'; have hu_ne := hu_pos.ne'; have hv_ne := hv_pos.ne'
        have hden_eq : inrad T * ((u ^ 2 + 1) / (2 * u)) + inrad T * ((v ^ 2 + 1) / (2 * v)) -
            (inrad T * ((u ^ 2 - 1) / (2 * u)) + inrad T * ((v ^ 2 - 1) / (2 * v))) =
            inrad T * (u + v) / (u * v) := by field_simp; ring
        rw [div_eq_iff (by rw [hden_eq]; positivity [inrad_pos T]), hden_eq]; field_simp; ring,
      Real.log_mul hu_pos.ne' hv_pos.ne']
  rw [avgChordLen_eq_sum_log T (incenterPt_mem_interior T),
    distSideA_incenterPt, distSideB_incenterPt, distSideC_incenterPt,
    hcot_prod (angleB_pos T) (angleB_lt_pi T) (angleC_pos T) (angleC_lt_pi T) hIB_eq hIC_eq
      (by rw [← h_sb, ← h_sc, semiperim_def, perim_def]; ring),
    hcot_prod (angleC_pos T) (angleC_lt_pi T) (angleA_pos T) (angleA_lt_pi T) hIC_eq hIA_eq
      (by rw [← h_sc, ← h_sa, semiperim_def, perim_def]; ring),
    hcot_prod (angleA_pos T) (angleA_lt_pi T) (angleB_pos T) (angleB_lt_pi T) hIA_eq hIB_eq
      (by rw [← h_sa, ← h_sb, semiperim_def, perim_def]; ring)]
  ring

/-- Direct proof of $M_T(I) \le \frac{p}{\pi\sqrt{3}} \log(2 + \sqrt{3})$ at the incenter $I$
by applying Jensen's inequality to `jensenFun` at $(A/2, B/2, C/2)$. -/
theorem avgChordLen_incenterPt_le_via_jensen (T : PlaneTriangle) :
    avgChordLen T (incenterPt T) ≤
      (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) := by
  have hsum := angleA_add_angleB_add_angleC T
  have hA0 := angleA_pos T; have hB0 := angleB_pos T; have hC0 := angleC_pos T
  have hjensen := strictConcaveOn_jensenFun.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (p := ![angleA T / 2, angleB T / 2, angleC T / 2])
    (fun _ _ ↦ by norm_num) (by simp [Finset.sum_const, Finset.card_univ])
    (fun i _ ↦ by fin_cases i <;> exact ⟨by simp [hA0, hB0, hC0], by simp; linarith⟩)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul] at hjensen
  rw [show 1 / 3 * (angleA T / 2) + 1 / 3 * (angleB T / 2) + 1 / 3 * (angleC T / 2) =
      Real.pi / 6 by linarith, jensenFun_pi_div_six, jensenFun_def, jensenFun_def, jensenFun_def,
    show angleA T / 2 / 2 = angleA T / 4 by ring, show angleB T / 2 / 2 = angleB T / 4 by ring,
    show angleC T / 2 / 2 = angleC T / 4 by ring] at hjensen
  have hmul := mul_le_mul_of_nonneg_left
    (by linarith : Real.log (Real.tan (angleA T / 4))⁻¹ + Real.log (Real.tan (angleB T / 4))⁻¹ +
      Real.log (Real.tan (angleC T / 4))⁻¹ ≤ jensenConst * ((Real.tan (angleA T / 2))⁻¹ +
        (Real.tan (angleB T / 2))⁻¹ + (Real.tan (angleC T / 2))⁻¹))
    (div_pos (mul_pos zero_lt_two (inrad_pos T)) Real.pi_pos).le
  rw [← avgChordLen_incenterPt_eq T] at hmul
  have hs_id := semiperim_eq_inrad_mul_sum_cot_half T; rw [semiperim_def] at hs_id
  rw [show (2 * inrad T / Real.pi) * (jensenConst * ((Real.tan (angleA T / 2))⁻¹ +
      (Real.tan (angleB T / 2))⁻¹ + (Real.tan (angleC T / 2))⁻¹)) =
    (perim T / (Real.pi * Real.sqrt 3)) * Real.log (2 + Real.sqrt 3) by
    simp only [jensenConst_def]
    linear_combination -(2 * Real.log (2 + Real.sqrt 3) / (Real.pi * Real.sqrt 3)) * hs_id] at hmul
  exact hmul

end JensenIncenterRemark

end Papers.arxiv_2609_11370
