module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2608_25169.MalfattiSystem

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Equilateral Malfatti Spectrum, Non-Invariance of Disjoint Disks, and Positive-Error Basin

This module formalizes three geometric and dynamical results for the simultaneous nine-module
Line–Circle (LC) and Circle–Circle (CC) Malfatti iteration on a nondegenerate planar triangle
`T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, proved under standard Lean axioms:

1. **Exact spectral threshold on equilateral triangles**: for every equilateral planar triangle `T`,
   all interior angles equal `π / 3`, all half-angle cotangents equal `√3`, all three canonical
   Malfatti radii coincide, the largest eigenvalue of the `9 × 9` constraint Gram matrix `M` is
   `(3 + √(5 - 2 * √3)) / 2` (`∈ (2.119, 2.120)`), and the critical contraction threshold is
   `1 - 2 / λ_max(M) = (-1 + √(5 - 2 * √3)) / (3 + √(5 - 2 * √3))` (`∈ (0.056, 0.057)`).
2. **Non-invariance of pairwise disjoint disks inside the triangle**: while `malfattiConfig T`
   consists of three positive-radius closed disks contained in `convexHull ℝ (Set.range T.points)`
   with pairwise disjoint open interiors, for every nondegenerate triangle `T`, every `q < 1`, and
   every `η > 0`, there exists a configuration `X` within distance `η` of `malfattiConfig T` whose
   three closed disks lie inside `T` and are pairwise disjoint (`c_{ij}(X) > 0`), yet after a single
   update `X' = malfattiUpdate T q X` circles `0` and `1` strictly overlap (`c_{01}(X') < 0`).
3. **Positive-error orthant geometry, local convergence, and global-basin question**: the nine
   strict inequalities `l_k(X) > 0`, `c_{ij}(X) > 0` define an open configuration set whose circles
   have positive radii exceeding their constrained side distances and pairwise disjoint closed
   disks; by nonsingularity of the Malfatti constraint gradients, this positive-error orthant meets
   every neighborhood of `malfattiConfig T` and enjoys unconditional local geometric convergence
   whenever `1 - 2 / λ_max(M) < q < 1`, alongside the global-basin statement
   `MalfattiPositiveErrorBasinQuestion`.

## Main declarations

* `IsEquilateralTriangle`, `exists_isEquilateralTriangle`, `angles_eq_of_isEquilateralTriangle`,
  `cotHalf_eq_of_isEquilateralTriangle`, `malfattiRadius_eq_of_isEquilateralTriangle`,
  `ccUnitDir_malfattiCenter_of_isEquilateralTriangle`: equilateral triangle predicate, non-vacuity
  witness, interior angles, half-angle cotangents, equal Malfatti radii, and unit center directions.
* `malfattiLambdaMax_eq_of_isEquilateralTriangle`, `malfattiThreshold_eq_of_isEquilateralTriangle`,
  `malfattiLambdaMax_bounds_of_isEquilateralTriangle`,
  `malfattiThreshold_bounds_of_isEquilateralTriangle`,
  `malfatti_hasLocalGeometricConvergence_one_tenth_of_isEquilateralTriangle`: closed-form largest
  eigenvalue `(3 + √(5 - 2 * √3)) / 2`, critical threshold
  `(-1 + √(5 - 2 * √3)) / (3 + √(5 - 2 * √3))`, tight rational enclosures, and local geometric
  convergence at `q = 1 / 10`.
* `IsCirclesInTriangle`, `HasPairwiseDisjointCircleInteriors`, `isCirclesInTriangle_malfattiConfig`,
  `hasPairwiseDisjointCircleInteriors_malfattiConfig`,
  `exists_overlapping_step_near_malfattiConfig`: containment and disjoint-interior predicates,
  satisfaction at `malfattiConfig T`, and one-step overlap near `malfattiConfig T` for `q < 1`.
* `IsPositiveErrorConfig`, `isPositiveErrorConfig_geom`, `isPositiveErrorConfig_iff_lists`,
  `isOpen_setOf_isPositiveErrorConfig`, `MalfattiPositiveErrorBasinQuestion`,
  `exists_positiveError_ray_at_malfattiConfig`, `exists_local_positiveError_geometricConvergence`:
  positive-error orthant predicate, disk-separation geometry, openness, global-basin `Prop`
  formulation, positive-error ray, and unconditional local geometric convergence.

## Source correspondence

* Closed-form largest eigenvalue `λ_max(M) = (3 + √(5 - 2√3)) / 2 ≈ 2.11965684` and critical
  contraction parameter `(-1 + √(5 - 2√3)) / (3 + √(5 - 2√3)) ≈ 0.056451` for an equilateral
  triangle: Section 2.2 (`malfatti_2026.tex`, lines 707–709) of `arXiv:2608.25169`.
* Non-invariance of non-overlapping circles contained in the triangle under a single simultaneous
  LC–CC step near `X_Mal`: Section 3.4.1 (`malfatti_2026.tex`, lines 872–876) of
  `arXiv:2608.25169`.
* Positive-error orthant `l_k > 0, c_{ij} > 0`, geometric interpretation, and global convergence
  conjecture: Section 3.4.3 (`malfatti_2026.tex`, lines 919–935) of `arXiv:2608.25169`.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_25169

/-! ### 1. Equilateral Triangle Geometry, Exact `λ_max(M)`, and Critical `q` -/

/-- A planar triangle is equilateral if all three Euclidean side lengths coincide. -/
def IsEquilateralTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  sideAB T = sideBC T ∧ sideBC T = sideCA T

lemma IsEquilateralTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsEquilateralTriangle T = (sideAB T = sideBC T ∧ sideBC T = sideCA T) := by rfl

@[simp]
lemma isEquilateralTriangle_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsEquilateralTriangle T ↔ sideAB T = sideBC T ∧ sideBC T = sideCA T := by rfl

/-- Cyclic vertex permutation preserves `IsEquilateralTriangle`. -/
theorem IsEquilateralTriangle.cyc {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : IsEquilateralTriangle T) : IsEquilateralTriangle (cycTriangle T) := by
  rw [isEquilateralTriangle_iff] at h ⊢
  simp only [sideAB_cyc, sideBC_cyc, sideCA_cyc]
  exact ⟨h.2, (h.1.trans h.2).symm⟩

/-- Non-vacuity witness: there exists a nondegenerate equilateral triangle in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isEquilateralTriangle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)), IsEquilateralTriangle T := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, √3 / 2]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hind : AffineIndependent ℝ ![p0, p1, p2] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rcases i with ⟨i_val, hi⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have hsum : ∀ k : Fin 2,
        (∑ j : {x : Fin 3 // x ≠ 0}, g j • (![p0, p1, p2] j.1 -ᵥ p0)) k =
          g ⟨1, by decide⟩ * (p1 - p0) k + g ⟨2, by decide⟩ * (p2 - p0) k := by
      intro k
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
      rw [huniv, Finset.sum_pair (by decide)]
      simp [vsub_eq_sub]
    have eq0 : g ⟨1, by decide⟩ * 1 + g ⟨2, by decide⟩ * (1 / 2) = 0 := by
      simpa [p0, p1, p2] using (hsum 0).symm.trans h0
    have eq1 : g ⟨1, by decide⟩ * 0 + g ⟨2, by decide⟩ * (√3 / 2) = 0 := by
      simpa [p0, p1, p2] using (hsum 1).symm.trans h1
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have : g ⟨2, by decide⟩ * √3 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hsqrt3_ne
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    fin_cases i_val
    · exact absurd rfl hi
    · exact hg1
    · exact hg2
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![p0, p1, p2], hind⟩
  refine ⟨T, ?_⟩
  have hd01 : dist p0 p1 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p0, p1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      dist_self, zero_pow (by decide : 2 ≠ 0), Real.dist_eq]
    norm_num
  have hd12 : dist p1 p2 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p1, p2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs]
    have hsq : (1 - 1 / 2 : ℝ) ^ 2 + (0 - √3 / 2) ^ 2 = 1 := by linear_combination (1 / 4) * h3
    rw [hsq, Real.sqrt_one]
  have hd20 : dist p2 p0 = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [p2, p0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.dist_eq, sq_abs]
    have hsq : (1 / 2 - 0 : ℝ) ^ 2 + (√3 / 2 - 0) ^ 2 = 1 := by linear_combination (1 / 4) * h3
    rw [hsq, Real.sqrt_one]
  rw [isEquilateralTriangle_iff, sideAB_def, sideBC_def, sideCA_def]
  change dist p0 p1 = dist p1 p2 ∧ dist p1 p2 = dist p2 p0
  rw [hd01, hd12, hd20]
  exact ⟨rfl, rfl⟩

private lemma angleA_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    angleA T = Real.pi / 3 := by
  obtain ⟨h12, h23⟩ := hEq
  have h13 : sideAB T = sideCA T := h12.trans h23
  set u := T.points 1 - T.points 0
  set w := T.points 2 - T.points 0
  have hu : ‖u‖ = sideAB T := by rw [← dist_eq_norm, dist_comm, ← sideAB_def]
  have hw : ‖w‖ = sideAB T := by rw [← dist_eq_norm, ← sideCA_def, ← h13]
  have huw : ‖u - w‖ = sideAB T := by
    have hsub : u - w = T.points 1 - T.points 2 := by dsimp [u, w]; abel
    rw [hsub, ← dist_eq_norm, ← sideBC_def, ← h12]
  have hnsq : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real u w
  rw [hu, hw, huw] at hnsq
  have hinner : ⟪u, w⟫ = sideAB T ^ 2 / 2 := by linarith
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm u w
  have hang : InnerProductGeometry.angle u w = angleA T := by
    rw [angleA_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  rw [hang, hu, hw, hinner] at hc
  have hs_pos : 0 < sideAB T := sideAB_pos T
  have hcos : Real.cos (angleA T) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    apply mul_right_cancel₀ (pow_ne_zero 2 hs_pos.ne')
    nlinarith
  exact Real.injOn_cos ⟨(angleA_pos T).le, (angleA_lt_pi T).le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- In any equilateral triangle, all three interior angles equal `π / 3`. -/
theorem angles_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    angleA T = Real.pi / 3 ∧ angleB T = Real.pi / 3 ∧ angleC T = Real.pi / 3 :=
  ⟨angleA_eq_of_isEquilateralTriangle hEq,
    by simpa using angleA_eq_of_isEquilateralTriangle hEq.cyc,
    by simpa using angleA_eq_of_isEquilateralTriangle hEq.cyc.cyc⟩

/-- In any equilateral triangle, all three half-angle cotangents equal `√3`. -/
theorem cotHalf_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    cotHalfA T = √3 ∧ cotHalfB T = √3 ∧ cotHalfC T = √3 := by
  obtain ⟨hA, hB, hC⟩ := angles_eq_of_isEquilateralTriangle hEq
  have hpi6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [cotHalfA_def, hA, hpi6, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [cotHalfB_def, hB, hpi6, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  · rw [cotHalfC_def, hC, hpi6, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring

/-- In any equilateral triangle, all three canonical Malfatti radii are equal. -/
theorem malfattiRadius_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    malfattiRadius T 0 = malfattiRadius T 1 ∧ malfattiRadius T 1 = malfattiRadius T 2 := by
  obtain ⟨hA, hB, hC⟩ := angles_eq_of_isEquilateralTriangle hEq
  exact ⟨by rw [malfattiRadius_zero, malfattiRadius_one, hA, hB, hC],
    by rw [malfattiRadius_one, malfattiRadius_two, hA, hB, hC]⟩

/-- In any equilateral triangle, the unit center-difference vectors between consecutive Malfatti
centers coincide with the unit side directions `unitDirAB T`, `unitDirBC T`, and `unitDirCA T`. -/
theorem ccUnitDir_malfattiCenter_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    ccUnitDir (malfattiCenter T 0) (malfattiCenter T 1) = unitDirAB T ∧
      ccUnitDir (malfattiCenter T 1) (malfattiCenter T 2) = unitDirBC T ∧
      ccUnitDir (malfattiCenter T 2) (malfattiCenter T 0) = unitDirCA T := by
  obtain ⟨hr01, hr12⟩ := malfattiRadius_eq_of_isEquilateralTriangle hEq
  have hr20 : malfattiRadius T 2 = malfattiRadius T 0 := (hr01.trans hr12).symm
  have hr0_pos : 0 < malfattiRadius T 0 := malfattiRadius_pos T 0
  have h2r0_pos : 0 < 2 * malfattiRadius T 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ccUnitDir_def, malfattiCenter_one_sub_zero, ← hr01, sub_self, zero_smul, add_zero,
      ← sq, Real.sqrt_sq hr0_pos.le, NormedSpace.normalize_smul_of_pos h2r0_pos,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_unitDirAB T)]
  · rw [ccUnitDir_def, malfattiCenter_two_sub_one, ← hr12, ← hr01, sub_self, zero_smul, add_zero,
      ← sq, Real.sqrt_sq hr0_pos.le, NormedSpace.normalize_smul_of_pos h2r0_pos,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_unitDirBC T)]
  · rw [ccUnitDir_def, malfattiCenter_zero_sub_two, hr20, sub_self, zero_smul, add_zero,
      ← sq, Real.sqrt_sq hr0_pos.le, NormedSpace.normalize_smul_of_pos h2r0_pos,
      NormedSpace.normalize_eq_self_of_norm_eq_one (norm_unitDirCA T)]

private lemma equil_frame_inner_identities
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    ⟪inwardNormalAB T, inwardNormalBC T⟫ = -1 / 2 ∧
    ⟪inwardNormalBC T, inwardNormalCA T⟫ = -1 / 2 ∧
    ⟪inwardNormalCA T, inwardNormalAB T⟫ = -1 / 2 ∧
    ⟪inwardNormalAB T, unitDirBC T⟫ = √3 / 2 ∧
    ⟪inwardNormalCA T, unitDirBC T⟫ = -√3 / 2 ∧
    ⟪inwardNormalBC T, unitDirCA T⟫ = √3 / 2 ∧
    ⟪inwardNormalAB T, unitDirCA T⟫ = -√3 / 2 ∧
    ⟪inwardNormalCA T, unitDirAB T⟫ = √3 / 2 ∧
    ⟪inwardNormalBC T, unitDirAB T⟫ = -√3 / 2 ∧
    ⟪unitDirAB T, unitDirBC T⟫ = -1 / 2 ∧
    ⟪unitDirBC T, unitDirCA T⟫ = -1 / 2 ∧
    ⟪unitDirCA T, unitDirAB T⟫ = -1 / 2 := by
  obtain ⟨hA, hB, hC⟩ := angles_eq_of_isEquilateralTriangle hEq
  have hcos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin (Real.pi / 3) = √3 / 2 := Real.sin_pi_div_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_inwardNormalAB_inwardNormalBC, hB, hcos]; ring
  · have h := inner_inwardNormalAB_inwardNormalBC (cycTriangle T)
    simp only [inwardNormalAB_cyc, inwardNormalBC_cyc, angleB_cyc] at h
    rw [h, hC, hcos]; ring
  · rw [real_inner_comm, inner_inwardNormalAB_inwardNormalCA, hA, hcos]; ring
  · have h := inner_unitDirAB_inwardNormalCA (cycTriangle T)
    simp only [unitDirAB_cyc, inwardNormalCA_cyc, angleA_cyc] at h
    rw [real_inner_comm, h, hB, hsin]
  · have h := inner_inwardNormalAB_unitDirCA (cycTriangle (cycTriangle T))
    simp only [inwardNormalAB_cyc, inwardNormalBC_cyc, unitDirCA_cyc, unitDirAB_cyc,
      angleA_cyc, angleB_cyc] at h
    rw [h, hC, hsin]; ring
  · have h := inner_unitDirAB_inwardNormalCA (cycTriangle (cycTriangle T))
    simp only [unitDirAB_cyc, unitDirBC_cyc, inwardNormalCA_cyc, inwardNormalAB_cyc,
      angleA_cyc, angleB_cyc] at h
    rw [real_inner_comm, h, hC, hsin]
  · rw [inner_inwardNormalAB_unitDirCA, hA, hsin]; ring
  · rw [real_inner_comm, inner_unitDirAB_inwardNormalCA, hA, hsin]
  · rw [real_inner_comm, inner_unitDirAB_inwardNormalBC, hB, hsin]; ring
  · have h := inner_unitDirAB_unitDirCA (cycTriangle T)
    simp only [unitDirAB_cyc, unitDirCA_cyc, angleA_cyc] at h
    rw [real_inner_comm, h, hB, hcos]; ring
  · have h := inner_unitDirAB_unitDirCA (cycTriangle (cycTriangle T))
    simp only [unitDirAB_cyc, unitDirBC_cyc, unitDirCA_cyc, angleA_cyc, angleB_cyc] at h
    rw [real_inner_comm, h, hC, hcos]; ring
  · rw [real_inner_comm, inner_unitDirAB_unitDirCA, hA, hcos]; ring

private lemma equil_quadraticForm_and_norm
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T)
    (v : EuclideanSpace ℝ (Fin 9)) :
    let x0 := ⟪inwardNormalBC T, circleCenterProj 3 0 v⟫
    let y0 := ⟪unitDirBC T, circleCenterProj 3 0 v⟫
    let s0 := circleRadiusProj 3 0 v
    let x1 := ⟪inwardNormalCA T, circleCenterProj 3 1 v⟫
    let y1 := ⟪unitDirCA T, circleCenterProj 3 1 v⟫
    let s1 := circleRadiusProj 3 1 v
    let x2 := ⟪inwardNormalAB T, circleCenterProj 3 2 v⟫
    let y2 := ⟪unitDirAB T, circleCenterProj 3 2 v⟫
    let s2 := circleRadiusProj 3 2 v
    ‖v‖ ^ 2 = (x0 ^ 2 + y0 ^ 2 + s0 ^ 2) + (x1 ^ 2 + y1 ^ 2 + s1 ^ 2) +
        (x2 ^ 2 + y2 ^ 2 + s2 ^ 2) ∧
      ⟪v, (malfattiMatrixM T).toEuclideanLin v⟫ =
        ((s0 + x0 / 2) ^ 2 + (3 / 4 : ℝ) * y0 ^ 2 +
         (s1 + x1 / 2) ^ 2 + (3 / 4 : ℝ) * y1 ^ 2 +
         (s2 + x2 / 2) ^ 2 + (3 / 4 : ℝ) * y2 ^ 2) +
        (1 / 4 : ℝ) *
          (((√3 / 2 * x0 - s0) + (√3 / 2 * x1 - s1) + (y0 - y1) / 2) ^ 2 +
           ((√3 / 2 * x1 - s1) + (√3 / 2 * x2 - s2) + (y1 - y2) / 2) ^ 2 +
           ((√3 / 2 * x2 - s2) + (√3 / 2 * x0 - s0) + (y2 - y0) / 2) ^ 2) := by
  dsimp only
  set p0 := circleCenterProj 3 0 v; set p1 := circleCenterProj 3 1 v
  set p2 := circleCenterProj 3 2 v; set s0 := circleRadiusProj 3 0 v
  set s1 := circleRadiusProj 3 1 v; set s2 := circleRadiusProj 3 2 v
  set x0 := ⟪inwardNormalBC T, p0⟫; set y0 := ⟪unitDirBC T, p0⟫
  set x1 := ⟪inwardNormalCA T, p1⟫; set y1 := ⟪unitDirCA T, p1⟫
  set x2 := ⟪inwardNormalAB T, p2⟫; set y2 := ⟪unitDirAB T, p2⟫
  have hp0 : p0 = y0 • unitDirBC T + x0 • inwardNormalBC T :=
    eq_inner_smul_add_inner_smul_of_orthonormal
      (norm_unitDirBC T) (norm_inwardNormalBC T) (inner_unitDirBC_inwardNormalBC T) p0
  have hp1 : p1 = y1 • unitDirCA T + x1 • inwardNormalCA T :=
    eq_inner_smul_add_inner_smul_of_orthonormal
      (norm_unitDirCA T) (norm_inwardNormalCA T) (inner_unitDirCA_inwardNormalCA T) p1
  have hp2 : p2 = y2 • unitDirAB T + x2 • inwardNormalAB T :=
    eq_inner_smul_add_inner_smul_of_orthonormal
      (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T) p2
  have hn0 : ‖p0‖ ^ 2 = y0 ^ 2 + x0 ^ 2 :=
    norm_sq_eq_inner_sq_add_inner_sq_of_orthonormal
      (norm_unitDirBC T) (norm_inwardNormalBC T) (inner_unitDirBC_inwardNormalBC T) p0
  have hn1 : ‖p1‖ ^ 2 = y1 ^ 2 + x1 ^ 2 :=
    norm_sq_eq_inner_sq_add_inner_sq_of_orthonormal
      (norm_unitDirCA T) (norm_inwardNormalCA T) (inner_unitDirCA_inwardNormalCA T) p1
  have hn2 : ‖p2‖ ^ 2 = y2 ^ 2 + x2 ^ 2 :=
    norm_sq_eq_inner_sq_add_inner_sq_of_orthonormal
      (norm_unitDirAB T) (norm_inwardNormalAB T) (inner_unitDirAB_inwardNormalAB T) p2
  refine ⟨?_, ?_⟩
  · have hns := norm_sq_circleSystem_eq_sum (N := 3) v
    rw [Fin.sum_univ_three] at hns
    change ‖v‖ ^ 2 = (‖p0‖ ^ 2 + s0 ^ 2) + (‖p1‖ ^ 2 + s1 ^ 2) + (‖p2‖ ^ 2 + s2 ^ 2) at hns
    rw [hns, hn0, hn1, hn2]; ring
  · obtain ⟨h_nAB_nBC, h_nBC_nCA, h_nCA_nAB, h_nAB_uBC, h_nCA_uBC, h_nBC_uCA, h_nAB_uCA,
      h_nCA_uAB, h_nBC_uAB, h_uAB_uBC, h_uBC_uCA, h_uCA_uAB⟩ := equil_frame_inner_identities hEq
    obtain ⟨hu01, hu12, hu20⟩ := ccUnitDir_malfattiCenter_of_isEquilateralTriangle hEq
    have hu02 : ccUnitDir (malfattiCenter T 0) (malfattiCenter T 2) = -unitDirCA T := by
      rw [ccUnitDir_swap, hu20]
    have hquad := inner_toEuclideanLin_lcccMatrixM (malfattiLCList T) malfattiCCList
      (malfattiConfig T) v
    rw [malfattiMatrixM_def, hquad, malfattiLCList_def, malfattiCCList_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      inner_sysLCGradVec, inner_sysCCGradVec, circleCenterProj_malfattiConfig,
      lineUnitNormal_lineAB_malfattiCenter_zero, lineUnitNormal_lineCA_malfattiCenter_zero,
      lineUnitNormal_lineAB_malfattiCenter_one, lineUnitNormal_lineBC_malfattiCenter_one,
      lineUnitNormal_lineBC_malfattiCenter_two, lineUnitNormal_lineCA_malfattiCenter_two,
      hu01, hu12, hu02]
    change (1 / 2 : ℝ) *
        ((s0 - ⟪inwardNormalAB T, p0⟫) ^ 2 + ((s0 - ⟪inwardNormalCA T, p0⟫) ^ 2 +
         ((s1 - ⟪inwardNormalAB T, p1⟫) ^ 2 + ((s1 - ⟪inwardNormalBC T, p1⟫) ^ 2 +
         ((s2 - ⟪inwardNormalBC T, p2⟫) ^ 2 + ((s2 - ⟪inwardNormalCA T, p2⟫) ^ 2 + 0)))))) +
      (1 / 4 : ℝ) *
        ((⟪unitDirAB T, p1 - p0⟫ - s0 - s1) ^ 2 +
         ((⟪unitDirBC T, p2 - p1⟫ - s1 - s2) ^ 2 +
          ((⟪-unitDirCA T, p2 - p0⟫ - s0 - s2) ^ 2 + 0))) = _
    have h_nCA_nBC : ⟪inwardNormalCA T, inwardNormalBC T⟫ = -1 / 2 := by
      rw [real_inner_comm, h_nBC_nCA]
    have h_nAB_nCA : ⟪inwardNormalAB T, inwardNormalCA T⟫ = -1 / 2 := by
      rw [real_inner_comm, h_nCA_nAB]
    have h_nBC_nAB : ⟪inwardNormalBC T, inwardNormalAB T⟫ = -1 / 2 := by
      rw [real_inner_comm, h_nAB_nBC]
    have h_uAB_uCA : ⟪unitDirAB T, unitDirCA T⟫ = -1 / 2 := by rw [real_inner_comm, h_uCA_uAB]
    have h_uAB_nCA : ⟪unitDirAB T, inwardNormalCA T⟫ = √3 / 2 := by rw [real_inner_comm, h_nCA_uAB]
    have h_uAB_nBC : ⟪unitDirAB T, inwardNormalBC T⟫ = -√3 / 2 := by
      rw [real_inner_comm, h_nBC_uAB]
    have h_uBC_uAB : ⟪unitDirBC T, unitDirAB T⟫ = -1 / 2 := by rw [real_inner_comm, h_uAB_uBC]
    have h_uBC_nAB : ⟪unitDirBC T, inwardNormalAB T⟫ = √3 / 2 := by rw [real_inner_comm, h_nAB_uBC]
    have h_uBC_nCA : ⟪unitDirBC T, inwardNormalCA T⟫ = -√3 / 2 := by
      rw [real_inner_comm, h_nCA_uBC]
    have h_uCA_nAB : ⟪unitDirCA T, inwardNormalAB T⟫ = -√3 / 2 := by
      rw [real_inner_comm, h_nAB_uCA]
    have h_uCA_uBC : ⟪unitDirCA T, unitDirBC T⟫ = -1 / 2 := by rw [real_inner_comm, h_uBC_uCA]
    have h_uCA_nBC : ⟪unitDirCA T, inwardNormalBC T⟫ = √3 / 2 := by rw [real_inner_comm, h_nBC_uCA]
    have hl0 : ⟪inwardNormalAB T, p0⟫ = √3 / 2 * y0 - x0 / 2 := by
      rw [hp0, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nAB_uBC,
        h_nAB_nBC]; ring
    have hl1 : ⟪inwardNormalCA T, p0⟫ = -(√3 / 2 * y0) - x0 / 2 := by
      rw [hp0, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nCA_uBC,
        h_nCA_nBC]; ring
    have hl2 : ⟪inwardNormalAB T, p1⟫ = -(√3 / 2 * y1) - x1 / 2 := by
      rw [hp1, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nAB_uCA,
        h_nAB_nCA]; ring
    have hl3 : ⟪inwardNormalBC T, p1⟫ = √3 / 2 * y1 - x1 / 2 := by
      rw [hp1, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nBC_uCA,
        h_nBC_nCA]; ring
    have hl4 : ⟪inwardNormalBC T, p2⟫ = -(√3 / 2 * y2) - x2 / 2 := by
      rw [hp2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nBC_uAB,
        h_nBC_nAB]; ring
    have hl5 : ⟪inwardNormalCA T, p2⟫ = √3 / 2 * y2 - x2 / 2 := by
      rw [hp2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h_nCA_uAB,
        h_nCA_nAB]; ring
    have hc01 : ⟪unitDirAB T, p1 - p0⟫ =
        √3 / 2 * x0 + √3 / 2 * x1 + (y0 - y1) / 2 := by
      rw [inner_sub_right, hp1, hp0, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h_uAB_uCA, h_uAB_nCA, h_uAB_uBC, h_uAB_nBC]
      ring
    have hc12 : ⟪unitDirBC T, p2 - p1⟫ =
        √3 / 2 * x1 + √3 / 2 * x2 + (y1 - y2) / 2 := by
      rw [inner_sub_right, hp2, hp1, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h_uBC_uAB, h_uBC_nAB, h_uBC_uCA, h_uBC_nCA]
      ring
    have hc02 : ⟪-unitDirCA T, p2 - p0⟫ =
        √3 / 2 * x2 + √3 / 2 * x0 + (y2 - y0) / 2 := by
      rw [inner_neg_left, inner_sub_right, hp2, hp0, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h_uCA_uAB, h_uCA_nAB, h_uCA_uBC, h_uCA_nBC]
      ring
    rw [hl0, hl1, hl2, hl3, hl4, hl5, hc01, hc12, hc02]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) * h3

private lemma equil_mean_rayleigh_identity (x s : ℝ) :
    let D := √(5 - 2 * √3)
    2 * (D + 1) * (((3 + D) / 2) * (x ^ 2 + s ^ 2) -
        ((s + x / 2) ^ 2 + (√3 / 2 * x - s) ^ 2)) =
      ((D + 1) * x - (1 - √3) * s) ^ 2 := by
  dsimp only
  set D := √(5 - 2 * √3)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt2 : √3 < 2 := by nlinarith [h3]
  have hD_sq : D ^ 2 = 5 - 2 * √3 := Real.sq_sqrt (by linarith)
  linear_combination s ^ 2 * hD_sq - (s ^ 2 + (D + 1) / 2 * x ^ 2) * h3

private lemma equil_mean_bound (xbar ybar sbar : ℝ) :
    3 * ((sbar + xbar / 2) ^ 2 + (√3 / 2 * xbar - sbar) ^ 2 + (3 / 4 : ℝ) * ybar ^ 2) ≤
      ((3 + √(5 - 2 * √3)) / 2) * (3 * (xbar ^ 2 + ybar ^ 2 + sbar ^ 2)) := by
  set D := √(5 - 2 * √3)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt2 : √3 < 2 := by nlinarith [h3]
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith)
  have hid := equil_mean_rayleigh_identity xbar sbar
  dsimp only at hid
  have hD1 : 0 < 2 * (D + 1) := by linarith
  have hprod_nn : 0 ≤ 2 * (D + 1) * (((3 + D) / 2) * (xbar ^ 2 + sbar ^ 2) -
      ((sbar + xbar / 2) ^ 2 + (√3 / 2 * xbar - sbar) ^ 2)) := by
    rw [hid]; exact sq_nonneg _
  have hxs := nonneg_of_mul_nonneg_right hprod_nn hD1
  have hy : (3 / 4 : ℝ) * ybar ^ 2 ≤ ((3 + D) / 2) * ybar ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ybar)
  linarith

private lemma equil_zero_mean_bound (dx0 dx1 dx2 dy0 dy1 dy2 ds0 ds1 ds2 : ℝ)
    (hdy : (dy0 - dy1) ^ 2 + (dy1 - dy2) ^ 2 + (dy2 - dy0) ^ 2 =
      3 * (dy0 ^ 2 + dy1 ^ 2 + dy2 ^ 2)) :
    (ds0 + dx0 / 2) ^ 2 + (ds1 + dx1 / 2) ^ 2 + (ds2 + dx2 / 2) ^ 2 +
      (3 / 4 : ℝ) * (dy0 ^ 2 + dy1 ^ 2 + dy2 ^ 2) +
      (1 / 4 : ℝ) *
        ((-(√3 / 2 * dx2 - ds2) + (dy0 - dy1) / 2) ^ 2 +
         (-(√3 / 2 * dx0 - ds0) + (dy1 - dy2) / 2) ^ 2 +
         (-(√3 / 2 * dx1 - ds1) + (dy2 - dy0) / 2) ^ 2) ≤
    2 * ((dx0 ^ 2 + dy0 ^ 2 + ds0 ^ 2) + (dx1 ^ 2 + dy1 ^ 2 + ds1 ^ 2) +
         (dx2 ^ 2 + dy2 ^ 2 + ds2 ^ 2)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : √3 < 2 := by nlinarith [h3]
  have hcs : ∀ a b : ℝ, (-a + b) ^ 2 ≤ (3 / 2 : ℝ) * a ^ 2 + 3 * b ^ 2 := fun a b ↦ by
    have hsq := sq_nonneg (a + 2 * b)
    linarith
  have hpair : ∀ u w : ℝ,
      (w + u / 2) ^ 2 + (3 / 8 : ℝ) * (√3 / 2 * u - w) ^ 2 ≤ 2 * (u ^ 2 + w ^ 2) := by
    intro u w
    have hident : 2 * (u ^ 2 + w ^ 2) - ((w + u / 2) ^ 2 + (3 / 8 : ℝ) * (√3 / 2 * u - w) ^ 2) =
        ((1 - 3 * √3 / 8) / 2) * (u - w) ^ 2 +
        (31 / 32 + 3 * √3 / 16) * u ^ 2 + (1 / 8 + 3 * √3 / 16) * w ^ 2 := by
      linear_combination -(3 / 32 : ℝ) * u ^ 2 * h3
    have h1 := mul_nonneg (by linarith : 0 ≤ (1 - 3 * √3 / 8) / 2) (sq_nonneg (u - w))
    have h2 := mul_nonneg (by linarith : 0 ≤ 31 / 32 + 3 * √3 / 16) (sq_nonneg u)
    have h3' := mul_nonneg (by linarith : 0 ≤ 1 / 8 + 3 * √3 / 16) (sq_nonneg w)
    linarith
  have hc0 := hcs (√3 / 2 * dx2 - ds2) ((dy0 - dy1) / 2)
  have hc1 := hcs (√3 / 2 * dx0 - ds0) ((dy1 - dy2) / 2)
  have hc2 := hcs (√3 / 2 * dx1 - ds1) ((dy2 - dy0) / 2)
  have hp0 := hpair dx0 ds0
  have hp1 := hpair dx1 ds1
  have hp2 := hpair dx2 ds2
  have hdy_nn : 0 ≤ dy0 ^ 2 + dy1 ^ 2 + dy2 ^ 2 := by positivity
  linarith

private lemma equil_algebraic_rayleigh_le (x0 y0 s0 x1 y1 s1 x2 y2 s2 : ℝ) :
    ((s0 + x0 / 2) ^ 2 + (3 / 4 : ℝ) * y0 ^ 2 +
     (s1 + x1 / 2) ^ 2 + (3 / 4 : ℝ) * y1 ^ 2 +
     (s2 + x2 / 2) ^ 2 + (3 / 4 : ℝ) * y2 ^ 2) +
    (1 / 4 : ℝ) *
      (((√3 / 2 * x0 - s0) + (√3 / 2 * x1 - s1) + (y0 - y1) / 2) ^ 2 +
       ((√3 / 2 * x1 - s1) + (√3 / 2 * x2 - s2) + (y1 - y2) / 2) ^ 2 +
       ((√3 / 2 * x2 - s2) + (√3 / 2 * x0 - s0) + (y2 - y0) / 2) ^ 2) ≤
    ((3 + √(5 - 2 * √3)) / 2) *
      ((x0 ^ 2 + y0 ^ 2 + s0 ^ 2) + (x1 ^ 2 + y1 ^ 2 + s1 ^ 2) +
       (x2 ^ 2 + y2 ^ 2 + s2 ^ 2)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt2 : √3 < 2 := by nlinarith [h3]
  have hD_pos : 0 < √(5 - 2 * √3) := Real.sqrt_pos.mpr (by linarith)
  have hD_sq : √(5 - 2 * √3) ^ 2 = 5 - 2 * √3 := Real.sq_sqrt (by linarith)
  have h2_le_lam : (2 : ℝ) ≤ (3 + √(5 - 2 * √3)) / 2 := by
    have hD_gt1 : 1 < √(5 - 2 * √3) := by nlinarith [hD_sq, hD_pos, hsqrt3_lt2]
    linarith
  have hm := equil_mean_bound ((x0 + x1 + x2) / 3) ((y0 + y1 + y2) / 3) ((s0 + s1 + s2) / 3)
  have hz := equil_zero_mean_bound
    (x0 - (x0 + x1 + x2) / 3) (x1 - (x0 + x1 + x2) / 3) (x2 - (x0 + x1 + x2) / 3)
    (y0 - (y0 + y1 + y2) / 3) (y1 - (y0 + y1 + y2) / 3) (y2 - (y0 + y1 + y2) / 3)
    (s0 - (s0 + s1 + s2) / 3) (s1 - (s0 + s1 + s2) / 3) (s2 - (s0 + s1 + s2) / 3)
    (by ring)
  have hnn : 0 ≤
      ((x0 - (x0 + x1 + x2) / 3) ^ 2 + (y0 - (y0 + y1 + y2) / 3) ^ 2 +
       (s0 - (s0 + s1 + s2) / 3) ^ 2) +
      ((x1 - (x0 + x1 + x2) / 3) ^ 2 + (y1 - (y0 + y1 + y2) / 3) ^ 2 +
       (s1 - (s0 + s1 + s2) / 3) ^ 2) +
      ((x2 - (x0 + x1 + x2) / 3) ^ 2 + (y2 - (y0 + y1 + y2) / 3) ^ 2 +
       (s2 - (s0 + s1 + s2) / 3) ^ 2) := by positivity
  have hz' := hz.trans (mul_le_mul_of_nonneg_right h2_le_lam hnn)
  have hcomb := add_le_add hm hz'
  refine (le_of_eq_of_le ?_ hcomb).trans_eq ?_
  · ring
  · ring

/-- For every equilateral planar triangle `T`, the largest eigenvalue of the `9 × 9` Malfatti
constraint Gram matrix `malfattiMatrixM T` equals `(3 + √(5 - 2 * √3)) / 2`. -/
theorem malfattiLambdaMax_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    malfattiLambdaMax T = (3 + √(5 - 2 * √3)) / 2 := by
  set D := √(5 - 2 * √3)
  set lam := (3 + D) / 2
  apply le_antisymm
  · rw [malfattiLambdaMax_def, symmMaxEigenvalue_le_iff]
    intro v
    obtain ⟨hn, hq⟩ := equil_quadraticForm_and_norm hEq v
    rw [hq, hn]
    exact equil_algebraic_rayleigh_le _ _ _ _ _ _ _ _ _
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_lt2 : √3 < 2 := by nlinarith [h3]
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith)
    let xs : ℝ := (1 - √3) / 2
    let ss : ℝ := (D + 1) / 2
    have hss_pos : 0 < ss := by dsimp [ss]; linarith
    let P_eig : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![xs • inwardNormalBC T, xs • inwardNormalCA T, xs • inwardNormalAB T]
    let r_eig : Fin 3 → ℝ := fun _ ↦ ss
    let v : EuclideanSpace ℝ (Fin 9) := mkCircleSystemState (N := 3) P_eig r_eig
    obtain ⟨hn, hq⟩ := equil_quadraticForm_and_norm hEq v
    have hc_eig : ∀ i : Fin 3, circleCenterProj 3 i v = P_eig i :=
      fun i ↦ circleCenterProj_mkCircleSystemState P_eig r_eig i
    have hs_all : ∀ i : Fin 3, circleRadiusProj 3 i v = ss :=
      fun i ↦ circleRadiusProj_mkCircleSystemState P_eig r_eig i
    have hx0 : ⟪inwardNormalBC T, circleCenterProj 3 0 v⟫ = xs := by
      rw [hc_eig 0]; change ⟪inwardNormalBC T, xs • inwardNormalBC T⟫ = xs
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_inwardNormalBC]; ring
    have hy0 : ⟪unitDirBC T, circleCenterProj 3 0 v⟫ = 0 := by
      rw [hc_eig 0]; change ⟪unitDirBC T, xs • inwardNormalBC T⟫ = 0
      rw [real_inner_smul_right, inner_unitDirBC_inwardNormalBC, mul_zero]
    have hx1 : ⟪inwardNormalCA T, circleCenterProj 3 1 v⟫ = xs := by
      rw [hc_eig 1]; change ⟪inwardNormalCA T, xs • inwardNormalCA T⟫ = xs
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_inwardNormalCA]; ring
    have hy1 : ⟪unitDirCA T, circleCenterProj 3 1 v⟫ = 0 := by
      rw [hc_eig 1]; change ⟪unitDirCA T, xs • inwardNormalCA T⟫ = 0
      rw [real_inner_smul_right, inner_unitDirCA_inwardNormalCA, mul_zero]
    have hx2 : ⟪inwardNormalAB T, circleCenterProj 3 2 v⟫ = xs := by
      rw [hc_eig 2]; change ⟪inwardNormalAB T, xs • inwardNormalAB T⟫ = xs
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_inwardNormalAB]; ring
    have hy2 : ⟪unitDirAB T, circleCenterProj 3 2 v⟫ = 0 := by
      rw [hc_eig 2]; change ⟪unitDirAB T, xs • inwardNormalAB T⟫ = 0
      rw [real_inner_smul_right, inner_unitDirAB_inwardNormalAB, mul_zero]
    rw [hx0, hy0, hx1, hy1, hx2, hy2, hs_all 0, hs_all 1, hs_all 2] at hn hq
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0, norm_zero] at hn
      nlinarith [sq_nonneg xs, sq_pos_of_pos hss_pos]
    have hid := equil_mean_rayleigh_identity xs ss
    have hrhs_zero : (D + 1) * xs - (1 - √3) * ss = 0 := by dsimp [xs, ss]; ring
    dsimp only [D] at hid hrhs_zero ⊢
    rw [hrhs_zero, zero_pow (by decide : 2 ≠ 0)] at hid
    have hD1_ne : 2 * (√(5 - 2 * √3) + 1) ≠ 0 := by linarith
    have heq_mean : (ss + xs / 2) ^ 2 + (√3 / 2 * xs - ss) ^ 2 =
        lam * (xs ^ 2 + ss ^ 2) := by
      have h0 := (mul_eq_zero.mp hid).resolve_left hD1_ne
      dsimp only [lam]; linarith
    have hray : lam * ‖v‖ ^ 2 ≤ ⟪v, (malfattiMatrixM T).toEuclideanLin v⟫ := by
      rw [hn, hq]
      linear_combination -3 * heq_mean
    rw [malfattiLambdaMax_def]
    exact le_symmMaxEigenvalue_of_rayleigh
      (malfattiMatrixM T) (isHermitian_malfattiMatrixM T) hv_ne hray

/-- For every equilateral planar triangle `T`, the critical lower contraction threshold
`1 - 2 / malfattiLambdaMax T` equals `(-1 + √(5 - 2 * √3)) / (3 + √(5 - 2 * √3))`. -/
theorem malfattiThreshold_eq_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    1 - 2 / malfattiLambdaMax T = (-1 + √(5 - 2 * √3)) / (3 + √(5 - 2 * √3)) := by
  rw [malfattiLambdaMax_eq_of_isEquilateralTriangle hEq]
  have hpos : 0 < 3 + √(5 - 2 * √3) := by positivity
  field_simp [hpos.ne']
  ring

/-- Tight rational enclosure `2.119 < malfattiLambdaMax T < 2.120` for any equilateral planar
triangle `T`. -/
theorem malfattiLambdaMax_bounds_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    (2119 / 1000 : ℝ) < malfattiLambdaMax T ∧ malfattiLambdaMax T < (2120 / 1000 : ℝ) := by
  rw [malfattiLambdaMax_eq_of_isEquilateralTriangle hEq]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : 2 * √3 < 5 - (1238 / 1000 : ℝ) ^ 2 := by nlinarith [h3]
  have hsqrt3_gt : 5 - (1240 / 1000 : ℝ) ^ 2 < 2 * √3 := by nlinarith [h3, hsqrt3_pos]
  set D := √(5 - 2 * √3)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by linarith)
  have hD_sq : D ^ 2 = 5 - 2 * √3 := Real.sq_sqrt (by linarith)
  have hD_low : (1238 / 1000 : ℝ) < D := by nlinarith [hD_sq, hD_pos, hsqrt3_lt]
  have hD_high : D < (1240 / 1000 : ℝ) := by nlinarith [hD_sq, hD_pos, hsqrt3_gt]
  exact ⟨by linarith, by linarith⟩

/-- Tight rational enclosure `0.056 < 1 - 2 / malfattiLambdaMax T < 0.057` for any equilateral
planar triangle `T`. -/
theorem malfattiThreshold_bounds_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    (56 / 1000 : ℝ) < 1 - 2 / malfattiLambdaMax T ∧
      1 - 2 / malfattiLambdaMax T < (57 / 1000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := malfattiLambdaMax_bounds_of_isEquilateralTriangle hEq
  have hpos : 0 < malfattiLambdaMax T := by linarith
  have hd1 : 2 / malfattiLambdaMax T < 2 / (2119 / 1000 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hlo
  have hd2 : 2 / (2120 / 1000 : ℝ) < 2 / malfattiLambdaMax T :=
    div_lt_div_of_pos_left (by norm_num) hpos hhi
  exact ⟨by linarith, by linarith⟩

/-- On any equilateral planar triangle `T`, `q = 1 / 10` strictly exceeds the triangle-dependent
contraction threshold `1 - 2 / malfattiLambdaMax T` (despite `1 / 10 < 1 / 2`) and therefore yields
local geometric convergence of `malfattiUpdate T (1 / 10)` to `malfattiConfig T`. -/
theorem malfatti_hasLocalGeometricConvergence_one_tenth_of_isEquilateralTriangle
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hEq : IsEquilateralTriangle T) :
    HasLocalGeometricConvergence (malfattiUpdate T (1 / 10)) (malfattiConfig T) :=
  malfatti_hasLocalGeometricConvergence_of_gt_threshold T
    ((malfattiThreshold_bounds_of_isEquilateralTriangle hEq).2.trans (by norm_num)) (by norm_num)

/-! ### 2. Non-Invariance of Pairwise Disjoint Disks Contained in the Triangle -/

/-- All three circles encoded by a nine-dimensional state `X` have strictly positive radii and
closed Euclidean disks contained in `convexHull ℝ (Set.range T.points)`. -/
def IsCirclesInTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) : Prop :=
  ∀ i : Fin 3, 0 < circleRadiusProj 3 i X ∧
    Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X) ⊆
      convexHull ℝ (Set.range T.points)

lemma IsCirclesInTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) :
    IsCirclesInTriangle T X =
      ∀ i : Fin 3, 0 < circleRadiusProj 3 i X ∧
        Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X) ⊆
          convexHull ℝ (Set.range T.points) := by rfl

/-- The three open Euclidean disks encoded by `X` are pairwise disjoint. -/
def HasPairwiseDisjointCircleInteriors (X : EuclideanSpace ℝ (Fin 9)) : Prop :=
  Pairwise fun i j : Fin 3 ↦
    Disjoint (Metric.ball (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
      (Metric.ball (circleCenterProj 3 j X) (circleRadiusProj 3 j X))

lemma HasPairwiseDisjointCircleInteriors_def (X : EuclideanSpace ℝ (Fin 9)) :
    HasPairwiseDisjointCircleInteriors X =
      Pairwise fun i j : Fin 3 ↦
        Disjoint (Metric.ball (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
          (Metric.ball (circleCenterProj 3 j X) (circleRadiusProj 3 j X)) := by rfl

private lemma affineSpan_range_triangle_eq_top
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hcard := T.independent.finrank_vectorSpan_add_one
  simp only [Fintype.card_fin] at hcard
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨T.points 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩).mp hdir

private lemma mem_convexHull_triangle_of_inwardNormal_nonneg
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (hBC : 0 ≤ ⟪inwardNormalBC T, x - T.points 1⟫)
    (hCA : 0 ≤ ⟪inwardNormalCA T, x - T.points 2⟫)
    (hAB : 0 ≤ ⟪inwardNormalAB T, x - T.points 0⟫) :
    x ∈ convexHull ℝ (Set.range T.points) := by
  have hx_span : x ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_range_triangle_eq_top T]; trivial
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_span
  refine affineCombination_mem_convexHull (fun i _ ↦ ?_) hw1
  have hsub : ∀ j : Fin 3,
      Finset.univ.affineCombination ℝ T.points w - T.points j =
        ∑ k : Fin 3, w k • (T.points k - T.points j) := fun j ↦ by
    simpa only [vsub_eq_sub] using
      (Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w T.points (T.points j) hw1).symm
  fin_cases i
  · have h := congrArg (fun v ↦ ⟪inwardNormalBC T, v⟫) (hsub 1)
    rw [Fin.sum_univ_three, sub_self, smul_zero, add_zero, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_inwardNormalBC_sub_eq_zero,
      mul_zero, add_zero] at h
    exact nonneg_of_mul_nonneg_left (h ▸ hBC) (inner_inwardNormalBC_opp_pos T)
  · have h := congrArg (fun v ↦ ⟪inwardNormalCA T, v⟫) (hsub 2)
    rw [Fin.sum_univ_three, sub_self, smul_zero, add_zero, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_inwardNormalCA_sub_eq_zero,
      mul_zero, zero_add] at h
    exact nonneg_of_mul_nonneg_left (h ▸ hCA) (inner_inwardNormalCA_opp_pos T)
  · have h := congrArg (fun v ↦ ⟪inwardNormalAB T, v⟫) (hsub 0)
    rw [Fin.sum_univ_three, sub_self, smul_zero, zero_add, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, inner_inwardNormalAB_sub_eq_zero,
      mul_zero, zero_add] at h
    exact nonneg_of_mul_nonneg_left (h ▸ hAB) (inner_inwardNormalAB_opp_pos T)

private lemma closedBall_subset_convexHull_triangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {P : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hBC : r ≤ ⟪inwardNormalBC T, P - T.points 1⟫)
    (hCA : r ≤ ⟪inwardNormalCA T, P - T.points 2⟫)
    (hAB : r ≤ ⟪inwardNormalAB T, P - T.points 0⟫) :
    Metric.closedBall P r ⊆ convexHull ℝ (Set.range T.points) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hbound : ∀ {n q : EuclideanSpace ℝ (Fin 2)}, ‖n‖ = 1 → r ≤ ⟪n, P - q⟫ →
      0 ≤ ⟪n, x - q⟫ := by
    intro n q hn hPq
    have hcs : |⟪n, x - P⟫| ≤ r := by
      calc |⟪n, x - P⟫| ≤ ‖n‖ * ‖x - P‖ := abs_real_inner_le_norm n (x - P)
        _ = ‖x - P‖ := by rw [hn, one_mul]
        _ ≤ r := hx
    have hsplit : x - q = (P - q) + (x - P) := by abel
    rw [hsplit, inner_add_right]
    linarith [(abs_le.mp hcs).1]
  exact mem_convexHull_triangle_of_inwardNormal_nonneg T x
    (hbound (norm_inwardNormalBC T) hBC)
    (hbound (norm_inwardNormalCA T) hCA)
    (hbound (norm_inwardNormalAB T) hAB)

private lemma malfattiSphere_zero_closedBall_subset_convexHull
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Metric.closedBall (malfattiCenter T 0) (malfattiRadius T 0) ⊆
      convexHull ℝ (Set.range T.points) := by
  refine closedBall_subset_convexHull_triangle T ?_ ?_ ?_
  · set t := malfattiRadius T 0 / T.inradius
    have ht1 : t < 1 := (div_lt_one T.inradius_pos).mpr (malfattiRadius_lt_inradius T 0)
    have hrel : malfattiCenter T 0 - T.points 1 =
        (1 - t) • (T.points 0 - T.points 1) + t • (T.incenter - T.points 1) := by
      rw [malfattiCenter_def, AffineMap.lineMap_apply_module']
      module
    have ht_mul : t * T.inradius = malfattiRadius T 0 :=
      div_mul_cancel₀ _ T.inradius_pos.ne'
    rw [hrel, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_inwardNormalBC_incenter, ht_mul]
    have hpos := mul_pos (sub_pos.mpr ht1) (inner_inwardNormalBC_opp_pos T)
    linarith
  · have hsplit : malfattiCenter T 0 - T.points 2 =
        (malfattiCenter T 0 - T.points 0) + (T.points 0 - T.points 2) := by abel
    rw [hsplit, inner_add_right, inner_inwardNormalCA_malfattiCenter_zero,
      inner_inwardNormalCA_sub_eq_zero, add_zero]
  · exact (inner_inwardNormalAB_malfattiCenter_zero T).symm.le

private lemma range_cycTriangle_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set.range (cycTriangle T).points = Set.range T.points := by
  ext x; simp only [Set.mem_range]; refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨2, by simp⟩; exact ⟨0, by simp⟩]
  · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨2, by simp⟩; exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]

/-- The canonical Malfatti configuration `malfattiConfig T` consists of three positive-radius
closed disks contained in `convexHull ℝ (Set.range T.points)`. -/
theorem isCirclesInTriangle_malfattiConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsCirclesInTriangle T (malfattiConfig T) := by
  rw [IsCirclesInTriangle_def]; intro i
  rw [circleCenterProj_malfattiConfig, circleRadiusProj_malfattiConfig]
  refine ⟨malfattiRadius_pos T i, ?_⟩
  fin_cases i
  · exact malfattiSphere_zero_closedBall_subset_convexHull T
  · have h := malfattiSphere_zero_closedBall_subset_convexHull (cycTriangle T)
    have hc : malfattiCenter (cycTriangle T) 0 = malfattiCenter T 1 := by simp [malfattiCenter_def]
    have hr : malfattiRadius (cycTriangle T) 0 = malfattiRadius T 1 := by simp
    rwa [range_cycTriangle_points, hc, hr] at h
  · have h := malfattiSphere_zero_closedBall_subset_convexHull (cycTriangle (cycTriangle T))
    have hc : malfattiCenter (cycTriangle (cycTriangle T)) 0 = malfattiCenter T 2 := by
      simp [malfattiCenter_def]
    have hr : malfattiRadius (cycTriangle (cycTriangle T)) 0 = malfattiRadius T 2 := by simp
    rwa [range_cycTriangle_points, range_cycTriangle_points, hc, hr] at h

private lemma disjoint_ball_of_add_le_dist {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (h : r₁ + r₂ ≤ dist P₁ P₂) :
    Disjoint (Metric.ball P₁ r₁) (Metric.ball P₂ r₂) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [Metric.mem_ball] at hz1 hz2
  linarith [dist_triangle_left P₁ P₂ z]

private lemma disjoint_closedBall_of_add_lt_dist {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (h : r₁ + r₂ < dist P₁ P₂) :
    Disjoint (Metric.closedBall P₁ r₁) (Metric.closedBall P₂ r₂) := by
  rw [Set.disjoint_left]; intro z hz1 hz2
  rw [Metric.mem_closedBall] at hz1 hz2
  linarith [dist_triangle_left P₁ P₂ z]

/-- The three open Euclidean disks of `malfattiConfig T` are pairwise disjoint. -/
theorem hasPairwiseDisjointCircleInteriors_malfattiConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    HasPairwiseDisjointCircleInteriors (malfattiConfig T) := by
  rw [HasPairwiseDisjointCircleInteriors_def]; intro i j hij
  simp only [circleCenterProj_malfattiConfig, circleRadiusProj_malfattiConfig]
  exact disjoint_ball_of_add_le_dist (dist_malfattiCenter_eq T hij).symm.le

private lemma pairwise_disjoint_closedBall_of_ccError_pos {X : EuclideanSpace ℝ (Fin 9)}
    (hcc : ∀ m : Fin 3, 0 < malfattiCCError m X) :
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
        (Metric.closedBall (circleCenterProj 3 j X) (circleRadiusProj 3 j X))) ∧
      HasPairwiseDisjointCircleInteriors X := by
  have h0 := hcc 0; have h1 := hcc 1; have h2 := hcc 2
  simp only [malfattiCCError_zero, malfattiCCError_one, malfattiCCError_two,
    sysCCError_def, ccContactError_def] at h0 h1 h2
  have hd01 : circleRadiusProj 3 0 X + circleRadiusProj 3 1 X <
      dist (circleCenterProj 3 0 X) (circleCenterProj 3 1 X) := by
    rw [dist_comm, dist_eq_norm]; linarith
  have hd12 : circleRadiusProj 3 1 X + circleRadiusProj 3 2 X <
      dist (circleCenterProj 3 1 X) (circleCenterProj 3 2 X) := by
    rw [dist_comm, dist_eq_norm]; linarith
  have hd02 : circleRadiusProj 3 0 X + circleRadiusProj 3 2 X <
      dist (circleCenterProj 3 0 X) (circleCenterProj 3 2 X) := by
    rw [dist_comm, dist_eq_norm]; linarith
  have hclosed : Pairwise (fun i j : Fin 3 ↦
      Disjoint (Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
        (Metric.closedBall (circleCenterProj 3 j X) (circleRadiusProj 3 j X))) := by
    intro i j hij; apply disjoint_closedBall_of_add_lt_dist
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd01
    · exact hd02
    · change circleRadiusProj 3 1 X + circleRadiusProj 3 0 X <
        dist (circleCenterProj 3 1 X) (circleCenterProj 3 0 X)
      rw [dist_comm, add_comm]; exact hd01
    · exact absurd rfl hij
    · exact hd12
    · change circleRadiusProj 3 2 X + circleRadiusProj 3 0 X <
        dist (circleCenterProj 3 2 X) (circleCenterProj 3 0 X)
      rw [dist_comm, add_comm]; exact hd02
    · change circleRadiusProj 3 2 X + circleRadiusProj 3 1 X <
        dist (circleCenterProj 3 2 X) (circleCenterProj 3 1 X)
      rw [dist_comm, add_comm]; exact hd12
    · exact absurd rfl hij
  exact ⟨hclosed, fun _ _ hij ↦
    (hclosed hij).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall⟩

private lemma not_disjoint_ball_of_ccContactError_neg
    {P₀ P₁ : EuclideanSpace ℝ (Fin 2)} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hneg : ccContactError P₀ r₀ P₁ r₁ < 0) :
    ¬ Disjoint (Metric.ball P₀ r₀) (Metric.ball P₁ r₁) := by
  rw [ccContactError_def] at hneg
  set d := ‖P₁ - P₀‖
  have hd_lt : d < r₀ + r₁ := by linarith
  rw [Set.not_disjoint_iff]
  by_cases hd0 : d = 0
  · have hP : P₁ = P₀ := sub_eq_zero.mp (norm_eq_zero.mp hd0)
    exact ⟨P₀, Metric.mem_ball_self hr₀, hP ▸ Metric.mem_ball_self hr₁⟩
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    let lo := max 0 (d - r₁); let hi := min d r₀
    have hlo_lt_hi : lo < hi := by
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      exact ⟨⟨hd_pos, by linarith⟩, ⟨hr₀, by linarith⟩⟩
    let s := (lo + hi) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith [le_max_left 0 (d - r₁)]
    have hs_lt_r0 : s < r₀ := by dsimp [s]; linarith [min_le_right d r₀]
    have hs_lt_d : s < d := by dsimp [s]; linarith [min_le_left d r₀]
    have hd_sub_s_lt_r1 : d - s < r₁ := by dsimp [s]; linarith [le_max_right 0 (d - r₁)]
    let t := s / d
    have ht_pos : 0 < t := div_pos hs_pos hd_pos
    have ht_lt1 : t < 1 := (div_lt_one hd_pos).mpr hs_lt_d
    refine ⟨P₀ + t • (P₁ - P₀), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      change t * d < r₀; rwa [div_mul_cancel₀ s hd_pos.ne']
    · rw [Metric.mem_ball, dist_eq_norm,
        show P₀ + t • (P₁ - P₀) - P₁ = (t - 1) • (P₁ - P₀) by module,
        norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
      change -(t - 1) * d < r₁
      have hmul : -(t - 1) * d = d - s := by dsimp [t]; field_simp [hd_pos.ne']; ring
      rwa [hmul]

private lemma norm_ccUnitDir_sub_lt_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖ccUnitDir (malfattiCenter T 1) (malfattiCenter T 2) -
      ccUnitDir (malfattiCenter T 0) (malfattiCenter T 2)‖ < 2 := by
  set P0 := malfattiCenter T 0
  set P1 := malfattiCenter T 1
  set P2 := malfattiCenter T 2
  set u12 := ccUnitDir P1 P2
  set u02 := ccUnitDir P0 P2
  have hu12 : ‖u12‖ = 1 := norm_ccUnitDir (malfattiCenter_ne T (by decide))
  have hu02 : ‖u02‖ = 1 := norm_ccUnitDir (malfattiCenter_ne T (by decide))
  have hsum_ne : u12 + u02 ≠ 0 := by
    intro hsum
    have hu02_eq : u02 = -u12 := eq_neg_of_add_eq_zero_right hsum
    have hP20 : P2 - P0 = (malfattiRadius T 0 + malfattiRadius T 2) • u02 := by
      have h := (norm_sub_smul_ccUnitDir P0 P2).symm
      rwa [norm_malfattiCenter_sub_eq T (by decide), add_comm (malfattiRadius T 2)] at h
    have hP21 : P2 - P1 = (malfattiRadius T 1 + malfattiRadius T 2) • u12 := by
      have h := (norm_sub_smul_ccUnitDir P1 P2).symm
      rwa [norm_malfattiCenter_sub_eq T (by decide), add_comm (malfattiRadius T 2)] at h
    have hP10 : P1 - P0 =
        -((malfattiRadius T 0 + malfattiRadius T 1 + 2 * malfattiRadius T 2) • u12) := by
      calc P1 - P0 = (P2 - P0) - (P2 - P1) := by abel
        _ = (malfattiRadius T 0 + malfattiRadius T 2) • (-u12) -
              (malfattiRadius T 1 + malfattiRadius T 2) • u12 := by rw [hP20, hP21, hu02_eq]
        _ = -((malfattiRadius T 0 + malfattiRadius T 1 + 2 * malfattiRadius T 2) • u12) := by
              module
    have hr0 := malfattiRadius_pos T 0
    have hr1 := malfattiRadius_pos T 1
    have hr2 := malfattiRadius_pos T 2
    have hn10 : ‖P1 - P0‖ = malfattiRadius T 0 + malfattiRadius T 1 := by
      rw [norm_malfattiCenter_sub_eq T (by decide), add_comm]
    rw [hP10, norm_neg, norm_smul, Real.norm_eq_abs, hu12, mul_one,
      abs_of_pos (by positivity)] at hn10
    linarith
  have hpos_add : 0 < ‖u12 + u02‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum_ne)
  have hpar : ‖u12 - u02‖ ^ 2 + ‖u12 + u02‖ ^ 2 = 4 := by
    rw [norm_sub_sq_real, norm_add_sq_real, hu12, hu02]; ring
  have hsq : ‖u12 - u02‖ ^ 2 < 2 ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- **Non-Invariance of Pairwise Disjoint Disks Contained in the Triangle**: for every
nondegenerate planar triangle `T`, every contraction parameter `q < 1`, and every `η > 0`, there
exists an initial configuration `X` within distance `η` of `malfattiConfig T` whose three circles
have positive radii, closed disks contained in `convexHull ℝ (Set.range T.points)`, and strictly
positive circle-circle separations (`c_m(X) > 0`, hence pairwise disjoint closed and open disks),
yet after a single update `X' = malfattiUpdate T q X` circles `0` and `1` strictly overlap
(`c_0(X') < 0` and `¬ HasPairwiseDisjointCircleInteriors X'`). -/
theorem exists_overlapping_step_near_malfattiConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {q : ℝ} (hq : q < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ X : EuclideanSpace ℝ (Fin 9),
      ‖X - malfattiConfig T‖ < η ∧
      IsCirclesInTriangle T X ∧
      (∀ m : Fin 3, 0 < malfattiCCError m X) ∧
      Pairwise (fun i j : Fin 3 ↦
        Disjoint (Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
          (Metric.closedBall (circleCenterProj 3 j X) (circleRadiusProj 3 j X))) ∧
      HasPairwiseDisjointCircleInteriors X ∧
      malfattiCCError 0 (malfattiUpdate T q X) < 0 ∧
      ¬ HasPairwiseDisjointCircleInteriors (malfattiUpdate T q X) := by
  set r0 := malfattiRadius T 0
  set r1 := malfattiRadius T 1
  set r2 := malfattiRadius T 2
  have hr0 : 0 < r0 := malfattiRadius_pos T 0
  have hr1 : 0 < r1 := malfattiRadius_pos T 1
  have hr2 : 0 < r2 := malfattiRadius_pos T 2
  let δ : ℝ := min (r2 / 2) (η / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hr2) (by positivity)
  have hδ_lt_r2 : δ < r2 := (min_le_left _ _).trans_lt (half_lt_self hr2)
  have hδ_le_η3 : δ ≤ η / 3 := min_le_right _ _
  let Y0 : EuclideanSpace ℝ (Fin 9) := malfattiConfig T - circleRadiusEmbed 3 2 δ
  let stateOf : ℝ → EuclideanSpace ℝ (Fin 9) := fun ε ↦ Y0 - circleRadiusEmbed 3 0 ε
  have hstate_cont : Continuous stateOf :=
    continuous_const.sub (circleRadiusEmbed 3 0).continuous
  have hstate_c : ∀ ε : ℝ, ∀ i : Fin 3,
      circleCenterProj 3 i (stateOf ε) = malfattiCenter T i := fun ε i ↦ by
    dsimp [stateOf, Y0]
    rw [map_sub, map_sub, circleCenterProj_malfattiConfig,
      circleCenterProj_circleRadiusEmbed, circleCenterProj_circleRadiusEmbed, sub_zero, sub_zero]
  have hstate_r0 : ∀ ε : ℝ, circleRadiusProj 3 0 (stateOf ε) = r0 - ε := fun ε ↦ by
    dsimp [stateOf, Y0]
    rw [map_sub, map_sub, circleRadiusProj_malfattiConfig,
      circleRadiusProj_circleRadiusEmbed_of_ne (by decide), sub_zero,
      circleRadiusProj_circleRadiusEmbed_self]
  have hstate_r1 : ∀ ε : ℝ, circleRadiusProj 3 1 (stateOf ε) = r1 := fun ε ↦ by
    dsimp [stateOf, Y0]
    rw [map_sub, map_sub, circleRadiusProj_malfattiConfig,
      circleRadiusProj_circleRadiusEmbed_of_ne (by decide),
      circleRadiusProj_circleRadiusEmbed_of_ne (by decide), sub_zero, sub_zero]
  have hstate_r2 : ∀ ε : ℝ, circleRadiusProj 3 2 (stateOf ε) = r2 - δ := fun ε ↦ by
    dsimp [stateOf, Y0]
    rw [map_sub, map_sub, circleRadiusProj_malfattiConfig,
      circleRadiusProj_circleRadiusEmbed_self,
      circleRadiusProj_circleRadiusEmbed_of_ne (by decide), sub_zero]
  have hY0_reg : stateOf 0 ∈ malfattiRegularSet T := by
    rw [malfattiRegularSet_def, mem_lcccRegularSet_iff]
    have hm := (mem_lcccRegularSet_iff _ _ _).mp
      (malfattiRegularSet_def T ▸ malfattiConfig_mem_malfattiRegularSet T)
    exact ⟨fun e he ↦ by rw [hstate_c 0 e.1, ← circleCenterProj_malfattiConfig]; exact hm.1 e he,
      fun e he ↦ by
        rw [hstate_c 0 e.1, hstate_c 0 e.2, ← circleCenterProj_malfattiConfig,
          ← circleCenterProj_malfattiConfig]
        exact hm.2 e he⟩
  set α := (1 - q) / 4 * δ
  have hα_pos : 0 < α := mul_pos (div_pos (sub_pos.mpr hq) (by norm_num)) hδ_pos
  set Y0' := malfattiUpdate T q (stateOf 0)
  have hY0'_proj :
      circleCenterProj 3 0 Y0' =
        malfattiCenter T 0 + α • ccUnitDir (malfattiCenter T 0) (malfattiCenter T 2) ∧
      circleRadiusProj 3 0 Y0' = r0 + α ∧
      circleCenterProj 3 1 Y0' =
        malfattiCenter T 1 + α • ccUnitDir (malfattiCenter T 1) (malfattiCenter T 2) ∧
      circleRadiusProj 3 1 Y0' = r1 + α := by
    have hl0 : sysLCError (N := 3) (0, lineAB T) (stateOf 0) = 0 := by
      rw [sysLCError_def, lcContactError_def, hstate_c 0 0, hstate_r0 0, sub_zero,
        linePointDist_lineAB_malfattiCenter_zero]; exact sub_self _
    have hl1 : sysLCError (N := 3) (0, lineCA T) (stateOf 0) = 0 := by
      rw [sysLCError_def, lcContactError_def, hstate_c 0 0, hstate_r0 0, sub_zero,
        linePointDist_lineCA_malfattiCenter_zero]; exact sub_self _
    have hl2 : sysLCError (N := 3) (1, lineAB T) (stateOf 0) = 0 := by
      rw [sysLCError_def, lcContactError_def, hstate_c 0 1, hstate_r1 0,
        linePointDist_lineAB_malfattiCenter_one]; exact sub_self _
    have hl3 : sysLCError (N := 3) (1, lineBC T) (stateOf 0) = 0 := by
      rw [sysLCError_def, lcContactError_def, hstate_c 0 1, hstate_r1 0,
        linePointDist_lineBC_malfattiCenter_one]; exact sub_self _
    have hc01 : sysCCError (N := 3) (0, 1) (stateOf 0) = 0 := by
      rw [sysCCError_def, ccContactError_def, hstate_c 0 0, hstate_c 0 1, hstate_r0 0,
        hstate_r1 0, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r0, r1]; ring
    have hc12 : sysCCError (N := 3) (1, 2) (stateOf 0) = δ := by
      rw [sysCCError_def, ccContactError_def, hstate_c 0 1, hstate_c 0 2, hstate_r1 0,
        hstate_r2 0, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r1, r2]; ring
    have hc02 : sysCCError (N := 3) (0, 2) (stateOf 0) = δ := by
      rw [sysCCError_def, ccContactError_def, hstate_c 0 0, hstate_c 0 2, hstate_r0 0,
        hstate_r2 0, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r0, r2]; ring
    have hY0'_eq : Y0' = stateOf 0 +
        sysLCCorrection (N := 3) q (2, lineBC T) (stateOf 0) +
        sysLCCorrection (N := 3) q (2, lineCA T) (stateOf 0) +
        sysCCCorrection (N := 3) q (1, 2) (stateOf 0) +
        sysCCCorrection (N := 3) q (0, 2) (stateOf 0) := by
      dsimp only [Y0']
      rw [malfattiUpdate_def, lcccUpdate_def, malfattiLCList_def, malfattiCCList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hz0 : sysLCCorrection (N := 3) q (0, lineAB T) (stateOf 0) = 0 := by
        simp [sysLCCorrection_def, hl0]
      have hz1 : sysLCCorrection (N := 3) q (0, lineCA T) (stateOf 0) = 0 := by
        simp [sysLCCorrection_def, hl1]
      have hz2 : sysLCCorrection (N := 3) q (1, lineAB T) (stateOf 0) = 0 := by
        simp [sysLCCorrection_def, hl2]
      have hz3 : sysLCCorrection (N := 3) q (1, lineBC T) (stateOf 0) = 0 := by
        simp [sysLCCorrection_def, hl3]
      have hzc01 : sysCCCorrection (N := 3) q (0, 1) (stateOf 0) = 0 := by
        simp [sysCCCorrection_def, hc01]
      rw [hz0, hz1, hz2, hz3, hzc01]
      abel
    have hlc_c : ∀ {k : Fin 3} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), k ≠ 2 →
        circleCenterProj 3 k (sysLCCorrection (N := 3) q (2, L) (stateOf 0)) = 0 := fun L hk ↦ by
      rw [sysLCCorrection_def, map_sub, circleCenterProj_circleCenterEmbed_of_ne hk,
        circleCenterProj_circleRadiusEmbed, sub_self]
    have hlc_r : ∀ {k : Fin 3} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), k ≠ 2 →
        circleRadiusProj 3 k (sysLCCorrection (N := 3) q (2, L) (stateOf 0)) = 0 := fun L hk ↦ by
      rw [sysLCCorrection_def, map_sub, circleRadiusProj_circleCenterEmbed,
        circleRadiusProj_circleRadiusEmbed_of_ne hk, sub_self]
    have hcc_c_fst : ∀ (i : Fin 3), i ≠ 2 →
        circleCenterProj 3 i (sysCCCorrection (N := 3) q (i, 2) (stateOf 0)) =
          ((1 - q) / 4 * sysCCError (N := 3) (i, 2) (stateOf 0)) •
            ccUnitDir (malfattiCenter T i) (malfattiCenter T 2) := fun i hi ↦ by
      rw [sysCCCorrection_def, map_add, map_add, map_add,
        circleCenterProj_circleCenterEmbed_self, circleCenterProj_circleRadiusEmbed,
        circleCenterProj_circleCenterEmbed_of_ne hi, circleCenterProj_circleRadiusEmbed,
        hstate_c 0 i, hstate_c 0 2]; abel
    have hcc_c_ne : ∀ {k i : Fin 3}, k ≠ i → k ≠ 2 →
        circleCenterProj 3 k (sysCCCorrection (N := 3) q (i, 2) (stateOf 0)) = 0 := fun hk1 hk2 ↦ by
      rw [sysCCCorrection_def, map_add, map_add, map_add,
        circleCenterProj_circleCenterEmbed_of_ne hk1, circleCenterProj_circleRadiusEmbed,
        circleCenterProj_circleCenterEmbed_of_ne hk2, circleCenterProj_circleRadiusEmbed]; abel
    have hcc_r_fst : ∀ (i : Fin 3), i ≠ 2 →
        circleRadiusProj 3 i (sysCCCorrection (N := 3) q (i, 2) (stateOf 0)) =
          (1 - q) / 4 * sysCCError (N := 3) (i, 2) (stateOf 0) := fun i hi ↦ by
      rw [sysCCCorrection_def, map_add, map_add, map_add,
        circleRadiusProj_circleCenterEmbed, circleRadiusProj_circleRadiusEmbed_self,
        circleRadiusProj_circleCenterEmbed, circleRadiusProj_circleRadiusEmbed_of_ne hi]; ring
    have hcc_r_ne : ∀ {k i : Fin 3}, k ≠ i → k ≠ 2 →
        circleRadiusProj 3 k (sysCCCorrection (N := 3) q (i, 2) (stateOf 0)) = 0 := fun hk1 hk2 ↦ by
      rw [sysCCCorrection_def, map_add, map_add, map_add,
        circleRadiusProj_circleCenterEmbed, circleRadiusProj_circleRadiusEmbed_of_ne hk1,
        circleRadiusProj_circleCenterEmbed, circleRadiusProj_circleRadiusEmbed_of_ne hk2]; ring
    rw [hY0'_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_add, map_add, map_add, map_add, hstate_c 0 0, hlc_c _ (by decide),
        hlc_c _ (by decide), hcc_c_ne (by decide) (by decide), hcc_c_fst 0 (by decide), hc02]
      dsimp [α]; abel
    · rw [map_add, map_add, map_add, map_add, hstate_r0 0, hlc_r _ (by decide),
        hlc_r _ (by decide), hcc_r_ne (by decide) (by decide), hcc_r_fst 0 (by decide), hc02]
      dsimp [α]; ring
    · rw [map_add, map_add, map_add, map_add, hstate_c 0 1, hlc_c _ (by decide),
        hlc_c _ (by decide), hcc_c_fst 1 (by decide), hcc_c_ne (by decide) (by decide), hc12]
      dsimp [α]; abel
    · rw [map_add, map_add, map_add, map_add, hstate_r1 0, hlc_r _ (by decide),
        hlc_r _ (by decide), hcc_r_fst 1 (by decide), hcc_r_ne (by decide) (by decide), hc12]
      dsimp [α]; ring
  have hY0'_cc_neg : malfattiCCError 0 Y0' < 0 := by
    rw [malfattiCCError_zero, sysCCError_def, ccContactError_def,
      hY0'_proj.1, hY0'_proj.2.1, hY0'_proj.2.2.1, hY0'_proj.2.2.2]
    set u12 := ccUnitDir (malfattiCenter T 1) (malfattiCenter T 2)
    set u02 := ccUnitDir (malfattiCenter T 0) (malfattiCenter T 2)
    have hsplit : (malfattiCenter T 1 + α • u12) - (malfattiCenter T 0 + α • u02) =
        (malfattiCenter T 1 - malfattiCenter T 0) + α • (u12 - u02) := by module
    have htri := norm_add_le (malfattiCenter T 1 - malfattiCenter T 0) (α • (u12 - u02))
    rw [norm_malfattiCenter_sub_eq T (by decide), norm_smul, Real.norm_eq_abs,
      abs_of_pos hα_pos] at htri
    rw [hsplit]
    have hlt2 : ‖u12 - u02‖ < 2 := norm_ccUnitDir_sub_lt_two T
    have hmul : α * ‖u12 - u02‖ < α * 2 := mul_lt_mul_of_pos_left hlt2 hα_pos
    dsimp [r0, r1] at htri ⊢
    linarith
  have hupd_contAt : ContinuousAt (malfattiUpdate T q) (stateOf 0) :=
    (contDiffOn_malfattiUpdate T q).continuousOn.continuousAt
      ((isOpen_malfattiRegularSet T).mem_nhds hY0_reg)
  have hcc0_cont : Continuous (malfattiCCError 0) := by
    have hfun : malfattiCCError 0 = fun Z : EuclideanSpace ℝ (Fin 9) ↦
        ‖circleCenterProj 3 1 Z - circleCenterProj 3 0 Z‖ -
          circleRadiusProj 3 0 Z - circleRadiusProj 3 1 Z := by
      ext Z; simp [sysCCError_def, ccContactError_def]
    rw [hfun]
    exact ((((circleCenterProj 3 1).continuous.sub (circleCenterProj 3 0).continuous).norm).sub
      (circleRadiusProj 3 0).continuous).sub (circleRadiusProj 3 1).continuous
  have hcomp_cc : ContinuousAt (fun ε : ℝ ↦ malfattiCCError 0 (malfattiUpdate T q (stateOf ε))) 0 :=
    hcc0_cont.continuousAt.comp (hupd_contAt.comp hstate_cont.continuousAt)
  have hcomp_r0 :
      ContinuousAt (fun ε : ℝ ↦ circleRadiusProj 3 0 (malfattiUpdate T q (stateOf ε))) 0 :=
    (circleRadiusProj 3 0).continuous.continuousAt.comp (hupd_contAt.comp hstate_cont.continuousAt)
  have hcomp_r1 :
      ContinuousAt (fun ε : ℝ ↦ circleRadiusProj 3 1 (malfattiUpdate T q (stateOf ε))) 0 :=
    (circleRadiusProj 3 1).continuous.continuousAt.comp (hupd_contAt.comp hstate_cont.continuousAt)
  have hr0'_pos0 : 0 < circleRadiusProj 3 0 Y0' := by rw [hY0'_proj.2.1]; linarith
  have hr1'_pos0 : 0 < circleRadiusProj 3 1 Y0' := by rw [hY0'_proj.2.2.2]; linarith
  have hev : ∀ᶠ ε : ℝ in nhds 0,
      malfattiCCError 0 (malfattiUpdate T q (stateOf ε)) < 0 ∧
      0 < circleRadiusProj 3 0 (malfattiUpdate T q (stateOf ε)) ∧
      0 < circleRadiusProj 3 1 (malfattiUpdate T q (stateOf ε)) :=
    Filter.inter_mem (hcomp_cc.eventually (gt_mem_nhds hY0'_cc_neg))
      (Filter.inter_mem (hcomp_r0.eventually (lt_mem_nhds hr0'_pos0))
        (hcomp_r1.eventually (lt_mem_nhds hr1'_pos0)))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (min (r0 / 2) (η / 3)) (ρ / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hr0) (by positivity)) (half_pos hρ_pos)
  have hε_lt_r0 : ε < r0 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr0)
  have hε_le_η3 : ε ≤ η / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_ρ : dist ε 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
  obtain ⟨hcc_neg_step, hr0'_pos, hr1'_pos⟩ := hρ hε_lt_ρ
  let X := stateOf ε
  have hcc_pos : ∀ m : Fin 3, 0 < malfattiCCError m X := by
    intro m
    fin_cases m
    · change 0 < malfattiCCError 0 X
      rw [malfattiCCError_zero, sysCCError_def, ccContactError_def, hstate_c ε 0, hstate_c ε 1,
        hstate_r0 ε, hstate_r1 ε, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r0, r1]; linarith
    · change 0 < malfattiCCError 1 X
      rw [malfattiCCError_one, sysCCError_def, ccContactError_def, hstate_c ε 1, hstate_c ε 2,
        hstate_r1 ε, hstate_r2 ε, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r1, r2]; linarith
    · change 0 < malfattiCCError 2 X
      rw [malfattiCCError_two, sysCCError_def, ccContactError_def, hstate_c ε 0, hstate_c ε 2,
        hstate_r0 ε, hstate_r2 ε, norm_malfattiCenter_sub_eq T (by decide)]
      dsimp [r0, r2]; linarith
  obtain ⟨hclosed_disj, hopen_disj⟩ := pairwise_disjoint_closedBall_of_ccError_pos hcc_pos
  refine ⟨X, ?_, ?_, hcc_pos, hclosed_disj, hopen_disj, hcc_neg_step, ?_⟩
  · have hdiff : X - malfattiConfig T = -(circleRadiusEmbed 3 2 δ + circleRadiusEmbed 3 0 ε) := by
      dsimp [X, stateOf, Y0]; abel
    have hn_δ : ‖circleRadiusEmbed 3 2 δ‖ = δ :=
      (sq_eq_sq₀ (norm_nonneg _) hδ_pos.le).mp (norm_sq_circleRadiusEmbed 3 2 δ)
    have hn_ε : ‖circleRadiusEmbed 3 0 ε‖ = ε :=
      (sq_eq_sq₀ (norm_nonneg _) hε_pos.le).mp (norm_sq_circleRadiusEmbed 3 0 ε)
    have htri := norm_add_le (circleRadiusEmbed 3 2 δ) (circleRadiusEmbed 3 0 ε)
    rw [hdiff, norm_neg]; linarith
  · rw [IsCirclesInTriangle_def]
    have hmal := isCirclesInTriangle_malfattiConfig T
    rw [IsCirclesInTriangle_def] at hmal
    have hr_bounds : ∀ i : Fin 3, 0 < circleRadiusProj 3 i X ∧
        circleRadiusProj 3 i X ≤ malfattiRadius T i := by
      intro i; fin_cases i
      · change 0 < circleRadiusProj 3 0 X ∧ circleRadiusProj 3 0 X ≤ r0
        rw [hstate_r0 ε]; exact ⟨by linarith, by linarith⟩
      · change 0 < circleRadiusProj 3 1 X ∧ circleRadiusProj 3 1 X ≤ r1
        rw [hstate_r1 ε]; exact ⟨hr1, le_rfl⟩
      · change 0 < circleRadiusProj 3 2 X ∧ circleRadiusProj 3 2 X ≤ r2
        rw [hstate_r2 ε]; exact ⟨by linarith, by linarith⟩
    intro i
    have hmi := (hmal i).2
    rw [circleCenterProj_malfattiConfig, circleRadiusProj_malfattiConfig] at hmi
    rw [hstate_c ε i]
    exact ⟨(hr_bounds i).1, (Metric.closedBall_subset_closedBall (hr_bounds i).2).trans hmi⟩
  · intro hpair
    have h01 := hpair (by decide : (0 : Fin 3) ≠ 1)
    rw [malfattiCCError_zero, sysCCError_def] at hcc_neg_step
    exact not_disjoint_ball_of_ccContactError_neg hr0'_pos hr1'_pos hcc_neg_step h01

/-! ### 3. Positive-Error Orthant Geometry, Local Convergence, and Open Basin Question -/

/-- A nine-dimensional circle configuration `X` belongs to the positive-error orthant of `T` if
all six line-circle contact errors and all three circle-circle contact errors are strictly
positive. -/
def IsPositiveErrorConfig (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) : Prop :=
  (∀ k : Fin 6, 0 < malfattiLCError T k X) ∧ (∀ m : Fin 3, 0 < malfattiCCError m X)

lemma IsPositiveErrorConfig_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 9)) :
    IsPositiveErrorConfig T X =
      ((∀ k : Fin 6, 0 < malfattiLCError T k X) ∧ (∀ m : Fin 3, 0 < malfattiCCError m X)) := by
  rfl

@[simp]
lemma isPositiveErrorConfig_iff {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {X : EuclideanSpace ℝ (Fin 9)} :
    IsPositiveErrorConfig T X ↔
      (∀ k : Fin 6, 0 < malfattiLCError T k X) ∧ (∀ m : Fin 3, 0 < malfattiCCError m X) := by
  rfl

/-- Geometric characterization of the positive-error orthant: every circle has strictly positive
radius strictly exceeding the Euclidean distance from its center to both constrained sides of `T`,
and the three closed Euclidean disks (hence also their open interiors) are pairwise disjoint. -/
theorem isPositiveErrorConfig_geom
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {X : EuclideanSpace ℝ (Fin 9)}
    (h : IsPositiveErrorConfig T X) :
    (∀ i : Fin 3, 0 < circleRadiusProj 3 i X) ∧
    linePointDist (lineAB T) (circleCenterProj 3 0 X) < circleRadiusProj 3 0 X ∧
    linePointDist (lineCA T) (circleCenterProj 3 0 X) < circleRadiusProj 3 0 X ∧
    linePointDist (lineAB T) (circleCenterProj 3 1 X) < circleRadiusProj 3 1 X ∧
    linePointDist (lineBC T) (circleCenterProj 3 1 X) < circleRadiusProj 3 1 X ∧
    linePointDist (lineBC T) (circleCenterProj 3 2 X) < circleRadiusProj 3 2 X ∧
    linePointDist (lineCA T) (circleCenterProj 3 2 X) < circleRadiusProj 3 2 X ∧
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (Metric.closedBall (circleCenterProj 3 i X) (circleRadiusProj 3 i X))
        (Metric.closedBall (circleCenterProj 3 j X) (circleRadiusProj 3 j X))) ∧
    HasPairwiseDisjointCircleInteriors X := by
  obtain ⟨hlc, hcc⟩ := h
  have h0 := hlc 0; have h1 := hlc 1; have h2 := hlc 2
  have h3 := hlc 3; have h4 := hlc 4; have h5 := hlc 5
  simp only [malfattiLCError_zero, malfattiLCError_one, malfattiLCError_two,
    malfattiLCError_three, malfattiLCError_four, malfattiLCError_five,
    sysLCError_def, lcContactError_def] at h0 h1 h2 h3 h4 h5
  obtain ⟨hclosed, hopen⟩ := pairwise_disjoint_closedBall_of_ccError_pos hcc
  have hr_pos : ∀ i : Fin 3, 0 < circleRadiusProj 3 i X := by
    intro i
    fin_cases i
    · change 0 < circleRadiusProj 3 0 X
      linarith [linePointDist_nonneg (lineAB T) (circleCenterProj 3 0 X)]
    · change 0 < circleRadiusProj 3 1 X
      linarith [linePointDist_nonneg (lineAB T) (circleCenterProj 3 1 X)]
    · change 0 < circleRadiusProj 3 2 X
      linarith [linePointDist_nonneg (lineBC T) (circleCenterProj 3 2 X)]
  exact ⟨hr_pos, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    hclosed, hopen⟩

/-- List-indexed characterization of `IsPositiveErrorConfig` via `malfattiLCList` and
`malfattiCCList`. -/
theorem isPositiveErrorConfig_iff_lists
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (X : EuclideanSpace ℝ (Fin 9)) :
    IsPositiveErrorConfig T X ↔
      (∀ e ∈ malfattiLCList T, 0 < sysLCError e X) ∧
      (∀ e ∈ malfattiCCList, 0 < sysCCError e X) := by
  rw [isPositiveErrorConfig_iff, malfattiLCList_def, malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨hlc, hcc⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlc, hcc⟩ ↦ ⟨?_, ?_⟩⟩
  · exact ⟨malfattiLCError_zero T X ▸ hlc 0, malfattiLCError_one T X ▸ hlc 1,
      malfattiLCError_two T X ▸ hlc 2, malfattiLCError_three T X ▸ hlc 3,
      malfattiLCError_four T X ▸ hlc 4, malfattiLCError_five T X ▸ hlc 5⟩
  · exact ⟨malfattiCCError_zero X ▸ hcc 0, malfattiCCError_one X ▸ hcc 1,
      malfattiCCError_two X ▸ hcc 2⟩
  · intro k; fin_cases k
    · change 0 < malfattiLCError T 0 X; rw [malfattiLCError_zero]; exact hlc.1
    · change 0 < malfattiLCError T 1 X; rw [malfattiLCError_one]; exact hlc.2.1
    · change 0 < malfattiLCError T 2 X; rw [malfattiLCError_two]; exact hlc.2.2.1
    · change 0 < malfattiLCError T 3 X; rw [malfattiLCError_three]; exact hlc.2.2.2.1
    · change 0 < malfattiLCError T 4 X; rw [malfattiLCError_four]; exact hlc.2.2.2.2.1
    · change 0 < malfattiLCError T 5 X; rw [malfattiLCError_five]; exact hlc.2.2.2.2.2
  · intro m; fin_cases m
    · change 0 < malfattiCCError 0 X; rw [malfattiCCError_zero]; exact hcc.1
    · change 0 < malfattiCCError 1 X; rw [malfattiCCError_one]; exact hcc.2.1
    · change 0 < malfattiCCError 2 X; rw [malfattiCCError_two]; exact hcc.2.2

private lemma isOpen_forall_list {α E : Type*} [TopologicalSpace E] (l : List α)
    (P : α → E → Prop) (h : ∀ a ∈ l, IsOpen {x | P a x}) :
    IsOpen {x | ∀ a ∈ l, P a x} := by
  induction l with
  | nil =>
    have heq : {x : E | ∀ a ∈ ([] : List α), P a x} = Set.univ := by ext x; simp
    rw [heq]; exact isOpen_univ
  | cons a l ih =>
    have heq : {x | ∀ b ∈ a :: l, P b x} = {x | P a x} ∩ {x | ∀ b ∈ l, P b x} := by
      ext x; simp
    rw [heq]
    exact (h a List.mem_cons_self).inter (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

/-- The positive-error orthant `{X | IsPositiveErrorConfig T X}` is an open subset of
`EuclideanSpace ℝ (Fin 9)`. -/
theorem isOpen_setOf_isPositiveErrorConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsOpen {X : EuclideanSpace ℝ (Fin 9) | IsPositiveErrorConfig T X} := by
  have hcont_lc : ∀ e ∈ malfattiLCList T, Continuous (sysLCError e) := by
    intro e he
    have hne := malfattiLCList_nonempty T e he
    have hfun : sysLCError e = fun X : EuclideanSpace ℝ (Fin 9) ↦
        circleRadiusProj 3 e.1 X - ‖lineNormalVec e.2 (circleCenterProj 3 e.1 X)‖ := by
      ext X; simp [sysLCError_def, lcContactError_def, linePointDist_def]
    rw [hfun]
    exact (circleRadiusProj 3 e.1).continuous.sub
      (((contDiff_lineNormalVec hne).continuous.comp (circleCenterProj 3 e.1).continuous).norm)
  have hcont_cc : ∀ e : Fin 3 × Fin 3, Continuous (sysCCError (N := 3) e) := fun e ↦ by
    have hfun : sysCCError (N := 3) e = fun X : EuclideanSpace ℝ (Fin 9) ↦
        ‖circleCenterProj 3 e.2 X - circleCenterProj 3 e.1 X‖ -
          circleRadiusProj 3 e.1 X - circleRadiusProj 3 e.2 X := by
      ext X; simp [sysCCError_def, ccContactError_def]
    rw [hfun]
    exact ((((circleCenterProj 3 e.2).continuous.sub
      (circleCenterProj 3 e.1).continuous).norm).sub
      (circleRadiusProj 3 e.1).continuous).sub (circleRadiusProj 3 e.2).continuous
  have heq : {X : EuclideanSpace ℝ (Fin 9) | IsPositiveErrorConfig T X} =
      {X | ∀ e ∈ malfattiLCList T, 0 < sysLCError e X} ∩
      {X | ∀ e ∈ malfattiCCList, 0 < sysCCError e X} := by
    ext X; exact isPositiveErrorConfig_iff_lists T X
  rw [heq]
  exact (isOpen_forall_list (malfattiLCList T) _ fun e he ↦
      isOpen_lt continuous_const (hcont_lc e he)).inter
    (isOpen_forall_list malfattiCCList _ fun e _ ↦ isOpen_lt continuous_const (hcont_cc e))

/-- Open global basin-of-attraction question asking whether every initial configuration `X` in the
positive-error orthant `IsPositiveErrorConfig T X` converges under `malfattiUpdate T q` to
`malfattiConfig T`. -/
def MalfattiPositiveErrorBasinQuestion (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) : Prop :=
  ∀ X : EuclideanSpace ℝ (Fin 9), IsPositiveErrorConfig T X →
    Filter.Tendsto (fun n ↦ (malfattiUpdate T q)^[n] X) Filter.atTop (nhds (malfattiConfig T))

lemma MalfattiPositiveErrorBasinQuestion_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (q : ℝ) :
    MalfattiPositiveErrorBasinQuestion T q =
      ∀ X : EuclideanSpace ℝ (Fin 9), IsPositiveErrorConfig T X →
        Filter.Tendsto (fun n ↦ (malfattiUpdate T q)^[n] X) Filter.atTop
          (nhds (malfattiConfig T)) := by rfl

private lemma eventually_pos_along_ray_of_hasGradientAt
    {f : EuclideanSpace ℝ (Fin 9) → ℝ} {g xstar v : EuclideanSpace ℝ (Fin 9)}
    (hf : HasGradientAt f g xstar) (hf0 : f xstar = 0) (hgv : ⟪g, v⟫ = 1) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → 0 < f (xstar + t • v) := by
  have hv_ne : v ≠ 0 := by
    rintro rfl; rw [inner_zero_right] at hgv; norm_num at hgv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let c : ℝ := 1 / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos (by norm_num) hv_pos)
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hf.hasFDerivAt.isLittleO.bound hc_pos)
  refine ⟨r / ‖v‖, div_pos hr_pos hv_pos, fun t ht_pos ht_lt ↦ ?_⟩
  have hdist : dist (xstar + t • v) xstar < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (lt_div_iff₀ hv_pos).mp ht_lt
  have hbound := hr hdist
  simp only [hf0, sub_zero, add_sub_cancel_left, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_right, hgv, mul_one, Real.norm_eq_abs, norm_smul, abs_of_pos ht_pos] at hbound
  have hmul : c * (t * ‖v‖) = t / 2 := by dsimp [c]; field_simp [hv_pos.ne']
  rw [hmul] at hbound
  linarith [(abs_le.mp hbound).1]

private lemma list_eventually_pos {α : Type*} (l : List α) (P : α → ℝ → Prop)
    (h : ∀ a ∈ l, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → P a t) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → ∀ a ∈ l, P a t := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ _ _ _ ha ↦ absurd ha List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h a List.mem_cons_self
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht0 ht b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbl
    · exact hδ₁ t ht0 (ht.trans_le (min_le_left _ _))
    · exact hδ₂ t ht0 (ht.trans_le (min_le_right _ _)) b hbl

/-- For every nondegenerate planar triangle `T`, nonsingularity of the nine constraint gradients at
`malfattiConfig T` produces a direction `v ∈ ℝ⁹` and `δ > 0` such that `malfattiConfig T + t • v`
lies in the positive-error orthant for every `t ∈ (0, δ)`. -/
theorem exists_positiveError_ray_at_malfattiConfig
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ v : EuclideanSpace ℝ (Fin 9), v ≠ 0 ∧ ∃ δ > 0,
      ∀ t : ℝ, 0 < t → t < δ → IsPositiveErrorConfig T (malfattiConfig T + t • v) := by
  let gVec : Fin 9 → EuclideanSpace ℝ (Fin 9)
    | 0 => sysLCGradVec (N := 3) (0, lineAB T) (malfattiConfig T)
    | 1 => sysLCGradVec (N := 3) (0, lineCA T) (malfattiConfig T)
    | 2 => sysLCGradVec (N := 3) (1, lineAB T) (malfattiConfig T)
    | 3 => sysLCGradVec (N := 3) (1, lineBC T) (malfattiConfig T)
    | 4 => sysLCGradVec (N := 3) (2, lineBC T) (malfattiConfig T)
    | 5 => sysLCGradVec (N := 3) (2, lineCA T) (malfattiConfig T)
    | 6 => sysCCGradVec (N := 3) (0, 1) (malfattiConfig T)
    | 7 => sysCCGradVec (N := 3) (1, 2) (malfattiConfig T)
    | 8 => sysCCGradVec (N := 3) (0, 2) (malfattiConfig T)
  let L : EuclideanSpace ℝ (Fin 9) →ₗ[ℝ] EuclideanSpace ℝ (Fin 9) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin 9 ↦ ⟪gVec j, v⟫)
      map_add' := fun u w ↦ by ext j; simp [inner_add_right]
      map_smul' := fun c u ↦ by ext j; simp [real_inner_smul_right] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hj : ∀ j : Fin 9, ⟪gVec j, v⟫ = 0 := fun j ↦
      congrArg (fun z : EuclideanSpace ℝ (Fin 9) ↦ z j) hv
    have hker := (posDef_lcccMatrixM_iff (malfattiLCList T) malfattiCCList (malfattiConfig T)).mp
      (malfattiMatrixM_def T ▸ posDef_malfattiMatrixM T)
    refine hker v ?_ ?_
    · rw [malfattiLCList_def]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hj 0, hj 1, hj 2, hj 3, hj 4, hj 5⟩
    · rw [malfattiCCList_def]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hj 6, hj 7, hj 8⟩
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj (WithLp.toLp 2 (fun _ : Fin 9 ↦ (1 : ℝ)))
  have hgv : ∀ j : Fin 9, ⟪gVec j, v⟫ = 1 := fun j ↦
    congrArg (fun z : EuclideanSpace ℝ (Fin 9) ↦ z j) hv
  have hv_ne : v ≠ 0 := by
    rintro rfl; have h0 := hgv 0; rw [inner_zero_right] at h0; norm_num at h0
  have hgv_lc : ∀ e ∈ malfattiLCList T, ⟪sysLCGradVec e (malfattiConfig T), v⟫ = 1 := by
    rw [malfattiLCList_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hgv 0, hgv 1, hgv 2, hgv 3, hgv 4, hgv 5⟩
  have hgv_cc : ∀ e ∈ malfattiCCList, ⟪sysCCGradVec e (malfattiConfig T), v⟫ = 1 := by
    rw [malfattiCCList_def]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hgv 6, hgv 7, hgv 8⟩
  have hreg := (mem_lcccRegularSet_iff _ _ _).mp
    (malfattiRegularSet_def T ▸ malfattiConfig_mem_malfattiRegularSet T)
  have hne := malfattiLCList_nonempty T
  have hz_lc := sysLCError_malfattiConfig_eq_zero T
  have hz_cc := sysCCError_malfattiConfig_eq_zero T
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := list_eventually_pos (malfattiLCList T)
    (fun e t ↦ 0 < sysLCError e (malfattiConfig T + t • v)) fun e he ↦
      eventually_pos_along_ray_of_hasGradientAt
        (hasGradientAt_sysLCError (hne e he) (hreg.1 e he)) (hz_lc e he) (hgv_lc e he)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := list_eventually_pos malfattiCCList
    (fun e t ↦ 0 < sysCCError e (malfattiConfig T + t • v)) fun e he ↦
      eventually_pos_along_ray_of_hasGradientAt
        (hasGradientAt_sysCCError (hreg.2 e he)) (hz_cc e he) (hgv_cc e he)
  refine ⟨v, hv_ne, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht0 ht ↦ ?_⟩
  rw [isPositiveErrorConfig_iff_lists]
  exact ⟨hδ₁ t ht0 (ht.trans_le (min_le_left _ _)),
    hδ₂ t ht0 (ht.trans_le (min_le_right _ _))⟩

/-- **Unconditional Local Positive-Error Basin Theorem**: for every nondegenerate planar triangle
`T` and every contraction parameter `q` satisfying `1 - 2 / malfattiLambdaMax T < q < 1`, there
exists an open neighborhood `U` of `malfattiConfig T` and a contraction factor `q₀ ∈ (0, 1)` such
that `U ∩ {X | IsPositiveErrorConfig T X}` is a nonempty open set and every positive-error initial
configuration `X ∈ U` converges geometrically to `malfattiConfig T` under `malfattiUpdate T q`. -/
theorem exists_local_positiveError_geometricConvergence
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {q : ℝ}
    (hq_low : 1 - 2 / malfattiLambdaMax T < q) (hq_high : q < 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 9)),
      IsOpen U ∧ malfattiConfig T ∈ U ∧
      IsOpen (U ∩ {X | IsPositiveErrorConfig T X}) ∧
      (U ∩ {X | IsPositiveErrorConfig T X}).Nonempty ∧
      ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
        ∀ X ∈ U, IsPositiveErrorConfig T X →
          (∀ n : ℕ, ‖(malfattiUpdate T q)^[n] X - malfattiConfig T‖ ≤
            q₀ ^ n * ‖X - malfattiConfig T‖) ∧
          Filter.Tendsto (fun n ↦ (malfattiUpdate T q)^[n] X) Filter.atTop
            (nhds (malfattiConfig T)) := by
  have hconv := malfatti_hasLocalGeometricConvergence_of_gt_threshold T hq_low hq_high
  rw [HasLocalGeometricConvergence_def] at hconv
  rcases hconv with ⟨_, U, hU_open, hxU, q₀, hq₀_pos, hq₀_lt, hU_conv⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open (malfattiConfig T) hxU
  obtain ⟨v, hv_ne, δ, hδ_pos, hray⟩ := exists_positiveError_ray_at_malfattiConfig T
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := min (δ / 2) (r / (2 * ‖v‖))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos)
    (div_pos hr_pos (mul_pos (by norm_num) hv_pos))
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_mem_U : malfattiConfig T + t • v ∈ U := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    calc t * ‖v‖ ≤ (r / (2 * ‖v‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
      _ = r / 2 := by field_simp [hv_pos.ne']
      _ < r := half_lt_self hr_pos
  refine ⟨U, hU_open, hxU, hU_open.inter (isOpen_setOf_isPositiveErrorConfig T),
    ⟨malfattiConfig T + t • v, ht_mem_U, hray t ht_pos ht_lt_δ⟩,
    q₀, hq₀_pos, hq₀_lt, fun X hXU _ ↦ ?_⟩
  exact ⟨fun n ↦ ((hU_conv X hXU).1 n).2, (hU_conv X hXU).2⟩

end Papers.arxiv_2608_25169
