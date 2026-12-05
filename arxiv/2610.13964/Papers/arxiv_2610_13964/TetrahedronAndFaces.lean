module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.Geometry.Convex.ConstantWidth.Basic
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness
public import Papers.arxiv_2610_13964.FaceSymmetrization
public import Papers.arxiv_2610_13964.SharpDeficit

import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tetrahedron Face Regions, Volume Lower Bound, and Edge Wedges (`arXiv:2610.13964`)

Formalization of the tetrahedron face geometry, the circumradius-aware face-region inclusion
(`lem:faceinclusion`), the exact face-region integral formula and combined tetrahedron-plus-faces
volume lower bound (Sections 4.1--4.3), and the open edge normal-cone wedges and unique
nearest-point projection disjointness (Section 5.1) from Yunjiang Jiang,
*A $0.41275$ lower bound for the three-dimensional Blaschke--Lebesgue problem*
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`, lines 245--286, 401).

## Main declarations

- **Barycentric & interior**: `Papers.«arxiv-2610.13964».barycentricAffine_affineCombination`,
  `Papers.«arxiv-2610.13964».eq_sum_barycentricAffine_smul`,
  `Papers.«arxiv-2610.13964».mem_closedInterior_iff_barycentricAffine_nonneg`,
  `Papers.«arxiv-2610.13964».mem_interior_iff_barycentricAffine_pos`,
  `Papers.«arxiv-2610.13964».interior_closedInterior_eq_interior`,
  `Papers.«arxiv-2610.13964».volume_real_interior_closedInterior`.
- **Face geometry (`Section 4.1`)**: `Papers.«arxiv-2610.13964».faceOutNormal`,
  `Papers.«arxiv-2610.13964».norm_faceOutNormal`, `Papers.«arxiv-2610.13964».faceHeightOrigin`,
  `Papers.«arxiv-2610.13964».inner_faceOutNormal_eq`,
  `Papers.«arxiv-2610.13964».faceHeightOrigin_pos`,
  `Papers.«arxiv-2610.13964».inner_faceOutNormal_le_faceHeightOrigin`,
  `Papers.«arxiv-2610.13964».inner_faceOutNormal_eq_faceHeightOrigin_iff`,
  `Papers.«arxiv-2610.13964».faceCircumSq`,
  `Papers.«arxiv-2610.13964».faceKappa`, `Papers.«arxiv-2610.13964».faceCircumcenter`,
  `Papers.«arxiv-2610.13964».faceEdgeSq`,
  `Papers.«arxiv-2610.13964».faceOpposite_volume_sq_eq_faceHeron`,
  `Papers.«arxiv-2610.13964».faceOpposite_volume_eq_faceArea`,
  `Papers.«arxiv-2610.13964».faceCircumSq_eq_div_faceHeron`,
  `Papers.«arxiv-2610.13964».faceCircumSq_ge_s_div_three`,
  `Papers.«arxiv-2610.13964».sq_sub_norm_sq_eq_wFace`.
- **Face inclusion (`lem:faceinclusion`) & volume**: `Papers.«arxiv-2610.13964».faceOpenRegion`,
  `Papers.«arxiv-2610.13964».faceOpenRegion_subset`,
  `Papers.«arxiv-2610.13964».isOpen_faceOpenRegion`,
  `Papers.«arxiv-2610.13964».measurableSet_faceOpenRegion`,
  `Papers.«arxiv-2610.13964».volume_real_faceOpenRegion_eq`,
  `Papers.«arxiv-2610.13964».tetrahedron_and_faces_volume_ge`.
- **Edge wedges & disjointness (`Section 5.1`)**: `Papers.«arxiv-2610.13964».edgeWedgeOpen`,
  `Papers.«arxiv-2610.13964».isOpen_edgeWedgeOpen`,
  `Papers.«arxiv-2610.13964».measurableSet_edgeWedgeOpen`,
  `Papers.«arxiv-2610.13964».nearestPointProj_faceOpenRegion`,
  `Papers.«arxiv-2610.13964».nearestPointProj_edgeWedgeOpen`,
  `Papers.«arxiv-2610.13964».regions_pairwise_disjoint`.

## Source correspondence

Source: `Blaschke_Lebesgue_ANALYTIC_FINAL.tex`:
- Section 4.1 (lines 262--266): outward normal, height, circumcenter, `q`, `W(p)` formula.
- Lemma `lem:faceinclusion` (`\eqref{eq:newface}`, lines 267--285): `faceOpenRegion_subset`.
- Sections 4.1--4.3 (lines 245--383): `volume_real_faceOpenRegion_eq`,
  `tetrahedron_and_faces_volume_ge`.
- Section 5.1 (line 401): `edgeWedgeOpen`, `nearestPointProj_*`, `regions_pairwise_disjoint`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open Filter MeasureTheory Set
open scoped Matrix RealInnerProductSpace Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Barycentric representation in `ℝ^3` and simplex interior -/

private lemma affineSpan_points_eq_top (T : Affine.Simplex ℝ E3 3) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hvec : vectorSpan ℝ (Set.range T.points) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [T.independent.finrank_vectorSpan (by rw [Fintype.card_fin]), finrank_euclideanSpace_fin]
  rw [← direction_affineSpan] at hvec
  refine eq_top_iff.mpr fun x _ ↦ ?_
  simpa using AffineSubspace.vadd_mem_of_mem_direction
    (show x -ᵥ T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction by rw [hvec]; trivial)
    (mem_affineSpan ℝ ⟨0, rfl⟩)

private lemma continuous_barycentricAffine (T : Affine.Simplex ℝ E3 3) (i : Fin 4) :
    Continuous (fun p : E3 ↦ T.barycentricAffine i p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (T.hasFDerivAt_barycentricAffine i x).continuousAt

/-- Barycentric affine coordinate evaluation of an affine combination of the vertices of `T`. -/
theorem barycentricAffine_affineCombination (T : Affine.Simplex ℝ E3 3) {w : Fin 4 → ℝ}
    (hw : ∑ i, w i = 1) (j : Fin 4) :
    T.barycentricAffine j (∑ i, w i • T.points i) = w j := by
  rw [← T.affineCombination_univ_eq_sum_smul hw,
    Finset.map_affineCombination Finset.univ T.points w hw (T.barycentricAffine j),
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp [Affine.Simplex.barycentricAffine_points]

/-- Every point `p : EuclideanSpace ℝ (Fin 3)` expands uniquely in the barycentric affine
coordinates of `T`. -/
theorem eq_sum_barycentricAffine_smul (T : Affine.Simplex ℝ E3 3) (p : E3) :
    ∑ i : Fin 4, T.barycentricAffine i p • T.points i = p := by
  obtain ⟨w, hw, hwp⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
    (show p ∈ affineSpan ℝ (Set.range T.points) by rw [affineSpan_points_eq_top T]; trivial)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hwp
  simp_rw [show ∀ i : Fin 4, T.barycentricAffine i p = w i from
    fun i ↦ by rw [hwp]; exact barycentricAffine_affineCombination T hw i]; exact hwp.symm

/-- Membership in `T.closedInterior` in `ℝ^3` is equivalent to nonnegativity of all four
barycentric affine coordinates. -/
theorem mem_closedInterior_iff_barycentricAffine_nonneg (T : Affine.Simplex ℝ E3 3) {p : E3} :
    p ∈ T.closedInterior ↔ ∀ i : Fin 4, 0 ≤ T.barycentricAffine i p := by
  rw [← T.closedSimplex_eq_closedInterior, T.mem_closedSimplex_iff]
  exact ⟨fun ⟨α, hα0, hα1, h⟩ i ↦ by
    rw [← h, barycentricAffine_affineCombination T hα1 i]; exact hα0 i,
    fun h ↦ ⟨fun i ↦ T.barycentricAffine i p, h, T.sum_barycentricAffine p,
      eq_sum_barycentricAffine_smul T p⟩⟩

/-- Membership in `T.interior` in `ℝ^3` is equivalent to strict positivity of all four
barycentric affine coordinates. -/
theorem mem_interior_iff_barycentricAffine_pos (T : Affine.Simplex ℝ E3 3) {p : E3} :
    p ∈ T.interior ↔ ∀ i : Fin 4, 0 < T.barycentricAffine i p := by
  have hsum := T.sum_barycentricAffine p
  have hp : Finset.univ.affineCombination ℝ T.points (fun i ↦ T.barycentricAffine i p) = p := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact eq_sum_barycentricAffine_smul T p
  conv_lhs => rw [← hp]; rw [T.affineCombination_mem_interior_iff hsum]
  exact ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, hsum ▸ Finset.single_lt_sum (by simp : i + 1 ≠ i)
    (Finset.mem_univ i) (Finset.mem_univ (i + 1)) (h (i + 1)) (fun j _ _ ↦ (h j).le)⟩⟩

/-- The topological interior of `T.closedInterior` in `ℝ^3` equals `T.interior`. -/
theorem interior_closedInterior_eq_interior (T : Affine.Simplex ℝ E3 3) :
    interior (T.closedInterior : Set E3) = T.interior := by
  let U : Set E3 := {p | ∀ i : Fin 4, 0 < T.barycentricAffine i p}
  have hU_eq : U = T.interior := by ext p; exact (mem_interior_iff_barycentricAffine_pos T).symm
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin 4, {p : E3 | 0 < T.barycentricAffine i p} by ext p; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (continuous_barycentricAffine T i)
  refine le_antisymm ?_
    (hU_eq ▸ interior_maximal (fun p hp ↦ T.interior_subset_closedInterior (hU_eq ▸ hp)) hU_open)
  intro p hp
  have hnn := (mem_closedInterior_iff_barycentricAffine_nonneg T).mp (interior_subset hp)
  rw [mem_interior_iff_barycentricAffine_pos]; intro i
  refine lt_of_le_of_ne (hnn i) (Ne.symm fun hi0 ↦ ?_)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let v : E3 := T.barycentricGrad i
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (T.barycentricGrad_ne_zero i)
  let q : E3 := p - (r / (2 * ‖v‖)) • v
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show q - p = -(r / (2 * ‖v‖)) • v by simp [q, sub_eq_add_neg],
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    have hmul : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
    linarith
  have hq_nn : 0 ≤ T.barycentricAffine i q :=
    (mem_closedInterior_iff_barycentricAffine_nonneg T).mp (interior_subset (hball hq_ball)) i
  have hq_eval : T.barycentricAffine i q = -(r * ‖v‖ / 2) := by
    rw [Affine.Simplex.barycentricAffine_apply, vsub_eq_sub,
      show q - T.altitudeFoot i = (p - T.altitudeFoot i) - (r / (2 * ‖v‖)) • v by simp [q]; abel,
      inner_sub_right, real_inner_smul_right,
      show ⟪T.barycentricGrad i, p - T.altitudeFoot i⟫ = T.barycentricAffine i p from rfl,
      hi0, real_inner_self_eq_norm_sq]
    change 0 - r / (2 * ‖v‖) * ‖v‖ ^ 2 = -(r * ‖v‖ / 2); field_simp [hv_pos.ne']; ring
  linarith [mul_pos hr hv_pos]

/-- The Lebesgue volume of `interior (T.closedInterior : Set E3)` equals `T.volume`. -/
theorem volume_real_interior_closedInterior (T : Affine.Simplex ℝ E3 3) :
    volume.real (interior (T.closedInterior : Set E3)) = T.volume := by
  have hconv : Convex ℝ (T.closedInterior : Set E3) :=
    T.closedSimplex_eq_closedInterior ▸ T.convex_closedSimplex
  have hfront : volume (frontier (T.closedInterior : Set E3)) = 0 := hconv.addHaar_frontier volume
  have hsdiff : (T.closedInterior : Set E3) \ interior T.closedInterior =
      frontier T.closedInterior := by rw [frontier, T.isClosed_closedInterior.closure_eq]
  have hvol_eq : volume (interior (T.closedInterior : Set E3)) = volume T.closedInterior :=
    le_antisymm (measure_mono interior_subset) <| by
      conv_lhs => rw [← Set.union_sdiff_cancel (interior_subset :
        interior T.closedInterior ⊆ T.closedInterior)]
      exact (measure_union_le _ _).trans_eq (by rw [hsdiff, hfront, add_zero])
  rw [T.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin, measureReal_def,
    measureReal_def, hvol_eq]

/-! ### 2. Outward face normals, face heights, circumradii, and face weight (`Section 4.1`) -/

/-- Outward unit normal `-(‖∇λ_k‖)⁻¹ • ∇λ_k` to the face opposite vertex `k` of `T`. -/
noncomputable def faceOutNormal (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : E3 :=
  -(‖T.barycentricGrad k‖)⁻¹ • T.barycentricGrad k

/-- Definitional unfolding of `faceOutNormal`. -/
theorem faceOutNormal_def (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    faceOutNormal T k = -(‖T.barycentricGrad k‖)⁻¹ • T.barycentricGrad k := rfl

/-- `faceOutNormal T k` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_faceOutNormal (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : ‖faceOutNormal T k‖ = 1 := by
  rw [faceOutNormal_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (T.barycentricGrad_ne_zero k))]

/-- `faceOutNormal T k` is orthogonal to every edge of the `k`-th face. -/
theorem inner_faceOutNormal_faceOpposite_points_sub (T : Affine.Simplex ℝ E3 3) (k : Fin 4)
    (m n : Fin 3) :
    ⟪faceOutNormal T k, (T.faceOpposite k).points m - (T.faceOpposite k).points n⟫ = 0 := by
  rw [faceOutNormal_def, real_inner_smul_left, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
    Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  change -(‖T.barycentricGrad k‖)⁻¹ *
      ⟪T.barycentricGrad k, T.points (Fin.succAbove k m) -ᵥ T.points (Fin.succAbove k n)⟫ = 0
  rw [T.inner_barycentricGrad_vsub_points,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne k m)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne k n)), sub_self, mul_zero]

/-- Signed distance from the origin to the plane of the `k`-th face along `faceOutNormal T k`. -/
noncomputable def faceHeightOrigin (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : ℝ :=
  ⟪faceOutNormal T k, T.points (Fin.succAbove k 0)⟫

/-- Definitional unfolding of `faceHeightOrigin`. -/
theorem faceHeightOrigin_def (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    faceHeightOrigin T k = ⟪faceOutNormal T k, T.points (Fin.succAbove k 0)⟫ := rfl

/-- Exact hyperplane identity `⟪faceOutNormal T k, p⟫ = h_k - T.height k * T.barycentricAffine k p`
for every `p : EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_faceOutNormal_eq (T : Affine.Simplex ℝ E3 3) (k : Fin 4) (p : E3) :
    ⟪faceOutNormal T k, p⟫ = faceHeightOrigin T k - T.height k * T.barycentricAffine k p := by
  have hfoot : ⟪T.barycentricGrad k, T.points (Fin.succAbove k 0) -ᵥ T.altitudeFoot k⟫ = 0 := by
    rw [T.inner_barycentricGrad_vsub_altitudeFoot,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne k 0))]
  have haff :
      T.barycentricAffine k p = ⟪T.barycentricGrad k, p - T.points (Fin.succAbove k 0)⟫ := by
    rw [Affine.Simplex.barycentricAffine_apply, vsub_eq_sub,
      show p - T.altitudeFoot k = (p - T.points (Fin.succAbove k 0)) +
        (T.points (Fin.succAbove k 0) -ᵥ T.altitudeFoot k) by simp [vsub_eq_sub],
      inner_add_right, hfoot, add_zero]
  rw [haff, faceHeightOrigin_def, faceOutNormal_def, real_inner_smul_left, real_inner_smul_left,
    T.norm_barycentricGrad k, inner_sub_right]
  have hh : T.height k ≠ 0 := (T.height_pos k).ne'; field_simp; ring

/-- Every vertex of `T.faceOpposite k` lies on the plane `⟪n_k, ·⟫ = faceHeightOrigin T k`. -/
@[simp, grind =]
theorem inner_faceOutNormal_faceOpposite_point (T : Affine.Simplex ℝ E3 3) (k : Fin 4)
    (m : Fin 3) : ⟪faceOutNormal T k, (T.faceOpposite k).points m⟫ = faceHeightOrigin T k := by
  rw [inner_faceOutNormal_eq, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.cast_refl,
    T.barycentricAffine_points]; simp [Fin.succAbove_ne k m]

/-- At the origin, `faceHeightOrigin T k = T.height k * T.barycentricAffine k 0`. -/
theorem faceHeightOrigin_eq_height_mul_barycentricAffine_zero (T : Affine.Simplex ℝ E3 3)
    (k : Fin 4) : faceHeightOrigin T k = T.height k * T.barycentricAffine k 0 := by
  have h := inner_faceOutNormal_eq T k 0; rw [inner_zero_right] at h; linarith

/-- If `0` is a strictly positive convex combination of the vertices of `T`, then
`0 < faceHeightOrigin T k`. -/
theorem faceHeightOrigin_pos {T : Affine.Simplex ℝ E3 3} {lam : Fin 4 → ℝ}
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • T.points i = 0) (k : Fin 4) : 0 < faceHeightOrigin T k := by
  rw [faceHeightOrigin_eq_height_mul_barycentricAffine_zero, ← hbal,
    barycentricAffine_affineCombination T hlam_sum k]; exact mul_pos (T.height_pos k) (hlam_pos k)

/-- Every point `p ∈ T.closedInterior` satisfies `⟪faceOutNormal T k, p⟫ ≤ faceHeightOrigin T k`. -/
theorem inner_faceOutNormal_le_faceHeightOrigin {T : Affine.Simplex ℝ E3 3} (k : Fin 4) {p : E3}
    (hp : p ∈ T.closedInterior) : ⟪faceOutNormal T k, p⟫ ≤ faceHeightOrigin T k := by
  rw [inner_faceOutNormal_eq]; linarith [mul_nonneg (T.height_pos k).le
    ((mem_closedInterior_iff_barycentricAffine_nonneg T).mp hp k)]

/-- For `p : E3`, `⟪faceOutNormal T k, p⟫ = faceHeightOrigin T k` iff
`T.barycentricAffine k p = 0`. -/
theorem inner_faceOutNormal_eq_faceHeightOrigin_iff (T : Affine.Simplex ℝ E3 3) (k : Fin 4)
    (p : E3) : ⟪faceOutNormal T k, p⟫ = faceHeightOrigin T k ↔ T.barycentricAffine k p = 0 := by
  rw [inner_faceOutNormal_eq]; have hh : T.height k ≠ 0 := (T.height_pos k).ne'
  exact ⟨fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_left hh,
    fun h ↦ by rw [h, mul_zero, sub_zero]⟩

/-- Planar squared circumradius `q_k = R ^ 2 - h_k ^ 2` of the `k`-th face. -/
noncomputable def faceCircumSq (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) : ℝ :=
  R ^ 2 - faceHeightOrigin T k ^ 2

/-- Definitional unfolding of `faceCircumSq`. -/
theorem faceCircumSq_def (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    faceCircumSq T R k = R ^ 2 - faceHeightOrigin T k ^ 2 := rfl

/-- Circumradius-plus-height parameter `κ_k = R + h_k` of the `k`-th face. -/
noncomputable def faceKappa (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) : ℝ :=
  R + faceHeightOrigin T k

/-- Definitional unfolding of `faceKappa`. -/
theorem faceKappa_def (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    faceKappa T R k = R + faceHeightOrigin T k := rfl

/-- Planar circumcenter `h_k • n_k` of the `k`-th face. -/
noncomputable def faceCircumcenter (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : E3 :=
  faceHeightOrigin T k • faceOutNormal T k

/-- Definitional unfolding of `faceCircumcenter`. -/
theorem faceCircumcenter_def (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    faceCircumcenter T k = faceHeightOrigin T k • faceOutNormal T k := rfl

/-- Ordered triple `(a₁, a₂, a₃)` of squared edge lengths of the `k`-th face opposite vertices
`(0, 1, 2)` of `T.faceOpposite k`. -/
noncomputable def faceEdgeSq (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : ℝ × ℝ × ℝ :=
  (‖(T.faceOpposite k).points 1 - (T.faceOpposite k).points 2‖ ^ 2,
   ‖(T.faceOpposite k).points 2 - (T.faceOpposite k).points 0‖ ^ 2,
   ‖(T.faceOpposite k).points 0 - (T.faceOpposite k).points 1‖ ^ 2)

/-- Definitional unfolding of `faceEdgeSq`. -/
theorem faceEdgeSq_def (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    faceEdgeSq T k = (‖(T.faceOpposite k).points 1 - (T.faceOpposite k).points 2‖ ^ 2,
      ‖(T.faceOpposite k).points 2 - (T.faceOpposite k).points 0‖ ^ 2,
      ‖(T.faceOpposite k).points 0 - (T.faceOpposite k).points 1‖ ^ 2) := rfl

/-- Heron formula `16 * |F_k|^2 = faceHeron a₁ a₂ a₃` for the `k`-th face of `T`. -/
theorem faceOpposite_volume_sq_eq_faceHeron (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    16 * (T.faceOpposite k).volume ^ 2 =
      faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
  let f := T.faceOpposite k; let u₁ : E3 := f.points 1 - f.points 0
  let u₂ : E3 := f.points 2 - f.points 0
  have hgram := f.det_gram_eq_factorial_mul_volume_sq
  rw [Matrix.det_fin_two] at hgram
  simp only [Matrix.gram_apply, vsub_eq_sub, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    real_inner_self_eq_norm_sq, Nat.factorial] at hgram
  norm_num at hgram
  have hsq := norm_sub_sq_real u₁ u₂
  rw [show u₁ - u₂ = f.points 1 - f.points 2 by simp [u₁, u₂]] at hsq
  have hu₁ : ‖u₁‖ ^ 2 = (faceEdgeSq T k).2.2 := by rw [faceEdgeSq_def, norm_sub_rev]
  have hu₂ : ‖u₂‖ ^ 2 = (faceEdgeSq T k).2.1 := rfl
  have ha₁ : ‖f.points 1 - f.points 2‖ ^ 2 = (faceEdgeSq T k).1 := rfl
  have h12 :
      2 * ⟪u₁, u₂⟫ = (faceEdgeSq T k).2.2 + (faceEdgeSq T k).2.1 - (faceEdgeSq T k).1 := by
    linarith
  have hdet4 : 4 * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ * ⟪u₂, u₁⟫) =
      4 * ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - (2 * ⟪u₁, u₂⟫) ^ 2 := by rw [real_inner_comm u₂ u₁]; ring
  change (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ * ⟪u₂, u₁⟫) = (2 * f.volume) ^ 2 at hgram
  rw [h12, hu₁, hu₂] at hdet4; rw [hu₁, hu₂] at hgram; rw [faceHeron_def]; linarith

/-- Face area identity `(T.faceOpposite k).volume = faceArea a₁ a₂ a₃`. -/
theorem faceOpposite_volume_eq_faceArea (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    (T.faceOpposite k).volume =
      faceArea (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
  rw [faceArea_def, ← faceOpposite_volume_sq_eq_faceHeron]
  have hv := Affine.Simplex.volume_pos (T.faceOpposite k)
  rw [show 16 * (T.faceOpposite k).volume ^ 2 = (4 * (T.faceOpposite k).volume) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]; ring

/-- Squared distance from each vertex of the `k`-th face to `faceCircumcenter T k` equals
`faceCircumSq T R k`. -/
lemma norm_sub_faceCircumcenter_sq {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (k : Fin 4) (m : Fin 3) :
    ‖(T.faceOpposite k).points m - faceCircumcenter T k‖ ^ 2 = faceCircumSq T R k := by
  have hm_norm : ‖(T.faceOpposite k).points m‖ = R := by
    rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; exact hsph _
  rw [faceCircumcenter_def, norm_sub_sq_real, hm_norm, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_faceOutNormal, one_pow, mul_one, real_inner_comm,
    inner_faceOutNormal_faceOpposite_point, faceCircumSq_def]; ring

/-- Planar circumradius formula `faceCircumSq T R k = a₁ * a₂ * a₃ / faceHeron a₁ a₂ a₃` when all
vertices lie on the sphere of radius `R` centered at `0`. -/
theorem faceCircumSq_eq_div_faceHeron {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (k : Fin 4) :
    faceCircumSq T R k = (faceEdgeSq T k).1 * (faceEdgeSq T k).2.1 * (faceEdgeSq T k).2.2 /
      faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 := by
  let f := T.faceOpposite k; let c₀ := faceCircumcenter T k
  let y₀ := f.points 0; let y₁ := f.points 1; let y₂ := f.points 2
  let a₁ := (faceEdgeSq T k).1; let a₂ := (faceEdgeSq T k).2.1; let a₃ := (faceEdgeSq T k).2.2
  let q := faceCircumSq T R k; let H := faceHeron a₁ a₂ a₃
  have hH_pos : 0 < H := by
    rw [show H = faceHeron (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 from rfl,
      ← faceOpposite_volume_sq_eq_faceHeron]
    have hv := Affine.Simplex.volume_pos f; positivity
  have hc₀_aff : c₀ ∈ affineSpan ℝ (Set.range f.points) := by
    obtain ⟨w, hw, hcw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (show c₀ ∈ affineSpan ℝ (Set.range T.points) by rw [affineSpan_points_eq_top T]; trivial)
    rw [hcw, Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hw,
      ← barycentricAffine_affineCombination T hw k, ← T.affineCombination_univ_eq_sum_smul hw,
      ← hcw, ← inner_faceOutNormal_eq_faceHeightOrigin_iff]
    simp [c₀, faceCircumcenter_def, real_inner_smul_right]
  have hc₀_vsub : c₀ - y₀ ∈ vectorSpan ℝ (Set.range f.points) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hc₀_aff (mem_affineSpan ℝ ⟨0, rfl⟩)
  rw [← f.span_edgeVecs_eq_vectorSpan] at hc₀_vsub
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hc₀_vsub
  have hc_exp : c₀ - y₀ = c 0 • (y₁ - y₀) + c 1 • (y₂ - y₀) := by rw [← hc, Fin.sum_univ_two]; rfl
  let u₁ : E3 := y₁ - y₀; let u₂ : E3 := y₂ - y₀
  have hu₁ : ‖u₁‖ ^ 2 = a₃ := by
    rw [show a₃ = (faceEdgeSq T k).2.2 from rfl, faceEdgeSq_def, norm_sub_rev]
  have hu₂ : ‖u₂‖ ^ 2 = a₂ := rfl
  have hu₁₂ : 2 * ⟪u₁, u₂⟫ = a₃ + a₂ - a₁ := by
    have hsq := norm_sub_sq_real u₁ u₂; rw [show u₁ - u₂ = y₁ - y₂ by simp [u₁, u₂]] at hsq
    have ha₁ : ‖y₁ - y₂‖ ^ 2 = a₁ := rfl; linarith
  have hq0 : ‖c₀ - y₀‖ ^ 2 = q := by rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 0
  have hin1 : 2 * ⟪c₀ - y₀, u₁⟫ = a₃ := by
    have hq1 : ‖c₀ - y₁‖ ^ 2 = q := by
      rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 1
    have hsq := norm_sub_sq_real (c₀ - y₀) u₁
    rw [show (c₀ - y₀) - u₁ = c₀ - y₁ by simp [u₁]] at hsq; linarith
  have hin2 : 2 * ⟪c₀ - y₀, u₂⟫ = a₂ := by
    have hq2 : ‖c₀ - y₂‖ ^ 2 = q := by
      rw [norm_sub_rev]; exact norm_sub_faceCircumcenter_sq hsph k 2
    have hsq := norm_sub_sq_real (c₀ - y₀) u₂
    rw [show (c₀ - y₀) - u₂ = c₀ - y₂ by simp [u₂]] at hsq; linarith
  have heq1 : 2 * c 0 * a₃ + c 1 * (a₃ + a₂ - a₁) = a₃ := by
    have h := congrArg (fun v : E3 ↦ 2 * ⟪v, u₁⟫) hc_exp
    change 2 * ⟪c₀ - y₀, u₁⟫ = 2 * ⟪c 0 • u₁ + c 1 • u₂, u₁⟫ at h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show 2 * (c 0 * ‖u₁‖ ^ 2 + c 1 * ⟪u₂, u₁⟫) = 2 * c 0 * ‖u₁‖ ^ 2 + c 1 * (2 * ⟪u₁, u₂⟫) by
        rw [real_inner_comm u₂ u₁]; ring, hu₁, hu₁₂, hin1] at h; exact h.symm
  have heq2 : c 0 * (a₃ + a₂ - a₁) + 2 * c 1 * a₂ = a₂ := by
    have h := congrArg (fun v : E3 ↦ 2 * ⟪v, u₂⟫) hc_exp
    change 2 * ⟪c₀ - y₀, u₂⟫ = 2 * ⟪c 0 • u₁ + c 1 • u₂, u₂⟫ at h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show 2 * (c 0 * ⟪u₁, u₂⟫ + c 1 * ‖u₂‖ ^ 2) = c 0 * (2 * ⟪u₁, u₂⟫) + 2 * c 1 * ‖u₂‖ ^ 2 by
        ring, hu₂, hu₁₂, hin2] at h; exact h.symm
  have heq3 : 2 * q = c 0 * a₃ + c 1 * a₂ := by
    have h := congrArg (fun v : E3 ↦ 2 * ⟪c₀ - y₀, v⟫) hc_exp
    change 2 * ⟪c₀ - y₀, c₀ - y₀⟫ = 2 * ⟪c₀ - y₀, c 0 • u₁ + c 1 • u₂⟫ at h
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show 2 * (c 0 * ⟪c₀ - y₀, u₁⟫ + c 1 * ⟪c₀ - y₀, u₂⟫) = c 0 * (2 * ⟪c₀ - y₀, u₁⟫) +
        c 1 * (2 * ⟪c₀ - y₀, u₂⟫) by ring, hq0, hin1, hin2] at h; exact h
  have hH_eq : H = 4 * a₂ * a₃ - (a₃ + a₂ - a₁) ^ 2 := by
    rw [show H = faceHeron a₁ a₂ a₃ from rfl, faceHeron_def]; ring
  have hc0 : H * c 0 = a₂ * (a₁ + a₃ - a₂) := by
    rw [hH_eq]; linear_combination 2 * a₂ * heq1 - (a₃ + a₂ - a₁) * heq2
  have hc1 : H * c 1 = a₃ * (a₁ + a₂ - a₃) := by
    rw [hH_eq]; linear_combination 2 * a₃ * heq2 - (a₃ + a₂ - a₁) * heq1
  exact (eq_div_iff hH_pos.ne').mpr <| by
    calc q * H = H * (2 * q) / 2 := by ring
      _ = ((H * c 0) * a₃ + (H * c 1) * a₂) / 2 := by rw [heq3]; ring
      _ = a₁ * a₂ * a₃ := by rw [hc0, hc1]; ring

/-- Lower bound `(1 - (3 - (a₁ + a₂ + a₃)) / 3) / 3 ≤ faceCircumSq T R k` via Schur's
degree-three inequality. -/
theorem faceCircumSq_ge_s_div_three {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (k : Fin 4) :
    (1 - (3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2)) / 3) / 3 ≤
      faceCircumSq T R k := by
  rw [faceCircumSq_eq_div_faceHeron hsph k]
  refine q_ge_s_div_three (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ?_
  rw [← faceOpposite_volume_sq_eq_faceHeron]
  exact mul_pos (by norm_num) (sq_pos_of_pos (Affine.Simplex.volume_pos _))

/-- Exact face weight identity `R ^ 2 - ‖p‖ ^ 2 = wFace a₁ a₂ a₃ μ₁ μ₂ μ₃` for any affine
combination `p = μ₁ • y₀ + μ₂ • y₁ + μ₃ • y₂` on the `k`-th face with `μ₁ + μ₂ + μ₃ = 1`. -/
theorem sq_sub_norm_sq_eq_wFace {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (k : Fin 4) {μ₁ μ₂ μ₃ : ℝ} (hμ : μ₁ + μ₂ + μ₃ = 1) :
    R ^ 2 - ‖μ₁ • (T.faceOpposite k).points 0 + μ₂ • (T.faceOpposite k).points 1 +
        μ₃ • (T.faceOpposite k).points 2‖ ^ 2 =
      wFace (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2 μ₁ μ₂ μ₃ := by
  let y₀ := (T.faceOpposite k).points 0; let y₁ := (T.faceOpposite k).points 1
  let y₂ := (T.faceOpposite k).points 2
  have hy : ∀ m : Fin 3, ‖(T.faceOpposite k).points m‖ = R := fun m ↦ by
    rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]; exact hsph _
  have hnorm_sum : ‖μ₁ • y₀ + μ₂ • y₁ + μ₃ • y₂‖ ^ 2 =
      μ₁ ^ 2 * ‖y₀‖ ^ 2 + μ₂ ^ 2 * ‖y₁‖ ^ 2 + μ₃ ^ 2 * ‖y₂‖ ^ 2 +
        2 * μ₁ * μ₂ * ⟪y₀, y₁⟫ + 2 * μ₂ * μ₃ * ⟪y₁, y₂⟫ + 2 * μ₃ * μ₁ * ⟪y₂, y₀⟫ := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm y₁ y₀, real_inner_comm y₂ y₁, real_inner_comm y₀ y₂]; ring
  rw [W_face_def, faceEdgeSq_def, norm_sub_sq_real y₁ y₂, norm_sub_sq_real y₂ y₀,
    norm_sub_sq_real y₀ y₁]
  change R ^ 2 - ‖μ₁ • y₀ + μ₂ • y₁ + μ₃ • y₂‖ ^ 2 = _
  rw [hnorm_sum, hy 0, hy 1, hy 2]
  nth_rw 1 [show R ^ 2 = (μ₁ + μ₂ + μ₃) ^ 2 * R ^ 2 by rw [hμ, one_pow, one_mul]]; ring

/-! ### 3. Face-region inclusion (`lem:faceinclusion`) and volume lower bound -/

/-- Open outward face region over the relative interior of the `k`-th face of `T`, bounded by
the enclosing sphere profile `√(κ_k^2 + (R^2 - ‖p‖^2)) - κ_k`. -/
noncomputable def faceOpenRegion (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) : Set E3 :=
  {z : E3 | ∃ (p : E3) (t : ℝ), T.barycentricAffine k p = 0 ∧
    (∀ j : Fin 4, j ≠ k → 0 < T.barycentricAffine j p) ∧ 0 < t ∧
    t < Real.sqrt (faceKappa T R k ^ 2 + (R ^ 2 - ‖p‖ ^ 2)) - faceKappa T R k ∧
    z = p + t • faceOutNormal T k}

/-- Definitional unfolding of `faceOpenRegion`. -/
theorem faceOpenRegion_def (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    faceOpenRegion T R k = {z : E3 | ∃ (p : E3) (t : ℝ), T.barycentricAffine k p = 0 ∧
      (∀ j : Fin 4, j ≠ k → 0 < T.barycentricAffine j p) ∧ 0 < t ∧
      t < Real.sqrt (faceKappa T R k ^ 2 + (R ^ 2 - ‖p‖ ^ 2)) - faceKappa T R k ∧
      z = p + t • faceOutNormal T k} := rfl

/-- Membership characterization of `faceOpenRegion`. -/
@[simp, grind =]
theorem mem_faceOpenRegion_iff {T : Affine.Simplex ℝ E3 3} {R : ℝ} {k : Fin 4} {z : E3} :
    z ∈ faceOpenRegion T R k ↔ ∃ (p : E3) (t : ℝ), T.barycentricAffine k p = 0 ∧
      (∀ j : Fin 4, j ≠ k → 0 < T.barycentricAffine j p) ∧ 0 < t ∧
      t < Real.sqrt (faceKappa T R k ^ 2 + (R ^ 2 - ‖p‖ ^ 2)) - faceKappa T R k ∧
      z = p + t • faceOutNormal T k := Iff.rfl

/-- Circumradius-aware face-region inclusion (`lem:faceinclusion`): if `K` has constant width `1`,
lies in `closedBall 0 R`, and contains the vertices `T.points i` on `sphere 0 R`, then
`faceOpenRegion T R k ⊆ (K : Set E3)`. -/
theorem faceOpenRegion_subset {K : ConvexBody E3} (hw : K.HasConstantWidth 1)
    {T : Affine.Simplex ℝ E3 3} {R : ℝ} (hsub : (K : Set E3) ⊆ Metric.closedBall 0 R)
    (hpts : ∀ i : Fin 4, T.points i ∈ (K : Set E3)) (hsph : ∀ i : Fin 4, ‖T.points i‖ = R)
    (k : Fin 4) : faceOpenRegion T R k ⊆ (K : Set E3) := by
  rintro z ⟨p, t, hpk, hp_pos, ht0, ht_lt, rfl⟩
  refine (hw.mem_iff_forall_dist_le (p + t • faceOutNormal T k)).mpr fun y hy ↦ ?_
  rw [dist_eq_norm]
  have hp_nonneg : ∀ i : Fin 4, 0 ≤ T.barycentricAffine i p := fun i ↦
    if hik : i = k then (hik ▸ hpk).ge else (hp_pos i hik).le
  have hsum_p := T.sum_barycentricAffine p; have hp_exp := eq_sum_barycentricAffine_smul T p
  have hp_norm_le : ‖p‖ ≤ R := calc
    ‖p‖ = ‖∑ i : Fin 4, T.barycentricAffine i p • T.points i‖ := by rw [hp_exp]
      _ ≤ ∑ i : Fin 4, ‖T.barycentricAffine i p • T.points i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 4, T.barycentricAffine i p * R := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hp_nonneg i), hsph i]
      _ = R := by rw [← Finset.sum_mul, hsum_p, one_mul]
  have hW_nn : 0 ≤ R ^ 2 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hnp : ⟪faceOutNormal T k, p⟫ = faceHeightOrigin T k := by
    rw [inner_faceOutNormal_eq, hpk, mul_zero, sub_zero]
  have hκ_nn : 0 ≤ faceKappa T R k := by
    have habs : |faceHeightOrigin T k| ≤ R :=
      (hnp ▸ abs_real_inner_le_norm (faceOutNormal T k) p).trans
        (by rw [norm_faceOutNormal, one_mul]; exact hp_norm_le)
    rw [faceKappa_def]; linarith [(abs_le.mp habs).1]
  have ht_sq : t ^ 2 + 2 * (R + faceHeightOrigin T k) * t ≤ R ^ 2 - ‖p‖ ^ 2 := by
    rw [← faceKappa_def]
    have h2 : (t + faceKappa T R k) ^ 2 ≤
        Real.sqrt (faceKappa T R k ^ 2 + (R ^ 2 - ‖p‖ ^ 2)) ^ 2 := by nlinarith [ht0, hκ_nn, ht_lt]
    rw [Real.sq_sqrt (by positivity)] at h2; linarith
  have hy_pt : ∀ i : Fin 4, ‖y‖ ^ 2 - 2 * ⟪T.points i, y⟫ + R ^ 2 ≤ 1 := fun i ↦ by
    have hdist : dist y (T.points i) ≤ 1 := (hw.mem_iff_forall_dist_le y).mp hy _ (hpts i)
    have hsq : ‖y - T.points i‖ ^ 2 ≤ 1 := by
      rw [dist_eq_norm] at hdist; nlinarith [norm_nonneg (y - T.points i)]
    rw [norm_sub_sq_real, hsph i, real_inner_comm] at hsq; exact hsq
  have hy_p : ‖y‖ ^ 2 - 2 * ⟪p, y⟫ + R ^ 2 ≤ 1 := by
    have hsum_le := Finset.sum_le_sum fun (i : Fin 4) (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hy_pt i) (hp_nonneg i)
    have hL : ∑ i : Fin 4, T.barycentricAffine i p * (‖y‖ ^ 2 - 2 * ⟪T.points i, y⟫ + R ^ 2) =
        ‖y‖ ^ 2 - 2 * ⟪p, y⟫ + R ^ 2 := by
      simp_rw [show ∀ i : Fin 4,
          T.barycentricAffine i p * (‖y‖ ^ 2 - 2 * ⟪T.points i, y⟫ + R ^ 2) =
            T.barycentricAffine i p * (‖y‖ ^ 2 + R ^ 2) -
              2 * ⟪T.barycentricAffine i p • T.points i, y⟫ from
        fun i ↦ by rw [real_inner_smul_left]; ring, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hsum_p, one_mul, ← sum_inner, hp_exp]; ring
    have hR_sum : ∑ i : Fin 4, T.barycentricAffine i p * (1 : ℝ) = 1 := by simp [hsum_p]
    linarith
  have hny : -R ≤ ⟪faceOutNormal T k, y⟫ := by
    have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hy
    have habs : |⟪faceOutNormal T k, y⟫| ≤ R := (abs_real_inner_le_norm _ _).trans
      (by rw [norm_faceOutNormal, one_mul]; exact hy_norm)
    linarith [(abs_le.mp habs).1]
  have hz_sq : ‖(p + t • faceOutNormal T k) - y‖ ^ 2 ≤ 1 := by
    rw [show (p + t • faceOutNormal T k) - y = (p - y) + t • faceOutNormal T k by abel,
      norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right, inner_sub_left,
      show ⟪p, faceOutNormal T k⟫ = faceHeightOrigin T k by rw [real_inner_comm]; exact hnp,
      real_inner_comm (faceOutNormal T k) y, norm_smul, Real.norm_of_nonneg ht0.le,
      norm_faceOutNormal, mul_one]
    have ht_ny : -(2 * t * ⟪faceOutNormal T k, y⟫) ≤ 2 * t * R := by nlinarith [ht0]
    linarith
  nlinarith [norm_nonneg (p + t • faceOutNormal T k - y)]

private lemma faceCombo_weights_eq (k : Fin 4) (a b : ℝ) (T : Affine.Simplex ℝ E3 3) :
    let w : Fin 4 → ℝ := fun i ↦ if i = Fin.succAbove k 0 then 1 - a - b
      else if i = Fin.succAbove k 1 then a else if i = Fin.succAbove k 2 then b else 0
    ∑ i, w i = 1 ∧ ∑ i, w i • T.points i = (1 - a - b) • (T.faceOpposite k).points 0 +
      a • (T.faceOpposite k).points 1 + b • (T.faceOpposite k).points 2 := by
  intro w
  let i0 := Fin.succAbove k 0; let i1 := Fin.succAbove k 1; let i2 := Fin.succAbove k 2
  have h01 : i0 ≠ i1 := Fin.succAbove_right_injective.ne (by decide)
  have h02 : i0 ≠ i2 := Fin.succAbove_right_injective.ne (by decide)
  have h12 : i1 ≠ i2 := Fin.succAbove_right_injective.ne (by decide)
  have hw : ∀ i : Fin 4, w i = (if i = i0 then 1 - a - b else 0) + (if i = i1 then a else 0) +
      (if i = i2 then b else 0) := fun i ↦ by
    by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> by_cases h2 : i = i2 <;>
      simp [w, i0, i1, i2, h0, h1, h2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hs : ∀ i : Fin 4, w i • T.points i = (if i = i0 then (1 - a - b) • T.points i else 0) +
      (if i = i1 then a • T.points i else 0) + (if i = i2 then b • T.points i else 0) := fun i ↦ by
    by_cases h0 : i = i0 <;> by_cases h1 : i = i1 <;> by_cases h2 : i = i2 <;>
      simp [w, i0, i1, i2, h0, h1, h2, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  exact ⟨by simp_rw [hw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp; ring,
    by
      simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp [i0, i1, i2, Affine.Simplex.faceOpposite_point_eq_point_succAbove]⟩

private noncomputable def faceChartLinear (T : Affine.Simplex ℝ E3 3) (k : Fin 4) : E3 →ₗ[ℝ] E3 :=
  let f := T.faceOpposite k
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.constr ℝ
    ![f.points 1 - f.points 0, f.points 2 - f.points 0, faceOutNormal T k]

private lemma det_faceChartLinear_sq (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    (LinearMap.det (faceChartLinear T k)) ^ 2 = 4 * (T.faceOpposite k).volume ^ 2 := by
  let f := T.faceOpposite k; let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let u₁ : E3 := f.points 1 - f.points 0; let u₂ : E3 := f.points 2 - f.points 0
  let n : E3 := faceOutNormal T k; let L := faceChartLinear T k
  let M := LinearMap.toMatrix b.toBasis b.toBasis L
  have hgram : Mᵀ * M = Matrix.gram ℝ ![u₁, u₂, n] := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, M, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, Matrix.gram_apply]
    have hL : ∀ m : Fin 3, L (b.toBasis m) = ![u₁, u₂, n] m := fun m ↦ by
      simp [L, faceChartLinear, b, u₁, u₂, n, f]
    rw [hL i, hL j, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  have h1 : ⟪u₁, n⟫ = 0 := by
    rw [real_inner_comm]; exact inner_faceOutNormal_faceOpposite_points_sub T k 1 0
  have h2 : ⟪u₂, n⟫ = 0 := by
    rw [real_inner_comm]; exact inner_faceOutNormal_faceOpposite_points_sub T k 2 0
  have h1' : ⟪n, u₁⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪n, u₂⟫ = 0 := by rw [real_inner_comm]; exact h2
  have hn : ‖n‖ = 1 := norm_faceOutNormal T k
  have hdet2 : (LinearMap.det L) ^ 2 = (Matrix.gram ℝ ![u₁, u₂]).det := by
    rw [← LinearMap.det_toMatrix b.toBasis L, sq]; nth_rw 1 [← Matrix.det_transpose M]
    rw [← Matrix.det_mul, hgram, Matrix.det_fin_three, Matrix.det_fin_two]
    simp [Matrix.gram_apply, h1, h2, h1', h2', hn]
  have hg : (Matrix.gram ℝ ![u₁, u₂]).det =
      (Matrix.gram ℝ fun i : Fin 2 ↦ f.points i.succ -ᵥ f.points 0).det := by
    congr 1; ext i j
    simp only [Matrix.gram_apply, vsub_eq_sub]; fin_cases i <;> fin_cases j <;> rfl
  rw [hdet2, hg, f.det_gram_eq_factorial_mul_volume_sq]; norm_num [Nat.factorial]; ring

private lemma abs_det_faceChartLinear (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    |LinearMap.det (faceChartLinear T k)| = 2 * (T.faceOpposite k).volume := by
  have hfv := Affine.Simplex.volume_pos (T.faceOpposite k)
  rw [← Real.sqrt_sq_eq_abs, det_faceChartLinear_sq,
    show 4 * (T.faceOpposite k).volume ^ 2 = (2 * (T.faceOpposite k).volume) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private lemma det_faceChartLinear_ne_zero (T : Affine.Simplex ℝ E3 3) (k : Fin 4) :
    LinearMap.det (faceChartLinear T k) ≠ 0 := fun h0 ↦ by
  have h := abs_det_faceChartLinear T k; rw [h0, abs_zero] at h
  linarith [Affine.Simplex.volume_pos (T.faceOpposite k)]

private noncomputable def faceChartMap (T : Affine.Simplex ℝ E3 3) (k : Fin 4) (v : E3) : E3 :=
  (T.faceOpposite k).points 0 + faceChartLinear T k v

private lemma faceChartMap_apply (T : Affine.Simplex ℝ E3 3) (k : Fin 4) (v : E3) :
    faceChartMap T k v = (1 - v 0 - v 1) • (T.faceOpposite k).points 0 +
      v 0 • (T.faceOpposite k).points 1 + v 1 • (T.faceOpposite k).points 2 +
      v 2 • faceOutNormal T k := by
  let f := T.faceOpposite k; let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv : v = v 0 • b.toBasis 0 + v 1 • b.toBasis 1 + v 2 • b.toBasis 2 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hL : faceChartLinear T k v = v 0 • (f.points 1 - f.points 0) +
      v 1 • (f.points 2 - f.points 0) + v 2 • faceOutNormal T k := by
    conv_lhs => rw [hv]; simp [faceChartLinear, map_add, map_smul, b]
  rw [faceChartMap, hL]; change f.points 0 + _ = _; module

private lemma sum_face_barycentric (T : Affine.Simplex ℝ E3 3) (k : Fin 4) (p : E3) :
    T.barycentricAffine (k.succAbove 0) p + T.barycentricAffine (k.succAbove 1) p +
      T.barycentricAffine (k.succAbove 2) p + T.barycentricAffine k p = 1 := by
  have h := T.sum_barycentricAffine p
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at h
  have her : ∑ i ∈ Finset.univ.erase k, T.barycentricAffine i p =
      ∑ m : Fin 3, T.barycentricAffine (k.succAbove m) p := by
    refine (Finset.sum_nbij k.succAbove
      (fun m _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne k m, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
    exact ⟨m, Finset.mem_univ m, rfl⟩
  rw [her, Fin.sum_univ_three] at h; linarith

private lemma faceChartMap_mem_iff (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) (v : E3) :
    faceChartMap T k v ∈ faceOpenRegion T R k ↔
      0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 ∧ 0 < v 2 ∧
        v 2 < Real.sqrt (faceKappa T R k ^ 2 +
          (R ^ 2 - ‖(1 - v 0 - v 1) • (T.faceOpposite k).points 0 +
            v 0 • (T.faceOpposite k).points 1 +
            v 1 • (T.faceOpposite k).points 2‖ ^ 2)) - faceKappa T R k := by
  let f := T.faceOpposite k; constructor
  · rintro ⟨p, t, hpk, hp_pos, ht0, ht_lt, hzv⟩
    let μ0 := T.barycentricAffine (Fin.succAbove k 0) p
    let μ1 := T.barycentricAffine (Fin.succAbove k 1) p
    let μ2 := T.barycentricAffine (Fin.succAbove k 2) p
    have hμ012 : μ0 + μ1 + μ2 = 1 := by linarith [sum_face_barycentric T k p, hpk]
    obtain ⟨_, hlin_w⟩ := faceCombo_weights_eq k μ1 μ2 T
    have hw_eq : ∀ i : Fin 4, (if i = Fin.succAbove k 0 then 1 - μ1 - μ2
        else if i = Fin.succAbove k 1 then μ1
        else if i = Fin.succAbove k 2 then μ2 else 0) = T.barycentricAffine i p := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp [(Fin.succAbove_ne i 0).symm, (Fin.succAbove_ne i 1).symm,
          (Fin.succAbove_ne i 2).symm, hpk]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hik
        have hinj := Fin.succAbove_right_injective (p := k)
        dsimp only [μ0, μ1, μ2] at hμ012 ⊢
        fin_cases m; · simp; linarith
        · simp [hinj.ne]
        · simp [hinj.ne]
    have hp_eq : p = (1 - μ1 - μ2) • f.points 0 + μ1 • f.points 1 + μ2 • f.points 2 := by
      rw [← hlin_w]; simp_rw [hw_eq]; exact (eq_sum_barycentricAffine_smul T p).symm
    let v' : E3 := WithLp.toLp 2 ![μ1, μ2, t]
    have hv'_eq : faceChartMap T k v' = p + t • faceOutNormal T k := by
      rw [faceChartMap_apply]; change (1 - μ1 - μ2) • _ + μ1 • _ + μ2 • _ + t • _ = _; rw [← hp_eq]
    let eL : E3 ≃L[ℝ] E3 := ((faceChartLinear T k).equivOfDetNeZero
      (det_faceChartLinear_ne_zero T k)).toContinuousLinearEquiv
    have hv_eq : v = v' := eL.injective (add_left_cancel (hzv.trans hv'_eq.symm))
    rw [show v 0 = μ1 by rw [hv_eq]; rfl, show v 1 = μ2 by rw [hv_eq]; rfl,
      show v 2 = t by rw [hv_eq]; rfl, ← hp_eq]
    exact ⟨hp_pos _ (Fin.succAbove_ne k 1), hp_pos _ (Fin.succAbove_ne k 2),
      by linarith [hp_pos _ (Fin.succAbove_ne k 0)], ht0, ht_lt⟩
  · rintro ⟨hv0, hv1, hv01, hv2, hv2_lt⟩
    obtain ⟨hsum_w, hlin_w⟩ := faceCombo_weights_eq k (v 0) (v 1) T
    let p_v := (1 - v 0 - v 1) • f.points 0 + v 0 • f.points 1 + v 1 • f.points 2
    refine ⟨p_v, v 2, ?_, ?_, hv2, hv2_lt, faceChartMap_apply T k v⟩
    · rw [show p_v = ∑ i, _ • T.points i from hlin_w.symm,
        barycentricAffine_affineCombination T hsum_w k]
      simp [(Fin.succAbove_ne k 0).symm, (Fin.succAbove_ne k 1).symm, (Fin.succAbove_ne k 2).symm]
    · intro j hjk
      rw [show p_v = ∑ i, _ • T.points i from hlin_w.symm,
        barycentricAffine_affineCombination T hsum_w j]
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
      have hinj := Fin.succAbove_right_injective (p := k)
      fin_cases m <;> simp [hinj.ne] <;> linarith

private lemma isOpen_faceChartDomain (φ : E3 → ℝ) (hφ : Continuous φ) :
    IsOpen {v : E3 | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 ∧ 0 < v 2 ∧ v 2 < φ v} := by
  have h0 : Continuous (fun v : E3 ↦ v 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun v : E3 ↦ v 1) := PiLp.continuous_apply 2 _ 1
  have h2 : Continuous (fun v : E3 ↦ v 2) := PiLp.continuous_apply 2 _ 2
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
    ((isOpen_lt (h0.add h1) continuous_const).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 hφ))))

/-- `faceOpenRegion T R k` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_faceOpenRegion (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    IsOpen (faceOpenRegion T R k) := by
  let eL : E3 ≃L[ℝ] E3 := ((faceChartLinear T k).equivOfDetNeZero
    (det_faceChartLinear_ne_zero T k)).toContinuousLinearEquiv
  let h : E3 ≃ₜ E3 := eL.toHomeomorph.trans (Homeomorph.addLeft ((T.faceOpposite k).points 0))
  let φ : E3 → ℝ := fun v ↦ Real.sqrt (faceKappa T R k ^ 2 +
    (R ^ 2 - ‖(1 - v 0 - v 1) • (T.faceOpposite k).points 0 + v 0 • (T.faceOpposite k).points 1 +
      v 1 • (T.faceOpposite k).points 2‖ ^ 2)) - faceKappa T R k
  have h0 : Continuous (fun v : E3 ↦ v 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun v : E3 ↦ v 1) := PiLp.continuous_apply 2 _ 1
  have him : faceOpenRegion T R k =
      h '' {v : E3 | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 ∧ 0 < v 2 ∧ v 2 < φ v} := by
    ext z; rw [mem_image]
    refine ⟨fun hz ↦ ⟨h.symm z, ?_, h.apply_symm_apply z⟩,
      fun ⟨v, hv, hzv⟩ ↦ hzv ▸ (faceChartMap_mem_iff T R k v).mpr hv⟩
    rw [mem_ofPred_eq, ← faceChartMap_mem_iff,
      show faceChartMap T k (h.symm z) = h (h.symm z) from rfl, h.apply_symm_apply]; exact hz
  rw [him]; exact h.isOpenMap _ (isOpen_faceChartDomain φ (by dsimp [φ]; fun_prop))

/-- `faceOpenRegion T R k` is Borel measurable. -/
theorem measurableSet_faceOpenRegion (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    MeasurableSet (faceOpenRegion T R k) := (isOpen_faceOpenRegion T R k).measurableSet

private lemma volume_open_chart_eq (φ : ℝ × ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ_nn : ∀ p ∈ stdSimplex2, 0 ≤ φ p) :
    let S : Set E3 := {v | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 ∧ 0 < v 2 ∧ v 2 < φ (v 0, v 1)}
    volume S = ENNReal.ofReal (∫ p in stdSimplex2, φ p) := by
  intro S
  let eAux : E3 ≃ᵐ (ℝ × ℝ) × ℝ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 2).trans
    (((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow).trans
      MeasurableEquiv.prodComm))
  have heAux : MeasurePreserving eAux volume volume := (Measure.measurePreserving_swap).comp
    (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3))))
  have heAux_apply : ∀ v : E3, eAux v = ((v 0, v 1), v 2) := fun v ↦ by
    simp [eAux, MeasurableEquiv.prodComm]; rfl
  let stdOpen : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hstdOpen_open : IsOpen stdOpen := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  let Tset : Set ((ℝ × ℝ) × ℝ) := {x | x.1 ∈ stdOpen ∧ 0 < x.2 ∧ x.2 < φ x.1}
  have hT_open : IsOpen Tset := (hstdOpen_open.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hφ_cont.comp continuous_fst)))
  have hS_eq : S = eAux ⁻¹' Tset := by
    ext v; simp only [S, Tset, stdOpen, mem_preimage, heAux_apply, mem_ofPred_eq]; tauto
  rw [hS_eq, heAux.measure_preimage hT_open.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hT_open.measurableSet]
  have hl : (∫⁻ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' Tset)) =
      ∫⁻ p in stdOpen, ENNReal.ofReal (φ p) := by
    rw [← lintegral_indicator hstdOpen_open.measurableSet]; refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ stdOpen
    · rw [indicator_of_mem hp, show Prod.mk p ⁻¹' Tset = Ioo 0 (φ p) by ext t; simp [Tset, hp],
        Real.volume_Ioo, sub_zero]
    · rw [indicator_of_notMem hp, show Prod.mk p ⁻¹' Tset = ∅ by ext t; simp [Tset, hp],
        measure_empty]
  have hsub : stdOpen ⊆ stdSimplex2 := fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  rw [hl, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_stdSimplex2_of_continuous hφ_cont).mono_set hsub)
    (ae_restrict_of_forall_mem hstdOpen_open.measurableSet fun p hp ↦ hφ_nn p (hsub hp))]
  have h02 : volume {p : ℝ × ℝ | p.2 = 0} = 0 := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (isClosed_eq continuous_snd continuous_const).measurableSet]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = 0} = {0} from fun _ ↦ rfl]
  have h01 : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
    rw [show {p : ℝ × ℝ | p.1 = 0} = Prod.swap ⁻¹' {p : ℝ × ℝ | p.2 = 0} from rfl,
      Measure.volume_eq_prod, (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).measure_preimage
        (isClosed_eq continuous_snd continuous_const).measurableSet.nullMeasurableSet]
    exact Measure.volume_eq_prod ℝ ℝ ▸ h02
  have h03 : volume {p : ℝ × ℝ | p.1 + p.2 = 1} = 0 := by
    have hcl : IsClosed {p : ℝ × ℝ | p.1 + p.2 = 1} := isClosed_eq (by fun_prop) continuous_const
    rw [Measure.volume_eq_prod, Measure.prod_apply hcl.measurableSet]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = {1 - x} from
      fun x ↦ by ext y; simp [eq_sub_iff_add_eq']]
  congr 1; refine setIntegral_congr_set <| ae_eq_set.mpr
    ⟨measure_mono_null (by simp [sdiff_eq_empty.mpr hsub]) measure_empty,
      measure_mono_null ?_ (measure_union_null h01 (measure_union_null h02 h03))⟩
  rintro ⟨x, y⟩ ⟨⟨hx, hy, hxy⟩, ho⟩
  by_cases hx0 : x = 0; · exact Or.inl hx0
  · by_cases hy0 : y = 0; · exact Or.inr (Or.inl hy0)
    · exact Or.inr (Or.inr (le_antisymm hxy (not_lt.mp fun hlt ↦
        ho ⟨lt_of_le_of_ne hx (Ne.symm hx0), lt_of_le_of_ne hy (Ne.symm hy0), hlt⟩)))

/-- Exact volume formula for `faceOpenRegion T R k` in terms of `faceArea` and `baryExpect`. -/
theorem volume_real_faceOpenRegion_eq {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (k : Fin 4) :
    let a := faceEdgeSq T k
    volume.real (faceOpenRegion T R k) = faceArea a.1 a.2.1 a.2.2 *
      baryExpect (fun μ₁ μ₂ μ₃ ↦
        faceHeight (faceKappa T R k) (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃)) := by
  dsimp only
  let a := faceEdgeSq T k; let f := T.faceOpposite k; let κ := faceKappa T R k
  let φ : ℝ × ℝ → ℝ := fun p ↦ faceHeight κ (wFace a.1 a.2.1 a.2.2 (1 - p.1 - p.2) p.1 p.2)
  have hφ_cont : Continuous φ := by simp only [φ, faceHeight_def, W_face_def]; fun_prop
  have hφ_nn : ∀ p ∈ stdSimplex2, 0 ≤ φ p := fun p hp ↦ faceHeight_nonneg
    (W_face_nonneg (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by linarith [hp.2.2]) hp.1 hp.2.1)
  let S : Set E3 := {v | 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 ∧ 0 < v 2 ∧ v 2 < φ (v 0, v 1)}
  let eL : E3 ≃L[ℝ] E3 := ((faceChartLinear T k).equivOfDetNeZero
    (det_faceChartLinear_ne_zero T k)).toContinuousLinearEquiv
  have hφ_sub : ∀ x y : ℝ, φ (x, y) = Real.sqrt (κ ^ 2 +
      (R ^ 2 - ‖(1 - x - y) • f.points 0 + x • f.points 1 + y • f.points 2‖ ^ 2)) - κ :=
    fun x y ↦ by rw [show φ (x, y) = faceHeight κ (wFace a.1 a.2.1 a.2.2 (1 - x - y) x y) from rfl,
      faceHeight_def, sq_sub_norm_sq_eq_wFace hsph k (by ring)]
  have him : faceOpenRegion T R k =
      (fun x : E3 ↦ f.points 0 + x) '' (faceChartLinear T k '' S) := by
    ext z; constructor
    · intro hz; let v : E3 := eL.symm (z - f.points 0)
      have hzv : faceChartMap T k v = z := by
        change f.points 0 + eL (eL.symm (z - f.points 0)) = z; simp
      refine ⟨faceChartLinear T k v, ⟨v, ?_, rfl⟩, hzv⟩
      simp only [S, mem_ofPred_eq]; rw [hφ_sub]
      exact (faceChartMap_mem_iff T R k v).mp (hzv.symm ▸ hz)
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change faceChartMap T k v ∈ faceOpenRegion T R k
      rw [faceChartMap_mem_iff, ← hφ_sub]; exact hv
  have htrans : volume ((fun x : E3 ↦ f.points 0 + x) '' (faceChartLinear T k '' S)) =
      volume (faceChartLinear T k '' S) := by
    have hpre : (fun x : E3 ↦ f.points 0 + x) '' (faceChartLinear T k '' S) =
        (fun x : E3 ↦ -f.points 0 + x) ⁻¹' (faceChartLinear T k '' S) := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [add_neg_cancel_left] using hx,
        fun hy ↦ ⟨-f.points 0 + y, hy, by abel⟩⟩
    have h0 : Continuous (fun v : E3 ↦ v 0) := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous (fun v : E3 ↦ v 1) := PiLp.continuous_apply 2 _ 1
    have hL_eq : (faceChartLinear T k : E3 → E3) = eL.toHomeomorph := rfl
    have hLS_meas : MeasurableSet (faceChartLinear T k '' S) :=
      hL_eq ▸ (eL.toHomeomorph.isOpenMap S (isOpen_faceChartDomain (fun v ↦ φ (v 0, v 1))
        (hφ_cont.comp (h0.prodMk h1)))).measurableSet
    rw [hpre, (measurePreserving_add_left volume (-f.points 0)).measure_preimage
      hLS_meas.nullMeasurableSet]
  have hfv := Affine.Simplex.volume_pos f
  have hvol : volume (faceOpenRegion T R k) =
      ENNReal.ofReal (2 * f.volume * ∫ p in stdSimplex2, φ p) := by
    rw [him, htrans, volume.addHaar_image_linearMap, abs_det_faceChartLinear,
      volume_open_chart_eq φ hφ_cont hφ_nn, ← ENNReal.ofReal_mul (by positivity)]
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_stdSimplex2 hφ_nn)), ← faceOpposite_volume_eq_faceArea T k,
    show baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃)) =
      2 * ∫ p in stdSimplex2, φ p by
    rw [← baryExpect_cycle₂ (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃)),
      baryExpect_def]]; ring

private lemma baryExpect_swap₁₃ (F : ℝ → ℝ → ℝ → ℝ) :
    baryExpect (fun μ₁ μ₂ μ₃ ↦ F μ₃ μ₂ μ₁) = baryExpect F :=
  (baryExpect_swap₁₂ (fun μ₁ μ₂ μ₃ ↦ F μ₃ μ₂ μ₁)).symm.trans (baryExpect_cycle₂ F)

private lemma faceVol_rev_eq (κ u v w : ℝ) :
    faceArea w v u * baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace w v u μ₁ μ₂ μ₃)) =
      faceArea u v w * baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace u v w μ₁ μ₂ μ₃)) := by
  have hA : faceArea w v u = faceArea u v w := by
    simp only [faceArea_def, show faceHeron w v u = faceHeron u v w by simp [faceHeron_def]; ring]
  have hW : baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace w v u μ₁ μ₂ μ₃)) =
      baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace u v w μ₁ μ₂ μ₃)) := by
    rw [← baryExpect_swap₁₃ (fun μ₁ μ₂ μ₃ ↦ faceHeight κ (wFace u v w μ₁ μ₂ μ₃))]
    refine baryExpect_congr fun p _ ↦ ?_; congr 1; simp only [W_face_def]; ring
  rw [hA, hW]

private lemma face_volume_ge_kappaS {T : Affine.Simplex ℝ E3 3} {R : ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (hR : 0 < R) (k : Fin 4) (hht : 0 ≤ faceHeightOrigin T k) :
    let a := faceEdgeSq T k; let s := (a.1 + a.2.1 + a.2.2) / 3
    faceArea a.1 a.2.1 a.2.2 *
        baryExpect (fun μ₁ μ₂ μ₃ ↦ faceHeight (kappaS R s) (wFace a.1 a.2.1 a.2.2 μ₁ μ₂ μ₃)) ≤
      volume.real (faceOpenRegion T R k) := by
  dsimp only; rw [volume_real_faceOpenRegion_eq hsph k]
  refine mul_le_mul_of_nonneg_left (baryExpect_mono
    (integrableOn_stdSimplex2_of_continuous (by simp only [faceHeight_def, W_face_def]; fun_prop))
    (integrableOn_stdSimplex2_of_continuous (by simp only [faceHeight_def, W_face_def]; fun_prop))
    fun p hp ↦ ?_) (faceArea_nonneg _ _ _)
  have hw_nn : 0 ≤ wFace (faceEdgeSq T k).1 (faceEdgeSq T k).2.1 (faceEdgeSq T k).2.2
      p.1 p.2 (1 - p.1 - p.2) :=
    W_face_nonneg (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hp.1 hp.2.1 (by linarith [hp.2.2])
  have hq := faceCircumSq_ge_s_div_three hsph k
  rw [show (1 - (3 - ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 +
      (faceEdgeSq T k).2.2)) / 3) / 3 =
      ((faceEdgeSq T k).1 + (faceEdgeSq T k).2.1 + (faceEdgeSq T k).2.2) / 3 / 3 by ring] at hq
  have hle := faceHeight_le_κ_s hR hq hw_nn
  rwa [show R + Real.sqrt (R ^ 2 - faceCircumSq T R k) = faceKappa T R k by
    rw [faceCircumSq_def, show R ^ 2 - (R ^ 2 - faceHeightOrigin T k ^ 2) =
      faceHeightOrigin T k ^ 2 by ring, Real.sqrt_sq hht, faceKappa_def]] at hle

/-- Combined tetrahedron-plus-faces volume lower bound (Sections 4.1--4.3):
`√((1 - D)(2 + D)) / 12 + 4 I_* (1 - D / 6)^(3/2) - 0.065 D^2 ≤ vol(int T) + ∑_k vol(R_k)`. -/
theorem tetrahedron_and_faces_volume_ge {T : Affine.Simplex ℝ E3 3} {R : ℝ} {lam : Fin 4 → ℝ}
    (hsph : ∀ i, ‖T.points i‖ = R) (hdiam : ∀ i j, ‖T.points i - T.points j‖ ≤ 1)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_sum : ∑ i, lam i = 1)
    (hbal : ∑ i, lam i • T.points i = 0) (hR : 609 / 1000 ≤ R)
    (hD : totalDeficit T.points ≤ 6 / 100) :
    Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 +
        4 * IStar * (1 - totalDeficit T.points / 6) ^ (3 / 2 : ℝ) -
        (65 / 1000 : ℝ) * totalDeficit T.points ^ 2 ≤
      volume.real (interior (T.closedInterior : Set E3)) +
        ∑ k : Fin 4, volume.real (faceOpenRegion T R k) := by
  have htet : Real.sqrt ((1 - totalDeficit T.points) * (2 + totalDeficit T.points)) / 12 ≤
      volume.real (interior (T.closedInterior : Set E3)) :=
    volume_real_interior_closedInterior T ▸ tetrahedron_simplex_volume_ge T hdiam hD
  have hsph0 : ∀ i, ‖T.points i - 0‖ = R := fun i ↦ by simpa using hsph i
  have hb_sq_le : ‖barycenterOffset T.points 0‖ ^ 2 ≤ totalDeficit T.points ^ 2 / 32 :=
    (norm_barycenterOffset_sq_le hsph0 hdiam (lt_of_le_of_lt hD (by norm_num))).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
        (by linarith [totalDeficit_nonneg hdiam]))
  let δ := fun i j : Fin 4 ↦ 1 - ‖T.points i - T.points j‖ ^ 2
  have hδ_nn : ∀ i j, 0 ≤ δ i j := fun i j ↦ by
    nlinarith [hdiam i j, norm_nonneg (T.points i - T.points j)]
  have hD_sum : totalDeficit T.points = δ 0 1 + δ 0 2 + δ 0 3 + δ 1 2 + δ 1 3 + δ 2 3 := by
    rw [totalDeficit_def]; simp [Fin.sum_univ_four, δ]; ring
  have hfaces := faces_final_of_edge_deficits (by norm_num at hR ⊢; exact hR)
    (hδ_nn 0 1) (hδ_nn 0 2) (hδ_nn 0 3) (hδ_nn 1 2) (hδ_nn 1 3) (hδ_nn 2 3)
    (by linarith : δ 0 1 + δ 0 2 + δ 0 3 + δ 1 2 + δ 1 3 + δ 2 3 ≤ 0.06) (sq_nonneg _)
    (by rw [← hD_sum]; exact hb_sq_le)
    (by rw [← hD_sum, s_bar_def]; linarith [totalDeficit_eq hsph0])
  dsimp only at hfaces; rw [← hD_sum] at hfaces
  have hrev_vol : ∀ (k i j m : Fin 4),
      Fin.succAbove k 0 = i → Fin.succAbove k 1 = j → Fin.succAbove k 2 = m →
      faceArea (1 - δ i j) (1 - δ i m) (1 - δ j m) * baryExpect (fun μ₁ μ₂ μ₃ ↦
        faceHeight (kappaS R (((1 - δ i j) + (1 - δ i m) + (1 - δ j m)) / 3))
          (wFace (1 - δ i j) (1 - δ i m) (1 - δ j m) μ₁ μ₂ μ₃)) ≤
        volume.real (faceOpenRegion T R k) := by
    intro k i j m h0 h1 h2
    have hge := face_volume_ge_kappaS hsph (by linarith : 0 < R) k
      (faceHeightOrigin_pos hlam_pos hlam_sum hbal k).le
    dsimp only at hge
    have ha : faceEdgeSq T k = (1 - δ j m, 1 - δ i m, 1 - δ i j) := by
      simp only [faceEdgeSq_def, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
        Fin.cast_refl, id, h0, h1, h2, δ]; rw [norm_sub_rev (T.points m) (T.points i)]; simp
    rw [ha, show ((1 - δ j m) + (1 - δ i m) + (1 - δ i j)) / 3 =
      ((1 - δ i j) + (1 - δ i m) + (1 - δ j m)) / 3 by ring, faceVol_rev_eq] at hge; exact hge
  have hsum4 : 4 * iReg * (1 - totalDeficit T.points / 6) ^ (3 / 2 : ℝ) -
      0.065 * totalDeficit T.points ^ 2 ≤ ∑ k : Fin 4, volume.real (faceOpenRegion T R k) := by
    rw [Fin.sum_univ_four]
    linarith [hrev_vol 0 1 2 3 (by decide) (by decide) (by decide),
      hrev_vol 1 0 2 3 (by decide) (by decide) (by decide),
      hrev_vol 2 0 1 3 (by decide) (by decide) (by decide),
      hrev_vol 3 0 1 2 (by decide) (by decide) (by decide)]
  have hIstar : 4 * IStar * (1 - totalDeficit T.points / 6) ^ (3 / 2 : ℝ) ≤
      4 * iReg * (1 - totalDeficit T.points / 6) ^ (3 / 2 : ℝ) := by
    have hpow := Real.rpow_nonneg (show 0 ≤ 1 - totalDeficit T.points / 6 by linarith) (3 / 2 : ℝ)
    nlinarith [show IStar < iReg by rw [IStar_def]; exact I_reg_gt]
  have h65 : (0.065 : ℝ) = 65 / 1000 := by norm_num
  linarith

/-! ### 4. Open edge normal-cone wedges and projection disjointness (`Section 5.1`) -/

/-- Open exterior normal-cone wedge over the open edge between `T.points i` and `T.points j`. -/
noncomputable def edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) : Set E3 :=
  {z : E3 | ∃ (p v : E3) (α t : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧
    p = (1 - α) • T.points i + α • T.points j ∧ 0 < t ∧ ‖v‖ = 1 ∧ ⟪v, T.points j - T.points i⟫ = 0 ∧
    (∀ m : Fin 4, m ≠ i → m ≠ j → ⟪v, T.points m - T.points i⟫ < 0) ∧ z = p + t • v}

/-- Definitional unfolding of `edgeWedgeOpen`. -/
theorem edgeWedgeOpen_def (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    edgeWedgeOpen T i j = {z : E3 | ∃ (p v : E3) (α t : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧
      p = (1 - α) • T.points i + α • T.points j ∧ 0 < t ∧ ‖v‖ = 1 ∧
      ⟪v, T.points j - T.points i⟫ = 0 ∧
      (∀ m : Fin 4, m ≠ i → m ≠ j → ⟪v, T.points m - T.points i⟫ < 0) ∧ z = p + t • v} := rfl

/-- Membership characterization of `edgeWedgeOpen`. -/
@[simp, grind =]
theorem mem_edgeWedgeOpen_iff {T : Affine.Simplex ℝ E3 3} {i j : Fin 4} {z : E3} :
    z ∈ edgeWedgeOpen T i j ↔ ∃ (p v : E3) (α t : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧
      p = (1 - α) • T.points i + α • T.points j ∧ 0 < t ∧ ‖v‖ = 1 ∧
      ⟪v, T.points j - T.points i⟫ = 0 ∧
      (∀ m : Fin 4, m ≠ i → m ≠ j → ⟪v, T.points m - T.points i⟫ < 0) ∧ z = p + t • v := Iff.rfl

private lemma edgeCombo_weights_eq {i j : Fin 4} (hij : i ≠ j) (α : ℝ)
    (T : Affine.Simplex ℝ E3 3) :
    let w : Fin 4 → ℝ := fun m ↦ if m = i then 1 - α else if m = j then α else 0
    ∑ m : Fin 4, w m = 1 ∧
      ∑ m : Fin 4, w m • T.points m = (1 - α) • T.points i + α • T.points j := by
  intro w
  have hw : ∀ m : Fin 4, w m = (if m = i then 1 - α else 0) + (if m = j then α else 0) :=
    fun m ↦ by by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [w, hmi, hmj, hij, hij.symm]
  have hs : ∀ m : Fin 4, w m • T.points m =
      (if m = i then (1 - α) • T.points m else 0) + (if m = j then α • T.points m else 0) :=
    fun m ↦ by by_cases hmi : m = i <;> by_cases hmj : m = j <;> simp [w, hmi, hmj, hij, hij.symm]
  exact ⟨by simp_rw [hw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp,
    by simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp⟩

private lemma exists_mem_compl_pair (a b : Fin 4) : ∃ m : Fin 4, m ≠ a ∧ m ≠ b := by
  have hne : ({a, b} : Finset (Fin 4)) ≠ Finset.univ := fun heq ↦ by
    have hle : Fintype.card (Fin 4) ≤ 2 := by
      rw [← Finset.card_univ, ← heq]; exact Finset.card_le_two
    norm_num at hle
  obtain ⟨m, hm⟩ : ∃ m : Fin 4, m ∉ ({a, b} : Finset (Fin 4)) := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  exact ⟨m, by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hm⟩

/-- `edgeWedgeOpen T i j` is an open subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    IsOpen (edgeWedgeOpen T i j) := by
  by_cases hij : i = j
  · subst hij
    have hset : edgeWedgeOpen T i i =
        ⋂ m ∈ Finset.univ.erase i, {z : E3 | ⟪z - T.points i, T.points m - T.points i⟫ < 0} := by
      ext z; simp only [mem_edgeWedgeOpen_iff, mem_iInter, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_ofPred_eq]
      constructor
      · rintro ⟨p, v, α, t, -, hp, ht0, -, -, hvm, rfl⟩ m hm
        rw [show p = T.points i by rw [hp, ← add_smul]; norm_num, add_sub_cancel_left,
          real_inner_smul_left]
        exact mul_neg_of_pos_of_neg ht0 (hvm m hm hm)
      · intro hz
        obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin 4, m₀ ≠ i := ⟨i + 1, by simp⟩
        have hne : z - T.points i ≠ 0 := fun h0 ↦ by
          have := hz m₀ hm₀; rw [h0, inner_zero_left] at this; linarith
        let t := ‖z - T.points i‖; have ht0 : 0 < t := norm_pos_iff.mpr hne
        have hvm : ∀ m : Fin 4, m ≠ i → m ≠ i →
            ⟪t⁻¹ • (z - T.points i), T.points m - T.points i⟫ < 0 := fun m hm _ ↦ by
          rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg (inv_pos.mpr ht0) (hz m hm)
        exact ⟨T.points i, t⁻¹ • (z - T.points i), 1 / 2, t, ⟨by norm_num, by norm_num⟩,
          by rw [← add_smul]; norm_num, ht0,
          by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), inv_mul_cancel₀ ht0.ne'],
          by simp, hvm, by simp [smul_smul, mul_inv_cancel₀ ht0.ne']⟩
    rw [hset]; exact isOpen_biInter_finset fun m _ ↦
      isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  · let e : E3 := T.points j - T.points i
    have he_pos : 0 < ‖e‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (T.independent.injective.ne (Ne.symm hij))))
    let αOf : E3 → ℝ := fun z ↦ ⟪z - T.points i, e⟫ / ‖e‖ ^ 2
    let pOf : E3 → E3 := fun z ↦ (1 - αOf z) • T.points i + αOf z • T.points j
    let wOf : E3 → E3 := fun z ↦ z - pOf z
    have hcont_α : Continuous αOf :=
      ((continuous_id.sub continuous_const).inner continuous_const).div_const _
    have hcont_w : Continuous wOf := continuous_id.sub
      (((continuous_const.sub hcont_α).smul continuous_const).add (hcont_α.smul continuous_const))
    have hset : edgeWedgeOpen T i j = {z : E3 | 0 < αOf z} ∩ {z : E3 | αOf z < 1} ∩
        ⋂ m ∈ Finset.univ.filter (fun m ↦ m ≠ i ∧ m ≠ j),
          {z : E3 | ⟪wOf z, T.points m - T.points i⟫ < 0} := by
      ext z; simp only [mem_edgeWedgeOpen_iff, mem_inter_iff, mem_iInter, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨p, v, α, t, hα, hp, ht0, -, hve, hvm, rfl⟩
        have hα_eq : αOf (p + t • v) = α := by
          have hsub : p + t • v - T.points i = α • e + t • v := by rw [hp]; dsimp [e]; module
          dsimp only [αOf]; rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hve, mul_zero, add_zero, mul_div_cancel_right₀ _ he_pos.ne']
        have hp_eq : pOf (p + t • v) = p := by
          change (1 - αOf (p + t • v)) • T.points i + αOf (p + t • v) • T.points j = p
          rw [hα_eq, ← hp]
        refine ⟨⟨hα_eq ▸ hα.1, hα_eq ▸ hα.2⟩, fun m ⟨hmi, hmj⟩ ↦ ?_⟩
        rw [show wOf (p + t • v) = t • v by simp [wOf, hp_eq], real_inner_smul_left]
        exact mul_neg_of_pos_of_neg ht0 (hvm m hmi hmj)
      · rintro ⟨⟨hα0, hα1⟩, hw_neg⟩
        obtain ⟨m₀, hmi₀, hmj₀⟩ := exists_mem_compl_pair i j
        have hw_ne : wOf z ≠ 0 := fun h0 ↦ by
          have := hw_neg m₀ ⟨hmi₀, hmj₀⟩; rw [h0, inner_zero_left] at this; linarith
        let t := ‖wOf z‖; have ht0 : 0 < t := norm_pos_iff.mpr hw_ne
        have hwe : ⟪wOf z, e⟫ = 0 := by
          rw [show wOf z = (z - T.points i) - αOf z • e by simp only [wOf, pOf, e]; module,
            inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          dsimp only [αOf]; rw [div_mul_cancel₀ _ he_pos.ne', sub_self]
        have hvm : ∀ m : Fin 4, m ≠ i → m ≠ j →
            ⟪t⁻¹ • wOf z, T.points m - T.points i⟫ < 0 := fun m hmi hmj ↦ by
          rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg (inv_pos.mpr ht0)
            (hw_neg m ⟨hmi, hmj⟩)
        exact ⟨pOf z, t⁻¹ • wOf z, αOf z, t, ⟨hα0, hα1⟩, rfl, ht0,
          by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), inv_mul_cancel₀ ht0.ne'],
          by rw [real_inner_smul_left, hwe, mul_zero], hvm,
          by simp [smul_smul, mul_inv_cancel₀ ht0.ne', wOf]⟩
    rw [hset]
    exact (isOpen_lt continuous_const hcont_α).inter (isOpen_lt hcont_α continuous_const) |>.inter
      (isOpen_biInter_finset fun m _ ↦ isOpen_lt (hcont_w.inner continuous_const) continuous_const)

/-- `edgeWedgeOpen T i j` is Borel measurable. -/
theorem measurableSet_edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    MeasurableSet (edgeWedgeOpen T i j) := (isOpen_edgeWedgeOpen T i j).measurableSet

private lemma nearestPointProj_eq_of_forall_vertices {T : Affine.Simplex ℝ E3 3} {z p : E3}
    (hp : p ∈ T.closedInterior) (hvert : ∀ m : Fin 4, ⟪z - p, T.points m - p⟫ ≤ 0) :
    Metric.nearestPointProj (T.closedInterior : Set E3) z = p := by
  have hconv : Convex ℝ (T.closedInterior : Set E3) :=
    T.closedSimplex_eq_closedInterior ▸ T.convex_closedSimplex
  have hunp : z ∈ Metric.unpSet (T.closedInterior : Set E3) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex T.nonempty_closedInterior
      T.isClosed_closedInterior hconv]; trivial
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hconv]; refine ⟨hp, fun q hq ↦ ?_⟩
  rw [show q - p = ∑ m : Fin 4, T.barycentricAffine m q • (T.points m - p) by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, T.sum_barycentricAffine q,
      one_smul, eq_sum_barycentricAffine_smul T q], inner_sum]
  exact Finset.sum_nonpos fun m _ ↦ by
    rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos
      ((mem_closedInterior_iff_barycentricAffine_nonneg T).mp hq m) (hvert m)

/-- Nearest-point projection of a point `p + t • n_k` in the `k`-th face open region onto
`T.closedInterior` equals `p`. -/
theorem nearestPointProj_faceOpenRegion {T : Affine.Simplex ℝ E3 3} {k : Fin 4}
    {p z : E3} {t : ℝ} (hp0 : T.barycentricAffine k p = 0)
    (hp_pos : ∀ j : Fin 4, j ≠ k → 0 < T.barycentricAffine j p) (ht : 0 < t)
    (hz : z = p + t • faceOutNormal T k) :
    Metric.nearestPointProj (T.closedInterior : Set E3) z = p := by
  have hp_cl : p ∈ T.closedInterior := (mem_closedInterior_iff_barycentricAffine_nonneg T).mpr
    fun i ↦ if hik : i = k then (hik ▸ hp0).ge else (hp_pos i hik).le
  refine nearestPointProj_eq_of_forall_vertices hp_cl fun m ↦ ?_
  rw [hz, add_sub_cancel_left, real_inner_smul_left, inner_sub_right,
    inner_faceOutNormal_eq T k (T.points m), inner_faceOutNormal_eq T k p, hp0, mul_zero, sub_zero,
    T.barycentricAffine_points]
  by_cases hm : m = k <;> simp [hm]; linarith [mul_pos ht (T.height_pos k)]

/-- Nearest-point projection of a point `p + t • v` in the `(i, j)`-th edge open wedge onto
`T.closedInterior` equals `p`. -/
theorem nearestPointProj_edgeWedgeOpen {T : Affine.Simplex ℝ E3 3} {i j : Fin 4}
    {p v z : E3} {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hp : p = (1 - α) • T.points i + α • T.points j) (ht : 0 < t)
    (hve : ⟪v, T.points j - T.points i⟫ = 0)
    (hvm : ∀ m : Fin 4, m ≠ i → m ≠ j → ⟪v, T.points m - T.points i⟫ < 0)
    (hz : z = p + t • v) : Metric.nearestPointProj (T.closedInterior : Set E3) z = p := by
  have hp_cl : p ∈ T.closedInterior := by
    rw [← T.closedSimplex_eq_closedInterior, T.mem_closedSimplex_iff]
    by_cases hij : i = j
    · subst hij; refine ⟨fun m ↦ if m = i then 1 else 0,
        fun m ↦ by dsimp only; split_ifs <;> norm_num, by simp,
        by simp [show p = T.points i by rw [hp, ← add_smul]; norm_num]⟩
    · obtain ⟨hsum_w, hlin_w⟩ := edgeCombo_weights_eq hij α T
      refine ⟨fun m ↦ if m = i then 1 - α else if m = j then α else 0,
        fun m ↦ by dsimp only; split_ifs <;> linarith [hα.1, hα.2], hsum_w, hlin_w.trans hp.symm⟩
  refine nearestPointProj_eq_of_forall_vertices hp_cl fun m ↦ ?_
  rw [hz, add_sub_cancel_left, real_inner_smul_left,
    show ⟪v, T.points m - p⟫ = ⟪v, T.points m - T.points i⟫ by
      rw [show T.points m - p = (T.points m - T.points i) - α • (T.points j - T.points i) by
        rw [hp]; module, inner_sub_right, real_inner_smul_right, hve, mul_zero, sub_zero]]
  by_cases hmi : m = i; · subst hmi; simp
  · by_cases hmj : m = j; · subst hmj; rw [hve, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos ht.le (hvm m hmi hmj).le

/-- Barycentric characterization of `nearestPointProj` on `faceOpenRegion T R k`. -/
theorem barycentricAffine_nearestPointProj_faceOpenRegion {T : Affine.Simplex ℝ E3 3}
    {R : ℝ} {k : Fin 4} {z : E3} (hz : z ∈ faceOpenRegion T R k) :
    T.barycentricAffine k (Metric.nearestPointProj (T.closedInterior : Set E3) z) = 0 ∧
      ∀ m : Fin 4, m ≠ k →
        0 < T.barycentricAffine m (Metric.nearestPointProj (T.closedInterior : Set E3) z) := by
  obtain ⟨p, t, hp0, hp_pos, ht0, _, hzp⟩ := hz
  rw [nearestPointProj_faceOpenRegion hp0 hp_pos ht0 hzp]; exact ⟨hp0, hp_pos⟩

/-- Barycentric characterization of `nearestPointProj` on `edgeWedgeOpen T i j`. -/
theorem barycentricAffine_nearestPointProj_edgeWedgeOpen {T : Affine.Simplex ℝ E3 3}
    {i j : Fin 4} {z : E3} (hz : z ∈ edgeWedgeOpen T i j) :
    0 < T.barycentricAffine i (Metric.nearestPointProj (T.closedInterior : Set E3) z) ∧
      0 < T.barycentricAffine j (Metric.nearestPointProj (T.closedInterior : Set E3) z) ∧
      ∀ m : Fin 4, m ≠ i → m ≠ j →
        T.barycentricAffine m (Metric.nearestPointProj (T.closedInterior : Set E3) z) = 0 := by
  obtain ⟨p, v, α, t, hα, hp, ht0, _, hve, hvm, hzp⟩ := hz
  rw [nearestPointProj_edgeWedgeOpen hα hp ht0 hve hvm hzp, hp]
  by_cases hij : i = j
  · subst hij
    rw [show (1 - α) • T.points i + α • T.points i = T.points i by rw [← add_smul]; norm_num]
    exact ⟨by simp, by simp, fun m hmi _ ↦ by
      rw [T.barycentricAffine_points]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hmi.symm⟩
  · obtain ⟨hsum_w, hlin_w⟩ := edgeCombo_weights_eq hij α T; rw [← hlin_w]
    refine ⟨by rw [barycentricAffine_affineCombination T hsum_w i]; simp [hα.2],
      by rw [barycentricAffine_affineCombination T hsum_w j]; simp [Ne.symm hij, hα.1],
      fun m hmi hmj ↦ by rw [barycentricAffine_affineCombination T hsum_w m]; simp [hmi, hmj]⟩

/-- Disjointness of `interior T.closedInterior` and `faceOpenRegion T R k`. -/
theorem disjoint_interior_faceOpenRegion (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k : Fin 4) :
    Disjoint (interior (T.closedInterior : Set E3)) (faceOpenRegion T R k) :=
  Set.disjoint_left.mpr fun z hz_int hz_face ↦ by
    have hk0 := (barycentricAffine_nearestPointProj_faceOpenRegion hz_face).1
    rw [Metric.nearestPointProj_of_mem (interior_subset hz_int)] at hk0
    rw [interior_closedInterior_eq_interior, mem_interior_iff_barycentricAffine_pos] at hz_int
    linarith [hz_int k]

/-- Disjointness of `interior T.closedInterior` and `edgeWedgeOpen T i j`. -/
theorem disjoint_interior_edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) (i j : Fin 4) :
    Disjoint (interior (T.closedInterior : Set E3)) (edgeWedgeOpen T i j) :=
  Set.disjoint_left.mpr fun z hz_int hz_edge ↦ by
    obtain ⟨m, hmi, hmj⟩ := exists_mem_compl_pair i j
    have hm0 := (barycentricAffine_nearestPointProj_edgeWedgeOpen hz_edge).2.2 m hmi hmj
    rw [Metric.nearestPointProj_of_mem (interior_subset hz_int)] at hm0
    rw [interior_closedInterior_eq_interior, mem_interior_iff_barycentricAffine_pos] at hz_int
    linarith [hz_int m]

/-- Disjointness of distinct open face regions `faceOpenRegion T R k₁` and
`faceOpenRegion T R k₂` (`k₁ ≠ k₂`). -/
theorem disjoint_faceOpenRegion (T : Affine.Simplex ℝ E3 3) (R : ℝ) {k₁ k₂ : Fin 4}
    (hk : k₁ ≠ k₂) : Disjoint (faceOpenRegion T R k₁) (faceOpenRegion T R k₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by linarith
    [(barycentricAffine_nearestPointProj_faceOpenRegion hz₁).1,
     (barycentricAffine_nearestPointProj_faceOpenRegion hz₂).2 k₁ hk]

/-- Disjointness of `faceOpenRegion T R k` and `edgeWedgeOpen T i j`. -/
theorem disjoint_faceOpenRegion_edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) (R : ℝ) (k i j : Fin 4) :
    Disjoint (faceOpenRegion T R k) (edgeWedgeOpen T i j) := by
  refine Set.disjoint_left.mpr fun z hz_face hz_edge ↦ ?_
  have hf := barycentricAffine_nearestPointProj_faceOpenRegion hz_face
  have he := barycentricAffine_nearestPointProj_edgeWedgeOpen hz_edge
  by_cases hki : k = i; · subst hki; linarith [hf.1, he.1]
  · by_cases hkj : k = j; · subst hkj; linarith [hf.1, he.2.1]
    · have hne : ({k, i, j} : Finset (Fin 4)) ≠ Finset.univ := fun heq ↦ by
        have hle : Fintype.card (Fin 4) ≤ 3 := by
          rw [← Finset.card_univ, ← heq]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        norm_num at hle
      obtain ⟨m, hm⟩ : ∃ m : Fin 4, m ∉ ({k, i, j} : Finset (Fin 4)) := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      linarith [hf.2 m hm.1, he.2.2 m hm.2.1 hm.2.2]

/-- Disjointness of distinct open edge wedges `edgeWedgeOpen T i₁ j₁` and
`edgeWedgeOpen T i₂ j₂` (`i₁ < j₁`, `i₂ < j₂`, `(i₁, j₁) ≠ (i₂, j₂)`). -/
theorem disjoint_edgeWedgeOpen (T : Affine.Simplex ℝ E3 3) {i₁ j₁ i₂ j₂ : Fin 4}
    (h1 : i₁ < j₁) (h2 : i₂ < j₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (edgeWedgeOpen T i₁ j₁) (edgeWedgeOpen T i₂ j₂) := by
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have he₁ := barycentricAffine_nearestPointProj_edgeWedgeOpen hz₁
  have he₂ := barycentricAffine_nearestPointProj_edgeWedgeOpen hz₂
  by_cases hi : i₁ = i₂
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext hi h)
    by_cases hj1i2 : j₁ = i₂
    · exact lt_irrefl i₂ (lt_of_lt_of_eq (hi ▸ h1) hj1i2)
    · linarith [he₁.2.1, he₂.2.2 j₁ hj1i2 hj]
  · by_cases hi1j2 : i₁ = j₂
    · linarith [he₁.2.1, he₂.2.2 j₁ (fun h ↦ lt_asymm h1 (by simpa [hi1j2, h] using h2))
        (fun h ↦ lt_irrefl i₁ (h1.trans_eq (h.trans hi1j2.symm)))]
    · linarith [he₁.1, he₂.2.2 i₁ hi hi1j2]

/-- Complete pairwise disjointness via unique nearest-point projection onto `T.closedInterior`
of the interior of `T`, the four open face regions, and the six open edge wedges (`Section 5.1`). -/
theorem regions_pairwise_disjoint (T : Affine.Simplex ℝ E3 3) (R : ℝ) :
    (∀ k : Fin 4, Disjoint (interior (T.closedInterior : Set E3)) (faceOpenRegion T R k)) ∧
    (∀ i j : Fin 4, Disjoint (interior (T.closedInterior : Set E3)) (edgeWedgeOpen T i j)) ∧
    (∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → Disjoint (faceOpenRegion T R k₁) (faceOpenRegion T R k₂)) ∧
    (∀ k i j : Fin 4, Disjoint (faceOpenRegion T R k) (edgeWedgeOpen T i j)) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin 4, i₁ < j₁ → i₂ < j₂ → (i₁, j₁) ≠ (i₂, j₂) →
      Disjoint (edgeWedgeOpen T i₁ j₁) (edgeWedgeOpen T i₂ j₂)) :=
  ⟨fun k ↦ disjoint_interior_faceOpenRegion T R k, fun i j ↦ disjoint_interior_edgeWedgeOpen T i j,
   fun _ _ hk ↦ disjoint_faceOpenRegion T R hk,
   fun k i j ↦ disjoint_faceOpenRegion_edgeWedgeOpen T R k i j,
   fun _ _ _ _ h1 h2 hne ↦ disjoint_edgeWedgeOpen T h1 h2 hne⟩

end Papers.arxiv_2610_13964
