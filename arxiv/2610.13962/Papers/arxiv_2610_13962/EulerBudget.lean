module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.GenericDefs

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Generic Vertex Stratification, Exterior-Angle Identities, and the Euler Side Budget

This module classifies all polygon vertices of a generic clipped power diagram in $Q = [0, 1]^2$,
establishes the exterior-angle relations at square corners, open-side transitions, and interior
three-cell power vertices, and proves the Euler side budget (`\label{lem:euler-budget}`).

## Main declarations

- `IsGenericClippedPowerDiagram.cornerOwner`, `IsUnitSquareDiskPacking.existsUnique_corner_vertex`:
  unique cell owner of each square corner and its unique polygon vertex with angle $\pi / 2$.
- `IsGenericClippedPowerDiagram.finite_boundaryTransitionSet`,
  `IsUnitSquareDiskPacking.transition_owners_and_angles`: finiteness of open-side transitions,
  two-cell ownership, consecutive wall/radical normals, and supplementary exterior-angle sum $\pi$.
- `IsGenericClippedPowerDiagram.finite_interiorPowerVertexSet`,
  `IsUnitSquareDiskPacking.interior_owners_and_angles`,
  `IsUnitSquareDiskPacking.cellPolygon_mem_strata`: finiteness of interior power vertices, triangle
  exterior-angle sum $\pi$, and exhaustive classification of all cell-polygon vertices.
- `IsUnitSquareDiskPacking.interiorVertexCount_add_transitionCount_eq`,
  `IsUnitSquareDiskPacking.euler_edge_budget_identities`,
  `IsUnitSquareDiskPacking.totalSideCount_eq_euler`,
  `IsUnitSquareDiskPacking.totalSideCount_twentySix_eq`: Gauss--Bonnet balance $I + T + 2 = 2n$,
  planar edge-budget identities, and $M = 6n - 2 - T$ ($M = 154 - T$ for $n = 26$).

## Source correspondence

- `sections/proof.tex` (`\label{sec:upper-proof}`, lines 130--168 and 194--198):
  `IsGenericClippedPowerDiagram.cornerOwner`, `IsUnitSquareDiskPacking.existsUnique_corner_vertex`,
  `IsUnitSquareDiskPacking.transition_owners_and_angles`,
  `IsUnitSquareDiskPacking.interior_owners_and_angles`,
  `IsUnitSquareDiskPacking.interiorVertexCount_add_transitionCount_eq`,
  `IsUnitSquareDiskPacking.euler_edge_budget_identities`,
  `IsUnitSquareDiskPacking.totalSideCount_eq_euler`,
  `IsUnitSquareDiskPacking.totalSideCount_twentySix_eq`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Function MeasureTheory Metric Polygon Real Set
open scoped EuclideanGeometry RealInnerProductSpace

/-! ### Linear-functional uniqueness, extreme points, and active half-planes -/

private lemma eq_of_areaForm_ne_zero_of_inner_eq {u₁ u₂ x y : EuclideanSpace ℝ (Fin 2)}
    (harea : stdPlaneOrientation.areaForm u₁ u₂ ≠ 0)
    (h1 : ⟪u₁, x⟫ = ⟪u₁, y⟫) (h2 : ⟪u₂, x⟫ = ⟪u₂, y⟫) : x = y := by
  have hd : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by rwa [stdPlaneOrientation_areaForm_apply] at harea
  have hlin : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪u, x⟫ = ⟪u, y⟫ →
      u 0 * (x 0 - y 0) + u 1 * (x 1 - y 1) = 0 := fun u hu ↦ by
    have hs : ⟪u, x - y⟫ = 0 := by rw [inner_sub_right, hu, sub_self]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hs
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at hs; linarith
  have hx0 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (x 0 - y 0) = 0 := by
    linear_combination u₂ 1 * hlin u₁ h1 - u₁ 1 * hlin u₂ h2
  have hx1 : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (x 1 - y 1) = 0 := by
    linear_combination u₁ 0 * hlin u₂ h2 - u₂ 0 * hlin u₁ h1
  ext k; fin_cases k
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hd)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_left hd)

private lemma mem_extremePoints_of_areaForm_ne_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S)
    (harea : stdPlaneOrientation.areaForm u₁ u₂ ≠ 0)
    (h1 : ∀ y ∈ S, ⟪u₁, y⟫ ≤ ⟪u₁, x⟫) (h2 : ∀ y ∈ S, ⟪u₂, y⟫ ≤ ⟪u₂, x⟫) :
    x ∈ S.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]; refine ⟨hx, fun a ha b hb hab ↦ ?_⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := openSegment_eq_image ℝ a b ▸ hab
  have hc : ∀ u, (1 - t) * ⟪u, a⟫ + t * ⟪u, b⟫ = ⟪u, x⟫ := fun u ↦ by
    rw [← hcomb, inner_add_right, inner_smul_right, inner_smul_right]
  exact eq_of_areaForm_ne_zero_of_inner_eq harea
    (by nlinarith [hc u₁, h1 a ha, h1 b hb]) (by nlinarith [hc u₂, h2 a ha, h2 b hb])

private lemma eq_of_ncard_le_one {α : Type*} [Finite α] {s : Set α} (hs : s.ncard ≤ 1)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : a = b := by
  by_contra hab
  have hle : ({a, b} : Set α).ncard ≤ s.ncard :=
    Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption) (Set.toFinite s)
  rw [Set.ncard_pair hab] at hle; omega

section GenericN

variable {n : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}

/-- `h.cellPolygon i` is injective on `Fin (h.cellSideCount i)`. -/
theorem IsUnitSquareDiskPacking.injective_cellPolygon
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) : Function.Injective (h.cellPolygon i) :=
  (h.isStrictlyPosConvex_cellPolygon i).injective

/-- Extreme points of `clippedPowerCell z r i` coincide with vertices of `h.cellPolygon i`. -/
theorem IsUnitSquareDiskPacking.mem_extremePoints_clippedPowerCell_iff
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ (clippedPowerCell z r i).extremePoints ℝ ↔
      ∃ j : Fin (h.cellSideCount i), h.cellPolygon i j = x := by
  rw [← h.hull_cellPolygon i, (h.isStrictlyPosConvex_cellPolygon i).extremePoints_hull,
    vertexSet_def, Set.mem_range]

private lemma active_halfPlane_cases {a : Fin n} {x : EuclideanSpace ℝ (Fin 2)}
    (hxa : x ∈ clippedPowerCell z r a) {t : Fin ((n - 1) + 4)} :
    ⟪clippedPowerCellNormal z a t, x⟫ = clippedPowerCellRhs z r a t →
      (∃ k : Fin (n - 1), t = Fin.castAdd 4 k ∧ x ∈ clippedPowerCell z r (otherDiskIndex a k)) ∨
      (∃ w : Fin 4, t = Fin.natAdd (n - 1) w ∧ ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w) :=
  Fin.addCases
    (fun k heq ↦ Or.inl ⟨k, rfl, (mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hxa k).mpr heq⟩)
    (fun w heq ↦ Or.inr ⟨w, rfl, by
      rwa [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd] at heq⟩) t

private lemma cellHalfPlaneIdx_pred_ne_self (h : IsUnitSquareDiskPacking z r)
    (i : Fin n) (j : Fin (h.cellSideCount i)) :
    h.cellHalfPlaneIdx i ((finRotate (h.cellSideCount i)).symm j) ≠ h.cellHalfPlaneIdx i j := by
  refine (h.injective_cellHalfPlaneIdx i).ne fun heq ↦ ?_
  have h1 := congrArg (finRotate (h.cellSideCount i)) heq
  have hm3 := h.three_le_cellSideCount i
  have : NeZero (h.cellSideCount i) := ⟨by omega⟩
  rw [Equiv.apply_symm_apply, finRotate_apply] at h1
  exact TauCeti.add_one_ne_self (by omega) j h1.symm

private lemma inner_cellHalfPlaneIdx_pred_eq (h : IsUnitSquareDiskPacking z r)
    (i : Fin n) (j : Fin (h.cellSideCount i)) :
    ⟪clippedPowerCellNormal z i
        (h.cellHalfPlaneIdx i ((finRotate (h.cellSideCount i)).symm j)), h.cellPolygon i j⟫ =
      clippedPowerCellRhs z r i
        (h.cellHalfPlaneIdx i ((finRotate (h.cellSideCount i)).symm j)) := by
  simpa only [Equiv.apply_symm_apply] using
    h.inner_cellHalfPlaneIdx_next i ((finRotate (h.cellSideCount i)).symm j)

private lemma areaForm_cellHalfPlaneIdx_pred_self_pos (h : IsUnitSquareDiskPacking z r)
    (i : Fin n) (j : Fin (h.cellSideCount i)) :
    0 < stdPlaneOrientation.areaForm
      (clippedPowerCellNormal z i (h.cellHalfPlaneIdx i ((finRotate (h.cellSideCount i)).symm j)))
      (clippedPowerCellNormal z i (h.cellHalfPlaneIdx i j)) := by
  have hspc := h.isStrictlyPosConvex_cellPolygon i
  have hsin := Real.sin_pos_of_pos_of_lt_pi (exteriorAngle_pos hspc j) (exteriorAngle_lt_pi hspc j)
  rw [sin_exteriorAngle_eq_areaForm_outwardEdgeNormal hspc j, h.outwardEdgeNormal_cellPolygon,
    h.outwardEdgeNormal_cellPolygon, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at hsin
  exact pos_of_mul_pos_right hsin (mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))

private lemma existsUnique_cellPolygon_of_two_active (h : IsUnitSquareDiskPacking z r)
    {a : Fin n} {x : EuclideanSpace ℝ (Fin 2)} (hxa : x ∈ clippedPowerCell z r a)
    {t₁ t₂ : Fin ((n - 1) + 4)}
    (ht₁ : ⟪clippedPowerCellNormal z a t₁, x⟫ = clippedPowerCellRhs z r a t₁)
    (ht₂ : ⟪clippedPowerCellNormal z a t₂, x⟫ = clippedPowerCellRhs z r a t₂)
    (hpos : 0 < stdPlaneOrientation.areaForm
      (clippedPowerCellNormal z a t₁) (clippedPowerCellNormal z a t₂))
    (hact : ∀ {t : Fin ((n - 1) + 4)},
      ⟪clippedPowerCellNormal z a t, x⟫ = clippedPowerCellRhs z r a t → t = t₁ ∨ t = t₂) :
    ∃ ja : Fin (h.cellSideCount a),
      (h.cellPolygon a ja = x ∧ ∀ j', h.cellPolygon a j' = x → j' = ja) ∧
      h.cellHalfPlaneIdx a ((finRotate (h.cellSideCount a)).symm ja) = t₁ ∧
      h.cellHalfPlaneIdx a ja = t₂ := by
  have hle : ∀ t, ⟪clippedPowerCellNormal z a t, x⟫ = clippedPowerCellRhs z r a t →
      ∀ y ∈ clippedPowerCell z r a,
        ⟪clippedPowerCellNormal z a t, y⟫ ≤ ⟪clippedPowerCellNormal z a t, x⟫ := fun t ht y hy ↦ by
    rw [ht]; rw [clippedPowerCell_eq_iInter_halfPlane] at hy
    exact Set.mem_ofPred_eq.mp (Set.mem_iInter.mp hy t)
  obtain ⟨ja, hja⟩ := (h.mem_extremePoints_clippedPowerCell_iff a).mp
    (mem_extremePoints_of_areaForm_ne_zero hxa hpos.ne' (hle t₁ ht₁) (hle t₂ ht₂))
  have hne := cellHalfPlaneIdx_pred_ne_self h a ja
  refine ⟨ja, ⟨hja, fun j' hj' ↦ h.injective_cellPolygon a (hj'.trans hja.symm)⟩, ?_⟩
  rcases hact (hja ▸ inner_cellHalfPlaneIdx_pred_eq h a ja) with h1 | h1 <;>
    rcases hact (hja ▸ h.inner_cellHalfPlaneIdx_self a ja) with h2 | h2
  · exact False.elim (hne (h1.trans h2.symm))
  · exact ⟨h1, h2⟩
  · exfalso
    have hp := areaForm_cellHalfPlaneIdx_pred_self_pos h a ja
    rw [h1, h2, stdPlaneOrientation.areaForm_swap] at hp; linarith
  · exact False.elim (hne (h1.trans h2.symm))

private lemma outwardEdgeNormal_eq_wall (h : IsUnitSquareDiskPacking z r) {i : Fin n}
    {e : Fin (h.cellSideCount i)} {w : Fin 4}
    (hw : h.cellHalfPlaneIdx i e = Fin.natAdd (n - 1) w) :
    outwardEdgeNormal (h.cellPolygon i) e = unitSquareWallNormal w := by
  rw [h.outwardEdgeNormal_cellPolygon, hw, clippedPowerCellNormal_natAdd,
    norm_unitSquareWallNormal, inv_one, one_smul]

private lemma outwardEdgeNormal_eq_radical (h : IsUnitSquareDiskPacking z r) {a b : Fin n}
    {e : Fin (h.cellSideCount a)} {k : Fin (n - 1)}
    (hk : h.cellHalfPlaneIdx a e = Fin.castAdd 4 k) (hkab : otherDiskIndex a k = b) :
    outwardEdgeNormal (h.cellPolygon a) e = ‖z b - z a‖⁻¹ • (z b - z a) := by
  rw [h.outwardEdgeNormal_cellPolygon, hk, clippedPowerCellNormal_castAdd, hkab,
    norm_smul, Real.norm_of_nonneg zero_le_two, mul_inv, smul_smul]; congr 1; ring

/-! ### Square corners, unique cell owners, and corner exterior angles -/

private lemma existsUnique_corner_owner_aux
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (c : Fin 4) :
    ∃! i : Fin n, unitSquareCorner c ∈ clippedPowerCell z r i := by
  have hmem : unitSquareCorner c ∈ ⋃ i : Fin n, clippedPowerCell z r i := by
    rw [iUnion_clippedPowerCell hn z r]; exact unitSquareCorner_mem_unitCoordSquare c
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
  exact ⟨i₀, hi₀, fun i hi ↦ eq_of_ncard_le_one (hg.corner_ncard_le_one c) hi hi₀⟩

/-- Unique cell index `i : Fin n` whose clipped power cell contains `unitSquareCorner c`. -/
noncomputable def IsGenericClippedPowerDiagram.cornerOwner
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (c : Fin 4) : Fin n :=
  (existsUnique_corner_owner_aux hg hn c).choose

/-- `unitSquareCorner c` belongs to `clippedPowerCell z r (hg.cornerOwner hn c)`. -/
theorem IsGenericClippedPowerDiagram.mem_clippedPowerCell_cornerOwner
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (c : Fin 4) :
    unitSquareCorner c ∈ clippedPowerCell z r (hg.cornerOwner hn c) :=
  (existsUnique_corner_owner_aux hg hn c).choose_spec.1

/-- `unitSquareCorner c` belongs to `clippedPowerCell z r i` iff `i = hg.cornerOwner hn c`. -/
theorem IsGenericClippedPowerDiagram.mem_clippedPowerCell_unitSquareCorner_iff
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) {c : Fin 4} {i : Fin n} :
    unitSquareCorner c ∈ clippedPowerCell z r i ↔ i = hg.cornerOwner hn c :=
  ⟨(existsUnique_corner_owner_aux hg hn c).choose_spec.2 i,
    fun h ↦ h ▸ hg.mem_clippedPowerCell_cornerOwner hn c⟩

/-- Every corner owner belongs to `boundaryCells z r`. -/
theorem IsGenericClippedPowerDiagram.cornerOwner_mem_boundaryCells
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (c : Fin 4) :
    hg.cornerOwner hn c ∈ boundaryCells z r := by
  rw [mem_boundaryCells_iff]
  refine ⟨unitSquareCorner c, hg.mem_clippedPowerCell_cornerOwner hn c, ?_⟩
  rw [frontier_unitCoordSquare_eq]; exact Or.inl (Set.mem_iUnion.mpr ⟨c, rfl⟩)

/-- Each corner `c : Fin 4` is realized by a unique vertex `j` of `h.cellPolygon (hg.cornerOwner
hn c)`, with consecutive wall normals and exterior angle `Real.pi / 2`. -/
theorem IsUnitSquareDiskPacking.existsUnique_corner_vertex
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (hn : 1 ≤ n) (c : Fin 4) :
    ∃! j : Fin (h.cellSideCount (hg.cornerOwner hn c)),
      h.cellPolygon (hg.cornerOwner hn c) j = unitSquareCorner c ∧
        outwardEdgeNormal (h.cellPolygon (hg.cornerOwner hn c))
          ((finRotate (h.cellSideCount (hg.cornerOwner hn c))).symm j) =
          unitSquareWallNormal ((finRotate 4).symm c) ∧
        outwardEdgeNormal (h.cellPolygon (hg.cornerOwner hn c)) j = unitSquareWallNormal c ∧
        exteriorAngle (h.cellPolygon (hg.cornerOwner hn c)) j = Real.pi / 2 := by
  set i := hg.cornerOwner hn c
  have hmem := hg.mem_clippedPowerCell_cornerOwner hn c
  obtain ⟨j, ⟨hj, hju⟩, hin, hout⟩ := existsUnique_cellPolygon_of_two_active h hmem
    (by rw [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd,
          inner_unitSquareWallNormal_unitSquareCorner_pred])
    (by rw [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd,
          inner_unitSquareWallNormal_unitSquareCorner_self])
    (by rw [clippedPowerCellNormal_natAdd, clippedPowerCellNormal_natAdd,
          areaForm_unitSquareWallNormal_pred_self]; exact zero_lt_one)
    (fun {t} ht ↦ by
      rcases active_halfPlane_cases hmem ht with ⟨k, _, hk⟩ | ⟨w, rfl, hw⟩
      · exact False.elim (otherDiskIndex_ne i k
          (eq_of_ncard_le_one (hg.corner_ncard_le_one c) hk hmem))
      · by_contra hnot; push Not at hnot
        exact (inner_unitSquareWallNormal_unitSquareCorner_lt
          (fun hwc ↦ hnot.2 (congrArg (Fin.natAdd (n - 1)) hwc))
          (fun hwp ↦ hnot.1 (congrArg (Fin.natAdd (n - 1)) hwp))).ne hw)
  have hn_in := outwardEdgeNormal_eq_wall h hin
  have hn_out := outwardEdgeNormal_eq_wall h hout
  refine ⟨j, ⟨hj, hn_in, hn_out, exteriorAngle_eq_pi_div_two_of_inner_outwardEdgeNormal_eq_zero
    (h.isStrictlyPosConvex_cellPolygon i)
    (by rw [hn_in, hn_out, inner_unitSquareWallNormal_pred_self])⟩, fun j' hj' ↦ hju j' hj'.1⟩

/-- If vertex `j` of `h.cellPolygon i` equals `unitSquareCorner c`, then `i` is the unique corner
owner, with orthogonal wall normals and exterior angle `Real.pi / 2`. -/
theorem IsUnitSquareDiskPacking.corner_vertex_normals_and_angle
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n)
    {i : Fin n} {j : Fin (h.cellSideCount i)} {c : Fin 4}
    (hj : h.cellPolygon i j = unitSquareCorner c) :
    i = hg.cornerOwner hn c ∧
      outwardEdgeNormal (h.cellPolygon i) ((finRotate (h.cellSideCount i)).symm j) =
        unitSquareWallNormal ((finRotate 4).symm c) ∧
      outwardEdgeNormal (h.cellPolygon i) j = unitSquareWallNormal c ∧
      exteriorAngle (h.cellPolygon i) j = Real.pi / 2 := by
  have hi : i = hg.cornerOwner hn c :=
    (hg.mem_clippedPowerCell_unitSquareCorner_iff hn).mp
      (hj ▸ h.cellPolygon_mem_clippedPowerCell i j)
  subst hi
  obtain ⟨jc, ⟨hjc, hin, hout, hang⟩, hju⟩ := h.existsUnique_corner_vertex hg hn c
  obtain rfl : j = jc := h.injective_cellPolygon _ (hj.trans hjc.symm)
  exact ⟨rfl, hin, hout, hang⟩

/-! ### Open-side boundary transitions: finiteness, owners, and supplementary exterior angles -/

/-- Every open-side transition point lies on a unique open side `openSquareSide w`. -/
theorem existsUnique_openSquareSide_of_mem_boundaryTransitionSet
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boundaryTransitionSet z r) :
    ∃! w : Fin 4, x ∈ openSquareSide w := by
  obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp hx
  exact ⟨w, hxw, fun w' hxw' ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (disjoint_openSquareSide hne) hxw' hxw⟩

/-- For a generic clipped power diagram, `boundaryTransitionSet z r` is finite. -/
theorem IsGenericClippedPowerDiagram.finite_boundaryTransitionSet
    (hg : IsGenericClippedPowerDiagram z r) : (boundaryTransitionSet z r).Finite := by
  refine (Set.finite_iUnion fun w : Fin 4 ↦ Set.finite_iUnion fun i : Fin n ↦
    Set.finite_iUnion fun j : Fin n ↦ Set.Subsingleton.finite
      (s := {x | i ≠ j ∧ x ∈ openSquareSide w ∧
        x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j}) fun x hx y hy ↦ ?_).subset ?_
  · refine eq_of_areaForm_ne_zero_of_inner_eq (by
        rw [LinearMap.map_smul₂]
        exact smul_ne_zero two_ne_zero (hg.openSide_transverse w hx.1 x hx.2.1 hx.2.2.1 hx.2.2.2))
      ((clippedPowerCell_inter_subset_radicalHyperplane z r i j ⟨hx.2.2.1, hx.2.2.2⟩).trans
        (clippedPowerCell_inter_subset_radicalHyperplane z r i j ⟨hy.2.2.1, hy.2.2.2⟩).symm)
      ((mem_openSquareSide_iff.mp hx.2.1).1.trans (mem_openSquareSide_iff.mp hy.2.1).1.symm)
  · intro x hx
    obtain ⟨⟨w, hxw⟩, i, j, hij, hxi, hxj⟩ := mem_boundaryTransitionSet_iff.mp hx
    exact Set.mem_iUnion.mpr
      ⟨w, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij, hxw, hxi, hxj⟩⟩⟩

private lemma owners_eq_pair_of_mem_boundaryTransitionSet (hg : IsGenericClippedPowerDiagram z r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boundaryTransitionSet z r) :
    ∃ i j : Fin n, i ≠ j ∧
      0 < stdPlaneOrientation.areaForm (unitSquareWallNormal
        (existsUnique_openSquareSide_of_mem_boundaryTransitionSet hx).choose) (z j - z i) ∧
      {k : Fin n | x ∈ clippedPowerCell z r k} = {i, j} := by
  set w := (existsUnique_openSquareSide_of_mem_boundaryTransitionSet hx).choose
  have hxw := (existsUnique_openSquareSide_of_mem_boundaryTransitionSet hx).choose_spec.1
  obtain ⟨_, i₀, j₀, hij₀, hxi₀, hxj₀⟩ := mem_boundaryTransitionSet_iff.mp hx
  have hpair : {k : Fin n | x ∈ clippedPowerCell z r k} = {i₀, j₀} :=
    (Set.eq_of_subset_of_ncard_le (by rintro k (rfl | rfl) <;> assumption)
      ((hg.openSide_ncard_le_two w x hxw).trans_eq (Set.ncard_pair hij₀).symm)).symm
  have hne0 : stdPlaneOrientation.areaForm (unitSquareWallNormal w) (z j₀ - z i₀) ≠ 0 := by
    rw [stdPlaneOrientation.areaForm_swap]
    exact neg_ne_zero.mpr (hg.openSide_transverse w hij₀ x hxw hxi₀ hxj₀)
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · refine ⟨j₀, i₀, hij₀.symm, ?_, by rw [hpair, Set.pair_comm]⟩
    rw [show z i₀ - z j₀ = -(z j₀ - z i₀) by abel, map_neg]; linarith
  · exact ⟨i₀, j₀, hij₀, hpos, hpair⟩

private lemma active_openSide_wall_or_radical {w : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (hxw : x ∈ openSquareSide w) {a b : Fin n} (hxa : x ∈ clippedPowerCell z r a)
    (howners : {k : Fin n | x ∈ clippedPowerCell z r k} = {a, b})
    {kab : Fin (n - 1)} (hkab : otherDiskIndex a kab = b) {t : Fin ((n - 1) + 4)}
    (ht : ⟪clippedPowerCellNormal z a t, x⟫ = clippedPowerCellRhs z r a t) :
    t = Fin.natAdd (n - 1) w ∨ t = Fin.castAdd 4 kab := by
  rcases active_halfPlane_cases hxa ht with ⟨k, rfl, hk⟩ | ⟨w', rfl, hw'⟩
  · rcases (howners ▸ hk : otherDiskIndex a k ∈ ({a, b} : Set (Fin n))) with h1 | h2
    · exact False.elim (otherDiskIndex_ne a k h1)
    · exact Or.inr (congrArg (Fin.castAdd 4) (injective_otherDiskIndex a (h2.trans hkab.symm)))
  · refine Or.inl (congrArg (Fin.natAdd (n - 1)) (by_contra fun hne ↦ ?_))
    exact ((mem_openSquareSide_iff.mp hxw).2 w' hne).ne hw'

/-- Every open-side transition point belongs to `clippedPowerCell z r i` for exactly two cells. -/
theorem IsGenericClippedPowerDiagram.ncard_owners_of_mem_boundaryTransitionSet
    (hg : IsGenericClippedPowerDiagram z r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boundaryTransitionSet z r) :
    ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard = 2 := by
  obtain ⟨i, j, hij, _, heq⟩ := owners_eq_pair_of_mem_boundaryTransitionSet hg hx
  rw [heq, Set.ncard_pair hij]

/-- Structure of every `x ∈ boundaryTransitionSet z r`: unique side `w`, exact owners `{i, j}`
ordered so `i` transitions from wall `w` to the radical bisector and `j` from the opposite radical
bisector to wall `w`, unique polygon vertices `ji, jj`, exterior-angle sum `Real.pi`, and an
incident exterior angle `≥ Real.pi / 2`. -/
theorem IsUnitSquareDiskPacking.transition_owners_and_angles
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boundaryTransitionSet z r) :
    ∃ (w : Fin 4) (i j : Fin n) (ji : Fin (h.cellSideCount i)) (jj : Fin (h.cellSideCount j)),
      (x ∈ openSquareSide w ∧ ∀ w' : Fin 4, x ∈ openSquareSide w' → w' = w) ∧
      i ≠ j ∧ {k : Fin n | x ∈ clippedPowerCell z r k} = {i, j} ∧
      (h.cellPolygon i ji = x ∧ ∀ j', h.cellPolygon i j' = x → j' = ji) ∧
      (h.cellPolygon j jj = x ∧ ∀ j', h.cellPolygon j j' = x → j' = jj) ∧
      outwardEdgeNormal (h.cellPolygon i) ((finRotate (h.cellSideCount i)).symm ji) =
        unitSquareWallNormal w ∧
      outwardEdgeNormal (h.cellPolygon i) ji = ‖z j - z i‖⁻¹ • (z j - z i) ∧
      outwardEdgeNormal (h.cellPolygon j) ((finRotate (h.cellSideCount j)).symm jj) =
        -(‖z j - z i‖⁻¹ • (z j - z i)) ∧
      outwardEdgeNormal (h.cellPolygon j) jj = unitSquareWallNormal w ∧
      exteriorAngle (h.cellPolygon i) ji + exteriorAngle (h.cellPolygon j) jj = Real.pi ∧
      (Real.pi / 2 ≤ exteriorAngle (h.cellPolygon i) ji ∨
        Real.pi / 2 ≤ exteriorAngle (h.cellPolygon j) jj) := by
  set w := (existsUnique_openSquareSide_of_mem_boundaryTransitionSet hx).choose
  have hw_spec := (existsUnique_openSquareSide_of_mem_boundaryTransitionSet hx).choose_spec
  obtain ⟨i, j, hij, harea_pos, howners⟩ := owners_eq_pair_of_mem_boundaryTransitionSet hg hx
  have hxi : x ∈ clippedPowerCell z r i := by
    have : i ∈ ({i, j} : Set (Fin n)) := Set.mem_insert i {j}; rwa [← howners] at this
  have hxj : x ∈ clippedPowerCell z r j := by
    have : j ∈ ({i, j} : Set (Fin n)) := Set.mem_insert_of_mem i rfl; rwa [← howners] at this
  obtain ⟨kij, hkij⟩ := exists_otherDiskIndex_eq hij.symm
  obtain ⟨kji, hkji⟩ := exists_otherDiskIndex_eq hij
  have hw_eq := (mem_openSquareSide_iff.mp hw_spec.1).1
  obtain ⟨ji, hji_u, hi_in, hi_out⟩ := existsUnique_cellPolygon_of_two_active h hxi
    (by rwa [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd])
    ((mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hxi kij).mp (hkij.symm ▸ hxj))
    (by rw [clippedPowerCellNormal_natAdd, clippedPowerCellNormal_castAdd, hkij, map_smul,
          smul_eq_mul]; linarith)
    (active_openSide_wall_or_radical hw_spec.1 hxi howners hkij)
  obtain ⟨jj, hjj_u, hj_in, hj_out⟩ := existsUnique_cellPolygon_of_two_active h hxj
    ((mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hxj kji).mp (hkji.symm ▸ hxi))
    (by rwa [clippedPowerCellNormal_natAdd, clippedPowerCellRhs_natAdd])
    (by rw [clippedPowerCellNormal_castAdd, hkji, clippedPowerCellNormal_natAdd,
          show z i - z j = -(z j - z i) by abel, smul_neg, LinearMap.map_neg₂,
          LinearMap.map_smul₂, smul_eq_mul, stdPlaneOrientation.areaForm_swap]; linarith)
    (fun ht ↦ Or.symm (active_openSide_wall_or_radical hw_spec.1 hxj
      (by rw [howners, Set.pair_comm]) hkji ht))
  have hni_in := outwardEdgeNormal_eq_wall h hi_in
  have hni_out := outwardEdgeNormal_eq_radical h hi_out hkij
  have hnj_in : outwardEdgeNormal (h.cellPolygon j)
      ((finRotate (h.cellSideCount j)).symm jj) = -(‖z j - z i‖⁻¹ • (z j - z i)) := by
    rw [outwardEdgeNormal_eq_radical h hj_in hkji,
      show z i - z j = -(z j - z i) by abel, norm_neg, smul_neg]
  have hnj_out := outwardEdgeNormal_eq_wall h hj_out
  have hsum := exteriorAngle_add_eq_pi_of_outwardEdgeNormal (h.isStrictlyPosConvex_cellPolygon i)
    (h.isStrictlyPosConvex_cellPolygon j) hni_in hni_out hnj_in hnj_out
  exact ⟨w, i, j, ji, jj, hw_spec, hij, howners, hji_u, hjj_u, hni_in, hni_out, hnj_in, hnj_out,
    hsum, by by_contra hn; push Not at hn; linarith⟩

/-! ### Interior three-cell power vertices and exhaustive vertex classification -/

/-- For a generic clipped power diagram, `interiorPowerVertexSet z r` is finite. -/
theorem IsGenericClippedPowerDiagram.finite_interiorPowerVertexSet
    (hg : IsGenericClippedPowerDiagram z r) : (interiorPowerVertexSet z r).Finite := by
  refine (Set.finite_iUnion fun i : Fin n ↦ Set.finite_iUnion fun j : Fin n ↦
    Set.finite_iUnion fun k : Fin n ↦ Set.Subsingleton.finite
      (s := {x | i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ interior unitCoordSquare ∧
        x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j ∧ x ∈ clippedPowerCell z r k})
      fun x hx y hy ↦ ?_).subset ?_
  · obtain ⟨hij, hik, hjk, hx_int, hxi, hxj, hxk⟩ := hx
    obtain ⟨_, _, _, _, hyi, hyj, hyk⟩ := hy
    refine eq_of_areaForm_ne_zero_of_inner_eq (by
        rw [LinearMap.map_smul₂, map_smul]; exact smul_ne_zero two_ne_zero
          (smul_ne_zero two_ne_zero (hg.interior_noncollinear hij hik hjk x hx_int hxi hxj hxk)))
      ((clippedPowerCell_inter_subset_radicalHyperplane z r i j ⟨hxi, hxj⟩).trans
        (clippedPowerCell_inter_subset_radicalHyperplane z r i j ⟨hyi, hyj⟩).symm)
      ((clippedPowerCell_inter_subset_radicalHyperplane z r i k ⟨hxi, hxk⟩).trans
        (clippedPowerCell_inter_subset_radicalHyperplane z r i k ⟨hyi, hyk⟩).symm)
  · intro x hx
    obtain ⟨hx_int, i, j, k, hij, hik, hjk, hxi, hxj, hxk⟩ := mem_interiorPowerVertexSet_iff.mp hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
      ⟨k, hij, hik, hjk, hx_int, hxi, hxj, hxk⟩⟩⟩

/-- Every interior power vertex belongs to `clippedPowerCell z r i` for exactly three cells. -/
theorem IsGenericClippedPowerDiagram.ncard_owners_of_mem_interiorPowerVertexSet
    (hg : IsGenericClippedPowerDiagram z r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interiorPowerVertexSet z r) :
    ({i : Fin n | x ∈ clippedPowerCell z r i}).ncard = 3 := by
  obtain ⟨hx_int, i, j, k, hij, hik, hjk, hxi, hxj, hxk⟩ := mem_interiorPowerVertexSet_iff.mp hx
  have h3 : ({i, j, k} : Set (Fin n)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hij, hik]), Set.ncard_pair hjk]
  exact le_antisymm (hg.interior_ncard_le_three x hx_int)
    (h3 ▸ Set.ncard_le_ncard (by rintro m (rfl | rfl | rfl) <;> assumption) (Set.toFinite _))

private lemma interior_single_cell_vertex (h : IsUnitSquareDiskPacking z r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_int : x ∈ interior unitCoordSquare)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hxa : x ∈ clippedPowerCell z r a) (hxb : x ∈ clippedPowerCell z r b)
    (hxc : x ∈ clippedPowerCell z r c)
    (howners : {m : Fin n | x ∈ clippedPowerCell z r m} = {a, b, c})
    (harea_pos : 0 < stdPlaneOrientation.areaForm (z b - z a) (z c - z a)) :
    ∃ ja : Fin (h.cellSideCount a),
      (h.cellPolygon a ja = x ∧ ∀ j', h.cellPolygon a j' = x → j' = ja) ∧
      exteriorAngle (h.cellPolygon a) ja = ∠ (z b) (z a) (z c) := by
  obtain ⟨kab, hkab⟩ := exists_otherDiskIndex_eq hab.symm
  obtain ⟨kac, hkac⟩ := exists_otherDiskIndex_eq hac.symm
  obtain ⟨ja, hja_u, hin, hout⟩ := existsUnique_cellPolygon_of_two_active h hxa
    ((mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hxa kab).mp (hkab.symm ▸ hxb))
    ((mem_clippedPowerCell_otherDiskIndex_iff_inner_eq hxa kac).mp (hkac.symm ▸ hxc))
    (by rw [clippedPowerCellNormal_castAdd, clippedPowerCellNormal_castAdd, hkab, hkac,
          LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]; linarith)
    (fun {t} ht ↦ by
      rcases active_halfPlane_cases hxa ht with ⟨k, rfl, hk⟩ | ⟨w, _, hw⟩
      · rcases (howners ▸ hk : otherDiskIndex a k ∈ ({a, b, c} : Set (Fin n))) with h1 | h2 | h3
        · exact False.elim (otherDiskIndex_ne a k h1)
        · exact Or.inl (congrArg (Fin.castAdd 4) (injective_otherDiskIndex a (h2.trans hkab.symm)))
        · exact Or.inr (congrArg (Fin.castAdd 4) (injective_otherDiskIndex a (h3.trans hkac.symm)))
      · exact False.elim ((mem_interior_unitCoordSquare_iff_wall_lt.mp hx_int w).ne hw))
  have hp1 := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (h.center_ne_of_ne hab.symm)))
  have hp2 := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (h.center_ne_of_ne hac.symm)))
  refine ⟨ja, hja_u, ?_⟩
  rw [exteriorAngle_eq_angle_outwardEdgeNormal (h.isStrictlyPosConvex_cellPolygon a) ja,
    outwardEdgeNormal_eq_radical h hin hkab, outwardEdgeNormal_eq_radical h hout hkac,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hp1,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hp2]; rfl

private lemma owners_eq_triple_oriented (hg : IsGenericClippedPowerDiagram z r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interiorPowerVertexSet z r) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      x ∈ clippedPowerCell z r i ∧ x ∈ clippedPowerCell z r j ∧ x ∈ clippedPowerCell z r k ∧
      {m : Fin n | x ∈ clippedPowerCell z r m} = {i, j, k} ∧
      0 < stdPlaneOrientation.areaForm (z j - z i) (z k - z i) := by
  obtain ⟨hx_int, i, j, k, hij, hik, hjk, hxi, hxj, hxk⟩ := mem_interiorPowerVertexSet_iff.mp hx
  have htriple : {m : Fin n | x ∈ clippedPowerCell z r m} = {i, j, k} := by
    refine (Set.eq_of_subset_of_ncard_le (by rintro m (rfl | rfl | rfl) <;> assumption) ?_).symm
    rw [Set.ncard_insert_of_notMem (by simp [hij, hik]), Set.ncard_pair hjk]
    exact hg.interior_ncard_le_three x hx_int
  rcases lt_or_gt_of_ne (hg.interior_noncollinear hij hik hjk x hx_int hxi hxj hxk) with hn | hp
  · refine ⟨i, k, j, hik, hij, hjk.symm, hxi, hxk, hxj, ?_, ?_⟩
    · rw [htriple]; ext m; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [stdPlaneOrientation.areaForm_swap]; linarith
  · exact ⟨i, j, k, hij, hik, hjk, hxi, hxj, hxk, htriple, hp⟩

/-- Every interior power vertex belongs to `clippedPowerCell z r i` for exactly three cells, with
unique realizing polygon vertices whose exterior angles equal the generator-triangle angles and sum
to `Real.pi`. -/
theorem IsUnitSquareDiskPacking.interior_owners_and_angles
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interiorPowerVertexSet z r) :
    ∃ (i j k : Fin n) (ji : Fin (h.cellSideCount i))
      (jj : Fin (h.cellSideCount j)) (jk : Fin (h.cellSideCount k)),
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ {m : Fin n | x ∈ clippedPowerCell z r m} = {i, j, k} ∧
      (h.cellPolygon i ji = x ∧ ∀ j', h.cellPolygon i j' = x → j' = ji) ∧
      (h.cellPolygon j jj = x ∧ ∀ j', h.cellPolygon j j' = x → j' = jj) ∧
      (h.cellPolygon k jk = x ∧ ∀ j', h.cellPolygon k j' = x → j' = jk) ∧
      exteriorAngle (h.cellPolygon i) ji = ∠ (z j) (z i) (z k) ∧
      exteriorAngle (h.cellPolygon j) jj = ∠ (z k) (z j) (z i) ∧
      exteriorAngle (h.cellPolygon k) jk = ∠ (z i) (z k) (z j) ∧
      exteriorAngle (h.cellPolygon i) ji + exteriorAngle (h.cellPolygon j) jj +
        exteriorAngle (h.cellPolygon k) jk = Real.pi := by
  have hx_int := (mem_interiorPowerVertexSet_iff.mp hx).1
  obtain ⟨i, j, k, hij, hik, hjk, hxi, hxj, hxk, hown, hpos_i⟩ := owners_eq_triple_oriented hg hx
  have hcyc : ∀ a b c : EuclideanSpace ℝ (Fin 2), 0 < stdPlaneOrientation.areaForm (b - a) (c - a) →
      0 < stdPlaneOrientation.areaForm (c - b) (a - b) := fun a b c hp ↦ by
    rw [stdPlaneOrientation_areaForm_apply] at hp ⊢; simp only [PiLp.sub_apply] at hp ⊢; linarith
  have hrot3 : ∀ a b c : Fin n, ({a, b, c} : Set (Fin n)) = {b, c, a} := fun a b c ↦ by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨ji, hji_u, hang_i⟩ := interior_single_cell_vertex h hx_int hij hik hxi hxj hxk hown hpos_i
  obtain ⟨jj, hjj_u, hang_j⟩ := interior_single_cell_vertex h hx_int hjk hij.symm hxj hxk hxi
    (hown.trans (hrot3 i j k)) (hcyc _ _ _ hpos_i)
  obtain ⟨jk, hjk_u, hang_k⟩ := interior_single_cell_vertex h hx_int hik.symm hjk.symm hxk hxi hxj
    ((hown.trans (hrot3 i j k)).trans (hrot3 j k i)) (hcyc _ _ _ (hcyc _ _ _ hpos_i))
  have htri_sum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (z k) (h.center_ne_of_ne hij)
  exact ⟨i, j, k, ji, jj, jk, hij, hik, hjk, hown, hji_u, hjj_u, hjk_u,
    hang_i, hang_j, hang_k, by linarith⟩

/-- **Exhaustive vertex classification**: every vertex of `h.cellPolygon i` is a square corner, an
open-side transition in `boundaryTransitionSet z r`, or an interior vertex in
`interiorPowerVertexSet z r`. -/
theorem IsUnitSquareDiskPacking.cellPolygon_mem_strata
    (h : IsUnitSquareDiskPacking z r) (i : Fin n) (j : Fin (h.cellSideCount i)) :
    (∃ c : Fin 4, h.cellPolygon i j = unitSquareCorner c) ∨
      h.cellPolygon i j ∈ boundaryTransitionSet z r ∨
      h.cellPolygon i j ∈ interiorPowerVertexSet z r := by
  have hv_mem := h.cellPolygon_mem_clippedPowerCell i j
  have ht_ne := cellHalfPlaneIdx_pred_ne_self h i j
  have hc₁ := active_halfPlane_cases hv_mem (inner_cellHalfPlaneIdx_pred_eq h i j)
  have hc₂ := active_halfPlane_cases hv_mem (h.inner_cellHalfPlaneIdx_self i j)
  rcases mem_unitCoordSquare_trichotomy (clippedPowerCell_subset_unitCoordSquare z r i hv_mem) with
    hv_int | ⟨w, hvw⟩ | ⟨c, hvc⟩
  · right; right
    rcases hc₁ with ⟨k₁, hk₁, hm₁⟩ | ⟨w₁, _, hw₁⟩
    · rcases hc₂ with ⟨k₂, hk₂, hm₂⟩ | ⟨w₂, _, hw₂⟩
      · exact mem_interiorPowerVertexSet_iff.mpr ⟨hv_int, i, otherDiskIndex i k₁,
          otherDiskIndex i k₂, (otherDiskIndex_ne i k₁).symm, (otherDiskIndex_ne i k₂).symm,
          (injective_otherDiskIndex i).ne (fun e ↦ ht_ne (by rw [hk₁, hk₂, e])), hv_mem, hm₁, hm₂⟩
      · exact False.elim ((mem_interior_unitCoordSquare_iff_wall_lt.mp hv_int w₂).ne hw₂)
    · exact False.elim ((mem_interior_unitCoordSquare_iff_wall_lt.mp hv_int w₁).ne hw₁)
  · right; left
    rcases hc₁ with ⟨k, _, hm⟩ | ⟨w₁, hw₁, he₁⟩
    · exact mem_boundaryTransitionSet_iff.mpr ⟨⟨w, hvw⟩, i, _, (otherDiskIndex_ne i k).symm,
        hv_mem, hm⟩
    · rcases hc₂ with ⟨k, _, hm⟩ | ⟨w₂, hw₂, he₂⟩
      · exact mem_boundaryTransitionSet_iff.mpr ⟨⟨w, hvw⟩, i, _, (otherDiskIndex_ne i k).symm,
          hv_mem, hm⟩
      · have h1 : w₁ = w := by_contra fun hne ↦ ((mem_openSquareSide_iff.mp hvw).2 w₁ hne).ne he₁
        have h2 : w₂ = w := by_contra fun hne ↦ ((mem_openSquareSide_iff.mp hvw).2 w₂ hne).ne he₂
        exact False.elim (ht_ne (by rw [hw₁, hw₂, h1, h2]))
  · exact Or.inl ⟨c, hvc⟩

/-! ### Vertex-fiber double counting and the Euler side budget (`\label{lem:euler-budget}`) -/

private noncomputable def vertexFiber (h : IsUnitSquareDiskPacking z r)
    (x : EuclideanSpace ℝ (Fin 2)) : Finset (Σ i : Fin n, Fin (h.cellSideCount i)) :=
  by classical exact Finset.univ.filter fun q ↦ h.cellPolygon q.1 q.2 = x

private lemma mem_vertexFiber_iff (h : IsUnitSquareDiskPacking z r)
    {x : EuclideanSpace ℝ (Fin 2)} {q : Σ i : Fin n, Fin (h.cellSideCount i)} :
    q ∈ vertexFiber h x ↔ h.cellPolygon q.1 q.2 = x := by
  classical simp [vertexFiber]

private lemma sigma_vertex_eq {h : IsUnitSquareDiskPacking z r} {i m : Fin n}
    {ji : Fin (h.cellSideCount i)} {jm : Fin (h.cellSideCount m)} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ∀ j', h.cellPolygon i j' = x → j' = ji) (hm : m = i) (hjm : h.cellPolygon m jm = x) :
    (⟨m, jm⟩ : Σ k, Fin (h.cellSideCount k)) = ⟨i, ji⟩ := by
  subst hm; exact Sigma.ext rfl (heq_of_eq (hu jm hjm))

private lemma vertexFiber_corner (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) (c : Fin 4) :
    (vertexFiber h (unitSquareCorner c)).card = 1 ∧
      ∑ q ∈ vertexFiber h (unitSquareCorner c), exteriorAngle (h.cellPolygon q.1) q.2 =
        Real.pi / 2 := by
  obtain ⟨jc, ⟨hjc, _, _, hang⟩, hju⟩ := h.existsUnique_corner_vertex hg hn c
  have heq : vertexFiber h (unitSquareCorner c) = {⟨hg.cornerOwner hn c, jc⟩} := by
    ext ⟨i, j⟩; rw [mem_vertexFiber_iff, Finset.mem_singleton]
    refine ⟨fun hq ↦ sigma_vertex_eq (fun _ h' ↦ h.injective_cellPolygon _ (h'.trans hjc.symm))
      (h.corner_vertex_normals_and_angle hg hn hq).1 hq, fun e ↦ by cases e; exact hjc⟩
  rw [heq, Finset.card_singleton, Finset.sum_singleton]; exact ⟨rfl, hang⟩

private lemma vertexFiber_transition (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boundaryTransitionSet z r) :
    (vertexFiber h x).card = 2 ∧
      ∑ q ∈ vertexFiber h x, exteriorAngle (h.cellPolygon q.1) q.2 = Real.pi := by
  classical
  obtain ⟨_, i, j, ji, jj, _, hij, hown, ⟨hji, hji_u⟩, ⟨hjj, hjj_u⟩, _, _, _, _, hsum, _⟩ :=
    h.transition_owners_and_angles hg hx
  have hne : (⟨i, ji⟩ : Σ m, Fin (h.cellSideCount m)) ≠ ⟨j, jj⟩ := ne_of_apply_ne Sigma.fst hij
  have heq : vertexFiber h x = {⟨i, ji⟩, ⟨j, jj⟩} := by
    ext q; rw [mem_vertexFiber_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hqx ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    rcases (hown ▸ (hqx ▸ h.cellPolygon_mem_clippedPowerCell q.1 q.2) : q.1 ∈ ({i, j} : Set _)) with
      hm | hm
    · exact Or.inl (sigma_vertex_eq hji_u hm hqx)
    · exact Or.inr (sigma_vertex_eq hjj_u hm hqx)
  rw [heq, Finset.card_pair hne, Finset.sum_pair hne]; exact ⟨rfl, hsum⟩

private lemma vertexFiber_interior (h : IsUnitSquareDiskPacking z r)
    (hg : IsGenericClippedPowerDiagram z r) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interiorPowerVertexSet z r) :
    (vertexFiber h x).card = 3 ∧
      ∑ q ∈ vertexFiber h x, exteriorAngle (h.cellPolygon q.1) q.2 = Real.pi := by
  classical
  obtain ⟨i, j, k, ji, jj, jk, hij, hik, hjk, hown, ⟨hji, hji_u⟩, ⟨hjj, hjj_u⟩,
    ⟨hjk_eq, hjk_u⟩, _, _, _, hsum⟩ := h.interior_owners_and_angles hg hx
  have h12 : (⟨i, ji⟩ : Σ m, Fin (h.cellSideCount m)) ≠ ⟨j, jj⟩ := ne_of_apply_ne Sigma.fst hij
  have h13 : (⟨i, ji⟩ : Σ m, Fin (h.cellSideCount m)) ≠ ⟨k, jk⟩ := ne_of_apply_ne Sigma.fst hik
  have h23 : (⟨j, jj⟩ : Σ m, Fin (h.cellSideCount m)) ≠ ⟨k, jk⟩ := ne_of_apply_ne Sigma.fst hjk
  have heq : vertexFiber h x = {⟨i, ji⟩, ⟨j, jj⟩, ⟨k, jk⟩} := by
    ext q; rw [mem_vertexFiber_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hqx ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
    rcases (hown ▸ (hqx ▸ h.cellPolygon_mem_clippedPowerCell q.1 q.2) :
        q.1 ∈ ({i, j, k} : Set _)) with hm | hm | hm
    · exact Or.inl (sigma_vertex_eq hji_u hm hqx)
    · exact Or.inr (Or.inl (sigma_vertex_eq hjj_u hm hqx))
    · exact Or.inr (Or.inr (sigma_vertex_eq hjk_u hm hqx))
  rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc]
  exact ⟨rfl, hsum⟩

private lemma sum_sigma_eq_strata_nsmul {M : Type*} [AddCommMonoid M]
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r)
    (g : (Σ i : Fin n, Fin (h.cellSideCount i)) → M) (vC vT vI : M)
    (hC : ∀ c : Fin 4, ∑ q ∈ vertexFiber h (unitSquareCorner c), g q = vC)
    (hT : ∀ x ∈ boundaryTransitionSet z r, ∑ q ∈ vertexFiber h x, g q = vT)
    (hI : ∀ x ∈ interiorPowerVertexSet z r, ∑ q ∈ vertexFiber h x, g q = vI) :
    ∑ q : Σ i : Fin n, Fin (h.cellSideCount i), g q =
      4 • vC + transitionCount z r • vT + interiorVertexCount z r • vI := by
  classical
  set C := Finset.univ.image unitSquareCorner
  set T := hg.finite_boundaryTransitionSet.toFinset
  set I := hg.finite_interiorPowerVertexSet.toFinset
  have hCT : Disjoint C T := Finset.disjoint_left.mpr fun x hxC hxT ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxC
    obtain ⟨⟨w, hcw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp
      (hg.finite_boundaryTransitionSet.mem_toFinset.mp hxT)
    exact unitSquareCorner_notMem_openSquareSide c w hcw
  have hCI : Disjoint C I := Finset.disjoint_left.mpr fun x hxC hxI ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxC
    exact (mem_interior_unitCoordSquare_iff_wall_lt.mp (mem_interiorPowerVertexSet_iff.mp
      (hg.finite_interiorPowerVertexSet.mem_toFinset.mp hxI)).1 c).ne
      (inner_unitSquareWallNormal_unitSquareCorner_self c)
  have hTI : Disjoint T I := Finset.disjoint_left.mpr fun x hxT hxI ↦ by
    obtain ⟨⟨w, hxw⟩, _⟩ := mem_boundaryTransitionSet_iff.mp
      (hg.finite_boundaryTransitionSet.mem_toFinset.mp hxT)
    exact (mem_interior_unitCoordSquare_iff_wall_lt.mp (mem_interiorPowerVertexSet_iff.mp
      (hg.finite_interiorPowerVertexSet.mem_toFinset.mp hxI)).1 w).ne
      (mem_openSquareSide_iff.mp hxw).1
  have hpdisj : (((C ∪ T) ∪ I : Finset _) : Set _).PairwiseDisjoint (vertexFiber h) :=
    fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun q hqx hqy ↦
      hxy ((mem_vertexFiber_iff h |>.mp hqx).symm.trans (mem_vertexFiber_iff h |>.mp hqy))
  have huniv : (Finset.univ : Finset (Σ i : Fin n, Fin (h.cellSideCount i))) =
      ((C ∪ T) ∪ I).biUnion (vertexFiber h) := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_union, mem_vertexFiber_iff, true_iff]
    refine ⟨h.cellPolygon q.1 q.2, ?_, rfl⟩
    rcases h.cellPolygon_mem_strata q.1 q.2 with ⟨c, hc⟩ | hmT | hmI
    · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩))
    · exact Or.inl (Or.inr (hg.finite_boundaryTransitionSet.mem_toFinset.mpr hmT))
    · exact Or.inr (hg.finite_interiorPowerVertexSet.mem_toFinset.mpr hmI)
  rw [show ∑ q, g q = ∑ q ∈ Finset.univ, g q from rfl, huniv, Finset.sum_biUnion hpdisj,
    Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hCI, hTI⟩), Finset.sum_union hCT,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_unitSquareCorner h),
    Finset.sum_congr rfl fun c _ ↦ hC c,
    Finset.sum_congr rfl fun x hx ↦ hT x (hg.finite_boundaryTransitionSet.mem_toFinset.mp hx),
    Finset.sum_congr rfl fun x hx ↦ hI x (hg.finite_interiorPowerVertexSet.mem_toFinset.mp hx),
    Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Set.ncard_eq_toFinset_card _ hg.finite_boundaryTransitionSet, ← transitionCount_def,
    ← Set.ncard_eq_toFinset_card _ hg.finite_interiorPowerVertexSet, ← interiorVertexCount_def]

/-- **Vertex-cell incidence identity**: $M = 3 I + 2 T + 4$ for $n \ge 1$. -/
theorem IsUnitSquareDiskPacking.totalSideCount_eq_three_mul_interior_add_two_mul_transition
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    h.totalSideCount = 3 * interiorVertexCount z r + 2 * transitionCount z r + 4 := by
  have hsum := sum_sigma_eq_strata_nsmul h hg (fun _ ↦ (1 : ℕ)) 1 2 3
    (fun c ↦ by simpa using (vertexFiber_corner h hg hn c).1)
    (fun x hx ↦ by simpa using (vertexFiber_transition h hg hx).1)
    (fun x hx ↦ by simpa using (vertexFiber_interior h hg hx).1)
  rw [Fintype.sum_sigma] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← h.totalSideCount_def] at hsum
  omega

/-- **Gauss--Bonnet / Euler vertex balance**: $I + T + 2 = 2 n$ for $n \ge 1$. -/
theorem IsUnitSquareDiskPacking.interiorVertexCount_add_transitionCount_eq
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    interiorVertexCount z r + transitionCount z r + 2 = 2 * n := by
  have hsum := sum_sigma_eq_strata_nsmul h hg (fun q ↦ exteriorAngle (h.cellPolygon q.1) q.2)
    (Real.pi / 2) Real.pi Real.pi
    (fun c ↦ (vertexFiber_corner h hg hn c).2)
    (fun x hx ↦ (vertexFiber_transition h hg hx).2)
    (fun x hx ↦ (vertexFiber_interior h hg hx).2)
  rw [Fintype.sum_sigma] at hsum
  simp_rw [show ∀ i : Fin n, ∑ j, exteriorAngle (h.cellPolygon i) j = 2 * Real.pi from
      fun i ↦ sum_exteriorAngle (h.isStrictlyPosConvex_cellPolygon i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hreal : ((interiorVertexCount z r + transitionCount z r + 2 : ℕ) : ℝ) * Real.pi =
      ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; linarith
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hreal

/-- **Planar Euler, degree-sum, and boundary-edge identities (`sections/proof.tex` lines
153--167)**: with $E = 3 n + 1$, $E = I + T + n + 3$, $2 E = 3 I + 3 T + 8$, and
$M + (T + 4) = 2 E$. -/
theorem IsUnitSquareDiskPacking.euler_edge_budget_identities
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    3 * n + 1 = interiorVertexCount z r + transitionCount z r + n + 3 ∧
      2 * (3 * n + 1) = 3 * interiorVertexCount z r + 3 * transitionCount z r + 8 ∧
      h.totalSideCount + (transitionCount z r + 4) = 2 * (3 * n + 1) := by
  have h1 := h.totalSideCount_eq_three_mul_interior_add_two_mul_transition hg hn
  have h2 := h.interiorVertexCount_add_transitionCount_eq hg hn
  omega

/-- **Euler side budget (additive form)**: $M + T = 6 n - 2$ for $n \ge 1$. -/
theorem IsUnitSquareDiskPacking.totalSideCount_add_transitionCount_eq
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    h.totalSideCount + transitionCount z r = 6 * n - 2 := by
  have h1 := h.totalSideCount_eq_three_mul_interior_add_two_mul_transition hg hn
  have h2 := h.interiorVertexCount_add_transitionCount_eq hg hn
  omega

/-- **Euler side budget (`\label{lem:euler-budget}`, `\eqref{eq:euler-budget}`)**:
for a generic clipped power diagram of $n \ge 1$ disks in $[0, 1]^2$, $M = 6 n - 2 - T$. -/
theorem IsUnitSquareDiskPacking.totalSideCount_eq_euler
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    h.totalSideCount = 6 * n - 2 - transitionCount z r := by
  have h1 := h.totalSideCount_add_transitionCount_eq hg hn
  omega

/-- Upper bound $T \le 2 n - 2$ on the number of open-side transitions for $n \ge 1$. -/
theorem IsUnitSquareDiskPacking.transitionCount_le_two_mul_sub_two
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) (hn : 1 ≤ n) :
    transitionCount z r ≤ 2 * n - 2 := by
  have h1 := h.interiorVertexCount_add_transitionCount_eq hg hn
  omega

end GenericN

/-- For $n = 26$, $M + T = 154$ (`\label{lem:euler-budget}`). -/
theorem IsUnitSquareDiskPacking.totalSideCount_twentySix_add_transitionCount_eq
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) :
    h.totalSideCount + transitionCount z r = 154 :=
  h.totalSideCount_add_transitionCount_eq hg (by norm_num)

/-- **Euler side budget for $n = 26$ (`\label{lem:euler-budget}`)**: $M = 154 - T$. -/
theorem IsUnitSquareDiskPacking.totalSideCount_twentySix_eq
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) :
    h.totalSideCount = 154 - transitionCount z r :=
  h.totalSideCount_eq_euler hg (by norm_num)

/-- For $n = 26$, the number of open-side transitions satisfies $T \le 76$ (in fact $T \le 50$). -/
theorem IsUnitSquareDiskPacking.transitionCount_twentySix_le
    {z : Fin 26 → EuclideanSpace ℝ (Fin 2)} {r : Fin 26 → ℝ}
    (h : IsUnitSquareDiskPacking z r) (hg : IsGenericClippedPowerDiagram z r) :
    transitionCount z r ≤ 76 := by
  have hle : transitionCount z r ≤ 50 := h.transitionCount_le_two_mul_sub_two hg (by norm_num)
  omega

end Papers.arxiv_2610_13962
