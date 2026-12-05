module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08757.ArealFunctions
public import Papers.arxiv_2603_08757.CoordinateSystems
public import Papers.arxiv_2603_08757.RegionIdentification
public import PaperLib.Geometry.Polygon.Convex.FanDissection

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Chordal Decompositions, Region Codes, and Chordal Polygon Coordinates

Formalization of internal boundary pairs, geometric realization of oriented triangular regions,
recursive subpolygon convexity, areal sign tables, hull decomposition into triangular regions,
injective binary chordal region codes, the recursive region-patching operator $\bigodot$, and
chordal coordinate systems of convex polygons from Sections 4.1.2, 4.1.4, 4.2.2, 4.2.4, and 4.3 of
Romanowska, Smith, and Zamojska-Dzienio (`arXiv:2603.08757v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_08757.IsInternalBoundaryPair`,
  `Papers.arxiv_2603_08757.signedArea3_pos_of_lt`,
  `Papers.arxiv_2603_08757.OrientedRegion.triVerts`,
  `Papers.arxiv_2603_08757.OrientedRegion.hull`,
  `Papers.arxiv_2603_08757.OrientedRegion.subHull`,
  `Papers.arxiv_2603_08757.vertex_mem_region_hull_iff`.
* `Papers.arxiv_2603_08757.leftSubPolygon`, `Papers.arxiv_2603_08757.rightSubPolygon`,
  `Papers.arxiv_2603_08757.isStrictlyPosConvex_leftSubPolygon`,
  `Papers.arxiv_2603_08757.isStrictlyPosConvex_rightSubPolygon`,
  `Papers.arxiv_2603_08757.ChordalDecomposition.hull_eq_biUnion_regions`.
* `Papers.arxiv_2603_08757.exists_separating_chord_of_ne`,
  `Papers.arxiv_2603_08757.regionChordBit`, `Papers.arxiv_2603_08757.regionChordCode`,
  `Papers.arxiv_2603_08757.regionChordCode_injective`.
* `Papers.arxiv_2603_08757.regionCoordReal`, `Papers.arxiv_2603_08757.ketRegion`,
  `Papers.arxiv_2603_08757.regionCoordReal_eq_of_mem_inter`,
  `Papers.arxiv_2603_08757.regionOdot`, `Papers.arxiv_2603_08757.coe_regionOdot_insert`,
  `Papers.arxiv_2603_08757.chordalCoord`, `Papers.arxiv_2603_08757.chordalCoord_isCoordSystem`,
  `Papers.arxiv_2603_08757.chordalCoord_linear_precision`,
  `Papers.arxiv_2603_08757.chordalCoord_partition_of_unity`,
  `Papers.arxiv_2603_08757.sum_ketReal_chordalCoord`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`, Sections 4.1--4.3):
  - `\label{D:SkGrChrd}`: `OrientedRegion.hull`, `ChordalDecomposition.hull_eq_biUnion_regions`.
  - `\label{D:ArealFun}`(d): `IsInternalBoundaryPair`, `isInternalBoundaryPair_iff`.
  - `\label{E:rechordt}`: `leftSubPolygon`, `rightSubPolygon`,
    `isStrictlyPosConvex_leftSubPolygon`, `isStrictlyPosConvex_rightSubPolygon`,
    `arealFun_zero_apex_nonneg_of_mem_leftSubPolygon`,
    `arealFun_zero_apex_eq_zero_of_mem_segment`,
    `arealFun_zero_baseApex_nonpos_of_mem_baseRegion`,
    `arealFun_zero_apex_nonpos_of_mem_rightSubPolygon`,
    `arealFun_one_apex_nonneg_of_mem_leftSubPolygon`,
    `arealFun_one_baseApex_nonneg_of_mem_baseRegion`,
    `arealFun_one_apex_eq_zero_of_mem_segment`,
    `arealFun_one_apex_nonpos_of_mem_rightSubPolygon`.
  - `\label{T:VerChTab}`: `exists_separating_chord_of_ne`, `regionChordBit`, `regionChordCode`,
    `regionChordBit_eq_true_iff`, `regionChordBit_eq_false_iff`, `regionChordCode_injective`.
  - `\label{D:ChordFun}`, `\label{E:ChordFun}`: `regionCoordReal`,
    `ketRegion`, `regionOdot`, `regionOdot_empty`, `coe_regionOdot_insert`, `chordalCoord`.
  - `\label{L:RcStOdot}`, `\label{E:RcTaOdot}`: `regionOdot_insert_eq_of_notMem`,
    `regionOdot_insert_eq_of_ketRegion_eq_zero`,
    `regionOdot_insert_eq_of_regionCoordReal_eq_zero`, `regionOdot_insert_eq_of_forall_mem`.
  - `\label{T:ChrdCord}`, `\label{E:LnPrChrd}`: `coe_chordalCoord_eq_regionCoordReal`,
    `chordalCoord_of_mem_chord_segment`, `coe_chordalCoord_vertex`,
    `chordalCoord_linear_precision`, `chordalCoord_isCoordSystem`,
    `chordalCoord_partition_of_unity`, `sum_ketReal_chordalCoord`.

## Formalization Notes

* Missing nonemptiness hypothesis `S.Nonempty` in `\label{L:RcStOdot}`(c): when `S = ∅`,
  $\tau \cap \bigcup_{\sigma \in \varnothing} \sigma = \varnothing$, so at `a = poly v` with
  `v ∈ τ.vertFinset` the left-hand side of `\label{E:RcTaOdot}` equals `1`
  (`regionOdot_singleton_vertex_eq_one`) whereas the right-hand side equals `0`
  (`regionOdot_empty`). The paper's proof line (`\langle a | \mathds{1}_{\tau \cap \bigcup S}
  \rangle = 1`) and its inductive application for $1 \le k \le r$ in `\label{T:ChrdCord}` use
  `S.Nonempty`, stated explicitly in `regionOdot_insert_eq_of_forall_mem`.
-/

public section

namespace Papers.arxiv_2603_08757

open EuclideanGeometry Finset Set SimpleGraph
open scoped EuclideanGeometry

private lemma val_one_add_three {m : ℕ} : (1 : Fin (m + 3)).val = 1 := by
  rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma val_finRotate_eq {k : ℕ} (hk : 1 < k) (i : Fin k) :
    (finRotate k i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  have : NeZero k := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk]
  have := i.isLt; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-! ### Internal Boundary Pairs and Geometric Realization of Oriented Regions -/

/-- Predicate identifying an internal boundary vertex pair `(j, k)` in standard order such that
`s(j, k)` is a chord of `δ`. -/
def IsInternalBoundaryPair {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) (j k : Fin n) : Prop :=
  StdPair j k ∧ s(j, k) ∈ δ.chords
/-- Definitional unfolding of `IsInternalBoundaryPair`. -/
theorem isInternalBoundaryPair_def {n : ℕ} [NeZero n] (δ : ChordalDecomposition n) (j k : Fin n) :
    IsInternalBoundaryPair δ j k = (StdPair j k ∧ s(j, k) ∈ δ.chords) := by rfl
/-- Simplification of `IsInternalBoundaryPair δ j k` to `StdPair j k ∧ s(j, k) ∈ δ.chords`. -/
@[simp, grind =] theorem isInternalBoundaryPair_iff {n : ℕ} [NeZero n]
    {δ : ChordalDecomposition n} {j k : Fin n} :
    IsInternalBoundaryPair δ j k ↔ StdPair j k ∧ s(j, k) ∈ δ.chords := by rfl

/-- On any chord `s(j, k) ∈ δ.chords`, the standard order `StdPair j k` agrees with `j < k`. -/
theorem stdPair_iff_lt_of_mem_chords {n : ℕ} [NeZero n] {δ : ChordalDecomposition n}
    {j k : Fin n} (he : s(j, k) ∈ δ.chords) : StdPair j k ↔ j < k := by
  have hc := δ.isChord _ he; have hn4 := four_le_of_isPolygonChord hc
  have hjk : j ≠ k := Sym2.mk_isDiag_iff.not.mp (isPolygonChord_iff.mp hc).1
  have hext : ({j, k} : Finset (Fin n)) ≠ extremePairSet n := fun hset ↦ by
    have hj := mem_extremePairSet.mp (hset ▸ mem_insert_self j {k})
    have hk := mem_extremePairSet.mp (hset ▸ mem_insert_of_mem (mem_singleton_self k))
    have h0l : ¬ IsPolygonChord s((0 : Fin n), ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :=
      fun h ↦ ((isPolygonChord_mk_iff_of_lt (by omega)
        (Fin.lt_def.mpr (by simp; omega))).mp h).2 ⟨rfl, by simp⟩
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · exact hjk rfl
    · exact h0l hc
    · rw [Sym2.eq_swap] at hc; exact h0l hc
    · exact hjk rfl
  rw [stdPair_iff_of_ne hjk]
  exact ⟨fun h ↦ h.elim (fun ⟨hj, hk⟩ ↦ (hext (by
    subst hj hk; rw [extremePairSet_def]; exact Finset.pair_comm _ _)).elim) And.right,
    fun hlt ↦ Or.inr ⟨hext, hlt⟩⟩

/-- Every internal boundary pair `(j, k)` satisfies `j < k`. -/
theorem IsInternalBoundaryPair.lt {n : ℕ} [NeZero n] {δ : ChordalDecomposition n} {j k : Fin n}
    (h : IsInternalBoundaryPair δ j k) : j < k :=
  (stdPair_iff_lt_of_mem_chords h.2).mp h.1

private lemma iterate_rotate_apply_of_add_lt {m : ℕ} (poly : Polygon Plane (m + 3)) :
    ∀ (k : ℕ) (j : Fin (m + 3)) (hjk : j.val + k < m + 3),
      (Polygon.rotate^[k] poly) j = poly ⟨j.val + k, hjk⟩
  | 0, _, _ => by simp
  | k + 1, j, hjk => by
    rw [Function.iterate_succ_apply', Polygon.rotate_apply]
    have hj : (finRotate (m + 3) j).val = j.val + 1 :=
      coe_finRotate_of_ne_last fun h ↦ by rw [h, Fin.val_last] at hjk; omega
    rw [iterate_rotate_apply_of_add_lt poly k (finRotate (m + 3) j) (by omega)]
    congr 1; ext; dsimp only; omega

private lemma isStrictlyPosConvex_iterate_rotate {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ∀ k : ℕ, (Polygon.rotate^[k] poly).IsStrictlyPosConvex stdPlaneOrientation
  | 0 => hpoly
  | k + 1 => by
    rw [Function.iterate_succ_apply', Polygon.isStrictlyPosConvex_rotate_iff]
    exact isStrictlyPosConvex_iterate_rotate hpoly k

/-- Strictly increasing vertex triples `i₀ < i₁ < i₂` of a strictly positively convex polygon have
strictly positive `signedArea3`. -/
theorem signedArea3_pos_of_lt {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    0 < signedArea3 (poly i₀) (poly i₁) (poly i₂) := by
  have hn3 := hpoly.three_le; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hrot := isStrictlyPosConvex_iterate_rotate hpoly i₀.val
  have h01v : i₀.val < i₁.val := h01; have h12v : i₁.val < i₂.val := h12; have hi2 := i₂.isLt
  let a : Fin (m + 3) := ⟨i₁.val - i₀.val, by omega⟩
  let b : Fin (m + 3) := ⟨i₂.val - i₀.val, by omega⟩
  have hpos := hrot.areaForm_vsub_zero_pos (a := a) (b := b)
    (by dsimp only [a]; omega) (Fin.lt_def.mpr (by dsimp only [a, b]; omega))
  have hp0 : (Polygon.rotate^[i₀.val] poly) 0 = poly i₀ :=
    (iterate_rotate_apply_of_add_lt poly i₀.val 0 (by simp [i₀.isLt])).trans
      (congrArg poly (Fin.ext (by simp)))
  have hpa : (Polygon.rotate^[i₀.val] poly) a = poly i₁ :=
    (iterate_rotate_apply_of_add_lt poly i₀.val a (by dsimp only [a]; omega)).trans
      (congrArg poly (Fin.ext (by dsimp only [a]; omega)))
  have hpb : (Polygon.rotate^[i₀.val] poly) b = poly i₂ :=
    (iterate_rotate_apply_of_add_lt poly i₀.val b (by dsimp only [b]; omega)).trans
      (congrArg poly (Fin.ext (by dsimp only [b]; omega)))
  rw [hp0, hpa, hpb, vsub_eq_sub, vsub_eq_sub] at hpos
  rw [signedArea3_eq_half_areaForm]; linarith

private lemma signedArea3_ne_zero_of_pairwise_ne {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    signedArea3 (poly i) (poly j) (poly k) ≠ 0 := by
  wlog hij_lt : i < j generalizing i j with H
  · rw [← signedArea3_rotate (poly i) (poly j) (poly k), signedArea3_swap_12]
    exact neg_ne_zero.mpr (H hij.symm hik hjk (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm))
  rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
  · rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt
    · exact (signedArea3_pos_of_lt hpoly hij_lt hjk_lt).ne'
    · rw [signedArea3_swap_12]
      exact neg_ne_zero.mpr (signedArea3_pos_of_lt hpoly hik_lt hkj_lt).ne'
  · rw [← signedArea3_rotate_twice (poly i) (poly j) (poly k)]
    exact (signedArea3_pos_of_lt hpoly hki_lt hij_lt).ne'

namespace OrientedRegion

/-- Indexed triple `Fin 3 → Plane` of geometric vertices of an `OrientedRegion n`. -/
def triVerts {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) : Fin 3 → Plane :=
  ![poly τ.1.1, poly τ.1.2.1, poly τ.1.2.2]
/-- Definitional unfolding of `OrientedRegion.triVerts`. -/
theorem triVerts_def {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.triVerts poly = ![poly τ.1.1, poly τ.1.2.1, poly τ.1.2.2] := by rfl
@[simp] theorem triVerts_zero {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.triVerts poly 0 = poly τ.1.1 := by rfl
@[simp] theorem triVerts_one {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.triVerts poly 1 = poly τ.1.2.1 := by rfl
@[simp] theorem triVerts_two {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.triVerts poly 2 = poly τ.1.2.2 := by rfl

/-- Closed triangular convex hull `convexHull ℝ (Set.range (τ.triVerts poly))` in `Plane`. -/
def hull {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) : Set Plane :=
  convexHull ℝ (Set.range (τ.triVerts poly))
/-- Definitional unfolding of `OrientedRegion.hull`. -/
theorem hull_def {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.hull poly = convexHull ℝ (Set.range (τ.triVerts poly)) := by rfl

/-- Subset `{ a : poly.hull ℝ | a.1 ∈ τ.hull poly }` cut out by `τ` inside `poly.hull ℝ`. -/
def subHull {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) : Set (poly.hull ℝ) :=
  { a : poly.hull ℝ | a.1 ∈ τ.hull poly }
/-- Definitional unfolding of `OrientedRegion.subHull`. -/
theorem subHull_def {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.subHull poly = { a : poly.hull ℝ | a.1 ∈ τ.hull poly } := by rfl
@[simp, grind =] theorem mem_subHull_iff {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n)
    {a : poly.hull ℝ} : a ∈ τ.subHull poly ↔ a.1 ∈ τ.hull poly := by rfl

/-- Every oriented region of a strictly positively convex polygon has strictly positive signed
area. -/
theorem signedArea_pos {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n) :
    0 < signedArea3 (τ.triVerts poly 0) (τ.triVerts poly 1) (τ.triVerts poly 2) :=
  signedArea3_pos_of_lt hpoly τ.2.1 τ.2.2

/-- The triangular hull `τ.hull poly` is contained in `poly.hull ℝ`. -/
theorem hull_subset_polygon_hull {n : ℕ} (τ : OrientedRegion n) (poly : Polygon Plane n) :
    τ.hull poly ⊆ poly.hull ℝ := by
  rw [hull_def, Polygon.hull_def]
  exact convexHull_mono (by rintro _ ⟨k, rfl⟩; fin_cases k <;> exact poly.apply_mem_vertexSet _)

end OrientedRegion

/-- A polygon vertex `poly i` lies in `τ.hull poly` if and only if `i ∈ τ.vertFinset`. -/
theorem vertex_mem_region_hull_iff {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n) (i : Fin n) :
    poly i ∈ τ.hull poly ↔ i ∈ τ.vertFinset := by
  refine ⟨fun hmem ↦ ?_, fun hi ↦ ?_⟩
  · have hextP : poly i ∈ (poly.hull ℝ).extremePoints ℝ := by
      rw [hpoly.extremePoints_hull]; exact poly.apply_mem_vertexSet i
    have hextT : poly i ∈ (τ.hull poly).extremePoints ℝ :=
      mem_extremePoints.mpr ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦
        (mem_extremePoints.mp hextP).2 x₁ (τ.hull_subset_polygon_hull poly hx₁)
          x₂ (τ.hull_subset_polygon_hull poly hx₂) hseg⟩
    obtain ⟨k, hk⟩ := extremePoints_convexHull_subset hextT
    rw [OrientedRegion.mem_vertFinset_iff]; fin_cases k <;> simp [hpoly.injective hk.symm]
  · rw [OrientedRegion.hull_def]; rcases (τ.mem_vertFinset_iff i).mp hi with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · exact subset_convexHull ℝ _ ⟨1, rfl⟩
    · exact subset_convexHull ℝ _ ⟨2, rfl⟩

/-! ### Subpolygon Convexity, Recursive Areal Sign Tables, and Hull Decomposition -/

private lemma isStrictlyPosConvex_comp_strictMono {k n : ℕ} (hk : 3 ≤ k) {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {f : Fin k → Fin n}
    (hf : StrictMono f) :
    (⟨poly ∘ f⟩ : Polygon Plane k).IsStrictlyPosConvex stdPlaneOrientation := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
  rw [Polygon.isStrictlyPosConvex_iff]; refine ⟨by omega, fun i j hji hjn ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  suffices hpos : 0 < signedArea3 (poly (f i)) (poly (f (finRotate (r + 3) i))) (poly (f j)) by
    change 0 < stdPlaneOrientation.areaForm (poly (f (finRotate (r + 3) i)) - poly (f i))
      (poly (f j) - poly (f i))
    rw [signedArea3_eq_half_areaForm] at hpos; linarith
  by_cases hlast : i = Fin.last (r + 2)
  · subst hlast; rw [finRotate_last] at hjn ⊢
    rw [← signedArea3_rotate (poly (f (Fin.last (r + 2)))) (poly (f 0)) (poly (f j))]
    exact signedArea3_pos_of_lt hpoly (hf (Fin.pos_iff_ne_zero.mpr hjn))
      (hf (lt_of_le_of_ne (Fin.le_last j) hji))
  · have hrot : (finRotate (r + 3) i).val = i.val + 1 := coe_finRotate_of_ne_last hlast
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rw [signedArea3_rotate]
      exact signedArea3_pos_of_lt hpoly (hf hlt) (hf (Fin.lt_def.mpr (by omega)))
    · exact signedArea3_pos_of_lt hpoly (hf (Fin.lt_def.mpr (by omega)))
        (hf (lt_of_le_of_ne (Fin.le_def.mpr (by have : i.val < j.val := hgt; omega)) hjn.symm))

/-- Geometric left subpolygon $P^L$ on vertices `[0, d, d+1, ..., m+2]` induced by apex `d`. -/
def leftSubPolygon {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    Polygon Plane (m + 4 - d.val) :=
  ⟨poly ∘ ChordalDecomposition.leftSubVert d⟩
/-- Definitional unfolding of `leftSubPolygon`. -/
theorem leftSubPolygon_def {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    leftSubPolygon poly d = ⟨poly ∘ ChordalDecomposition.leftSubVert d⟩ := by rfl
@[simp, grind =] theorem leftSubPolygon_apply {m : ℕ} (poly : Polygon Plane (m + 3))
    (d : Fin (m + 3)) (k : Fin (m + 4 - d.val)) :
    leftSubPolygon poly d k = poly (ChordalDecomposition.leftSubVert d k) := by rfl

/-- Geometric right subpolygon $P^R$ on vertices `[d, 1, 2, ..., d-1]` induced by apex `d`. -/
def rightSubPolygon {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    Polygon Plane d.val :=
  ⟨poly ∘ ChordalDecomposition.rightSubVert d⟩
/-- Definitional unfolding of `rightSubPolygon`. -/
theorem rightSubPolygon_def {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    rightSubPolygon poly d = ⟨poly ∘ ChordalDecomposition.rightSubVert d⟩ := by rfl
@[simp, grind =] theorem rightSubPolygon_apply {m : ℕ} (poly : Polygon Plane (m + 3))
    (d : Fin (m + 3)) (k : Fin d.val) :
    rightSubPolygon poly d k = poly (ChordalDecomposition.rightSubVert d k) := by rfl

/-- Inclusion of `(leftSubPolygon poly d).hull ℝ` inside `poly.hull ℝ`. -/
theorem leftSubPolygon_hull_subset {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    (leftSubPolygon poly d).hull ℝ ⊆ poly.hull ℝ := by
  rw [Polygon.hull_def, Polygon.hull_def]
  exact convexHull_mono (by rintro _ ⟨k, rfl⟩; exact poly.apply_mem_vertexSet _)
/-- Inclusion of `(rightSubPolygon poly d).hull ℝ` inside `poly.hull ℝ`. -/
theorem rightSubPolygon_hull_subset {m : ℕ} (poly : Polygon Plane (m + 3)) (d : Fin (m + 3)) :
    (rightSubPolygon poly d).hull ℝ ⊆ poly.hull ℝ := by
  rw [Polygon.hull_def, Polygon.hull_def]
  exact convexHull_mono (by rintro _ ⟨k, rfl⟩; exact poly.apply_mem_vertexSet _)
/-- Strict positive convexity of `leftSubPolygon poly d` when `1 ≤ d.val` and `d.val < m + 2`. -/
theorem isStrictlyPosConvex_leftSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)}
    (hd1 : 1 ≤ d.val) (hd2 : d.val < m + 2) :
    (leftSubPolygon poly d).IsStrictlyPosConvex stdPlaneOrientation :=
  isStrictlyPosConvex_comp_strictMono (by omega) hpoly
    (ChordalDecomposition.leftSubVert_strictMono hd1)
/-- Strict positive convexity of `rightSubPolygon poly d` when `2 < d.val`. -/
theorem isStrictlyPosConvex_rightSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd : 2 < d.val) :
    (rightSubPolygon poly d).IsStrictlyPosConvex stdPlaneOrientation := by
  rw [← Polygon.isStrictlyPosConvex_rotate_iff]
  let g : Fin d.val → Fin (m + 3) := fun j ↦ ⟨j.val + 1, by have := j.isLt; have := d.isLt; omega⟩
  have hg : StrictMono g := fun i j hij ↦ Fin.lt_def.mpr (Nat.add_lt_add_right hij 1)
  have heq : (rightSubPolygon poly d).rotate = ⟨poly ∘ g⟩ := by
    ext j k; change ((rightSubPolygon poly d).rotate j) k = (poly (g j)) k
    rw [Polygon.rotate_apply, rightSubPolygon_apply]; refine congrArg (fun v ↦ poly v k) ?_
    ext; rw [ChordalDecomposition.val_rightSubVert, val_finRotate_eq (by omega)]
    have := j.isLt; have := d.isLt; dsimp only [g]
    by_cases hj : j.val + 1 = d.val <;> simp [hj]
  rw [heq]; exact isStrictlyPosConvex_comp_strictMono (by omega) hpoly hg

private lemma convex_signedArea3_halfspace (u v : Plane) (sgn : ℝ) :
    Convex ℝ { x : Plane | 0 ≤ sgn * signedArea3 x u v } := fun x hx y hy a b ha hb hab ↦ by
  have ha' : a = 1 - b := by linarith
  change 0 ≤ sgn * signedArea3 (a • x + b • y) u v
  rw [ha', signedArea3_affine_first, mul_add, mul_left_comm, mul_left_comm sgn b]
  exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hb hy)
private lemma signedArea3_sign_of_convexHull {S : Set Plane} {u v : Plane} (s : ℝ)
    (hS : ∀ p ∈ S, 0 ≤ s * signedArea3 p u v) {x : Plane} (hx : x ∈ convexHull ℝ S) :
    0 ≤ s * signedArea3 x u v :=
  convexHull_min (s := S) (t := { p : Plane | 0 ≤ s * signedArea3 p u v }) hS
    (convex_signedArea3_halfspace u v s) hx
private lemma arealFun_eq_zero_of_mem_segment {n : ℕ} (poly : Polygon Plane n) (i j : Fin n)
    {x : Plane} (hx : x ∈ segment ℝ (poly i) (poly j)) :
    arealFun poly i j ⟨x, (poly.convex_hull ℝ).segment_subset
      (poly.apply_mem_hull ℝ i) (poly.apply_mem_hull ℝ j) hx⟩ = 0 := by
  refine arealFun_eq_zero_of_mem_directedLine ?_; rw [directedLine_def]
  exact affineSegment_subset_affineSpan (R := ℝ) (poly i) (poly j)
    ((affineSegment_eq_segment (R := ℝ) (poly i) (poly j)).symm ▸ hx)
private lemma signedArea3_neg_of_lt_mid {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {i₀ i₁ i₂ : Fin n}
    (h01 : i₀ < i₁) (h12 : i₁ < i₂) :
    signedArea3 (poly i₁) (poly i₀) (poly i₂) ≤ 0 := by
  have hpos := signedArea3_pos_of_lt hpoly h01 h12
  rw [← signedArea3_rotate (poly i₀) (poly i₁) (poly i₂), signedArea3_swap_12] at hpos; linarith

private lemma arealFun_leftSub_nonneg {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd : 1 < d.val)
    {c : Fin (m + 3)} (hc : c = 0 ∨ c = 1) (k : Fin (m + 4 - d.val)) :
    0 ≤ signedArea3 (poly (ChordalDecomposition.leftSubVert d k)) (poly c) (poly d) := by
  by_cases hk0 : k.val = 0
  · rw [show ChordalDecomposition.leftSubVert d k = 0 from Fin.ext (by simp [hk0])]
    rcases hc with rfl | rfl; · simp
    · exact (signedArea3_pos_of_lt hpoly
        (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_add_three]; omega))
        (Fin.lt_def.mpr (by rw [val_one_add_three]; exact hd))).le
  · by_cases hk1 : k.val = 1
    · rw [show ChordalDecomposition.leftSubVert d k = d from Fin.ext (by simp [hk1])]; simp
    · rw [signedArea3_rotate_twice]
      have hcd : c < d := hc.elim (fun h ↦ Fin.lt_def.mpr (by subst h; rw [Fin.val_zero]; omega))
        (fun h ↦ Fin.lt_def.mpr (by subst h; rw [val_one_add_three]; exact hd))
      exact (signedArea3_pos_of_lt hpoly hcd (Fin.lt_def.mpr (by simp [hk0]; omega))).le

/-- On `(leftSubPolygon poly d).hull ℝ` (`1 < d.val`), `arealFun poly 0 d` is nonnegative. -/
theorem arealFun_zero_apex_nonneg_of_mem_leftSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd : 1 < d.val)
    {x : Plane} (hx : x ∈ (leftSubPolygon poly d).hull ℝ) :
    0 ≤ arealFun poly 0 d ⟨x, leftSubPolygon_hull_subset poly d hx⟩ := by
  rw [arealFun_def]
  simpa using signedArea3_sign_of_convexHull 1
    (by rintro _ ⟨k, rfl⟩; simpa using arealFun_leftSub_nonneg hpoly hd (Or.inl rfl) k) hx

/-- On `segment ℝ (poly 0) (poly d)`, `arealFun poly 0 d` vanishes identically. -/
theorem arealFun_zero_apex_eq_zero_of_mem_segment {m : ℕ} (poly : Polygon Plane (m + 3))
    (d : Fin (m + 3)) {x : Plane} (hx : x ∈ segment ℝ (poly 0) (poly d)) :
    arealFun poly 0 d ⟨x, (poly.convex_hull ℝ).segment_subset
      (poly.apply_mem_hull ℝ 0) (poly.apply_mem_hull ℝ d) hx⟩ = 0 :=
  arealFun_eq_zero_of_mem_segment poly 0 d hx

/-- On `δ.baseRegion.hull poly`, `arealFun poly 0 δ.baseApex` is nonpositive. -/
theorem arealFun_zero_baseApex_nonpos_of_mem_baseRegion {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition (m + 3))
    {x : Plane} (hx : x ∈ δ.baseRegion.hull poly) :
    arealFun poly 0 δ.baseApex ⟨x, δ.baseRegion.hull_subset_polygon_hull poly hx⟩ ≤ 0 := by
  rw [arealFun_def]
  have h := signedArea3_sign_of_convexHull (-1) (S := Set.range (δ.baseRegion.triVerts poly))
    (u := poly 0) (v := poly δ.baseApex) (by
      rintro _ ⟨k, rfl⟩; fin_cases k
      · simp [OrientedRegion.triVerts]
      · change 0 ≤ (-1) * signedArea3 (poly δ.baseRegion.1.2.1) (poly 0) (poly δ.baseApex)
        rw [δ.val_baseRegion]
        have hle := signedArea3_neg_of_lt_mid hpoly (i₀ := (0 : Fin (m + 3))) (i₁ := 1)
          (i₂ := δ.baseApex) (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_add_three]; omega))
          (Fin.lt_def.mpr (by rw [val_one_add_three]; exact δ.baseApex_spec.1))
        linarith
      · simp [OrientedRegion.triVerts]) hx
  linarith

private lemma arealFun_rightSub_nonpos_hull {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d c : Fin (m + 3)}
    (hc : c = 0 ∨ c = 1) {x : Plane} (hx : x ∈ (rightSubPolygon poly d).hull ℝ) :
    arealFun poly c d ⟨x, rightSubPolygon_hull_subset poly d hx⟩ ≤ 0 := by
  rw [arealFun_def]
  have h := signedArea3_sign_of_convexHull (-1) (S := Set.range (rightSubPolygon poly d))
    (u := poly c) (v := poly d) (by
      rintro _ ⟨k, rfl⟩
      change 0 ≤ (-1) *
        signedArea3 (poly (ChordalDecomposition.rightSubVert d k)) (poly c) (poly d)
      by_cases hk0 : k.val = 0
      · rw [show ChordalDecomposition.rightSubVert d k = d from Fin.ext (by simp [hk0]),
          signedArea3_self_02, mul_zero]
      · have := k.isLt; have := d.isLt
        rcases hc with rfl | rfl
        · have hle := signedArea3_neg_of_lt_mid hpoly (i₀ := (0 : Fin (m + 3)))
            (i₁ := ChordalDecomposition.rightSubVert d k) (i₂ := d)
            (Fin.lt_def.mpr (by
              rw [Fin.val_zero, ChordalDecomposition.val_rightSubVert]; simp [hk0]; omega))
            (Fin.lt_def.mpr (by rw [ChordalDecomposition.val_rightSubVert]; simp [hk0]))
          linarith
        · by_cases hk1 : k.val = 1
          · rw [show ChordalDecomposition.rightSubVert d k = 1 from Fin.ext (by simp [hk1]),
              signedArea3_self_01, mul_zero]
          · have hle := signedArea3_neg_of_lt_mid hpoly (i₀ := (1 : Fin (m + 3)))
              (i₁ := ChordalDecomposition.rightSubVert d k) (i₂ := d)
              (Fin.lt_def.mpr (by
                rw [val_one_add_three, ChordalDecomposition.val_rightSubVert]; simp [hk0]; omega))
              (Fin.lt_def.mpr (by rw [ChordalDecomposition.val_rightSubVert]; simp [hk0]))
            linarith) hx
  linarith

/-- On `(rightSubPolygon poly d).hull ℝ` (`1 < d.val`), `arealFun poly 0 d` is nonpositive. -/
theorem arealFun_zero_apex_nonpos_of_mem_rightSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (_hd : 1 < d.val)
    {x : Plane} (hx : x ∈ (rightSubPolygon poly d).hull ℝ) :
    arealFun poly 0 d ⟨x, rightSubPolygon_hull_subset poly d hx⟩ ≤ 0 :=
  arealFun_rightSub_nonpos_hull hpoly (Or.inl rfl) hx

/-- On `(leftSubPolygon poly d).hull ℝ` (`1 < d.val`), `arealFun poly 1 d` is nonnegative. -/
theorem arealFun_one_apex_nonneg_of_mem_leftSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd : 1 < d.val)
    {x : Plane} (hx : x ∈ (leftSubPolygon poly d).hull ℝ) :
    0 ≤ arealFun poly 1 d ⟨x, leftSubPolygon_hull_subset poly d hx⟩ := by
  rw [arealFun_def]
  simpa using signedArea3_sign_of_convexHull 1
    (by rintro _ ⟨k, rfl⟩; simpa using arealFun_leftSub_nonneg hpoly hd (Or.inr rfl) k) hx

/-- On `δ.baseRegion.hull poly`, `arealFun poly 1 δ.baseApex` is nonnegative. -/
theorem arealFun_one_baseApex_nonneg_of_mem_baseRegion {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition (m + 3))
    {x : Plane} (hx : x ∈ δ.baseRegion.hull poly) :
    0 ≤ arealFun poly 1 δ.baseApex ⟨x, δ.baseRegion.hull_subset_polygon_hull poly hx⟩ := by
  rw [arealFun_def]
  have h := signedArea3_sign_of_convexHull 1 (S := Set.range (δ.baseRegion.triVerts poly))
    (u := poly 1) (v := poly δ.baseApex) (by
      rintro _ ⟨k, rfl⟩; fin_cases k
      · change 0 ≤ 1 * signedArea3 (poly δ.baseRegion.1.1) (poly 1) (poly δ.baseApex)
        rw [δ.val_baseRegion, one_mul]
        exact (signedArea3_pos_of_lt hpoly
          (Fin.lt_def.mpr (by rw [Fin.val_zero, val_one_add_three]; omega))
          (Fin.lt_def.mpr (by rw [val_one_add_three]; exact δ.baseApex_spec.1))).le
      · simp [OrientedRegion.triVerts]
      · simp [OrientedRegion.triVerts]) hx
  linarith

/-- On `segment ℝ (poly 1) (poly d)`, `arealFun poly 1 d` vanishes identically. -/
theorem arealFun_one_apex_eq_zero_of_mem_segment {m : ℕ} (poly : Polygon Plane (m + 3))
    (d : Fin (m + 3)) {x : Plane} (hx : x ∈ segment ℝ (poly 1) (poly d)) :
    arealFun poly 1 d ⟨x, (poly.convex_hull ℝ).segment_subset
      (poly.apply_mem_hull ℝ 1) (poly.apply_mem_hull ℝ d) hx⟩ = 0 :=
  arealFun_eq_zero_of_mem_segment poly 1 d hx

/-- On `(rightSubPolygon poly d).hull ℝ` (`1 < d.val`), `arealFun poly 1 d` is nonpositive. -/
theorem arealFun_one_apex_nonpos_of_mem_rightSubPolygon {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (_hd : 1 < d.val)
    {x : Plane} (hx : x ∈ (rightSubPolygon poly d).hull ℝ) :
    arealFun poly 1 d ⟨x, rightSubPolygon_hull_subset poly d hx⟩ ≤ 0 :=
  arealFun_rightSub_nonpos_hull hpoly (Or.inr rfl) hx

private lemma vertFinset_eq_image_of_sides_eq {k n : ℕ} {R : OrientedRegion n}
    {τ : OrientedRegion k} {f : Fin k → Fin n} (hf : Function.Injective f)
    (hs : R.sides = τ.sides.image (Sym2.map f)) : R.vertFinset = τ.vertFinset.image f := by
  have hsub : R.vertFinset ⊆ τ.vertFinset.image f := fun w hw ↦ by
    have hs_mem (e : Sym2 (Fin n)) (he : e ∈ R.sides) (hx : w ∈ e) :
        w ∈ τ.vertFinset.image f := by
      rw [hs, Finset.mem_image] at he; obtain ⟨e₀, he₀, rfl⟩ := he
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx
      refine Finset.mem_image.mpr ⟨a, (τ.mem_vertFinset_iff a).mpr ?_, rfl⟩
      rcases (τ.mem_sides_iff e₀).mp he₀ with rfl | rfl | rfl <;>
        simp only [Sym2.mem_iff] at ha <;> tauto
    rcases (R.mem_vertFinset_iff w).mp hw with rfl | rfl | rfl
    · exact hs_mem _ ((R.mem_sides_iff _).mpr (Or.inl rfl)) (Sym2.mem_mk_left _ _)
    · exact hs_mem _ ((R.mem_sides_iff _).mpr (Or.inl rfl)) (Sym2.mem_mk_right _ _)
    · exact hs_mem _ ((R.mem_sides_iff _).mpr (Or.inr (Or.inl rfl))) (Sym2.mem_mk_right _ _)
  have card3 : ∀ {m : ℕ} (ρ : OrientedRegion m), ρ.vertFinset.card = 3 := fun ρ ↦ by
    have h12 := ne_of_lt ρ.2.1; have h23 := ne_of_lt ρ.2.2; have h13 := ne_of_lt (ρ.2.1.trans ρ.2.2)
    rw [show ρ.vertFinset = {ρ.1.1, ρ.1.2.1, ρ.1.2.2} from by ext v; simp,
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ hf, card3, card3])

private lemma range_triVerts_eq_image_vertFinset {n : ℕ} (τ : OrientedRegion n)
    (poly : Polygon Plane n) :
    Set.range (τ.triVerts poly) = poly '' (τ.vertFinset : Set (Fin n)) := by
  ext x; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;>
    exact ⟨_, (τ.mem_vertFinset_iff _).mpr (by simp), rfl⟩, fun ⟨v, hv, hx⟩ ↦ hx ▸ ?_⟩
  rcases (τ.mem_vertFinset_iff v).mp hv with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Geometric hull invariance of `ChordalDecomposition.liftLeftRegion`. -/
theorem liftLeftRegion_hull {m : ℕ} (poly : Polygon Plane (m + 3)) {d : Fin (m + 3)}
    (hd : 1 < d.val) (τ : OrientedRegion (m + 4 - d.val)) :
    (ChordalDecomposition.liftLeftRegion hd τ).hull poly = τ.hull (leftSubPolygon poly d) := by
  rw [OrientedRegion.hull_def, OrientedRegion.hull_def, range_triVerts_eq_image_vertFinset,
    range_triVerts_eq_image_vertFinset, vertFinset_eq_image_of_sides_eq
      (ChordalDecomposition.leftSubVert_strictMono (by omega)).injective
      (ChordalDecomposition.liftLeftRegion_sides hd τ)]
  congr 1; ext x; simp [leftSubPolygon_apply]

/-- Geometric hull invariance of `ChordalDecomposition.liftRightRegion`. -/
theorem liftRightRegion_hull {m : ℕ} (poly : Polygon Plane (m + 3)) {d : Fin (m + 3)}
    (τ : OrientedRegion d.val) :
    (ChordalDecomposition.liftRightRegion (d := d) τ).hull poly =
      τ.hull (rightSubPolygon poly d) := by
  rw [OrientedRegion.hull_def, OrientedRegion.hull_def, range_triVerts_eq_image_vertFinset,
    range_triVerts_eq_image_vertFinset, vertFinset_eq_image_of_sides_eq
      (ChordalDecomposition.rightSubVert_injective d)
      (ChordalDecomposition.liftRightRegion_sides (d := d) τ)]
  congr 1; ext x; simp [rightSubPolygon_apply]

private lemma mem_leftSubPolygon_hull_of_arealFun_nonneg {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd1 : 1 < d.val)
    (hd2 : d.val < m + 2) (a : poly.hull ℝ) (ha : 0 ≤ arealFun poly 0 d a) :
    a.1 ∈ (leftSubPolygon poly d).hull ℝ := by
  rw [(isStrictlyPosConvex_leftSubPolygon hpoly (by omega) hd2).hull_eq_iInter_closedEdgeHalfPlane,
    Set.mem_iInter]; intro i
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def]
  set u := ChordalDecomposition.leftSubVert d i
  set v := ChordalDecomposition.leftSubVert d (finRotate (m + 4 - d.val) i)
  change 0 ≤ stdPlaneOrientation.areaForm (poly v - poly u) (a.1 - poly u)
  rw [← two_mul_arealFun_eq_areaForm poly u v a]
  have := d.isLt; have := i.isLt; have hrot := val_finRotate_eq (k := m + 4 - d.val) (by omega) i
  by_cases hi0 : i.val = 0
  · have hu : u = 0 := Fin.ext (by simp [u, hi0])
    have hv : v = d := Fin.ext (by
      have h1 : (finRotate (m + 4 - d.val) i).val = 1 := by rw [hrot]; split_ifs <;> omega
      change (ChordalDecomposition.leftSubVert d (finRotate (m + 4 - d.val) i)).val = d.val
      rw [ChordalDecomposition.val_leftSubVert, h1]; simp)
    rw [hu, hv]; linarith
  · have hv_rot : v = finRotate (m + 3) u := Fin.ext (by
      have hu_val : u.val = d.val + i.val - 1 := by simp [u, hi0]
      rw [val_finRotate_eq (k := m + 3) (by omega) u]
      simp only [v, ChordalDecomposition.val_leftSubVert, hrot, hu_val]; split_ifs <;> omega)
    rw [hv_rot]; linarith [external_arealFun_nonneg hpoly a u]

private lemma mem_rightSubPolygon_hull_of_arealFun_nonpos {m : ℕ} {poly : Polygon Plane (m + 3)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {d : Fin (m + 3)} (hd : 2 < d.val)
    (a : poly.hull ℝ) (ha : arealFun poly 1 d a ≤ 0) :
    a.1 ∈ (rightSubPolygon poly d).hull ℝ := by
  rw [(isStrictlyPosConvex_rightSubPolygon hpoly hd).hull_eq_iInter_closedEdgeHalfPlane,
    Set.mem_iInter]; intro i
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def]
  set u := ChordalDecomposition.rightSubVert d i
  set v := ChordalDecomposition.rightSubVert d (finRotate d.val i)
  change 0 ≤ stdPlaneOrientation.areaForm (poly v - poly u) (a.1 - poly u)
  rw [← two_mul_arealFun_eq_areaForm poly u v a]
  have := d.isLt; have := i.isLt; have hrot := val_finRotate_eq (k := d.val) (by omega) i
  by_cases hi0 : i.val = 0
  · have hu : u = d := Fin.ext (by simp [u, hi0])
    have hv : v = 1 := Fin.ext (by
      have h1 : (finRotate d.val i).val = 1 := by rw [hrot]; split_ifs <;> omega
      change (ChordalDecomposition.rightSubVert d (finRotate d.val i)).val = (1 : Fin (m + 3)).val
      rw [ChordalDecomposition.val_rightSubVert, h1, val_one_add_three]; simp)
    rw [hu, hv, arealFun_swap]; linarith
  · have hv_rot : v = finRotate (m + 3) u := Fin.ext (by
      have hu_val : u.val = i.val := by simp [u, hi0]
      rw [val_finRotate_eq (k := m + 3) (by omega) u, hu_val]
      change (ChordalDecomposition.rightSubVert d (finRotate d.val i)).val = _
      rw [ChordalDecomposition.val_rightSubVert, hrot]
      rcases eq_or_ne (i.val + 1) d.val with h | h <;> simp [h] <;> omega)
    rw [hv_rot]; linarith [external_arealFun_nonneg hpoly a u]

/-- Every chordal decomposition `δ` decomposes the polygon hull `poly.hull ℝ` as the union of the
closed triangular hulls `τ.hull poly` of its oriented regions `τ ∈ δ.regions`. -/
theorem ChordalDecomposition.hull_eq_biUnion_regions {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    poly.hull ℝ = ⋃ τ ∈ δ.regions, τ.hull poly := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun τ _ ↦ τ.hull_subset_polygon_hull poly)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := hpoly.three_le; omega⟩
    intro x hx; let a : poly.hull ℝ := ⟨x, hx⟩
    set d := δ.baseApex; have hd1 : 1 < d.val := δ.baseApex_spec.1; have hd_lt := d.isLt
    obtain ⟨hun, -, -, -⟩ := δ.regions_eq_union
    by_cases hL : 0 ≤ arealFun poly 0 d a ∧ d.val < m + 2
    · obtain ⟨τL, hτL, hxτ⟩ := Set.mem_iUnion₂.mp (ih (m + 4 - d.val) (by omega)
        (isStrictlyPosConvex_leftSubPolygon hpoly (by omega) hL.2) δ.leftDecomp
        (mem_leftSubPolygon_hull_of_arealFun_nonneg hpoly hd1 hL.2 a hL.1))
      exact Set.mem_iUnion₂.mpr ⟨ChordalDecomposition.liftLeftRegion hd1 τL,
        by rw [hun]; exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨τL, hτL, rfl⟩)),
        by rwa [liftLeftRegion_hull]⟩
    · by_cases hR : arealFun poly 1 d a ≤ 0 ∧ 2 < d.val
      · obtain ⟨τR, hτR, hxτ⟩ := Set.mem_iUnion₂.mp (ih d.val (by omega)
          (isStrictlyPosConvex_rightSubPolygon hpoly hR.2) δ.rightDecomp
          (mem_rightSubPolygon_hull_of_arealFun_nonpos hpoly hR.2 a hR.1))
        exact Set.mem_iUnion₂.mpr ⟨ChordalDecomposition.liftRightRegion τR,
          by rw [hun]; exact mem_union_right _ (mem_image.mpr ⟨τR, hτR, rfl⟩),
          by rwa [liftRightRegion_hull]⟩
      · have ha0d : arealFun poly 0 d a ≤ 0 := by
          by_cases hdm : d.val < m + 2
          · exact le_of_not_gt fun hlt ↦ hL ⟨hlt.le, hdm⟩
          · have hrot : finRotate (m + 3) d = 0 := Fin.ext (by
              rw [val_finRotate_eq (by omega) d, Fin.val_zero]; split_ifs <;> omega)
            have hext := external_arealFun_nonneg hpoly a d
            rw [hrot, arealFun_swap] at hext; linarith
        have ha1d : 0 ≤ arealFun poly 1 d a := by
          by_cases hd2 : 2 < d.val
          · exact le_of_not_gt fun hlt ↦ hR ⟨hlt.le, hd2⟩
          · have hrot : finRotate (m + 3) 1 = d := Fin.ext (by
              rw [val_finRotate_eq (by omega) 1, val_one_add_three]; split_ifs <;> omega)
            simpa [hrot] using external_arealFun_nonneg hpoly a 1
        have ha01 : 0 ≤ arealFun poly 0 1 a := by
          have hrot : finRotate (m + 3) 0 = 1 := Fin.ext (by
            rw [val_finRotate_eq (by omega) 0, Fin.val_zero, val_one_add_three]
            split_ifs <;> omega)
          simpa [hrot] using external_arealFun_nonneg hpoly a 0
        have hpos := δ.baseRegion.signedArea_pos hpoly
        refine Set.mem_iUnion₂.mpr ⟨δ.baseRegion, δ.baseRegion_mem_regions, ?_⟩
        rw [OrientedRegion.hull_def, mem_convexHull_range_iff_triangleArealCoord_nonneg hpos x]
        intro i; rw [triangleArealCoord_def]; refine div_nonneg ?_ hpos.le
        fin_cases i
        · change 0 ≤ signedArea3 (poly δ.baseRegion.1.2.2) x (poly δ.baseRegion.1.2.1)
          rw [δ.val_baseRegion, signedArea3_rotate_twice]; rwa [arealFun_def] at ha1d
        · change 0 ≤ signedArea3 (poly δ.baseRegion.1.1) x (poly δ.baseRegion.1.2.2)
          rw [δ.val_baseRegion, ← signedArea3_rotate (poly 0) x (poly d), signedArea3_swap_12]
          rw [arealFun_def] at ha0d; linarith
        · change 0 ≤ signedArea3 (poly δ.baseRegion.1.2.1) x (poly δ.baseRegion.1.1)
          rw [δ.val_baseRegion, signedArea3_rotate_twice]; rwa [arealFun_def] at ha01

/-! ### Chord Separation and Injective Binary Region Codes -/

private lemma three_le_of_orientedRegion {k : ℕ} (τ : OrientedRegion k) : 3 ≤ k := by
  have := τ.1.2.2.isLt; have : τ.1.1.val < τ.1.2.1.val := τ.2.1
  have : τ.1.2.1.val < τ.1.2.2.val := τ.2.2; omega

/-- Any two distinct oriented regions `τ₁ ≠ τ₂` of `δ` are separated by some internal chord
`s(j, k) ∈ δ.chords` (`j < k`) whose signed area function has opposite weak signs on `τ₁` and
`τ₂`. -/
theorem exists_separating_chord_of_ne {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {τ₁ τ₂ : OrientedRegion n} (hτ₁ : τ₁ ∈ δ.regions) (hτ₂ : τ₂ ∈ δ.regions) (hne : τ₁ ≠ τ₂) :
    ∃ j k : Fin n, j < k ∧ s(j, k) ∈ δ.chords ∧
      (((∀ x ∈ τ₁.hull poly, 0 ≤ signedArea3 x (poly j) (poly k)) ∧
          (∀ x ∈ τ₂.hull poly, signedArea3 x (poly j) (poly k) ≤ 0)) ∨
        ((∀ x ∈ τ₁.hull poly, signedArea3 x (poly j) (poly k) ≤ 0) ∧
          (∀ x ∈ τ₂.hull poly, 0 ≤ signedArea3 x (poly j) (poly k)))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := three_le_of_orientedRegion τ₁; omega⟩
    set d := δ.baseApex; have hd1 : 1 < d.val := δ.baseApex_spec.1; have hd_lt := d.isLt
    obtain ⟨hun, -, -, -⟩ := δ.regions_eq_union; rw [hun] at hτ₁ hτ₂
    have sep_left : ∀ {σL : OrientedRegion (m + 4 - d.val)} {ρ : OrientedRegion (m + 3)},
        σL ∈ δ.leftDecomp.regions →
        (ρ = δ.baseRegion ∨ ρ ∈ δ.rightDecomp.regions.image ChordalDecomposition.liftRightRegion) →
        (∀ x ∈ (ChordalDecomposition.liftLeftRegion hd1 σL).hull poly,
          0 ≤ signedArea3 x (poly 0) (poly d)) ∧
        (∀ x ∈ ρ.hull poly, signedArea3 x (poly 0) (poly d) ≤ 0) ∧ s(0, d) ∈ δ.chords := by
      intro σL ρ _ hρ; have hk3 := three_le_of_orientedRegion σL
      refine ⟨fun x hx ↦ by
          rw [← arealFun_def poly 0 d
            ⟨x, (ChordalDecomposition.liftLeftRegion hd1 σL).hull_subset_polygon_hull poly hx⟩]
          exact arealFun_zero_apex_nonneg_of_mem_leftSubPolygon hpoly hd1
            (σL.hull_subset_polygon_hull _ (liftLeftRegion_hull poly hd1 σL ▸ hx)),
        fun x hx ↦ hρ.elim
          (fun h ↦ by
            rw [← arealFun_def poly 0 d ⟨x, ρ.hull_subset_polygon_hull poly hx⟩]
            exact arealFun_zero_baseApex_nonpos_of_mem_baseRegion hpoly δ (h ▸ hx))
          (fun hR ↦ by
            obtain ⟨σR, _, heq⟩ := mem_image.mp hR
            rw [← arealFun_def poly 0 d ⟨x, ρ.hull_subset_polygon_hull poly hx⟩]
            exact arealFun_zero_apex_nonpos_of_mem_rightSubPolygon hpoly hd1
              (σR.hull_subset_polygon_hull _ (liftRightRegion_hull poly σR ▸ heq ▸ hx))),
        ((δ.fullGraph_adj_zero_iff hd1).mp δ.baseApex_spec.2.1).resolve_left (by omega)⟩
    have sep_rb : ∀ {σR : OrientedRegion d.val}, σR ∈ δ.rightDecomp.regions →
        (∀ x ∈ (ChordalDecomposition.liftRightRegion (d := d) σR).hull poly,
          signedArea3 x (poly 1) (poly d) ≤ 0) ∧
        (∀ x ∈ δ.baseRegion.hull poly, 0 ≤ signedArea3 x (poly 1) (poly d)) ∧
        s(1, d) ∈ δ.chords := by
      intro σR _; have hk3 := three_le_of_orientedRegion σR
      refine ⟨fun x hx ↦ by
          rw [← arealFun_def poly 1 d
            ⟨x, (ChordalDecomposition.liftRightRegion (d := d) σR).hull_subset_polygon_hull
              poly hx⟩]
          exact arealFun_one_apex_nonpos_of_mem_rightSubPolygon hpoly hd1
            (σR.hull_subset_polygon_hull _ (liftRightRegion_hull poly σR ▸ hx)),
        fun x hx ↦ by
          rw [← arealFun_def poly 1 d ⟨x, δ.baseRegion.hull_subset_polygon_hull poly hx⟩]
          exact arealFun_one_baseApex_nonneg_of_mem_baseRegion hpoly δ hx,
        ((δ.fullGraph_adj_one_iff hd1).mp δ.baseApex_spec.2.2).resolve_left (by omega)⟩
    have h0d : (0 : Fin (m + 3)) < d := Fin.lt_def.mpr (by rw [Fin.val_zero]; omega)
    have h1d : (1 : Fin (m + 3)) < d := Fin.lt_def.mpr (by rw [val_one_add_three]; omega)
    rcases mem_union.mp hτ₁ with hBL₁ | hR₁ <;> rcases mem_union.mp hτ₂ with hBL₂ | hR₂
    · rcases mem_union.mp hBL₁ with hB₁ | hL₁ <;> rcases mem_union.mp hBL₂ with hB₂ | hL₂
      · exact (hne ((mem_singleton.mp hB₁).trans (mem_singleton.mp hB₂).symm)).elim
      · obtain ⟨σL, hσL, rfl⟩ := mem_image.mp hL₂
        obtain ⟨h1, h2, hc⟩ := sep_left hσL (Or.inl (mem_singleton.mp hB₁))
        exact ⟨0, d, h0d, hc, Or.inr ⟨h2, h1⟩⟩
      · obtain ⟨σL, hσL, rfl⟩ := mem_image.mp hL₁
        obtain ⟨h1, h2, hc⟩ := sep_left hσL (Or.inl (mem_singleton.mp hB₂))
        exact ⟨0, d, h0d, hc, Or.inl ⟨h1, h2⟩⟩
      · obtain ⟨σ₁, hσ₁, rfl⟩ := mem_image.mp hL₁; obtain ⟨σ₂, hσ₂, rfl⟩ := mem_image.mp hL₂
        have hk3 := three_le_of_orientedRegion σ₁
        obtain ⟨j', k', hjk', hc', hsep⟩ := ih (m + 4 - d.val) (by omega)
          (isStrictlyPosConvex_leftSubPolygon hpoly (by omega) (by omega)) δ.leftDecomp hσ₁ hσ₂
          (fun he ↦ hne (congrArg _ he))
        have hch := (mem_erase.mp ((δ.mem_chords_leftDecomp s(j', k')).mp hc')).2
        rw [Sym2.map_mk] at hch
        refine ⟨_, _, ChordalDecomposition.leftSubVert_strictMono (by omega) hjk', hch, ?_⟩
        simpa only [liftLeftRegion_hull, leftSubPolygon_apply] using hsep
    · rcases mem_union.mp hBL₁ with hB₁ | hL₁
      · obtain ⟨σR, hσR, rfl⟩ := mem_image.mp hR₂; obtain ⟨h1, h2, hc⟩ := sep_rb hσR
        rw [mem_singleton.mp hB₁]; exact ⟨1, d, h1d, hc, Or.inl ⟨h2, h1⟩⟩
      · obtain ⟨σL, hσL, rfl⟩ := mem_image.mp hL₁
        obtain ⟨h1, h2, hc⟩ := sep_left hσL (Or.inr hR₂); exact ⟨0, d, h0d, hc, Or.inl ⟨h1, h2⟩⟩
    · rcases mem_union.mp hBL₂ with hB₂ | hL₂
      · obtain ⟨σR, hσR, rfl⟩ := mem_image.mp hR₁; obtain ⟨h1, h2, hc⟩ := sep_rb hσR
        rw [mem_singleton.mp hB₂]; exact ⟨1, d, h1d, hc, Or.inr ⟨h1, h2⟩⟩
      · obtain ⟨σL, hσL, rfl⟩ := mem_image.mp hL₂
        obtain ⟨h1, h2, hc⟩ := sep_left hσL (Or.inr hR₁); exact ⟨0, d, h0d, hc, Or.inr ⟨h2, h1⟩⟩
    · obtain ⟨σ₁, hσ₁, rfl⟩ := mem_image.mp hR₁; obtain ⟨σ₂, hσ₂, rfl⟩ := mem_image.mp hR₂
      have hk3 := three_le_of_orientedRegion σ₁
      obtain ⟨j', k', hjk', hc', hsep⟩ := ih d.val (by omega)
        (isStrictlyPosConvex_rightSubPolygon hpoly (by omega)) δ.rightDecomp hσ₁ hσ₂
        (fun he ↦ hne (congrArg _ he))
      have hch := (mem_erase.mp ((δ.mem_chords_rightDecomp s(j', k')).mp hc')).2
      rw [Sym2.map_mk] at hch; have hj'k' : j'.val < k'.val := hjk'; have hk'_lt := k'.isLt
      by_cases hj0 : j'.val = 0
      · have hj_eq : ChordalDecomposition.rightSubVert d j' = d := Fin.ext (by simp [hj0])
        rw [hj_eq, Sym2.eq_swap] at hch
        have hk0 : k'.val ≠ 0 := by omega
        have hkd : ChordalDecomposition.rightSubVert d k' < d := Fin.lt_def.mpr (by
          rw [ChordalDecomposition.val_rightSubVert]; simp [hk0, hk'_lt])
        have hswap (x : Plane) : signedArea3 x (poly (ChordalDecomposition.rightSubVert d k'))
            (poly d) = -signedArea3 x (rightSubPolygon poly d j')
            (rightSubPolygon poly d k') := by
          rw [rightSubPolygon_apply, rightSubPolygon_apply, hj_eq, signedArea3_swap_12]
        refine ⟨_, d, hkd, hch, ?_⟩; rw [liftRightRegion_hull, liftRightRegion_hull]
        rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨fun x hx ↦ by linarith [h1 x hx, hswap x],
            fun x hx ↦ by linarith [h2 x hx, hswap x]⟩
        · exact Or.inl ⟨fun x hx ↦ by linarith [h1 x hx, hswap x],
            fun x hx ↦ by linarith [h2 x hx, hswap x]⟩
      · have hk0 : k'.val ≠ 0 := by omega
        have hlt : ChordalDecomposition.rightSubVert d j' <
            ChordalDecomposition.rightSubVert d k' := Fin.lt_def.mpr (by
          rw [ChordalDecomposition.val_rightSubVert, ChordalDecomposition.val_rightSubVert]
          simp [hj0, hk0, hj'k'])
        refine ⟨_, _, hlt, hch, ?_⟩; rw [liftRightRegion_hull, liftRightRegion_hull]
        simpa only [rightSubPolygon_apply] using hsep

private lemma fullGraph_adj_not_cross_chord {n : ℕ} (hn : 3 ≤ n) (δ : ChordalDecomposition n)
    {u v j k : Fin n} (huv : u < v) (hadj : δ.fullGraph.Adj u v) (hjk : j < k)
    (he : s(j, k) ∈ δ.chords) : ¬ ChordsCross s(u, v) s(j, k) := by
  rcases (δ.fullGraph_adj u v).mp hadj with hcyc | hch
  · rw [cycleGraph_adj_iff_val hn huv] at hcyc; rw [chordsCross_mk_iff_of_lt huv hjk]
    have : u.val < v.val := huv; have : j.val < k.val := hjk
    have := v.isLt; have := k.isLt; omega
  · exact δ.pairwise_noncrossing _ hch _ he

private lemma region_chord_sign_dichotomy {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {τ : OrientedRegion n} (hτ : τ ∈ δ.regions) {j k : Fin n} (hjk : j < k)
    (he : s(j, k) ∈ δ.chords) :
    ((∀ x : poly.hull ℝ, x ∈ τ.subHull poly → 0 ≤ arealFun poly j k x) ∧
      ∃ w ∈ τ.vertFinset, 0 < arealFun poly j k ⟨poly w, poly.apply_mem_hull ℝ w⟩) ∨
    ((∀ x : poly.hull ℝ, x ∈ τ.subHull poly → arealFun poly j k x ≤ 0) ∧
      ∃ w ∈ τ.vertFinset, arealFun poly j k ⟨poly w, poly.apply_mem_hull ℝ w⟩ < 0) := by
  have hn3 := hpoly.three_le; obtain ⟨h12, h23, h13⟩ := (δ.mem_regions_iff τ).mp hτ
  have nc12 := fullGraph_adj_not_cross_chord hn3 δ τ.2.1 h12 hjk he
  have nc23 := fullGraph_adj_not_cross_chord hn3 δ τ.2.2 h23 hjk he
  have nc13 := fullGraph_adj_not_cross_chord hn3 δ (τ.2.1.trans τ.2.2) h13 hjk he
  rw [chordsCross_mk_iff_of_lt τ.2.1 hjk] at nc12; rw [chordsCross_mk_iff_of_lt τ.2.2 hjk] at nc23
  rw [chordsCross_mk_iff_of_lt (τ.2.1.trans τ.2.2) hjk] at nc13
  have hw_ex : ∃ w ∈ τ.vertFinset, w ≠ j ∧ w ≠ k := by
    have h12' := ne_of_lt τ.2.1; have h23' := ne_of_lt τ.2.2
    have h13' := ne_of_lt (τ.2.1.trans τ.2.2)
    by_cases h1 : τ.1.1 ≠ j ∧ τ.1.1 ≠ k; · exact ⟨τ.1.1, by simp, h1⟩
    by_cases h2 : τ.1.2.1 ≠ j ∧ τ.1.2.1 ≠ k; · exact ⟨τ.1.2.1, by simp, h2⟩
    refine ⟨τ.1.2.2, by simp, ?_⟩; push Not at h1 h2
    rcases (em (τ.1.1 = j)).imp id h1 with hj1 | hk1 <;>
      rcases (em (τ.1.2.1 = j)).imp id h2 with hj2 | hk2
    · exact (h12' (hj1.trans hj2.symm)).elim
    · exact ⟨fun h ↦ h13' (hj1.trans h.symm), fun h ↦ h23' (hk2.trans h.symm)⟩
    · exact (lt_asymm hjk (by rw [← hk1, ← hj2]; exact τ.2.1)).elim
    · exact (h12' (hk1.trans hk2.symm)).elim
  obtain ⟨w, hw_mem, hwj, hwk⟩ := hw_ex
  have vert_pos (v : Fin n) (hv : v < j ∨ k < v) : 0 < signedArea3 (poly v) (poly j) (poly k) :=
    hv.elim (fun h ↦ signedArea3_pos_of_lt hpoly h hjk)
      (fun h ↦ by rw [signedArea3_rotate_twice]; exact signedArea3_pos_of_lt hpoly hjk h)
  have vert_neg (v : Fin n) (hjv : j < v) (hvk : v < k) :
      signedArea3 (poly v) (poly j) (poly k) < 0 := by
    have hpos := signedArea3_pos_of_lt hpoly hjv hvk
    rw [← signedArea3_rotate (poly j) (poly v) (poly k), signedArea3_swap_12] at hpos; linarith
  have no_mix (u) (hu : u ∈ τ.vertFinset) (v) (hv : v ∈ τ.vertFinset) (hju : j < u) (huk : u < k)
      (hv_out : v < j ∨ k < v) : False := by
    have : τ.1.1 < τ.1.2.1 := τ.2.1; have : τ.1.2.1 < τ.1.2.2 := τ.2.2
    rcases (τ.mem_vertFinset_iff u).mp hu with rfl | rfl | rfl <;>
      rcases (τ.mem_vertFinset_iff v).mp hv with rfl | rfl | rfl <;>
      rcases hv_out with hvj | hkv <;> omega
  have tri_vert : ∀ i : Fin 3, ∃ idx ∈ τ.vertFinset, τ.triVerts poly i = poly idx := fun i ↦ by
    fin_cases i <;> exact ⟨_, (τ.mem_vertFinset_iff _).mpr (by simp), rfl⟩
  by_cases hw_in : j < w ∧ w < k
  · refine Or.inr ⟨fun x hx ↦ ?_, w, hw_mem, by rw [arealFun_def]; exact vert_neg w hw_in.1 hw_in.2⟩
    rw [arealFun_def]; suffices 0 ≤ (-1) * signedArea3 x.1 (poly j) (poly k) by linarith
    refine signedArea3_sign_of_convexHull (-1) ?_ hx
    rintro _ ⟨i, rfl⟩; obtain ⟨idx, hidx_mem, hidx_eq⟩ := tri_vert i; rw [hidx_eq]
    by_cases hvj : idx = j; · subst hvj; simp
    by_cases hvk : idx = k; · subst hvk; simp
    rcases lt_or_gt_of_ne hvj with h1 | h1
    · exact False.elim (no_mix w hw_mem idx hidx_mem hw_in.1 hw_in.2 (Or.inl h1))
    · rcases lt_or_gt_of_ne hvk with h2 | h2
      · have := vert_neg idx h1 h2; linarith
      · exact False.elim (no_mix w hw_mem idx hidx_mem hw_in.1 hw_in.2 (Or.inr h2))
  · have hw_out : w < j ∨ k < w := (lt_or_gt_of_ne hwj).elim Or.inl fun h1 ↦
      (lt_or_gt_of_ne hwk).elim (fun h2 ↦ (hw_in ⟨h1, h2⟩).elim) Or.inr
    refine Or.inl ⟨fun x hx ↦ ?_, w, hw_mem, by rw [arealFun_def]; exact vert_pos w hw_out⟩
    rw [arealFun_def]; suffices 0 ≤ 1 * signedArea3 x.1 (poly j) (poly k) by linarith
    refine signedArea3_sign_of_convexHull 1 ?_ hx
    rintro _ ⟨i, rfl⟩; obtain ⟨idx, hidx_mem, hidx_eq⟩ := tri_vert i; rw [hidx_eq]
    by_cases hvj : idx = j; · subst hvj; simp
    by_cases hvk : idx = k; · subst hvk; simp
    rcases lt_or_gt_of_ne hvj with h1 | h1
    · simpa using (vert_pos idx (Or.inl h1)).le
    · rcases lt_or_gt_of_ne hvk with h2 | h2
      · exact False.elim (no_mix idx hidx_mem w hw_mem h1 h2 hw_out)
      · simpa using (vert_pos idx (Or.inr h2)).le

/-- Binary entry (`true` for `≥ 0`, `false` for `≤ 0`) of the triangle/chord table for oriented
region `τ` and internal chord `e : ↥δ.chords`. -/
noncomputable def regionChordBit {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (δ : ChordalDecomposition n) (τ : OrientedRegion n) (e : ↥δ.chords) : Bool :=
  @decide (∀ j k : Fin n, StdPair j k → e.1 = s(j, k) →
    ∀ x : poly.hull ℝ, x ∈ τ.subHull poly → 0 ≤ arealFun poly j k x)
    (Classical.propDecidable _)

/-- Binary chord code `↥δ.chords → Bool` of an oriented region `τ : ↥δ.regions` in the
triangle/chord table. -/
noncomputable def regionChordCode {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (δ : ChordalDecomposition n) (τ : ↥δ.regions) (e : ↥δ.chords) : Bool :=
  regionChordBit poly δ τ.1 e
/-- Definitional unfolding of `regionChordCode`. -/
theorem regionChordCode_def {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (δ : ChordalDecomposition n) (τ : ↥δ.regions) :
    regionChordCode poly δ τ = regionChordBit poly δ τ.1 := by rfl
@[simp, grind =] theorem regionChordCode_apply {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (δ : ChordalDecomposition n) (τ : ↥δ.regions) (e : ↥δ.chords) :
    regionChordCode poly δ τ e = regionChordBit poly δ τ.1 e := by rfl

/-- Characterization of `regionChordBit poly δ τ e = true` for `e.1 = s(j, k)` in standard order. -/
theorem regionChordBit_eq_true_iff {n : ℕ} [NeZero n] (poly : Polygon Plane n)
    (δ : ChordalDecomposition n) (τ : OrientedRegion n) (e : ↥δ.chords)
    {j k : Fin n} (hjk : StdPair j k) (he : e.1 = s(j, k)) :
    regionChordBit poly δ τ e = true ↔
      ∀ x : poly.hull ℝ, x ∈ τ.subHull poly → 0 ≤ arealFun poly j k x := by
  rw [regionChordBit, @decide_eq_true_iff _ (Classical.propDecidable _)]
  refine ⟨fun h ↦ h j k hjk he, fun h j' k' hjk' he' ↦ ?_⟩
  rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (stdPair_asymm hjk hjk').elim

/-- Characterization of `regionChordBit poly δ τ e = false` for `τ ∈ δ.regions` and `e.1 = s(j, k)`
in standard order. -/
theorem regionChordBit_eq_false_iff {n : ℕ} [NeZero n] {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {τ : OrientedRegion n} (hτ : τ ∈ δ.regions) (e : ↥δ.chords)
    {j k : Fin n} (hjk : StdPair j k) (he : e.1 = s(j, k)) :
    regionChordBit poly δ τ e = false ↔
      ∀ x : poly.hull ℝ, x ∈ τ.subHull poly → arealFun poly j k x ≤ 0 := by
  rw [← Bool.not_eq_true, regionChordBit_eq_true_iff poly δ τ e hjk he]
  have hlt : j < k := (stdPair_iff_lt_of_mem_chords (he ▸ e.2)).mp hjk
  rcases region_chord_sign_dichotomy hpoly δ hτ hlt (he ▸ e.2) with
    ⟨hpos_all, w, hw, hw_pos⟩ | ⟨hneg_all, w, hw, hw_neg⟩
  · refine ⟨fun h ↦ (h hpos_all).elim, fun hle ↦ ?_⟩
    linarith [hle ⟨poly w, poly.apply_mem_hull ℝ w⟩
      ((τ.mem_subHull_iff poly).mpr ((vertex_mem_region_hull_iff hpoly τ w).mpr hw)), hw_pos]
  · refine ⟨fun _ ↦ hneg_all, fun _ hge ↦ ?_⟩
    linarith [hge ⟨poly w, poly.apply_mem_hull ℝ w⟩
      ((τ.mem_subHull_iff poly).mpr ((vertex_mem_region_hull_iff hpoly τ w).mpr hw)), hw_neg]

/-- Distinct oriented regions of `δ` receive distinct binary chord codes in the triangle/chord
table. -/
theorem regionChordCode_injective {n : ℕ} [NeZero n] {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    Function.Injective (regionChordCode poly δ) := by
  intro τ₁ τ₂ hcode; by_contra hne
  obtain ⟨j, k, hjk_lt, he_mem, hsep⟩ :=
    exists_separating_chord_of_ne hpoly δ τ₁.2 τ₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hjk : StdPair j k := (stdPair_iff_lt_of_mem_chords he_mem).mpr hjk_lt
  let e : ↥δ.chords := ⟨s(j, k), he_mem⟩
  have hbit := congrFun hcode e; simp only [regionChordCode_apply] at hbit
  rcases hsep with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩
  · rw [(regionChordBit_eq_true_iff poly δ τ₁.1 e hjk rfl).mpr
        (fun x hx ↦ arealFun_def .. ▸ hs₁ x.1 hx),
      (regionChordBit_eq_false_iff hpoly δ τ₂.2 e hjk rfl).mpr
        (fun x hx ↦ arealFun_def .. ▸ hs₂ x.1 hx)] at hbit
    exact Bool.noConfusion hbit
  · rw [(regionChordBit_eq_false_iff hpoly δ τ₁.2 e hjk rfl).mpr
        (fun x hx ↦ arealFun_def .. ▸ hs₁ x.1 hx),
      (regionChordBit_eq_true_iff poly δ τ₂.1 e hjk rfl).mpr
        (fun x hx ↦ arealFun_def .. ▸ hs₂ x.1 hx)] at hbit
    exact Bool.noConfusion hbit

/-! ### Regional Areal Kets, Recursive Patching (`\bigodot`), and Chordal Coordinates -/

/-- Real-valued simplicial areal coordinate of `a : poly.hull ℝ` with respect to `v : Fin n` on
oriented region `τ` (`0` when `v ∉ τ.vertFinset`). -/
noncomputable def regionCoordReal {n : ℕ} (poly : Polygon Plane n) (τ : OrientedRegion n)
    (v : Fin n) (a : poly.hull ℝ) : ℝ :=
  if v = τ.1.1 then triangleArealCoord (τ.triVerts poly) 0 a.1
  else if v = τ.1.2.1 then triangleArealCoord (τ.triVerts poly) 1 a.1
  else if v = τ.1.2.2 then triangleArealCoord (τ.triVerts poly) 2 a.1
  else 0
/-- Definitional unfolding of `regionCoordReal`. -/
theorem regionCoordReal_def {n : ℕ} (poly : Polygon Plane n) (τ : OrientedRegion n)
    (v : Fin n) (a : poly.hull ℝ) :
    regionCoordReal poly τ v a =
      if v = τ.1.1 then triangleArealCoord (τ.triVerts poly) 0 a.1
      else if v = τ.1.2.1 then triangleArealCoord (τ.triVerts poly) 1 a.1
      else if v = τ.1.2.2 then triangleArealCoord (τ.triVerts poly) 2 a.1
      else 0 := by rfl

/-- Vanishing of `regionCoordReal` at vertices `v ∉ τ.vertFinset`. -/
theorem regionCoordReal_of_notMem {n : ℕ} (poly : Polygon Plane n) (τ : OrientedRegion n)
    {v : Fin n} (hv : v ∉ τ.vertFinset) (a : poly.hull ℝ) :
    regionCoordReal poly τ v a = 0 := by
  rw [OrientedRegion.mem_vertFinset_iff, not_or, not_or] at hv
  simp [regionCoordReal, hv.1, hv.2.1, hv.2.2]

private lemma sum_over_region_verts {n : ℕ} {M : Type*} [AddCommMonoid M] (τ : OrientedRegion n)
    (f : Fin n → M) (hzero : ∀ v ∉ τ.vertFinset, f v = 0) :
    ∑ v : Fin n, f v = f τ.1.1 + f τ.1.2.1 + f τ.1.2.2 := by
  have h12 := ne_of_lt τ.2.1; have h23 := ne_of_lt τ.2.2; have h13 := ne_of_lt (τ.2.1.trans τ.2.2)
  rw [← sum_subset (subset_univ τ.vertFinset) (fun v _ hv ↦ hzero v hv),
    show τ.vertFinset = insert τ.1.1 {τ.1.2.1, τ.1.2.2} from by
      ext v; simp [OrientedRegion.mem_vertFinset_iff],
    sum_insert (by simp [h12, h13]), sum_pair h23, add_assoc]

/-- Partition-of-unity sum for `regionCoordReal` across `Fin n`. -/
theorem sum_regionCoordReal {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n)
    (a : poly.hull ℝ) : ∑ v : Fin n, regionCoordReal poly τ v a = 1 := by
  have h12 := ne_of_lt τ.2.1; have h23 := ne_of_lt τ.2.2; have h13 := ne_of_lt (τ.2.1.trans τ.2.2)
  rw [sum_over_region_verts τ _ (fun v hv ↦ regionCoordReal_of_notMem poly τ hv a)]
  have h := sum_triangleArealCoord (τ.signedArea_pos hpoly) a.1; rw [Fin.sum_univ_three] at h
  simpa [regionCoordReal, h12, h12.symm, h23, h23.symm, h13, h13.symm] using h

/-- Linear precision for `regionCoordReal` across `Fin n`. -/
theorem sum_regionCoordReal_smul {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n)
    (a : poly.hull ℝ) : ∑ v : Fin n, regionCoordReal poly τ v a • poly v = a.1 := by
  have h12 := ne_of_lt τ.2.1; have h23 := ne_of_lt τ.2.2; have h13 := ne_of_lt (τ.2.1.trans τ.2.2)
  rw [sum_over_region_verts τ _ (fun v hv ↦ by simp [regionCoordReal_of_notMem poly τ hv a])]
  have h := sum_triangleArealCoord_smul (τ.signedArea_pos hpoly) a.1; rw [Fin.sum_univ_three] at h
  simpa [regionCoordReal, OrientedRegion.triVerts, h12, h12.symm, h23, h23.symm, h13, h13.symm]
    using h

/-- On `τ.subHull poly`, every `regionCoordReal` value belongs to `unitInterval`. -/
theorem regionCoordReal_mem_unitInterval {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {τ : OrientedRegion n}
    {a : poly.hull ℝ} (ha : a ∈ τ.subHull poly) (v : Fin n) :
    regionCoordReal poly τ v a ∈ unitInterval := by
  rw [regionCoordReal_def]; split_ifs <;>
    first | exact triangleArealCoord_mem_unitInterval (τ.signedArea_pos hpoly) ha _ |
            exact unitInterval.zero_mem

/-- Unit-interval regional ket $|\mathbf{v}\rangle_\tau : \Pi \to I$ supported on `τ.subHull`. -/
noncomputable def ketRegion {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n)
    (v : Fin n) (a : poly.hull ℝ) : unitInterval :=
  @dite _ (a ∈ τ.subHull poly) (Classical.propDecidable _)
    (fun ha ↦ ⟨regionCoordReal poly τ v a, regionCoordReal_mem_unitInterval hpoly ha v⟩)
    (fun _ ↦ 0)
/-- Coerced value of `ketRegion` on `τ.subHull poly`. -/
@[simp] theorem coe_ketRegion_of_mem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n) (v : Fin n)
    {a : poly.hull ℝ} (ha : a ∈ τ.subHull poly) :
    (ketRegion poly hpoly τ v a : ℝ) = regionCoordReal poly τ v a := by
  rw [ketRegion, dite_eq_left_of_eq_true (eq_true ha)]
/-- Vanishing of `ketRegion` outside `τ.subHull poly`. -/
@[simp] theorem ketRegion_of_notMem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n) (v : Fin n)
    {a : poly.hull ℝ} (ha : a ∉ τ.subHull poly) :
    ketRegion poly hpoly τ v a = 0 := by
  rw [ketRegion, dite_eq_right_of_eq_false (eq_false ha)]

private lemma regionCoordReal_vertex_of_mem {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {τ : OrientedRegion n}
    {v i : Fin n} (hi : i ∈ τ.vertFinset) :
    regionCoordReal poly τ v ⟨poly i, poly.apply_mem_hull ℝ i⟩ = if i = v then 1 else 0 := by
  have h12 := ne_of_lt τ.2.1; have h23 := ne_of_lt τ.2.2; have h13 := ne_of_lt (τ.2.1.trans τ.2.2)
  have hv := triangleArealCoord_vertex (τ.signedArea_pos hpoly)
  rw [regionCoordReal_def]; rcases (τ.mem_vertFinset_iff i).mp hi with rfl | rfl | rfl
  · change (if v = τ.1.1 then triangleArealCoord (τ.triVerts poly) 0 (τ.triVerts poly 0)
      else if v = τ.1.2.1 then triangleArealCoord (τ.triVerts poly) 1 (τ.triVerts poly 0)
      else if v = τ.1.2.2 then triangleArealCoord (τ.triVerts poly) 2 (τ.triVerts poly 0)
      else 0) = _
    rw [hv 0 0, hv 1 0, hv 2 0]; by_cases h : v = τ.1.1 <;> simp [h, Ne.symm]
  · change (if v = τ.1.1 then triangleArealCoord (τ.triVerts poly) 0 (τ.triVerts poly 1)
      else if v = τ.1.2.1 then triangleArealCoord (τ.triVerts poly) 1 (τ.triVerts poly 1)
      else if v = τ.1.2.2 then triangleArealCoord (τ.triVerts poly) 2 (τ.triVerts poly 1)
      else 0) = _
    rw [hv 0 1, hv 1 1, hv 2 1]; by_cases h : v = τ.1.2.1 <;> simp [h, h12.symm, Ne.symm]
  · change (if v = τ.1.1 then triangleArealCoord (τ.triVerts poly) 0 (τ.triVerts poly 2)
      else if v = τ.1.2.1 then triangleArealCoord (τ.triVerts poly) 1 (τ.triVerts poly 2)
      else if v = τ.1.2.2 then triangleArealCoord (τ.triVerts poly) 2 (τ.triVerts poly 2)
      else 0) = _
    rw [hv 0 2, hv 1 2, hv 2 2]
    by_cases h : v = τ.1.2.2 <;> simp [h, h13.symm, h23.symm, Ne.symm]

/-- Kronecker-delta evaluation of `ketRegion` at polygon vertices `poly i`. -/
theorem coe_ketRegion_vertex {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (τ : OrientedRegion n)
    (v i : Fin n) :
    (ketRegion poly hpoly τ v ⟨poly i, poly.apply_mem_hull ℝ i⟩ : ℝ) =
      if i = v ∧ i ∈ τ.vertFinset then 1 else 0 := by
  have hiff := vertex_mem_region_hull_iff hpoly τ i
  by_cases hi : i ∈ τ.vertFinset
  · rw [coe_ketRegion_of_mem poly hpoly τ v (hiff.mpr hi),
      regionCoordReal_vertex_of_mem hpoly hi]; simp [hi]
  · rw [ketRegion_of_notMem poly hpoly τ v (hiff.not.mpr hi)]; simp [hi]

private lemma signedArea3_sum_smul_first {n : ℕ} (w : Fin n → ℝ) (hw : ∑ i : Fin n, w i = 1)
    (p : Fin n → Plane) (u v : Plane) :
    signedArea3 (∑ i : Fin n, w i • p i) u v = ∑ i : Fin n, w i * signedArea3 (p i) u v := by
  rw [signedArea3_eq_laplace_row0]
  set c₀ := (Matrix.of fun i j : Fin 2 ↦ ![u, v] i j).det
  have hc0 : c₀ = ∑ i : Fin n, w i * c₀ := by rw [← sum_mul, hw, one_mul]
  have hp : ∀ k : Fin 2, (∑ i : Fin n, w i • p i) k = ∑ i : Fin n, w i * p i k := fun k ↦ by
    rw [← WithLp.ofLp_sum (p := 2)]; simp [Finset.sum_apply]
  rw [hp 0, hp 1, hc0, sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_; rw [signedArea3_eq_laplace_row0]; ring

private lemma regionCoordReal_zero_off_chord {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {σ : OrientedRegion n}
    {a : poly.hull ℝ} (ha : a ∈ σ.subHull poly) {j k : Fin n} (hjk : j < k)
    (hz : signedArea3 a.1 (poly j) (poly k) = 0)
    (hsign : (∀ x ∈ σ.hull poly, 0 ≤ signedArea3 x (poly j) (poly k)) ∨
      (∀ x ∈ σ.hull poly, signedArea3 x (poly j) (poly k) ≤ 0))
    {v : Fin n} (hvj : v ≠ j) (hvk : v ≠ k) : regionCoordReal poly σ v a = 0 := by
  have hzero_sum : ∑ i : Fin n,
      regionCoordReal poly σ i a * signedArea3 (poly i) (poly j) (poly k) = 0 := by
    rw [← signedArea3_sum_smul_first _ (sum_regionCoordReal hpoly σ a),
      sum_regionCoordReal_smul hpoly σ a, hz]
  have hterm : ∀ s : ℝ, (∀ x ∈ σ.hull poly, 0 ≤ s * signedArea3 x (poly j) (poly k)) →
      s * (regionCoordReal poly σ v a * signedArea3 (poly v) (poly j) (poly k)) = 0 := fun s hs ↦ by
    have hsum : ∑ i : Fin n,
        regionCoordReal poly σ i a * (s * signedArea3 (poly i) (poly j) (poly k)) = 0 := by
      have : (∑ i : Fin n, regionCoordReal poly σ i a *
          (s * signedArea3 (poly i) (poly j) (poly k))) =
          s * ∑ i : Fin n, regionCoordReal poly σ i a * signedArea3 (poly i) (poly j) (poly k) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
      rw [this, hzero_sum, mul_zero]
    rw [← mul_left_comm]
    refine (sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).mp hsum v (mem_univ v)
    by_cases hi : i ∈ σ.vertFinset
    · exact mul_nonneg (regionCoordReal_mem_unitInterval hpoly ha i).1
        (hs _ ((vertex_mem_region_hull_iff hpoly σ i).mpr hi))
    · rw [regionCoordReal_of_notMem poly σ hi a, zero_mul]
  have ht : regionCoordReal poly σ v a * signedArea3 (poly v) (poly j) (poly k) = 0 :=
    hsign.elim (fun h ↦ by simpa using hterm 1 fun x hx ↦ by simpa using h x hx)
      (fun h ↦ by
        have h1 := hterm (-1) fun x hx ↦ by linarith [h x hx]
        linarith)
  exact (mul_eq_zero.mp ht).resolve_right (signedArea3_ne_zero_of_pairwise_ne hpoly hvj hjk.ne hvk)

private lemma sum_eq_pair_of_ne {n : ℕ} {M : Type*} [AddCommMonoid M] {j k : Fin n} (hjk : j ≠ k)
    (f : Fin n → M) (hf : ∀ u, u ≠ j → u ≠ k → f u = 0) : ∑ u : Fin n, f u = f j + f k := by
  rw [← sum_subset (subset_univ ({j, k} : Finset (Fin n))), sum_pair hjk]
  intro u _ hu; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; exact hf u hu.1 hu.2

/-- Overlap agreement: any two regions `σ₁, σ₂ ∈ δ.regions` containing `a` assign the same
`regionCoordReal` weight to every vertex `v : Fin n`. -/
theorem regionCoordReal_eq_of_mem_inter {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {σ₁ σ₂ : OrientedRegion n} (hσ₁ : σ₁ ∈ δ.regions) (hσ₂ : σ₂ ∈ δ.regions)
    {a : poly.hull ℝ} (ha : a ∈ σ₁.subHull poly ∩ σ₂.subHull poly) (v : Fin n) :
    regionCoordReal poly σ₁ v a = regionCoordReal poly σ₂ v a := by
  by_cases hne : σ₁ = σ₂; · subst hne; rfl
  obtain ⟨j, k, hjk, _, hsep⟩ := exists_separating_chord_of_ne hpoly δ hσ₁ hσ₂ hne
  have hz : signedArea3 a.1 (poly j) (poly k) = 0 := by
    rcases hsep with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;> linarith [hs₁ a.1 ha.1, hs₂ a.1 ha.2]
  have hoff₁ : ∀ u, u ≠ j → u ≠ k → regionCoordReal poly σ₁ u a = 0 := fun u ↦
    regionCoordReal_zero_off_chord hpoly ha.1 hjk hz (hsep.elim (Or.inl ·.1) (Or.inr ·.1))
  have hoff₂ : ∀ u, u ≠ j → u ≠ k → regionCoordReal poly σ₂ u a = 0 := fun u ↦
    regionCoordReal_zero_off_chord hpoly ha.2 hjk hz (hsep.elim (Or.inr ·.2) (Or.inl ·.2))
  have h1_sum := (sum_eq_pair_of_ne hjk.ne _ hoff₁).symm.trans (sum_regionCoordReal hpoly σ₁ a)
  have h2_sum := (sum_eq_pair_of_ne hjk.ne _ hoff₂).symm.trans (sum_regionCoordReal hpoly σ₂ a)
  have h1_smul := (sum_eq_pair_of_ne hjk.ne (fun u ↦ regionCoordReal poly σ₁ u a • poly u)
    fun u h1 h2 ↦ by rw [hoff₁ u h1 h2, zero_smul]).symm.trans (sum_regionCoordReal_smul hpoly σ₁ a)
  have h2_smul := (sum_eq_pair_of_ne hjk.ne (fun u ↦ regionCoordReal poly σ₂ u a • poly u)
    fun u h1 h2 ↦ by rw [hoff₂ u h1 h2, zero_smul]).symm.trans (sum_regionCoordReal_smul hpoly σ₂ a)
  have hdiff : (regionCoordReal poly σ₁ j a - regionCoordReal poly σ₂ j a) •
      (poly j - poly k) = 0 := by
    have heq := h1_smul.trans h2_smul.symm
    have h1k : regionCoordReal poly σ₁ k a = 1 - regionCoordReal poly σ₁ j a := by linarith
    have h2k : regionCoordReal poly σ₂ k a = 1 - regionCoordReal poly σ₂ j a := by linarith
    calc (regionCoordReal poly σ₁ j a - regionCoordReal poly σ₂ j a) • (poly j - poly k)
        = (regionCoordReal poly σ₁ j a • poly j + regionCoordReal poly σ₁ k a • poly k) -
          (regionCoordReal poly σ₂ j a • poly j + regionCoordReal poly σ₂ k a • poly k) := by
          rw [h1k, h2k]; module
      _ = 0 := sub_eq_zero.mpr heq
  have hjeq : regionCoordReal poly σ₁ j a = regionCoordReal poly σ₂ j a := sub_eq_zero.mp
    ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (hpoly.injective.ne hjk.ne)))
  by_cases hvj : v = j; · exact hvj ▸ hjeq
  by_cases hvk : v = k; · subst hvk; linarith
  rw [hoff₁ v hvj hvk, hoff₂ v hvj hvk]

/-- Overlap agreement for `ketRegion` on `σ₁.subHull poly ∩ σ₂.subHull poly`. -/
theorem ketRegion_eq_of_mem_inter {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {σ₁ σ₂ : OrientedRegion n} (hσ₁ : σ₁ ∈ δ.regions) (hσ₂ : σ₂ ∈ δ.regions)
    {a : poly.hull ℝ} (ha : a ∈ σ₁.subHull poly ∩ σ₂.subHull poly) (v : Fin n) :
    ketRegion poly hpoly σ₁ v a = ketRegion poly hpoly σ₂ v a :=
  Subtype.ext <| by
    rw [coe_ketRegion_of_mem poly hpoly σ₁ v ha.1, coe_ketRegion_of_mem poly hpoly σ₂ v ha.2]
    exact regionCoordReal_eq_of_mem_inter hpoly δ hσ₁ hσ₂ ha v

private def orientedRegionRank {n : ℕ} (τ : OrientedRegion n) : ℕ :=
  (τ.1.1.val * n + τ.1.2.1.val) * n + τ.1.2.2.val

private lemma orientedRegionRank_injective {n : ℕ} :
    Function.Injective (orientedRegionRank (n := n)) := fun τ₁ τ₂ h ↦ by
  have hn : 0 < n := by have := τ₁.1.1.isLt; omega
  have hL : ∀ a b : ℕ, b < n → (a * n + b) % n = b ∧ (a * n + b) / n = a := fun a b hb ↦
    ⟨by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb],
     by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]⟩
  have hc := congrArg (· % n) h; have hab := congrArg (· / n) h
  simp only [orientedRegionRank, (hL _ _ τ₁.1.2.2.isLt).1, (hL _ _ τ₂.1.2.2.isLt).1,
    (hL _ _ τ₁.1.2.2.isLt).2, (hL _ _ τ₂.1.2.2.isLt).2] at hc hab
  have hb := congrArg (· % n) hab; have ha := congrArg (· / n) hab
  simp only [(hL _ _ τ₁.1.2.1.isLt).1, (hL _ _ τ₂.1.2.1.isLt).1,
    (hL _ _ τ₁.1.2.1.isLt).2, (hL _ _ τ₂.1.2.1.isLt).2] at ha hb
  exact Subtype.ext (Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc)))

private def regionSortRel {n : ℕ} {δ : ChordalDecomposition n} (τ₁ τ₂ : ↥δ.regions) : Prop :=
  orientedRegionRank τ₁.1 ≤ orientedRegionRank τ₂.1
private instance instDecidableRelRegionSortRel {n : ℕ} {δ : ChordalDecomposition n} :
    DecidableRel (regionSortRel (δ := δ)) := fun _ _ ↦ inferInstanceAs (Decidable (_ ≤ _))
private instance instIsTransRegionSortRel {n : ℕ} {δ : ChordalDecomposition n} :
    IsTrans ↥δ.regions regionSortRel := ⟨fun _ _ _ ↦ Nat.le_trans⟩
private instance instAntisymmRegionSortRel {n : ℕ} {δ : ChordalDecomposition n} :
    Std.Antisymm (regionSortRel (δ := δ)) :=
  ⟨fun _ _ h₁ h₂ ↦ Subtype.ext (orientedRegionRank_injective (Nat.le_antisymm h₁ h₂))⟩
private instance instTotalRegionSortRel {n : ℕ} {δ : ChordalDecomposition n} :
    Std.Total (regionSortRel (δ := δ)) := ⟨fun _ _ ↦ Nat.le_total _ _⟩

private noncomputable def foldRegionOdotReal {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) : List ↥δ.regions → poly.hull ℝ → ℝ
  | [], _ => 0
  | τ :: L, a => foldRegionOdotReal poly hpoly δ v L a +
      (charUnit (τ.1.subHull poly) a : ℝ) * (ketRegion poly hpoly τ.1 v a : ℝ) -
      (charUnit (τ.1.subHull poly ∩ ⋃ σ ∈ L, σ.1.subHull poly) a : ℝ) *
        (ketRegion poly hpoly τ.1 v a : ℝ)

private lemma foldRegionOdotReal_eval {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (L : List ↥δ.regions) (a : poly.hull ℝ) :
    ((∀ σ ∈ L, a ∉ σ.1.subHull poly) → foldRegionOdotReal poly hpoly δ v L a = 0) ∧
      (∀ σ ∈ L, a ∈ σ.1.subHull poly →
        foldRegionOdotReal poly hpoly δ v L a = regionCoordReal poly σ.1 v a) := by
  induction L with
  | nil => simp [foldRegionOdotReal]
  | cons τ L ih =>
    dsimp only [foldRegionOdotReal]
    by_cases haτ : a ∈ τ.1.subHull poly
    · rw [charUnit_of_mem haτ, coe_ketRegion_of_mem poly hpoly τ.1 v haτ]
      simp only [Set.Icc.coe_one, one_mul]
      by_cases hex : ∃ ρ ∈ L, a ∈ ρ.1.subHull poly
      · obtain ⟨ρ, hρL, haρ⟩ := hex
        rw [charUnit_of_mem (by exact ⟨haτ, Set.mem_iUnion₂.mpr ⟨ρ, hρL, haρ⟩⟩)]
        simp only [Set.Icc.coe_one, one_mul, add_sub_cancel_right]
        exact ⟨fun hall ↦ (hall τ List.mem_cons_self haτ).elim, fun σ hσ haσ ↦
          (ih.2 ρ hρL haρ).trans (regionCoordReal_eq_of_mem_inter hpoly δ ρ.2 σ.2 ⟨haρ, haσ⟩ v)⟩
      · push Not at hex
        have hnot : a ∉ τ.1.subHull poly ∩ ⋃ σ ∈ L, σ.1.subHull poly := fun h ↦ by
          obtain ⟨ρ, hρL, haρ⟩ := Set.mem_iUnion₂.mp h.2; exact hex ρ hρL haρ
        rw [ih.1 hex, charUnit_of_notMem hnot]
        simp only [Set.Icc.coe_zero, zero_mul, zero_add, sub_zero]
        exact ⟨fun hall ↦ (hall τ List.mem_cons_self haτ).elim, fun σ hσ haσ ↦
          (List.mem_cons.mp hσ).elim (fun he ↦ he ▸ rfl) (fun hσL ↦ (hex σ hσL haσ).elim)⟩
    · rw [charUnit_of_notMem haτ, charUnit_of_notMem (by exact fun h ↦ haτ h.1)]
      simp only [Set.Icc.coe_zero, zero_mul, add_zero, sub_zero]
      exact ⟨fun hall ↦ ih.1 fun σ hσ ↦ hall σ (List.mem_cons_of_mem _ hσ), fun σ hσ haσ ↦
        (List.mem_cons.mp hσ).elim (fun he ↦ (haτ (he ▸ haσ)).elim) (fun hσL ↦ ih.2 σ hσL haσ)⟩

private lemma foldRegionOdotReal_mem_unitInterval {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (L : List ↥δ.regions) (a : poly.hull ℝ) :
    foldRegionOdotReal poly hpoly δ v L a ∈ unitInterval := by
  by_cases hex : ∃ σ ∈ L, a ∈ σ.1.subHull poly
  · obtain ⟨σ, hσ, haσ⟩ := hex; rw [(foldRegionOdotReal_eval poly hpoly δ v L a).2 σ hσ haσ]
    exact regionCoordReal_mem_unitInterval hpoly haσ v
  · push Not at hex
    rw [(foldRegionOdotReal_eval poly hpoly δ v L a).1 hex]; exact unitInterval.zero_mem

private lemma foldRegionOdotReal_congr_mem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) {L₁ L₂ : List ↥δ.regions} (hmem : ∀ σ, σ ∈ L₁ ↔ σ ∈ L₂) (a : poly.hull ℝ) :
    foldRegionOdotReal poly hpoly δ v L₁ a = foldRegionOdotReal poly hpoly δ v L₂ a := by
  by_cases hex : ∃ σ ∈ L₁, a ∈ σ.1.subHull poly
  · obtain ⟨σ, hσ, haσ⟩ := hex
    rw [(foldRegionOdotReal_eval poly hpoly δ v L₁ a).2 σ hσ haσ,
      (foldRegionOdotReal_eval poly hpoly δ v L₂ a).2 σ ((hmem σ).mp hσ) haσ]
  · push Not at hex
    rw [(foldRegionOdotReal_eval poly hpoly δ v L₁ a).1 hex,
      (foldRegionOdotReal_eval poly hpoly δ v L₂ a).1 fun σ hσ ↦ hex σ ((hmem σ).mpr hσ)]

/-- Recursive region-patching operator $\bigodot_{\sigma \in S} \mathds{1}_\sigma \cdot
|\mathbf{v}\rangle_\sigma$ in $I^\Pi$ via sorted-list inclusion-exclusion. -/
noncomputable def regionOdot {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (S : Finset ↥δ.regions) (a : poly.hull ℝ) : unitInterval :=
  ⟨foldRegionOdotReal poly hpoly δ v (S.sort regionSortRel) a,
    foldRegionOdotReal_mem_unitInterval poly hpoly δ v (S.sort regionSortRel) a⟩

/-- Base case $\bigodot_{\sigma \in \varnothing} \mathds{1}_\sigma \cdot |\mathbf{v}\rangle_\sigma
= 0$ in `poly.hull ℝ → unitInterval`. -/
@[simp] theorem regionOdot_empty {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) : regionOdot poly hpoly δ v ∅ = 0 := by
  funext a; apply Subtype.ext; simp [regionOdot, foldRegionOdotReal]

/-- Recursive step equation for `regionOdot` on `insert τ S` in `ℝ`. -/
theorem coe_regionOdot_insert {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (S : Finset ↥δ.regions) (τ : ↥δ.regions) (a : poly.hull ℝ) :
    (regionOdot poly hpoly δ v (insert τ S) a : ℝ) =
      (regionOdot poly hpoly δ v S a : ℝ) +
        (charUnit (τ.1.subHull poly) a : ℝ) * (ketRegion poly hpoly τ.1 v a : ℝ) -
        (charUnit (τ.1.subHull poly ∩ ⋃ σ ∈ S, σ.1.subHull poly) a : ℝ) *
          (ketRegion poly hpoly τ.1 v a : ℝ) := by
  change foldRegionOdotReal poly hpoly δ v ((insert τ S).sort regionSortRel) a = _
  rw [foldRegionOdotReal_congr_mem poly hpoly δ v (L₂ := τ :: S.sort regionSortRel) (by simp)]
  dsimp only [foldRegionOdotReal]; rw [show (⋃ σ ∈ S.sort regionSortRel, σ.1.subHull poly) =
    ⋃ σ ∈ S, σ.1.subHull poly from by ext x; simp]; rfl

/-- Closed-form evaluation of `regionOdot` when `a ∈ σ.1.subHull poly` for some `σ ∈ S`. -/
theorem coe_regionOdot_of_mem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) {S : Finset ↥δ.regions} {σ : ↥δ.regions} (hσ : σ ∈ S)
    {a : poly.hull ℝ} (ha : a ∈ σ.1.subHull poly) :
    (regionOdot poly hpoly δ v S a : ℝ) = regionCoordReal poly σ.1 v a :=
  (foldRegionOdotReal_eval poly hpoly δ v (S.sort regionSortRel) a).2 σ
    ((mem_sort regionSortRel).mpr hσ) ha

/-- Vanishing of `regionOdot` when `a` lies outside every `σ ∈ S`. -/
theorem regionOdot_of_forall_notMem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) {S : Finset ↥δ.regions} {a : poly.hull ℝ}
    (ha : ∀ σ ∈ S, a ∉ σ.1.subHull poly) : regionOdot poly hpoly δ v S a = 0 :=
  Subtype.ext <| (foldRegionOdotReal_eval poly hpoly δ v (S.sort regionSortRel) a).1
    fun σ hσ ↦ ha σ ((mem_sort regionSortRel).mp hσ)

/-- Singleton base case `k = 1` at vertex `poly v` when `v ∈ τ.1.vertFinset`. -/
theorem regionOdot_singleton_vertex_eq_one {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) {τ : ↥δ.regions} (hv : v ∈ τ.1.vertFinset) :
    regionOdot poly hpoly δ v {τ} ⟨poly v, poly.apply_mem_hull ℝ v⟩ = 1 := by
  apply Subtype.ext
  have hmem : (⟨poly v, poly.apply_mem_hull ℝ v⟩ : poly.hull ℝ) ∈ τ.1.subHull poly :=
    (vertex_mem_region_hull_iff hpoly τ.1 v).mpr hv
  rw [coe_regionOdot_of_mem poly hpoly δ v (mem_singleton_self τ) hmem]
  have hkv := coe_ketRegion_vertex poly hpoly τ.1 v v
  rw [coe_ketRegion_of_mem poly hpoly τ.1 v hmem] at hkv; simpa [hv] using hkv

/-- Invariance of `regionOdot` under inserting `τ` when `a ∉ τ.1.subHull poly`. -/
theorem regionOdot_insert_eq_of_notMem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (S : Finset ↥δ.regions) (τ : ↥δ.regions) {a : poly.hull ℝ}
    (ha : a ∉ τ.1.subHull poly) :
    regionOdot poly hpoly δ v (insert τ S) a = regionOdot poly hpoly δ v S a := Subtype.ext <| by
  rw [coe_regionOdot_insert, charUnit_of_notMem ha, charUnit_of_notMem (by exact fun h ↦ ha h.1)]
  simp

/-- Invariance of `regionOdot` under inserting `τ` when `(ketRegion poly hpoly τ.1 v a : ℝ) = 0`. -/
theorem regionOdot_insert_eq_of_ketRegion_eq_zero {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (S : Finset ↥δ.regions) (τ : ↥δ.regions) {a : poly.hull ℝ}
    (hz : (ketRegion poly hpoly τ.1 v a : ℝ) = 0) :
    regionOdot poly hpoly δ v (insert τ S) a = regionOdot poly hpoly δ v S a :=
  Subtype.ext <| by rw [coe_regionOdot_insert, hz]; ring

/-- Invariance of `regionOdot` under inserting `τ` when `regionCoordReal poly τ.1 v a = 0`. -/
theorem regionOdot_insert_eq_of_regionCoordReal_eq_zero {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) (S : Finset ↥δ.regions) (τ : ↥δ.regions) {a : poly.hull ℝ}
    (hz : regionCoordReal poly τ.1 v a = 0) :
    regionOdot poly hpoly δ v (insert τ S) a = regionOdot poly hpoly δ v S a :=
  regionOdot_insert_eq_of_ketRegion_eq_zero poly hpoly δ v S τ <| by
    by_cases ha : a ∈ τ.1.subHull poly <;> simp [ha, hz]

/-- Invariance of `regionOdot` under inserting `τ` into a nonempty `S` when `a` lies in every
region of `insert τ S`. -/
theorem regionOdot_insert_eq_of_forall_mem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) {S : Finset ↥δ.regions} (hS : S.Nonempty) (τ : ↥δ.regions) {a : poly.hull ℝ}
    (hall : ∀ ρ ∈ insert τ S, a ∈ ρ.1.subHull poly) :
    regionOdot poly hpoly δ v (insert τ S) a = regionOdot poly hpoly δ v S a := Subtype.ext <| by
  obtain ⟨ρ₀, hρ₀⟩ := hS; have haτ := hall τ (mem_insert_self τ S)
  rw [coe_regionOdot_insert, charUnit_of_mem haτ, charUnit_of_mem
    (by exact ⟨haτ, Set.mem_iUnion₂.mpr ⟨ρ₀, hρ₀, hall ρ₀ (mem_insert_of_mem hρ₀)⟩⟩)]; simp

/-- Chordal coordinate function $|\mathbf{v}\rangle_\delta : \Pi \to I$ of a chordal decomposition
`δ` at vertex `v : Fin n`. -/
noncomputable def chordalCoord {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) : poly.hull ℝ → unitInterval :=
  regionOdot poly hpoly δ v (Finset.univ.filter fun τ : ↥δ.regions ↦ v ∈ τ.1.vertFinset)
/-- Definitional unfolding of `chordalCoord`. -/
theorem chordalCoord_def {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v : Fin n) :
    chordalCoord poly hpoly δ v =
      regionOdot poly hpoly δ v (Finset.univ.filter fun τ : ↥δ.regions ↦ v ∈ τ.1.vertFinset) := by
  rfl

/-- Local simplicial agreement: on every region `τ ∈ δ.regions`, `chordalCoord` coincides with
`regionCoordReal poly τ` across all vertices `v : Fin n`. -/
theorem coe_chordalCoord_eq_regionCoordReal {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {τ : OrientedRegion n} (hτ : τ ∈ δ.regions) {a : poly.hull ℝ} (ha : a ∈ τ.subHull poly)
    (v : Fin n) :
    (chordalCoord poly hpoly δ v a : ℝ) = regionCoordReal poly τ v a := by
  rw [chordalCoord_def]
  let S : Finset ↥δ.regions := Finset.univ.filter fun σ : ↥δ.regions ↦ v ∈ σ.1.vertFinset
  by_cases hv : v ∈ τ.vertFinset
  · exact coe_regionOdot_of_mem poly hpoly δ v
      (mem_filter.mpr ⟨mem_univ (⟨τ, hτ⟩ : ↥δ.regions), hv⟩) ha
  · rw [regionCoordReal_of_notMem poly τ hv a]
    by_cases hex : ∃ σ ∈ S, a ∈ σ.1.subHull poly
    · obtain ⟨σ, hσS, haσ⟩ := hex
      rw [coe_regionOdot_of_mem poly hpoly δ v hσS haσ,
        regionCoordReal_eq_of_mem_inter hpoly δ σ.2 hτ ⟨haσ, ha⟩ v,
        regionCoordReal_of_notMem poly τ hv a]
    · push Not at hex; exact congrArg Subtype.val (regionOdot_of_forall_notMem poly hpoly δ v hex)

/-- Along any chord segment `segment ℝ (poly i) (poly j)` with `s(i, j) ∈ δ.chords`, `chordalCoord`
vanishes at every vertex `v` outside `{i, j}`. -/
theorem chordalCoord_of_mem_chord_segment {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    {i j v : Fin n} (he : s(i, j) ∈ δ.chords) (hvi : v ≠ i) (hvj : v ≠ j)
    {a : poly.hull ℝ} (ha : a.1 ∈ segment ℝ (poly i) (poly j)) :
    chordalCoord poly hpoly δ v a = 0 := by
  obtain ⟨τ, hτ, haτ⟩ := Set.mem_iUnion₂.mp (by rw [← δ.hull_eq_biUnion_regions hpoly]; exact a.2)
  apply Subtype.ext; change (chordalCoord poly hpoly δ v a : ℝ) = 0
  rw [coe_chordalCoord_eq_regionCoordReal poly hpoly δ hτ haτ v]
  have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp (isPolygonChord_iff.mp (δ.isChord _ he)).1
  have hz : signedArea3 a.1 (poly i) (poly j) = 0 := by
    rw [← arealFun_def poly i j a]; exact arealFun_eq_zero_of_mem_segment poly i j ha
  have dich : ∀ {p q : Fin n}, p < q → s(p, q) ∈ δ.chords →
      (∀ x ∈ τ.hull poly, 0 ≤ signedArea3 x (poly p) (poly q)) ∨
        (∀ x ∈ τ.hull poly, signedArea3 x (poly p) (poly q) ≤ 0) := fun hpq hch ↦
    (region_chord_sign_dichotomy hpoly δ hτ hpq hch).elim
      (fun ⟨h1, _⟩ ↦ Or.inl fun x hx ↦ by
        simpa only [arealFun_def] using h1 ⟨x, τ.hull_subset_polygon_hull poly hx⟩ hx)
      (fun ⟨h1, _⟩ ↦ Or.inr fun x hx ↦ by
        simpa only [arealFun_def] using h1 ⟨x, τ.hull_subset_polygon_hull poly hx⟩ hx)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact regionCoordReal_zero_off_chord hpoly haτ hlt hz (dich hlt he) hvi hvj
  · rw [Sym2.eq_swap] at he
    exact regionCoordReal_zero_off_chord hpoly haτ hgt
      (by rw [signedArea3_swap_12, hz, neg_zero]) (dich hgt he) hvj hvi

/-- Kronecker-delta evaluation of `chordalCoord` at polygon vertices `poly i`, proved directly from
the `regionOdot` invariance laws as in the vertex case of the chordal coordinate theorem. -/
theorem coe_chordalCoord_vertex {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (v i : Fin n) :
    (chordalCoord poly hpoly δ v ⟨poly i, poly.apply_mem_hull ℝ i⟩ : ℝ) =
      if i = v then 1 else 0 := by
  rw [chordalCoord_def]; set a : poly.hull ℝ := ⟨poly i, poly.apply_mem_hull ℝ i⟩
  set S := Finset.univ.filter fun τ : ↥δ.regions ↦ v ∈ τ.1.vertFinset
  by_cases hiv : i = v
  · subst hiv
    obtain ⟨τ₀, hτ₀, haτ₀⟩ :=
      Set.mem_iUnion₂.mp (by rw [← δ.hull_eq_biUnion_regions hpoly]; exact a.2)
    have hS_ne : S.Nonempty := ⟨⟨τ₀, hτ₀⟩, mem_filter.mpr
      ⟨mem_univ _, (vertex_mem_region_hull_iff hpoly τ₀ i).mp haτ₀⟩⟩
    suffices ∀ T : Finset ↥δ.regions, T.Nonempty → T ⊆ S → regionOdot poly hpoly δ i T a = 1 by
      simpa using congrArg Subtype.val (this S hS_ne Finset.Subset.rfl)
    intro T hTne hTS
    induction hTne using Finset.Nonempty.cons_induction with
    | singleton τ =>
      exact regionOdot_singleton_vertex_eq_one poly hpoly δ i
        (mem_filter.mp (hTS (mem_singleton_self τ))).2
    | cons τ T _ hne ih =>
      rw [cons_eq_insert] at hTS ⊢
      rw [regionOdot_insert_eq_of_forall_mem poly hpoly δ i hne τ
        (fun ρ hρ ↦ (vertex_mem_region_hull_iff hpoly ρ.1 i).mpr (mem_filter.mp (hTS hρ)).2)]
      exact ih (Finset.Subset.trans (subset_insert τ T) hTS)
  · suffices ∀ T : Finset ↥δ.regions, regionOdot poly hpoly δ v T a = 0 by
      simpa [hiv] using congrArg Subtype.val (this S)
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert τ T _ ih =>
      rw [regionOdot_insert_eq_of_ketRegion_eq_zero poly hpoly δ v T τ
        (by simp [a, coe_ketRegion_vertex, hiv]), ih]

/-- Vector linear precision $\sum_{v \in V} \langle \mathbf{a} | \mathbf{v} \rangle_\delta
\mathbf{v} = \mathbf{a}$ for `chordalCoord`. -/
theorem chordalCoord_linear_precision {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (a : poly.hull ℝ) : ∑ v : Fin n, (chordalCoord poly hpoly δ v a : ℝ) • poly v = a.1 := by
  obtain ⟨τ, hτ, haτ⟩ := Set.mem_iUnion₂.mp (by rw [← δ.hull_eq_biUnion_regions hpoly]; exact a.2)
  simp_rw [coe_chordalCoord_eq_regionCoordReal poly hpoly δ hτ haτ]
  exact sum_regionCoordReal_smul hpoly τ a

/-- Every chordal decomposition `δ` defines a coordinate system `chordalCoord poly hpoly δ` on the
barycentric algebra `poly.hull ℝ`. -/
theorem chordalCoord_isCoordSystem {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    @IsCoordSystem (poly.hull ℝ) (Fin n) _ (Convex.toBarycentricAlgebra (poly.convex_hull ℝ))
      (fun v ↦ ⟨poly v, poly.apply_mem_hull ℝ v⟩) (chordalCoord poly hpoly δ) := by
  rw [isCoordSystem_convex_iff (poly.convex_hull ℝ)]
  intro a; obtain ⟨τ, hτ, haτ⟩ :=
    Set.mem_iUnion₂.mp (by rw [← δ.hull_eq_biUnion_regions hpoly]; exact a.2)
  refine ⟨?_, chordalCoord_linear_precision poly hpoly δ a⟩
  simp_rw [coe_chordalCoord_eq_regionCoordReal poly hpoly δ hτ haτ]
  exact sum_regionCoordReal hpoly τ a

/-- Pointwise partition-of-unity identity $\sum_{v \in V} \langle \mathbf{a} | \mathbf{v}
\rangle_\delta = 1$ for `chordalCoord`, deduced via `IsCoordSystem.sum_eq_one`. -/
theorem chordalCoord_partition_of_unity {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (a : poly.hull ℝ) : ∑ v : Fin n, (chordalCoord poly hpoly δ v a : ℝ) = 1 :=
  @IsCoordSystem.sum_eq_one (poly.hull ℝ) (Fin n) _
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) _
    (chordalCoord poly hpoly δ) (chordalCoord_isCoordSystem poly hpoly δ) a

/-- Functional ket partition-of-unity identity $\sum_{\mathbf{v} \in V} |\mathbf{v}\rangle_\delta =
\mathds{1}_\Pi$ for `chordalCoord`, deduced via `IsCoordSystem.sum_ketReal_eq_charUnit_univ`. -/
theorem sum_ketReal_chordalCoord {n : ℕ} (poly : Polygon Plane n)
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n) :
    (∑ v : Fin n, ketReal (chordalCoord poly hpoly δ) v) =
      fun a ↦ (charUnit (Set.univ : Set (poly.hull ℝ)) a : ℝ) :=
  @IsCoordSystem.sum_ketReal_eq_charUnit_univ (poly.hull ℝ) (Fin n) _
    (Convex.toBarycentricAlgebra (poly.convex_hull ℝ)) _
    (chordalCoord poly hpoly δ) (chordalCoord_isCoordSystem poly hpoly δ)

end Papers.arxiv_2603_08757

end
