module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.PolygonCriterion
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Convex.FanDissection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Face Persistence, Completed Lines, and Projective Holonomy

Formalization of Section 3.2 ("Face persistence and projective transfer") of *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Half-open sides and supporting/exposing lines**: `closedSide`, `halfOpenSide`,
  `IsSupportingLine`, `IsExposingLine`, and affine-invariance lemmas for convex polygon faces.
* **Boundary persistence (`lem:boundary-persistence`)**: `boundary_persistence_vertex`,
  `boundary_persistence_exposingLine`, and `boundary_persistence`.
* **Completed lines and projectivities**: `homogLift`, `homogDir`, `fromHomogProj`, `projLine`,
  `projMap`, `homogMatrixProjEquiv`, `affineEquivToProjEquiv`, `IsFiniteProjPoint`, and
  `projEquiv_fractional_linear`.

All declarations live in `namespace Papers.arxiv_2609_26058` under standard Lean axioms.
-/

@[expose] public section

open scoped ComplexConjugate Pointwise RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2609_26058

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Section 1: Half-Open Sides, Supporting/Exposing Lines, and Face Persistence -/

section SideAndLinePrimitives

/-- The closed side `[poly (i - 1), poly i]` ending at vertex `poly i`. -/
noncomputable def closedSide {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) : Set ℂ :=
  segment ℝ (poly (i - 1)) (poly i)

/-- Definitional unfolding of `closedSide`. -/
theorem closedSide_def {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    closedSide poly i = segment ℝ (poly (i - 1)) (poly i) := rfl

private lemma finRotate_sub_one {N : ℕ} [NeZero N] (i : Fin N) : finRotate N (i - 1) = i := by
  rw [finRotate_apply, sub_add_cancel]

/-- Identification of `closedSide poly i` with `poly.edgeSet ℝ (i - 1)`. -/
theorem closedSide_eq_edgeSet {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    closedSide poly i = poly.edgeSet ℝ (i - 1) := by
  rw [closedSide_def, Polygon.edgeSet, affineSegment_eq_segment, finRotate_sub_one]

/-- Every closed side lies in `poly.hull ℝ`. -/
theorem closedSide_subset_hull {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    closedSide poly i ⊆ poly.hull ℝ := by
  rw [closedSide_eq_edgeSet]; exact poly.edgeSet_subset_hull ℝ (i - 1)

/-- The half-open side `(poly (i - 1), poly i]`, including `poly i` and excluding `poly (i - 1)`. -/
noncomputable def halfOpenSide {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) : Set ℂ :=
  segment ℝ (poly (i - 1)) (poly i) \ {poly (i - 1)}

/-- Definitional unfolding of `halfOpenSide`. -/
theorem halfOpenSide_def {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    halfOpenSide poly i = segment ℝ (poly (i - 1)) (poly i) \ {poly (i - 1)} := rfl

/-- `halfOpenSide poly i` is contained in `closedSide poly i`. -/
theorem halfOpenSide_subset_closedSide {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    halfOpenSide poly i ⊆ closedSide poly i := Set.sdiff_subset

/-- `halfOpenSide poly i` is contained in `poly.hull ℝ`. -/
theorem halfOpenSide_subset_hull {N : ℕ} [NeZero N] (poly : Polygon ℂ N) (i : Fin N) :
    halfOpenSide poly i ⊆ poly.hull ℝ :=
  (halfOpenSide_subset_closedSide poly i).trans (closedSide_subset_hull poly i)

/-- Convex-combination characterization of `halfOpenSide` when `poly (i - 1) ≠ poly i`. -/
theorem mem_halfOpenSide_iff {N : ℕ} [NeZero N] {poly : Polygon ℂ N} {i : Fin N}
    (hne : poly (i - 1) ≠ poly i) {z : ℂ} :
    z ∈ halfOpenSide poly i ↔
      ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ z = β • poly (i - 1) + (1 - β) • poly i := by
  rw [halfOpenSide_def, Set.mem_sdiff, mem_singleton_iff, segment_eq_image']
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hne_start⟩
    refine ⟨1 - t, sub_nonneg.mpr ht.2, ?_, by module⟩
    by_contra hge
    exact hne_start (by simp [show t = 0 by linarith [ht.1]])
  · rintro ⟨β, hβ0, hβ1, rfl⟩
    refine ⟨⟨1 - β, ⟨by linarith, by linarith⟩, by module⟩, fun heq ↦ ?_⟩
    have hdiff : (1 - β) • (poly i - poly (i - 1)) = 0 :=
      (show (1 - β) • (poly i - poly (i - 1)) =
        (β • poly (i - 1) + (1 - β) • poly i) - poly (i - 1) by module).trans
        (sub_eq_zero.mpr heq)
    rcases smul_eq_zero.mp hdiff with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0).symm

/-- Two-coefficient characterization `β • poly (i - 1) + α • poly i` of `halfOpenSide`. -/
theorem mem_halfOpenSide_iff_exists_pos {N : ℕ} [NeZero N] {poly : Polygon ℂ N} {i : Fin N}
    (hne : poly (i - 1) ≠ poly i) {z : ℂ} :
    z ∈ halfOpenSide poly i ↔
      ∃ β α : ℝ, 0 ≤ β ∧ β < 1 ∧ 0 < α ∧ β + α = 1 ∧ z = β • poly (i - 1) + α • poly i := by
  rw [mem_halfOpenSide_iff hne]
  exact ⟨fun ⟨β, h0, h1, hz⟩ ↦ ⟨β, 1 - β, h0, h1, sub_pos.mpr h1, by ring, hz⟩,
    fun ⟨β, α, h0, h1, _, hsum, hz⟩ ↦ ⟨β, h0, h1, by rw [hz, show α = 1 - β by linarith]⟩⟩

/-- When `poly (i - 1) ≠ poly i`, `poly i ∈ halfOpenSide poly i`. -/
theorem apply_mem_halfOpenSide_self {N : ℕ} [NeZero N] {poly : Polygon ℂ N} {i : Fin N}
    (hne : poly (i - 1) ≠ poly i) : poly i ∈ halfOpenSide poly i :=
  (mem_halfOpenSide_iff hne).mpr ⟨0, le_rfl, zero_lt_one, by simp⟩

/-- Every open edge segment lies in the corresponding half-open side. -/
theorem openSegment_subset_halfOpenSide {N : ℕ} [NeZero N] {poly : Polygon ℂ N} {i : Fin N}
    (hne : poly (i - 1) ≠ poly i) :
    openSegment ℝ (poly (i - 1)) (poly i) ⊆ halfOpenSide poly i :=
  fun _ hz ↦ ⟨openSegment_subset_segment ℝ _ _ hz,
    fun heq ↦ hne ((left_mem_openSegment_iff).mp (heq ▸ hz))⟩

/-- A line `L : AffineSubspace ℝ ℂ` supports `P : Set ℂ` if it is 1-dimensional, nonempty, meets
`P`, and `P` lies in a closed half-plane bounded by `L`. -/
def IsSupportingLine (P : Set ℂ) (L : AffineSubspace ℝ ℂ) : Prop :=
  Module.finrank ℝ L.direction = 1 ∧ (L : Set ℂ).Nonempty ∧ ((L : Set ℂ) ∩ P).Nonempty ∧
    ∃ φ : ℂ →ᵃ[ℝ] ℝ, φ.linear ≠ 0 ∧ (∀ x, φ x = 0 ↔ x ∈ L) ∧ ∀ y ∈ P, 0 ≤ φ y

/-- Definitional unfolding of `IsSupportingLine`. -/
theorem isSupportingLine_def (P : Set ℂ) (L : AffineSubspace ℝ ℂ) :
    IsSupportingLine P L ↔
      Module.finrank ℝ L.direction = 1 ∧ (L : Set ℂ).Nonempty ∧ ((L : Set ℂ) ∩ P).Nonempty ∧
        ∃ φ : ℂ →ᵃ[ℝ] ℝ, φ.linear ≠ 0 ∧ (∀ x, φ x = 0 ↔ x ∈ L) ∧ ∀ y ∈ P, 0 ≤ φ y := Iff.rfl

/-- A line `L` exposes `v : ℂ` in `P` if `L` supports `P` and `(L : Set ℂ) ∩ P = {v}`. -/
def IsExposingLine (P : Set ℂ) (L : AffineSubspace ℝ ℂ) (v : ℂ) : Prop :=
  IsSupportingLine P L ∧ ((L : Set ℂ) ∩ P = {v})

/-- Definitional unfolding of `IsExposingLine`. -/
theorem isExposingLine_def (P : Set ℂ) (L : AffineSubspace ℝ ℂ) (v : ℂ) :
    IsExposingLine P L v ↔ IsSupportingLine P L ∧ ((L : Set ℂ) ∩ P = {v}) := Iff.rfl

/-- Every exposing line is a supporting line. -/
theorem IsExposingLine.isSupportingLine {P : Set ℂ} {L : AffineSubspace ℝ ℂ} {v : ℂ}
    (h : IsExposingLine P L v) : IsSupportingLine P L := h.1

/-- An exposed point belongs to the exposing line. -/
theorem IsExposingLine.mem_line {P : Set ℂ} {L : AffineSubspace ℝ ℂ} {v : ℂ}
    (h : IsExposingLine P L v) : v ∈ L :=
  (Set.ext_iff.mp h.2 v |>.mpr (mem_singleton v)).1

/-- An exposed point belongs to `P`. -/
theorem IsExposingLine.mem_set {P : Set ℂ} {L : AffineSubspace ℝ ℂ} {v : ℂ}
    (h : IsExposingLine P L v) : v ∈ P :=
  (Set.ext_iff.mp h.2 v |>.mpr (mem_singleton v)).2

/-- Any point of `P` lying on an exposing line for `v` equals `v`. -/
theorem IsExposingLine.eq_of_mem {P : Set ℂ} {L : AffineSubspace ℝ ℂ} {v x : ℂ}
    (h : IsExposingLine P L v) (hxL : x ∈ L) (hxP : x ∈ P) : x = v :=
  mem_singleton_iff.mp ((Set.ext_iff.mp h.2 x).mp ⟨hxL, hxP⟩)

private noncomputable def pairAreaAffine (a b : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun z ↦ Complex.orientation.areaForm (b - a) (z - a))
    (Complex.orientation.areaForm (b - a)) a fun z ↦ by simp [vadd_eq_add]

private lemma pairAreaAffine_apply (a b z : ℂ) :
    pairAreaAffine a b z = Complex.orientation.areaForm (b - a) (z - a) := rfl

private lemma pairAreaAffine_linear_ne_zero {a b : ℂ} (hab : a ≠ b) :
    (pairAreaAffine a b).linear ≠ 0 := by
  intro h0
  have hrot := Complex.orientation.areaForm_rightAngleRotation_right (b - a)
  have happ := congrArg (fun f : ℂ →ₗ[ℝ] ℝ ↦ f (Complex.orientation.rightAngleRotation (b - a))) h0
  change Complex.orientation.areaForm (b - a) (Complex.orientation.rightAngleRotation (b - a)) = 0
    at happ
  rw [hrot, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at happ
  exact sub_ne_zero.mpr hab.symm happ

private lemma span_singleton_of_areaForm_eq_zero {u w : ℂ} (hu : u ≠ 0)
    (harea : Complex.orientation.areaForm u w = 0) : w ∈ Submodule.span ℝ {u} := by
  by_contra hnot
  have hli : LinearIndependent ℝ ![u, w] := LinearIndependent.pair_iff.mpr fun s t hst ↦ by
    by_cases ht : t = 0
    · subst ht; simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hu, rfl⟩
    · exfalso; apply hnot
      have hw : t • w = t • ((-s / t) • u) := by
        rw [smul_smul, mul_div_cancel₀ _ ht]
        calc t • w = -(s • u) := eq_neg_of_add_eq_zero_right hst
          _ = (-s) • u := (neg_smul s u).symm
      rw [smul_right_injective ℂ ht hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  exact ((Complex.orientation.areaForm_ne_zero_iff_linearIndependent).mpr hli) harea

private lemma pairAreaAffine_eq_zero_iff_mem_affineSpan {a b z : ℂ} (hab : a ≠ b) :
    pairAreaAffine a b z = 0 ↔ z ∈ affineSpan ℝ ({a, b} : Set ℂ) := by
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (span_singleton_of_areaForm_eq_zero (sub_ne_zero.mpr hab.symm) hz)
    have hline : z = AffineMap.lineMap a b t := by
      rw [AffineMap.lineMap_apply_module]
      calc z = a + (z - a) := by abel
        _ = a + t • (b - a) := by rw [← ht]
        _ = (1 - t) • a + t • b := by module
    exact hline ▸ AffineMap.lineMap_mem_affineSpan_pair t a b
  · intro hz
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
    rw [pairAreaAffine_apply, AffineMap.lineMap_apply_module,
      show (1 - t) • a + t • b - a = t • (b - a) by module, map_smul,
      Complex.orientation.areaForm_apply_self, smul_zero]

private lemma finrank_affineSpan_pair {a b : ℂ} (hab : a ≠ b) :
    Module.finrank ℝ (affineSpan ℝ ({a, b} : Set ℂ)).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]; exact finrank_span_singleton (vsub_ne_zero.mpr hab)

/-- An edge line `affineSpan ℝ {poly (j - 1), poly j}` of a strictly positively convex polygon
supports `poly.hull ℝ`. -/
theorem isSupportingLine_edge {N : ℕ} [NeZero N] {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (j : Fin N) :
    IsSupportingLine (poly.hull ℝ) (affineSpan ℝ {poly (j - 1), poly j}) := by
  have hne : poly (j - 1) ≠ poly j := by
    simpa [finRotate_sub_one] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges (j - 1)
  refine ⟨finrank_affineSpan_pair hne, ⟨poly j, right_mem_affineSpan_pair ℝ _ _⟩,
    ⟨poly j, right_mem_affineSpan_pair ℝ _ _, poly.apply_mem_hull ℝ j⟩,
    pairAreaAffine (poly (j - 1)) (poly j), pairAreaAffine_linear_ne_zero hne,
    fun x ↦ pairAreaAffine_eq_zero_iff_mem_affineSpan hne, fun y hy ↦ ?_⟩
  have hmem := Polygon.mem_closedEdgeHalfPlane_iff.mp
    (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hy) (j - 1))
  rw [Polygon.edgeVec_def, finRotate_sub_one, vsub_eq_sub, vsub_eq_sub] at hmem
  exact hmem

/-- Every point in a supporting line intersecting `P` lies in `frontier P`. -/
theorem IsSupportingLine.inter_subset_frontier {P : Set ℂ} {L : AffineSubspace ℝ ℂ}
    (hL : IsSupportingLine P L) : (L : Set ℂ) ∩ P ⊆ frontier P := by
  rcases hL with ⟨_, _, _, φ, hφ_lin, hφ_iff, hφ_nn⟩
  intro x ⟨hxL, hxP⟩
  refine ⟨subset_closure hxP, fun hx_int ↦ ?_⟩
  obtain ⟨v, hv⟩ := Function.ne_iff.mp (show (φ.linear : ℂ → ℝ) ≠ 0 from
    fun h ↦ hφ_lin (LinearMap.ext fun z ↦ congrFun h z))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
  let s : ℝ := if 0 < φ.linear v then -1 else 1
  let δ : ℝ := ε / (2 * ‖v‖)
  have hv_ne : v ≠ 0 := fun h0 ↦ hv (by simp [h0])
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hy_mem : x + (s * δ) • v ∈ P := interior_subset (hball (by
    have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_mul, hs, one_mul, abs_of_pos hδ]
    dsimp [δ]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_pos_iff.mpr hv_ne).ne']
    linarith))
  have hy_nn := hφ_nn _ hy_mem
  rw [show x + (s * δ) • v = ((s * δ) • v) +ᵥ x by rw [vadd_eq_add, add_comm],
    AffineMap.map_vadd, (hφ_iff x).mpr hxL, vadd_eq_add, add_zero, map_smul,
    smul_eq_mul] at hy_nn
  dsimp [s] at hy_nn; split_ifs at hy_nn with hpos
  · nlinarith
  · have hneg : φ.linear v < 0 := lt_of_le_of_ne (not_lt.mp hpos) hv; nlinarith

/-- If an affine equivalence `F : ℂ ≃ᵃ[ℝ] ℂ` satisfies `F '' P ⊆ P`, then
`F '' interior P ⊆ interior P`. -/
theorem mem_interior_affineEquiv {P : Set ℂ} {F : ℂ ≃ᵃ[ℝ] ℂ}
    (hF : F '' P ⊆ P) {x : ℂ} (hx : x ∈ interior P) : F x ∈ interior P :=
  interior_mono hF
    ((F.toContinuousAffineEquiv : ℂ ≃ᴬ[ℝ] ℂ).toHomeomorph.isOpenMap.image_interior_subset
      P (mem_image_of_mem F hx))

/-- Iterates of an invariant affine equivalence preserve `interior P`. -/
theorem mem_interior_iterate_affineEquiv {P : Set ℂ} {F : ℂ ≃ᵃ[ℝ] ℂ}
    (hF : F '' P ⊆ P) (t : ℕ) {x : ℂ} (hx : x ∈ interior P) : F^[t] x ∈ interior P := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact mem_interior_affineEquiv hF (ih hx)

/-- If `x ∈ P` and `F x ∈ frontier P` under an invariant affine equivalence `F`, then
`x ∈ frontier P` (when `P` is closed). -/
theorem mem_frontier_affineEquiv {P : Set ℂ} (hP : IsClosed P) {F : ℂ ≃ᵃ[ℝ] ℂ}
    (hF : F '' P ⊆ P) {x : ℂ} (hxP : x ∈ P) (hFx : F x ∈ frontier P) : x ∈ frontier P :=
  ⟨hP.closure_eq.symm ▸ hxP, fun hx_int ↦ hFx.2 (mem_interior_affineEquiv hF hx_int)⟩

/-- A point of `poly.hull ℝ` that is not a vertex cannot become a vertex under an invariant
affine equivalence `F`. -/
theorem not_mem_vertexSet_affineEquiv {N : ℕ} {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {F : ℂ ≃ᵃ[ℝ] ℂ}
    (hF : F '' poly.hull ℝ ⊆ poly.hull ℝ) {x : ℂ} (hxP : x ∈ poly.hull ℝ)
    (hx_not : x ∉ poly.vertexSet) : F x ∉ poly.vertexSet := by
  rw [← hpoly.extremePoints_hull] at hx_not ⊢
  intro hFx_ext
  have hnot_ext : ¬ (∀ x₁ ∈ poly.hull ℝ, ∀ x₂ ∈ poly.hull ℝ,
      x ∈ openSegment ℝ x₁ x₂ → x₁ = x) := fun h ↦ hx_not (mem_extremePoints_iff_left.mpr ⟨hxP, h⟩)
  push Not at hnot_ext
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_seg, hne⟩ := hnot_ext
  have hFx_seg : F x ∈ openSegment ℝ (F x₁) (F x₂) :=
    (image_openSegment ℝ F.toAffineMap x₁ x₂) ▸ mem_image_of_mem F hx_seg
  exact hne (F.injective ((mem_extremePoints_iff_left.mp hFx_ext).2 (F x₁)
    (hF (mem_image_of_mem F hx₁)) (F x₂) (hF (mem_image_of_mem F hx₂)) hFx_seg))

private lemma iterate_affineEquiv_hull_subset {P : Set ℂ} {F : ℂ ≃ᵃ[ℝ] ℂ}
    (hF : F '' P ⊆ P) (t : ℕ) : (F^[t]) '' P ⊆ P := by
  induction t with
  | zero => intro y ⟨x, hx, hxy⟩; simpa using hxy ▸ hx
  | succ t ih =>
    rintro y ⟨x, hx, rfl⟩
    rw [Function.iterate_succ_apply']; exact hF (mem_image_of_mem F (ih ⟨x, hx, rfl⟩))

private lemma affineEquiv_pow_apply (F : ℂ ≃ᵃ[ℝ] ℂ) (r : ℕ) (x : ℂ) : (F ^ r) x = F^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    exact congrArg F ih

private lemma combo_vsub_eq {a b : ℝ} (hab : a + b = 1) (u v w : ℂ) :
    (a • u + b • v) - w = a • (u - w) + b • (v - w) := by
  calc (a • u + b • v) - w = (a • u + b • v) - (a + b) • w := by rw [hab, one_smul]
    _ = a • (u - w) + b • (v - w) := by module

private lemma segment_subset_frontier_of_mem_openSegment_frontier {N : ℕ} {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) {u v y : ℂ}
    (hu : u ∈ poly.hull ℝ) (hv : v ∈ poly.hull ℝ) (hy_seg : y ∈ openSegment ℝ u v)
    (hy_fr : y ∈ frontier (poly.hull ℝ)) :
    segment ℝ u v ⊆ frontier (poly.hull ℝ) := by
  have hy_not_int := hy_fr.2
  rw [hpoly.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter, not_forall] at hy_not_int
  obtain ⟨k, hk_not⟩ := hy_not_int
  have hu_le : 0 ≤ Complex.orientation.areaForm (poly.edgeVec k) (u - poly k) :=
    Polygon.mem_closedEdgeHalfPlane_iff.mp
      (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hu) k)
  have hv_le : 0 ≤ Complex.orientation.areaForm (poly.edgeVec k) (v - poly k) :=
    Polygon.mem_closedEdgeHalfPlane_iff.mp
      (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hv) k)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy_seg
  have hy_le : Complex.orientation.areaForm (poly.edgeVec k) ((a • u + b • v) - poly k) ≤ 0 := by
    simpa [Polygon.mem_openEdgeHalfPlane_iff] using hk_not
  rw [combo_vsub_eq hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hy_le
  have hu0 : Complex.orientation.areaForm (poly.edgeVec k) (u - poly k) = 0 := by nlinarith
  have hv0 : Complex.orientation.areaForm (poly.edgeVec k) (v - poly k) = 0 := by nlinarith
  intro w hw
  refine ⟨subset_closure ((poly.convex_hull ℝ).segment_subset hu hv hw), fun hw_int ↦ ?_⟩
  rw [hpoly.interior_hull_eq_iInter_openEdgeHalfPlane, mem_iInter] at hw_int
  have hwk := Polygon.mem_openEdgeHalfPlane_iff.mp (hw_int k)
  obtain ⟨s, t, _, _, hst, rfl⟩ := hw
  rw [vsub_eq_sub, combo_vsub_eq hst, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hu0, hv0, mul_zero, mul_zero, add_zero] at hwk
  exact lt_irrefl 0 hwk

end SideAndLinePrimitives

/-! ### Section 2: Boundary Persistence (`lem:boundary-persistence`) -/

section BoundaryPersistence

private lemma boundary_persistence_step {N : ℕ} [NeZero N] (hN : 3 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (F : ℂ ≃ᵃ[ℝ] ℂ) {κ : ℕ}
    (hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ)) {i : Fin N}
    (hF_bd : F '' closedSide poly i ⊆ frontier (poly.hull ℝ)) :
    F (poly (i - 1)) = poly (i - 1 + Fin.ofNat N κ) := by
  classical
  let a : Fin N := i - 1 + Fin.ofNat N κ
  have ha1 : a + 1 = i + Fin.ofNat N κ := by dsimp [a]; abel
  have ha_ne : poly (a - 1) ≠ poly a := by
    simpa [finRotate_sub_one] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges (a - 1)
  have ha1_ne : poly (a + 1 - 1) ≠ poly (a + 1) := by
    rw [add_sub_cancel_right]
    simpa [finRotate_apply] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges a
  obtain ⟨β₁, α₁, hβ₁0, _, hα₁0, _, hcomb₁⟩ :=
    (mem_halfOpenSide_iff_exists_pos ha_ne).mp (hassign (i - 1))
  obtain ⟨β₂, α₂, hβ₂0, _, hα₂0, _, hcomb₂⟩ :=
    (mem_halfOpenSide_iff_exists_pos ha1_ne).mp (by
      simpa only [add_sub_cancel_right, ha1] using hassign i)
  have hm_fr : F (midpoint ℝ (poly (i - 1)) (poly i)) ∈ frontier (poly.hull ℝ) :=
    hF_bd (mem_image_of_mem F (midpoint_mem_segment _ _))
  have hFm : F (midpoint ℝ (poly (i - 1)) (poly i)) =
      (β₁ / 2) • poly (a - 1) + ((α₁ + β₂) / 2) • poly a + (α₂ / 2) • poly (a + 1) := by
    rw [F.map_midpoint, midpoint_eq_smul_add, hcomb₁, hcomb₂]
    simp only [invOf_eq_inv, add_sub_cancel_right]
    rw [show β₁ / 2 = 2⁻¹ * β₁ by ring, show (α₁ + β₂) / 2 = 2⁻¹ * α₁ + 2⁻¹ * β₂ by ring,
      show α₂ / 2 = 2⁻¹ * α₂ by ring]
    module
  have h_am1_a : a - 1 ≠ a := TauCeti.sub_one_ne_self (by omega) a
  have h_a_ap1 : a ≠ a + 1 := (TauCeti.add_one_ne_self (by omega) a).symm
  have h_am1_ap1 : a - 1 ≠ a + 1 := (TauCeti.add_one_ne_sub_one hN a).symm
  have h_not_beta1_pos : ¬ (0 < β₁) := by
    intro hβ₁_pos
    let S : Finset (Fin N) := {a - 1, a, a + 1}
    let w : Fin N → ℝ := fun k ↦
      if k = a - 1 then β₁ / 2 else if k = a then (α₁ + β₂) / 2 else if k = a + 1 then α₂ / 2
      else 0
    have hw_pos : ∀ k ∈ S, 0 < w k := fun k hk ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;>
        simp [w, h_am1_a.symm, h_am1_ap1.symm, h_a_ap1.symm] <;> linarith
    have hw_sum : ∑ k ∈ S, w k = 1 := by
      dsimp [S]
      rw [Finset.sum_insert (by simp [h_am1_a, h_am1_ap1]),
        Finset.sum_insert (by simp [h_a_ap1]), Finset.sum_singleton]
      simp [w, h_am1_a.symm, h_am1_ap1.symm, h_a_ap1.symm]; linarith
    have hvec_eq : ∑ k ∈ S, w k • poly k = F (midpoint ℝ (poly (i - 1)) (poly i)) := by
      dsimp [S]
      rw [Finset.sum_insert (by simp [h_am1_a, h_am1_ap1]),
        Finset.sum_insert (by simp [h_a_ap1]), Finset.sum_singleton, hFm]
      simp [w, h_am1_a.symm, h_am1_ap1.symm, h_a_ap1.symm]; abel
    obtain ⟨m, hm⟩ := convexComb_frontier_mem_edge hpoly hw_pos hw_sum (hvec_eq ▸ hm_fr)
    rcases hm (a - 1) (by simp [S]) with h1 | h1 <;>
      rcases hm a (by simp [S]) with h2 | h2 <;>
      rcases hm (a + 1) (by simp [S]) with h3 | h3
    · exact h_am1_a (h1.trans h2.symm)
    · exact h_am1_a (h1.trans h2.symm)
    · exact h_am1_ap1 (h1.trans h3.symm)
    · exact h_a_ap1 (h2.trans h3.symm)
    · exact h_a_ap1 (h2.trans h3.symm)
    · exact h_am1_ap1 (h1.trans h3.symm)
    · exact h_am1_a (h1.trans h2.symm)
    · exact h_am1_a (h1.trans h2.symm)
  have hβ₁0' : β₁ = 0 := le_antisymm (not_lt.mp h_not_beta1_pos) hβ₁0
  have hα₁1 : α₁ = 1 := by linarith
  simpa [a, hβ₁0', hα₁1] using hcomb₁

private lemma finOfNat_add_mul {N : ℕ} [NeZero N] (t κ : ℕ) :
    Fin.ofNat N ((t + 1) * κ) = Fin.ofNat N κ + Fin.ofNat N (t * κ) := by
  ext; simp [Fin.val_add, Nat.add_mul, Nat.add_mod, add_comm]

/-- First part of `lem:boundary-persistence`: if `F^[r] '' closedSide poly i ⊆ frontier`
and `1 ≤ r`, then `poly (i - 1)` remains a vertex at every step `0 ≤ t ≤ r`. -/
theorem boundary_persistence_vertex {N : ℕ} [NeZero N] (hN : 3 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (F : ℂ ≃ᵃ[ℝ] ℂ)
    (hF_inv : F '' poly.hull ℝ ⊆ poly.hull ℝ) {κ : ℕ}
    (hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ))
    {i : Fin N} {r : ℕ} (hr : 1 ≤ r)
    (hFr_bd : F^[r] '' closedSide poly i ⊆ frontier (poly.hull ℝ)) :
    ∀ t ≤ r, F^[t] (poly (i - 1)) = poly (i - 1 + Fin.ofNat N (t * κ)) := by
  induction r generalizing i with
  | zero => omega
  | succ m ih =>
    have hF_bd : F '' closedSide poly i ⊆ frontier (poly.hull ℝ) := by
      rintro y ⟨x, hx, rfl⟩
      have hFrx : F^[m] (F x) ∈ frontier (poly.hull ℝ) := by
        rw [← Function.iterate_succ_apply F m x]; exact hFr_bd (mem_image_of_mem (F^[m + 1]) hx)
      exact ⟨poly.isCompact_hull.isClosed.closure_eq.symm ▸
        hF_inv (mem_image_of_mem F (closedSide_subset_hull poly i hx)),
        fun hFx_int ↦ hFrx.2 (mem_interior_iterate_affineEquiv hF_inv m hFx_int)⟩
    have hstep : F (poly (i - 1)) = poly (i - 1 + Fin.ofNat N κ) :=
      boundary_persistence_step hN hpoly F hassign hF_bd
    cases m with
    | zero =>
      intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> simp [hstep]
    | succ k =>
      let i' : Fin N := i + Fin.ofNat N κ
      have hi'_sub : i' - 1 = i - 1 + Fin.ofNat N κ := by dsimp [i']; abel
      have ha1_ne : poly (i' - 1) ≠ poly i' := by
        simpa [finRotate_sub_one] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges (i' - 1)
      obtain ⟨β, α, hβ0, _, hα0, _, hcomb⟩ :=
        (mem_halfOpenSide_iff_exists_pos ha1_ne).mp (hassign i)
      have hFmid_eq : F (midpoint ℝ (poly (i - 1)) (poly i)) =
          ((1 + β) / 2) • poly (i' - 1) + (α / 2) • poly i' := by
        rw [F.map_midpoint, midpoint_eq_smul_add, hstep, ← hi'_sub, hcomb]
        simp only [invOf_eq_inv]
        rw [show (1 + β) / 2 = 2⁻¹ + 2⁻¹ * β by ring, show α / 2 = 2⁻¹ * α by ring]
        module
      have hFr_open : F^[k + 1] (F (midpoint ℝ (poly (i - 1)) (poly i))) ∈
          openSegment ℝ (F^[k + 1] (poly (i' - 1))) (F^[k + 1] (poly i')) := by
        simp only [← affineEquiv_pow_apply F (k + 1)]
        change (F ^ (k + 1)).toAffineMap (F (midpoint ℝ (poly (i - 1)) (poly i))) ∈
          openSegment ℝ ((F ^ (k + 1)).toAffineMap (poly (i' - 1)))
            ((F ^ (k + 1)).toAffineMap (poly i'))
        rw [← image_openSegment ℝ (F ^ (k + 1)).toAffineMap]
        exact mem_image_of_mem _ ⟨(1 + β) / 2, α / 2, by linarith, by linarith, by linarith,
          hFmid_eq.symm⟩
      have hFr_mid_fr : F^[k + 1] (F (midpoint ℝ (poly (i - 1)) (poly i))) ∈
          frontier (poly.hull ℝ) := by
        rw [← Function.iterate_succ_apply F (k + 1)]
        exact hFr_bd (mem_image_of_mem (F^[k + 2]) (midpoint_mem_segment _ _))
      have hinv_k1 := iterate_affineEquiv_hull_subset hF_inv (k + 1)
      have hFr_side : F^[k + 1] '' closedSide poly i' ⊆ frontier (poly.hull ℝ) := by
        have hseg_eq : F^[k + 1] '' closedSide poly i' =
            segment ℝ (F^[k + 1] (poly (i' - 1))) (F^[k + 1] (poly i')) := by
          rw [closedSide_def, show F^[k + 1] '' segment ℝ (poly (i' - 1)) (poly i') =
            ⇑(F ^ (k + 1)).toAffineMap '' segment ℝ (poly (i' - 1)) (poly i') from by
              ext z; simp [affineEquiv_pow_apply],
            image_segment]
          simp only [AffineEquiv.coe_toAffineMap, affineEquiv_pow_apply]
        rw [hseg_eq]
        exact segment_subset_frontier_of_mem_openSegment_frontier hpoly
          (hinv_k1 (mem_image_of_mem (F^[k + 1]) (poly.apply_mem_hull ℝ (i' - 1))))
          (hinv_k1 (mem_image_of_mem (F^[k + 1]) (poly.apply_mem_hull ℝ i'))) hFr_open hFr_mid_fr
      have ih' := ih (by omega) hFr_side
      intro t ht
      cases t with
      | zero => simp
      | succ t' =>
        rw [Function.iterate_succ_apply, hstep, ← hi'_sub, ih' t' (by omega), hi'_sub,
          finOfNat_add_mul, add_assoc]

/-- Second part of `lem:boundary-persistence`: if `F^[r] (poly i)` lies strictly inside edge `j`
and `F^[t] (poly (i - 1))` is not a vertex for some `1 ≤ t ≤ r`, then the preimage line
`{x | F^[r] x ∈ affineSpan ℝ {poly (j - 1), poly j}}` exposes `poly i`. -/
theorem boundary_persistence_exposingLine {N : ℕ} [NeZero N] (hN : 3 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (F : ℂ ≃ᵃ[ℝ] ℂ)
    (hF_inv : F '' poly.hull ℝ ⊆ poly.hull ℝ) {κ : ℕ}
    (hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ))
    {i j : Fin N} {r : ℕ} (hr : 1 ≤ r)
    (hFri : F^[r] (poly i) ∈ openSegment ℝ (poly (j - 1)) (poly j))
    (hnonv : ∃ t, 1 ≤ t ∧ t ≤ r ∧ F^[t] (poly (i - 1)) ∉ poly.vertexSet) :
    IsExposingLine (poly.hull ℝ)
      ((affineSpan ℝ {poly (j - 1), poly j}).comap (F ^ r).toAffineMap) (poly i) := by
  let ℓ : AffineSubspace ℝ ℂ := affineSpan ℝ {poly (j - 1), poly j}
  let L : AffineSubspace ℝ ℂ := ℓ.comap (F ^ r).toAffineMap
  obtain ⟨hℓ_dim, _, _, φ₀, hφ₀_lin, hφ₀_iff, hφ₀_nn⟩ := isSupportingLine_edge hpoly j
  have hFr_map : (F^[r]) '' poly.hull ℝ ⊆ poly.hull ℝ := iterate_affineEquiv_hull_subset hF_inv r
  have hi_L : poly i ∈ L := by
    change (F ^ r) (poly i) ∈ ℓ; rw [affineEquiv_pow_apply]
    exact ℓ.convex.segment_subset (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) (openSegment_subset_segment ℝ _ _ hFri)
  have hL_ne : L ≠ ⊥ := (AffineSubspace.nonempty_iff_ne_bot L).mp ⟨poly i, hi_L⟩
  have hL_dim : Module.finrank ℝ L.direction = 1 := by
    rw [AffineSubspace.direction_comap hL_ne]
    have heq : Submodule.comap (F ^ r).toAffineMap.linear ℓ.direction =
        ℓ.direction.map ((F ^ r).symm.linear : ℂ →ₗ[ℝ] ℂ) := by
      ext v
      simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun hv ↦ ⟨(F ^ r).linear v, hv, by simp⟩,
        fun ⟨w, hw, h⟩ ↦ by simpa [← h] using hw⟩
    rw [heq, LinearEquiv.finrank_map_eq, hℓ_dim]
  let φ : ℂ →ᵃ[ℝ] ℝ := φ₀.comp (F ^ r).toAffineMap
  have hφ_lin : φ.linear ≠ 0 := fun h0 ↦ hφ₀_lin (by
    ext v; simpa [φ] using congrArg (fun f : ℂ →ₗ[ℝ] ℝ ↦ f ((F ^ r).symm.linear v)) h0)
  have hL_supp : IsSupportingLine (poly.hull ℝ) L :=
    ⟨hL_dim, ⟨poly i, hi_L⟩, ⟨poly i, hi_L, poly.apply_mem_hull ℝ i⟩, φ, hφ_lin,
      fun x ↦ hφ₀_iff ((F ^ r) x), fun y hy ↦ by
        change 0 ≤ φ₀ ((F ^ r) y); rw [affineEquiv_pow_apply]
        exact hφ₀_nn (F^[r] y) (hFr_map (mem_image_of_mem (F^[r]) hy))⟩
  refine ⟨hL_supp, Set.Subset.antisymm (fun y ⟨hyL, hyP⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨hi_L, poly.apply_mem_hull ℝ i⟩)⟩
  by_contra hne_i
  have hm_fr : midpoint ℝ (poly i) y ∈ frontier (poly.hull ℝ) :=
    hL_supp.inter_subset_frontier
      ⟨L.convex.midpoint_mem hi_L hyL,
        (poly.convex_hull ℝ).midpoint_mem (poly.apply_mem_hull ℝ i) hyP⟩
  rw [hpoly.frontier_hull_eq_boundary, Polygon.mem_boundary_iff] at hm_fr
  obtain ⟨k', s, _, hs_eq⟩ := hm_fr
  let k : Fin N := k' + 1
  have hk_sub : k - 1 = k' := by dsimp [k]; abel
  have hk_ne : poly (k - 1) ≠ poly k := by
    simpa [finRotate_sub_one] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges (k - 1)
  let ψ : ℂ →ᵃ[ℝ] ℝ := pairAreaAffine (poly (k - 1)) (poly k)
  have hψ_nn : ∀ z ∈ poly.hull ℝ, 0 ≤ ψ z := fun z hz ↦ by
    have h := Polygon.mem_closedEdgeHalfPlane_iff.mp
      (mem_iInter.mp (hpoly.hull_eq_iInter_closedEdgeHalfPlane ▸ hz) (k - 1))
    rw [Polygon.edgeVec_def, finRotate_sub_one, vsub_eq_sub, vsub_eq_sub] at h
    exact h
  have hψ_mid : ψ (midpoint ℝ (poly i) y) = 0 := by
    rw [← hs_eq, Polygon.edgePath, AffineMap.lineMap_apply, ← hk_sub, finRotate_sub_one,
      vadd_eq_add, pairAreaAffine_apply, vsub_eq_sub,
      show s • (poly k - poly (k - 1)) + poly (k - 1) - poly (k - 1) =
        s • (poly k - poly (k - 1)) by abel,
      map_smul, Complex.orientation.areaForm_apply_self, smul_zero]
  rw [ψ.map_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv] at hψ_mid
  have hψ_i : ψ (poly i) = 0 := by
    nlinarith [hψ_nn (poly i) (poly.apply_mem_hull ℝ i), hψ_nn y hyP]
  have hψ_y : ψ y = 0 := by nlinarith [hψ_nn (poly i) (poly.apply_mem_hull ℝ i), hψ_nn y hyP]
  have hL_eq_k : L = affineSpan ℝ {poly (k - 1), poly k} := by
    have hle1 : affineSpan ℝ ({poly i, y} : Set ℂ) ≤ L :=
      affineSpan_le.mpr (by rintro z (rfl | rfl) <;> assumption)
    have h1 := AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle1)
        (by rw [finrank_affineSpan_pair (Ne.symm hne_i), hL_dim]))
      ⟨poly i, left_mem_affineSpan_pair ℝ _ _, hi_L⟩
    have hle2 : L ≤ affineSpan ℝ {poly (k - 1), poly k} := h1 ▸ affineSpan_le.mpr (by
      rintro z (rfl | rfl)
      · exact (pairAreaAffine_eq_zero_iff_mem_affineSpan hk_ne).mp hψ_i
      · exact (pairAreaAffine_eq_zero_iff_mem_affineSpan hk_ne).mp hψ_y)
    exact AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle2)
        (by rw [hL_dim, finrank_affineSpan_pair hk_ne]))
      ⟨poly i, hi_L, hle2 hi_L⟩
  have hFr_side_k : F^[r] '' closedSide poly k ⊆ frontier (poly.hull ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzL : z ∈ L := hL_eq_k ▸ (affineSpan ℝ {poly (k - 1), poly k}).convex.segment_subset
      (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) hz
    exact (isSupportingLine_edge hpoly j).inter_subset_frontier
      ⟨(affineEquiv_pow_apply F r z).symm ▸ hzL,
        hFr_map (mem_image_of_mem (F^[r]) (closedSide_subset_hull poly k hz))⟩
  have hi_cases : i = k - 1 ∨ i = k := by
    by_contra hnot; push Not at hnot
    have hopen := hpoly.vertex_mem_openEdgeHalfPlane (k - 1) i hnot.1
      (by rw [finRotate_sub_one]; exact hnot.2)
    have hpos : 0 < ψ (poly i) := by
      have h := Polygon.mem_openEdgeHalfPlane_iff.mp hopen
      rw [Polygon.edgeVec_def, finRotate_sub_one, vsub_eq_sub, vsub_eq_sub] at h
      exact h
    linarith
  rcases hi_cases with rfl | rfl
  · have hvert := boundary_persistence_vertex hN hpoly F hF_inv hassign hr hFr_side_k r le_rfl
    have hFri_v : F^[r] (poly (k - 1)) ∈ (poly.hull ℝ).extremePoints ℝ := by
      rw [hpoly.extremePoints_hull, hvert]; exact ⟨_, rfl⟩
    have hj_ne : poly (j - 1) ≠ poly j := by
      simpa [finRotate_sub_one] using hpoly.isWeaklyPosConvex.hasNondegenerateEdges (j - 1)
    exact hj_ne ((mem_extremePoints_iff_left.mp hFri_v).2 _ (poly.apply_mem_hull ℝ (j - 1)) _
      (poly.apply_mem_hull ℝ j) hFri |>.trans ((mem_extremePoints_iff_left.mp hFri_v).2 _
      (poly.apply_mem_hull ℝ j) _ (poly.apply_mem_hull ℝ (j - 1))
      (openSegment_symm ℝ (poly (j - 1)) (poly j) ▸ hFri)).symm)
  · obtain ⟨t, _, htr, ht_not⟩ := hnonv
    exact ht_not (boundary_persistence_vertex hN hpoly F hF_inv hassign hr hFr_side_k t htr ▸
      ⟨_, rfl⟩)

/-- **Lemma `lem:boundary-persistence`**: combined vertex persistence and exposing-line
criterion for an invariant invertible affine map `F` with half-open side assignment. -/
theorem boundary_persistence {N : ℕ} [NeZero N] (hN : 3 ≤ N) {poly : Polygon ℂ N}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation) (F : ℂ ≃ᵃ[ℝ] ℂ)
    (hF_inv : F '' poly.hull ℝ ⊆ poly.hull ℝ) {κ : ℕ}
    (hassign : ∀ k : Fin N, F (poly k) ∈ halfOpenSide poly (k + Fin.ofNat N κ))
    {i : Fin N} {r : ℕ} (hr : 1 ≤ r) :
    (F^[r] '' closedSide poly i ⊆ frontier (poly.hull ℝ) →
      ∀ t ≤ r, F^[t] (poly (i - 1)) = poly (i - 1 + Fin.ofNat N (t * κ))) ∧
    (∀ {j : Fin N}, F^[r] (poly i) ∈ openSegment ℝ (poly (j - 1)) (poly j) →
      (∃ t, 1 ≤ t ∧ t ≤ r ∧ F^[t] (poly (i - 1)) ∉ poly.vertexSet) →
      IsExposingLine (poly.hull ℝ)
        ((affineSpan ℝ {poly (j - 1), poly j}).comap (F ^ r).toAffineMap) (poly i)) :=
  ⟨fun hFr ↦ boundary_persistence_vertex hN hpoly F hF_inv hassign hr hFr,
    fun hFri hnonv ↦ boundary_persistence_exposingLine hN hpoly F hF_inv hassign hr hFri hnonv⟩

end BoundaryPersistence

/-! ### Section 3: Completed Lines, Homogeneous Coordinates, and Projectivities -/

section Projectivities

/-- Homogeneous lift `(x, y) ↦ ![x, y, 1]` of a complex point into `Fin 3 → ℝ`. -/
def homogLift (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, 1]

/-- Definitional unfolding of `homogLift`. -/
theorem homogLift_def (z : ℂ) : homogLift z = ![z.re, z.im, 1] := rfl

@[simp, grind =] theorem homogLift_zero_coord (z : ℂ) : homogLift z 0 = z.re := rfl
@[simp, grind =] theorem homogLift_one_coord (z : ℂ) : homogLift z 1 = z.im := rfl
@[simp, grind =] theorem homogLift_two_coord (z : ℂ) : homogLift z 2 = 1 := rfl

/-- Homogeneous point at infinity `![u.re, u.im, 0]` for a direction vector `u : ℂ`. -/
def homogDir (u : ℂ) : Fin 3 → ℝ := ![u.re, u.im, 0]

/-- Definitional unfolding of `homogDir`. -/
theorem homogDir_def (u : ℂ) : homogDir u = ![u.re, u.im, 0] := rfl

@[simp, grind =] theorem homogDir_zero_coord (u : ℂ) : homogDir u 0 = u.re := rfl
@[simp, grind =] theorem homogDir_one_coord (u : ℂ) : homogDir u 1 = u.im := rfl
@[simp, grind =] theorem homogDir_two_coord (u : ℂ) : homogDir u 2 = 0 := rfl

/-- Translating `z` by `t • u` adds `t • homogDir u` to `homogLift z`. -/
theorem homogLift_add_smul (z u : ℂ) (t : ℝ) :
    homogLift (z + t • u) = homogLift z + t • homogDir u := by
  ext i; fin_cases i <;> simp

/-- Affine combination law for `homogLift`. -/
theorem homogLift_lineMap (a b : ℂ) (t : ℝ) :
    homogLift (AffineMap.lineMap a b t) = (1 - t) • homogLift a + t • homogLift b := by
  ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module]

/-- Inverse projection `(x, y, w) ↦ ⟨x / w, y / w⟩` on the affine chart `w ≠ 0`. -/
noncomputable def fromHomogProj (X : Fin 3 → ℝ) : ℂ := ⟨X 0 / X 2, X 1 / X 2⟩

/-- Definitional unfolding of `fromHomogProj`. -/
theorem fromHomogProj_def (X : Fin 3 → ℝ) :
    fromHomogProj X = ⟨X 0 / X 2, X 1 / X 2⟩ := rfl

@[simp, grind =]
theorem fromHomogProj_homogLift (z : ℂ) : fromHomogProj (homogLift z) = z := by
  apply Complex.ext <;> simp [fromHomogProj_def]

@[simp]
theorem fromHomogProj_smul {c : ℝ} (hc : c ≠ 0) (X : Fin 3 → ℝ) :
    fromHomogProj (c • X) = fromHomogProj X := by
  apply Complex.ext <;> simp [fromHomogProj_def, mul_div_mul_left _ _ hc]

/-- Decomposing `X` with `X 2 ≠ 0` into `X 2 • homogLift (fromHomogProj X)`. -/
theorem eq_smul_homogLift_fromHomogProj {X : Fin 3 → ℝ} (hX : X 2 ≠ 0) :
    X = X 2 • homogLift (fromHomogProj X) := by
  ext i; fin_cases i <;> simp [fromHomogProj_def, mul_div_cancel₀ _ hX]

/-- Projective completion of an affine subspace `L : AffineSubspace ℝ ℂ` in `Fin 3 → ℝ`. -/
noncomputable def projLine (L : AffineSubspace ℝ ℂ) : Submodule ℝ (Fin 3 → ℝ) :=
  Submodule.span ℝ (homogLift '' (L : Set ℂ))

/-- Definitional unfolding of `projLine`. -/
theorem projLine_def (L : AffineSubspace ℝ ℂ) :
    projLine L = Submodule.span ℝ (homogLift '' (L : Set ℂ)) := rfl

/-- Any 1-dimensional affine subspace of `ℂ` is nonempty. -/
theorem line_nonempty_of_finrank_eq_one {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) : (L : Set ℂ).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]; intro hbot
  rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hL; omega

private lemma mem_line_iff_of_basis_vec {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) {a₀ u : ℂ} (ha₀ : a₀ ∈ L) (hu_mem : u ∈ L.direction)
    (hu_ne : u ≠ 0) (z : ℂ) : z ∈ L ↔ ∃ t : ℝ, z = a₀ + t • u := by
  have hspan : Submodule.span ℝ {u} = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton hu_ne, hL])
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ AffineSubspace.vsub_mem_direction hz ha₀)
    rw [vsub_eq_sub] at ht
    exact ⟨t, by calc z = a₀ + (z - a₀) := by abel
      _ = a₀ + t • u := by rw [← ht]⟩
  · rintro ⟨t, rfl⟩
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hu_mem) ha₀

/-- Every 1-dimensional affine line `L` has an explicit affine parametrization `a₀ + t • u`. -/
theorem exists_affineParam_of_finrank_eq_one {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) :
    ∃ a₀ ∈ L, ∃ u ∈ L.direction, u ≠ 0 ∧ ∀ z : ℂ, z ∈ L ↔ ∃ t : ℝ, z = a₀ + t • u := by
  obtain ⟨a₀, ha₀⟩ := line_nonempty_of_finrank_eq_one hL
  have hbot : L.direction ≠ ⊥ := by intro h; rw [h, finrank_bot] at hL; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨a₀, ha₀, u, hu_mem, hu_ne, mem_line_iff_of_basis_vec hL ha₀ hu_mem hu_ne⟩

private lemma projLine_eq_span_param {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) {a₀ u : ℂ} (ha₀ : a₀ ∈ L) (hu_mem : u ∈ L.direction)
    (hu_ne : u ≠ 0) :
    (∀ z : ℂ, z ∈ L ↔ ∃ t : ℝ, z = a₀ + t • u) ∧
      projLine L = Submodule.span ℝ {homogLift a₀, homogDir u} := by
  have hparam := mem_line_iff_of_basis_vec hL ha₀ hu_mem hu_ne
  refine ⟨hparam, le_antisymm ?_ ?_⟩
  · rw [projLine_def, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := (hparam z).mp hz
    rw [homogLift_add_smul]
    exact Submodule.add_mem _ (Submodule.subset_span (mem_insert _ _))
      (Submodule.smul_mem _ t (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))))
  · rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact Submodule.subset_span (mem_image_of_mem _ ha₀)
    · have ha1 : a₀ + u ∈ L := (hparam (a₀ + u)).mpr ⟨1, by simp⟩
      rw [show homogDir u = homogLift (a₀ + u) - homogLift a₀ from by
        ext i; fin_cases i <;> simp]
      exact Submodule.sub_mem _ (Submodule.subset_span (mem_image_of_mem _ ha1))
        (Submodule.subset_span (mem_image_of_mem _ ha₀))

/-- Every 1-dimensional affine line `L` has a nonzero homogeneous annihilator `η : Fin 3 → ℝ`
describing both `projLine L` and `L`. -/
theorem exists_annihilator_of_finrank_eq_one {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) :
    ∃ η : Fin 3 → ℝ, η ≠ 0 ∧
      (∀ X : Fin 3 → ℝ, X ∈ projLine L ↔ η ⬝ᵥ X = 0) ∧
      (∀ z : ℂ, z ∈ L ↔ η ⬝ᵥ homogLift z = 0) := by
  obtain ⟨a₀, ha₀, u, hu_mem, hu_ne, _⟩ := exists_affineParam_of_finrank_eq_one hL
  obtain ⟨hparam, h_sub_eq⟩ := projLine_eq_span_param hL ha₀ hu_mem hu_ne
  let η : Fin 3 → ℝ := ![-u.im, u.re, u.im * a₀.re - u.re * a₀.im]
  have hη0 : η 0 = -u.im := rfl
  have hη1 : η 1 = u.re := rfl
  have hη2 : η 2 = u.im * a₀.re - u.re * a₀.im := rfl
  have hη_ne : η ≠ 0 := fun h0 ↦ hu_ne (Complex.ext
    (by simpa [hη1] using congrFun h0 1)
    (by simpa [hη0] using congrFun h0 0))
  have hη_dot : ∀ z : ℂ, η ⬝ᵥ homogLift z = Complex.orientation.areaForm u (z - a₀) := fun z ↦ by
    rw [dotProduct, Fin.sum_univ_three, hη0, hη1, hη2, homogLift_zero_coord, homogLift_one_coord,
      homogLift_two_coord, Complex.areaForm]
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hη_dir : η ⬝ᵥ homogDir u = 0 := by
    rw [dotProduct, Fin.sum_univ_three, hη0, hη1, hη2, homogDir_zero_coord, homogDir_one_coord,
      homogDir_two_coord]; ring
  have hη_a₀ : η ⬝ᵥ homogLift a₀ = 0 := by rw [hη_dot, sub_self, map_zero]
  have hz_iff : ∀ z : ℂ, z ∈ L ↔ η ⬝ᵥ homogLift z = 0 := fun z ↦ by
    rw [hη_dot, hparam z]
    constructor
    · rintro ⟨t, rfl⟩
      rw [add_sub_cancel_left, map_smul, Complex.orientation.areaForm_apply_self, smul_zero]
    · intro h0
      obtain ⟨t, ht⟩ :=
        Submodule.mem_span_singleton.mp (span_singleton_of_areaForm_eq_zero hu_ne h0)
      exact ⟨t, by calc z = a₀ + (z - a₀) := by abel
        _ = a₀ + t • u := by rw [← ht]⟩
  refine ⟨η, hη_ne, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩, hz_iff⟩
  · rw [h_sub_eq, Submodule.mem_span_pair] at hX
    obtain ⟨c₁, c₂, rfl⟩ := hX
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hη_a₀, hη_dir, smul_eq_mul,
      smul_eq_mul, mul_zero, mul_zero, add_zero]
  · have hdep : Complex.orientation.areaForm u
        (⟨X 0 - X 2 * a₀.re, X 1 - X 2 * a₀.im⟩ : ℂ) = 0 := by
      rw [dotProduct, Fin.sum_univ_three, hη0, hη1, hη2] at hX
      simp only [Complex.areaForm, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linarith
    obtain ⟨t, ht⟩ :=
      Submodule.mem_span_singleton.mp (span_singleton_of_areaForm_eq_zero hu_ne hdep)
    have hX_eq : X = X 2 • homogLift a₀ + t • homogDir u := by
      have h0 := congrArg Complex.re ht; have h1 := congrArg Complex.im ht
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    rw [hX_eq, h_sub_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _))))

/-- A point `z : ℂ` lies on a 1D line `L` iff `homogLift z ∈ projLine L`. -/
theorem mem_projLine_homogLift_iff {L : AffineSubspace ℝ ℂ} (hL : Module.finrank ℝ L.direction = 1)
    (z : ℂ) : z ∈ L ↔ homogLift z ∈ projLine L := by
  obtain ⟨_, _, hproj, hz⟩ := exists_annihilator_of_finrank_eq_one hL
  rw [hz z, hproj (homogLift z)]

/-- Projective completion of a 1D affine line has `finrank` equal to `2`. -/
theorem finrank_projLine_eq_two {L : AffineSubspace ℝ ℂ} (hL : Module.finrank ℝ L.direction = 1) :
    Module.finrank ℝ (projLine L) = 2 := by
  obtain ⟨η, hη_ne, hproj, _⟩ := exists_annihilator_of_finrank_eq_one hL
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ η ⬝ᵥ X
      map_add' := dotProduct_add η
      map_smul' := fun c X ↦ dotProduct_smul c η X }
  have hker : LinearMap.ker φ = projLine L := by ext X; simp [φ, hproj X]
  have hsurj : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦ by
    have hη_sq : η ⬝ᵥ η ≠ 0 := fun h0 ↦ hη_ne (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (η j)).mp
        h0 i (Finset.mem_univ i)))
    exact ⟨(r / (η ⬝ᵥ η)) • η, by
      change η ⬝ᵥ ((r / (η ⬝ᵥ η)) • η) = r
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hη_sq]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, hker, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk; omega

/-- Canonical nonzero homogeneous annihilator of a 1D affine line `B`. -/
noncomputable def lineAnnihilator {B : AffineSubspace ℝ ℂ}
    (hB : Module.finrank ℝ B.direction = 1) : Fin 3 → ℝ :=
  Classical.choose (exists_annihilator_of_finrank_eq_one hB)

/-- Defining specification of `lineAnnihilator`. -/
theorem lineAnnihilator_spec {B : AffineSubspace ℝ ℂ}
    (hB : Module.finrank ℝ B.direction = 1) :
    lineAnnihilator hB ≠ 0 ∧
      (∀ X : Fin 3 → ℝ, X ∈ projLine B ↔ lineAnnihilator hB ⬝ᵥ X = 0) ∧
      (∀ z : ℂ, z ∈ B ↔ lineAnnihilator hB ⬝ᵥ homogLift z = 0) :=
  Classical.choose_spec (exists_annihilator_of_finrank_eq_one hB)

/-- Projectivity `projLine A ≃ₗ[ℝ] projLine B` from center `c ∉ A ∪ B` between completed lines. -/
noncomputable def projMap {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (c : ℂ) (hcA : c ∉ A) (hcB : c ∉ B) : projLine A ≃ₗ[ℝ] projLine B :=
  { toFun := fun X ↦
      ⟨X.1 - ((lineAnnihilator hB ⬝ᵥ X.1) / (lineAnnihilator hB ⬝ᵥ homogLift c)) • homogLift c,
        (lineAnnihilator_spec hB).2.1 _ |>.mpr (by
          have hcB' : lineAnnihilator hB ⬝ᵥ homogLift c ≠ 0 :=
            fun h0 ↦ hcB (((lineAnnihilator_spec hB).2.2 c).mpr h0)
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcB', sub_self])⟩
    invFun := fun Y ↦
      ⟨Y.1 - ((lineAnnihilator hA ⬝ᵥ Y.1) / (lineAnnihilator hA ⬝ᵥ homogLift c)) • homogLift c,
        (lineAnnihilator_spec hA).2.1 _ |>.mpr (by
          have hcA' : lineAnnihilator hA ⬝ᵥ homogLift c ≠ 0 :=
            fun h0 ↦ hcA (((lineAnnihilator_spec hA).2.2 c).mpr h0)
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcA', sub_self])⟩
    map_add' := fun X₁ X₂ ↦ Subtype.ext (by
      dsimp only
      ext i; simp only [Submodule.coe_add, dotProduct_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, add_div]
      ring)
    map_smul' := fun r X ↦ Subtype.ext (by
      dsimp only
      ext i; simp only [Submodule.coe_smul, dotProduct_smul, Pi.smul_apply, Pi.sub_apply,
        RingHom.id_apply, smul_eq_mul, mul_div_assoc]
      ring)
    left_inv := fun X ↦ Subtype.ext (by
      dsimp only
      have hXA : lineAnnihilator hA ⬝ᵥ X.1 = 0 := ((lineAnnihilator_spec hA).2.1 X.1).mp X.2
      have hcA' : lineAnnihilator hA ⬝ᵥ homogLift c ≠ 0 :=
        fun h0 ↦ hcA (((lineAnnihilator_spec hA).2.2 c).mpr h0)
      have hcB' : lineAnnihilator hB ⬝ᵥ homogLift c ≠ 0 :=
        fun h0 ↦ hcB (((lineAnnihilator_spec hB).2.2 c).mpr h0)
      ext i; simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hXA, zero_sub,
        Pi.sub_apply, Pi.smul_apply]
      field_simp [hcA', hcB']; ring)
    right_inv := fun Y ↦ Subtype.ext (by
      dsimp only
      have hYB : lineAnnihilator hB ⬝ᵥ Y.1 = 0 := ((lineAnnihilator_spec hB).2.1 Y.1).mp Y.2
      have hcA' : lineAnnihilator hA ⬝ᵥ homogLift c ≠ 0 :=
        fun h0 ↦ hcA (((lineAnnihilator_spec hA).2.2 c).mpr h0)
      have hcB' : lineAnnihilator hB ⬝ᵥ homogLift c ≠ 0 :=
        fun h0 ↦ hcB (((lineAnnihilator_spec hB).2.2 c).mpr h0)
      ext i; simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hYB, zero_sub,
        Pi.sub_apply, Pi.smul_apply]
      field_simp [hcB', hcA']; ring) }

/-- Evaluating `projMap` at an ambient vector. -/
theorem projMap_apply_coe {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (c : ℂ) (hcA : c ∉ A) (hcB : c ∉ B) (X : projLine A) :
    (projMap hA hB c hcA hcB X).1 =
      X.1 - ((lineAnnihilator hB ⬝ᵥ X.1) / (lineAnnihilator hB ⬝ᵥ homogLift c)) • homogLift c := rfl

/-- Symmetry of `projMap`: `(projMap hA hB c hcA hcB).symm = projMap hB hA c hcB hcA`. -/
@[simp]
theorem projMap_symm {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (c : ℂ) (hcA : c ∉ A) (hcB : c ∉ B) :
    (projMap hA hB c hcA hcB).symm = projMap hB hA c hcB hcA :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Collinear points `x ∈ A` and `y ∈ B` (`y ∈ affineSpan ℝ {c, x}`) are matched up to a nonzero
scalar factor by `projMap hA hB c hcA hcB`. -/
theorem projMap_apply_homogLift_collinear {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (c : ℂ) (hcA : c ∉ A) (hcB : c ∉ B) {x y : ℂ} (hx : x ∈ A) (hy : y ∈ B)
    (hcol : y ∈ affineSpan ℝ ({c, x} : Set ℂ)) :
    ∃ k : ℝ, k ≠ 0 ∧
      (projMap hA hB c hcA hcB ⟨homogLift x, (mem_projLine_homogLift_iff hA x).mp hx⟩).1 =
        k • homogLift y := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hcol
  have ht_ne : t ≠ 0 := by
    rintro rfl; simp only [AffineMap.lineMap_apply_zero] at ht; exact hcB (ht ▸ hy)
  have hηB := lineAnnihilator_spec hB
  have hcB_ne : lineAnnihilator hB ⬝ᵥ homogLift c ≠ 0 := fun h0 ↦ hcB ((hηB.2.2 c).mpr h0)
  have hy_lift : homogLift y = (1 - t) • homogLift c + t • homogLift x :=
    ht ▸ homogLift_lineMap c x t
  have hdot_eq : (1 - t) * (lineAnnihilator hB ⬝ᵥ homogLift c) +
      t * (lineAnnihilator hB ⬝ᵥ homogLift x) = 0 := by
    rw [← (hηB.2.2 y).mp hy, hy_lift, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  have hdiv : (lineAnnihilator hB ⬝ᵥ homogLift x) / (lineAnnihilator hB ⬝ᵥ homogLift c) =
      -(1 - t) / t := by field_simp [ht_ne, hcB_ne]; linarith
  refine ⟨t⁻¹, inv_ne_zero ht_ne, ?_⟩
  rw [projMap_apply_coe, hdiv, hy_lift]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [ht_ne]; ring

/-- A completed point `v : projLine L` represents a finite point `z : ℂ` if `v.1 2 ≠ 0` and
`v.1` is a nonzero scalar multiple of `homogLift z`. -/
def IsFiniteProjPoint {L : AffineSubspace ℝ ℂ} (v : projLine L) (z : ℂ) : Prop :=
  v.1 2 ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v.1 = c • homogLift z

/-- Definitional unfolding of `IsFiniteProjPoint`. -/
theorem isFiniteProjPoint_def {L : AffineSubspace ℝ ℂ} (v : projLine L) (z : ℂ) :
    IsFiniteProjPoint v z ↔ v.1 2 ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ v.1 = c • homogLift z := Iff.rfl

/-- Characterization of `IsFiniteProjPoint` via `fromHomogProj`. -/
theorem isFiniteProjPoint_iff_fromHomogProj {L : AffineSubspace ℝ ℂ} (v : projLine L) (z : ℂ) :
    IsFiniteProjPoint v z ↔ v.1 2 ≠ 0 ∧ fromHomogProj v.1 = z :=
  ⟨fun ⟨hv2, _, hc, h⟩ ↦ ⟨hv2, by rw [h, fromHomogProj_smul hc, fromHomogProj_homogLift]⟩,
    fun ⟨hv2, h⟩ ↦ h ▸ ⟨hv2, v.1 2, hv2, eq_smul_homogLift_fromHomogProj hv2⟩⟩

/-- `⟨homogLift z, hz⟩` is a finite projective point representing `z`. -/
@[simp]
theorem isFiniteProjPoint_homogLift {L : AffineSubspace ℝ ℂ} (z : ℂ)
    (hz : homogLift z ∈ projLine L) : IsFiniteProjPoint (⟨homogLift z, hz⟩ : projLine L) z :=
  ⟨by simp, 1, one_ne_zero, by simp⟩

/-- Scaling by a nonzero real preserves `IsFiniteProjPoint`. -/
@[simp]
theorem isFiniteProjPoint_smul {L : AffineSubspace ℝ ℂ} {k : ℝ} (hk : k ≠ 0) (v : projLine L)
    (z : ℂ) : IsFiniteProjPoint (k • v) z ↔ IsFiniteProjPoint v z := by
  simp only [isFiniteProjPoint_iff_fromHomogProj, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_ne_zero_iff, fromHomogProj_smul hk]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hk, h.1⟩, h.2⟩⟩

/-- Uniqueness of the finite complex point represented by `v`. -/
theorem IsFiniteProjPoint.unique {L : AffineSubspace ℝ ℂ} {v : projLine L} {z₁ z₂ : ℂ}
    (h₁ : IsFiniteProjPoint v z₁) (h₂ : IsFiniteProjPoint v z₂) : z₁ = z₂ :=
  ((isFiniteProjPoint_iff_fromHomogProj v z₁).mp h₁).2.symm.trans
    ((isFiniteProjPoint_iff_fromHomogProj v z₂).mp h₂).2

/-- A finite projective point on `projLine L` lies on the affine line `L`. -/
theorem IsFiniteProjPoint.mem_line {L : AffineSubspace ℝ ℂ}
    (hL : Module.finrank ℝ L.direction = 1) {v : projLine L} {z : ℂ}
    (hv : IsFiniteProjPoint v z) : z ∈ L := by
  rcases hv with ⟨_, c, hc, hv_eq⟩
  rw [mem_projLine_homogLift_iff hL, show homogLift z = c⁻¹ • v.1 by
    rw [hv_eq, smul_smul, inv_mul_cancel₀ hc, one_smul]]
  exact Submodule.smul_mem _ _ v.2

/-- Transporting `IsFiniteProjPoint` across `projMap` via collinearity. -/
theorem IsFiniteProjPoint.projMap_collinear {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    {c : ℂ} (hcA : c ∉ A) (hcB : c ∉ B) {v : projLine A} {x y : ℂ}
    (hv : IsFiniteProjPoint v x) (hy : y ∈ B) (hcol : y ∈ affineSpan ℝ ({c, x} : Set ℂ)) :
    IsFiniteProjPoint (projMap hA hB c hcA hcB v) y := by
  have hx : x ∈ A := hv.mem_line hA
  rcases hv with ⟨_, k₀, hk₀, hv_eq⟩
  have hv_sub : v = k₀ • (⟨homogLift x, (mem_projLine_homogLift_iff hA x).mp hx⟩ : projLine A) :=
    Subtype.ext (by simp [hv_eq])
  rw [hv_sub, map_smul, isFiniteProjPoint_smul hk₀]
  obtain ⟨k, hk, hmap⟩ := projMap_apply_homogLift_collinear hA hB c hcA hcB hx hy hcol
  exact ⟨by rw [hmap]; simp [hk], k, hk, hmap⟩

/-- If `v` and `projMap hA hB c hcA hcB v` are both finite points `x ∈ A` and `y ∈ B`, then
`y ∈ affineSpan ℝ {c, x}`. -/
theorem projMap_collinear_of_isFiniteProjPoint {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    {c : ℂ} (hcA : c ∉ A) (hcB : c ∉ B) {v : projLine A} {x y : ℂ}
    (hx : IsFiniteProjPoint v x) (hy : IsFiniteProjPoint (projMap hA hB c hcA hcB v) y) :
    y ∈ affineSpan ℝ ({c, x} : Set ℂ) := by
  rcases hx with ⟨_, k₁, hk₁, hv_eq⟩
  rcases hy with ⟨_, k₂, hk₂, hpy_eq⟩
  rw [projMap_apply_coe, hv_eq] at hpy_eq
  let μ : ℝ := lineAnnihilator hB ⬝ᵥ (k₁ • homogLift x) / (lineAnnihilator hB ⬝ᵥ homogLift c)
  have hk_sum : k₁ - μ = k₂ := by have h2 := congrFun hpy_eq 2; simpa [μ] using h2
  have h0 : k₁ * x.re - μ * c.re = k₂ * y.re := by
    simpa [μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hpy_eq 0
  have h1 : k₁ * x.im - μ * c.im = k₂ * y.im := by
    simpa [μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hpy_eq 1
  have hy_eq : y = (1 - (-(μ / k₂))) • x + (-(μ / k₂)) • c := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hk₂]; linear_combination -h0 + x.re * hk_sum
    · simp only [Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.mul_im,
        Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hk₂]; linear_combination -h1 + x.im * hk_sum
  rw [hy_eq, ← AffineMap.lineMap_apply_module]
  exact AffineMap.lineMap_mem (-(μ / k₂)) (right_mem_affineSpan_pair ℝ c x)
    (left_mem_affineSpan_pair ℝ c x)

/-- Projectivity `projLine A ≃ₗ[ℝ] projLine B` induced by an invertible `3 × 3` matrix `M`
mapping `projLine A` onto `projLine B`. -/
def homogMatrixProjEquiv {A B : AffineSubspace ℝ ℂ} (M : GL (Fin 3) ℝ)
    (hAB : ∀ X ∈ projLine A, M.1 *ᵥ X ∈ projLine B)
    (hBA : ∀ Y ∈ projLine B, (M⁻¹ : GL (Fin 3) ℝ).1 *ᵥ Y ∈ projLine A) :
    projLine A ≃ₗ[ℝ] projLine B where
  toFun X := ⟨M.1 *ᵥ X.1, hAB X.1 X.2⟩
  invFun Y := ⟨(M⁻¹ : GL (Fin 3) ℝ).1 *ᵥ Y.1, hBA Y.1 Y.2⟩
  map_add' _ _ := Subtype.ext (by dsimp only; rw [Submodule.coe_add, Matrix.mulVec_add]; rfl)
  map_smul' _ _ := Subtype.ext (by dsimp only; rw [Submodule.coe_smul, Matrix.mulVec_smul]; rfl)
  left_inv X := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec])
  right_inv Y := Subtype.ext (by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec])

/-- Homogeneous `3 × 3` matrix representing an affine equivalence `T : ℂ ≃ᵃ[ℝ] ℂ`. -/
noncomputable def affineEquivHomogMatrix (T : ℂ ≃ᵃ[ℝ] ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (T.linear 1).re | 0, 1 => (T.linear Complex.I).re | 0, 2 => (T 0).re
    | 1, 0 => (T.linear 1).im | 1, 1 => (T.linear Complex.I).im | 1, 2 => (T 0).im
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- Action of `affineEquivHomogMatrix T` on `homogLift z`. -/
theorem affineEquivHomogMatrix_mulVec_homogLift (T : ℂ ≃ᵃ[ℝ] ℂ) (z : ℂ) :
    affineEquivHomogMatrix T *ᵥ homogLift z = homogLift (T z) := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  have hTz : T z = z.re • T.linear 1 + z.im • T.linear Complex.I + T 0 := by
    calc T z = T (z +ᵥ (0 : ℂ)) := by simp
      _ = T.linear z +ᵥ T 0 := T.map_vadd 0 z
      _ = T.linear (z.re • (1 : ℂ) + z.im • Complex.I) + T 0 := by rw [← hz, vadd_eq_add]
      _ = z.re • T.linear 1 + z.im • T.linear Complex.I + T 0 := by rw [map_add, map_smul, map_smul]
  ext i; fin_cases i
  · simp [affineEquivHomogMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hTz]; ring
  · simp [affineEquivHomogMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hTz]; ring
  · simp [affineEquivHomogMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Induced projectivity `projLine A ≃ₗ[ℝ] projLine B` from an affine equivalence `T : ℂ ≃ᵃ[ℝ] ℂ`
mapping `A` onto `B`. -/
noncomputable def affineEquivToProjEquiv {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (T : ℂ ≃ᵃ[ℝ] ℂ) (hT : ∀ z : ℂ, z ∈ A ↔ T z ∈ B) :
    projLine A ≃ₗ[ℝ] projLine B :=
  { toFun := fun X ↦ ⟨affineEquivHomogMatrix T *ᵥ X.1, by
      have hX : X.1 ∈ Submodule.span ℝ (homogLift '' (A : Set ℂ)) := X.2
      refine Submodule.span_induction (p := fun Y _ ↦ affineEquivHomogMatrix T *ᵥ Y ∈ projLine B)
        (by rintro _ ⟨z, hz, rfl⟩
            rw [affineEquivHomogMatrix_mulVec_homogLift, ← mem_projLine_homogLift_iff hB]
            exact (hT z).mp hz) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv)
        (fun r _ _ hu ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hu) hX⟩
    invFun := fun Y ↦ ⟨affineEquivHomogMatrix T.symm *ᵥ Y.1, by
      have hY : Y.1 ∈ Submodule.span ℝ (homogLift '' (B : Set ℂ)) := Y.2
      refine Submodule.span_induction
        (p := fun Z _ ↦ affineEquivHomogMatrix T.symm *ᵥ Z ∈ projLine A)
        (by rintro _ ⟨z, hz, rfl⟩
            rw [affineEquivHomogMatrix_mulVec_homogLift, ← mem_projLine_homogLift_iff hA]
            exact (hT (T.symm z)).mpr (by rwa [T.apply_symm_apply])) (by simp)
        (fun _ _ _ _ hu hv ↦ by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hv)
        (fun r _ _ hu ↦ by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ r hu) hY⟩
    map_add' := fun _ _ ↦ Subtype.ext (by
      dsimp only; rw [Submodule.coe_add, Matrix.mulVec_add]; rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (by
      dsimp only; rw [Submodule.coe_smul, Matrix.mulVec_smul]; rfl)
    left_inv := fun X ↦ Subtype.ext (by
      dsimp only
      have hX : X.1 ∈ Submodule.span ℝ (homogLift '' (A : Set ℂ)) := X.2
      refine Submodule.span_induction
        (p := fun Z _ ↦ affineEquivHomogMatrix T.symm *ᵥ (affineEquivHomogMatrix T *ᵥ Z) = Z)
        (by rintro _ ⟨z, _, rfl⟩; simp [affineEquivHomogMatrix_mulVec_homogLift])
        (by simp) (fun _ _ _ _ hu hv ↦ by simp [Matrix.mulVec_add, hu, hv])
        (fun _ _ _ hu ↦ by simp [Matrix.mulVec_smul, hu]) hX)
    right_inv := fun Y ↦ Subtype.ext (by
      dsimp only
      have hY : Y.1 ∈ Submodule.span ℝ (homogLift '' (B : Set ℂ)) := Y.2
      refine Submodule.span_induction
        (p := fun Z _ ↦ affineEquivHomogMatrix T *ᵥ (affineEquivHomogMatrix T.symm *ᵥ Z) = Z)
        (by rintro _ ⟨z, _, rfl⟩; simp [affineEquivHomogMatrix_mulVec_homogLift])
        (by simp) (fun _ _ _ _ hu hv ↦ by simp [Matrix.mulVec_add, hu, hv])
        (fun _ _ _ hu ↦ by simp [Matrix.mulVec_smul, hu]) hY) }

/-- `affineEquivToProjEquiv` maps `homogLift z` to `homogLift (T z)`. -/
theorem affineEquivToProjEquiv_homogLift {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (T : ℂ ≃ᵃ[ℝ] ℂ) (hT : ∀ z : ℂ, z ∈ A ↔ T z ∈ B) {z : ℂ} (hz : z ∈ A) :
    (affineEquivToProjEquiv hA hB T hT
      ⟨homogLift z, (mem_projLine_homogLift_iff hA z).mp hz⟩).1 = homogLift (T z) :=
  affineEquivHomogMatrix_mulVec_homogLift T z

/-- `IsFiniteProjPoint` under `affineEquivToProjEquiv`. -/
theorem isFiniteProjPoint_affineEquivToProjEquiv {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (T : ℂ ≃ᵃ[ℝ] ℂ) (hT : ∀ z : ℂ, z ∈ A ↔ T z ∈ B) {v : projLine A} {z : ℂ}
    (hv : IsFiniteProjPoint v z) :
    IsFiniteProjPoint (affineEquivToProjEquiv hA hB T hT v) (T z) := by
  have hzA : z ∈ A := hv.mem_line hA
  rcases hv with ⟨_, c, hc, hv_eq⟩
  have hv_sub : v =
      c • (⟨homogLift z, (mem_projLine_homogLift_iff hA z).mp hzA⟩ : projLine A) :=
    Subtype.ext (by simp [hv_eq])
  rw [hv_sub, map_smul, isFiniteProjPoint_smul hc]
  refine ⟨?_, 1, one_ne_zero, ?_⟩
  · rw [affineEquivToProjEquiv_homogLift hA hB T hT hzA]; simp
  · rw [affineEquivToProjEquiv_homogLift hA hB T hT hzA, one_smul]

/-- Every projectivity `S : projLine A ≃ₗ[ℝ] projLine B` acts in affine line coordinates as a
nondegenerate fractional-linear transformation `τ ↦ (aτ + b)/(dτ + e)` with `a * e - b * d ≠ 0`. -/
theorem projEquiv_fractional_linear {A B : AffineSubspace ℝ ℂ}
    (hA : Module.finrank ℝ A.direction = 1) (hB : Module.finrank ℝ B.direction = 1)
    (S : projLine A ≃ₗ[ℝ] projLine B) {a₀ u b₀ w : ℂ} (ha₀ : a₀ ∈ A) (hu_mem : u ∈ A.direction)
    (hu_ne : u ≠ 0) (hb₀ : b₀ ∈ B) (hw_mem : w ∈ B.direction) (hw_ne : w ≠ 0) :
    ∃ a b d e : ℝ, a * e - b * d ≠ 0 ∧
      ∀ τ : ℝ, ∃ hτ : homogLift (a₀ + τ • u) ∈ projLine A,
        (S ⟨homogLift (a₀ + τ • u), hτ⟩).1 =
          (d * τ + e) • homogLift b₀ + (a * τ + b) • homogDir w := by
  have ha₁ : a₀ + u ∈ A := by
    rw [add_comm, ← vadd_eq_add]; exact AffineSubspace.vadd_mem_of_mem_direction hu_mem ha₀
  have hA0 : homogLift a₀ ∈ projLine A := (mem_projLine_homogLift_iff hA a₀).mp ha₀
  have hAdir : homogDir u ∈ projLine A := by
    rw [show homogDir u = homogLift (a₀ + u) - homogLift a₀ from by ext i; fin_cases i <;> simp]
    exact Submodule.sub_mem _ ((mem_projLine_homogLift_iff hA _).mp ha₁) hA0
  have hB_span : ∀ Y ∈ projLine B, ∃ c₀ c₁ : ℝ, Y = c₀ • homogLift b₀ + c₁ • homogDir w := by
    intro Y hY
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp
      ((projLine_eq_span_param hB hb₀ hw_mem hw_ne).2 ▸ hY)
    exact ⟨c₀, c₁, hc.symm⟩
  let eA0 : projLine A := ⟨homogLift a₀, hA0⟩
  let eA1 : projLine A := ⟨homogDir u, hAdir⟩
  obtain ⟨e, b, hb_eq⟩ := hB_span (S eA0).1 (S eA0).2
  obtain ⟨d, a, ha_eq⟩ := hB_span (S eA1).1 (S eA1).2
  have hdet : a * e - b * d ≠ 0 := by
    intro h0
    have hli : LinearIndependent ℝ ![eA0, eA1] := LinearIndependent.pair_iff.mpr fun s t hst ↦ by
      have hsub := congrArg (fun v : projLine A ↦ v.1) hst
      have h2c : s = 0 := by simpa [eA0, eA1] using congrFun hsub 2
      subst h2c
      have h0c : t * u.re = 0 := by simpa [eA0, eA1] using congrFun hsub 0
      have h1c : t * u.im = 0 := by simpa [eA0, eA1] using congrFun hsub 1
      rcases eq_or_ne t 0 with rfl | ht0
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hu_ne (Complex.ext ((mul_eq_zero.mp h0c).resolve_left ht0)
          ((mul_eq_zero.mp h1c).resolve_left ht0)))
    have hSli : LinearIndependent ℝ ![S eA0, S eA1] := by
      convert hli.map' S.toLinearMap S.ker; ext j; fin_cases j <;> rfl
    have hdep : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • (S eA0).1 + c₂ • (S eA1).1 = 0 := by
      by_cases hde : d = 0 ∧ e = 0
      · rcases hde with ⟨rfl, rfl⟩
        by_cases ha0' : a = 0
        · exact ⟨0, 1, Or.inr one_ne_zero, by simp [ha_eq, ha0']⟩
        · exact ⟨a, -b, Or.inl ha0', by
            rw [hb_eq, ha_eq]; ext i; fin_cases i <;> simp <;> ring⟩
      · refine ⟨-d, e, (not_and_or.mp hde).imp neg_ne_zero.mpr id, ?_⟩
        rw [hb_eq, ha_eq]
        ext i; fin_cases i <;> simp
        · linear_combination w.re * h0
        · linear_combination w.im * h0
        · ring
    obtain ⟨c₁, c₂, hc, hsum⟩ := hdep
    have h0' := LinearIndependent.pair_iff.mp hSli c₁ c₂ (Subtype.ext hsum)
    rcases hc with hc₁ | hc₂ <;> [exact hc₁ h0'.1; exact hc₂ h0'.2]
  refine ⟨a, b, d, e, hdet, fun τ ↦ ?_⟩
  have hτ : a₀ + τ • u ∈ A := by
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ τ hu_mem) ha₀
  have hτ_proj : homogLift (a₀ + τ • u) ∈ projLine A := (mem_projLine_homogLift_iff hA _).mp hτ
  refine ⟨hτ_proj, ?_⟩
  have hvec : (⟨homogLift (a₀ + τ • u), hτ_proj⟩ : projLine A) = eA0 + τ • eA1 := by
    ext i; fin_cases i <;> simp [eA0, eA1]
  rw [hvec, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, hb_eq, ha_eq]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end Projectivities

end Papers.arxiv_2609_26058
