module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan McRobie, "A Complete Graphic Statics
   for Rigid-Jointed 3D Frames. Part 2: Homology of loops", arXiv:2603.12093,
   https://arxiv.org/abs/2603.12093v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12093.K5Varieties

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# 2D $K_5$ Varieties, Planarized Crossing Airy Dual, and 4D 5-Cell Lifts

This module continues `Papers.arxiv_2603_12093.K5Varieties` by formalizing the planar 2D
varieties of $K_5$, the crossing-planarized 2D Airy/Maxwell reciprocal, and non-degenerate 4D
5-cell lifts under standard Lean axioms, following Allan McRobie, *A Complete Graphic Statics
for Rigid-Jointed 3D Frames. Part 2: Homology of loops* (`arXiv:2603.12093`, §3.1, lines
213–216, Figs. 5–6):

1. **Planarized 1-crossing 2D $K_5$ and Airy/Maxwell reciprocal**: `k5OneCrossingPos3D`, crossing
   intersection `k5OneCrossing_bars_b_x_intersect` at `(0, -1/5)`, 6-node 12-bar planarization
   `k5PlanarGraph` (`E = 3V - 6`, 4-regular, 7 non-degenerate triangular faces), explicit
   piecewise-linear Airy stress function and Maxwell reciprocal closing around every node
   (`k5PlanarMaxwellAxialWitness`), and crossing parallelogram pushforward to strictly nonzero
   `k5OneCrossingAxialWitness`.
2. **2D pentagram and coned-square $K_5$**: regular pentagon/pentagram (`k5PentagonPos`,
   `k5PentagonPos_injective`, `k5PentagonAxialWitness`) and coned square (`k5SquareInnerPos`,
   `k5SquareInnerAxialWitness`).
3. **4D 5-cell lifts**: explicit non-degenerate 4D 5-cells (`4 × 4` determinant `≠ 0`) projecting
   to all six 3D and 2D $K_5$ varieties (`k5InteriorLift4D` through `k5SquareInnerLift4D`).

## Main declarations

* `Papers.arxiv_2603_12093.k5OneCrossingPos2D`,
  `Papers.arxiv_2603_12093.k5OneCrossingPos3D`,
  `Papers.arxiv_2603_12093.k5OneCrossing_bars_b_x_intersect`,
  `Papers.arxiv_2603_12093.K5PlanarNode`, `Papers.arxiv_2603_12093.K5PlanarBar`,
  `Papers.arxiv_2603_12093.k5PlanarGraph`,
  `Papers.arxiv_2603_12093.k5Planar_euler_planar_equality`,
  `Papers.arxiv_2603_12093.k5PlanarGraph_fourRegular`,
  `Papers.arxiv_2603_12093.k5Planar_interior_triangles_nondegenerate`,
  `Papers.arxiv_2603_12093.k5Planar_airy_incidence`,
  `Papers.arxiv_2603_12093.k5Planar_dual_polygons_closed`,
  `Papers.arxiv_2603_12093.k5Planar_maxwell_perp_and_nonzero`,
  `Papers.arxiv_2603_12093.k5PlanarMaxwellAxialWitness`,
  `Papers.arxiv_2603_12093.k5PlanarMaxwell_crossing_parallelogram`,
  `Papers.arxiv_2603_12093.k5OneCrossingAxialWitness`
* `Papers.arxiv_2603_12093.k5PentagonPos`, `Papers.arxiv_2603_12093.k5PentagonPos_injective`,
  `Papers.arxiv_2603_12093.k5PentagonAxialWitness`,
  `Papers.arxiv_2603_12093.k5SquareInnerPos`,
  `Papers.arxiv_2603_12093.k5SquareInnerAxialWitness`
* `Papers.arxiv_2603_12093.k5FiveCellMatrix`, `Papers.arxiv_2603_12093.projPlane3D`,
  `Papers.arxiv_2603_12093.liftPlanarTo4D`,
  `Papers.arxiv_2603_12093.k5InteriorLift4D`,
  `Papers.arxiv_2603_12093.k5InteriorLift4D_proj_and_det`,
  `Papers.arxiv_2603_12093.k5ExteriorLift4D`,
  `Papers.arxiv_2603_12093.k5ExteriorLift4D_proj_and_det`,
  `Papers.arxiv_2603_12093.k5PlanarConedLift4D`,
  `Papers.arxiv_2603_12093.k5PlanarConedLift4D_proj_and_det`,
  `Papers.arxiv_2603_12093.k5OneCrossingLift4D`,
  `Papers.arxiv_2603_12093.k5OneCrossingLift4D_proj_and_det`,
  `Papers.arxiv_2603_12093.k5PentagonLift4D`,
  `Papers.arxiv_2603_12093.k5PentagonLift4D_proj_and_det`,
  `Papers.arxiv_2603_12093.k5SquareInnerLift4D`,
  `Papers.arxiv_2603_12093.k5SquareInnerLift4D_proj_and_det`

## Source correspondence

Source file: `main.tex` (§3.1, lines 213–216, Figs. 5–6):

* 1-crossing planar $K_5$, planarization, and Airy/Maxwell reciprocal: `k5OneCrossingPos3D`,
  `k5OneCrossing_bars_b_x_intersect`, `k5PlanarGraph`, `k5Planar_euler_planar_equality`,
  `k5PlanarGraph_fourRegular`, `k5Planar_interior_triangles_nondegenerate`,
  `k5Planar_airy_incidence`, `k5Planar_dual_polygons_closed`,
  `k5Planar_maxwell_perp_and_nonzero`, `k5PlanarMaxwellAxialWitness`,
  `k5PlanarMaxwell_crossing_parallelogram`, `k5OneCrossingAxialWitness`.
* Regular pentagram, coned square, and 4D 5-cell lifts: `k5PentagonPos`,
  `k5PentagonPos_injective`, `k5PentagonAxialWitness`, `k5SquareInnerPos`,
  `k5SquareInnerAxialWitness`, and `k5InteriorLift4D_proj_and_det` through
  `k5SquareInnerLift4D_proj_and_det`.

## Formalization Notes

None.
-/

public section

open Matrix Module
open scoped Affine Graph

namespace Papers.arxiv_2603_12093

/-! ### Private Helpers -/

private theorem finset_sum_finsupp_single_cp {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) (a : α) :
    (∑ x ∈ s, Finsupp.single x (f x)) a = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases hax : a = x
    · subst hax; simp [hx]
    · simp [hax, Ne.symm hax]

private theorem axialForceOfDensity_sum_eval_cp {V E : Type*} [DecidableEq V] {G : Graph V E}
    (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (s : Finset G.edgeSet) (w : G.edgeSet → ℝ) (v : G.vertexSet) (i : Fin 3) :
    vecBoundary o (Fin 3 → ℝ)
      (axialForceOfDensity pos o (∑ e ∈ s, Finsupp.single e (w e))) v i =
      ∑ e ∈ s, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then 1 else 0) - (if o.tail e = v then 1 else 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s hes ih =>
    rw [Finset.sum_insert hes, Finset.sum_insert hes, map_add, map_add, Finsupp.add_apply,
      Pi.add_apply, ih]
    congr 1
    have hs : axialForceOfDensity pos o (Finsupp.single e (w e)) =
        Finsupp.single e (w e • (pos (o.head e) - pos (o.tail e))) := by
      ext f j
      by_cases hfe : f = e
      · subst hfe; simp [axialForceOfDensity_apply]
      · simp [axialForceOfDensity_apply, Finsupp.single_eq_of_ne hfe]
    rw [hs, vecBoundary_single]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, Pi.sub_apply]
    by_cases hh : o.head e = v <;> by_cases ht : o.tail e = v <;> simp [hh, ht]

private noncomputable def mkAxialSelfStressCp {V E : Type*} [DecidableEq V] {G : Graph V E}
    [Fintype G.edgeSet] (pos : G.vertexSet → (Fin 3 → ℝ)) (o : G.Orientation)
    (w : G.edgeSet → ℝ)
    (hbal : ∀ v : G.vertexSet, ∀ i : Fin 3,
      ∑ e : G.edgeSet, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then (1 : ℝ) else 0) - (if o.tail e = v then 1 else 0)) = 0) :
    AxialSelfStress pos o :=
  ⟨∑ e : G.edgeSet, Finsupp.single e (w e), by
    rw [mem_axialSelfStress_iff]
    ext v i
    rw [Finsupp.zero_apply, Pi.zero_apply, axialForceOfDensity_sum_eval_cp]
    exact hbal v i⟩

private theorem mkAxialSelfStressCp_apply {V E : Type*} [DecidableEq V] {G : Graph V E}
    [Fintype G.edgeSet] (pos : G.vertexSet → (Fin 3 → ℝ))
    (o : G.Orientation) (w : G.edgeSet → ℝ)
    (hbal : ∀ v : G.vertexSet, ∀ i : Fin 3,
      ∑ e : G.edgeSet, w e * (pos (o.head e) i - pos (o.tail e) i) *
        ((if o.head e = v then (1 : ℝ) else 0) - (if o.tail e = v then 1 else 0)) = 0)
    (e : G.edgeSet) : (mkAxialSelfStressCp pos o w hbal).1 e = w e := by
  classical
  change (∑ f : G.edgeSet, Finsupp.single f (w f)) e = w e
  rw [finset_sum_finsupp_single_cp]; simp

private theorem k5Tail_apply_cp (bar : K5Bar) :
    k5Tail bar = match bar with
      | .a | .b | .c | .w => .o | .p | .y => .v2 | .q | .z => .v3 | .r | .x => .v1 := by
  cases bar <;> rfl

private theorem k5Head_apply_cp (bar : K5Bar) :
    k5Head bar = match bar with
      | .a => .v1 | .b => .v2 | .c => .v3 | .w => .v4
      | .p => .v3 | .q => .v1 | .r => .v2 | .x | .y | .z => .v4 := by
  cases bar <;> rfl

private theorem k5Bar_sum_cp {M : Type*} [AddCommMonoid M] (f : k5Graph.edgeSet → M) :
    (∑ e : k5Graph.edgeSet, f e) =
      f ⟨.a, Set.mem_univ _⟩ + f ⟨.b, Set.mem_univ _⟩ + f ⟨.c, Set.mem_univ _⟩ +
        f ⟨.w, Set.mem_univ _⟩ + f ⟨.p, Set.mem_univ _⟩ + f ⟨.q, Set.mem_univ _⟩ +
        f ⟨.r, Set.mem_univ _⟩ + f ⟨.x, Set.mem_univ _⟩ + f ⟨.y, Set.mem_univ _⟩ +
        f ⟨.z, Set.mem_univ _⟩ := by
  have heq : (Finset.univ : Finset k5Graph.edgeSet) =
      ({⟨.a, Set.mem_univ _⟩, ⟨.b, Set.mem_univ _⟩, ⟨.c, Set.mem_univ _⟩,
        ⟨.w, Set.mem_univ _⟩, ⟨.p, Set.mem_univ _⟩, ⟨.q, Set.mem_univ _⟩,
        ⟨.r, Set.mem_univ _⟩, ⟨.x, Set.mem_univ _⟩, ⟨.y, Set.mem_univ _⟩,
        ⟨.z, Set.mem_univ _⟩} : Finset k5Graph.edgeSet) := by decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private theorem embed3D_eval (u : Fin 3 → ℝ) (h : ℝ) :
    embed3D u h = ![u 0, u 1, u 2, h] := by
  ext i
  fin_cases i
  · exact embed3D_castSucc u h 0
  · exact embed3D_castSucc u h 1
  · exact embed3D_castSucc u h 2
  · exact embed3D_three u h

/-! ### 1. 2D 1-Crossing $K_5$, Planarization, and Airy/Maxwell Reciprocal -/

section K5PlanarAndCrossingDual

/-- 2D coordinates of the 1-crossing planar embedding of $K_5$: outer triangle `v1=(-2,-1)`,
`v2=(2,-1)`, `v3=(0,2)` containing interior vertices `o=(-1/2,0)` and `v4=(1/2,0)`. -/
@[expose] noncomputable def k5OneCrossingPos2D : K5Node → (Fin 2 → ℝ)
  | .v1 => ![-2, -1] | .v2 => ![2, -1] | .v3 => ![0, 2]
  | .o => ![-1 / 2, 0] | .v4 => ![1 / 2, 0]

/-- 3D embedding in the plane $z = 0$ corresponding to `k5OneCrossingPos2D`. -/
@[expose] noncomputable def k5OneCrossingPos3D : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨v, _⟩ => ![k5OneCrossingPos2D v 0, k5OneCrossingPos2D v 1, 0]

/-- `k5OneCrossingPos3D` lies in $z = 0$. -/
theorem k5OneCrossingPos3D_planar (v : k5Graph.vertexSet) : k5OneCrossingPos3D v 2 = 0 := by
  rcases v with ⟨_, _⟩; rfl

/-- In `k5OneCrossingPos2D`, bar `b` (`o → v2`) and bar `x` (`v1 → v4`) cross strictly interior
to both segments at `c := ![0, -1 / 5]`. -/
theorem k5OneCrossing_bars_b_x_intersect :
    let c : Fin 2 → ℝ := ![0, -1 / 5]
    (4 / 5 : ℝ) • k5OneCrossingPos2D .o + (1 / 5 : ℝ) • k5OneCrossingPos2D .v2 = c ∧
      (1 / 5 : ℝ) • k5OneCrossingPos2D .v1 + (4 / 5 : ℝ) • k5OneCrossingPos2D .v4 = c ∧
      c ∈ openSegment ℝ (k5OneCrossingPos2D .o) (k5OneCrossingPos2D .v2) ∧
      c ∈ openSegment ℝ (k5OneCrossingPos2D .v1) (k5OneCrossingPos2D .v4) := by
  intro c
  have hb : (4 / 5 : ℝ) • k5OneCrossingPos2D .o + (1 / 5 : ℝ) • k5OneCrossingPos2D .v2 = c := by
    ext i; fin_cases i <;> norm_num [k5OneCrossingPos2D, c]
  have hx : (1 / 5 : ℝ) • k5OneCrossingPos2D .v1 + (4 / 5 : ℝ) • k5OneCrossingPos2D .v4 = c := by
    ext i; fin_cases i <;> norm_num [k5OneCrossingPos2D, c]
  exact ⟨hb, hx,
    ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, hb⟩,
    ⟨1 / 5, 4 / 5, by norm_num, by norm_num, by norm_num, hx⟩⟩

/-- The six nodes of the crossing-planarized $K_5$ graph: the five $K_5$ nodes plus `c`. -/
inductive K5PlanarNode : Type
  | o | v1 | v2 | v3 | v4 | c
  deriving DecidableEq, Repr

instance : Fintype K5PlanarNode where
  elems := ⟨([.o, .v1, .v2, .v3, .v4, .c] : List K5PlanarNode), by decide⟩
  complete u := by cases u <;> simp

/-- The twelve bars of the planarized $K_5$ triangulation: eight unsplit $K_5$ bars plus split
segments `b1 (o→c), b2 (c→v2), x1 (v1→c), x2 (c→v4)`. -/
inductive K5PlanarBar : Type
  | a | b1 | b2 | c_bar | w | p | q | r | x1 | x2 | y | z
  deriving DecidableEq, Repr

instance : Fintype K5PlanarBar where
  elems := ⟨([.a, .b1, .b2, .c_bar, .w, .p, .q, .r, .x1, .x2, .y, .z] : List K5PlanarBar),
    by decide⟩
  complete e := by cases e <;> simp

/-- Initial (tail) node of each bar in `k5PlanarGraph`. -/
@[expose] def k5PlanarTail : K5PlanarBar → K5PlanarNode
  | .a | .b1 | .c_bar | .w => .o | .b2 | .x2 => .c
  | .x1 | .r => .v1 | .p | .y => .v2 | .q | .z => .v3

/-- Final (head) node of each bar in `k5PlanarGraph`. -/
@[expose] def k5PlanarHead : K5PlanarBar → K5PlanarNode
  | .a | .q => .v1 | .b1 | .x1 => .c | .b2 | .r => .v2
  | .c_bar | .p => .v3 | .w | .x2 | .y | .z => .v4

/-- The 6-node, 12-bar planarized $K_5$ triangulation multigraph. -/
@[expose] def k5PlanarGraph : Graph K5PlanarNode K5PlanarBar :=
  ofEndpoints k5PlanarTail k5PlanarHead

/-- Unfolding identity for `k5PlanarGraph`. -/
theorem k5PlanarGraph_def : k5PlanarGraph = ofEndpoints k5PlanarTail k5PlanarHead := rfl

/-- Canonical edge orientation on `k5PlanarGraph`. -/
@[expose] def k5PlanarOrientation : k5PlanarGraph.Orientation :=
  canonicalOrientation k5PlanarTail k5PlanarHead

@[simp, grind =]
theorem k5PlanarOrientation_tail (e : k5PlanarGraph.edgeSet) :
    k5PlanarOrientation.tail e = ⟨k5PlanarTail e.1, Set.mem_univ _⟩ := rfl

@[simp, grind =]
theorem k5PlanarOrientation_head (e : k5PlanarGraph.edgeSet) :
    k5PlanarOrientation.head e = ⟨k5PlanarHead e.1, Set.mem_univ _⟩ := rfl

instance : Fintype k5PlanarGraph.edgeSet :=
  Fintype.ofEquiv K5PlanarBar
    { toFun := fun bar ↦ ⟨bar, Set.mem_univ _⟩, invFun := fun e ↦ e.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- `k5PlanarGraph` has 6 vertices. -/
theorem k5Planar_ncard_vertexSet : V(k5PlanarGraph).ncard = 6 := by
  rw [k5PlanarGraph_def, vertexSet_ofEndpoints, Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- `k5PlanarGraph` has 12 edges. -/
theorem k5Planar_ncard_edgeSet : E(k5PlanarGraph).ncard = 12 := by
  rw [k5PlanarGraph_def, edgeSet_ofEndpoints, Set.ncard_univ, Nat.card_eq_fintype_card]; decide

/-- Adding the crossing node turns the $K_5$ Euler obstruction (`10 > 9`) into exact planar
triangulation equality `E = 3 * V - 6` (`12 = 3 * 6 - 6`). -/
theorem k5Planar_euler_planar_equality :
    3 ≤ V(k5PlanarGraph).ncard ∧ E(k5PlanarGraph).ncard = 3 * V(k5PlanarGraph).ncard - 6 := by
  rw [k5Planar_ncard_vertexSet, k5Planar_ncard_edgeSet]; decide

/-- Every vertex of `k5PlanarGraph` has degree 4 (`k5PlanarGraph` is 4-regular). -/
theorem k5PlanarGraph_fourRegular (v : k5PlanarGraph.vertexSet) :
    Nat.card {e : k5PlanarGraph.edgeSet //
      k5PlanarOrientation.tail e = v ∨ k5PlanarOrientation.head e = v} = 4 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases v with ⟨v, hv⟩
  have heq : ∀ e : k5PlanarGraph.edgeSet,
      (k5PlanarOrientation.tail e = ⟨v, hv⟩ ∨ k5PlanarOrientation.head e = ⟨v, hv⟩) ↔
        (k5PlanarTail e.1 = v ∨ k5PlanarHead e.1 = v) := fun e ↦ by
    simp [k5PlanarOrientation_tail, k5PlanarOrientation_head, Subtype.ext_iff]
  simp_rw [Finset.card_filter, heq]; cases v <;> decide

/-- 2D vertex positions of the planarized $K_5$ triangulation (`c = (0, -1/5)`). -/
@[expose] noncomputable def k5PlanarPos2D : K5PlanarNode → (Fin 2 → ℝ)
  | .v1 => ![-2, -1] | .v2 => ![2, -1] | .v3 => ![0, 2]
  | .o => ![-1 / 2, 0] | .v4 => ![1 / 2, 0] | .c => ![0, -1 / 5]

/-- 3D embedding of `k5PlanarGraph` in $z = 0$. -/
@[expose] noncomputable def k5PlanarPos3D : k5PlanarGraph.vertexSet → (Fin 3 → ℝ)
  | ⟨v, _⟩ => ![k5PlanarPos2D v 0, k5PlanarPos2D v 1, 0]

/-- The 8 planar regions (outer triangle `ext` plus 7 interior triangles) of `k5PlanarGraph`. -/
inductive K5PlanarFace : Type
  | ext | fT | fTL | fTR | fW | fN | fE | fS
  deriving DecidableEq, Repr

instance : Fintype K5PlanarFace where
  elems := ⟨([.ext, .fT, .fTL, .fTR, .fW, .fN, .fE, .fS] : List K5PlanarFace), by decide⟩
  complete F := by cases F <;> simp

/-- Ordered vertex triple `(a, b, c)` bounding each face of `k5PlanarGraph`. -/
@[expose] def k5PlanarFaceVertices : K5PlanarFace → Fin 3 → K5PlanarNode
  | .ext => ![.v1, .v2, .v3] | .fT => ![.v3, .o, .v4]
  | .fTL => ![.v3, .v1, .o] | .fTR => ![.v3, .v4, .v2]
  | .fW => ![.o, .v1, .c] | .fN => ![.o, .c, .v4]
  | .fE => ![.v4, .c, .v2] | .fS => ![.v1, .v2, .c]

/-- Twice the signed 2D area (`2 × 2` determinant) of a triangle `(a, b, c)`. -/
@[expose] noncomputable def k5PlanarFaceDet (F : K5PlanarFace) : ℝ :=
  let a := k5PlanarPos2D (k5PlanarFaceVertices F 0)
  let b := k5PlanarPos2D (k5PlanarFaceVertices F 1)
  let c := k5PlanarPos2D (k5PlanarFaceVertices F 2)
  Matrix.det !![b 0 - a 0, b 1 - a 1; c 0 - a 0, c 1 - a 1]

/-- Every one of the 7 interior triangular faces (and the outer bounding triangle) has strictly
positive 2D determinant, and the 7 interior areas sum to the outer triangle area (`12`). -/
theorem k5Planar_interior_triangles_nondegenerate :
    (∀ F : K5PlanarFace, 0 < k5PlanarFaceDet F ∧ k5PlanarFaceDet F ≠ 0) ∧
      k5PlanarFaceDet .fT + k5PlanarFaceDet .fTL + k5PlanarFaceDet .fTR + k5PlanarFaceDet .fW +
        k5PlanarFaceDet .fN + k5PlanarFaceDet .fE + k5PlanarFaceDet .fS =
        k5PlanarFaceDet .ext := by
  have hpos : ∀ F : K5PlanarFace, 0 < k5PlanarFaceDet F := fun F ↦ by
    cases F <;>
      simp [k5PlanarFaceDet, k5PlanarFaceVertices, k5PlanarPos2D, Matrix.det_fin_two] <;> norm_num
  refine ⟨fun F ↦ ⟨hpos F, (hpos F).ne'⟩, ?_⟩
  simp [k5PlanarFaceDet, k5PlanarFaceVertices, k5PlanarPos2D, Matrix.det_fin_two]; norm_num

/-- Piecewise-linear Airy stress function nodal values on `K5PlanarNode`. -/
@[expose] def k5PlanarAiryF : K5PlanarNode → ℝ
  | .v1 | .v2 | .v3 => 0 | .o | .v4 => 1 | .c => 2

/-- Dual 2D Airy gradient positions `g_F ∈ ℝ²` of the 8 faces of `k5PlanarGraph`. -/
@[expose] noncomputable def k5PlanarDualGrad : K5PlanarFace → (Fin 2 → ℝ)
  | .ext => ![0, 0] | .fT => ![0, -1 / 2]
  | .fTL => ![6 / 5, -4 / 5] | .fTR => ![-6 / 5, -4 / 5]
  | .fW => ![3 / 2, -5 / 4] | .fN => ![0, -5]
  | .fE => ![-3 / 2, -5 / 4] | .fS => ![0, 5 / 2]

/-- Dual Legendre scalar `φ_F` of each face `F : K5PlanarFace`. -/
@[expose] noncomputable def k5PlanarAiryPhi : K5PlanarFace → ℝ
  | .ext => 0 | .fT => -1 | .fTL | .fTR => -8 / 5
  | .fW | .fE => -7 / 4 | .fN => -1 | .fS => -5 / 2

/-- **Exact 2D Airy/Legendre incidence**: `g_F ⬝ᵥ p_v - φ_F = f_v` on every face `F` and each
of its three bounding vertices `v`. -/
theorem k5Planar_airy_incidence (F : K5PlanarFace) (k : Fin 3) :
    k5PlanarDualGrad F ⬝ᵥ k5PlanarPos2D (k5PlanarFaceVertices F k) - k5PlanarAiryPhi F =
      k5PlanarAiryF (k5PlanarFaceVertices F k) := by
  cases F <;> fin_cases k <;>
    norm_num [k5PlanarDualGrad, k5PlanarPos2D, k5PlanarFaceVertices, k5PlanarAiryPhi,
      k5PlanarAiryF, dotProduct, Fin.sum_univ_two]

/-- Left face of each oriented bar `e : K5PlanarBar`. -/
@[expose] def k5PlanarLeftFace : K5PlanarBar → K5PlanarFace
  | .a | .x1 => .fW | .b1 | .x2 => .fN | .b2 | .y => .fE
  | .c_bar | .q => .fTL | .w => .fT | .p | .z => .fTR | .r => .fS

/-- Right face of each oriented bar `e : K5PlanarBar`. -/
@[expose] def k5PlanarRightFace : K5PlanarBar → K5PlanarFace
  | .a => .fTL | .b1 => .fW | .b2 | .x1 => .fS | .c_bar | .z => .fT
  | .w => .fN | .p | .q | .r => .ext | .x2 => .fE | .y => .fTR

/-- 2D Maxwell reciprocal force vector `rot90(g_R - g_L)` of each bar of `k5PlanarGraph`. -/
@[expose] noncomputable def k5PlanarMaxwellForce2D (e : K5PlanarBar) : Fin 2 → ℝ :=
  let d := k5PlanarDualGrad (k5PlanarRightFace e) - k5PlanarDualGrad (k5PlanarLeftFace e)
  ![-d 1, d 0]

/-- 3D embedding in $z = 0$ of `k5PlanarMaxwellForce2D e`. -/
@[expose] noncomputable def k5PlanarMaxwellForce3D (e : K5PlanarBar) : Fin 3 → ℝ :=
  ![k5PlanarMaxwellForce2D e 0, k5PlanarMaxwellForce2D e 1, 0]

/-- **Closed dual polygons around every node of `k5PlanarGraph`**: the signed nodal sum of dual
edge vectors `g_R - g_L` vanishes identically at every node `v`. -/
theorem k5Planar_dual_polygons_closed (v : K5PlanarNode) :
    (∑ e : K5PlanarBar,
      ((if k5PlanarHead e = v then (1 : ℝ) else 0) -
       (if k5PlanarTail e = v then 1 else 0)) •
      (k5PlanarDualGrad (k5PlanarRightFace e) - k5PlanarDualGrad (k5PlanarLeftFace e))) = 0 := by
  have huniv : (Finset.univ : Finset K5PlanarBar) =
      {.a, .b1, .b2, .c_bar, .w, .p, .q, .r, .x1, .x2, .y, .z} := by decide
  ext i
  rw [Finset.sum_apply, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  cases v <;> fin_cases i <;>
    simp [k5PlanarHead, k5PlanarTail, k5PlanarRightFace, k5PlanarLeftFace,
      k5PlanarDualGrad] <;> norm_num

/-- **Maxwell reciprocal perpendicularity and non-degeneracy**: every dual edge `g_R - g_L` is
orthogonal to its primal bar `pos2D(head) - pos2D(tail)` and strictly nonzero. -/
theorem k5Planar_maxwell_perp_and_nonzero (e : K5PlanarBar) :
    (k5PlanarDualGrad (k5PlanarRightFace e) - k5PlanarDualGrad (k5PlanarLeftFace e)) ⬝ᵥ
        (k5PlanarPos2D (k5PlanarHead e) - k5PlanarPos2D (k5PlanarTail e)) = 0 ∧
      k5PlanarMaxwellForce2D e ≠ 0 := by
  refine ⟨?_, ?_⟩
  · cases e <;> norm_num [k5PlanarRightFace, k5PlanarLeftFace, k5PlanarDualGrad, k5PlanarHead,
      k5PlanarTail, k5PlanarPos2D, dotProduct, Fin.sum_univ_two]
  · intro h0
    have h01 : k5PlanarMaxwellForce2D e 0 = 0 ∧ k5PlanarMaxwellForce2D e 1 = 0 :=
      ⟨congrFun h0 0, congrFun h0 1⟩
    cases e <;> norm_num [k5PlanarMaxwellForce2D, k5PlanarRightFace, k5PlanarLeftFace,
      k5PlanarDualGrad] at h01

private noncomputable def k5PlanarMaxwellWeight (e : k5PlanarGraph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .y => 3 / 10 | .b1 | .x2 => -15 / 2 | .b2 | .x1 => -15 / 8
  | .c_bar | .z => -3 / 5 | .w => 9 / 2 | .p | .q => 2 / 5 | .r => 5 / 8

private theorem k5PlanarBar_sum {M : Type*} [AddCommMonoid M] (f : k5PlanarGraph.edgeSet → M) :
    (∑ e : k5PlanarGraph.edgeSet, f e) =
      f ⟨.a, Set.mem_univ _⟩ + f ⟨.b1, Set.mem_univ _⟩ + f ⟨.b2, Set.mem_univ _⟩ +
        f ⟨.c_bar, Set.mem_univ _⟩ + f ⟨.w, Set.mem_univ _⟩ + f ⟨.p, Set.mem_univ _⟩ +
        f ⟨.q, Set.mem_univ _⟩ + f ⟨.r, Set.mem_univ _⟩ + f ⟨.x1, Set.mem_univ _⟩ +
        f ⟨.x2, Set.mem_univ _⟩ + f ⟨.y, Set.mem_univ _⟩ + f ⟨.z, Set.mem_univ _⟩ := by
  have heq : (Finset.univ : Finset k5PlanarGraph.edgeSet) =
      ({⟨.a, Set.mem_univ _⟩, ⟨.b1, Set.mem_univ _⟩, ⟨.b2, Set.mem_univ _⟩,
        ⟨.c_bar, Set.mem_univ _⟩, ⟨.w, Set.mem_univ _⟩, ⟨.p, Set.mem_univ _⟩,
        ⟨.q, Set.mem_univ _⟩, ⟨.r, Set.mem_univ _⟩, ⟨.x1, Set.mem_univ _⟩,
        ⟨.x2, Set.mem_univ _⟩, ⟨.y, Set.mem_univ _⟩,
        ⟨.z, Set.mem_univ _⟩} : Finset k5PlanarGraph.edgeSet) := by decide
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

/-- Nonzero purely axial self-stress on `k5PlanarGraph` induced by the 2D Airy/Maxwell reciprocal
`k5PlanarDualGrad`. -/
noncomputable def k5PlanarMaxwellAxialWitness :
    AxialSelfStress k5PlanarPos3D k5PlanarOrientation :=
  mkAxialSelfStressCp k5PlanarPos3D k5PlanarOrientation k5PlanarMaxwellWeight (by
    intro ⟨v, _⟩ i
    rw [k5PlanarBar_sum]
    cases v <;> fin_cases i <;>
      simp [k5PlanarMaxwellWeight, k5PlanarPos3D, k5PlanarPos2D, k5PlanarOrientation_head,
        k5PlanarOrientation_tail, k5PlanarHead, k5PlanarTail, Subtype.ext_iff] <;> norm_num)

/-- Every bar of `k5PlanarMaxwellAxialWitness` carries the exact rotated dual edge force
`k5PlanarMaxwellForce3D` and has strictly nonzero force density. -/
theorem k5PlanarMaxwellAxialWitness_strictly_nonzero :
    (∀ e : k5PlanarGraph.edgeSet, k5PlanarMaxwellAxialWitness.1 e ≠ 0) ∧
      (∀ e : k5PlanarGraph.edgeSet,
        axialForceOfDensity k5PlanarPos3D k5PlanarOrientation k5PlanarMaxwellAxialWitness.1 e =
          k5PlanarMaxwellForce3D e.1) := by
  refine ⟨fun ⟨e, _⟩ ↦ ?_, fun ⟨e, _⟩ ↦ ?_⟩
  · rw [k5PlanarMaxwellAxialWitness, mkAxialSelfStressCp_apply]
    cases e <;> norm_num [k5PlanarMaxwellWeight]
  · rw [axialForceOfDensity_apply, k5PlanarMaxwellAxialWitness, mkAxialSelfStressCp_apply]
    ext i; cases e <;> fin_cases i <;>
      norm_num [k5PlanarMaxwellWeight, k5PlanarPos3D, k5PlanarPos2D, k5PlanarHead, k5PlanarTail,
        k5PlanarMaxwellForce3D, k5PlanarMaxwellForce2D, k5PlanarRightFace, k5PlanarLeftFace,
        k5PlanarDualGrad]

/-- **Crossing-node parallelogram identity**: the four dual faces `(fW, fN, fE, fS)` around the
crossing node `c` form a non-degenerate parallelogram in `ℝ²`, so the split Maxwell bar forces
match identically (`F(o→c) = F(c→v2)` and `F(v1→c) = F(c→v4)`). -/
theorem k5PlanarMaxwell_crossing_parallelogram :
    k5PlanarDualGrad .fN - k5PlanarDualGrad .fW = k5PlanarDualGrad .fE - k5PlanarDualGrad .fS ∧
      k5PlanarDualGrad .fW - k5PlanarDualGrad .fS =
        k5PlanarDualGrad .fN - k5PlanarDualGrad .fE ∧
      k5PlanarDualGrad .fN - k5PlanarDualGrad .fW ≠ 0 ∧
      k5PlanarDualGrad .fW - k5PlanarDualGrad .fS ≠ 0 ∧
      k5PlanarMaxwellForce3D .b1 = k5PlanarMaxwellForce3D .b2 ∧
      k5PlanarMaxwellForce3D .x1 = k5PlanarMaxwellForce3D .x2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [k5PlanarDualGrad]
  · ext i; fin_cases i <;> norm_num [k5PlanarDualGrad]
  · intro h; have h0 := congrFun h 0; norm_num [k5PlanarDualGrad] at h0
  · intro h; have h0 := congrFun h 0; norm_num [k5PlanarDualGrad] at h0
  · ext i; fin_cases i <;> norm_num [k5PlanarMaxwellForce3D, k5PlanarMaxwellForce2D,
      k5PlanarRightFace, k5PlanarLeftFace, k5PlanarDualGrad]
  · ext i; fin_cases i <;> norm_num [k5PlanarMaxwellForce3D, k5PlanarMaxwellForce2D,
      k5PlanarRightFace, k5PlanarLeftFace, k5PlanarDualGrad]

private noncomputable def k5OneCrossingWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .y => 3 / 10 | .b | .x => -3 / 2 | .c | .z => -3 / 5
  | .w => 9 / 2 | .p | .q => 2 / 5 | .r => 5 / 8

/-- Strictly-nonzero-on-every-bar axial self-stress on the 1-crossing planar $K_5$ configuration
`k5OneCrossingPos3D`, pushed forward from `k5PlanarMaxwellAxialWitness` via the crossing
parallelogram. -/
noncomputable def k5OneCrossingAxialWitness :
    AxialSelfStress k5OneCrossingPos3D k5Orientation :=
  mkAxialSelfStressCp k5OneCrossingPos3D k5Orientation k5OneCrossingWeight (by
    intro ⟨v, _⟩ i
    rw [k5Bar_sum_cp]
    cases v <;> fin_cases i <;>
      simp [k5OneCrossingWeight, k5OneCrossingPos3D, k5OneCrossingPos2D, k5Orientation_head,
        k5Orientation_tail, k5Head_apply_cp, k5Tail_apply_cp, Subtype.ext_iff] <;> norm_num)

@[simp]
theorem k5OneCrossingAxialWitness_apply (e : k5Graph.edgeSet) :
    k5OneCrossingAxialWitness.1 e =
      match e.1 with
      | .a | .y => 3 / 10 | .b | .x => -3 / 2 | .c | .z => -3 / 5
      | .w => 9 / 2 | .p | .q => 2 / 5 | .r => 5 / 8 := by
  rw [k5OneCrossingAxialWitness, mkAxialSelfStressCp_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k5OneCrossingAxialWitness` is strictly nonzero on every bar and carries the exact pushed-
forward Maxwell forces (`F(b) = F(b1) = F(b2)` and `F(x) = F(x1) = F(x2)`). -/
theorem k5OneCrossingAxialWitness_strictly_nonzero :
    (∀ e : k5Graph.edgeSet, k5OneCrossingAxialWitness.1 e ≠ 0) ∧
      axialForceOfDensity k5OneCrossingPos3D k5Orientation k5OneCrossingAxialWitness.1
        ⟨.b, Set.mem_univ _⟩ = k5PlanarMaxwellForce3D .b1 ∧
      axialForceOfDensity k5OneCrossingPos3D k5Orientation k5OneCrossingAxialWitness.1
        ⟨.x, Set.mem_univ _⟩ = k5PlanarMaxwellForce3D .x1 := by
  refine ⟨fun ⟨e, _⟩ ↦ by cases e <;> norm_num, ?_, ?_⟩
  · rw [axialForceOfDensity_apply, k5OneCrossingAxialWitness_apply]
    ext i; fin_cases i <;>
      norm_num [k5OneCrossingPos3D, k5OneCrossingPos2D, k5Head_apply_cp, k5Tail_apply_cp,
        k5PlanarMaxwellForce3D, k5PlanarMaxwellForce2D, k5PlanarRightFace, k5PlanarLeftFace,
        k5PlanarDualGrad]
  · rw [axialForceOfDensity_apply, k5OneCrossingAxialWitness_apply]
    ext i; fin_cases i <;>
      norm_num [k5OneCrossingPos3D, k5OneCrossingPos2D, k5Head_apply_cp, k5Tail_apply_cp,
        k5PlanarMaxwellForce3D, k5PlanarMaxwellForce2D, k5PlanarRightFace, k5PlanarLeftFace,
        k5PlanarDualGrad]

end K5PlanarAndCrossingDual

/-! ### 2. 2D Pentagram $K_5$, Coned-Square $K_5$, and 4D 5-Cell Projections -/

section K5PentagonSquareAnd5CellLifts

/-- Cyclic index `0..4` assigned to the five $K_5$ nodes on the regular pentagon. -/
@[expose] def k5PentagonIdx : K5Node → ℕ
  | .o => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4

/-- Regular pentagon/pentagram 2D embedding of $K_5$ in $z = 0$ placing the five vertices at the
fifth roots of unity `(cos (2πk/5), sin (2πk/5), 0)`. -/
@[expose] noncomputable def k5PentagonPos : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨v, _⟩ =>
    ![Real.cos (2 * Real.pi * (k5PentagonIdx v : ℝ) / 5),
      Real.sin (2 * Real.pi * (k5PentagonIdx v : ℝ) / 5), 0]

/-- `k5PentagonPos` lies in $z = 0$. -/
theorem k5PentagonPos_planar (v : k5Graph.vertexSet) : k5PentagonPos v 2 = 0 := by
  rcases v with ⟨_, _⟩; rfl

/-- All five vertices of `k5PentagonPos` are distinct. -/
theorem k5PentagonPos_injective : Function.Injective k5PentagonPos := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ h
  have hcos : Real.cos (2 * Real.pi * (k5PentagonIdx u : ℝ) / 5) =
      Real.cos (2 * Real.pi * (k5PentagonIdx v : ℝ) / 5) := congrFun h 0
  have hsin : Real.sin (2 * Real.pi * (k5PentagonIdx u : ℝ) / 5) =
      Real.sin (2 * Real.pi * (k5PentagonIdx v : ℝ) / 5) := congrFun h 1
  have hsub : Real.cos (2 * Real.pi * (k5PentagonIdx u : ℝ) / 5 -
      2 * Real.pi * (k5PentagonIdx v : ℝ) / 5) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩ := hsub
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrat : (k : ℝ) = ((k5PentagonIdx u : ℝ) - (k5PentagonIdx v : ℝ)) / 5 :=
    mul_right_cancel₀ hpi (by linarith [hk])
  have hint : 5 * k = (k5PentagonIdx u : ℤ) - (k5PentagonIdx v : ℤ) := by
    exact_mod_cast (by linarith : (5 * (k : ℝ)) = (k5PentagonIdx u : ℝ) - (k5PentagonIdx v : ℝ))
  have huv : u = v := by
    cases u <;> cases v <;> simp only [k5PentagonIdx] at hint <;> first | rfl | omega
  exact Subtype.ext huv

private theorem cos_two_pi_div_five :
    Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 4) ^ 2 = (6 + 2 * Real.sqrt 5) / 16 by ring_nf; linarith]

private theorem cos_four_pi_div_five :
    Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul, cos_two_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((Real.sqrt 5 - 1) / 4) ^ 2 = (6 - 2 * Real.sqrt 5) / 16 by ring_nf; linarith]

private noncomputable def k5PentagonWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .r | .p | .z | .w => (3 + Real.sqrt 5) / 2
  | .b | .y | .x | .q | .c => -1

/-- Strictly-nonzero-on-every-bar axial self-stress on the regular pentagon/pentagram 2D $K_5$
`k5PentagonPos`, with outer pentagon tension `(3 + √5)/2` and inner pentagram compression `-1`. -/
noncomputable def k5PentagonAxialWitness : AxialSelfStress k5PentagonPos k5Orientation :=
  mkAxialSelfStressCp k5PentagonPos k5Orientation k5PentagonWeight (by
    intro ⟨v, _⟩ i
    rw [k5Bar_sum_cp]
    fin_cases i
    · have hc1 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := cos_two_pi_div_five
      have hc2 : Real.cos (2 * Real.pi * 2 / 5) = -(Real.sqrt 5 + 1) / 4 := by
        rw [show 2 * Real.pi * 2 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
      have hc3 : Real.cos (2 * Real.pi * 3 / 5) = -(Real.sqrt 5 + 1) / 4 := by
        rw [show 2 * Real.pi * 3 / 5 = -(4 * Real.pi / 5) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg, cos_four_pi_div_five]
      have hc4 : Real.cos (2 * Real.pi * 4 / 5) = (Real.sqrt 5 - 1) / 4 := by
        rw [show 2 * Real.pi * 4 / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg, cos_two_pi_div_five]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      cases v <;>
        simp only [k5PentagonWeight, k5PentagonPos, k5PentagonIdx, k5Orientation_head,
          k5Orientation_tail, k5Head_apply_cp, k5Tail_apply_cp, Subtype.ext_iff, hc1, hc2, hc3,
          hc4, Matrix.cons_val_zero, Fin.isValue, Fin.zero_eta, Nat.cast_one, Nat.cast_ofNat,
          mul_zero, zero_div, Real.cos_zero, mul_one, CharP.cast_eq_zero, reduceCtorEq, ↓reduceIte,
          zero_sub, mul_neg, neg_add_rev, neg_mul, one_mul, neg_sub, sub_self, add_zero,
          zero_add] <;>
        ring_nf <;> simp only [hsq] <;> ring
    · have hc1 : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := cos_two_pi_div_five
      have hs2 : Real.sin (2 * Real.pi * 2 / 5) =
          2 * Real.sin (2 * Real.pi / 5) * ((Real.sqrt 5 - 1) / 4) := by
        rw [show 2 * Real.pi * 2 / 5 = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul, hc1]
      have hs3 : Real.sin (2 * Real.pi * 3 / 5) =
          -(2 * Real.sin (2 * Real.pi / 5) * ((Real.sqrt 5 - 1) / 4)) := by
        rw [show 2 * Real.pi * 3 / 5 = -(2 * (2 * Real.pi / 5)) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_neg, Real.sin_two_mul, hc1]
      have hs4 : Real.sin (2 * Real.pi * 4 / 5) = -Real.sin (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 4 / 5 = -(2 * Real.pi / 5) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_neg]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      cases v <;>
        simp only [k5PentagonWeight, k5PentagonPos, k5PentagonIdx, k5Orientation_head,
          k5Orientation_tail, k5Head_apply_cp, k5Tail_apply_cp, Subtype.ext_iff, hc1, hs2, hs3,
          hs4, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue, Fin.mk_one, Nat.cast_one,
          Nat.cast_ofNat, mul_zero, zero_div, Real.sin_zero, mul_one, CharP.cast_eq_zero,
          reduceCtorEq, ↓reduceIte, zero_sub, mul_neg, neg_mul, one_mul, neg_sub, sub_self,
          add_zero, zero_add] <;>
        ring_nf <;> simp only [hsq] <;> ring
    · simp [k5PentagonPos_planar])

@[simp]
theorem k5PentagonAxialWitness_apply (e : k5Graph.edgeSet) :
    k5PentagonAxialWitness.1 e =
      match e.1 with
      | .a | .r | .p | .z | .w => (3 + Real.sqrt 5) / 2
      | .b | .y | .x | .q | .c => -1 := by
  rw [k5PentagonAxialWitness, mkAxialSelfStressCp_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k5PentagonAxialWitness` is strictly nonzero on every bar. -/
theorem k5PentagonAxialWitness_strictly_nonzero :
    k5PentagonAxialWitness ≠ 0 ∧ ∀ e : k5Graph.edgeSet, k5PentagonAxialWitness.1 e ≠ 0 := by
  have hpos : (3 + Real.sqrt 5) / 2 ≠ 0 := by positivity
  refine ⟨fun h ↦ ?_, fun ⟨e, _⟩ ↦ by cases e <;> simp [hpos]⟩
  have hb := congrArg (fun ω : AxialSelfStress k5PentagonPos k5Orientation ↦
    ω.1 ⟨.b, Set.mem_univ _⟩) h
  simp at hb

/-- Coned-square 2D embedding of $K_5$ in $z = 0$ with outer square `v1=(-1,-1,0), v2=(1,-1,0),
v3=(1,1,0), v4=(-1,1,0)` and interior hub `o=(0,-1/2,0)`. -/
@[expose] noncomputable def k5SquareInnerPos : k5Graph.vertexSet → (Fin 3 → ℝ)
  | ⟨.v1, _⟩ => ![-1, -1, 0] | ⟨.v2, _⟩ => ![1, -1, 0]
  | ⟨.v3, _⟩ => ![1, 1, 0] | ⟨.v4, _⟩ => ![-1, 1, 0] | ⟨.o, _⟩ => ![0, -1 / 2, 0]

/-- `k5SquareInnerPos` lies in $z = 0$. -/
theorem k5SquareInnerPos_planar (v : k5Graph.vertexSet) : k5SquareInnerPos v 2 = 0 := by
  rcases v with ⟨v, _⟩; cases v <;> rfl

private def k5SquareInnerWeight (e : k5Graph.edgeSet) : ℝ :=
  match e.1 with
  | .a | .b => -12 | .c | .w => -4 | .q | .y => -1
  | .p | .x => 4 | .r => 7 | .z => 3

/-- Strictly-nonzero-on-every-bar axial self-stress on the coned-square 2D $K_5$ configuration
`k5SquareInnerPos` (`8 o - 3 v1 - 3 v2 - v3 - v4 = 0`). -/
noncomputable def k5SquareInnerAxialWitness : AxialSelfStress k5SquareInnerPos k5Orientation :=
  mkAxialSelfStressCp k5SquareInnerPos k5Orientation k5SquareInnerWeight (by
    intro ⟨v, _⟩ i
    rw [k5Bar_sum_cp]
    cases v <;> fin_cases i <;>
      simp [k5SquareInnerWeight, k5SquareInnerPos, k5Orientation_head, k5Orientation_tail,
        k5Head_apply_cp, k5Tail_apply_cp, Subtype.ext_iff] <;> norm_num)

@[simp]
theorem k5SquareInnerAxialWitness_apply (e : k5Graph.edgeSet) :
    k5SquareInnerAxialWitness.1 e =
      match e.1 with
      | .a | .b => -12 | .c | .w => -4 | .q | .y => -1
      | .p | .x => 4 | .r => 7 | .z => 3 := by
  rw [k5SquareInnerAxialWitness, mkAxialSelfStressCp_apply]
  rcases e with ⟨bar, _⟩; cases bar <;> rfl

/-- `k5SquareInnerAxialWitness` is strictly nonzero on every bar. -/
theorem k5SquareInnerAxialWitness_strictly_nonzero :
    k5SquareInnerAxialWitness ≠ 0 ∧ ∀ e : k5Graph.edgeSet, k5SquareInnerAxialWitness.1 e ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨e, _⟩ ↦ by cases e <;> norm_num⟩
  have ha := congrArg (fun ω : AxialSelfStress k5SquareInnerPos k5Orientation ↦
    ω.1 ⟨.a, Set.mem_univ _⟩) h
  simp at ha

/-- 4D edge-vector matrix `[v1 - o, v2 - o, v3 - o, v4 - o]` testing whether five vertices in
`ℝ⁴` span a non-degenerate 4D 5-cell (`det ≠ 0`). -/
@[expose] def k5FiveCellMatrix (lift : k5Graph.vertexSet → (Fin 4 → ℝ)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ![lift ⟨.v1, by simp [k5Graph_def]⟩ - lift ⟨.o, by simp [k5Graph_def]⟩,
    lift ⟨.v2, by simp [k5Graph_def]⟩ - lift ⟨.o, by simp [k5Graph_def]⟩,
    lift ⟨.v3, by simp [k5Graph_def]⟩ - lift ⟨.o, by simp [k5Graph_def]⟩,
    lift ⟨.v4, by simp [k5Graph_def]⟩ - lift ⟨.o, by simp [k5Graph_def]⟩]

/-- Orthogonal projection from `ℝ⁴` to the horizontal plane `z = 0` in `ℝ³`. -/
@[expose] def projPlane3D (p : Fin 4 → ℝ) : Fin 3 → ℝ := ![p 0, p 1, 0]

/-- Generic 4D 5-cell lift of a planar $K_5$ embedding in `z = 0`, placing `v3` at `(z,h) = (1,0)`,
`v4` at `(0,1)`, and `{o, v1, v2}` at `(0,0)`. -/
@[expose] def liftPlanarTo4D (pos : k5Graph.vertexSet → (Fin 3 → ℝ))
    (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  ![pos v 0, pos v 1, if v.1 = .v3 then 1 else 0, if v.1 = .v4 then 1 else 0]

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Fin.isValue]
  ring

private theorem det_k5FiveCellMatrix_liftPlanarTo4D (pos : k5Graph.vertexSet → (Fin 3 → ℝ)) :
    (k5FiveCellMatrix (liftPlanarTo4D pos)).det =
      (pos ⟨.v1, by simp [k5Graph_def]⟩ 0 - pos ⟨.o, by simp [k5Graph_def]⟩ 0) *
          (pos ⟨.v2, by simp [k5Graph_def]⟩ 1 - pos ⟨.o, by simp [k5Graph_def]⟩ 1) -
        (pos ⟨.v1, by simp [k5Graph_def]⟩ 1 - pos ⟨.o, by simp [k5Graph_def]⟩ 1) *
          (pos ⟨.v2, by simp [k5Graph_def]⟩ 0 - pos ⟨.o, by simp [k5Graph_def]⟩ 0) := by
  rw [det_fin_four]
  simp [k5FiveCellMatrix, liftPlanarTo4D, Fin.isValue]

/-- Non-degenerate 4D 5-cell lift of the canonical interior-hub 3D $K_5$ (`k5Pos`). -/
@[expose] def k5InteriorLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  embed3D (k5Pos v) (if v.1 = .o then 1 else 0)

/-- `k5InteriorLift4D` projects to `k5Pos` and spans a non-degenerate 4D 5-cell. -/
theorem k5InteriorLift4D_proj_and_det :
    (∀ v, proj3D (k5InteriorLift4D v) = k5Pos v) ∧
      (k5FiveCellMatrix k5InteriorLift4D).det ≠ 0 := by
  refine ⟨fun v ↦ proj3D_embed3D _ _, ?_⟩
  have hp : ∀ v : K5Node, ∀ hv, k5Pos ⟨v, hv⟩ = match v with
      | .o => ![0, 0, 0] | .v1 => ![1, 1, 1]
      | .v2 => ![1, -1, -1] | .v3 => ![-1, 1, -1] | .v4 => ![-1, -1, 1] := fun v _ ↦ by
    cases v <;> rfl
  rw [det_fin_four]
  simp only [k5FiveCellMatrix, k5InteriorLift4D, embed3D_eval, hp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.sub_apply, Fin.isValue]
  norm_num

/-- Non-degenerate 4D 5-cell lift of the exterior-hub 3D $K_5$ (`k5ExteriorHubPos`). -/
@[expose] def k5ExteriorLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  embed3D (k5ExteriorHubPos v) (k5ExteriorStressF v.1)

/-- `k5ExteriorLift4D` projects to `k5ExteriorHubPos` and spans a non-degenerate 4D 5-cell. -/
theorem k5ExteriorLift4D_proj_and_det :
    (∀ v, proj3D (k5ExteriorLift4D v) = k5ExteriorHubPos v) ∧
      (k5FiveCellMatrix k5ExteriorLift4D).det ≠ 0 := by
  refine ⟨fun v ↦ proj3D_embed3D _ _, ?_⟩
  rw [det_fin_four]
  simp only [k5FiveCellMatrix, k5ExteriorLift4D, embed3D_eval, k5ExteriorHubPos_def,
    k5ExteriorStressF_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Pi.sub_apply, Fin.isValue]
  norm_num

/-- Non-degenerate 4D 5-cell lift of the 3D-coned planar $K_4$ (`k5PlanarConedPos`). -/
@[expose] def k5PlanarConedLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  embed3D (k5PlanarConedPos v) (if v.1 = .v4 then 1 else 0)

/-- `k5PlanarConedLift4D` projects to `k5PlanarConedPos` and spans a non-degenerate 4D 5-cell. -/
theorem k5PlanarConedLift4D_proj_and_det :
    (∀ v, proj3D (k5PlanarConedLift4D v) = k5PlanarConedPos v) ∧
      (k5FiveCellMatrix k5PlanarConedLift4D).det ≠ 0 := by
  refine ⟨fun v ↦ proj3D_embed3D _ _, ?_⟩
  have hp : ∀ v : K5Node, ∀ hv, k5PlanarConedPos ⟨v, hv⟩ = match v with
      | .o => ![0, 0, 1] | .v1 => ![1, 0, 0] | .v2 => ![0, 1, 0]
      | .v3 => ![-1, 0, 0] | .v4 => ![0, -1, 0] := fun v _ ↦ by
    cases v <;> rfl
  rw [det_fin_four]
  simp only [k5FiveCellMatrix, k5PlanarConedLift4D, embed3D_eval, hp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.sub_apply, Fin.isValue]
  norm_num

/-- Non-degenerate 4D 5-cell lift of the 1-crossing planar 2D $K_5$ (`k5OneCrossingPos3D`). -/
@[expose] noncomputable def k5OneCrossingLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  liftPlanarTo4D k5OneCrossingPos3D v

/-- `k5OneCrossingLift4D` projects onto `k5OneCrossingPos3D` and spans a non-degenerate 4D
5-cell. -/
theorem k5OneCrossingLift4D_proj_and_det :
    (∀ v, projPlane3D (k5OneCrossingLift4D v) = k5OneCrossingPos3D v) ∧
      (k5FiveCellMatrix k5OneCrossingLift4D).det ≠ 0 := by
  refine ⟨fun ⟨v, _⟩ ↦ by ext i; fin_cases i <;> rfl, ?_⟩
  change (k5FiveCellMatrix (liftPlanarTo4D k5OneCrossingPos3D)).det ≠ 0
  rw [det_k5FiveCellMatrix_liftPlanarTo4D]
  norm_num [k5OneCrossingPos3D, k5OneCrossingPos2D]

/-- Non-degenerate 4D 5-cell lift of the regular pentagon/pentagram 2D $K_5$ (`k5PentagonPos`). -/
@[expose] noncomputable def k5PentagonLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  liftPlanarTo4D k5PentagonPos v

/-- `k5PentagonLift4D` projects onto `k5PentagonPos` and spans a non-degenerate 4D 5-cell. -/
theorem k5PentagonLift4D_proj_and_det :
    (∀ v, projPlane3D (k5PentagonLift4D v) = k5PentagonPos v) ∧
      (k5FiveCellMatrix k5PentagonLift4D).det ≠ 0 := by
  refine ⟨fun ⟨v, _⟩ ↦ by ext i; fin_cases i <;> rfl, ?_⟩
  change (k5FiveCellMatrix (liftPlanarTo4D k5PentagonPos)).det ≠ 0
  rw [det_k5FiveCellMatrix_liftPlanarTo4D]
  set θ : ℝ := 2 * Real.pi / 5
  have hdet :
      (k5PentagonPos ⟨.v1, by simp [k5Graph_def]⟩ 0 -
          k5PentagonPos ⟨.o, by simp [k5Graph_def]⟩ 0) *
          (k5PentagonPos ⟨.v2, by simp [k5Graph_def]⟩ 1 -
            k5PentagonPos ⟨.o, by simp [k5Graph_def]⟩ 1) -
        (k5PentagonPos ⟨.v1, by simp [k5Graph_def]⟩ 1 -
            k5PentagonPos ⟨.o, by simp [k5Graph_def]⟩ 1) *
          (k5PentagonPos ⟨.v2, by simp [k5Graph_def]⟩ 0 -
            k5PentagonPos ⟨.o, by simp [k5Graph_def]⟩ 0) =
      2 * Real.sin θ * (1 - Real.cos θ) := by
    simp only [k5PentagonPos, k5PentagonIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero,
      Real.sin_zero, sub_zero, mul_one]
    rw [show 2 * Real.pi * 2 / 5 = 2 * θ by simp only [θ]; ring,
      show 2 * Real.pi / 5 = θ by rfl, Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [hdet]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by simp only [θ]; positivity)
    (by simp only [θ]; linarith [Real.pi_pos])
  have hsqrt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hcos : Real.cos θ < 1 := by
    change Real.cos (2 * Real.pi / 5) < 1
    rw [cos_two_pi_div_five]; linarith
  exact (mul_pos (mul_pos (by norm_num) hsin) (sub_pos.mpr hcos)).ne'

/-- Non-degenerate 4D 5-cell lift of the coned-square 2D $K_5$ (`k5SquareInnerPos`). -/
@[expose] noncomputable def k5SquareInnerLift4D (v : k5Graph.vertexSet) : Fin 4 → ℝ :=
  liftPlanarTo4D k5SquareInnerPos v

/-- `k5SquareInnerLift4D` projects onto `k5SquareInnerPos` and spans a non-degenerate 4D 5-cell. -/
theorem k5SquareInnerLift4D_proj_and_det :
    (∀ v, projPlane3D (k5SquareInnerLift4D v) = k5SquareInnerPos v) ∧
      (k5FiveCellMatrix k5SquareInnerLift4D).det ≠ 0 := by
  refine ⟨fun ⟨v, _⟩ ↦ by ext i; cases v <;> fin_cases i <;> rfl, ?_⟩
  change (k5FiveCellMatrix (liftPlanarTo4D k5SquareInnerPos)).det ≠ 0
  rw [det_k5FiveCellMatrix_liftPlanarTo4D]
  norm_num [k5SquareInnerPos]

end K5PentagonSquareAnd5CellLifts

end Papers.arxiv_2603_12093
