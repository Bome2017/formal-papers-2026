module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.StarContractionPaths

/-!
# Ten-Color Termination Measure and One-Bin Move Construction

This module defines the edge-plus-path-length termination measure `tenColorMeasure` and the
modified tree, capacities, path endpoints, and leaf bin partitions for the one-bin move
(`fig:one-bin-move`) used in Case 2 of the 10-coloring theorem (`thm:ten`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2609_07949.tenColorMeasure`, `Papers.arxiv_2609_07949.tenColorMeasure_def`,
  `Papers.arxiv_2609_07949.tenColorMeasure_le`: tree-edge plus path-length measure bounded by
  `T.edgeFinset.card * (P.card + 1)`.
- `Papers.arxiv_2609_07949.MoveVertex`, `Papers.arxiv_2609_07949.moveNewLeaf`,
  `Papers.arxiv_2609_07949.moveLift`, `Papers.arxiv_2609_07949.moveVertex_eq_or_eq`,
  `Papers.arxiv_2609_07949.moveTree`, `Papers.arxiv_2609_07949.isTree_moveTree`,
  `Papers.arxiv_2609_07949.card_edgeFinset_moveTree_le`,
  `Papers.arxiv_2609_07949.mem_leaves_moveTree_iff`,
  `Papers.arxiv_2609_07949.isInternalEdge_of_moveTree`: moved tree construction and structural
  properties.
- `Papers.arxiv_2609_07949.moveEnd`, `Papers.arxiv_2609_07949.moveSrc`,
  `Papers.arxiv_2609_07949.moveDst`, `Papers.arxiv_2609_07949.moveCap`,
  `Papers.arxiv_2609_07949.moveBins`: moved endpoints, edge capacities, and leaf bin partitions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:ten-colors` (`fig:one-bin-move`, lines 313--376).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Ten-Coloring Termination Measure -/

section TerminationMeasure

variable {V ι : Type*} {T : SimpleGraph V}

/-- Termination measure for the 10-coloring recursion: number of edges of `T` plus the sum of
unique-path lengths over all labeled paths in `P`. -/
noncomputable def tenColorMeasure [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (P : Finset ι) (s t : ι → V) : ℕ :=
  T.edgeFinset.card + ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length

theorem tenColorMeasure_def [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (P : Finset ι) (s t : ι → V) :
    tenColorMeasure hT P s t =
      T.edgeFinset.card + ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length := by rfl

/-- In any finite tree `T`, `tenColorMeasure` is bounded above by
`T.edgeFinset.card * (P.card + 1)`, since every simple path uses at most `T.edgeFinset.card`
edges. -/
theorem tenColorMeasure_le [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree)
    (P : Finset ι) (s t : ι → V) :
    tenColorMeasure hT P s t ≤ T.edgeFinset.card * (P.card + 1) := by
  classical
  rw [tenColorMeasure_def]
  have hlen : ∀ p ∈ P, (hT.uniquePath (s p) (t p)).length ≤ T.edgeFinset.card := fun p _ ↦ by
    have hnd :=
      Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath (s p) (t p)).support_nodup
    rw [← Walk.length_edges, ← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun e he ↦
      T.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp he))
  have hsum : ∑ p ∈ P, (hT.uniquePath (s p) (t p)).length ≤ P.card * T.edgeFinset.card :=
    (Finset.sum_le_sum hlen).trans_eq (by simp)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm T.edgeFinset.card P.card]; omega

end TerminationMeasure

/-! ### 2. Moved Vertex Type, Tree Construction, and Degree/Leaf Structure -/

section MoveTree

universe u

/-- Vertex type for the one-bin-move tree, lying in the same universe `Type u` as `V`: `none` is
the newly attached leaf `b`, and `some x` represents surviving vertices of `V` (omitting `a` when
`delA = true`). -/
@[expose] def MoveVertex (V : Type u) (a : V) (delA : Bool) : Type u :=
  {x : Option V // x = some a → delA = false}

instance instDecidableEqMoveVertex {V : Type u} [DecidableEq V] (a : V) (delA : Bool) :
    DecidableEq (MoveVertex V a delA) :=
  inferInstanceAs (DecidableEq {x : Option V // x = some a → delA = false})

instance instFintypeMoveVertex {V : Type u} [Fintype V] [DecidableEq V] (a : V) (delA : Bool) :
    Fintype (MoveVertex V a delA) :=
  inferInstanceAs (Fintype {x : Option V // x = some a → delA = false})

/-- The newly attached leaf `b` (`none`) in `MoveVertex V a delA`. -/
def moveNewLeaf (V : Type u) (a : V) (delA : Bool) : MoveVertex V a delA :=
  ⟨none, by simp⟩

@[simp, grind =]
theorem moveNewLeaf_val (V : Type u) (a : V) (delA : Bool) :
    (moveNewLeaf V a delA).1 = none := by rfl

/-- Lift an original vertex `x : V` into `MoveVertex V a delA` when `x ≠ a ∨ delA = false`. -/
def moveLift {V : Type u} (a : V) (delA : Bool) {x : V} (hx : x ≠ a ∨ delA = false) :
    MoveVertex V a delA :=
  ⟨some x, fun h ↦ hx.resolve_left (fun hxa ↦ hxa (Option.some.inj h))⟩

@[simp, grind =]
theorem moveLift_val {V : Type u} (a : V) (delA : Bool) {x : V} (hx : x ≠ a ∨ delA = false) :
    (moveLift a delA hx).1 = some x := by rfl

@[simp]
theorem moveNewLeaf_ne_moveLift {V : Type u} (a : V) (delA : Bool) {x : V}
    (hx : x ≠ a ∨ delA = false) :
    moveNewLeaf V a delA ≠ moveLift a delA hx := fun h ↦ by cases congrArg Subtype.val h

@[simp]
theorem moveLift_ne_moveNewLeaf {V : Type u} (a : V) (delA : Bool) {x : V}
    (hx : x ≠ a ∨ delA = false) :
    moveLift a delA hx ≠ moveNewLeaf V a delA :=
  (moveNewLeaf_ne_moveLift a delA hx).symm

@[simp]
theorem moveLift_eq_moveLift_iff {V : Type u} (a : V) (delA : Bool) {x y : V}
    (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false) :
    moveLift a delA hx = moveLift a delA hy ↔ x = y :=
  ⟨fun h ↦ Option.some.inj (congrArg Subtype.val h), fun h ↦ by subst h; rfl⟩

/-- Every vertex of `MoveVertex V a delA` is either `moveNewLeaf` or a lifted original vertex. -/
theorem moveVertex_eq_or_eq {V : Type u} {a : V} {delA : Bool}
    (z : MoveVertex V a delA) :
    z = moveNewLeaf V a delA ∨
      ∃ (x : V) (hx : x ≠ a ∨ delA = false), z = moveLift a delA hx := by
  classical
  rcases z with ⟨_ | x, hx⟩
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr ⟨x, if hxa : x = a then Or.inr (hx (by rw [hxa])) else Or.inl hxa,
      Subtype.ext rfl⟩

theorem card_moveVertex_le {V : Type u} [Fintype V] [DecidableEq V] (a : V) (delA : Bool) :
    Fintype.card (MoveVertex V a delA) ≤ Fintype.card V + 1 :=
  (Fintype.card_le_of_injective (fun z : MoveVertex V a delA ↦ z.1)
    fun _ _ h ↦ Subtype.ext h).trans_eq Fintype.card_option

/-- The modified graph obtained by attaching a new leaf `moveNewLeaf` to `w` and (if `delA = true`)
deleting `a`. -/
def moveTree {V : Type u} (T : SimpleGraph V) (a w : V) (delA : Bool) :
    SimpleGraph (MoveVertex V a delA) where
  Adj x y := match x.1, y.1 with
    | none, none => False
    | none, some y₀ => y₀ = w
    | some x₀, none => x₀ = w
    | some x₀, some y₀ => T.Adj x₀ y₀
  symm := ⟨fun x y h ↦ by
    rcases x with ⟨_ | x₀, _⟩ <;> rcases y with ⟨_ | y₀, _⟩ <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with ⟨_ | x₀, _⟩ <;> first | exact h | exact T.loopless.irrefl x₀ h⟩

theorem moveTree_adj_def {V : Type u} (T : SimpleGraph V) (a w : V) (delA : Bool)
    (x y : MoveVertex V a delA) :
    (moveTree T a w delA).Adj x y ↔
      match x.1, y.1 with
      | none, none => False
      | none, some y₀ => y₀ = w
      | some x₀, none => x₀ = w
      | some x₀, some y₀ => T.Adj x₀ y₀ := by rfl

theorem moveTree_adj_iff {V : Type u} (T : SimpleGraph V) (a w : V) (delA : Bool)
    (x y : MoveVertex V a delA) :
    (moveTree T a w delA).Adj x y ↔
      (x.1 = none ∧ y.1 = some w) ∨
      (x.1 = some w ∧ y.1 = none) ∨
      ∃ x₀ y₀ : V, x.1 = some x₀ ∧ y.1 = some y₀ ∧ T.Adj x₀ y₀ := by
  rcases x with ⟨_ | x₀, hx⟩ <;> rcases y with ⟨_ | y₀, hy⟩ <;> simp [moveTree]

instance instDecidableRelMoveTreeAdj {V : Type u} (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (a w : V) (delA : Bool) :
    DecidableRel (moveTree T a w delA).Adj := fun x y ↦
  match hx : x.1, hy : y.1 with
  | none, none => isFalse (by simp [moveTree_adj_iff, hx, hy])
  | none, some y₀ => decidable_of_iff (y₀ = w) (by simp [moveTree_adj_iff, hx, hy])
  | some x₀, none => decidable_of_iff (x₀ = w) (by simp [moveTree_adj_iff, hx, hy])
  | some x₀, some y₀ => decidable_of_iff (T.Adj x₀ y₀) (by simp [moveTree_adj_iff, hx, hy])

theorem not_moveTree_adj_moveNewLeaf_self {V : Type u} (T : SimpleGraph V) (a w : V)
    (delA : Bool) : ¬(moveTree T a w delA).Adj (moveNewLeaf V a delA) (moveNewLeaf V a delA) := by
  rw [moveTree_adj_iff]; simp

@[simp, grind =]
theorem moveTree_adj_moveNewLeaf_moveLift {V : Type u} (T : SimpleGraph V) (a w : V)
    (delA : Bool) {y : V} (hy : y ≠ a ∨ delA = false) :
    (moveTree T a w delA).Adj (moveNewLeaf V a delA) (moveLift a delA hy) ↔ y = w := by
  rw [moveTree_adj_iff]; simp

@[simp, grind =]
theorem moveTree_adj_moveLift_moveNewLeaf {V : Type u} (T : SimpleGraph V) (a w : V)
    (delA : Bool) {x : V} (hx : x ≠ a ∨ delA = false) :
    (moveTree T a w delA).Adj (moveLift a delA hx) (moveNewLeaf V a delA) ↔ x = w := by
  rw [moveTree_adj_iff]; simp

@[simp, grind =]
theorem moveTree_adj_moveLift_moveLift {V : Type u} (T : SimpleGraph V) (a w : V)
    (delA : Bool) {x y : V} (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false) :
    (moveTree T a w delA).Adj (moveLift a delA hx) (moveLift a delA hy) ↔ T.Adj x y := by
  rw [moveTree_adj_iff]; simp

private theorem notMem_uniquePath_support_of_mem_leaves {V : Type*} {T : SimpleGraph V}
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {a x y : V} (ha : a ∈ T.leaves)
    (hxa : x ≠ a) (hya : y ≠ a) : a ∉ (hT.uniquePath x y).support := by
  intro ha_mem
  have happ := hT.uniquePath_append_of_mem_support ha_mem
  set p₁ := hT.uniquePath x a
  set p₂ := hT.uniquePath a y
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha
  have hadj₁ : T.Adj a p₁.penultimate := (p₁.adj_penultimate (Walk.not_nil_of_ne hxa)).symm
  have hadj₂ : T.Adj a p₂.snd := p₂.adj_snd (Walk.not_nil_of_ne hya.symm)
  have heq : p₁.penultimate = p₂.snd := (huniq _ hadj₁).trans (huniq _ hadj₂).symm
  have hpath : (p₁.append p₂).IsPath := happ ▸ hT.uniquePath_isPath x y
  have h1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
  have h2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
  rw [heq] at h1
  exact (hpath.ne_of_mem_support_of_append hadj₂.ne.symm h1 h2) rfl

private theorem isTree_induce_ne_of_mem_leaves {V : Type u} {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} (ha : a ∈ T.leaves) (hwa : w ≠ a) :
    (T.induce {x : V | x ≠ a}).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨w, hwa⟩⟩⟩, hT.isAcyclic.induce _⟩
  exact ⟨((hT.uniquePath x.1 y.1).induce {z : V | z ≠ a} fun z hz hza ↦
    notMem_uniquePath_support_of_mem_leaves hT ha x.2 y.2 (hza ▸ hz)).copy
    (Subtype.ext rfl) (Subtype.ext rfl)⟩

private def isoMoveTreeFalse {V : Type u} (T : SimpleGraph V) (a w : V) :
    moveTree T a w false ≃g T.adjoinLeaf w where
  toFun x := x.1
  invFun o := ⟨o, fun _ ↦ rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rw [moveTree_adj_def]; rcases x with ⟨_ | x₀, _⟩ <;> rcases y with ⟨_ | y₀, _⟩ <;> rfl

private def isoMoveTreeTrue {V : Type u} (T : SimpleGraph V) {a w : V} (hwa : w ≠ a) :
    moveTree T a w true ≃g (T.induce {x : V | x ≠ a}).adjoinLeaf ⟨w, hwa⟩ where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some u, hu⟩ => some ⟨u, fun hua ↦ Bool.noConfusion (hu (by rw [hua]))⟩
  invFun
    | none => moveNewLeaf V a true
    | some u => moveLift a true (Or.inl u.2)
  left_inv x := by rcases x with ⟨_ | u, hu⟩ <;> rfl
  right_inv o := by rcases o with _ | ⟨u, hu⟩ <;> rfl
  map_rel_iff' {x y} := by
    rw [moveTree_adj_def]
    rcases x with ⟨_ | x₀, hx⟩ <;> rcases y with ⟨_ | y₀, hy⟩ <;> simp [Subtype.ext_iff]

/-- `moveTree T a w delA` is a tree whenever `T` is a tree (and `a ∈ T.leaves`, `w ≠ a` if
`delA = true`), by isomorphism with `T.adjoinLeaf w` or `(T.induce {x | x ≠ a}).adjoinLeaf w`. -/
theorem isTree_moveTree {V : Type u} {T : SimpleGraph V} [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {a w : V} {delA : Bool} (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) :
    (moveTree T a w delA).IsTree := by
  cases delA with
  | false => exact (isoMoveTreeFalse T a w).isTree_iff.mpr (isTree_attachLeaf hT w)
  | true =>
    obtain ⟨ha, hwa⟩ := hdel rfl
    exact (isoMoveTreeTrue T hwa).isTree_iff.mpr
      (isTree_attachLeaf (isTree_induce_ne_of_mem_leaves hT ha hwa) ⟨w, hwa⟩)

/-- `moveTree T a w delA` has at most `T.edgeFinset.card + 1` edges. -/
theorem card_edgeFinset_moveTree_le {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {a w : V} {delA : Bool}
    (hdel : delA = true → a ∈ T.leaves ∧ w ≠ a) :
    (moveTree T a w delA).edgeFinset.card ≤ T.edgeFinset.card + 1 := by
  have := (isTree_moveTree hT hdel).card_edgeFinset; have := hT.card_edgeFinset
  have := card_moveVertex_le a delA; omega

/-- The new leaf `moveNewLeaf` has degree `1` in `moveTree T a w delA`, with unique neighbor
`moveLift a delA (Or.inl hwa)`. -/
theorem degree_moveTree_moveNewLeaf {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {a w : V} (delA : Bool) (hwa : w ≠ a) :
    (moveTree T a w delA).degree (moveNewLeaf V a delA) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨moveLift a delA (Or.inl hwa), (moveTree_adj_moveNewLeaf_moveLift _ _ _ _ _).mpr rfl,
    fun y hy ↦ ?_⟩
  rcases moveVertex_eq_or_eq y with rfl | ⟨y₀, hy₀, rfl⟩
  · exact absurd hy (not_moveTree_adj_moveNewLeaf_self T a w delA)
  · rw [moveTree_adj_moveNewLeaf_moveLift] at hy; subst hy; rfl

theorem moveNewLeaf_mem_leaves_moveTree {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {a w : V} (delA : Bool) (hwa : w ≠ a) :
    moveNewLeaf V a delA ∈ (moveTree T a w delA).leaves :=
  mem_leaves_iff.mpr (degree_moveTree_moveNewLeaf T delA hwa)

private theorem not_adj_of_mem_leaves_ne {V : Type*} {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] {a v x : V} (ha : a ∈ T.leaves) (hav : T.Adj a v) (hx : x ≠ v) :
    ¬T.Adj a x := fun hax ↦ by
  obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp ha
  exact hx ((huniq x hax).trans (huniq v hav).symm)

/-- In `moveTree T a w delA`, the anchor vertex `w` has degree `T.degree w + 1`. -/
theorem degree_moveTree_moveLift_w {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {a v w : V} (delA : Bool) (ha : a ∈ T.leaves)
    (hav : T.Adj a v) (hvw : T.Adj v w) (hwa : w ≠ a) :
    (moveTree T a w delA).degree (moveLift a delA (Or.inl hwa)) = T.degree w + 1 := by
  have hnot_wa : ¬T.Adj w a := fun h ↦ not_adj_of_mem_leaves_ne ha hav hvw.ne.symm h.symm
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hcard :
      ((moveTree T a w delA).neighborFinset (moveLift a delA (Or.inl hwa))).card =
        (insert (none : Option V) ((T.neighborFinset w).image Option.some)).card := by
    refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun o ho ↦ ?_)
    · rw [mem_neighborFinset] at hz
      rcases moveVertex_eq_or_eq z with rfl | ⟨y, hy, rfl⟩
      · simp
      · rw [moveTree_adj_moveLift_moveLift] at hz
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨y, (mem_neighborFinset T w y).mpr hz, rfl⟩)
    · rcases Finset.mem_insert.mp ho with rfl | ho
      · exact ⟨moveNewLeaf V a delA,
          (mem_neighborFinset _ _ _).mpr ((moveTree_adj_moveLift_moveNewLeaf _ _ _ _ _).mpr rfl),
          rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
        have hwy := (mem_neighborFinset T w y).mp hy
        exact ⟨moveLift a delA (Or.inl fun h ↦ hnot_wa (h ▸ hwy)),
          (mem_neighborFinset _ _ _).mpr ((moveTree_adj_moveLift_moveLift _ _ _ _ _ _).mpr hwy),
          rfl⟩
  rw [hcard, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective (α := V))]

private theorem neighborFinset_getD_inj {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {a w x : V} {delA : Bool}
    (hx : x ≠ a ∨ delA = false) (hxw : x ≠ w) :
    ∀ z₁ ∈ (moveTree T a w delA).neighborFinset (moveLift a delA hx),
    ∀ z₂ ∈ (moveTree T a w delA).neighborFinset (moveLift a delA hx),
      z₁.1.getD x = z₂.1.getD x → z₁ = z₂ := by
  intro z₁ hz₁ z₂ hz₂ h
  rw [mem_neighborFinset] at hz₁ hz₂
  rcases moveVertex_eq_or_eq z₁ with rfl | ⟨_, _, rfl⟩
  · rw [moveTree_adj_moveLift_moveNewLeaf] at hz₁; exact (hxw hz₁).elim
  · rcases moveVertex_eq_or_eq z₂ with rfl | ⟨_, _, rfl⟩
    · rw [moveTree_adj_moveLift_moveNewLeaf] at hz₂; exact (hxw hz₂).elim
    · exact Subtype.ext (congrArg Option.some h)

private theorem degree_moveTree_moveLift_eq_of_not_adj_a {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {a w x : V} {delA : Bool}
    (hx : x ≠ a ∨ delA = false) (hxw : x ≠ w) (hxa_del : delA = true → ¬T.Adj x a) :
    (moveTree T a w delA).degree (moveLift a delA hx) = T.degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z _ ↦ z.1.getD x) (fun z hz ↦ ?_)
    (neighborFinset_getD_inj hx hxw) (fun y hy ↦ ?_)
  · rw [mem_neighborFinset] at hz
    rcases moveVertex_eq_or_eq z with rfl | ⟨y, hy, rfl⟩
    · rw [moveTree_adj_moveLift_moveNewLeaf] at hz; exact (hxw hz).elim
    · rw [moveTree_adj_moveLift_moveLift] at hz; exact (mem_neighborFinset T x y).mpr hz
  · rw [mem_neighborFinset] at hy
    have hy' : y ≠ a ∨ delA = false :=
      if hdb : delA = true then Or.inl fun h ↦ hxa_del hdb (h ▸ hy)
      else Or.inr (Bool.eq_false_iff.mpr hdb)
    exact ⟨moveLift a delA hy',
      (mem_neighborFinset _ _ _).mpr ((moveTree_adj_moveLift_moveLift _ _ _ _ _ _).mpr hy), rfl⟩

/-- When `delA = true`, `v` loses its neighbor `a` and has degree `T.degree v - 1`. -/
theorem degree_moveTree_moveLift_v_true {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {a v w : V} (hav : T.Adj a v) (hvw : v ≠ w) :
    (moveTree T a w true).degree (moveLift a true (Or.inl hav.ne.symm)) = T.degree v - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_erase_add_one ((mem_neighborFinset T v a).mpr hav.symm), Nat.add_sub_cancel]
  refine Finset.card_bij (fun y _ ↦ y.1.getD v) (fun y hy ↦ ?_)
    (neighborFinset_getD_inj (Or.inl hav.ne.symm) hvw) (fun u hu ↦ ?_)
  · rw [mem_neighborFinset] at hy
    rcases moveVertex_eq_or_eq y with rfl | ⟨y₀, hy₀, rfl⟩
    · rw [moveTree_adj_moveLift_moveNewLeaf] at hy; exact (hvw hy).elim
    · rw [moveTree_adj_moveLift_moveLift] at hy
      exact Finset.mem_erase.mpr
        ⟨hy₀.resolve_right Bool.noConfusion, (mem_neighborFinset T v y₀).mpr hy⟩
  · obtain ⟨hua, huv⟩ := Finset.mem_erase.mp hu
    rw [mem_neighborFinset] at huv
    exact ⟨moveLift a true (Or.inl hua),
      (mem_neighborFinset _ _ _).mpr ((moveTree_adj_moveLift_moveLift _ _ _ _ _ _).mpr huv), rfl⟩

/-- Leaf characterization of `moveTree T a w delA`. -/
theorem mem_leaves_moveTree_iff {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {a v w : V} {delA : Bool} (hv : v ∈ T.internalNodes)
    (hw : w ∈ T.internalNodes) (hadj : T.Adj v w) (ha : a ∈ T.leaves) (hav : T.Adj a v)
    (haw : a ≠ w) (z : MoveVertex V a delA) :
    z ∈ (moveTree T a w delA).leaves ↔
      match z.1 with
      | none => True
      | some x => if x = v then delA = true ∧ T.degree v = 2 else x ≠ w ∧ x ∈ T.leaves := by
  have : Nontrivial V := ⟨⟨v, w, hadj.ne⟩⟩
  have hdv : 2 ≤ T.degree v := (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hv
  have hdw : 2 ≤ T.degree w := (hT.mem_internalNodes_iff_two_le_degree Fintype.one_lt_card).mp hw
  rcases moveVertex_eq_or_eq z with rfl | ⟨x, hx', rfl⟩
  · simp [moveNewLeaf_mem_leaves_moveTree T delA haw.symm]
  · rw [mem_leaves_iff, moveLift_val]
    by_cases hxv : x = v
    · subst hxv; simp only [↓reduceIte]
      cases delA with
      | false =>
        rw [degree_moveTree_moveLift_eq_of_not_adj_a hx' hadj.ne (fun h ↦ by cases h)]
        simp only [Bool.false_eq_true, false_and, iff_false]; omega
      | true => rw [degree_moveTree_moveLift_v_true hav hadj.ne]; simp only [true_and]; omega
    · simp only [hxv, ↓reduceIte]
      by_cases hxw : x = w
      · subst hxw
        have heq_l : moveLift a delA hx' = moveLift a delA (Or.inl haw.symm) := Subtype.ext rfl
        rw [heq_l, degree_moveTree_moveLift_w delA ha hav hadj haw.symm]
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]; omega
      · rw [degree_moveTree_moveLift_eq_of_not_adj_a hx' hxw
            (fun _ h ↦ not_adj_of_mem_leaves_ne ha hav hxv h.symm), ← mem_leaves_iff]
        simp [hxw]

/-- Every internal edge of `moveTree T a w delA` corresponds to an internal edge of `T` whose
endpoints both differ from `a`. -/
theorem isInternalEdge_of_moveTree {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {a v w : V} {delA : Bool} (hv : v ∈ T.internalNodes)
    (hw : w ∈ T.internalNodes) (hadj : T.Adj v w) (ha : a ∈ T.leaves) (hav : T.Adj a v)
    (haw : a ≠ w) {z₁ z₂ : MoveVertex V a delA}
    (hz : (moveTree T a w delA).IsInternalEdge z₁ z₂) :
    ∃ (x y : V) (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false),
      z₁ = moveLift a delA hx ∧ z₂ = moveLift a delA hy ∧ x ≠ a ∧ y ≠ a ∧
      T.IsInternalEdge x y := by
  obtain ⟨hadj_z, hd₁, hd₂⟩ := ((moveTree T a w delA).isInternalEdge_def z₁ z₂).mp hz
  have hleaf_iff := mem_leaves_moveTree_iff hT hv hw hadj ha hav haw (delA := delA)
  have hnl₁ : z₁ ∉ (moveTree T a w delA).leaves := fun h ↦ by rw [mem_leaves_iff] at h; omega
  have hnl₂ : z₂ ∉ (moveTree T a w delA).leaves := fun h ↦ by rw [mem_leaves_iff] at h; omega
  rcases moveVertex_eq_or_eq z₁ with rfl | ⟨x, hx, rfl⟩
  · exact (hnl₁ ((hleaf_iff _).mpr trivial)).elim
  rcases moveVertex_eq_or_eq z₂ with rfl | ⟨y, hy, rfl⟩
  · exact (hnl₂ ((hleaf_iff _).mpr trivial)).elim
  have hxa : x ≠ a := fun hxa ↦ hnl₁ ((hleaf_iff _).mpr (by simp [hxa, hav.ne, haw, ha]))
  have hya : y ≠ a := fun hya ↦ hnl₂ ((hleaf_iff _).mpr (by simp [hya, hav.ne, haw, ha]))
  rw [moveTree_adj_moveLift_moveLift] at hadj_z
  have : Nontrivial V := ⟨⟨v, w, hadj.ne⟩⟩
  have hnot_leaf : ∀ {u : V} (hu : u ≠ a ∨ delA = false),
      moveLift a delA hu ∉ (moveTree T a w delA).leaves → 2 ≤ T.degree u := fun {u} hu hnl ↦ by
    by_contra hlt
    have hu_leaf : u ∈ T.leaves :=
      mem_leaves_iff.mpr (by have := hT.one_le_degree Fintype.one_lt_card u; omega)
    have huv : u ≠ v := fun h ↦ (mem_internalNodes_iff.mp hv) (mem_leaves_iff.mp (h ▸ hu_leaf))
    have huw : u ≠ w := fun h ↦ (mem_internalNodes_iff.mp hw) (mem_leaves_iff.mp (h ▸ hu_leaf))
    exact hnl ((hleaf_iff _).mpr (by simp [huv, huw, hu_leaf]))
  exact ⟨x, y, hx, hy, rfl, rfl, hxa, hya,
    (T.isInternalEdge_def x y).mpr ⟨hadj_z, hnot_leaf hx hnl₁, hnot_leaf hy hnl₂⟩⟩

end MoveTree

/-! ### 3. Moved Endpoints, Capacities, and Leaf Bins -/

section MoveData

universe u v

/-- Moved endpoint map for a labeled path `p`: sends endpoint `a` to `moveNewLeaf` whenever
`p ∈ B` (or when `a` is deleted because `delA = true`), and lifts all other endpoints. -/
def moveEnd {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V] [DecidableEq ι]
    (B : Finset ι) (p : ι) (x : V) : MoveVertex V a delA :=
  if hx : x = a ∧ (p ∈ B ∨ delA = true) then moveNewLeaf V a delA
  else moveLift a delA (by
    by_cases hxa : x = a
    · exact Or.inr (Bool.eq_false_iff.mpr fun ht ↦ hx ⟨hxa, Or.inr ht⟩)
    · exact Or.inl hxa)

theorem moveEnd_of_mem {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V]
    [DecidableEq ι] (B : Finset ι) {p : ι} (hp : p ∈ B) :
    moveEnd a delA B p a = moveNewLeaf V a delA := by simp [moveEnd, hp]

theorem moveEnd_of_ne {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V]
    [DecidableEq ι] (B : Finset ι) (p : ι) {x : V} (hx : x ≠ a) :
    moveEnd a delA B p x = moveLift a delA (Or.inl hx) := by simp [moveEnd, hx]

theorem moveEnd_of_notMem_false {V : Type u} {ι : Type v} (a : V) {delA : Bool} [DecidableEq V]
    [DecidableEq ι] (B : Finset ι) {p : ι} (hp : p ∉ B) (hdel : delA = false) :
    moveEnd a delA B p a = moveLift a delA (x := a) (Or.inr hdel) := by simp [moveEnd, hp, hdel]

theorem moveEnd_eq_moveNewLeaf_iff {V : Type u} {ι : Type v} (a : V) (delA : Bool)
    [DecidableEq V] [DecidableEq ι] (B : Finset ι) (p : ι) (x : V) :
    moveEnd a delA B p x = moveNewLeaf V a delA ↔ x = a ∧ (p ∈ B ∨ delA = true) := by
  dsimp [moveEnd]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (moveLift_ne_moveNewLeaf a delA _) h

/-- Moved source endpoint map `fun p ↦ moveEnd a delA B p (s p)`. -/
def moveSrc {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V] [DecidableEq ι]
    (B : Finset ι) (s : ι → V) : ι → MoveVertex V a delA := fun p ↦ moveEnd a delA B p (s p)

@[simp, grind =]
theorem moveSrc_apply {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V]
    [DecidableEq ι] (B : Finset ι) (s : ι → V) (p : ι) :
    moveSrc a delA B s p = moveEnd a delA B p (s p) := by rfl

/-- Moved target endpoint map `fun p ↦ moveEnd a delA B p (t p)`. -/
def moveDst {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V] [DecidableEq ι]
    (B : Finset ι) (t : ι → V) : ι → MoveVertex V a delA := fun p ↦ moveEnd a delA B p (t p)

@[simp, grind =]
theorem moveDst_apply {V : Type u} {ι : Type v} (a : V) (delA : Bool) [DecidableEq V]
    [DecidableEq ι] (B : Finset ι) (t : ι → V) (p : ι) :
    moveDst a delA B t p = moveEnd a delA B p (t p) := by rfl

private def moveCapAux {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool)
    (u : Sym2 V → ℕ) (z₁ z₂ : MoveVertex V a delA) : ℕ :=
  match z₁.1, z₂.1 with
  | none, _ => 1
  | _, none => 1
  | some x, some y =>
    if s(x, y) = s(v, w) then u s(v, w) - 1
    else if delA = false ∧ s(x, y) = s(a, v) then u s(a, v) - 1
    else u s(x, y)

private theorem moveCapAux_symm {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool)
    (u : Sym2 V → ℕ) (z₁ z₂ : MoveVertex V a delA) :
    moveCapAux a v w delA u z₁ z₂ = moveCapAux a v w delA u z₂ z₁ := by
  rcases z₁ with ⟨_ | x, _⟩ <;> rcases z₂ with ⟨_ | y, _⟩ <;> try rfl
  simp only [moveCapAux]; rw [Sym2.eq_swap (a := x) (b := y)]

/-- Edge capacity function on `moveTree T a w delA`: capacity `1` on the new leaf edge,
`u s(v, w) - 1` on `s(moveV, moveW)`, `u s(a, v) - 1` on `s(moveA, moveV)` when `delA = false`,
and `u s(x, y)` on all other edges. -/
def moveCap {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool) (u : Sym2 V → ℕ) :
    Sym2 (MoveVertex V a delA) → ℕ :=
  Sym2.lift ⟨moveCapAux a v w delA u, moveCapAux_symm a v w delA u⟩

@[simp, grind =]
theorem moveCap_moveNewLeaf_left {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool)
    (u : Sym2 V → ℕ) (z : MoveVertex V a delA) :
    moveCap a v w delA u s(moveNewLeaf V a delA, z) = 1 := by
  rcases z with ⟨_ | y, _⟩ <;> rfl

@[simp, grind =]
theorem moveCap_moveNewLeaf_right {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool)
    (u : Sym2 V → ℕ) (z : MoveVertex V a delA) :
    moveCap a v w delA u s(z, moveNewLeaf V a delA) = 1 := by
  rw [Sym2.eq_swap, moveCap_moveNewLeaf_left]

@[simp, grind =]
theorem moveCap_moveLift_vw {V : Type u} [DecidableEq V] (a v w : V) (delA : Bool)
    (u : Sym2 V → ℕ) (hv : v ≠ a ∨ delA = false) (hw : w ≠ a ∨ delA = false) :
    moveCap a v w delA u s(moveLift a delA hv, moveLift a delA hw) = u s(v, w) - 1 := by
  change moveCapAux a v w delA u (moveLift a delA hv) (moveLift a delA hw) = u s(v, w) - 1
  simp [moveCapAux, moveLift]

theorem moveCap_moveLift_av {V : Type u} [DecidableEq V] {a v w : V} {delA : Bool} (haw : a ≠ w)
    (u : Sym2 V → ℕ) (ha : a ≠ a ∨ delA = false) (hv : v ≠ a ∨ delA = false)
    (hdel : delA = false) :
    moveCap a v w delA u s(moveLift a delA (x := a) ha, moveLift a delA (x := v) hv) =
      u s(a, v) - 1 := by
  subst hdel
  change moveCapAux a v w false u (moveLift a false ha) (moveLift a false hv) = u s(a, v) - 1
  have hne : s(a, v) ≠ s(v, w) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hav, hvw⟩ | ⟨h, _⟩ <;> exact haw (by simp_all)
  simp [moveCapAux, moveLift, hne]

theorem moveCap_moveLift_of_ne {V : Type u} [DecidableEq V] {a v w : V} {delA : Bool}
    (u : Sym2 V → ℕ) {x y : V} (hx : x ≠ a ∨ delA = false) (hy : y ≠ a ∨ delA = false)
    (hvw : s(x, y) ≠ s(v, w)) (hav : delA = true ∨ s(x, y) ≠ s(a, v)) :
    moveCap a v w delA u s(moveLift a delA hx, moveLift a delA hy) = u s(x, y) := by
  change moveCapAux a v w delA u (moveLift a delA hx) (moveLift a delA hy) = u s(x, y)
  simp only [moveCapAux, moveLift, hvw, ↓reduceIte]
  rcases hav with rfl | hne <;> simp [*]

private def finpartitionErase {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (P : Finpartition S) (B : Finset ι) (hB : B ∈ P.parts) : Finpartition (S \ B) where
  parts := P.parts.erase B
  supIndep := P.supIndep.subset (Finset.erase_subset B P.parts)
  sup_parts := by
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨fun ⟨C, ⟨hCB, hCP⟩, hxC⟩ ↦ ⟨?_, fun hxB ↦
      Finset.disjoint_left.mp (P.disjoint hCP hB hCB) hxC hxB⟩, fun ⟨hxS, hxB⟩ ↦ ?_⟩
    · rw [← P.sup_parts]; exact Finset.mem_sup.mpr ⟨C, hCP, hxC⟩
    · rw [← P.sup_parts, Finset.mem_sup] at hxS
      obtain ⟨C, hCP, hxC⟩ := hxS
      exact ⟨C, ⟨fun h ↦ hxB (h ▸ hxC), hCP⟩, hxC⟩
  bot_notMem h := P.bot_notMem (Finset.mem_of_mem_erase h)

theorem pathsEndingAt_move_none {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} {P : Finset ι} {s t : ι → V} {B : Finset ι}
    (hB_sub : B ⊆ pathsEndingAt P s t a) (hdel_eq : delA = true → pathsEndingAt P s t a = B) :
    pathsEndingAt P (moveSrc a delA B s) (moveDst a delA B t) (moveNewLeaf V a delA) = B := by
  ext p
  simp only [mem_pathsEndingAt_iff, moveSrc_apply, moveDst_apply, moveEnd_eq_moveNewLeaf_iff]
  refine ⟨?_, fun hpB ↦ ?_⟩
  · rintro ⟨hpP, ⟨hsa, hpB | rfl⟩ | ⟨hta, hpB | rfl⟩⟩ <;> first
      | exact hpB
      | (rw [← hdel_eq rfl, mem_pathsEndingAt_iff]; exact ⟨hpP, Or.inl hsa⟩)
      | (rw [← hdel_eq rfl, mem_pathsEndingAt_iff]; exact ⟨hpP, Or.inr hta⟩)
  · obtain ⟨hpP, hsa | hta⟩ := mem_pathsEndingAt_iff.mp (hB_sub hpB)
    · exact ⟨hpP, Or.inl ⟨hsa, Or.inl hpB⟩⟩
    · exact ⟨hpP, Or.inr ⟨hta, Or.inl hpB⟩⟩

theorem pathsEndingAt_move_some_a {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} (hdel : delA = false) {P : Finset ι} {s t : ι → V} {B : Finset ι} :
    pathsEndingAt P (moveSrc a delA B s) (moveDst a delA B t)
        (moveLift a delA (x := a) (Or.inr hdel)) = pathsEndingAt P s t a \ B := by
  ext p; simp only [mem_pathsEndingAt_iff, Finset.mem_sdiff, moveSrc_apply, moveDst_apply]
  have hend : ∀ x : V,
      moveEnd a delA B p x = moveLift a delA (x := a) (Or.inr hdel) ↔ x = a ∧ p ∉ B := fun x ↦ by
    by_cases hxa : x = a
    · rw [hxa]; by_cases hpB : p ∈ B
      · simp [moveEnd_of_mem a delA B hpB, hpB]
      · simp [moveEnd_of_notMem_false a B hpB hdel, hpB]
    · simp [moveEnd_of_ne a delA B p hxa, hxa]
  rw [hend (s p), hend (t p)]; tauto

theorem pathsEndingAt_move_some_ne {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a x : V} {delA : Bool} {P : Finset ι} {s t : ι → V} {B : Finset ι} (hx : x ≠ a) :
    pathsEndingAt P (moveSrc a delA B s) (moveDst a delA B t)
        (moveLift a delA (Or.inl hx)) = pathsEndingAt P s t x := by
  ext p; simp only [mem_pathsEndingAt_iff, moveSrc_apply, moveDst_apply]
  have hend : ∀ y : V,
      moveEnd a delA B p y = moveLift a delA (Or.inl hx) ↔ y = x := fun y ↦ by
    by_cases hya : y = a
    · rw [hya]; dsimp [moveEnd]; split_ifs with h
      · exact ⟨fun heq ↦ (moveNewLeaf_ne_moveLift a delA _ heq).elim, fun h ↦ (hx h.symm).elim⟩
      · rw [moveLift_eq_moveLift_iff]
    · rw [moveEnd_of_ne a delA B p hya, moveLift_eq_moveLift_iff]
  rw [hend (s p), hend (t p)]

/-- Moved leaf-bin partitions `moveBins`: single bin `{B}` at `moveNewLeaf`,
`(bins a).parts.erase B` at `moveA` (when `delA = false`), and `bins x` at every `x ≠ a`. -/
def moveBins {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} {P : Finset ι} {s t : ι → V}
    (bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)) {B : Finset ι}
    (hB : B ∈ (bins a).parts) (hdel_eq : delA = true → pathsEndingAt P s t a = B)
    (z : MoveVertex V a delA) :
    Finpartition (pathsEndingAt P (moveSrc a delA B s) (moveDst a delA B t) z) :=
  if hz0 : z.1 = none then
    have hzeq : moveNewLeaf V a delA = z := Subtype.ext hz0.symm
    (Finpartition.indiscrete ((bins a).ne_bot hB)).copy
      ((pathsEndingAt_move_none ((bins a).subset hB) hdel_eq).symm.trans (congrArg _ hzeq))
  else if hza : z.1 = some a then
    have hdel : delA = false := z.2 hza
    have hzeq : moveLift a delA (x := a) (Or.inr hdel) = z := Subtype.ext hza.symm
    (finpartitionErase (bins a) B hB).copy
      ((pathsEndingAt_move_some_a hdel).symm.trans (congrArg _ hzeq))
  else
    let x : V := z.1.get (Option.isSome_iff_ne_none.mpr hz0)
    have hzx : some x = z.1 := Option.some_get _
    have hxa : x ≠ a := fun h ↦ hza (hzx.symm.trans (congrArg Option.some h))
    have hzeq : moveLift a delA (Or.inl hxa) = z := Subtype.ext hzx
    (bins x).copy ((pathsEndingAt_move_some_ne hxa).symm.trans (congrArg _ hzeq))

theorem moveBins_parts_moveNewLeaf {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} {P : Finset ι} {s t : ι → V}
    (bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)) {B : Finset ι}
    (hB : B ∈ (bins a).parts) (hdel_eq : delA = true → pathsEndingAt P s t a = B) :
    (moveBins bins hB hdel_eq (moveNewLeaf V a delA)).parts = {B} := by
  dsimp only [moveBins, moveNewLeaf]
  rw [dite_eq_left (rfl : (none : Option V) = none)]
  exact (Finpartition.copy_parts _ _).trans (Finpartition.indiscrete_parts _)

theorem moveBins_parts_moveA {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} (hdel : delA = false) {P : Finset ι} {s t : ι → V}
    (bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)) {B : Finset ι}
    (hB : B ∈ (bins a).parts) (hdel_eq : delA = true → pathsEndingAt P s t a = B) :
    (moveBins bins hB hdel_eq (moveLift a delA (x := a) (Or.inr hdel))).parts =
      (bins a).parts.erase B := by
  dsimp only [moveBins, moveLift]
  rw [dite_eq_right (Option.some_ne_none a), dite_eq_left (rfl : some a = some a)]
  exact Finpartition.copy_parts _ _

theorem moveBins_parts_moveLift_of_ne {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a x : V} {delA : Bool} {P : Finset ι} {s t : ι → V}
    (bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)) {B : Finset ι}
    (hB : B ∈ (bins a).parts) (hdel_eq : delA = true → pathsEndingAt P s t a = B)
    (hx : x ≠ a) :
    (moveBins bins hB hdel_eq (moveLift a delA (Or.inl hx))).parts = (bins x).parts := by
  dsimp only [moveBins, moveLift]
  rw [dite_eq_right (Option.some_ne_none x), dite_eq_right fun h ↦ hx (Option.some.inj h)]
  exact Finpartition.copy_parts _ _

theorem moveBins_parts_empty_of_internal {V : Type u} {ι : Type v} [Fintype V] [DecidableEq V]
    [DecidableEq ι] {T : SimpleGraph V} [DecidableRel T.Adj] {a x : V} {delA : Bool}
    {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    (bins : ∀ y : V, Finpartition (pathsEndingAt P s t y)) {B : Finset ι}
    (hB : B ∈ (bins a).parts) (hdel_eq : delA = true → pathsEndingAt P s t a = B)
    (hx : x ≠ a) (hx_int : x ∈ T.internalNodes) :
    (moveBins bins hB hdel_eq (moveLift a delA (Or.inl hx))).parts = ∅ := by
  rw [moveBins_parts_moveLift_of_ne bins hB hdel_eq hx, Finset.eq_empty_iff_forall_notMem]
  have hleaf_ne : ∀ y ∈ T.leaves, y ≠ x := fun y hy hxy ↦
    (mem_internalNodes_iff.mp hx_int) (mem_leaves_iff.mp (hxy ▸ hy))
  intro C hC
  have hsub := (bins x).subset hC
  have hemp : pathsEndingAt P s t x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    obtain ⟨hpP, hsa | hta⟩ := mem_pathsEndingAt_iff.mp hp
    · exact hleaf_ne (s p) (isLeafPathSystem_iff.mp hP p hpP).1 hsa
    · exact hleaf_ne (t p) (isLeafPathSystem_iff.mp hP p hpP).2.1 hta
  rw [hemp, Finset.subset_empty] at hsub
  exact (bins x).ne_bot hC hsub

/-- When `u s(a, v) = 1`, leaf `a` has at most one bin, so `pathsEndingAt P s t a = B` for any
bin `B ∈ (bins a).parts`. -/
theorem delA_true_imp_pathsEndingAt_eq {V : Type u} {ι : Type v} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {u : Sym2 V → ℕ}
    {P : Finset ι} [DecidableEq ι] {s t : ι → V}
    {bins : ∀ x : V, Finpartition (pathsEndingAt P s t x)} {a v : V}
    (ha_leaf : a ∈ T.leaves) (hav : T.Adj a v)
    (hbins_cap : ∀ x ∈ T.leaves, ∀ y : V, T.Adj x y → (bins x).parts.card ≤ u s(x, y))
    {B : Finset ι} (hB : B ∈ (bins a).parts) (hdel : decide (u s(a, v) = 1) = true) :
    pathsEndingAt P s t a = B := by
  have hcard : (bins a).parts.card ≤ 1 := (of_decide_eq_true hdel) ▸ hbins_cap a ha_leaf v hav
  have hparts : (bins a).parts = {B} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hB, fun C hC ↦ Finset.card_le_one.mp hcard C hC B hB⟩
  rw [← (bins a).sup_parts, hparts, Finset.sup_singleton, id_eq]

/-- Value of `(moveEnd a delA B p x).1` in terms of `Option V`. -/
theorem moveEnd_val_ite {V : Type u} {ι : Type v} [DecidableEq V] [DecidableEq ι]
    {a : V} {delA : Bool} (B : Finset ι) (p : ι) (x : V) :
    (moveEnd a delA B p x).1 =
      if x = a ∧ (p ∈ B ∨ delA = true) then none else some x := by
  split_ifs with hc
  · rw [(moveEnd_eq_moveNewLeaf_iff a delA B p x).mpr hc, moveNewLeaf_val]
  · by_cases hxa : x = a
    · have hnot : ¬(p ∈ B ∨ delA = true) := fun h ↦ hc ⟨hxa, h⟩
      rw [not_or] at hnot
      have hdel_f : delA = false := Bool.eq_false_iff.mpr hnot.2
      rw [hxa, moveEnd_of_notMem_false a B hnot.1 hdel_f, moveLift_val]
    · rw [moveEnd_of_ne a delA B p hxa, moveLift_val]

/-- Expresses the match-based capacity formula on `MoveVertex V a delA` in terms of `moveCap`. -/
theorem match_eq_moveCap {V : Type u} [DecidableEq V] {a v w : V} (delA : Bool)
    (haw : a ≠ w) (hav : v ≠ a) (u : Sym2 V → ℕ) (z₁ z₂ : MoveVertex V a delA) :
    (match z₁.1, z₂.1 with
      | none, _ => 1
      | _, none => 1
      | some x, some y =>
        if s(x, y) = s(v, w) then u s(v, w) - 1
        else if delA = false ∧ s(x, y) = s(a, v) then u s(a, v) - 1
        else u s(x, y)) = moveCap a v w delA u s(z₁, z₂) := by
  rcases moveVertex_eq_or_eq z₁ with rfl | ⟨x, hx, rfl⟩
  · rw [moveNewLeaf_val, moveCap_moveNewLeaf_left]
  rcases moveVertex_eq_or_eq z₂ with rfl | ⟨y, hy, rfl⟩
  · rw [moveLift_val, moveNewLeaf_val, moveCap_moveNewLeaf_right]
  rw [moveLift_val, moveLift_val]
  have hmk : ∀ {c d p q : V} {hc : c ≠ a ∨ delA = false} {hd : d ≠ a ∨ delA = false}
      {hp : p ≠ a ∨ delA = false} {hq : q ≠ a ∨ delA = false},
      s(c, d) = s(p, q) →
      s(moveLift a delA hc, moveLift a delA hd) = s(moveLift a delA hp, moveLift a delA hq) :=
    fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact Sym2.eq_swap
  dsimp only
  split_ifs with hvw' hav'
  · rw [hmk hvw' (hp := Or.inl hav) (hq := Or.inl haw.symm), moveCap_moveLift_vw]
  · rw [hmk hav'.2 (hp := Or.inr hav'.1) (hq := Or.inr hav'.1),
      moveCap_moveLift_av haw u _ _ hav'.1]
  · have hor : delA = true ∨ s(x, y) ≠ s(a, v) :=
      if hdb : delA = true then Or.inl hdb else Or.inr fun h ↦ hav' ⟨Bool.eq_false_iff.mpr hdb, h⟩
    rw [moveCap_moveLift_of_ne u hx hy hvw' hor]

end MoveData

end Papers.arxiv_2609_07949
