module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexuan Liu, "Trident Tableaux for
   Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall Tableaux",
   arXiv:2609.28892, https://arxiv.org/abs/2609.28892v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2609_28892.NetworkPathComponents
public import Papers.arxiv_2609_28892.Tableaux

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Inv

/-!
# Word Reading and Tableau Encoding of Tree-Child Networks

Formalizes the word-reading encoding from Section 2.1 of Hexuan Liu,
*Trident Tableaux for Tree-Child Networks with One Reticulation Node: A Bijection with Two-Wall
Tableaux* (`arXiv:2609.28892v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): the leaf permutation `encodeLeafPerm`, the reading-position bijection
`readPosEquiv`, the encoded tableau `encodeTableau`, `NetworkIso`-invariance, and quotient descent
`encodeChoiceClass`.

## Main declarations

- `Papers.arxiv_2609_28892.encodeLeafPerm`,
  `Papers.arxiv_2609_28892.leafLabel_encodeLeafPerm`
- `Papers.arxiv_2609_28892.IsReadVertex`, `Papers.arxiv_2609_28892.ReadVertex`,
  `Papers.arxiv_2609_28892.card_readVertex`
- `Papers.arxiv_2609_28892.vertexKey`, `Papers.arxiv_2609_28892.readPosEquiv`,
  `Papers.arxiv_2609_28892.readCol`, `Papers.arxiv_2609_28892.encodeWord`
- `Papers.arxiv_2609_28892.readParents`, `Papers.arxiv_2609_28892.encodeBottomCol`,
  `Papers.arxiv_2609_28892.encodeTableau`
- `Papers.arxiv_2609_28892.encodeLeafPerm_freeEdgeChoiceEquiv`,
  `Papers.arxiv_2609_28892.encodeTableau_freeEdgeChoiceEquiv`,
  `Papers.arxiv_2609_28892.encodeChoiceClass`

## Source correspondence

- `arxiv.tex` §2.1: collapsed reading word, associated
  `TridentShapeTableau`, leaf permutation, and isomorphism invariance.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_28892

/-! ### Section 3: Word reading, tableau encoding, and isomorphism invariance -/

section WordReadingAndTableau
universe u u₂
variable {V : Type u} {W : Type u₂} [Fintype V] [Fintype W]

/-- Permutation of `Fin (n + 1)` recording leaf labels along wave-indexed path-components. -/
noncomputable def encodeLeafPerm {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Equiv.Perm (Fin (n + 1)) :=
  (compIndexEquiv N ch).trans ((compLeafEquiv N ch).trans
    ((Equiv.subtypeEquivRight fun _ ↦ (subdivideNetwork N.1 ch).isLeaf_iff).trans
      (subdivideNetwork N.1 ch).leafLabel.symm))
/-- Definitional unfolding of `encodeLeafPerm`. -/
lemma encodeLeafPerm_def {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1) :
    encodeLeafPerm N ch = (compIndexEquiv N ch).trans ((compLeafEquiv N ch).trans
      ((Equiv.subtypeEquivRight fun _ ↦ (subdivideNetwork N.1 ch).isLeaf_iff).trans
        (subdivideNetwork N.1 ch).leafLabel.symm)) := by rfl
/-- `leafLabel` applied to `encodeLeafPerm N ch i` yields the leaf of component `i`. -/
theorem leafLabel_encodeLeafPerm {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (i : Fin (n + 1)) :
    ((subdivideNetwork N.1 ch).leafLabel (encodeLeafPerm N ch i)).1 =
      (compLeaf N ch (compIndexEquiv N ch i)).1 := by
  rw [encodeLeafPerm_def, compLeaf_def]; simp

/-- Vertices of `subdivideNetwork N.1 ch` contributing an occurrence to the collapsed reading word:
reticulation nodes of `subdivideNetwork N.1 ch` and original tree nodes `.inl v` of `N.1`. -/
def IsReadVertex {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) : Prop :=
  (subdivideNetwork N.1 ch).IsRetNode x ∨ ∃ v : V, N.1.IsTreeNode v ∧ x = .inl v
/-- Definitional unfolding of `IsReadVertex`. -/
lemma isReadVertex_def {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) :
    IsReadVertex N ch x =
      ((subdivideNetwork N.1 ch).IsRetNode x ∨ ∃ v : V, N.1.IsTreeNode v ∧ x = .inl v) := by rfl
/-- Classical decidability of `IsReadVertex N ch`. -/
noncomputable instance instDecidablePredIsReadVertex {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) : DecidablePred (IsReadVertex N ch) := Classical.decPred _
/-- Subtype of vertices read into the encoding word of `subdivideNetwork N.1 ch`. -/
abbrev ReadVertex {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1) :=
  {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool) // IsReadVertex N ch x}

/-- Every reticulation node of `subdivideNetwork N.1 ch` is a read vertex. -/
theorem isReadVertex_of_isRetNode {m : ℕ} {N : OneRetTreeChild V m} {ch : FreeEdgeChoice N.1}
    {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : (subdivideNetwork N.1 ch).IsRetNode x) : IsReadVertex N ch x :=
  Or.inl hx
/-- Every original tree node `.inl v` of `N.1` is a read vertex. -/
theorem isReadVertex_of_isTreeNode {m : ℕ} {N : OneRetTreeChild V m} {ch : FreeEdgeChoice N.1}
    {v : V} (hv : N.1.IsTreeNode v) : IsReadVertex N ch (.inl v) :=
  Or.inr ⟨v, hv, rfl⟩
/-- `.inl v` is a read vertex iff `v` is a reticulation node or tree node of `N.1`. -/
@[simp] theorem isReadVertex_inl {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (v : V) : IsReadVertex N ch (.inl v) ↔ N.1.IsRetNode v ∨ N.1.IsTreeNode v := by
  simp [isReadVertex_def, subdivideNetwork_isRetNode_inl]
/-- Inserted tree nodes `.inr (u, false)` are omitted from `ReadVertex`. -/
@[simp] theorem not_isReadVertex_inr_false {m : ℕ} (N : OneRetTreeChild V m)
    (ch : FreeEdgeChoice N.1) (u : {u : V // IsFreeTreeNode N.1 u}) :
    ¬ IsReadVertex N ch (.inr (u, false)) := by
  simp [isReadVertex_def, subdivideNetwork_not_isRetNode_inr_false]
/-- Inserted reticulation nodes `.inr (u, true)` belong to `ReadVertex`. -/
@[simp] theorem isReadVertex_inr_true {m : ℕ} (N : OneRetTreeChild V m) (ch : FreeEdgeChoice N.1)
    (u : {u : V // IsFreeTreeNode N.1 u}) : IsReadVertex N ch (.inr (u, true)) :=
  isReadVertex_of_isRetNode (subdivideNetwork_isRetNode_inr_true N.1 ch u)
/-- No `ReadVertex` is a leaf of `subdivideNetwork N.1 ch`. -/
theorem ReadVertex.not_isLeaf {m : ℕ} {N : OneRetTreeChild V m} {ch : FreeEdgeChoice N.1}
    (r : ReadVertex N ch) : ¬ (subdivideNetwork N.1 ch).IsLeaf r.1 := by
  rcases r.2 with hr | ⟨v, hv, heq⟩
  exacts [hr.not_isLeaf, heq ▸ ((subdivideNetwork_isTreeNode_inl N.1 ch v).mpr hv).not_isLeaf]

/-- The collapsed reading domain `ReadVertex N ch` has cardinality `2 * n + 1`. -/
theorem card_readVertex {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1) :
    Fintype.card (ReadVertex N ch) = 2 * n + 1 := by
  classical
  let M := subdivideNetwork N.1 ch
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (IsReadVertex N ch) =
      M.retNodes ∪ N.1.treeNodes.image Sum.inl := by
    ext x; simp only [mem_filter, mem_univ, true_and, isReadVertex_def, mem_union,
      M.mem_retNodes_iff, mem_image, N.1.mem_treeNodes_iff]
    exact or_congr_right ⟨fun ⟨v, h1, h2⟩ ↦ ⟨v, h1, h2.symm⟩, fun ⟨v, h1, h2⟩ ↦ ⟨v, h1, h2.symm⟩⟩
  have hdisj : Disjoint M.retNodes (N.1.treeNodes.image Sum.inl) :=
    Finset.disjoint_left.mpr fun x hret htr ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp htr
      exact ((subdivideNetwork_isRetNode_inl N.1 ch v).mp
        (M.mem_retNodes_iff.mp hret)).not_isTreeNode (N.1.mem_treeNodes_iff.mp hv)
  have htr : N.1.treeNodes.card = n + 1 :=
    (N.1.treeNodes_card_of_ret_one N.2.2).trans (Fintype.card_fin (n + 1))
  rw [hset, Finset.card_union_of_disjoint hdisj, card_retNodes_subdivideNetwork N ch,
    Finset.card_image_of_injective _ Sum.inl_injective, htr]; omega

/-- Lexicographic key `(component_index, depth)` of any vertex in `subdivideNetwork N.1 ch`. -/
noncomputable def vertexKey {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) : ℕ ×ₗ ℕ :=
  toLex (((compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) x)).val,
    compDepth (subdivideNetwork N.1 ch) x)
/-- Definitional unfolding of `vertexKey`. -/
lemma vertexKey_apply {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)) :
    vertexKey N ch x =
      toLex (((compIndexEquiv N ch).symm (compStart (subdivideNetwork N.1 ch) x)).val,
        compDepth (subdivideNetwork N.1 ch) x) := by rfl
/-- `vertexKey N ch` is injective on all vertices of `subdivideNetwork N.1 ch`. -/
theorem vertexKey_injective {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1) :
    Injective (vertexKey N ch) := fun _ _ h ↦ by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (ofLex.injective h)
  exact eq_of_subdivide_compStart_depth_eq N ch
    ((compIndexEquiv N ch).symm.injective (Fin.ext h1)) h2
/-- `vertexKey` of the `i`-th wave-indexed start vertex is `toLex (i.val, 0)`. -/
@[simp] theorem vertexKey_compIndexEquiv {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (i : Fin (n + 1)) :
    vertexKey N ch (compIndexEquiv N ch i).1 = toLex (i.val, 0) := by simp [vertexKey_apply]

private theorem not_lt_between_toLex_succ {a b : ℕ} (z : ℕ ×ₗ ℕ) :
    ¬ (toLex (a, b) < z ∧ z < toLex (a, b + 1)) := by
  obtain ⟨⟨c, d⟩, rfl⟩ := toLex.surjective z
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]; omega

private noncomputable def readKeySet {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Finset (ℕ ×ₗ ℕ) :=
  Finset.univ.image fun r : ReadVertex N ch ↦ vertexKey N ch r.1
private theorem card_readKeySet {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : (readKeySet N ch).card = 2 * n + 1 := by
  have hinj : Injective (fun r : ReadVertex N ch ↦ vertexKey N ch r.1) :=
    fun _ _ h ↦ Subtype.ext (vertexKey_injective N ch h)
  rw [readKeySet, Finset.card_image_of_injective _ hinj, Finset.card_univ, card_readVertex]

/-- Reading-position bijection `ReadVertex N ch ≃ Fin (2 * n + 1)` ordered by `vertexKey`. -/
noncomputable def readPosEquiv {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : ReadVertex N ch ≃ Fin (2 * n + 1) :=
  let keyMap : ReadVertex N ch → {k // k ∈ readKeySet N ch} :=
    fun r ↦ ⟨vertexKey N ch r.1, Finset.mem_image_of_mem _ (mem_univ r)⟩
  have hbij : Bijective keyMap :=
    ⟨fun _ _ h ↦ Subtype.ext (vertexKey_injective N ch (congrArg Subtype.val h)),
      fun ⟨_, hk⟩ ↦ let ⟨r, _, hr⟩ := Finset.mem_image.mp hk; ⟨r, Subtype.ext hr⟩⟩
  (Equiv.ofBijective keyMap hbij).trans
    ((readKeySet N ch).orderIsoOfFin (card_readKeySet N ch)).toEquiv.symm
/-- `readPosEquiv N ch` is strictly monotone with respect to `vertexKey N ch`. -/
theorem readPosEquiv_lt_iff {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    {r₁ r₂ : ReadVertex N ch} :
    readPosEquiv N ch r₁ < readPosEquiv N ch r₂ ↔
      vertexKey N ch r₁.1 < vertexKey N ch r₂.1 := by
  let iso := (readKeySet N ch).orderIsoOfFin (card_readKeySet N ch)
  change iso.symm _ < iso.symm _ ↔ _; exact iso.symm.lt_iff_lt
/-- Order-preserving `≤` characterization for `readPosEquiv N ch`. -/
theorem readPosEquiv_le_iff {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    {r₁ r₂ : ReadVertex N ch} :
    readPosEquiv N ch r₁ ≤ readPosEquiv N ch r₂ ↔
      vertexKey N ch r₁.1 ≤ vertexKey N ch r₂.1 :=
  not_lt.symm.trans ((not_congr (readPosEquiv_lt_iff N ch)).trans not_lt)

/-- Reading position of `b` is one after `a` iff `vertexKey N ch b.1` immediately follows
`vertexKey N ch a.1` among `ReadVertex N ch`. -/
theorem readPosEquiv_val_eq_succ_iff {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {a b : ReadVertex N ch} :
    (readPosEquiv N ch b).val = (readPosEquiv N ch a).val + 1 ↔
      vertexKey N ch a.1 < vertexKey N ch b.1 ∧
        ∀ c : ReadVertex N ch, ¬ (vertexKey N ch a.1 < vertexKey N ch c.1 ∧
          vertexKey N ch c.1 < vertexKey N ch b.1) := by
  refine ⟨fun h ↦ ⟨(readPosEquiv_lt_iff N ch).mp (Fin.lt_def.mpr (by omega)), fun c ⟨h1, h2⟩ ↦ ?_⟩,
    fun ⟨hlt, hmid⟩ ↦ ?_⟩
  · have l1 : (readPosEquiv N ch a).val < (readPosEquiv N ch c).val :=
      (readPosEquiv_lt_iff N ch).mpr h1
    have l2 : (readPosEquiv N ch c).val < (readPosEquiv N ch b).val :=
      (readPosEquiv_lt_iff N ch).mpr h2
    omega
  · have hab : (readPosEquiv N ch a).val < (readPosEquiv N ch b).val :=
      (readPosEquiv_lt_iff N ch).mpr hlt
    have hb_lt := (readPosEquiv N ch b).isLt
    let c := (readPosEquiv N ch).symm ⟨(readPosEquiv N ch a).val + 1, by omega⟩
    have hc_val : (readPosEquiv N ch c).val = (readPosEquiv N ch a).val + 1 := by simp [c]
    by_contra hne
    exact hmid c ⟨(readPosEquiv_lt_iff N ch).mp (Fin.lt_def.mpr (by omega)),
      (readPosEquiv_lt_iff N ch).mp (Fin.lt_def.mpr (by omega))⟩

/-- `a` sits at the final reading position `2 * n` iff every read vertex has key at most `a`. -/
theorem readPosEquiv_val_eq_last_iff {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {a : ReadVertex N ch} :
    (readPosEquiv N ch a).val = 2 * n ↔
      ∀ c : ReadVertex N ch, vertexKey N ch c.1 ≤ vertexKey N ch a.1 := by
  refine ⟨fun h c ↦ (readPosEquiv_le_iff N ch).mp (Fin.le_def.mpr (by
    have := (readPosEquiv N ch c).isLt; omega)), fun hall ↦ ?_⟩
  let c := (readPosEquiv N ch).symm ⟨2 * n, by omega⟩
  have hc : (readPosEquiv N ch c).val ≤ (readPosEquiv N ch a).val :=
    (readPosEquiv_le_iff N ch).mpr (hall c)
  have hc_val : (readPosEquiv N ch c).val = 2 * n := by simp [c]
  have ha_lt := (readPosEquiv N ch a).isLt; omega

private noncomputable def retStartCol {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : (subdivideNetwork N.1 ch).IsRetNode x) : Fin n :=
  Classical.choose (Fin.eq_succ_of_ne_zero
    (i := (compIndexEquiv N ch).symm ⟨x, (isPathCompStart_iff _).mpr (.inr hx)⟩)
    fun h ↦ hx.ne_root ((congrArg Subtype.val
      (((compIndexEquiv N ch).apply_symm_apply _).symm.trans
        ((congrArg (compIndexEquiv N ch) h).trans (compIndexEquiv_zero N ch)))).trans
      (rootStart_val _)))
private theorem compIndexEquiv_retStartCol {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {x : V ⊕ ({u : V // IsFreeTreeNode N.1 u} × Bool)}
    (hx : (subdivideNetwork N.1 ch).IsRetNode x) :
    (compIndexEquiv N ch (retStartCol N ch hx).succ).1 = x := by
  have h : (compIndexEquiv N ch).symm ⟨x, (isPathCompStart_iff _).mpr (.inr hx)⟩ =
      (retStartCol N ch hx).succ :=
    Classical.choose_spec (Fin.eq_succ_of_ne_zero
      (i := (compIndexEquiv N ch).symm ⟨x, (isPathCompStart_iff _).mpr (.inr hx)⟩)
      fun h ↦ hx.ne_root ((congrArg Subtype.val
        (((compIndexEquiv N ch).apply_symm_apply _).symm.trans
          ((congrArg (compIndexEquiv N ch) h).trans (compIndexEquiv_zero N ch)))).trans
        (rootStart_val _)))
  calc
    (compIndexEquiv N ch (retStartCol N ch hx).succ).1
      = (compIndexEquiv N ch
          ((compIndexEquiv N ch).symm ⟨x, (isPathCompStart_iff _).mpr (.inr hx)⟩)).1 :=
          congrArg (fun j ↦ (compIndexEquiv N ch j).1) h.symm
    _ = x := congrArg Subtype.val ((compIndexEquiv N ch).apply_symm_apply _)

/-- Column letter `Fin n` assigned to a vertex in `ReadVertex N ch`. -/
noncomputable def readCol {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (r : ReadVertex N ch) : Fin n := by
  classical exact if hr : (subdivideNetwork N.1 ch).IsRetNode r.1 then retStartCol N ch hr
  else
    have htree : (subdivideNetwork N.1 ch).IsTreeNode r.1 := by
      obtain ⟨v, hv, heq⟩ := r.2.resolve_left hr
      exact heq ▸ (subdivideNetwork_isTreeNode_inl N.1 ch v).mpr hv
    let ex := (subdivideNetwork_treeNode_children N.1 ch N.2.1 htree).1.exists
    retStartCol N ch (Classical.choose_spec ex).2

/-- Collapsed reading word of length `2 * n + 1` over `Fin n`. -/
noncomputable def encodeWord {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : List (Fin n) :=
  List.ofFn fun p : Fin (2 * n + 1) ↦ readCol N ch ((readPosEquiv N ch).symm p)
/-- Length of `encodeWord N ch` is `2 * n + 1`. -/
@[simp] theorem length_encodeWord {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : (encodeWord N ch).length = 2 * n + 1 := List.length_ofFn

/-- Parents of `(compIndexEquiv N ch c.succ).1` belonging to `ReadVertex N ch`. -/
noncomputable def readParents {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (c : Fin n) : Finset (ReadVertex N ch) := by
  classical exact Finset.univ.filter fun r ↦
    (subdivideNetwork N.1 ch).digraph.Adj r.1 (compIndexEquiv N ch c.succ).1
/-- Membership characterization for `readParents N ch c`. -/
theorem mem_readParents {n : ℕ} {N : OneRetTreeChild V (n + 1)} {ch : FreeEdgeChoice N.1}
    {c : Fin n} {r : ReadVertex N ch} :
    r ∈ readParents N ch c ↔
      (subdivideNetwork N.1 ch).digraph.Adj r.1 (compIndexEquiv N ch c.succ).1 := by
  classical simp [readParents]
private theorem isTreeNode_of_mem_readParents {n : ℕ} {N : OneRetTreeChild V (n + 1)}
    {ch : FreeEdgeChoice N.1} {c : Fin n} {r : ReadVertex N ch} (hr : r ∈ readParents N ch c) :
    (subdivideNetwork N.1 ch).IsTreeNode r.1 :=
  ret_parent_isTreeNode (subdivideNetwork N.1 ch) (subdivideNetwork_isTreeChild N.1 ch N.2.1)
    (isRetNode_compIndexEquiv_succ N ch c) (mem_readParents.mp hr)

private theorem readParents_inr_true {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {c : Fin n} {u : {u : V // IsFreeTreeNode N.1 u}}
    (hc : (compIndexEquiv N ch c.succ).1 = .inr (u, true)) :
    (∀ r : ReadVertex N ch, r ∈ readParents N ch c ↔
      r = ⟨.inl u.1, isReadVertex_of_isTreeNode u.2.isTreeNode⟩) ∧
      compMaxParentKey N ch c = toLex ((ofLex (vertexKey N ch (.inl u.1))).1,
        (ofLex (vertexKey N ch (.inl u.1))).2 + 1) := by
  have hpars : ∀ p, (subdivideNetwork N.1 ch).digraph.Adj p (compIndexEquiv N ch c.succ).1 ↔
      p = .inl u.1 ∨ p = .inr (u, false) := fun p ↦ by
    rw [hc, subdivideNetwork_digraph]
    rcases p with v | ⟨u', _ | _⟩
    · simp only [subdivideDigraph_adj_inl_inr, Sum.inl.injEq, reduceCtorEq, or_false]
    · simp only [subdivideDigraph_adj_inr_false_inr_true, reduceCtorEq, Sum.inr.injEq,
        Prod.mk.injEq, and_true, false_or]
    · simp [subdivideDigraph_adj_inr_true_inr]
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [mem_readParents, hpars r.1]
    exact ⟨fun h ↦ Subtype.ext
        (h.resolve_right fun h' ↦ not_isReadVertex_inr_false N ch u (h' ▸ r.2)),
      fun h ↦ .inl (congrArg Subtype.val h)⟩
  · have hadj : (subdivideNetwork N.1 ch).digraph.Adj (.inl u.1) (.inr (u, false)) := by
      rw [subdivideNetwork_digraph]; simp
    have hnr := subdivideNetwork_not_isRetNode_inr_false N.1 ch u
    have hkey : vertexKey N ch (.inr (u, false)) =
        toLex ((ofLex (vertexKey N ch (.inl u.1))).1,
          (ofLex (vertexKey N ch (.inl u.1))).2 + 1) := by
      rw [vertexKey_apply, vertexKey_apply, compStart_eq_of_adj_not_ret hadj hnr,
        compDepth_eq_succ_of_adj_not_ret hadj hnr]; rfl
    refine le_antisymm ?_ ?_
    · rw [compMaxParentKey_apply, maxParentKeyOf_le_iff]
      intro p hp
      change vertexKey N ch p ≤ _
      rcases (hpars p).mp hp with rfl | rfl
      · obtain ⟨⟨a, b⟩, hab⟩ := toLex.surjective (vertexKey N ch (.inl u.1))
        rw [← hab]; simp only [ofLex_toLex, Prod.Lex.toLex_le_toLex]
        exact .inr ⟨trivial, Nat.le_succ b⟩
      · rw [hkey]
    · rw [← hkey, compMaxParentKey_apply]
      exact le_maxParentKeyOf_of_adj (compIndexEquiv N ch) c ((hpars _).mpr (.inr rfl))

/-- Structure of `readParents N ch c` when the `(c + 1)`-th component starts at the unique
reticulation node `.inl ρ` of `N.1`. -/
theorem readParents_inl_ret {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) {c : Fin n} {ρ : V} (hρ : N.1.IsRetNode ρ)
    (hc : (compIndexEquiv N ch c.succ).1 = .inl ρ) :
    (∀ p, (subdivideNetwork N.1 ch).digraph.Adj p (.inl ρ) ↔
      ∃ v : V, N.1.digraph.Adj v ρ ∧ p = .inl v) ∧
    ∃ (p₁ p₂ : V) (ht₁ : N.1.IsTreeNode p₁) (ht₂ : N.1.IsTreeNode p₂),
      p₁ ≠ p₂ ∧ (∀ x : V, N.1.digraph.Adj x ρ ↔ x = p₁ ∨ x = p₂) ∧
      ∀ r : ReadVertex N ch, r ∈ readParents N ch c ↔
        r = ⟨.inl p₁, isReadVertex_of_isTreeNode ht₁⟩ ∨
          r = ⟨.inl p₂, isReadVertex_of_isTreeNode ht₂⟩ := by
  have hall : ∀ p, (subdivideNetwork N.1 ch).digraph.Adj p (.inl ρ) ↔
      ∃ v : V, N.1.digraph.Adj v ρ ∧ p = .inl v := by
    rintro (v | ⟨u, _ | _⟩)
    · simp only [subdivideNetwork_digraph, subdivideDigraph_adj_inl_inl, Sum.inl.injEq]
      exact ⟨fun ⟨h, _⟩ ↦ ⟨v, h, rfl⟩,
        fun ⟨_, h, heq⟩ ↦ heq ▸ ⟨h, fun hf ↦ hf.not_isRetNode_of_adj h hρ⟩⟩
    · simp only [subdivideNetwork_digraph, subdivideDigraph_adj_inr_false_inl, reduceCtorEq,
        and_false, exists_false, iff_false]
      exact fun h ↦ u.2.not_isRetNode_of_adj (ch u).2 (h ▸ hρ)
    · simp only [subdivideNetwork_digraph, subdivideDigraph_adj_inr_true_inl, reduceCtorEq,
        and_false, exists_false, iff_false]
      exact fun h ↦ u.2.not_isRetNode_of_adj (otherFreeChild N.1 u (ch u)).2 (h ▸ hρ)
  obtain ⟨ρ', p₁, p₂, _, hρ'_uniq, hne, hiff, ht₁, ht₂⟩ := exists_unique_ret_parents N.1 N.2.1 N.2.2
  obtain rfl : ρ = ρ' := hρ'_uniq ρ hρ
  refine ⟨hall, p₁, p₂, ht₁, ht₂, hne, hiff, fun r ↦ ?_⟩
  rw [mem_readParents, hc, hall]
  refine ⟨fun ⟨v, hv, hrv⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact ((hiff v).mp hv).imp (fun h1 ↦ Subtype.ext (hrv.trans (congrArg Sum.inl h1)))
      (fun h2 ↦ Subtype.ext (hrv.trans (congrArg Sum.inl h2)))
  · exact h.elim (fun h1 ↦ ⟨p₁, (hiff p₁).mpr (.inl rfl), congrArg Subtype.val h1⟩)
      (fun h2 ↦ ⟨p₂, (hiff p₂).mpr (.inr rfl), congrArg Subtype.val h2⟩)

/-- Every non-root path-component has at least one parent in `ReadVertex N ch`. -/
theorem readParents_nonempty {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (c : Fin n) : (readParents N ch c).Nonempty := by
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRetNode N.1 N.2.2
  have hmem := (subdivideNetwork N.1 ch).mem_retNodes_iff.mpr (isRetNode_compIndexEquiv_succ N ch c)
  rw [subdivideNetwork_mem_retNodes_of_ret_one N.1 ch hρ huniq] at hmem
  rcases hmem with hc | ⟨u, hc⟩
  · obtain ⟨_, p₁, _, ht₁, _, _, _, hiff⟩ := readParents_inl_ret N ch hρ hc
    exact ⟨_, (hiff _).mpr (.inl rfl)⟩
  · exact ⟨_, ((readParents_inr_true N ch hc).1 _).mpr rfl⟩

private theorem max_readParents_key_spec {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (c : Fin n) :
    let posSet := (readParents N ch c).image (readPosEquiv N ch)
    let rmax := (readPosEquiv N ch).symm (posSet.max' ((readParents_nonempty N ch c).image _))
    rmax ∈ readParents N ch c ∧ vertexKey N ch rmax.1 ≤ compMaxParentKey N ch c ∧
      ∀ z : ℕ ×ₗ ℕ, ¬ (vertexKey N ch rmax.1 < z ∧ z < compMaxParentKey N ch c) := by
  intro posSet rmax
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := Finset.mem_image.mp
    (posSet.max'_mem ((readParents_nonempty N ch c).image _))
  have hrmax : rmax = r₀ := by simp [rmax, ← hr₀_eq]
  rw [hrmax]; refine ⟨hr₀, ?_⟩
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRetNode N.1 N.2.2
  have hmem := (subdivideNetwork N.1 ch).mem_retNodes_iff.mpr (isRetNode_compIndexEquiv_succ N ch c)
  rw [subdivideNetwork_mem_retNodes_of_ret_one N.1 ch hρ huniq] at hmem
  rcases hmem with hc | ⟨u, hc⟩
  · obtain ⟨hall, _⟩ := readParents_inl_ret N ch hρ hc
    have heq : compMaxParentKey N ch c = vertexKey N ch r₀.1 := by
      refine le_antisymm ?_ ?_
      · rw [compMaxParentKey_apply, maxParentKeyOf_le_iff]
        intro p hp
        obtain ⟨v, hv, rfl⟩ := (hall p).mp (hc ▸ hp)
        let rv : ReadVertex N ch :=
          ⟨.inl v, isReadVertex_of_isTreeNode (ret_parent_isTreeNode N.1 N.2.1 hρ hv)⟩
        have hrv : rv ∈ readParents N ch c := mem_readParents.mpr (hc.symm ▸ hp)
        have hle_pos : readPosEquiv N ch rv ≤ readPosEquiv N ch r₀ :=
          hr₀_eq.symm ▸ posSet.le_max' _ (Finset.mem_image_of_mem _ hrv)
        exact (readPosEquiv_le_iff N ch).mp hle_pos
      · rw [compMaxParentKey_apply]
        exact le_maxParentKeyOf_of_adj (compIndexEquiv N ch) c (mem_readParents.mp hr₀)
    rw [heq]; exact ⟨le_rfl, fun _ ⟨h1, h2⟩ ↦ lt_irrefl _ (lt_trans h1 h2)⟩
  · obtain ⟨hiff, hmax⟩ := readParents_inr_true N ch hc
    have hr₀_u : r₀.1 = .inl u.1 := congrArg Subtype.val ((hiff r₀).mp hr₀)
    rw [hr₀_u, hmax]
    obtain ⟨⟨a, b⟩, hab⟩ := toLex.surjective (vertexKey N ch (.inl u.1))
    rw [← hab]; simp only [ofLex_toLex, Prod.Lex.toLex_le_toLex]
    exact ⟨.inr ⟨trivial, Nat.le_succ b⟩, not_lt_between_toLex_succ⟩

/-- Column index of the unique three-cell column (the reticulation node of `N.1`). -/
noncomputable def encodeBottomCol {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : Fin n :=
  let hρ := Classical.choose_spec (existsUnique_isRetNode N.1 N.2.2).exists
  retStartCol N ch ((subdivideNetwork_isRetNode_inl N.1 ch _).mpr hρ)
/-- Wave-indexed column `encodeBottomCol N ch` starts at the unique reticulation node of `N.1`. -/
theorem compIndexEquiv_encodeBottomCol {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    let ρ := Classical.choose (existsUnique_isRetNode N.1 N.2.2).exists
    N.1.IsRetNode ρ ∧ (compIndexEquiv N ch (encodeBottomCol N ch).succ).1 = .inl ρ := by
  let hρ := Classical.choose_spec (existsUnique_isRetNode N.1 N.2.2).exists
  exact ⟨hρ, compIndexEquiv_retStartCol N ch ((subdivideNetwork_isRetNode_inl N.1 ch _).mpr hρ)⟩

private theorem pair_min'_max' {α : Type*} [LinearOrder α] {S : Finset α} {a b : α}
    (hne : S.Nonempty) (hab : a ≠ b) (hmem : ∀ x, x ∈ S ↔ x = a ∨ x = b) :
    S.min' hne < S.max' hne ∧
      ((S.min' hne = a ∧ S.max' hne = b) ∨ (S.min' hne = b ∧ S.max' hne = a)) := by
  have hlt : ∀ {x y : α}, x < y → (∀ z, z ∈ S ↔ z = x ∨ z = y) →
      S.min' hne = x ∧ S.max' hne = y := fun {x y} hxy hm ↦
    ⟨((hm _).mp (S.min'_mem hne)).resolve_right fun hy ↦
        not_lt_of_ge (hy ▸ S.min'_le x ((hm x).mpr (.inl rfl))) hxy,
     ((hm _).mp (S.max'_mem hne)).resolve_left fun hx ↦
        not_lt_of_ge (hx ▸ S.le_max' y ((hm y).mpr (.inr rfl))) hxy⟩
  rcases lt_or_gt_of_ne hab with h1 | h2
  · obtain ⟨hm, hM⟩ := hlt h1 hmem; exact ⟨hm.symm ▸ hM.symm ▸ h1, .inl ⟨hm, hM⟩⟩
  · obtain ⟨hm, hM⟩ := hlt h2 fun z ↦ (hmem z).trans or_comm
    exact ⟨hm.symm ▸ hM.symm ▸ h2, .inr ⟨hm, hM⟩⟩

private theorem bottomCol_pos_pair {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) :
    let S := (readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)
    let hne := (readParents_nonempty N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)
    S.min' hne < S.max' hne := by
  intro S hne
  obtain ⟨hρ, hc⟩ := compIndexEquiv_encodeBottomCol N ch
  obtain ⟨_, p₁, p₂, ht₁, ht₂, hp_ne, _, hiff⟩ := readParents_inl_ret N ch hρ hc
  let r₁ : ReadVertex N ch := ⟨.inl p₁, isReadVertex_of_isTreeNode ht₁⟩
  let r₂ : ReadVertex N ch := ⟨.inl p₂, isReadVertex_of_isTreeNode ht₂⟩
  have hr_ne : readPosEquiv N ch r₁ ≠ readPosEquiv N ch r₂ := fun h ↦
    hp_ne (Sum.inl.inj (congrArg Subtype.val ((readPosEquiv N ch).injective h)))
  have hmem : ∀ q, q ∈ S ↔ q = readPosEquiv N ch r₁ ∨ q = readPosEquiv N ch r₂ := fun q ↦ by
    simp only [S, mem_image, hiff]
    exact ⟨fun ⟨r, hr, hq⟩ ↦ hr.imp (fun h ↦ hq.symm.trans (congrArg _ h))
        (fun h ↦ hq.symm.trans (congrArg _ h)),
      fun h ↦ h.elim (fun h1 ↦ ⟨r₁, .inl rfl, h1.symm⟩) (fun h2 ↦ ⟨r₂, .inr rfl, h2.symm⟩)⟩
  exact (pair_min'_max' hne hr_ne hmem).1

/-- Associated `TridentShapeTableau n` encoded from `(N, ch)`. -/
noncomputable def encodeTableau {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : TridentShapeTableau n where
  top c := readPosEquiv N ch
    ⟨(compIndexEquiv N ch c.succ).1,
      isReadVertex_of_isRetNode (isRetNode_compIndexEquiv_succ N ch c)⟩
  middle c := ((readParents N ch c).image (readPosEquiv N ch)).max'
    ((readParents_nonempty N ch c).image _)
  bottomCol := encodeBottomCol N ch
  bottom := ((readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)).min'
    ((readParents_nonempty N ch (encodeBottomCol N ch)).image _)
  top_strictMono c₁ c₂ h := by
    rw [readPosEquiv_lt_iff, vertexKey_compIndexEquiv, vertexKey_compIndexEquiv,
      Prod.Lex.toLex_lt_toLex]
    exact .inl (Nat.succ_lt_succ h)
  middle_strictMono c₁ c₂ h := by
    let p₁ := ((readParents N ch c₁).image (readPosEquiv N ch)).max'
      ((readParents_nonempty N ch c₁).image _)
    let p₂ := ((readParents N ch c₂).image (readPosEquiv N ch)).max'
      ((readParents_nonempty N ch c₂).image _)
    change p₁ < p₂
    have h₁ := max_readParents_key_spec N ch c₁; have h₂ := max_readParents_key_spec N ch c₂
    let r₁ := (readPosEquiv N ch).symm p₁; let r₂ := (readPosEquiv N ch).symm p₂
    have hk_lt := compMaxParentKey_strictMono N ch h
    suffices vertexKey N ch r₁.1 < vertexKey N ch r₂.1 by
      simpa [r₁, r₂] using (readPosEquiv_lt_iff N ch (r₁ := r₁) (r₂ := r₂)).mpr this
    by_contra hge; rw [not_lt] at hge
    have heq₁ : vertexKey N ch r₂.1 = compMaxParentKey N ch c₁ := le_antisymm (le_trans hge h₁.2.1)
      (not_lt.mp fun hlt ↦ h₂.2.2 (compMaxParentKey N ch c₁) ⟨hlt, hk_lt⟩)
    obtain ⟨q₁, hq₁, hq₁k⟩ := exists_parent_eq_maxParentKeyOf (compIndexEquiv N ch) c₁
      ⟨r₁.1, mem_readParents.mp h₁.1⟩
    have hq₁k' : vertexKey N ch q₁ = compMaxParentKey N ch c₁ := by
      rw [vertexKey_apply, compMaxParentKey_apply]; exact hq₁k
    have hq₁_eq : q₁ = r₂.1 := vertexKey_injective N ch (hq₁k'.trans heq₁.symm)
    have hret_eq := (subdivideNetwork_treeNode_children N.1 ch N.2.1
        (isTreeNode_of_mem_readParents h₂.1)).1.unique
      ⟨hq₁_eq ▸ hq₁, isRetNode_compIndexEquiv_succ N ch c₁⟩
      ⟨mem_readParents.mp h₂.1, isRetNode_compIndexEquiv_succ N ch c₂⟩
    exact ne_of_lt h (Fin.succ_inj.mp ((compIndexEquiv N ch).injective (Subtype.ext hret_eq)))
  middle_lt_top c := by
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (((readParents N ch c).image
      (readPosEquiv N ch)).max'_mem ((readParents_nonempty N ch c).image _))
    rw [← hreq, readPosEquiv_lt_iff, vertexKey_compIndexEquiv, vertexKey_apply,
      Prod.Lex.toLex_lt_toLex]
    exact .inl (compIndex_parent_lt N ch c (mem_readParents.mp hr))
  bottom_lt_middle := bottomCol_pos_pair N ch
  disjoint_top_middle i j h := by
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp (((readParents N ch j).image
      (readPosEquiv N ch)).max'_mem ((readParents_nonempty N ch j).image _))
    have heq := congrArg Subtype.val ((readPosEquiv N ch).injective (h.trans hreq.symm))
    exact (isRetNode_compIndexEquiv_succ N ch i).not_isTreeNode
      (heq.symm ▸ isTreeNode_of_mem_readParents hr)
  bottom_ne_top j h := by
    obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp
      (((readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)).min'_mem
        ((readParents_nonempty N ch _).image _))
    have heq := congrArg Subtype.val ((readPosEquiv N ch).injective (hreq.trans h))
    exact (isRetNode_compIndexEquiv_succ N ch j).not_isTreeNode
      (heq ▸ isTreeNode_of_mem_readParents hr)
  bottom_ne_middle j h := by
    by_cases hj : j = encodeBottomCol N ch
    · exact ne_of_lt (bottomCol_pos_pair N ch) (hj ▸ h)
    · obtain ⟨rb, hrb, hrb_eq⟩ := Finset.mem_image.mp
        (((readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)).min'_mem
          ((readParents_nonempty N ch _).image _))
      obtain ⟨rm, hrm, hrm_eq⟩ := Finset.mem_image.mp (((readParents N ch j).image
        (readPosEquiv N ch)).max'_mem ((readParents_nonempty N ch j).image _))
      have hr_eq : rb.1 = rm.1 :=
        congrArg Subtype.val ((readPosEquiv N ch).injective (hrb_eq.trans (h.trans hrm_eq.symm)))
      have hret_eq := (subdivideNetwork_treeNode_children N.1 ch N.2.1
          (isTreeNode_of_mem_readParents hrb)).1.unique
        ⟨hr_eq ▸ mem_readParents.mp hrm, isRetNode_compIndexEquiv_succ N ch j⟩
        ⟨mem_readParents.mp hrb, isRetNode_compIndexEquiv_succ N ch (encodeBottomCol N ch)⟩
      exact hj (Fin.succ_inj.mp ((compIndexEquiv N ch).injective (Subtype.ext hret_eq)))

/-- Top-row entry `c` of `encodeTableau N ch`. -/
@[simp] theorem encodeTableau_top {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (c : Fin n) : (encodeTableau N ch).top c = readPosEquiv N ch
      ⟨(compIndexEquiv N ch c.succ).1,
        isReadVertex_of_isRetNode (isRetNode_compIndexEquiv_succ N ch c)⟩ := by rfl
/-- Middle-row entry `c` of `encodeTableau N ch`. -/
theorem encodeTableau_middle {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1)
    (c : Fin n) :
    (encodeTableau N ch).middle c =
      ((readParents N ch c).image (readPosEquiv N ch)).max'
        ((readParents_nonempty N ch c).image _) := by rfl
/-- `bottomCol` of `encodeTableau N ch` equals `encodeBottomCol N ch`. -/
@[simp] theorem encodeTableau_bottomCol {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) : (encodeTableau N ch).bottomCol = encodeBottomCol N ch := by rfl
/-- Bottom-cell entry of `encodeTableau N ch`. -/
theorem encodeTableau_bottom {n : ℕ} (N : OneRetTreeChild V (n + 1)) (ch : FreeEdgeChoice N.1) :
    (encodeTableau N ch).bottom =
      ((readParents N ch (encodeBottomCol N ch)).image (readPosEquiv N ch)).min'
        ((readParents_nonempty N ch (encodeBottomCol N ch)).image _) := by rfl

/-- Top-row positions of `encodeTableau N ch` are precisely the reticulation starts of
non-root path-components. -/
theorem exists_encodeTableau_top_eq_iff {n : ℕ} (N : OneRetTreeChild V (n + 1))
    (ch : FreeEdgeChoice N.1) (p : Fin (2 * n + 1)) :
    (∃ q : Fin n, (encodeTableau N ch).top q = p) ↔
      (subdivideNetwork N.1 ch).IsRetNode ((readPosEquiv N ch).symm p).1 := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hr ↦ ⟨retStartCol N ch hr, ?_⟩⟩
  · rw [← hq, encodeTableau_top, Equiv.symm_apply_apply]
    exact isRetNode_compIndexEquiv_succ N ch q
  · apply (readPosEquiv N ch).symm.injective
    rw [encodeTableau_top, Equiv.symm_apply_apply]
    exact Subtype.ext (compIndexEquiv_retStartCol N ch hr)

/-! #### `NetworkIso`-invariance and quotient descent -/

private theorem compIndexEquiv_subdivideIso {n : ℕ} {N₁ : OneRetTreeChild V (n + 1)}
    {N₂ : OneRetTreeChild W (n + 1)} (e : NetworkIso N₁.1 N₂.1) (ch : FreeEdgeChoice N₁.1)
    (i : Fin (n + 1)) :
    (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch) i).1 =
      e.subdivideIso ch (compIndexEquiv N₁ ch i).1 := by
  let E := e.subdivideIso ch
  have hstart : ∀ x, IsPathCompStart (subdivideNetwork N₁.1 ch) x ↔
      IsPathCompStart (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)) (E x) := fun x ↦
    (isPathCompStart_iff _).trans ((or_congr
      ⟨fun h ↦ (congrArg E h).trans E.map_root, fun h ↦ E.toIso.injective (h.trans E.map_root.symm)⟩
      (E.isRetNode_iff x).symm).trans (isPathCompStart_iff _).symm)
  let sEquiv := E.toIso.toEquiv.subtypeEquiv hstart
  let f : Fin (n + 1) ≃ PathCompStart (subdivideNetwork N₁.1 ch) :=
    (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)).trans sEquiv.symm
  have hf_val : ∀ j, E (f j).1 = (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch) j).1 := fun j ↦
    E.toIso.toEquiv.apply_symm_apply _
  have hf_symm : ∀ p, f.symm (compStart (subdivideNetwork N₁.1 ch) p) =
      (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)).symm
        (compStart (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)) (E p)) := fun p ↦ by
    have hs : sEquiv (compStart (subdivideNetwork N₁.1 ch) p) =
        compStart (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)) (E p) :=
      Subtype.ext (E.map_compStart_and_depth p).1.symm
    simp [f, hs]
  have hf0 : f 0 = rootStart (subdivideNetwork N₁.1 ch) := Subtype.ext (E.toIso.injective
    ((hf_val 0).trans (((congrArg Subtype.val
      (compIndexEquiv_zero N₂ (e.freeEdgeChoiceEquiv ch))).trans (rootStart_val _)).trans
        (E.map_root.symm.trans (congrArg E (rootStart_val _).symm)))))
  have hf_par : ∀ (c : Fin n) p, (subdivideNetwork N₁.1 ch).digraph.Adj p (f c.succ).1 →
      f.symm (compStart (subdivideNetwork N₁.1 ch) p) < c.succ := fun c p hp ↦ by
    rw [hf_symm p]
    exact compIndex_parent_lt N₂ (e.freeEdgeChoiceEquiv ch) c
      (hf_val c.succ ▸ (E.map_adj_iff p _).mpr hp)
  have hkey_eq : maxParentKeyOf f = compMaxParentKey N₂ (e.freeEdgeChoiceEquiv ch) := by
    funext c; refine le_antisymm ?_ ?_
    · rw [maxParentKeyOf_le_iff]; intro p hp
      have hp' : (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)).digraph.Adj
          (E p) (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch) c.succ).1 :=
        hf_val c.succ ▸ (E.map_adj_iff p _).mpr hp
      rw [hf_symm p, ← (E.map_compStart_and_depth p).2, compMaxParentKey_apply]
      exact le_maxParentKeyOf_of_adj (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)) c hp'
    · rw [compMaxParentKey_apply, maxParentKeyOf_le_iff]; intro q hq
      have hp : (subdivideNetwork N₁.1 ch).digraph.Adj (E.symm q) (f c.succ).1 :=
        (E.map_adj_iff _ _).mp (by
          have h1 := E.apply_symm_apply q; rw [h1, hf_val c.succ]; exact hq)
      have h1 := E.apply_symm_apply q
      have hd := (E.map_compStart_and_depth (E.symm q)).2
      rw [← h1, hd, ← hf_symm (E.symm q)]
      exact le_maxParentKeyOf_of_adj f c hp
  have hf_eq := compIndexEquiv_unique N₁ ch f hf0 hf_par
    (hkey_eq ▸ compMaxParentKey_strictMono N₂ (e.freeEdgeChoiceEquiv ch))
  exact (hf_val i).symm.trans (congrArg (fun g : Fin (n + 1) ≃ _ ↦ E (g i).1) hf_eq)

/-- `encodeLeafPerm` is invariant under `NetworkIso`. -/
theorem encodeLeafPerm_freeEdgeChoiceEquiv {n : ℕ} {N₁ : OneRetTreeChild V (n + 1)}
    {N₂ : OneRetTreeChild W (n + 1)} (e : NetworkIso N₁.1 N₂.1) (ch : FreeEdgeChoice N₁.1) :
    encodeLeafPerm N₂ (e.freeEdgeChoiceEquiv ch) = encodeLeafPerm N₁ ch := by
  let E := e.subdivideIso ch
  apply Equiv.ext; intro i
  apply (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)).leafLabel.injective; apply Subtype.ext
  rw [leafLabel_encodeLeafPerm, ← E.map_leaf, leafLabel_encodeLeafPerm]
  have hl := (E.isLeaf_iff _).mpr (compLeaf N₁ ch (compIndexEquiv N₁ ch i)).2
  have hs : compStart (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch))
      (E (compLeaf N₁ ch (compIndexEquiv N₁ ch i)).1) =
      compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch) i :=
    Subtype.ext ((E.map_compStart_and_depth _).1.trans
      ((congrArg E (congrArg Subtype.val (compStart_compLeaf N₁ ch _))).trans
        (compIndexEquiv_subdivideIso e ch i).symm))
  exact congrArg Subtype.val (hs ▸ compLeaf_compStart_of_isLeaf N₂ _ hl)

private theorem strictMono_fin_ge {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ (m : ℕ) (hm : m < k), m ≤ (f ⟨m, hm⟩).val
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    have hlt := Fin.lt_def.mp
      (hf (a := ⟨m, by omega⟩) (b := ⟨m + 1, hm⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
    have := strictMono_fin_ge hf m (by omega); omega

/-- `encodeTableau` is invariant under `NetworkIso`. -/
theorem encodeTableau_freeEdgeChoiceEquiv {n : ℕ} {N₁ : OneRetTreeChild V (n + 1)}
    {N₂ : OneRetTreeChild W (n + 1)} (e : NetworkIso N₁.1 N₂.1) (ch : FreeEdgeChoice N₁.1) :
    encodeTableau N₂ (e.freeEdgeChoiceEquiv ch) = encodeTableau N₁ ch := by
  let E := e.subdivideIso ch
  have hkey : ∀ x, vertexKey N₂ (e.freeEdgeChoiceEquiv ch) (E x) = vertexKey N₁ ch x := fun x ↦ by
    have hs : compStart (subdivideNetwork N₂.1 (e.freeEdgeChoiceEquiv ch)) (E x) =
        compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)
          ((compIndexEquiv N₁ ch).symm (compStart (subdivideNetwork N₁.1 ch) x)) := by
      refine Subtype.ext ((E.map_compStart_and_depth x).1.trans ?_)
      have h1 := compIndexEquiv_subdivideIso e ch
        ((compIndexEquiv N₁ ch).symm (compStart (subdivideNetwork N₁.1 ch) x))
      have h2 := congrArg (fun s ↦ E s.1)
        ((compIndexEquiv N₁ ch).apply_symm_apply (compStart (subdivideNetwork N₁.1 ch) x))
      exact h2.symm.trans h1.symm
    simp [vertexKey_apply, hs, (E.map_compStart_and_depth x).2]
  have hread : ∀ x, IsReadVertex N₁ ch x ↔
      IsReadVertex N₂ (e.freeEdgeChoiceEquiv ch) (E x) := by
    rintro (v | ⟨u, _ | _⟩) <;> dsimp only [E]
    · rw [NetworkIso.subdivideIso_inl, isReadVertex_inl, isReadVertex_inl,
        e.isRetNode_iff, e.isTreeNode_iff]
    · rw [NetworkIso.subdivideIso_inr]; simp [not_isReadVertex_inr_false]
    · rw [NetworkIso.subdivideIso_inr]; simp [isReadVertex_inr_true]
  let rEquiv : ReadVertex N₁ ch ≃ ReadVertex N₂ (e.freeEdgeChoiceEquiv ch) :=
    E.toIso.toEquiv.subtypeEquiv hread
  have hpos : ∀ r : ReadVertex N₁ ch,
      readPosEquiv N₂ (e.freeEdgeChoiceEquiv ch) (rEquiv r) = readPosEquiv N₁ ch r := by
    let g : Fin (2 * n + 1) ≃ Fin (2 * n + 1) :=
      (readPosEquiv N₁ ch).symm.trans (rEquiv.trans (readPosEquiv N₂ (e.freeEdgeChoiceEquiv ch)))
    have hg_mono : StrictMono g := fun a b hab ↦ by
      change readPosEquiv N₂ _ _ < readPosEquiv N₂ _ _
      rw [readPosEquiv_lt_iff]; change vertexKey N₂ _ (E _) < vertexKey N₂ _ (E _)
      rw [hkey, hkey, ← readPosEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab
    have hgs_mono : StrictMono g.symm := fun a b hab ↦
      not_le.mp fun hle ↦ not_le_of_gt hab (by simpa using hg_mono.monotone hle)
    intro r; let p := readPosEquiv N₁ ch r
    have h1 := strictMono_fin_ge hg_mono p.val p.isLt
    have h2 : (g p).val ≤ (g.symm (g p)).val := strictMono_fin_ge hgs_mono (g p).val (g p).isLt
    rw [g.symm_apply_apply] at h2
    simpa [g, p] using Fin.ext (le_antisymm h2 h1)
  have hp_set : ∀ c : Fin n,
      (readParents N₂ (e.freeEdgeChoiceEquiv ch) c).image
          (readPosEquiv N₂ (e.freeEdgeChoiceEquiv ch)) =
        (readParents N₁ ch c).image (readPosEquiv N₁ ch) := fun c ↦ by
    ext p; simp only [mem_image, mem_readParents]
    refine ⟨fun ⟨r₂, hr₂, hp₂⟩ ↦ ⟨rEquiv.symm r₂, ?_, ?_⟩,
      fun ⟨r₁, hr₁, hp₁⟩ ↦ ⟨rEquiv r₁, ?_, (hpos r₁).trans hp₁⟩⟩
    · apply (E.map_adj_iff _ _).mp
      have h1 : E (rEquiv.symm r₂).1 = r₂.1 := E.toIso.toEquiv.apply_symm_apply r₂.1
      rw [h1, ← compIndexEquiv_subdivideIso e ch c.succ]; exact hr₂
    · have h1 := hpos (rEquiv.symm r₂); rw [rEquiv.apply_symm_apply] at h1
      exact h1.symm.trans hp₂
    · have h1 := (E.map_adj_iff _ _).mpr hr₁
      rwa [← compIndexEquiv_subdivideIso e ch c.succ] at h1
  have hbcol : encodeBottomCol N₂ (e.freeEdgeChoiceEquiv ch) = encodeBottomCol N₁ ch := by
    obtain ⟨hρ₁, hc₁⟩ := compIndexEquiv_encodeBottomCol N₁ ch
    obtain ⟨hρ₂, hc₂⟩ := compIndexEquiv_encodeBottomCol N₂ (e.freeEdgeChoiceEquiv ch)
    have hρ_eq : Classical.choose (existsUnique_isRetNode N₂.1 N₂.2.2).exists =
        e (Classical.choose (existsUnique_isRetNode N₁.1 N₁.2.2).exists) :=
      (existsUnique_isRetNode N₂.1 N₂.2.2).unique hρ₂ ((e.isRetNode_iff _).mpr hρ₁)
    have hcomp_eq : (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)
        (encodeBottomCol N₂ (e.freeEdgeChoiceEquiv ch)).succ).1 =
        (compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch) (encodeBottomCol N₁ ch).succ).1 := by
      rw [hc₂, hρ_eq, compIndexEquiv_subdivideIso e ch (encodeBottomCol N₁ ch).succ, hc₁,
        NetworkIso.subdivideIso_inl]
    exact Fin.succ_inj.mp
      ((compIndexEquiv N₂ (e.freeEdgeChoiceEquiv ch)).injective (Subtype.ext hcomp_eq))
  refine TridentShapeTableau.ext (funext fun c ↦ ?_) (funext fun c ↦ ?_) hbcol ?_
  · simp only [encodeTableau_top]
    rw [← hpos ⟨(compIndexEquiv N₁ ch c.succ).1,
      isReadVertex_of_isRetNode (isRetNode_compIndexEquiv_succ N₁ ch c)⟩]
    exact congrArg (readPosEquiv N₂ _) (Subtype.ext (compIndexEquiv_subdivideIso e ch c.succ))
  · rw [encodeTableau_middle, encodeTableau_middle]; simp_rw [hp_set c]
  · rw [encodeTableau_bottom, encodeTableau_bottom]; simp_rw [hbcol, hp_set (encodeBottomCol N₁ ch)]

/-- Encoding map on `(N, ch)` classes into `TridentShapeTableau n × Perm (Fin (n + 1))`. -/
noncomputable def encodeChoiceClass {n : ℕ} :
    OneRetTreeChildChoiceClass (n + 1) → TridentShapeTableau n × Equiv.Perm (Fin (n + 1)) :=
  OneRetTreeChildChoiceClass.lift (fun p ↦ (encodeTableau p.1 p.2, encodeLeafPerm p.1 p.2))
    fun p₁ _ ⟨e, he⟩ ↦ Prod.ext
      (he ▸ (encodeTableau_freeEdgeChoiceEquiv e p₁.2).symm)
      (he ▸ (encodeLeafPerm_freeEdgeChoiceEquiv e p₁.2).symm)
/-- `encodeChoiceClass` evaluated on a representative `mk ⟨N, ch⟩`. -/
@[simp] theorem encodeChoiceClass_mk {n : ℕ}
    (N : OneRetTreeChild (Fin (2 * (n + 1) + 2)) (n + 1)) (ch : FreeEdgeChoice N.1) :
    encodeChoiceClass (OneRetTreeChildChoiceClass.mk ⟨N, ch⟩) =
      (encodeTableau N ch, encodeLeafPerm N ch) := by
  rw [encodeChoiceClass, OneRetTreeChildChoiceClass.lift_mk]

end WordReadingAndTableau

end Papers.arxiv_2609_28892
