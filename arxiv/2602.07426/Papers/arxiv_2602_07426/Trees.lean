module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Rooted $r$-Furcating Trees, Topologies, and Internal Node Counts

This module formalizes the tree and topology foundations from Sections 2 and 3 of Emily H.
Dickey and Noah A. Rosenberg, *"Maximally probable tree topologies with $r$-furcation"*
(`arXiv:2602.07426`), in Lean with standard axioms.

## Main declarations

- `PlanarLabeledTree`, `PlanarTree`, `SameTopology`, `sameTopologySetoid`, `UnlabeledTopology`,
  `LabeledTopology`, `LabeledTopology.shape`.
- `UnlabeledTopology.leaf`, `UnlabeledTopology.node`, `UnlabeledTopology.node_perm`,
  `UnlabeledTopology.node_eq_node_iff`, `UnlabeledTopology.leaf_ne_node`, `UnlabeledTopology.ind`,
  `UnlabeledTopology.recOn`, `UnlabeledTopology.ofChildList`, `UnlabeledTopology.ofChildList_perm`.
- `leafCount`, `internalCount`, `leafCount_eq_internalCount_mul_add_one`, `fullySymmetricTree`,
  `leafCount_fullySymmetricTree`, `IsBroomstick`, `UnlabeledTopology.exists_labeledTopology`.
- `internalAddrs`, `card_internalAddrs`, `subtreeAt`, `descendantLeafCount`,
  `internalLeafCounts`, `sumLogSubOne`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 2 (`\label{app:def}`): `PlanarLabeledTree`, `PlanarTree`, `SameTopology`,
    `UnlabeledTopology`, `LabeledTopology`, `LabeledTopology.shape`,
    `UnlabeledTopology.ofChildList`, `leafCount`, `internalCount`, `IsBroomstick`.
  - Section 3 (`\label{app:previous_results}`): `leafCount_eq_internalCount_mul_add_one`,
    `internalAddrs`, `descendantLeafCount`, `internalLeafCounts`, `sumLogSubOne`.

-/

@[expose] public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Planar Labeled Trees and Same-Topology Equivalence -/

/-- A rooted planar $r$-furcating tree whose leaves carry labels in `α`. -/
inductive PlanarLabeledTree (r : ℕ) (α : Type*) : Type _ where
  | leaf (a : α) : PlanarLabeledTree r α
  | node (children : Fin r → PlanarLabeledTree r α) : PlanarLabeledTree r α

/-- A rooted planar $r$-furcating tree with unlabeled (`Unit`) leaves. -/
abbrev PlanarTree (r : ℕ) : Type := PlanarLabeledTree r Unit

namespace PlanarLabeledTree
variable {r : ℕ} {α β : Type*}

instance instInhabited [Inhabited α] : Inhabited (PlanarLabeledTree r α) := ⟨.leaf default⟩
instance instNonempty [Nonempty α] : Nonempty (PlanarLabeledTree r α) :=
  Nonempty.map .leaf ‹Nonempty α›

/-- Decidable equality on planar labeled $r$-furcating trees when leaf labels have decidable
equality. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (PlanarLabeledTree r α)
  | .leaf a, .leaf b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .leaf _, .node _ => isFalse fun h ↦ by cases h
  | .node _, .leaf _ => isFalse fun h ↦ by cases h
  | .node cs₁, .node cs₂ =>
    let _ : ∀ i : Fin r, Decidable (cs₁ i = cs₂ i) := fun i ↦ instDecidableEq (cs₁ i) (cs₂ i)
    decidable_of_iff (∀ i : Fin r, cs₁ i = cs₂ i)
      ⟨fun h ↦ congrArg PlanarLabeledTree.node (funext h), fun h i ↦ by cases h; rfl⟩

/-- Map a function over the leaf labels of a planar labeled $r$-furcating tree. -/
def map (f : α → β) : PlanarLabeledTree r α → PlanarLabeledTree r β
  | .leaf a => .leaf (f a)
  | .node cs => .node (fun i ↦ (cs i).map f)

@[simp, grind =] theorem map_leaf (f : α → β) (a : α) :
    (.leaf a : PlanarLabeledTree r α).map f = .leaf (f a) := rfl
@[simp, grind =] theorem map_node (f : α → β) (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).map f = .node (fun i ↦ (cs i).map f) := rfl
@[simp] theorem map_id (t : PlanarLabeledTree r α) : t.map id = t := by
  induction t with | leaf _ => rfl | node _ ih => simp [ih]
theorem map_map {γ : Type*} (g : β → γ) (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).map g = t.map (g ∘ f) := by
  induction t with | leaf _ => rfl | node _ ih => simp [ih]

/-- Forget the leaf labels of a planar labeled tree to obtain a planar unlabeled tree. -/
def shape (t : PlanarLabeledTree r α) : PlanarTree r := t.map (fun _ ↦ ())

@[simp, grind =] theorem shape_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).shape = .leaf () := rfl
@[simp, grind =] theorem shape_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).shape = .node (fun i ↦ (cs i).shape) := rfl
@[simp] theorem shape_map (f : α → β) (t : PlanarLabeledTree r α) : (t.map f).shape = t.shape := by
  induction t with | leaf _ => rfl | node _ ih => simp [shape_node, ih]

/-- Left-to-right list of leaf labels of a planar labeled tree. -/
def leafList : PlanarLabeledTree r α → List α
  | .leaf a => [a]
  | .node cs => (List.ofFn fun i ↦ (cs i).leafList).flatten

@[simp, grind =] theorem leafList_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).leafList = [a] := rfl
@[simp, grind =] theorem leafList_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).leafList =
      (List.ofFn fun i ↦ (cs i).leafList).flatten := rfl
theorem leafList_map (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).leafList = t.leafList.map f := by
  induction t with
  | leaf _ => rfl
  | node _ ih =>
    simp only [map_node, leafList_node, List.map_flatten, List.map_ofFn]
    exact congrArg (List.flatten ∘ List.ofFn) (funext ih)

/-- Predicate stating that all leaves of a planar labeled tree carry pairwise distinct labels. -/
abbrev LeafNodup (t : PlanarLabeledTree r α) : Prop := t.leafList.Nodup
theorem leafNodup_def (t : PlanarLabeledTree r α) : t.LeafNodup ↔ t.leafList.Nodup := Iff.rfl
theorem leafNodup_leaf (a : α) : (.leaf a : PlanarLabeledTree r α).LeafNodup :=
  List.nodup_singleton a
theorem leafNodup_map {f : α → β} (hf : Function.Injective f) {t : PlanarLabeledTree r α}
    (ht : t.LeafNodup) : (t.map f).LeafNodup := by rw [LeafNodup, leafList_map]; exact ht.map hf
end PlanarLabeledTree

/-- Equivalence relation identifying two planar labeled $r$-furcating trees up to arbitrary
permutations of the $r$ child subtrees at every internal node. -/
inductive SameTopology {r : ℕ} {α : Type*} :
    PlanarLabeledTree r α → PlanarLabeledTree r α → Prop where
  | leaf (a : α) : SameTopology (.leaf a) (.leaf a)
  | node {cs₁ cs₂ : Fin r → PlanarLabeledTree r α} (σ : Equiv.Perm (Fin r))
      (h : ∀ i, SameTopology (cs₁ i) (cs₂ (σ i))) :
      SameTopology (.node cs₁) (.node cs₂)

namespace SameTopology
variable {r : ℕ} {α β : Type*}

/-- `SameTopology` is reflexive. -/
theorem refl (t : PlanarLabeledTree r α) : SameTopology t t := by
  induction t with | leaf a => exact .leaf a | node _ ih => exact .node (Equiv.refl _) ih

/-- `SameTopology` is symmetric. -/
theorem symm {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) : SameTopology t₂ t₁ := by
  induction h with
  | leaf a => exact .leaf a
  | @node _ _ σ _ ih =>
    refine .node σ.symm (fun j ↦ ?_); have h' := ih (σ.symm j); rwa [σ.apply_symm_apply] at h'

/-- `SameTopology` is transitive. -/
theorem trans {t₁ t₂ t₃ : PlanarLabeledTree r α} (h₁ : SameTopology t₁ t₂)
    (h₂ : SameTopology t₂ t₃) : SameTopology t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | leaf a => cases h₂; exact .leaf a
  | node σ₁ _ ih =>
    cases h₂ with | node σ₂ h₂ => exact .node (σ₁.trans σ₂) (fun i ↦ ih i (h₂ (σ₁ i)))

@[simp] theorem leaf_left_iff {a : α} {t : PlanarLabeledTree r α} :
    SameTopology (.leaf a) t ↔ t = .leaf a := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .leaf a⟩
@[simp] theorem leaf_right_iff {t : PlanarLabeledTree r α} {a : α} :
    SameTopology t (.leaf a) ↔ t = .leaf a := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .leaf a⟩
theorem node_iff {cs₁ cs₂ : Fin r → PlanarLabeledTree r α} :
    SameTopology (.node cs₁) (.node cs₂) ↔
      ∃ σ : Equiv.Perm (Fin r), ∀ i, SameTopology (cs₁ i) (cs₂ (σ i)) :=
  ⟨fun h ↦ by cases h with | node σ h => exact ⟨σ, h⟩, fun ⟨σ, h⟩ ↦ .node σ h⟩
theorem node_perm (cs : Fin r → PlanarLabeledTree r α) (σ : Equiv.Perm (Fin r)) :
    SameTopology (.node cs) (.node (cs ∘ σ)) :=
  (SameTopology.node σ (fun i ↦ refl (cs (σ i)))).symm
theorem map (f : α → β) {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    SameTopology (t₁.map f) (t₂.map f) := by
  induction h with | leaf a => exact .leaf (f a) | node σ _ ih => exact .node σ ih
theorem shape {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    SameTopology t₁.shape t₂.shape := h.map (fun _ ↦ ())

private theorem list_perm_flatten {γ : Type*} {l₁ l₂ : List (List γ)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left x
  | swap _ _ l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right l.flatten
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_perm_ofFn_perm {γ : Type*} {n : ℕ} (f : Fin n → γ) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (fun i ↦ f (σ i))).Perm (List.ofFn f) := by
  classical
  refine List.perm_iff_count.mpr fun a ↦ ?_; simp only [List.count_ofFn, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦
        ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.symm_apply_apply i)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.apply_symm_apply j) }

private theorem list_perm_flatten_ofFn {γ : Type*} {n : ℕ} {f g : Fin n → List γ}
    (h : ∀ i, (f i).Perm (g i)) : (List.ofFn f).flatten.Perm (List.ofFn g).flatten := by
  induction n with
  | zero => simp
  | succ _ ih =>
    simp only [List.ofFn_succ, List.flatten_cons]; exact (h 0).append (ih (fun j ↦ h j.succ))

theorem leafList_perm {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.leafList.Perm t₂.leafList := by
  induction h with
  | leaf _ => exact List.Perm.refl _
  | @node _ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.leafList_node]
    exact (list_perm_flatten_ofFn ih).trans
      (list_perm_flatten (list_perm_ofFn_perm (fun j ↦ (cs₂ j).leafList) σ))
theorem leafNodup_iff {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.LeafNodup ↔ t₂.LeafNodup := h.leafList_perm.nodup_iff
end SameTopology

/-- Setoid of planar labeled $r$-furcating trees modulo internal child permutations. -/
instance sameTopologySetoid (r : ℕ) (α : Type*) : Setoid (PlanarLabeledTree r α) where
  r := SameTopology
  iseqv := ⟨SameTopology.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-! ### 2. Unlabeled and Labeled Topologies, Induction/Recursion, and Subtree Joins -/

/-- An unlabeled rooted $r$-furcating tree topology (tree shape), defined as a quotient of
`PlanarTree r` modulo `SameTopology`. -/
abbrev UnlabeledTopology (r : ℕ) : Type := Quotient (sameTopologySetoid r Unit)

/-- Setoid restricting `SameTopology` to planar labeled trees with pairwise distinct leaf
labels. -/
def leafNodupSetoid (r : ℕ) (α : Type*) :
    Setoid {t : PlanarLabeledTree r α // t.LeafNodup} where
  r t₁ t₂ := SameTopology t₁.1 t₂.1
  iseqv := ⟨fun t ↦ SameTopology.refl t.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- A rooted $r$-furcating leaf-labeled tree topology with pairwise distinct leaf labels in
`α`. -/
abbrev LabeledTopology (r : ℕ) (α : Type*) : Type _ := Quotient (leafNodupSetoid r α)

namespace UnlabeledTopology
variable {r : ℕ}

/-- The single-leaf unlabeled $r$-furcating tree topology. -/
def leaf : UnlabeledTopology r := Quotient.mk (sameTopologySetoid r Unit) (.leaf ())
instance instInhabited : Inhabited (UnlabeledTopology r) := ⟨leaf⟩

private theorem finChoice_mk {n : ℕ} (ts : Fin n → PlanarTree r) :
    Quotient.finChoice (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i)) = ⟦ts⟧ :=
  Quotient.finChoice_eq ts

/-- Join $r$ unlabeled subtrees beneath a shared root to form an unlabeled $r$-furcating
topology. -/
def node (cs : Fin r → UnlabeledTopology r) : UnlabeledTopology r :=
  Quotient.lift
    (fun ts : Fin r → PlanarTree r ↦ Quotient.mk (sameTopologySetoid r Unit) (.node ts))
    (fun _ _ h ↦ Quotient.sound (.node (Equiv.refl _) h)) (Quotient.finChoice cs)

theorem node_mk (ts : Fin r → PlanarTree r) :
    node (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i)) =
      Quotient.mk (sameTopologySetoid r Unit) (.node ts) := by
  dsimp only [node]; rw [finChoice_mk, Quotient.lift_mk]

private theorem ind_aux {motive : UnlabeledTopology r → Prop} (hleaf : motive leaf)
    (hnode : ∀ cs : Fin r → UnlabeledTopology r, (∀ i, motive (cs i)) → motive (node cs))
    (t : PlanarTree r) : motive (Quotient.mk (sameTopologySetoid r Unit) t) := by
  induction t with
  | leaf u => cases u; exact hleaf
  | node ts ih => rw [← node_mk ts]; exact hnode _ ih

/-- Induction principle for `UnlabeledTopology r` into `Prop`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : UnlabeledTopology r → Prop} (leaf : motive UnlabeledTopology.leaf)
    (node : ∀ cs : Fin r → UnlabeledTopology r, (∀ i, motive (cs i)) →
      motive (UnlabeledTopology.node cs))
    (U : UnlabeledTopology r) : motive U := Quotient.inductionOn U (ind_aux leaf node)

theorem exists_rep_fn (cs : Fin r → UnlabeledTopology r) :
    ∃ ts : Fin r → PlanarTree r,
      ∀ i, cs i = Quotient.mk (sameTopologySetoid r Unit) (ts i) := by
  choose ts hts using fun i ↦ Quotient.exists_rep (cs i); exact ⟨ts, fun i ↦ (hts i).symm⟩

/-- Permuting the $r$ children of `UnlabeledTopology.node` yields the same unlabeled topology. -/
theorem node_perm (cs : Fin r → UnlabeledTopology r) (σ : Equiv.Perm (Fin r)) :
    node (cs ∘ σ) = node cs := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs]
  change node (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts (σ i))) =
    node (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i))
  rw [node_mk, node_mk]; exact Quotient.sound (SameTopology.node_perm ts σ).symm

/-- Two `node` topologies are equal if and only if their children match up to a permutation in
`Equiv.Perm (Fin r)`. -/
theorem node_eq_node_iff {cs₁ cs₂ : Fin r → UnlabeledTopology r} :
    node cs₁ = node cs₂ ↔ ∃ σ : Equiv.Perm (Fin r), ∀ i, cs₁ i = cs₂ (σ i) := by
  constructor
  · intro heq
    obtain ⟨ts₁, hts₁⟩ := exists_rep_fn cs₁; obtain ⟨ts₂, hts₂⟩ := exists_rep_fn cs₂
    have h₁ : cs₁ = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts₁ i) := funext hts₁
    have h₂ : cs₂ = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts₂ i) := funext hts₂
    rw [h₁, h₂, node_mk, node_mk] at heq
    obtain ⟨σ, hσ⟩ := SameTopology.node_iff.mp (Quotient.exact heq)
    exact ⟨σ, fun i ↦ by rw [hts₁ i, hts₂ (σ i)]; exact Quotient.sound (hσ i)⟩
  · rintro ⟨σ, hσ⟩; have hcs : cs₁ = cs₂ ∘ σ := funext hσ; rw [hcs, node_perm]

/-- A single leaf is never equal to an internal node topology. -/
@[simp] theorem leaf_ne_node (cs : Fin r → UnlabeledTopology r) : leaf ≠ node cs := by
  intro h; obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk] at h; cases Quotient.exact h

@[simp] theorem node_ne_leaf (cs : Fin r → UnlabeledTopology r) : node cs ≠ leaf :=
  (leaf_ne_node cs).symm

/-- Recursion principle for `UnlabeledTopology r` into `Sort*`, requiring permutation invariance
of the `node` step. -/
@[elab_as_elim]
noncomputable def recOn {motive : UnlabeledTopology r → Sort*} (U : UnlabeledTopology r)
    (leaf : motive UnlabeledTopology.leaf)
    (node : ∀ (cs : Fin r → UnlabeledTopology r), (∀ i, motive (cs i)) →
      motive (UnlabeledTopology.node cs))
    (node_perm : ∀ (cs : Fin r → UnlabeledTopology r) (ih : ∀ i, motive (cs i))
      (σ : Equiv.Perm (Fin r)), HEq (node (cs ∘ σ) (fun i ↦ ih (σ i))) (node cs ih)) :
    motive U :=
  let planarRec : ∀ t : PlanarTree r, motive (Quotient.mk (sameTopologySetoid r Unit) t) :=
    PlanarLabeledTree.rec
      (motive := fun t ↦ motive (Quotient.mk (sameTopologySetoid r Unit) t))
      (fun u ↦ match u with | () => leaf)
      (fun ts ih ↦ Eq.recOn (motive := fun x _ ↦ motive x) (node_mk ts) (node _ ih))
  have hnode_heq : ∀ {cs₁ cs₂ : Fin r → UnlabeledTopology r}
      {f₁ : ∀ i, motive (cs₁ i)} {f₂ : ∀ i, motive (cs₂ i)},
      cs₁ = cs₂ → (∀ i, HEq (f₁ i) (f₂ i)) → HEq (node cs₁ f₁) (node cs₂ f₂) := by
    intro cs₁ cs₂ f₁ f₂ hcs hf; subst hcs
    have : f₁ = f₂ := funext fun i ↦ eq_of_heq (hf i); subst this; exact HEq.rfl
  Quotient.hrecOn U planarRec fun {t₁ t₂} h ↦ by
    induction h with
    | leaf u => cases u; exact HEq.rfl
    | @node ts₁ ts₂ σ hcs ih =>
      refine (eqRec_heq _ _).trans (HEq.trans ?_ (eqRec_heq _ _).symm)
      have hfn : (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts₁ i)) =
          (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts₂ (σ i))) :=
        funext fun i ↦ Quotient.sound (hcs i)
      exact (hnode_heq hfn ih).trans (node_perm _ (fun i ↦ planarRec (ts₂ i)) σ)

@[simp] theorem recOn_leaf {motive : UnlabeledTopology r → Sort*} (hleaf : motive leaf)
    (hnode : ∀ (cs : Fin r → UnlabeledTopology r), (∀ i, motive (cs i)) → motive (node cs))
    (hperm : ∀ (cs : Fin r → UnlabeledTopology r) (ih : ∀ i, motive (cs i))
      (σ : Equiv.Perm (Fin r)), HEq (hnode (cs ∘ σ) (fun i ↦ ih (σ i))) (hnode cs ih)) :
    recOn leaf hleaf hnode hperm = hleaf := rfl

@[simp] theorem recOn_node {motive : UnlabeledTopology r → Sort*}
    (cs : Fin r → UnlabeledTopology r) (hleaf : motive leaf)
    (hnode : ∀ (cs : Fin r → UnlabeledTopology r), (∀ i, motive (cs i)) → motive (node cs))
    (hperm : ∀ (cs : Fin r → UnlabeledTopology r) (ih : ∀ i, motive (cs i))
      (σ : Equiv.Perm (Fin r)), HEq (hnode (cs ∘ σ) (fun i ↦ ih (σ i))) (hnode cs ih)) :
    recOn (node cs) hleaf hnode hperm = hnode cs (fun i ↦ recOn (cs i) hleaf hnode hperm) := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  subst hcs; apply eq_of_heq
  have h1 : node (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i)) =
      Quotient.mk (sameTopologySetoid r Unit) (.node ts) := node_mk ts
  have h2 : HEq
      (@recOn r motive (node (fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i)))
        hleaf hnode hperm)
      (@recOn r motive (Quotient.mk (sameTopologySetoid r Unit) (.node ts))
        hleaf hnode hperm) := by rw [h1]
  exact h2.trans (eqRec_heq (node_mk ts) _)

/-- Join a list `cs` of $r$ unlabeled subtrees beneath a shared root, modeling $T_1 \oplus \dots
\oplus T_r$ and $(s-1)T_1 \oplus T_2 \oplus (r-s)T_3$. -/
def ofChildList (cs : List (UnlabeledTopology r)) (h : cs.length = r) : UnlabeledTopology r :=
  node (fun i : Fin r ↦ cs[i.1]'(by omega))

theorem ofChildList_def (cs : List (UnlabeledTopology r)) (h : cs.length = r) :
    ofChildList cs h = node (fun i : Fin r ↦ cs[i.1]'(by omega)) := rfl

theorem ofChildList_eq_node (cs : Fin r → UnlabeledTopology r) :
    ofChildList (List.ofFn cs) List.length_ofFn = node cs := by simp [ofChildList]
theorem node_eq_ofChildList (cs : Fin r → UnlabeledTopology r) :
    node cs = ofChildList (List.ofFn cs) List.length_ofFn := (ofChildList_eq_node cs).symm

private theorem exists_perm_of_list_perm {γ : Type*} {l₁ l₂ : List γ} (hp : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(σ i).1] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    let e : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr σ).trans (finSuccEquiv l₂.length).symm)
    exact ⟨e, fun i ↦ by cases i using Fin.cases with | zero => simp [e] | succ j => simp [e, hσ j]⟩
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with
      | zero => simp
      | succ m =>
        have h0 : (m.succ.succ : Fin (l.length + 2)) ≠ 0 := Fin.succ_ne_zero _
        have h1 : (m.succ.succ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁; obtain ⟨σ₂, hσ₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ _)⟩

/-- Reordering the list of $r$ child subtrees in `ofChildList` preserves the unlabeled
topology. -/
theorem ofChildList_perm {cs₁ cs₂ : List (UnlabeledTopology r)}
    (hp : cs₁.Perm cs₂) (h₁ : cs₁.length = r) (h₂ : cs₂.length = r) :
    ofChildList cs₁ h₁ = ofChildList cs₂ h₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_list_perm hp
  let σ' : Equiv.Perm (Fin r) := (finCongr h₁.symm).trans (σ.trans (finCongr h₂))
  have hfn : (fun i : Fin r ↦ cs₁[i.1]'(by omega)) =
      (fun j : Fin r ↦ cs₂[j.1]'(by omega)) ∘ σ' := by ext i; exact hσ (finCongr h₁.symm i)
  rw [ofChildList, ofChildList, hfn, node_perm]
end UnlabeledTopology

namespace LabeledTopology
variable {r : ℕ} {α : Type*}

/-- Construct a `LabeledTopology` from a duplicate-free planar labeled tree. -/
def mk (t : PlanarLabeledTree r α) (ht : t.LeafNodup) : LabeledTopology r α :=
  Quotient.mk (leafNodupSetoid r α) ⟨t, ht⟩

/-- Project a leaf-labeled topology to its underlying unlabeled topology (tree shape). -/
def shape : LabeledTopology r α → UnlabeledTopology r :=
  Quotient.lift (fun t ↦ Quotient.mk (sameTopologySetoid r Unit) t.1.shape)
    (fun _ _ h ↦ Quotient.sound h.shape)

@[simp] theorem shape_mk (t : PlanarLabeledTree r α) (ht : t.LeafNodup) :
    (mk t ht).shape = Quotient.mk (sameTopologySetoid r Unit) t.shape := rfl

/-- Single-leaf labeled topology carrying label `a : α`. -/
def leaf (a : α) : LabeledTopology r α := mk (.leaf a) (PlanarLabeledTree.leafNodup_leaf a)
@[simp] theorem shape_leaf (a : α) :
    (leaf a : LabeledTopology r α).shape = UnlabeledTopology.leaf := rfl

/-- Multiset of leaf labels occurring in a `LabeledTopology`. -/
def leafMultiset : LabeledTopology r α → Multiset α :=
  Quotient.lift (fun t ↦ (t.1.leafList : Multiset α)) (fun _ _ h ↦ Quotient.sound h.leafList_perm)

@[simp] theorem leafMultiset_mk (t : PlanarLabeledTree r α) (ht : t.LeafNodup) :
    (mk t ht).leafMultiset = (t.leafList : Multiset α) := rfl
@[simp] theorem leafMultiset_leaf (a : α) :
    (leaf a : LabeledTopology r α).leafMultiset = {a} := rfl

/-- Join $r$ leaf-disjoint labeled subtrees beneath a shared root. -/
noncomputable def node (cs : Fin r → LabeledTopology r α)
    (hdisj : Pairwise fun i j ↦ Disjoint (cs i).leafMultiset (cs j).leafMultiset) :
    LabeledTopology r α :=
  let rep := fun i ↦ Quotient.out (cs i)
  have hflat : ∀ {n : ℕ} {f : Fin n → List α}, (∀ i, (f i).Nodup) →
      (Pairwise fun i j ↦ Disjoint (f i : Multiset α) (f j : Multiset α)) →
      (List.ofFn f).flatten.Nodup := by
    intro n; induction n with
    | zero => intro _ _ _; simp
    | succ _ ih =>
      intro f hnodup hdisj'
      simp only [List.ofFn_succ, List.flatten_cons, List.nodup_append]
      refine ⟨hnodup 0,
        ih (fun j ↦ hnodup j.succ) (fun i j hij ↦ hdisj' (Fin.succ_injective _ |>.ne hij)),
        fun a ha0 b hasucc hab ↦ ?_⟩
      subst hab; rw [List.mem_flatten] at hasucc; rcases hasucc with ⟨l, hl, hal⟩
      rw [List.mem_ofFn] at hl; rcases hl with ⟨j, rfl⟩
      exact Multiset.disjoint_left.mp (hdisj' (Fin.succ_ne_zero j).symm)
        (Multiset.mem_coe.mpr ha0) (Multiset.mem_coe.mpr hal)
  mk (.node (fun i ↦ (rep i).1))
    (hflat (fun i ↦ (rep i).2) fun i j hij ↦ by
      dsimp only
      have hi : ((rep i).1.leafList : Multiset α) = (cs i).leafMultiset := by
        rw [← leafMultiset_mk (rep i).1 (rep i).2]
        exact congrArg leafMultiset (Quotient.out_eq (cs i))
      have hj : ((rep j).1.leafList : Multiset α) = (cs j).leafMultiset := by
        rw [← leafMultiset_mk (rep j).1 (rep j).2]
        exact congrArg leafMultiset (Quotient.out_eq (cs j))
      rw [hi, hj]; exact hdisj hij)

@[simp] theorem shape_node (cs : Fin r → LabeledTopology r α)
    (hdisj : Pairwise fun i j ↦ Disjoint (cs i).leafMultiset (cs j).leafMultiset) :
    (node cs hdisj).shape = UnlabeledTopology.node (fun i ↦ (cs i).shape) := by
  dsimp only [node]; erw [shape_mk]; rw [PlanarLabeledTree.shape_node, ← UnlabeledTopology.node_mk]
  exact congrArg UnlabeledTopology.node (funext fun i ↦ congrArg shape (Quotient.out_eq (cs i)))
end LabeledTopology

/-! ### 3. Leaf Counts, Internal Node Counts, Symmetric Trees, and Broomsticks -/

namespace PlanarLabeledTree
variable {r : ℕ} {α β : Type*}

/-- Number of leaves $|T|$ of a planar labeled $r$-furcating tree. -/
def leafCount : PlanarLabeledTree r α → ℕ
  | .leaf _ => 1
  | .node cs => ∑ i, (cs i).leafCount

@[simp, grind =] theorem leafCount_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).leafCount = 1 := rfl
@[simp, grind =] theorem leafCount_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).leafCount = ∑ i, (cs i).leafCount := rfl
@[simp] theorem leafCount_map (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).leafCount = t.leafCount := by
  induction t with | leaf _ => rfl | node _ ih => simp [ih]
@[simp] theorem leafCount_shape (t : PlanarLabeledTree r α) : t.shape.leafCount = t.leafCount :=
  leafCount_map _ t
theorem leafCount_pos (hr : 1 ≤ r) (t : PlanarLabeledTree r α) : 0 < t.leafCount := by
  induction t with
  | leaf _ => simp
  | node cs ih =>
    have : NeZero r := ⟨by omega⟩; exact Finset.sum_pos (fun i _ ↦ ih i) ⟨0, Finset.mem_univ _⟩

/-- Number of internal nodes $w(T)$ of a planar labeled $r$-furcating tree. -/
def internalCount : PlanarLabeledTree r α → ℕ
  | .leaf _ => 0
  | .node cs => (∑ i, (cs i).internalCount) + 1

@[simp, grind =] theorem internalCount_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).internalCount = 0 := rfl
@[simp, grind =] theorem internalCount_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).internalCount = (∑ i, (cs i).internalCount) + 1 := rfl
@[simp] theorem internalCount_map (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).internalCount = t.internalCount := by
  induction t with | leaf _ => rfl | node _ ih => simp [ih]
@[simp] theorem internalCount_shape (t : PlanarLabeledTree r α) :
    t.shape.internalCount = t.internalCount := internalCount_map _ t

/-- Every $r$-furcating tree with $r \ge 1$ satisfies $|T| = w(T)(r - 1) + 1$. -/
theorem leafCount_eq_internalCount_mul_add_one (hr : 1 ≤ r) (t : PlanarLabeledTree r α) :
    t.leafCount = t.internalCount * (r - 1) + 1 := by
  induction t with
  | leaf _ => simp
  | node cs ih =>
    have hr1 : r - 1 + 1 = r := by omega
    calc (PlanarLabeledTree.node cs).leafCount = ∑ i : Fin r, (cs i).leafCount := rfl
      _ = ∑ i : Fin r, ((cs i).internalCount * (r - 1) + 1) := Finset.sum_congr rfl fun i _ ↦ ih i
      _ = (∑ i : Fin r, (cs i).internalCount) * (r - 1) + r := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          mul_one]
      _ = ((∑ i : Fin r, (cs i).internalCount) + 1) * (r - 1) + 1 := by
        rw [add_mul, one_mul, add_assoc, hr1]
      _ = (PlanarLabeledTree.node cs).internalCount * (r - 1) + 1 := rfl

/-- Predicate stating that a planar labeled $r$-furcating tree is a broomstick (a single internal
node whose $r$ children are all leaves). -/
def IsBroomstick (t : PlanarLabeledTree r α) : Prop :=
  ∃ f : Fin r → α, t = .node (fun i ↦ .leaf (f i))
end PlanarLabeledTree

namespace SameTopology
variable {r : ℕ} {α : Type*}

theorem leafCount_eq {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.leafCount = t₂.leafCount := by
  induction h with
  | leaf _ => rfl
  | @node _ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.leafCount_node]
    exact (Finset.sum_congr rfl fun i _ ↦ ih i).trans (Equiv.sum_comp σ fun j ↦ (cs₂ j).leafCount)

theorem internalCount_eq {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.internalCount = t₂.internalCount := by
  induction h with
  | leaf _ => rfl
  | @node _ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.internalCount_node]
    exact congrArg (· + 1) ((Finset.sum_congr rfl fun i _ ↦ ih i).trans
      (Equiv.sum_comp σ fun j ↦ (cs₂ j).internalCount))
end SameTopology

namespace UnlabeledTopology
variable {r : ℕ}

/-- Number of leaves $|U|$ of an unlabeled $r$-furcating topology. -/
def leafCount : UnlabeledTopology r → ℕ :=
  Quotient.lift PlanarLabeledTree.leafCount (fun _ _ h ↦ h.leafCount_eq)

@[simp, grind =] theorem leafCount_mk (t : PlanarTree r) :
    UnlabeledTopology.leafCount (Quotient.mk (sameTopologySetoid r Unit) t) = t.leafCount := rfl
@[simp, grind =] theorem leafCount_leaf : (leaf : UnlabeledTopology r).leafCount = 1 := rfl
@[simp, grind =] theorem leafCount_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).leafCount = ∑ i, (cs i).leafCount := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, leafCount_mk, PlanarLabeledTree.leafCount_node]; rfl

/-- Number of internal nodes $w(U)$ of an unlabeled $r$-furcating topology. -/
def internalCount : UnlabeledTopology r → ℕ :=
  Quotient.lift PlanarLabeledTree.internalCount (fun _ _ h ↦ h.internalCount_eq)

@[simp, grind =] theorem internalCount_mk (t : PlanarTree r) :
    UnlabeledTopology.internalCount (Quotient.mk (sameTopologySetoid r Unit) t) =
      t.internalCount := rfl
@[simp, grind =] theorem internalCount_leaf : (leaf : UnlabeledTopology r).internalCount = 0 := rfl
@[simp, grind =] theorem internalCount_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).internalCount = (∑ i, (cs i).internalCount) + 1 := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, internalCount_mk, PlanarLabeledTree.internalCount_node]; rfl

theorem leafCount_pos (hr : 1 ≤ r) (U : UnlabeledTopology r) : 0 < U.leafCount :=
  Quotient.inductionOn U fun t ↦ t.leafCount_pos hr
theorem internalCount_eq_zero_iff (U : UnlabeledTopology r) : U.internalCount = 0 ↔ U = leaf := by
  induction U using UnlabeledTopology.ind with | leaf => simp | node cs _ => simp
/-- For $r \ge 1$, every unlabeled $r$-furcating topology satisfies $|U| = w(U)(r - 1) + 1$. -/
theorem leafCount_eq_internalCount_mul_add_one (hr : 1 ≤ r) (U : UnlabeledTopology r) :
    U.leafCount = U.internalCount * (r - 1) + 1 :=
  Quotient.inductionOn U fun t ↦ t.leafCount_eq_internalCount_mul_add_one hr

theorem list_map_eq_ofFn {γ δ : Type*} (f : γ → δ) (l : List γ) :
    l.map f = List.ofFn (fun i : Fin l.length ↦ f l[i.1]) := by
  induction l with | nil => rfl | cons _ _ ih => rw [List.map_cons, List.ofFn_succ, ih]; rfl

theorem list_sum_ofFn {γ : Type*} [AddCommMonoid γ] {n : ℕ} (f : Fin n → γ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ _ ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

theorem list_prod_ofFn {γ : Type*} [CommMonoid γ] {n : ℕ} (f : Fin n → γ) :
    (List.ofFn f).prod = ∏ i, f i := by
  induction n with
  | zero => simp
  | succ _ ih => rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ]

@[simp] theorem leafCount_ofChildList (cs : List (UnlabeledTopology r)) (h : cs.length = r) :
    (ofChildList cs h).leafCount = (cs.map leafCount).sum := by
  have hsum : (∑ i : Fin r, (cs[i.1]'(by omega)).leafCount) =
      ∑ j : Fin cs.length, cs[j.1].leafCount := by
    simpa using Equiv.sum_comp (finCongr h.symm) (fun j : Fin cs.length ↦ cs[j.1].leafCount)
  rw [ofChildList, leafCount_node, hsum, list_map_eq_ofFn, list_sum_ofFn]

@[simp] theorem internalCount_ofChildList (cs : List (UnlabeledTopology r)) (h : cs.length = r) :
    (ofChildList cs h).internalCount = (cs.map internalCount).sum + 1 := by
  have hsum : (∑ i : Fin r, (cs[i.1]'(by omega)).internalCount) =
      ∑ j : Fin cs.length, cs[j.1].internalCount := by
    simpa using Equiv.sum_comp (finCongr h.symm) (fun j : Fin cs.length ↦ cs[j.1].internalCount)
  rw [ofChildList, internalCount_node, hsum, list_map_eq_ofFn, list_sum_ofFn]

/-- Predicate stating that an unlabeled $r$-furcating topology is a broomstick (a single internal
node whose $r$ children are all leaves). -/
def IsBroomstick (U : UnlabeledTopology r) : Prop := U = node (fun _ ↦ leaf)
theorem isBroomstick_def (U : UnlabeledTopology r) :
    U.IsBroomstick ↔ U = node (fun _ ↦ leaf) := Iff.rfl
theorem isBroomstick_node_leaf :
    (node (fun _ ↦ leaf) : UnlabeledTopology r).IsBroomstick := rfl
end UnlabeledTopology

namespace LabeledTopology
variable {r : ℕ} {α : Type*}

/-- Number of leaves $|T|$ of a leaf-labeled $r$-furcating topology. -/
def leafCount : LabeledTopology r α → ℕ :=
  Quotient.lift (fun t ↦ t.1.leafCount) (fun _ _ h ↦ h.leafCount_eq)
@[simp] theorem leafCount_shape (L : LabeledTopology r α) : L.shape.leafCount = L.leafCount :=
  Quotient.inductionOn L fun t ↦ t.1.leafCount_shape

/-- Number of internal nodes $w(T)$ of a leaf-labeled $r$-furcating topology. -/
def internalCount : LabeledTopology r α → ℕ :=
  Quotient.lift (fun t ↦ t.1.internalCount) (fun _ _ h ↦ h.internalCount_eq)
@[simp] theorem internalCount_shape (L : LabeledTopology r α) :
    L.shape.internalCount = L.internalCount :=
  Quotient.inductionOn L fun t ↦ t.1.internalCount_shape

theorem leafCount_eq_internalCount_mul_add_one (hr : 1 ≤ r) (L : LabeledTopology r α) :
    L.leafCount = L.internalCount * (r - 1) + 1 := by
  rw [← L.leafCount_shape, ← L.internalCount_shape]
  exact L.shape.leafCount_eq_internalCount_mul_add_one hr
end LabeledTopology

/-- The fully symmetric $r$-furcating tree of height $k$ (having $r^k$ leaves). -/
def fullySymmetricTree (r : ℕ) : ℕ → UnlabeledTopology r
  | 0 => UnlabeledTopology.leaf
  | k + 1 => UnlabeledTopology.node (fun _ ↦ fullySymmetricTree r k)

@[simp, grind =] theorem fullySymmetricTree_zero (r : ℕ) :
    fullySymmetricTree r 0 = UnlabeledTopology.leaf := rfl
@[simp, grind =] theorem fullySymmetricTree_succ (r k : ℕ) :
    fullySymmetricTree r (k + 1) = UnlabeledTopology.node (fun _ ↦ fullySymmetricTree r k) := rfl
@[simp] theorem leafCount_fullySymmetricTree (r k : ℕ) :
    (fullySymmetricTree r k).leafCount = r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fullySymmetricTree_succ, UnlabeledTopology.leafCount_node]; simp [ih, pow_succ']
theorem isBroomstick_fullySymmetricTree_one (r : ℕ) : (fullySymmetricTree r 1).IsBroomstick := rfl

/-- Every unlabeled $r$-furcating topology `U` admits at least one duplicate-free leaf-labeled
realization on `Fin U.leafCount`. -/
theorem UnlabeledTopology.exists_labeledTopology {r : ℕ} (U : UnlabeledTopology r) :
    ∃ L : LabeledTopology r (Fin U.leafCount), L.shape = U := by
  induction U using UnlabeledTopology.ind with
  | leaf => exact ⟨LabeledTopology.leaf ⟨0, by simp⟩, rfl⟩
  | node cs ih =>
    choose Ls hLs using ih
    let e : (Σ i : Fin r, Fin (cs i).leafCount) ≃ Fin (UnlabeledTopology.node cs).leafCount :=
      finSigmaFinEquiv.trans (finCongr (UnlabeledTopology.leafCount_node cs).symm)
    have hmap : ∀ i, ∃ L' : LabeledTopology r (Fin (UnlabeledTopology.node cs).leafCount),
        L'.shape = cs i ∧ ∀ x ∈ L'.leafMultiset, (e.symm x).1 = i := by
      intro i; refine Quotient.inductionOn (Ls i) (fun t hshape ↦ ?_) (hLs i)
      let f : Fin (cs i).leafCount → Fin (UnlabeledTopology.node cs).leafCount := fun a ↦ e ⟨i, a⟩
      have hf : Function.Injective f := fun a b hab ↦
        eq_of_heq (Sigma.ext_iff.mp (e.injective hab)).2
      refine ⟨LabeledTopology.mk (t.1.map f) (PlanarLabeledTree.leafNodup_map hf t.2), ?_, ?_⟩
      · simp only [LabeledTopology.shape_mk, PlanarLabeledTree.shape_map]; exact hshape
      · intro x hx; rw [LabeledTopology.leafMultiset_mk, PlanarLabeledTree.leafList_map,
          Multiset.mem_coe, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp [f]
    choose Ls' hLs' using hmap
    have hdisj : Pairwise fun i j ↦ Disjoint (Ls' i).leafMultiset (Ls' j).leafMultiset :=
      fun ⦃i j⦄ hij ↦ Multiset.disjoint_left.mpr fun hxi hxj ↦
        hij (((hLs' i).2 _ hxi).symm.trans ((hLs' j).2 _ hxj))
    refine ⟨LabeledTopology.node Ls' hdisj, ?_⟩
    rw [LabeledTopology.shape_node]
    exact congrArg UnlabeledTopology.node (funext fun i ↦ (hLs' i).1)

/-! ### 4. Internal Node Addresses, Descendant Leaf Counts, and Log-Sum Objective -/

namespace PlanarLabeledTree
variable {r : ℕ} {α : Type*}

/-- Set $V^0(T)$ of internal node addresses of a planar labeled $r$-furcating tree, represented as
paths in `List (Fin r)` from the root `[]`. -/
def internalAddrs : PlanarLabeledTree r α → Finset (List (Fin r))
  | .leaf _ => ∅
  | .node cs => insert [] (Finset.univ.biUnion fun i ↦ (cs i).internalAddrs.image (i :: ·))

@[simp, grind =] theorem internalAddrs_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).internalAddrs = ∅ := rfl
@[simp, grind =] theorem internalAddrs_node (cs : Fin r → PlanarLabeledTree r α) :
    (.node cs : PlanarLabeledTree r α).internalAddrs =
      insert [] (Finset.univ.biUnion fun i ↦ (cs i).internalAddrs.image (i :: ·)) := rfl
theorem nil_mem_internalAddrs_node (cs : Fin r → PlanarLabeledTree r α) :
    [] ∈ (PlanarLabeledTree.node cs).internalAddrs := Finset.mem_insert_self _ _
theorem cons_mem_internalAddrs_node (cs : Fin r → PlanarLabeledTree r α)
    (i : Fin r) (v : List (Fin r)) :
    (i :: v) ∈ (PlanarLabeledTree.node cs).internalAddrs ↔ v ∈ (cs i).internalAddrs := by
  simp only [internalAddrs_node, Finset.mem_insert, List.cons_ne_nil, false_or,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨j, w, hw, h⟩ ↦ by injection h with hij hwv; subst hij hwv; exact hw,
    fun hv ↦ ⟨i, v, hv, rfl⟩⟩
@[simp] theorem internalAddrs_map {β : Type*} (f : α → β) (t : PlanarLabeledTree r α) :
    (t.map f).internalAddrs = t.internalAddrs := by
  induction t with | leaf _ => rfl | node _ ih => simp [internalAddrs_node, ih]

/-- The cardinality of $V^0(T)$ equals the internal node count $w(T)$. -/
@[simp] theorem card_internalAddrs (t : PlanarLabeledTree r α) :
    t.internalAddrs.card = t.internalCount := by
  induction t with
  | leaf _ => rfl
  | node cs ih =>
    rw [internalAddrs_node, internalCount_node, Finset.card_insert_of_notMem (by simp),
      Finset.card_biUnion]
    · refine congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ List.cons_injective h), ih i]
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
      rw [Finset.mem_image] at hui huj; rcases hui with ⟨v₁, _, rfl⟩; rcases huj with ⟨v₂, _, h⟩
      injection h with h'; exact hij h'.symm

/-- Subtree rooted at address `v : List (Fin r)`. -/
def subtreeAt : PlanarLabeledTree r α → List (Fin r) → PlanarLabeledTree r α
  | t, [] => t
  | .leaf a, _ :: _ => .leaf a
  | .node cs, i :: v => (cs i).subtreeAt v

@[simp, grind =] theorem subtreeAt_nil (t : PlanarLabeledTree r α) : t.subtreeAt [] = t := by
  cases t <;> rfl
@[simp, grind =] theorem subtreeAt_node_cons (cs : Fin r → PlanarLabeledTree r α)
    (i : Fin r) (v : List (Fin r)) :
    (PlanarLabeledTree.node cs).subtreeAt (i :: v) = (cs i).subtreeAt v := rfl

/-- Number of leaves $m(v)$ descended from node address `v`. -/
def descendantLeafCount (t : PlanarLabeledTree r α) (v : List (Fin r)) : ℕ :=
  (t.subtreeAt v).leafCount

@[simp, grind =] theorem descendantLeafCount_nil (t : PlanarLabeledTree r α) :
    t.descendantLeafCount [] = t.leafCount := by cases t <;> rfl
@[simp, grind =] theorem descendantLeafCount_node_cons (cs : Fin r → PlanarLabeledTree r α)
    (i : Fin r) (v : List (Fin r)) :
    (PlanarLabeledTree.node cs).descendantLeafCount (i :: v) = (cs i).descendantLeafCount v := rfl

theorem r_le_descendantLeafCount_of_mem_internalAddrs {t : PlanarLabeledTree r α}
    {v : List (Fin r)} (hv : v ∈ t.internalAddrs) : r ≤ t.descendantLeafCount v := by
  induction t generalizing v with
  | leaf _ => simp at hv
  | node cs ih =>
    cases v with
    | nil =>
      rw [descendantLeafCount_nil, leafCount_node]
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
        calc r' + 1 = ∑ _ : Fin (r' + 1), 1 := by simp
          _ ≤ ∑ i : Fin (r' + 1), (cs i).leafCount :=
            Finset.sum_le_sum fun i _ ↦ (cs i).leafCount_pos (by omega)
    | cons i v' => exact ih i ((cons_mem_internalAddrs_node cs i v').mp hv)

private theorem multiset_union_eq_add {γ : Type*} [DecidableEq γ] {m₁ m₂ : Multiset γ}
    (h : Disjoint m₁ m₂) : m₁ ∪ m₂ = m₁ + m₂ := by
  ext x; rw [Multiset.count_union, Multiset.count_add]
  by_cases hx : x ∈ m₁
  · have hx2 : x ∉ m₂ := fun h' ↦ Multiset.disjoint_left.mp h hx h'
    simp [Multiset.count_eq_zero.mpr hx2]
  · simp [Multiset.count_eq_zero.mpr hx]

private theorem biUnion_val_eq_sum {ι γ : Type*} [DecidableEq γ] (s : Finset ι)
    (f : ι → Finset γ) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (s.biUnion f).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.union_val,
      multiset_union_eq_add (Finset.disjoint_val.mpr
        ((Finset.disjoint_biUnion_right (f a) s f).2 fun b hb ↦
          hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb)))),
      Finset.sum_insert ha, ih (hdisj.subset (Finset.subset_insert a s))]

theorem multiset_map_finset_sum {ι γ δ : Type*} (s : Finset ι)
    (f : ι → Multiset γ) (g : γ → δ) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, ih, Finset.sum_insert ha]

/-- Multiset of descendant leaf counts $m(v)$ over all internal nodes $v \in V^0(T)$. -/
def internalLeafCounts (t : PlanarLabeledTree r α) : Multiset ℕ :=
  t.internalAddrs.val.map t.descendantLeafCount

@[simp, grind =] theorem internalLeafCounts_leaf (a : α) :
    (.leaf a : PlanarLabeledTree r α).internalLeafCounts = 0 := rfl

@[simp, grind =] theorem internalLeafCounts_node (cs : Fin r → PlanarLabeledTree r α) :
    (PlanarLabeledTree.node cs).internalLeafCounts =
      (PlanarLabeledTree.node cs).leafCount ::ₘ ∑ i : Fin r, (cs i).internalLeafCounts := by
  unfold internalLeafCounts
  rw [internalAddrs_node, Finset.insert_val_of_notMem (by simp), Multiset.map_cons,
    descendantLeafCount_nil]
  congr 1; rw [biUnion_val_eq_sum, multiset_map_finset_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.image_val_of_injOn (fun _ _ _ _ h ↦ List.cons_injective h), Multiset.map_map]; rfl
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
    rw [Finset.mem_image] at hui huj; rcases hui with ⟨v₁, _, rfl⟩; rcases huj with ⟨v₂, _, h⟩
    injection h with h'; exact hij h'.symm
end PlanarLabeledTree

namespace SameTopology
variable {r : ℕ} {α : Type*}

theorem internalLeafCounts_eq {t₁ t₂ : PlanarLabeledTree r α} (h : SameTopology t₁ t₂) :
    t₁.internalLeafCounts = t₂.internalLeafCounts := by
  induction h with
  | leaf _ => rfl
  | @node _ cs₂ σ _ ih =>
    simp only [PlanarLabeledTree.internalLeafCounts_node]
    rw [(SameTopology.node σ ‹_›).leafCount_eq]
    exact congrArg _ ((Finset.sum_congr rfl fun i _ ↦ ih i).trans
      (Equiv.sum_comp σ fun j ↦ (cs₂ j).internalLeafCounts))
end SameTopology

namespace UnlabeledTopology
variable {r : ℕ}

/-- Multiset of descendant leaf counts $m(v)$ over all internal nodes $v \in V^0(U)$ of an
unlabeled $r$-furcating topology. -/
def internalLeafCounts : UnlabeledTopology r → Multiset ℕ :=
  Quotient.lift PlanarLabeledTree.internalLeafCounts (fun _ _ h ↦ h.internalLeafCounts_eq)

@[simp, grind =] theorem internalLeafCounts_mk (t : PlanarTree r) :
    UnlabeledTopology.internalLeafCounts (Quotient.mk (sameTopologySetoid r Unit) t) =
      t.internalLeafCounts := rfl
@[simp, grind =] theorem internalLeafCounts_leaf :
    (leaf : UnlabeledTopology r).internalLeafCounts = 0 := rfl
@[simp, grind =] theorem internalLeafCounts_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).internalLeafCounts = (node cs).leafCount ::ₘ ∑ i, (cs i).internalLeafCounts := by
  obtain ⟨ts, hts⟩ := exists_rep_fn cs
  have hcs : cs = fun i ↦ Quotient.mk (sameTopologySetoid r Unit) (ts i) := funext hts
  rw [hcs, node_mk, internalLeafCounts_mk, PlanarLabeledTree.internalLeafCounts_node]; rfl

@[simp] theorem card_internalLeafCounts (U : UnlabeledTopology r) :
    U.internalLeafCounts.card = U.internalCount := by
  induction U using UnlabeledTopology.ind with
  | leaf => simp
  | node cs ih =>
    rw [internalLeafCounts_node, Multiset.card_cons, Multiset.card_sum, internalCount_node]
    simp [ih]

theorem mem_internalLeafCounts_ge {U : UnlabeledTopology r} {m : ℕ}
    (hm : m ∈ U.internalLeafCounts) : r ≤ m := by
  induction U using UnlabeledTopology.ind with
  | leaf => simp at hm
  | node cs ih =>
    rw [internalLeafCounts_node, Multiset.mem_cons] at hm; rcases hm with rfl | hm
    · rw [leafCount_node]
      cases r with
      | zero => exact Nat.zero_le _
      | succ r' =>
        calc r' + 1 = ∑ _ : Fin (r' + 1), 1 := by simp
          _ ≤ ∑ i : Fin (r' + 1), (cs i).leafCount :=
            Finset.sum_le_sum fun i _ ↦ (cs i).leafCount_pos (by omega)
    · rw [Multiset.mem_sum] at hm; rcases hm with ⟨i, _, hmi⟩; exact ih i hmi

theorem dvd_sub_one_of_mem_internalLeafCounts (hr : 1 ≤ r) {U : UnlabeledTopology r} {m : ℕ}
    (hm : m ∈ U.internalLeafCounts) : 1 ≤ m ∧ (r - 1) ∣ (m - 1) := by
  induction U using UnlabeledTopology.ind with
  | leaf => simp at hm
  | node cs ih =>
    rw [internalLeafCounts_node, Multiset.mem_cons] at hm; rcases hm with rfl | hm
    · have hleaf := (node cs).leafCount_eq_internalCount_mul_add_one hr
      refine ⟨by omega, ?_⟩; rw [hleaf, Nat.add_sub_cancel]; exact dvd_mul_left _ _
    · rw [Multiset.mem_sum] at hm; rcases hm with ⟨i, _, hmi⟩; exact ih i hmi

@[simp] theorem internalLeafCounts_ofChildList (cs : List (UnlabeledTopology r))
    (h : cs.length = r) :
    (ofChildList cs h).internalLeafCounts =
      (ofChildList cs h).leafCount ::ₘ (cs.map internalLeafCounts).sum := by
  have hsum : (∑ i : Fin r, (cs[i.1]'(by omega)).internalLeafCounts) =
      ∑ j : Fin cs.length, cs[j.1].internalLeafCounts := by
    simpa using Equiv.sum_comp (finCongr h.symm)
      (fun j : Fin cs.length ↦ cs[j.1].internalLeafCounts)
  rw [ofChildList, internalLeafCounts_node, hsum, list_map_eq_ofFn, list_sum_ofFn]

theorem multiset_sum_finset_sum {ι γ : Type*} [AddCommMonoid γ] (s : Finset ι)
    (f : ι → Multiset γ) : (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

theorem multiset_prod_finset_sum {ι γ : Type*} [CommMonoid γ] (s : Finset ι)
    (f : ι → Multiset γ) : (∑ i ∈ s, f i).prod = ∏ i ∈ s, (f i).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.prod_add, ih, Finset.prod_insert ha]

/-- Log-sum objective $\sum_{v \in V^0(U)} \log(m(v) - 1)$ minimized by maximally probable
unlabeled topologies. -/
noncomputable def sumLogSubOne (U : UnlabeledTopology r) : ℝ :=
  ((internalLeafCounts U).map fun m : ℕ ↦ Real.log ((m : ℝ) - 1)).sum

theorem sumLogSubOne_def (U : UnlabeledTopology r) :
    U.sumLogSubOne = ((internalLeafCounts U).map fun m : ℕ ↦ Real.log ((m : ℝ) - 1)).sum := rfl
@[simp, grind =] theorem sumLogSubOne_leaf : (leaf : UnlabeledTopology r).sumLogSubOne = 0 := by
  simp [sumLogSubOne]
@[simp, grind =] theorem sumLogSubOne_node (cs : Fin r → UnlabeledTopology r) :
    (node cs).sumLogSubOne =
      Real.log (((node cs).leafCount : ℝ) - 1) + ∑ i, (cs i).sumLogSubOne := by
  simp [sumLogSubOne, PlanarLabeledTree.multiset_map_finset_sum, multiset_sum_finset_sum]
end UnlabeledTopology

end Papers.arxiv_2602_07426
