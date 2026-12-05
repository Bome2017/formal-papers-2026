module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofía Garzón Mora, Christian Haase,
   "Containments of Tensor Network Varieties", arXiv:2601.19805v1,
   https://arxiv.org/abs/2601.19805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Minimal

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Full Binary Rooted Trees, Poset Structure, and DOAD Leaf Sets

This module formalizes Section 2.1, the tree-theoretic part of Section 2.4, and the poset concepts
of Section 3.1 of Sofía Garzón Mora and Christian Haase, *Containments of Tensor Network Varieties*
(`arXiv:2601.19805v1`):

* `FullBinaryTree`: full binary rooted trees on a leaf type `L`, their internal nodes and leaves,
  and the vertex/node cardinality identities `|𝒩| = |L| - 1` and `|𝒱| = 2|L| - 1`.
* Descendant partial order `≤` on `T.Vertex` with top element `T.root`, comparability of ancestors,
  lowest common ancestors `FullBinaryTree.lca`, poset upper/lower sets, and maximal-element counts
  `numMaxima`.
* Descendant leaf sets `↓v`, anti-descendant leaf sets `↑v`, tree uniqueness from descendant leaf
  sets, and the collection `DOAD(𝒯)` of descendant or anti-descendant leaf sets.

## Main declarations

* `Papers.arxiv_2601_19805.FullBinaryTree`: rooted full binary tree on leaf type `L`.
* `Papers.arxiv_2601_19805.FullBinaryTree.nodes`,
  `Papers.arxiv_2601_19805.FullBinaryTree.leafVertices`: internal nodes and leaf vertices.
* `Papers.arxiv_2601_19805.FullBinaryTree.descendantLeaves`,
  `Papers.arxiv_2601_19805.FullBinaryTree.antiDescendantLeaves`,
  `Papers.arxiv_2601_19805.FullBinaryTree.doadSets`: descendant, anti-descendant, and DOAD sets.
* `Papers.arxiv_2601_19805.FullBinaryTree.lca`,
  `Papers.arxiv_2601_19805.FullBinaryTree.ancestorsOfLeaves`,
  `Papers.arxiv_2601_19805.FullBinaryTree.descendantsBelow`,
  `Papers.arxiv_2601_19805.numMaxima`: poset operations on tree vertices.

## Source correspondence

* Section 2.1 (`main.tex` lines 250–279): `FullBinaryTree`, `FullBinaryTree.nodes`,
  `FullBinaryTree.leafVertices`, `FullBinaryTree.card_nodes_eq_card_sub_one`,
  `FullBinaryTree.instPartialOrderVertex`, `FullBinaryTree.descendantLeaves`,
  `FullBinaryTree.antiDescendantLeaves`.
* Section 2.3 (`main.tex` lines 405–408): `FullBinaryTree.mapLeaves`.
* Section 2.4 (`main.tex` lines 529–538): `FullBinaryTree.doadSets`,
  `FullBinaryTree.descendantLeaves_injective`.
* Section 3.1 (`main.tex` lines 725–738): `FullBinaryTree.lca`,
  `FullBinaryTree.ancestorsOfLeaves`, `FullBinaryTree.descendantsBelow`, `numMaxima`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2601_19805

universe u

/-- A full binary rooted tree `𝒯` on leaf type `L`: a finite vertex set `Vertex` with root `root`
such that every vertex has either `0` children (a leaf) or `2` children (an internal node), every
non-root vertex has a unique parent, every vertex reaches `root` along parent steps, and childless
vertices are in bijection with `L`. -/
structure FullBinaryTree (L : Type u) : Type (u + 1) where
  /-- The finite vertex type `𝒱(𝒯)`. -/
  Vertex : Type u
  /-- Finiteness of `𝒱(𝒯)`. -/
  [fintypeVertex : Fintype Vertex]
  /-- Decidable equality on `𝒱(𝒯)`. -/
  [decidableEqVertex : DecidableEq Vertex]
  /-- The root vertex `𝕣(𝒯)`. -/
  root : Vertex
  /-- Set of direct children of a vertex. -/
  children : Vertex → Finset Vertex
  /-- Every vertex has either `0` children (leaf) or `2` children (node). -/
  card_children : ∀ v : Vertex, (children v).card = 0 ∨ (children v).card = 2
  /-- The root is not a child of any vertex. -/
  root_notMem_children : ∀ u : Vertex, root ∉ children u
  /-- Every non-root vertex is a child of a unique vertex. -/
  existsUnique_parent : ∀ v : Vertex, v ≠ root → ∃! u : Vertex, v ∈ children u
  /-- Every vertex reaches `root` by ascending from child to parent. -/
  reaches_root : ∀ v : Vertex, Relation.ReflTransGen (fun c p ↦ c ∈ children p) v root
  /-- Bijection between `L` and the childless vertices of `𝒯`. -/
  leafEquiv : L ≃ {v : Vertex // children v = ∅}

namespace FullBinaryTree

variable {L : Type u}

/-- `Fintype` instance on `T.Vertex`. -/
instance instFintypeVertex (T : FullBinaryTree L) : Fintype T.Vertex := T.fintypeVertex

/-- `DecidableEq` instance on `T.Vertex`. -/
instance instDecidableEqVertex (T : FullBinaryTree L) : DecidableEq T.Vertex :=
  T.decidableEqVertex

/-- `Inhabited` instance on `T.Vertex` pointed at `T.root`. -/
instance instInhabitedVertex (T : FullBinaryTree L) : Inhabited T.Vertex := ⟨T.root⟩

/-- Relabel the external leaves of a full binary tree along an equivalence `π : L ≃ L'`. -/
@[expose]
def mapLeaves {L' : Type u} (T : FullBinaryTree L) (π : L ≃ L') : FullBinaryTree L' where
  Vertex := T.Vertex
  root := T.root
  children := T.children
  card_children := T.card_children
  root_notMem_children := T.root_notMem_children
  existsUnique_parent := T.existsUnique_parent
  reaches_root := T.reaches_root
  leafEquiv := π.symm.trans T.leafEquiv

/-- The finite set `𝒩(𝒯)` of internal nodes (vertices with `2` children). -/
def nodes (T : FullBinaryTree L) : Finset T.Vertex :=
  Finset.univ.filter fun v ↦ (T.children v).card = 2

theorem nodes_def (T : FullBinaryTree L) :
    T.nodes = Finset.univ.filter fun v ↦ (T.children v).card = 2 := by rfl

@[simp]
theorem mem_nodes_iff (T : FullBinaryTree L) (v : T.Vertex) :
    v ∈ T.nodes ↔ (T.children v).card = 2 := by
  simp [nodes]

/-- The finite set of leaf vertices (vertices with no children) inside `T.Vertex`. -/
def leafVertices (T : FullBinaryTree L) : Finset T.Vertex :=
  Finset.univ.filter fun v ↦ T.children v = ∅

theorem leafVertices_def (T : FullBinaryTree L) :
    T.leafVertices = Finset.univ.filter fun v ↦ T.children v = ∅ := by rfl

@[simp]
theorem mem_leafVertices_iff (T : FullBinaryTree L) (v : T.Vertex) :
    v ∈ T.leafVertices ↔ T.children v = ∅ := by
  simp [leafVertices]

/-- Embedding of external leaf labels `ℓ : L` as vertices of `𝒯`. -/
def leafVertex (T : FullBinaryTree L) (ℓ : L) : T.Vertex :=
  (T.leafEquiv ℓ).1

theorem leafVertex_def (T : FullBinaryTree L) (ℓ : L) :
    T.leafVertex ℓ = (T.leafEquiv ℓ).1 := by rfl

@[simp]
theorem children_leafVertex (T : FullBinaryTree L) (ℓ : L) :
    T.children (T.leafVertex ℓ) = ∅ :=
  (T.leafEquiv ℓ).2

theorem leafVertex_mem_leafVertices (T : FullBinaryTree L) (ℓ : L) :
    T.leafVertex ℓ ∈ T.leafVertices := by
  simp

theorem leafVertex_injective (T : FullBinaryTree L) : Function.Injective T.leafVertex := by
  intro a b h
  exact T.leafEquiv.injective (Subtype.ext h)

@[simp]
theorem leafVertex_inj (T : FullBinaryTree L) {a b : L} :
    T.leafVertex a = T.leafVertex b ↔ a = b :=
  T.leafVertex_injective.eq_iff

theorem leafVertex_mapLeaves {L' : Type u} (T : FullBinaryTree L) (π : L ≃ L') (x : L') :
    (T.mapLeaves π).leafVertex x = T.leafVertex (π.symm x) := by
  rfl

/-- Every vertex of `𝒯` is either an internal node or a leaf vertex (`𝒱 = 𝒩 ∪ ℒ`). -/
theorem nodes_union_leafVertices (T : FullBinaryTree L) :
    T.nodes ∪ T.leafVertices = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_nodes_iff, mem_leafVertices_iff, Finset.mem_univ, iff_true]
  rcases T.card_children v with h0 | h2
  · exact Or.inr (Finset.card_eq_zero.mp h0)
  · exact Or.inl h2

/-- Internal nodes and leaf vertices of `𝒯` are disjoint. -/
theorem disjoint_nodes_leafVertices (T : FullBinaryTree L) :
    Disjoint T.nodes T.leafVertices := by
  rw [Finset.disjoint_left]
  intro v hn hl
  rw [mem_nodes_iff] at hn
  rw [mem_leafVertices_iff] at hl
  simp [hl] at hn

/-- Equivalence between `L` and `T.leafVertices`. -/
def leafEquivFinset (T : FullBinaryTree L) : L ≃ T.leafVertices :=
  T.leafEquiv.trans
    { toFun := fun x ↦ ⟨x.1, (T.mem_leafVertices_iff x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (T.mem_leafVertices_iff x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem coe_leafEquivFinset_apply (T : FullBinaryTree L) (ℓ : L) :
    ((T.leafEquivFinset ℓ : T.leafVertices) : T.Vertex) = T.leafVertex ℓ := by rfl

/-- Cardinality of `T.leafVertices` equals `Fintype.card L`. -/
theorem card_leafVertices [Fintype L] (T : FullBinaryTree L) :
    T.leafVertices.card = Fintype.card L := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr T.leafEquivFinset.symm

/-- Optional parent of a vertex: `none` at `T.root`, and the unique parent otherwise. -/
noncomputable def parentOpt (T : FullBinaryTree L) (v : T.Vertex) : Option T.Vertex :=
  if h : v = T.root then none else some (T.existsUnique_parent v h).choose

@[simp]
theorem parentOpt_root (T : FullBinaryTree L) : T.parentOpt T.root = none := by
  simp [parentOpt]

theorem parentOpt_eq_some_iff (T : FullBinaryTree L) (v p : T.Vertex) :
    T.parentOpt v = some p ↔ v ∈ T.children p := by
  by_cases hv : v = T.root
  · subst hv
    simp [parentOpt_root, T.root_notMem_children p]
  · simp only [parentOpt, hv, ↓reduceDIte, Option.some.injEq]
    have hspec := (T.existsUnique_parent v hv).choose_spec
    exact ⟨fun hp ↦ hp ▸ hspec.1, fun hmem ↦ (hspec.2 p hmem).symm⟩

private noncomputable def parentStep (T : FullBinaryTree L) : Option T.Vertex → Option T.Vertex
  | none => none
  | some u => T.parentOpt u

private theorem reflTransGen_iff_exists_iterate (T : FullBinaryTree L) (v w : T.Vertex) :
    Relation.ReflTransGen (fun c p ↦ c ∈ T.children p) v w ↔
      ∃ k : ℕ, (T.parentStep^[k] (some v)) = some w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply', hk, parentStep]
      exact (T.parentOpt_eq_some_iff b c).mpr hbc
  · rintro ⟨k, hk⟩
    induction k generalizing w with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
      subst hk
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      cases hprev : T.parentStep^[k] (some v) with
      | none =>
        rw [hprev, parentStep] at hk
        cases hk
      | some b =>
        rw [hprev, parentStep] at hk
        exact Relation.ReflTransGen.tail (ih b hprev) ((T.parentOpt_eq_some_iff b w).mp hk)

private theorem parentStep_iterate_none (T : FullBinaryTree L) (m : ℕ) :
    T.parentStep^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, parentStep]

private theorem iterate_parentStep_eq_none_of_gt (T : FullBinaryTree L) (v : T.Vertex) :
    ∃ d : ℕ, ∀ k : ℕ, d < k → T.parentStep^[k] (some v) = none := by
  obtain ⟨d, hd⟩ := (T.reflTransGen_iff_exists_iterate v T.root).mp (T.reaches_root v)
  refine ⟨d, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1) + d := ⟨k - d - 1, by omega⟩
  rw [Function.iterate_add_apply, hd, Function.iterate_succ_apply, parentStep, parentOpt_root,
    T.parentStep_iterate_none]

/-- Descendant partial order on `T.Vertex`: `v ≤ w` means `v` is a descendant of `w` (`w` is an
ancestor of `v`), with `T.root` as the top element. -/
noncomputable instance instPartialOrderVertex (T : FullBinaryTree L) : PartialOrder T.Vertex where
  le v w := Relation.ReflTransGen (fun c p ↦ c ∈ T.children p) v w
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm v w hvw hwv := by
    obtain ⟨k₁, hk₁⟩ := (T.reflTransGen_iff_exists_iterate v w).mp hvw
    obtain ⟨k₂, hk₂⟩ := (T.reflTransGen_iff_exists_iterate w v).mp hwv
    by_cases h0 : k₁ = 0
    · subst h0
      simpa using hk₁
    · obtain ⟨d, hd⟩ := T.iterate_parentStep_eq_none_of_gt v
      have hloop : ∀ m : ℕ, T.parentStep^[m * (k₁ + k₂)] (some v) = some v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.succ_mul, Nat.add_comm _ (k₁ + k₂), Function.iterate_add_apply, ih,
            Nat.add_comm k₁ k₂, Function.iterate_add_apply, hk₁, hk₂]
      have hgt : d < (d + 1) * (k₁ + k₂) :=
        calc
          d < d + 1 := Nat.lt_succ_self d
          _ = (d + 1) * 1 := (Nat.mul_one (d + 1)).symm
          _ ≤ (d + 1) * (k₁ + k₂) := Nat.mul_le_mul_left (d + 1) (by omega)
      have hnone := hd ((d + 1) * (k₁ + k₂)) hgt
      rw [hloop (d + 1)] at hnone
      cases hnone

/-- `OrderTop` instance on `T.Vertex` with top element `T.root`. -/
noncomputable instance instOrderTopVertex (T : FullBinaryTree L) : OrderTop T.Vertex where
  top := T.root
  le_top v := T.reaches_root v

theorem le_def (T : FullBinaryTree L) (v w : T.Vertex) :
    v ≤ w ↔ Relation.ReflTransGen (fun c p ↦ c ∈ T.children p) v w := Iff.rfl

@[simp]
theorem top_eq_root (T : FullBinaryTree L) : (⊤ : T.Vertex) = T.root := by rfl

@[simp]
theorem le_root (T : FullBinaryTree L) (v : T.Vertex) : v ≤ T.root := T.reaches_root v

theorem child_le (T : FullBinaryTree L) {c p : T.Vertex} (h : c ∈ T.children p) : c ≤ p :=
  Relation.ReflTransGen.single h

theorem child_lt (T : FullBinaryTree L) {c p : T.Vertex} (h : c ∈ T.children p) : c < p := by
  refine lt_of_le_of_ne (T.child_le h) ?_
  intro hcp
  subst hcp
  obtain ⟨d, hd⟩ := T.iterate_parentStep_eq_none_of_gt c
  have h1 : T.parentOpt c = some c := (T.parentOpt_eq_some_iff c c).mpr h
  have hloop : ∀ m : ℕ, T.parentStep^[m] (some c) = some c := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, parentStep, h1]
  have hnone := hd (d + 1) (Nat.lt_succ_self d)
  rw [hloop (d + 1)] at hnone
  cases hnone

/-- Distinct children of the same parent are incomparable. -/
theorem not_le_of_mem_children (T : FullBinaryTree L) {v c₁ c₂ : T.Vertex}
    (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) : ¬ c₁ ≤ c₂ := by
  intro hle
  obtain ⟨k, hk⟩ := (T.reflTransGen_iff_exists_iterate c₁ c₂).mp hle
  cases k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hk
    exact hne hk
  | succ k =>
    rw [Function.iterate_succ_apply, parentStep,
      (T.parentOpt_eq_some_iff c₁ v).mpr hc₁] at hk
    have hvc₂ : v ≤ c₂ := (T.reflTransGen_iff_exists_iterate v c₂).mpr ⟨k, hk⟩
    exact lt_irrefl v (lt_of_le_of_lt hvc₂ (T.child_lt hc₂))

/-- Any two ancestors of a vertex `v` are comparable in `T.Vertex`. -/
theorem le_total_of_ge (T : FullBinaryTree L) {v w₁ w₂ : T.Vertex}
    (h₁ : v ≤ w₁) (h₂ : v ≤ w₂) : w₁ ≤ w₂ ∨ w₂ ≤ w₁ := by
  obtain ⟨k₁, hk₁⟩ := (T.reflTransGen_iff_exists_iterate v w₁).mp h₁
  obtain ⟨k₂, hk₂⟩ := (T.reflTransGen_iff_exists_iterate v w₂).mp h₂
  rcases le_total k₁ k₂ with hle | hle
  · refine Or.inl ((T.reflTransGen_iff_exists_iterate w₁ w₂).mpr ⟨k₂ - k₁, ?_⟩)
    have hk : k₂ = (k₂ - k₁) + k₁ := by omega
    rw [hk, Function.iterate_add_apply, hk₁] at hk₂
    exact hk₂
  · refine Or.inr ((T.reflTransGen_iff_exists_iterate w₂ w₁).mpr ⟨k₁ - k₂, ?_⟩)
    have hk : k₁ = (k₁ - k₂) + k₂ := by omega
    rw [hk, Function.iterate_add_apply, hk₂] at hk₁
    exact hk₁

/-- A leaf vertex has no strict descendants. -/
theorem eq_of_le_of_children_empty (T : FullBinaryTree L) {v w : T.Vertex}
    (hw : T.children w = ∅) (hvw : v ≤ w) : v = w := by
  rw [le_def] at hvw
  cases hvw with
  | refl => rfl
  | @tail b _ _ hbw => simp [hw] at hbw

@[simp]
theorem le_leafVertex_iff (T : FullBinaryTree L) (v : T.Vertex) (ℓ : L) :
    v ≤ T.leafVertex ℓ ↔ v = T.leafVertex ℓ :=
  ⟨T.eq_of_le_of_children_empty (T.children_leafVertex ℓ), fun h ↦ h ▸ le_rfl⟩

private theorem finset_exists_minimal {α : Type*} [PartialOrder α] {s : Finset α}
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ x ∈ s, x ≤ m → x = m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun x hx _ ↦ Finset.mem_singleton.mp hx⟩
    · obtain ⟨m, hmt, hmin⟩ := ih hne
      by_cases ham : a ≤ m
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · rfl
        · have hxm : x = m := hmin x hxt (le_trans hxa ham)
          subst hxm
          exact le_antisymm hxa ham
      · refine ⟨m, Finset.mem_insert_of_mem hmt, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact False.elim (ham hxm)
        · exact hmin x hxt hxm

/-- Every vertex of a full binary tree has at least one leaf descendant. -/
theorem exists_leaf_le (T : FullBinaryTree L) (v : T.Vertex) :
    ∃ ℓ : L, T.leafVertex ℓ ≤ v := by
  classical
  have hne : (Finset.univ.filter fun u : T.Vertex ↦ u ≤ v).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_rfl⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := finset_exists_minimal hne
  have hmv : m ≤ v := (Finset.mem_filter.mp hm_mem).2
  have hempty : T.children m = ∅ := by
    rcases T.card_children m with h0 | h2
    · exact Finset.card_eq_zero.mp h0
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (T.children m).card)
      have hlt : c < m := T.child_lt hc
      have hcv : c ≤ v := le_trans hlt.le hmv
      have heq := hm_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcv⟩) hlt.le
      exact False.elim (hlt.ne heq)
  refine ⟨T.leafEquiv.symm ⟨m, hempty⟩, ?_⟩
  simpa [leafVertex] using hmv

/-- Every full binary tree has a nonempty leaf type `L`. -/
theorem nonempty_leaves (T : FullBinaryTree L) : Nonempty L :=
  let ⟨ℓ, _⟩ := T.exists_leaf_le T.root
  ⟨ℓ⟩

/-- Double-counting edges gives `2|𝒩| + 1 = |𝒱|`. -/
theorem two_mul_card_nodes_add_one (T : FullBinaryTree L) :
    2 * T.nodes.card + 1 = Fintype.card T.Vertex := by
  have hsum_children : ∑ u : T.Vertex, (T.children u).card = 2 * T.nodes.card := by
    have hpart : (Finset.univ : Finset T.Vertex) = T.nodes ∪ T.leafVertices :=
      T.nodes_union_leafVertices.symm
    rw [hpart, Finset.sum_union T.disjoint_nodes_leafVertices]
    have h1 : ∑ u ∈ T.nodes, (T.children u).card = 2 * T.nodes.card := by
      trans ∑ _u ∈ T.nodes, 2
      · refine Finset.sum_congr rfl fun u hu ↦ (T.mem_nodes_iff u).mp hu
      · simp [Nat.mul_comm]
    have h2 : ∑ u ∈ T.leafVertices, (T.children u).card = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      simp [(T.mem_leafVertices_iff u).mp hu]
    omega
  have hequiv : (Σ u : T.Vertex, {v : T.Vertex // v ∈ T.children u}) ≃
      {v : T.Vertex // v ≠ T.root} :=
    { toFun := fun ⟨u, v, hv⟩ ↦ ⟨v, fun hvr ↦ T.root_notMem_children u (hvr ▸ hv)⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨(T.existsUnique_parent v hv).choose, v, (T.existsUnique_parent v hv).choose_spec.1⟩
      left_inv := by
        rintro ⟨u, v, hv⟩
        have hvn : v ≠ T.root := fun hvr ↦ T.root_notMem_children u (hvr ▸ hv)
        have huniq := (T.existsUnique_parent v hvn).choose_spec.2 u hv
        ext <;> simp [huniq]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard_sigma : Fintype.card (Σ u : T.Vertex, {v : T.Vertex // v ∈ T.children u}) =
      ∑ u : T.Vertex, (T.children u).card := by
    simp [Fintype.card_sigma]
  have hcard_nonroot : Fintype.card {v : T.Vertex // v ≠ T.root} + 1 = Fintype.card T.Vertex := by
    have hs : (Finset.univ.filter fun v : T.Vertex ↦ v ≠ T.root) = Finset.univ.erase T.root := by
      ext x; simp
    rw [Fintype.card_subtype, hs, Finset.card_erase_of_mem (Finset.mem_univ T.root),
      Finset.card_univ]
    have hpos : 0 < Fintype.card T.Vertex := Fintype.card_pos
    omega
  have heq := Fintype.card_congr hequiv
  omega

/-- For a full binary tree `𝒯` on `L`, `|𝒩(𝒯)| + 1 = |L|` (`main.tex` line 269). -/
theorem card_nodes_add_one [Fintype L] (T : FullBinaryTree L) :
    T.nodes.card + 1 = Fintype.card L := by
  have htot : T.nodes.card + T.leafVertices.card = Fintype.card T.Vertex := by
    rw [← Finset.card_union_of_disjoint T.disjoint_nodes_leafVertices, T.nodes_union_leafVertices,
      Finset.card_univ]
  have h2 := T.two_mul_card_nodes_add_one
  have hl := T.card_leafVertices
  omega

/-- For a full binary tree `𝒯` on `L`, `|𝒩(𝒯)| = |L| - 1` (`main.tex` line 269). -/
theorem card_nodes_eq_card_sub_one [Fintype L] (T : FullBinaryTree L) :
    T.nodes.card = Fintype.card L - 1 := by
  have h := T.card_nodes_add_one
  omega

/-- Total number of vertices `|𝒱(𝒯)| = 2|L| - 1`. -/
theorem card_vertex_eq [Fintype L] (T : FullBinaryTree L) :
    Fintype.card T.Vertex = 2 * Fintype.card L - 1 := by
  have h1 := T.two_mul_card_nodes_add_one
  have h2 := T.card_nodes_add_one
  omega

/-! ### Descendant/Anti-Descendant Leaf Sets, DOAD Sets, and Poset Operations -/

/-- The subset `↓^𝒯 v ⊆ L` of descendant leaves of vertex `v` (`main.tex` line 273). -/
def descendantLeaves (T : FullBinaryTree L) (v : T.Vertex) : Set L :=
  {ℓ : L | T.leafVertex ℓ ≤ v}

theorem descendantLeaves_def (T : FullBinaryTree L) (v : T.Vertex) :
    T.descendantLeaves v = {ℓ : L | T.leafVertex ℓ ≤ v} := by rfl

@[simp]
theorem mem_descendantLeaves_iff (T : FullBinaryTree L) (v : T.Vertex) (ℓ : L) :
    ℓ ∈ T.descendantLeaves v ↔ T.leafVertex ℓ ≤ v := Iff.rfl

/-- The subset `↑_𝒯 v = L \ ↓^𝒯 v` of anti-descendant leaves of vertex `v`
(`main.tex` line 275). -/
def antiDescendantLeaves (T : FullBinaryTree L) (v : T.Vertex) : Set L :=
  (T.descendantLeaves v)ᶜ

theorem antiDescendantLeaves_def (T : FullBinaryTree L) (v : T.Vertex) :
    T.antiDescendantLeaves v = (T.descendantLeaves v)ᶜ := by rfl

@[simp]
theorem mem_antiDescendantLeaves_iff (T : FullBinaryTree L) (v : T.Vertex) (ℓ : L) :
    ℓ ∈ T.antiDescendantLeaves v ↔ ¬ T.leafVertex ℓ ≤ v := Iff.rfl

@[simp]
theorem descendantLeaves_root (T : FullBinaryTree L) :
    T.descendantLeaves T.root = Set.univ := by
  ext ℓ; simp

@[simp]
theorem antiDescendantLeaves_root (T : FullBinaryTree L) :
    T.antiDescendantLeaves T.root = ∅ := by
  simp [antiDescendantLeaves]

@[simp]
theorem descendantLeaves_leafVertex (T : FullBinaryTree L) (ℓ : L) :
    T.descendantLeaves (T.leafVertex ℓ) = {ℓ} := by
  ext x; simp

theorem descendantLeaves_nonempty (T : FullBinaryTree L) (v : T.Vertex) :
    (T.descendantLeaves v).Nonempty :=
  T.exists_leaf_le v

theorem descendantLeaves_mono (T : FullBinaryTree L) {v w : T.Vertex} (h : v ≤ w) :
    T.descendantLeaves v ⊆ T.descendantLeaves w :=
  fun _ hℓ ↦ le_trans hℓ h

@[simp]
theorem descendantLeaves_mapLeaves {L' : Type u} (T : FullBinaryTree L) (π : L ≃ L')
    (v : T.Vertex) : (T.mapLeaves π).descendantLeaves v = π '' T.descendantLeaves v := by
  ext x
  change Relation.ReflTransGen (fun c p ↦ c ∈ T.children p) (T.leafVertex (π.symm x)) v ↔
    x ∈ π '' T.descendantLeaves v
  simp only [Set.mem_image, mem_descendantLeaves_iff, le_def]
  exact ⟨fun hx ↦ ⟨π.symm x, hx, π.apply_symm_apply x⟩, by rintro ⟨a, ha, rfl⟩; simpa using ha⟩

@[simp]
theorem antiDescendantLeaves_mapLeaves {L' : Type u} (T : FullBinaryTree L) (π : L ≃ L')
    (v : T.Vertex) : (T.mapLeaves π).antiDescendantLeaves v = π '' T.antiDescendantLeaves v := by
  change ((T.mapLeaves π).descendantLeaves v)ᶜ = π '' (T.descendantLeaves v)ᶜ
  rw [descendantLeaves_mapLeaves, π.image_compl]

/-- Two descendant leaf sets `↓v` and `↓w` are either disjoint or comparable (`main.tex` line
550). -/
theorem disjoint_or_subset_descendantLeaves (T : FullBinaryTree L) (v w : T.Vertex) :
    Disjoint (T.descendantLeaves v) (T.descendantLeaves w) ∨
      T.descendantLeaves v ⊆ T.descendantLeaves w ∨
      T.descendantLeaves w ⊆ T.descendantLeaves v := by
  by_cases hdisj : Disjoint (T.descendantLeaves v) (T.descendantLeaves w)
  · exact Or.inl hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨ℓ, hℓv, hℓw⟩
    rcases T.le_total_of_ge hℓv hℓw with hvw | hwv
    · exact Or.inr (Or.inl (T.descendantLeaves_mono hvw))
    · exact Or.inr (Or.inr (T.descendantLeaves_mono hwv))

/-- For an internal node `v` with distinct children `c₁, c₂`, `↓v = ↓c₁ ∪ ↓c₂` as a disjoint
union. -/
theorem descendantLeaves_eq_union_children (T : FullBinaryTree L) {v c₁ c₂ : T.Vertex}
    (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) :
    T.descendantLeaves v = T.descendantLeaves c₁ ∪ T.descendantLeaves c₂ ∧
      Disjoint (T.descendantLeaves c₁) (T.descendantLeaves c₂) := by
  have hcard : (T.children v).card = 2 := by
    rcases T.card_children v with h0 | h2
    · rw [Finset.card_eq_zero.mp h0] at hc₁; simp at hc₁
    · exact h2
  have hpair : T.children v = {c₁, c₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hc₁
      · rw [Finset.mem_singleton.mp hx2]; exact hc₂
    · rw [hcard, Finset.card_pair hne]
  constructor
  · ext ℓ
    simp only [mem_descendantLeaves_iff, Set.mem_union]
    constructor
    · intro hℓv
      rw [le_def] at hℓv
      cases hℓv with
      | refl =>
        have hempty := T.children_leafVertex ℓ
        rw [hempty] at hc₁
        simp at hc₁
      | @tail b _ hlb hbv =>
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hbv
        rcases hbv with rfl | rfl
        · exact Or.inl hlb
        · exact Or.inr hlb
    · rintro (h1 | h2)
      · exact le_trans h1 (T.child_le hc₁)
      · exact le_trans h2 (T.child_le hc₂)
  · rw [Set.disjoint_left]
    intro ℓ h1 h2
    rcases T.le_total_of_ge h1 h2 with hle | hle
    · exact T.not_le_of_mem_children hc₁ hc₂ hne hle
    · exact T.not_le_of_mem_children hc₂ hc₁ hne.symm hle

/-- Inclusion of descendant leaf sets characterizes the vertex order (`v ≤ w ↔ ↓v ⊆ ↓w`). -/
theorem le_iff_descendantLeaves_subset (T : FullBinaryTree L) (v w : T.Vertex) :
    v ≤ w ↔ T.descendantLeaves v ⊆ T.descendantLeaves w := by
  refine ⟨T.descendantLeaves_mono, fun hsub ↦ ?_⟩
  obtain ⟨ℓ, hℓv⟩ := T.descendantLeaves_nonempty v
  have hℓw : T.leafVertex ℓ ≤ w := hsub hℓv
  rcases T.le_total_of_ge hℓv hℓw with hvw | hwv
  · exact hvw
  · by_cases heq : w = v
    · exact heq ▸ le_rfl
    · rw [le_def] at hwv
      cases hwv with
      | refl => exact False.elim (heq rfl)
      | @tail c _ hwc hcv =>
        have hcard : (T.children v).card = 2 := by
          rcases T.card_children v with h0 | h2
          · rw [Finset.card_eq_zero.mp h0] at hcv; simp at hcv
          · exact h2
        obtain ⟨c', hc', hnec⟩ : ∃ c' ∈ T.children v, c' ≠ c := by
          by_contra! hall
          have hsub1 : T.children v ⊆ {c} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
          have hle1 : (T.children v).card ≤ ({c} : Finset T.Vertex).card :=
            Finset.card_le_card hsub1
          rw [Finset.card_singleton] at hle1
          omega
        obtain ⟨ℓ', hℓ'c'⟩ := T.descendantLeaves_nonempty c'
        have hℓ'v : ℓ' ∈ T.descendantLeaves v := le_trans hℓ'c' (T.child_le hc')
        have hℓ'w : T.leafVertex ℓ' ≤ w := hsub hℓ'v
        have hℓ'c : ℓ' ∈ T.descendantLeaves c := le_trans hℓ'w hwc
        have hdisj := (T.descendantLeaves_eq_union_children hc' hcv hnec).2
        exact False.elim (Set.disjoint_left.mp hdisj hℓ'c' hℓ'c)

/-- Every vertex of `𝒯` is uniquely determined by its descendant leaf set (`main.tex` line 537). -/
theorem descendantLeaves_injective (T : FullBinaryTree L) :
    Function.Injective T.descendantLeaves := by
  intro v w h
  exact le_antisymm
    ((T.le_iff_descendantLeaves_subset v w).mpr h.subset)
    ((T.le_iff_descendantLeaves_subset w v).mpr h.symm.subset)

/-- Every non-root vertex `v ≠ T.root` has `↓v ≠ L`. -/
theorem descendantLeaves_ne_univ_of_ne_root (T : FullBinaryTree L) {v : T.Vertex}
    (hv : v ≠ T.root) : T.descendantLeaves v ≠ Set.univ := by
  intro huniv
  apply hv
  apply T.descendantLeaves_injective
  rw [huniv, T.descendantLeaves_root]

theorem antiDescendantLeaves_nonempty_of_ne_root (T : FullBinaryTree L) {v : T.Vertex}
    (hv : v ≠ T.root) : (T.antiDescendantLeaves v).Nonempty :=
  Set.nonempty_compl.mpr (T.descendantLeaves_ne_univ_of_ne_root hv)

/-- Collection `DOAD(𝒯)` of all descendant or anti-descendant leaf subsets of `𝒯`
(`main.tex` lines 529–535). -/
def doadSets (T : FullBinaryTree L) : Set (Set L) :=
  {S : Set L | ∃ v : T.Vertex, S = T.descendantLeaves v ∨ S = T.antiDescendantLeaves v}

theorem doadSets_def (T : FullBinaryTree L) :
    T.doadSets =
      {S : Set L | ∃ v : T.Vertex, S = T.descendantLeaves v ∨ S = T.antiDescendantLeaves v} := by
  rfl

@[simp]
theorem mem_doadSets_iff (T : FullBinaryTree L) (S : Set L) :
    S ∈ T.doadSets ↔ ∃ v : T.Vertex, S = T.descendantLeaves v ∨ S = T.antiDescendantLeaves v :=
  Iff.rfl

theorem descendantLeaves_mem_doadSets (T : FullBinaryTree L) (v : T.Vertex) :
    T.descendantLeaves v ∈ T.doadSets :=
  ⟨v, Or.inl rfl⟩

theorem antiDescendantLeaves_mem_doadSets (T : FullBinaryTree L) (v : T.Vertex) :
    T.antiDescendantLeaves v ∈ T.doadSets :=
  ⟨v, Or.inr rfl⟩

theorem singleton_mem_doadSets (T : FullBinaryTree L) (ℓ : L) :
    ({ℓ} : Set L) ∈ T.doadSets :=
  ⟨T.leafVertex ℓ, Or.inl (T.descendantLeaves_leafVertex ℓ).symm⟩

theorem compl_mem_doadSets_iff (T : FullBinaryTree L) (S : Set L) :
    Sᶜ ∈ T.doadSets ↔ S ∈ T.doadSets := by
  constructor
  · rintro ⟨v, hv | hv⟩
    · refine ⟨v, Or.inr ?_⟩
      have hc := congrArg compl hv
      simpa [antiDescendantLeaves] using hc
    · refine ⟨v, Or.inl ?_⟩
      have hc := congrArg compl hv
      simpa [antiDescendantLeaves] using hc
  · rintro ⟨v, hv | hv⟩
    · exact ⟨v, Or.inr (by simp [hv, antiDescendantLeaves])⟩
    · exact ⟨v, Or.inl (by simp [hv, antiDescendantLeaves])⟩

/-- Lowest common ancestor `⋁ S` of a leaf subset `S ⊆ L` (`main.tex` line 729; picks the least
upper bound of `leafVertex '' S` when `S.Nonempty`, and some minimal vertex when `S = ∅`). -/
noncomputable def lca (T : FullBinaryTree L) (S : Set L) : T.Vertex := by
  classical
  have hub : (Finset.univ.filter fun u : T.Vertex ↦ S ⊆ T.descendantLeaves u).Nonempty :=
    ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  exact (finset_exists_minimal hub).choose

theorem subset_descendantLeaves_lca (T : FullBinaryTree L) (S : Set L) :
    S ⊆ T.descendantLeaves (T.lca S) := by
  classical
  have hub : (Finset.univ.filter fun u : T.Vertex ↦ S ⊆ T.descendantLeaves u).Nonempty :=
    ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  exact (Finset.mem_filter.mp (finset_exists_minimal hub).choose_spec.1).2

theorem lca_le_iff (T : FullBinaryTree L) {S : Set L} (hS : S.Nonempty) (u : T.Vertex) :
    T.lca S ≤ u ↔ S ⊆ T.descendantLeaves u := by
  classical
  refine ⟨fun hle ↦ Set.Subset.trans (T.subset_descendantLeaves_lca S)
    (T.descendantLeaves_mono hle), fun hsub ↦ ?_⟩
  have hub : (Finset.univ.filter fun w : T.Vertex ↦ S ⊆ T.descendantLeaves w).Nonempty :=
    ⟨T.root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hspec := (finset_exists_minimal hub).choose_spec
  obtain ⟨s₀, hs₀⟩ := hS
  have hs₀_lca : T.leafVertex s₀ ≤ T.lca S := (T.subset_descendantLeaves_lca S) hs₀
  have hs₀_u : T.leafVertex s₀ ≤ u := hsub hs₀
  rcases T.le_total_of_ge hs₀_lca hs₀_u with hle | hge
  · exact hle
  · have heq := hspec.2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub⟩) hge
    exact heq ▸ le_rfl

/-- Poset subset `𝒯_{≥ S} = {v ∈ 𝒱 | ∃ s ∈ S, v ≥_𝒯 s}` (`main.tex` line 730). -/
noncomputable def ancestorsOfLeaves (T : FullBinaryTree L) (S : Set L) : Finset T.Vertex := by
  classical
  exact Finset.univ.filter fun v ↦ (T.descendantLeaves v ∩ S).Nonempty

@[simp]
theorem mem_ancestorsOfLeaves_iff (T : FullBinaryTree L) (S : Set L) (v : T.Vertex) :
    v ∈ T.ancestorsOfLeaves S ↔ ∃ s ∈ S, T.leafVertex s ≤ v := by
  classical
  simp only [ancestorsOfLeaves, Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty,
    Set.mem_inter_iff, mem_descendantLeaves_iff]
  exact ⟨fun ⟨s, h1, h2⟩ ↦ ⟨s, h2, h1⟩, fun ⟨s, h2, h1⟩ ↦ ⟨s, h1, h2⟩⟩

/-- Poset subset `𝒯_{≤ w} = {v ∈ 𝒱 | v ≤_𝒯 w}` (`main.tex` line 733). -/
noncomputable def descendantsBelow (T : FullBinaryTree L) (w : T.Vertex) : Finset T.Vertex := by
  classical
  exact Finset.univ.filter fun v ↦ v ≤ w

@[simp]
theorem mem_descendantsBelow_iff (T : FullBinaryTree L) (w v : T.Vertex) :
    v ∈ T.descendantsBelow w ↔ v ≤ w := by
  classical
  simp [descendantsBelow]

end FullBinaryTree

/-- Number `m(𝒫)` of maximal elements of a finite subset `P` of a partial order (`main.tex` line
737). -/
noncomputable def numMaxima {α : Type*} [PartialOrder α] (P : Finset α) : ℕ := by
  classical
  exact (P.filter fun x ↦ ∀ y ∈ P, x ≤ y → x = y).card

@[simp]
theorem numMaxima_empty {α : Type*} [PartialOrder α] : numMaxima (∅ : Finset α) = 0 := by
  classical
  simp [numMaxima]

theorem numMaxima_eq_card_filter {α : Type*} [PartialOrder α] (P : Finset α)
    [DecidablePred fun x ↦ ∀ y ∈ P, x ≤ y → x = y] :
    numMaxima P = (P.filter fun x ↦ ∀ y ∈ P, x ≤ y → x = y).card := by
  classical
  unfold numMaxima
  congr 1
  ext x
  simp

end Papers.arxiv_2601_19805
