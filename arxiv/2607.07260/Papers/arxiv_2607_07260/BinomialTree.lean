module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Hovhannes Harutyunyan,
   "Sparse Relaxed Broadcast Graphs", arXiv:2607.07260, https://arxiv.org/abs/2607.07260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2607_07260.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Binomial Trees, Truncated Binomial Trees, and Fact 1.3

Formalizes the `k`-dimensional Binomial tree `B_k` on `Finset (Fin k)`, its level-`m` truncation,
and all four assertions of Fact 1.3 (`basic-fact`, `main.tex:249-251`):
1. `|V(B_k)| = 2^k` and `b(B_k, r) = k`;
2. truncating `B_k` at level `m ∈ {1, ..., k}` yields a tree with `∑_{i=0}^m C(k, i)` vertices,
   depth `m`, and `b(T, r) = k`;
3. every rooted tree `T` with `b(T, r) ≤ k` embeds as a rooted subtree of `B_k`.

Also proves broadcast-tree extraction from arbitrary graphs, downward-closed pruning, the
involution automorphism swapping the two roots of `B_{k-1}` inside `B_k`, and the exact degree
distribution of `B_k` used in Sections 3 and 4.

## Main definitions

- `IsBinomialParent`, `binomialTree`, `IsRootedSubtreeSet`
- `truncatedBinomialSet`, `truncatedBinomialTree`, `binomialTreeSwapLast`

## Main results

- `binomialTree_isTree`, `card_binomialTree_vertices`, `broadcastTimeFrom_binomialTree_empty`
- `card_truncatedBinomialTree`, `truncatedBinomialTree_dist_le`,
  `exists_truncatedBinomialTree_dist_eq`, `broadcastTimeFrom_truncatedBinomialTree_root`
- `exists_spanningTree_canBroadcastFromIn`,
  `exists_rooted_embedding_binomialTree_of_canBroadcastFromIn`
- `binomialTree_degree_empty`, `binomialTree_degree_nonempty`, `binomialTree_card_degree_eq`
-/

public section

namespace Papers.arxiv_2607_07260

/-! ### Generic Acyclicity Criterion via Height and Unique Parent -/

/-- The head of the edge list of a non-nil walk is the first edge `s(u, p.snd)`. -/
private theorem walk_edges_head {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.edges ≠ []) : p.edges.head hp = s(u, p.snd) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons hadj q => simp [SimpleGraph.Walk.edges_cons]

/-- In a duplicate-free list of length at least `2`, the first and last elements are distinct. -/
private theorem head_ne_getLast_of_nodup {α : Type*} {l : List α} (hl : l ≠ [])
    (hnodup : l.Nodup) (hlen : 2 ≤ l.length) : l.head hl ≠ l.getLast hl := by
  match l with
  | [] => exact absurd rfl hl
  | [_] => simp at hlen
  | a :: b :: rest =>
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnodup).1
    intro heq_e
    apply ha_not
    simp only [List.head_cons, List.getLast_cons_cons] at heq_e
    rw [heq_e]
    exact List.getLast_mem (List.cons_ne_nil b rest)

/-- Any graph admitting a vertex height function where adjacent vertices have distinct heights and
every vertex has at most one strictly lower neighbor is acyclic. -/
private theorem isAcyclic_of_parent_height {V : Type*} (G : SimpleGraph V) (ht : V → ℕ)
    (hne : ∀ u v, G.Adj u v → ht u ≠ ht v)
    (huniq : ∀ w u₁ u₂, G.Adj w u₁ → G.Adj w u₂ → ht u₁ < ht w → ht u₂ < ht w → u₁ = u₂) :
    G.IsAcyclic := by
  classical
  intro v c hc
  have hsup_ne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image ht hsup_ne
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := (c.isCycle_rotate hw).mpr hc
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hnotnil : ¬ c'.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]
    omega
  let u₁ := c'.snd
  have hadj₁ : G.Adj w u₁ := c'.adj_snd hnotnil
  have hu₁_sup : u₁ ∈ c.support := by
    have : u₁ ∈ c'.support := c'.getVert_mem_support 1
    exact (c.mem_support_rotate_iff w hw).mp this
  have hu₁_lt : ht u₁ < ht w :=
    lt_of_le_of_ne (hw_max u₁ (List.mem_toFinset.mpr hu₁_sup)) (hne w u₁ hadj₁).symm
  have hnotnil_rev : ¬ c'.reverse.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_reverse]
    omega
  let u₂ := c'.reverse.snd
  have hadj₂ : G.Adj w u₂ := c'.reverse.adj_snd hnotnil_rev
  have hu₂_sup : u₂ ∈ c.support := by
    have h1 : u₂ ∈ c'.reverse.support := c'.reverse.getVert_mem_support 1
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
    exact (c.mem_support_rotate_iff w hw).mp h1
  have hu₂_lt : ht u₂ < ht w :=
    lt_of_le_of_ne (hw_max u₂ (List.mem_toFinset.mpr hu₂_sup)) (hne w u₂ hadj₂).symm
  have heq : u₁ = u₂ := huniq w u₁ u₂ hadj₁ hadj₂ hu₁_lt hu₂_lt
  have hnodup : c'.edges.Nodup := hc'.edges_nodup
  have hedges_ne : c'.edges ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [SimpleGraph.Walk.length_edges, List.length_nil] at h0
    omega
  have hrev_ne : c'.reverse.edges ≠ [] := by
    rw [SimpleGraph.Walk.edges_reverse]
    exact List.reverse_ne_nil_iff.mpr hedges_ne
  have hfirst_eq : c'.edges.head hedges_ne = s(w, u₁) := walk_edges_head c' hedges_ne
  have hlast_eq : c'.edges.getLast hedges_ne = s(u₂, w) := by
    have hrev_head : c'.reverse.edges.head hrev_ne = s(w, u₂) :=
      walk_edges_head c'.reverse hrev_ne
    have hget : c'.edges.getLast hedges_ne = c'.reverse.edges.head hrev_ne := by
      simp only [SimpleGraph.Walk.edges_reverse, List.head_reverse]
    rw [hget, hrev_head, Sym2.eq_swap]
  have hlen_edges : 2 ≤ c'.edges.length := by
    rw [SimpleGraph.Walk.length_edges]
    omega
  have hne_edges : c'.edges.head hedges_ne ≠ c'.edges.getLast hedges_ne :=
    head_ne_getLast_of_nodup hedges_ne hnodup hlen_edges
  apply hne_edges
  rw [hfirst_eq, hlast_eq, heq, Sym2.eq_swap]

/-! ### Canonical Binomial Tree `B_k` on `Finset (Fin k)` -/

/-- `u` is the parent of `v` in the `k`-dimensional Binomial tree `B_k`: `v` is obtained from `u`
by inserting an element `j : Fin k` strictly smaller than every element of `u`. -/
def IsBinomialParent {k : ℕ} (u v : Finset (Fin k)) : Prop :=
  ∃ j : Fin k, (∀ i ∈ u, j < i) ∧ v = insert j u

/-- Equivalence with erasing the minimum element of `v`. -/
theorem isBinomialParent_iff_erase_min' {k : ℕ} {u v : Finset (Fin k)} :
    IsBinomialParent u v ↔ ∃ hv : v.Nonempty, u = v.erase (v.min' hv) := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hv : (insert j u).Nonempty := ⟨j, Finset.mem_insert_self j u⟩
    have hmin : (insert j u).min' hv = j := by
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self j u)) ?_
      rw [Finset.le_min'_iff]
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiu
      · exact le_rfl
      · exact (hj i hiu).le
    have hjnot : j ∉ u := fun h ↦ lt_irrefl j (hj j h)
    refine ⟨hv, ?_⟩
    rw [hmin, Finset.erase_insert hjnot]
  · rintro ⟨hv, rfl⟩
    refine ⟨v.min' hv, ?_, (Finset.insert_erase (Finset.min'_mem v hv)).symm⟩
    intro i hi
    have hiv : i ∈ v := Finset.mem_of_mem_erase hi
    have hne : i ≠ v.min' hv := Finset.ne_of_mem_erase hi
    exact lt_of_le_of_ne (Finset.min'_le v i hiv) hne.symm

/-- A child in `B_k` has cardinality one greater than its parent. -/
theorem IsBinomialParent.card_eq {k : ℕ} {u v : Finset (Fin k)} (h : IsBinomialParent u v) :
    v.card = u.card + 1 := by
  obtain ⟨j, hj, rfl⟩ := h
  have hjnot : j ∉ u := fun hm ↦ lt_irrefl j (hj j hm)
  exact Finset.card_insert_of_notMem hjnot

/-- Parents in `B_k` are unique. -/
theorem IsBinomialParent.unique_parent {k : ℕ} {u₁ u₂ v : Finset (Fin k)}
    (h₁ : IsBinomialParent u₁ v) (h₂ : IsBinomialParent u₂ v) : u₁ = u₂ := by
  obtain ⟨hv₁, rfl⟩ := isBinomialParent_iff_erase_min'.mp h₁
  obtain ⟨hv₂, rfl⟩ := isBinomialParent_iff_erase_min'.mp h₂
  rfl

/-- A parent and child in `B_k` are distinct. -/
theorem IsBinomialParent.ne {k : ℕ} {u v : Finset (Fin k)} (h : IsBinomialParent u v) :
    u ≠ v := by
  intro heq
  have hcard := h.card_eq
  rw [heq] at hcard
  omega

/-- Every nonempty vertex of `B_k` has `S.erase (S.min' hS)` as its parent. -/
theorem isBinomialParent_erase_min' {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    IsBinomialParent (S.erase (S.min' hS)) S :=
  isBinomialParent_iff_erase_min'.mpr ⟨hS, rfl⟩

/-- Characterization of `IsBinomialParent`. -/
theorem isBinomialParent_iff {k : ℕ} {u v : Finset (Fin k)} :
    IsBinomialParent u v ↔ ∃ j : Fin k, (∀ i ∈ u, j < i) ∧ v = insert j u := by rfl

/-- Decidability of `IsBinomialParent`. -/
instance instDecidableRelIsBinomialParent (k : ℕ) :
    DecidableRel (@IsBinomialParent k) := fun u v ↦
  decidable_of_iff (∃ j : Fin k, (∀ i ∈ u, j < i) ∧ v = insert j u) isBinomialParent_iff.symm

/-- The `k`-dimensional Binomial tree `B_k`, with vertex set `Finset (Fin k)` and root `∅`. -/
def binomialTree (k : ℕ) : SimpleGraph (Finset (Fin k)) where
  Adj u v := IsBinomialParent u v ∨ IsBinomialParent v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> exact h.ne rfl⟩

/-- Characterization of adjacency in `binomialTree k`. -/
theorem binomialTree_adj_iff {k : ℕ} {u v : Finset (Fin k)} :
    (binomialTree k).Adj u v ↔ IsBinomialParent u v ∨ IsBinomialParent v u := by rfl

/-- Decidability of adjacency in `binomialTree k`. -/
instance instDecidableRelBinomialTreeAdj (k : ℕ) : DecidableRel (binomialTree k).Adj := by
  intro u v
  exact decidable_of_iff (IsBinomialParent u v ∨ IsBinomialParent v u) binomialTree_adj_iff.symm

/-- `B_k` has `2 ^ k` vertices (Fact 1.3, `main.tex:250`). -/
theorem card_binomialTree_vertices (k : ℕ) : Fintype.card (Finset (Fin k)) = 2 ^ k := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Any two adjacent vertices in `B_k` differ in cardinality by `1`. -/
theorem binomialTree_adj_card_ne {k : ℕ} {u v : Finset (Fin k)} (h : (binomialTree k).Adj u v) :
    u.card ≠ v.card := by
  rcases binomialTree_adj_iff.mp h with h | h <;> have := h.card_eq <;> omega

/-- If `u` is adjacent to `v` in `B_k` with `u.card < v.card`, then `u` is the parent of `v`. -/
theorem isBinomialParent_of_adj_of_card_lt {k : ℕ} {u v : Finset (Fin k)}
    (h : (binomialTree k).Adj u v) (hlt : u.card < v.card) : IsBinomialParent u v := by
  rcases binomialTree_adj_iff.mp h with h | h
  · exact h
  · have := h.card_eq
    omega

/-- Any walk in `B_k` changes cardinality by at most its length. -/
theorem binomialTree_card_sub_le_length {k : ℕ} {u v : Finset (Fin k)}
    (p : (binomialTree k).Walk u v) : v.card ≤ u.card + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p' ih =>
    have hstep : b.card ≤ a.card + 1 := by
      rcases binomialTree_adj_iff.mp hadj with h | h <;> have := h.card_eq <;> omega
    rw [SimpleGraph.Walk.length_cons]
    omega

/-! ### Downward-Closed Subtrees of `B_k` and Root Broadcast -/

/-- A subset `U ⊆ Finset (Fin k)` is a rooted subtree set of `B_k` if it contains `∅` and is
closed under taking parents. -/
structure IsRootedSubtreeSet {k : ℕ} (U : Set (Finset (Fin k))) : Prop where
  /-- The root `∅` lies in `U`. -/
  empty_mem : ∅ ∈ U
  /-- For every nonempty `S ∈ U`, its parent in `B_k` lies in `U`. -/
  erase_min'_mem : ∀ S ∈ U, ∀ hS : S.Nonempty, S.erase (S.min' hS) ∈ U

/-- `Set.univ` is a rooted subtree set of `B_k`. -/
theorem isRootedSubtreeSet_univ (k : ℕ) : IsRootedSubtreeSet (Set.univ : Set (Finset (Fin k))) where
  empty_mem := trivial
  erase_min'_mem _ _ _ := trivial

/-- Every vertex in a rooted subtree set `U` of `B_k` has a walk to `∅` of length `S.card` inside
`(binomialTree k).induce U`. -/
theorem IsRootedSubtreeSet.exists_walk_to_root {k : ℕ} {U : Set (Finset (Fin k))}
    (hU : IsRootedSubtreeSet U) (x : U) :
    ∃ p : ((binomialTree k).induce U).Walk ⟨∅, hU.empty_mem⟩ x, p.length = x.1.card := by
  obtain ⟨S, hS⟩ := x
  induction hcard : S.card generalizing S with
  | zero =>
    have hEq : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hEq
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let S' := S.erase (S.min' hne)
    have hS'U : S' ∈ U := hU.erase_min'_mem S hS hne
    have hcard' : S'.card = n := by
      have hp := isBinomialParent_erase_min' hne
      have hc := hp.card_eq
      change S.card = S'.card + 1 at hc
      omega
    obtain ⟨p, hp⟩ := ih S' hS'U hcard'
    have hadj : ((binomialTree k).induce U).Adj ⟨S', hS'U⟩ ⟨S, hS⟩ :=
      binomialTree_adj_iff.mpr (Or.inl (isBinomialParent_erase_min' hne))
    refine ⟨p.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hp]

/-- Any rooted subtree set `U` induces a tree inside `B_k`. -/
theorem IsRootedSubtreeSet.isTree {k : ℕ} {U : Set (Finset (Fin k))}
    (hU : IsRootedSubtreeSet U) : ((binomialTree k).induce U).IsTree := by
  have hconn : ((binomialTree k).induce U).Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨px, _⟩ := hU.exists_walk_to_root x
        obtain ⟨py, _⟩ := hU.exists_walk_to_root y
        exact ⟨px.reverse.append py⟩
      nonempty := ⟨⟨∅, hU.empty_mem⟩⟩ }
  refine ⟨hconn, ?_⟩
  refine isAcyclic_of_parent_height ((binomialTree k).induce U) (fun x ↦ x.1.card) ?_ ?_
  · intro u v hadj
    exact binomialTree_adj_card_ne hadj
  · intro w u₁ u₂ h₁ h₂ hlt₁ hlt₂
    have hp₁ := isBinomialParent_of_adj_of_card_lt h₁.symm hlt₁
    have hp₂ := isBinomialParent_of_adj_of_card_lt h₂.symm hlt₂
    exact Subtype.ext (hp₁.unique_parent hp₂)

/-- `binomialTree k` is a tree. -/
theorem binomialTree_isTree (k : ℕ) : (binomialTree k).IsTree := by
  have hconn : (binomialTree k).Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨px, _⟩ := (isRootedSubtreeSet_univ k).exists_walk_to_root ⟨x, trivial⟩
        obtain ⟨py, _⟩ := (isRootedSubtreeSet_univ k).exists_walk_to_root ⟨y, trivial⟩
        let e : (binomialTree k).induce (Set.univ : Set (Finset (Fin k))) →g binomialTree k :=
          (SimpleGraph.Embedding.induce Set.univ).toHom
        exact ⟨(px.reverse.append py).map e⟩
      nonempty := ⟨∅⟩ }
  refine ⟨hconn, ?_⟩
  refine isAcyclic_of_parent_height (binomialTree k) Finset.card ?_ ?_
  · intro u v hadj
    exact binomialTree_adj_card_ne hadj
  · intro w u₁ u₂ h₁ h₂ hlt₁ hlt₂
    exact (isBinomialParent_of_adj_of_card_lt h₁.symm hlt₁).unique_parent
      (isBinomialParent_of_adj_of_card_lt h₂.symm hlt₂)

/-- In any rooted subtree `(binomialTree k).induce U`, the distance from root `∅` to `S` equals
`S.card`. -/
theorem IsRootedSubtreeSet.dist_root {k : ℕ} {U : Set (Finset (Fin k))}
    (hU : IsRootedSubtreeSet U) (x : U) :
    ((binomialTree k).induce U).dist ⟨∅, hU.empty_mem⟩ x = x.1.card := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hU.exists_walk_to_root x
    exact (SimpleGraph.dist_le p).trans_eq hp
  · have hreach : ((binomialTree k).induce U).Reachable ⟨∅, hU.empty_mem⟩ x :=
      hU.isTree.connected ⟨∅, hU.empty_mem⟩ x
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hcard := binomialTree_card_sub_le_length
      (p.map (SimpleGraph.Embedding.induce U).toHom)
    change x.1.card ≤ (∅ : Finset (Fin k)).card +
        (p.map (SimpleGraph.Embedding.induce U).toHom).length at hcard
    rw [Finset.card_empty, zero_add, SimpleGraph.Walk.length_map, hp] at hcard
    exact hcard

/-- In `binomialTree k`, the distance from `∅` to `S` equals `S.card`. -/
theorem binomialTree_dist_empty {k : ℕ} (S : Finset (Fin k)) :
    (binomialTree k).dist ∅ S = S.card := by
  have h1 := (isRootedSubtreeSet_univ k).dist_root ⟨S, trivial⟩
  let e : (binomialTree k).induce (Set.univ : Set (Finset (Fin k))) ≃g binomialTree k :=
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [← h1]
  exact e.dist_eq ⟨∅, trivial⟩ ⟨S, trivial⟩

/-- Every rooted subtree `(binomialTree k).induce U` can broadcast from root `∅` in `k` rounds. -/
theorem IsRootedSubtreeSet.canBroadcastFromIn_root {k : ℕ} {U : Set (Finset (Fin k))}
    (hU : IsRootedSubtreeSet U) :
    CanBroadcastFromIn ((binomialTree k).induce U) ⟨∅, hU.empty_mem⟩ k := by
  classical
  let callFn : ℕ → U → Option U := fun r x ↦
    if hr : r < k then
      let j : Fin k := ⟨k - 1 - r, by omega⟩
      if hlt : ∀ i ∈ x.1, j < i then
        if hmem : insert j x.1 ∈ U then some ⟨insert j x.1, hmem⟩ else none
      else none
    else none
  let P : BroadcastProtocol ((binomialTree k).induce U) ⟨∅, hU.empty_mem⟩ :=
    { call := callFn
      adj_of_call := fun r u v h ↦ by
        simp only [callFn] at h
        split_ifs at h with hr hlt hmem
        cases h
        exact binomialTree_adj_iff.mpr (Or.inl ⟨⟨k - 1 - r, by omega⟩, hlt, rfl⟩) }
  have hinv : ∀ r ≤ k, ∀ x : U, (∀ i ∈ x.1, k - r ≤ i.val) → x ∈ P.informed r := by
    intro r
    induction r with
    | zero =>
      intro _ x hx
      have hemp : x.1 = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
        have h1 := hx i hi
        have h2 := i.isLt
        omega
      have hx_eq : x = ⟨∅, hU.empty_mem⟩ := Subtype.ext hemp
      subst hx_eq
      exact (P.mem_informed_zero_iff).mpr rfl
    | succ r ih =>
      intro hrk x hx
      let j : Fin k := ⟨k - 1 - r, by omega⟩
      by_cases hj : j ∈ x.1
      · have hne : x.1.Nonempty := ⟨j, hj⟩
        have hmin : x.1.min' hne = j := by
          refine le_antisymm (Finset.min'_le _ _ hj) ?_
          rw [Finset.le_min'_iff]
          intro i hi
          have hi_ge := hx i hi
          change k - 1 - r ≤ i.val
          omega
        let S' := x.1.erase j
        have hS'U : S' ∈ U := by
          have := hU.erase_min'_mem x.1 x.2 hne
          rwa [hmin] at this
        have hS'_ge : ∀ i ∈ S', k - r ≤ i.val := by
          intro i hi
          have hix := Finset.mem_of_mem_erase hi
          have hine := Finset.ne_of_mem_erase hi
          have hi_ge := hx i hix
          have hval_ne : i.val ≠ k - 1 - r := fun heq ↦ hine (Fin.ext heq)
          omega
        have hu_mem : (⟨S', hS'U⟩ : U) ∈ P.informed r :=
          ih (Nat.le_of_succ_le hrk) ⟨S', hS'U⟩ hS'_ge
        rw [P.mem_informed_succ_iff]
        refine Or.inr ⟨⟨S', hS'U⟩, hu_mem, ?_⟩
        have hr_lt : r < k := by omega
        have hlt_j : ∀ i ∈ S', j < i := by
          intro i hi
          have := hS'_ge i hi
          change k - 1 - r < i.val
          omega
        have hins : insert j S' = x.1 := Finset.insert_erase hj
        have hinsU : insert j S' ∈ U := hins ▸ x.2
        change callFn r ⟨S', hS'U⟩ = some x
        simp only [callFn, hr_lt, ↓reduceDIte]
        split_ifs with h1
        · exact congrArg some (Subtype.ext hins)
        · exact absurd hlt_j h1
      · rw [P.mem_informed_succ_iff]
        refine Or.inl (ih (Nat.le_of_succ_le hrk) x fun i hi ↦ ?_)
        have hi_ge := hx i hi
        have hine : i.val ≠ k - 1 - r := fun heq ↦ hj (by convert hi; exact Fin.ext heq.symm)
        omega
  exact canBroadcastFromIn_iff.mpr ⟨P, (P.completesIn_iff).mpr fun x ↦
    hinv k le_rfl x (fun _ _ ↦ by omega)⟩

/-- `B_k` broadcasts from root `∅` in `k` rounds. -/
theorem canBroadcastFromIn_binomialTree_empty (k : ℕ) :
    CanBroadcastFromIn (binomialTree k) ∅ k := by
  have h := (isRootedSubtreeSet_univ k).canBroadcastFromIn_root
  let e : (binomialTree k).induce (Set.univ : Set (Finset (Fin k))) ≃g binomialTree k :=
    { toFun := Subtype.val
      invFun := fun T ↦ ⟨T, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact h.iso e

/-- Exact root broadcast time `b(B_k, ∅) = k` (Fact 1.3, `main.tex:250`). -/
theorem broadcastTimeFrom_binomialTree_empty (k : ℕ) :
    broadcastTimeFrom (binomialTree k) ∅ = (k : ℕ∞) := by
  refine le_antisymm (broadcastTimeFrom_le_coe_iff.mpr (canBroadcastFromIn_binomialTree_empty k)) ?_
  have hclog := clog_le_broadcastTimeFrom (G := binomialTree k) (s := ∅)
  rw [card_binomialTree_vertices, Nat.clog_pow 2 k (by decide)] at hclog
  exact hclog

/-! ### Tree Prefix Invariant, Degree Lower Bound, and Converse Embedding (Fact 1.3) -/

/-- In any tree `T` rooted at `r`, the informed set after `q` rounds of a protocol from `r` is
ancestor-closed. -/
private theorem ancestor_mem_informed_of_isTree {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (P : BroadcastProtocol T r) :
    ∀ (q : ℕ) (v u : V), v ∈ P.informed q → hT.IsAncestor r u v → u ∈ P.informed q := by
  intro q
  induction q with
  | zero =>
    intro v u hv huv
    have hvr : v = r := (P.mem_informed_zero_iff).mp hv
    subst hvr
    have hu : u = v := (hT.isAncestor_root_iff).mp huv
    subst hu
    exact (P.mem_informed_zero_iff).mpr rfl
  | succ q ih =>
    intro v u hv huv
    rw [P.mem_informed_succ_iff] at hv ⊢
    rcases hv with hprev | ⟨w, hw, hwv⟩
    · exact Or.inl (ih v u hprev huv)
    · have hadj : T.Adj w v := P.adj_of_call q w v hwv
      rcases hT.adj_iff_isChild_or_isChild (o := r).mp hadj with hchild | hchild
      · have hv_ne : v ≠ r := hchild.ne_root
        have hpar : hT.treeParent r v = w := hT.isAncestor_treeParent_of_isChild hchild
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp huv with rfl | hanc
        · exact Or.inr ⟨w, hw, hwv⟩
        · rw [hpar] at hanc
          exact Or.inl (ih w u hw hanc)
      · exact Or.inl (ih w u hw (hT.isAncestor_trans huv hchild.isAncestor))

/-- In any tree `T`, a vertex `v ≠ r` informed for the first time at round `q + 1` must be called
by its unique tree parent `hT.treeParent r v`. -/
private theorem caller_eq_treeParent_of_first_round {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} (P : BroadcastProtocol T r) {q : ℕ} {v w : V}
    (hv_not : v ∉ P.informed q) (hw : w ∈ P.informed q) (hwv : P.call q w = some v) :
    w = hT.treeParent r v := by
  have hadj : T.Adj w v := P.adj_of_call q w v hwv
  rcases hT.adj_iff_isChild_or_isChild (o := r).mp hadj with hchild | hchild
  · exact (hT.isAncestor_treeParent_of_isChild hchild).symm
  · exfalso
    exact hv_not (ancestor_mem_informed_of_isTree hT P q w v hw hchild.isAncestor)

/-- In any finite tree `T`, broadcasting from root `r` in `t` rounds requires `deg_T(r) ≤ t`. -/
theorem degree_le_of_canBroadcastFromIn_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {r : V} {t : ℕ} (h : CanBroadcastFromIn T r t) :
    T.degree r ≤ t := by
  classical
  obtain ⟨P, hP⟩ := canBroadcastFromIn_iff.mp h
  have hP' : ∀ v, v ∈ P.informed t := (P.completesIn_iff).mp hP
  have hex : ∀ v, ∃ q, v ∈ P.informed q := fun v ↦ ⟨t, hP' v⟩
  let firstRound : V → ℕ := fun v ↦ Nat.find (hex v)
  have hfirst_le : ∀ v, firstRound v ≤ t := fun v ↦ Nat.find_min' (hex v) (hP' v)
  have hfirst_mem : ∀ v, v ∈ P.informed (firstRound v) := fun v ↦ Nat.find_spec (hex v)
  have hfirst_pos : ∀ v, v ≠ r → 0 < firstRound v := by
    intro v hv
    by_contra h0
    have hzero : firstRound v = 0 := by omega
    have hm := hfirst_mem v
    rw [hzero] at hm
    exact hv ((P.mem_informed_zero_iff).mp hm)
  have hcall_root : ∀ c ∈ T.neighborFinset r, P.call (firstRound c - 1) r = some c := by
    intro c hc
    have hadj : T.Adj r c := (T.mem_neighborFinset r c).mp hc
    have hne : c ≠ r := hadj.ne.symm
    have hpos : 0 < firstRound c := hfirst_pos c hne
    have hnot : c ∉ P.informed (firstRound c - 1) :=
      Nat.find_min (hex c) (Nat.sub_lt hpos Nat.zero_lt_one)
    have hmem : c ∈ P.informed ((firstRound c - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos]
      exact hfirst_mem c
    rw [P.mem_informed_succ_iff] at hmem
    rcases hmem with hprev | ⟨w, hw, hwc⟩
    · exact absurd hprev hnot
    · have hw_eq : w = hT.treeParent r c :=
        caller_eq_treeParent_of_first_round hT P hnot hw hwc
      have hchild : hT.IsChild r r c := ⟨hadj, hT.isAncestor_root r c⟩
      have hpar_eq : hT.treeParent r c = r := hT.isAncestor_treeParent_of_isChild hchild
      rw [hw_eq, hpar_eq] at hwc
      exact hwc
  let f : T.neighborFinset r → Fin t := fun c ↦
    ⟨firstRound c.1 - 1, by
      have hpos := hfirst_pos c.1 ((T.mem_neighborFinset r c.1).mp c.2).ne.symm
      have hle := hfirst_le c.1
      omega⟩
  have hfinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hround : firstRound c₁.1 - 1 = firstRound c₂.1 - 1 := congrArg Fin.val heq
    have h1 := hcall_root c₁.1 c₁.2
    have h2 := hcall_root c₂.1 c₂.2
    rw [hround] at h1
    have : some c₁.1 = some c₂.1 := h1.symm.trans h2
    exact Subtype.ext (Option.some.inj this)
  have hcard := Fintype.card_le_of_injective f hfinj
  simpa only [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin]
    using hcard

/-! ### Truncated Binomial Trees (Fact 1.3) -/

/-- Vertices of `B_k` at distance at most `m` from the root `∅`. -/
def truncatedBinomialSet (k m : ℕ) : Set (Finset (Fin k)) :=
  {S | S.card ≤ m}

/-- Membership characterization for `truncatedBinomialSet`. -/
theorem mem_truncatedBinomialSet_iff {k m : ℕ} {S : Finset (Fin k)} :
    S ∈ truncatedBinomialSet k m ↔ S.card ≤ m := by rfl

/-- Decidable membership in `truncatedBinomialSet`. -/
instance instDecidablePredTruncatedBinomialSet (k m : ℕ) :
    DecidablePred (· ∈ truncatedBinomialSet k m) :=
  fun S ↦ decidable_of_iff (S.card ≤ m) mem_truncatedBinomialSet_iff.symm

/-- `Fintype` instance on `truncatedBinomialSet k m`. -/
instance instFintypeTruncatedBinomialSet (k m : ℕ) :
    Fintype (truncatedBinomialSet k m) :=
  Subtype.fintype (· ∈ truncatedBinomialSet k m)

/-- `truncatedBinomialSet k m` is a rooted subtree set of `B_k`. -/
theorem isRootedSubtreeSet_truncatedBinomialSet (k m : ℕ) :
    IsRootedSubtreeSet (truncatedBinomialSet k m) where
  empty_mem := mem_truncatedBinomialSet_iff.mpr (by simp)
  erase_min'_mem S hS _ :=
    mem_truncatedBinomialSet_iff.mpr
      (Finset.card_erase_le.trans (mem_truncatedBinomialSet_iff.mp hS))

/-- The `k`-dimensional Binomial tree truncated at level `m` (`main.tex:250`). -/
def truncatedBinomialTree (k m : ℕ) : SimpleGraph (truncatedBinomialSet k m) :=
  (binomialTree k).induce (truncatedBinomialSet k m)

/-- `truncatedBinomialTree k m` is a tree. -/
theorem truncatedBinomialTree_isTree (k m : ℕ) : (truncatedBinomialTree k m).IsTree :=
  (isRootedSubtreeSet_truncatedBinomialSet k m).isTree

/-- Root vertex `∅` of `truncatedBinomialTree k m`. -/
def truncatedBinomialRoot (k m : ℕ) : truncatedBinomialSet k m :=
  ⟨∅, (isRootedSubtreeSet_truncatedBinomialSet k m).empty_mem⟩

/-- The truncated Binomial tree `B_k^{\le m}` has `∑_{i=0}^m C(k, i)` vertices
(Fact 1.3, `main.tex:250`). -/
theorem card_truncatedBinomialTree (k m : ℕ) :
    Fintype.card (truncatedBinomialSet k m) = ∑ i ∈ Finset.range (m + 1), k.choose i := by
  classical
  have hbij : Fintype.card (truncatedBinomialSet k m) =
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card ≤ m)).card := by
    rw [Fintype.card_subtype]
    congr 1
  rw [hbij]
  have hdisj :
      ((Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card ≤ m)) =
      (Finset.range (m + 1)).biUnion (fun i ↦ (Finset.univ : Finset (Fin k)).powersetCard i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle
      exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Nat.lt_succ_iff.mp hi
  rw [hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Every vertex of `truncatedBinomialTree k m` has distance at most `m` from the root
(Fact 1.3, `main.tex:250`). -/
theorem truncatedBinomialTree_dist_le (k m : ℕ) (x : truncatedBinomialSet k m) :
    (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) x ≤ m := by
  have hdist := (isRootedSubtreeSet_truncatedBinomialSet k m).dist_root x
  change (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) x = x.1.card at hdist
  rw [hdist]
  exact mem_truncatedBinomialSet_iff.mp x.2

/-- When `m ≤ k`, `truncatedBinomialTree k m` attains depth exactly `m`
(Fact 1.3, `main.tex:250`). -/
theorem exists_truncatedBinomialTree_dist_eq {k m : ℕ} (hmk : m ≤ k) :
    ∃ x : truncatedBinomialSet k m,
      (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) x = m := by
  let S : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i ↦ i.val < m)
  have hcard : S.card = m := by
    have hbij : S = (Finset.range m).attach.image
        (fun i ↦ (⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hmk⟩ : Fin k)) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj
        exact ⟨j.val, hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hmem : S ∈ truncatedBinomialSet k m := mem_truncatedBinomialSet_iff.mpr hcard.le
  refine ⟨⟨S, hmem⟩, ?_⟩
  have hdist := (isRootedSubtreeSet_truncatedBinomialSet k m).dist_root ⟨S, hmem⟩
  change (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) ⟨S, hmem⟩ = S.card at hdist
  rw [hdist, hcard]

/-- For `1 ≤ m`, the root broadcast time of `truncatedBinomialTree k m` is exactly `k`
(Fact 1.3, `main.tex:250`). -/
theorem broadcastTimeFrom_truncatedBinomialTree_root {k m : ℕ} (hm1 : 1 ≤ m) :
    broadcastTimeFrom (truncatedBinomialTree k m) (truncatedBinomialRoot k m) = (k : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [broadcastTimeFrom_le_coe_iff]
    exact (isRootedSubtreeSet_truncatedBinomialSet k m).canBroadcastFromIn_root
  · by_contra hlt
    have hle : broadcastTimeFrom (truncatedBinomialTree k m) (truncatedBinomialRoot k m) ≤
        ((k - 1 : ℕ) : ℕ∞) := by
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have hkzero : k = 0 := by omega
        subst hkzero
        exact hlt (bot_le)
      have hlt' : broadcastTimeFrom (truncatedBinomialTree k m) (truncatedBinomialRoot k m) <
          (k : ℕ∞) := lt_of_not_ge hlt
      obtain ⟨t, ht⟩ : ∃ t : ℕ, broadcastTimeFrom (truncatedBinomialTree k m)
          (truncatedBinomialRoot k m) = (t : ℕ∞) := by
        rcases eq_or_ne
            (broadcastTimeFrom (truncatedBinomialTree k m) (truncatedBinomialRoot k m)) ⊤ with
          htop | hne
        · rw [htop] at hlt'; exact absurd hlt' (not_lt_of_ge le_top)
        · exact ⟨(broadcastTimeFrom (truncatedBinomialTree k m)
            (truncatedBinomialRoot k m)).toNat, (ENat.natCast_toNat hne).symm⟩
      rw [ht] at hlt' ⊢
      have htlt : t < k := by exact_mod_cast hlt'
      exact_mod_cast (show t ≤ k - 1 by omega)
    have ht := broadcastTimeFrom_le_coe_iff.mp hle
    have hdeg := degree_le_of_canBroadcastFromIn_isTree (truncatedBinomialTree_isTree k m) ht
    have hkd : k ≤ (truncatedBinomialTree k m).degree (truncatedBinomialRoot k m) := by
      let f : Fin k → (truncatedBinomialTree k m).neighborFinset (truncatedBinomialRoot k m) :=
        fun j ↦ ⟨⟨{j}, mem_truncatedBinomialSet_iff.mpr (by simpa using hm1)⟩, by
          rw [SimpleGraph.mem_neighborFinset]
          exact binomialTree_adj_iff.mpr
            (Or.inl ⟨j, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩)⟩
      have hfinj : Function.Injective f := by
        intro j₁ j₂ heq
        have hset : ({j₁} : Finset (Fin k)) = {j₂} := congrArg (fun z ↦ z.1.1) heq
        exact Finset.singleton_injective hset
      have hcard := Fintype.card_le_of_injective f hfinj
      simpa only [Fintype.card_fin, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
        using hcard
    have hkpos : 1 ≤ k := by
      by_contra hk0
      have hkzero : k = 0 := by omega
      subst hkzero
      exact hlt (bot_le)
    omega

/-! ### Broadcast Tree Extraction and Rooted Embedding into `B_k` (Converse of Fact 1.3) -/

/-- Every finite-round broadcast protocol from `s` in `G` induces a spanning broadcast tree
`T ≤ G` rooted at `s` with the same broadcast time (`main.tex:544`). -/
theorem exists_spanningTree_canBroadcastFromIn {V : Type*} {G : SimpleGraph V} {s : V} {k : ℕ}
    (h : CanBroadcastFromIn G s k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ CanBroadcastFromIn T s k := by
  classical
  obtain ⟨P, hP⟩ := canBroadcastFromIn_iff.mp h
  have hP' : ∀ v, v ∈ P.informed k := (P.completesIn_iff).mp hP
  have hex : ∀ v, ∃ q, v ∈ P.informed q := fun v ↦ ⟨k, hP' v⟩
  let firstRound : V → ℕ := fun v ↦ Nat.find (hex v)
  have hfirst_le : ∀ v, firstRound v ≤ k := fun v ↦ Nat.find_min' (hex v) (hP' v)
  have hfirst_mem : ∀ v, v ∈ P.informed (firstRound v) := fun v ↦ Nat.find_spec (hex v)
  have hfirst_zero_iff : ∀ v, firstRound v = 0 ↔ v = s := by
    intro v
    constructor
    · intro h0
      have hm := hfirst_mem v
      rw [h0] at hm
      exact (P.mem_informed_zero_iff).mp hm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero
        (Nat.find_min' (hex v) ((P.mem_informed_zero_iff).mpr rfl))
  have hex_caller : ∀ v, v ≠ s →
      ∃ u ∈ P.informed (firstRound v - 1), P.call (firstRound v - 1) u = some v := by
    intro v hv
    have hpos : 0 < firstRound v := Nat.pos_of_ne_zero (fun h0 ↦ hv ((hfirst_zero_iff v).mp h0))
    have hnot : v ∉ P.informed (firstRound v - 1) :=
      Nat.find_min (hex v) (Nat.sub_lt hpos Nat.zero_lt_one)
    have hmem : v ∈ P.informed ((firstRound v - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos]
      exact hfirst_mem v
    rw [P.mem_informed_succ_iff] at hmem
    rcases hmem with hprev | ⟨u, hu, huv⟩
    · exact absurd hprev hnot
    · exact ⟨u, hu, huv⟩
  let caller : ∀ v, v ≠ s → V := fun v hv ↦ Classical.choose (hex_caller v hv)
  have hcaller_mem : ∀ v (hv : v ≠ s), caller v hv ∈ P.informed (firstRound v - 1) :=
    fun v hv ↦ (Classical.choose_spec (hex_caller v hv)).1
  have hcaller_call : ∀ v (hv : v ≠ s), P.call (firstRound v - 1) (caller v hv) = some v :=
    fun v hv ↦ (Classical.choose_spec (hex_caller v hv)).2
  have hcaller_lt : ∀ v (hv : v ≠ s), firstRound (caller v hv) < firstRound v := by
    intro v hv
    have hpos : 0 < firstRound v := Nat.pos_of_ne_zero (fun h0 ↦ hv ((hfirst_zero_iff v).mp h0))
    have hle : firstRound (caller v hv) ≤ firstRound v - 1 :=
      Nat.find_min' (hex (caller v hv)) (hcaller_mem v hv)
    omega
  have hcaller_adj : ∀ v (hv : v ≠ s), G.Adj (caller v hv) v :=
    fun v hv ↦ P.adj_of_call (firstRound v - 1) (caller v hv) v (hcaller_call v hv)
  let T : SimpleGraph V :=
    { Adj := fun u v ↦ (∃ hu : u ≠ s, caller u hu = v) ∨ (∃ hv : v ≠ s, caller v hv = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
          have hlt := hcaller_lt u hu <;> rw [heq] at hlt <;> omega⟩ }
  have hTG : T ≤ G := by
    intro u v h
    rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hcaller_adj u hu).symm
    · exact hcaller_adj v hv
  have hreach_s : ∀ v : V, T.Reachable s v := by
    intro v
    induction hr : firstRound v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hv : v = s
      · subst hv; exact SimpleGraph.Reachable.refl v
      · have hlt : firstRound (caller v hv) < n := hr ▸ hcaller_lt v hv
        have hr_c : T.Reachable s (caller v hv) :=
          ih (firstRound (caller v hv)) hlt (caller v hv) rfl
        have hadj : T.Adj (caller v hv) v := Or.inr ⟨hv, rfl⟩
        exact hr_c.trans hadj.reachable
  have hT_tree : T.IsTree := by
    have hconn : T.Connected :=
      { preconnected := fun u v ↦ (hreach_s u).symm.trans (hreach_s v)
        nonempty := ⟨s⟩ }
    refine ⟨hconn, ?_⟩
    refine isAcyclic_of_parent_height T firstRound ?_ ?_
    · intro u v h
      rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact (hcaller_lt u hu).ne'
      · exact (hcaller_lt v hv).ne
    · intro w u₁ u₂ h₁ h₂ hlt₁ hlt₂
      have hw₁ : ∃ hw : w ≠ s, caller w hw = u₁ := by
        rcases h₁ with h | ⟨hu₁, rfl⟩
        · exact h
        · have := hcaller_lt u₁ hu₁; omega
      have hw₂ : ∃ hw : w ≠ s, caller w hw = u₂ := by
        rcases h₂ with h | ⟨hu₂, rfl⟩
        · exact h
        · have := hcaller_lt u₂ hu₂; omega
      obtain ⟨hw, rfl⟩ := hw₁
      obtain ⟨_, rfl⟩ := hw₂
      rfl
  let callT : ℕ → V → Option V := fun r u ↦
    match P.call r u with
    | none => none
    | some v => if hv : v ≠ s then if caller v hv = u ∧ firstRound v = r + 1 then some v else none
                else none
  let PT : BroadcastProtocol T s :=
    { call := callT
      adj_of_call := fun r u v h ↦ by
        simp only [callT] at h
        cases hcall : P.call r u with
        | none => simp [hcall] at h
        | some w =>
          simp only [hcall] at h
          split_ifs at h with hw hcond
          cases h
          exact Or.inr ⟨hw, hcond.1⟩ }
  have hPT_inv : ∀ v : V, v ∈ PT.informed (firstRound v) := by
    intro v
    induction hr : firstRound v using Nat.strong_induction_on generalizing v with
    | ind n ih =>
      by_cases hv : v = s
      · subst hv
        exact PT.self_mem_informed _
      · have hpos : 0 < firstRound v := Nat.pos_of_ne_zero (fun h0 ↦ hv ((hfirst_zero_iff v).mp h0))
        have hlt : firstRound (caller v hv) < n := hr ▸ hcaller_lt v hv
        have hc_mem : caller v hv ∈ PT.informed (firstRound (caller v hv)) :=
          ih (firstRound (caller v hv)) hlt (caller v hv) rfl
        have hc_le : firstRound (caller v hv) ≤ firstRound v - 1 := by
          have := hcaller_lt v hv; omega
        have hc_mem' : caller v hv ∈ PT.informed (firstRound v - 1) :=
          PT.informed_mono hc_le hc_mem
        rw [← hr, ← Nat.sub_add_cancel hpos, PT.mem_informed_succ_iff]
        refine Or.inr ⟨caller v hv, hc_mem', ?_⟩
        simp only [PT, callT, hcaller_call v hv, Nat.sub_add_cancel hpos, and_self, ↓reduceIte]
        split_ifs with hne
        · rfl
        · exact absurd hv hne
  exact ⟨T, hTG, hT_tree, canBroadcastFromIn_iff.mpr
    ⟨PT, (PT.completesIn_iff).mpr fun v ↦ PT.informed_mono (hfirst_le v) (hPT_inv v)⟩⟩

/-- Converse of Fact 1.3 (`main.tex:250-251`): any tree `T` with `b(T, r) ≤ k` embeds into the
`k`-dimensional Binomial tree `B_k` as a rooted subtree sending `r` to `∅` and preserving distances
from the root. -/
theorem exists_rooted_embedding_binomialTree_of_canBroadcastFromIn {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {k : ℕ} (h : CanBroadcastFromIn T r k) :
    ∃ f : T ↪g binomialTree k,
      f r = ∅ ∧ IsRootedSubtreeSet (Set.range f) ∧ ∀ v : V, (f v).card = T.dist r v := by
  classical
  obtain ⟨P, hP⟩ := canBroadcastFromIn_iff.mp h
  have hP' : ∀ v, v ∈ P.informed k := (P.completesIn_iff).mp hP
  have hex : ∀ v, ∃ q, v ∈ P.informed q := fun v ↦ ⟨k, hP' v⟩
  let firstRound : V → ℕ := fun v ↦ Nat.find (hex v)
  have hfirst_le : ∀ v, firstRound v ≤ k := fun v ↦ Nat.find_min' (hex v) (hP' v)
  have hfirst_mem : ∀ v, v ∈ P.informed (firstRound v) := fun v ↦ Nat.find_spec (hex v)
  have hfirst_zero_iff : ∀ v, firstRound v = 0 ↔ v = r := by
    intro v
    constructor
    · intro h0
      have hm := hfirst_mem v
      rw [h0] at hm
      exact (P.mem_informed_zero_iff).mp hm
    · rintro rfl
      exact Nat.eq_zero_of_le_zero
        (Nat.find_min' (hex v) ((P.mem_informed_zero_iff).mpr rfl))
  have hfirst_pos : ∀ v, v ≠ r → 0 < firstRound v := fun v hv ↦
    Nat.pos_of_ne_zero (fun h0 ↦ hv ((hfirst_zero_iff v).mp h0))
  have hparent_call : ∀ v, v ≠ r →
      P.call (firstRound v - 1) (hT.treeParent r v) = some v ∧
      firstRound (hT.treeParent r v) < firstRound v := by
    intro v hv
    have hpos := hfirst_pos v hv
    have hnot : v ∉ P.informed (firstRound v - 1) :=
      Nat.find_min (hex v) (Nat.sub_lt hpos Nat.zero_lt_one)
    have hmem : v ∈ P.informed ((firstRound v - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos]; exact hfirst_mem v
    rw [P.mem_informed_succ_iff] at hmem
    rcases hmem with hprev | ⟨w, hw, hwv⟩
    · exact absurd hprev hnot
    · have hw_eq := caller_eq_treeParent_of_first_round hT P hnot hw hwv
      subst hw_eq
      refine ⟨hwv, ?_⟩
      have hle : firstRound (hT.treeParent r v) ≤ firstRound v - 1 :=
        Nat.find_min' (hex (hT.treeParent r v)) hw
      omega
  have hfirst_strict : ∀ u v, hT.IsAncestor r u v → u ≠ v → firstRound u < firstRound v := by
    intro u v
    induction hd : T.dist r v generalizing v with
    | zero =>
      intro huv hne
      have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp hd).symm
      subst hvr
      exact absurd (hT.isAncestor_root_iff.mp huv) hne
    | succ d ih =>
      intro huv hne
      have hv_ne : v ≠ r := by
        intro hvr; subst hvr; simp at hd
      have hpar_dist : T.dist r (hT.treeParent r v) = d := by
        have hlen := hT.vertexLength_treeParent_add_one hv_ne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
        omega
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp huv with rfl | hanc
      · exact absurd rfl hne
      · by_cases hup : u = hT.treeParent r v
        · subst hup
          exact (hparent_call v hv_ne).2
        · exact (ih (hT.treeParent r v) hpar_dist hanc hup).trans (hparent_call v hv_ne).2
  let elemOf : ∀ w, w ≠ r → Fin k := fun w hw ↦
    ⟨k - firstRound w, by
      have hpos := hfirst_pos w hw
      have hle := hfirst_le w
      omega⟩
  let emb : V → Finset (Fin k) := fun v ↦
    (hT.uniquePath r v).support.toFinset.attach.biUnion fun w ↦
      if hw : w.1 = r then ∅ else {elemOf w.1 hw}
  have hmem_emb : ∀ v (j : Fin k), j ∈ emb v ↔
      ∃ w, w ∈ (hT.uniquePath r v).support ∧ ∃ hw : w ≠ r, elemOf w hw = j := by
    intro v j
    simp only [emb, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      List.mem_toFinset]
    constructor
    · rintro ⟨w, hw_sup, hj⟩
      split_ifs at hj with hwr
      · simp at hj
      · exact ⟨w, hw_sup, hwr, (Finset.mem_singleton.mp hj).symm⟩
    · rintro ⟨w, hw_sup, hwr, rfl⟩
      refine ⟨w, hw_sup, ?_⟩
      simp only [hwr, ↓reduceDIte, Finset.mem_singleton]
  have hemb_root : emb r = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
    obtain ⟨w, hw_sup, hwr, _⟩ := (hmem_emb r j).mp hj
    have hanc : hT.IsAncestor r w r := hw_sup
    exact hwr (hT.isAncestor_root_iff.mp hanc)
  have hemb_step : ∀ v (hv : v ≠ r),
      (∀ i ∈ emb (hT.treeParent r v), elemOf v hv < i) ∧
      emb v = insert (elemOf v hv) (emb (hT.treeParent r v)) := by
    intro v hv
    constructor
    · intro i hi
      obtain ⟨w, hw_sup, hwr, rfl⟩ := (hmem_emb _ i).mp hi
      have hanc : hT.IsAncestor r w v :=
        (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv).mpr (Or.inr hw_sup)
      have hw_ne_v : w ≠ v := by
        intro heq
        subst heq
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hw_sup
          (fun hEq ↦ (hT.adj_treeParent hv).ne hEq.symm)
        have hlen := hT.vertexLength_treeParent_add_one hv
        omega
      have hlt := hfirst_strict w v hanc hw_ne_v
      have hle_v := hfirst_le v
      change k - firstRound v < k - firstRound w
      omega
    · ext j
      rw [Finset.mem_insert, hmem_emb, hmem_emb]
      constructor
      · rintro ⟨w, hw_sup, hwr, rfl⟩
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv).mp hw_sup with rfl | hanc
        · exact Or.inl rfl
        · exact Or.inr ⟨w, hanc, hwr, rfl⟩
      · rintro (rfl | ⟨w, hw_sup, hwr, rfl⟩)
        · exact ⟨v, hT.isAncestor_refl r v, hv, rfl⟩
        · exact ⟨w, (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv).mpr (Or.inr hw_sup),
            hwr, rfl⟩
  have hemb_parent : ∀ v (hv : v ≠ r), IsBinomialParent (emb (hT.treeParent r v)) (emb v) :=
    fun v hv ↦ ⟨elemOf v hv, hemb_step v hv⟩
  have hemb_card : ∀ v : V, (emb v).card = T.dist r v := by
    intro v
    induction hd : T.dist r v generalizing v with
    | zero =>
      have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp hd).symm
      subst hvr
      rw [hemb_root, Finset.card_empty]
    | succ d ih =>
      have hv_ne : v ≠ r := by intro hvr; subst hvr; simp at hd
      have hpar_dist : T.dist r (hT.treeParent r v) = d := by
        have hlen := hT.vertexLength_treeParent_add_one hv_ne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
        omega
      rw [(hemb_parent v hv_ne).card_eq, ih (hT.treeParent r v) hpar_dist]
  have hemb_inj : Function.Injective emb := by
    intro u v heq
    have hdist_eq : T.dist r u = T.dist r v := by
      rw [← hemb_card u, ← hemb_card v, heq]
    induction hd : T.dist r u generalizing u v with
    | zero =>
      have hur : u = r := (hT.connected.dist_eq_zero_iff.mp hd).symm
      have hvr : v = r := (hT.connected.dist_eq_zero_iff.mp (hdist_eq.symm.trans hd)).symm
      exact hur.trans hvr.symm
    | succ d ih =>
      have hu_ne : u ≠ r := by
        intro hur; rw [hur, SimpleGraph.dist_self] at hd; omega
      have hv_ne : v ≠ r := by
        intro hvr; rw [hvr, SimpleGraph.dist_self] at hdist_eq; omega
      have hpu := hemb_parent u hu_ne
      have hpv := hemb_parent v hv_ne
      rw [heq] at hpu
      have hpar_emb : emb (hT.treeParent r u) = emb (hT.treeParent r v) :=
        hpu.unique_parent hpv
      have hpar_dist : T.dist r (hT.treeParent r u) = d := by
        have hlen := hT.vertexLength_treeParent_add_one hu_ne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
        omega
      have hpar_dist_v : T.dist r (hT.treeParent r v) = d := by
        have hlen := hT.vertexLength_treeParent_add_one hv_ne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
        omega
      have hpar_eq : hT.treeParent r u = hT.treeParent r v :=
        ih (u := hT.treeParent r u) (v := hT.treeParent r v)
          hpar_emb (hpar_dist.trans hpar_dist_v.symm) hpar_dist
      have hne_u : (emb u).Nonempty := Finset.card_pos.mp (by rw [hemb_card u]; omega)
      have hne_v : (emb v).Nonempty := heq ▸ hne_u
      have hmin_u : (emb u).min' hne_u = elemOf u hu_ne := by
        obtain ⟨hlt, hins⟩ := hemb_step u hu_ne
        refine le_antisymm (Finset.min'_le _ _ (by rw [hins]; exact Finset.mem_insert_self _ _)) ?_
        rw [Finset.le_min'_iff]
        intro i hi
        rw [hins, Finset.mem_insert] at hi
        rcases hi with rfl | him
        · exact le_rfl
        · exact (hlt i him).le
      have hmin_v : (emb v).min' hne_v = elemOf v hv_ne := by
        obtain ⟨hlt, hins⟩ := hemb_step v hv_ne
        refine le_antisymm (Finset.min'_le _ _ (by rw [hins]; exact Finset.mem_insert_self _ _)) ?_
        rw [Finset.le_min'_iff]
        intro i hi
        rw [hins, Finset.mem_insert] at hi
        rcases hi with rfl | him
        · exact le_rfl
        · exact (hlt i him).le
      have helem_eq : elemOf u hu_ne = elemOf v hv_ne := by
        rw [← hmin_u, ← hmin_v]
        congr 1
      have hround_eq : firstRound u = firstRound v := by
        have hv_val : k - firstRound u = k - firstRound v := congrArg Fin.val helem_eq
        have hle_u := hfirst_le u
        have hle_v := hfirst_le v
        omega
      have hcall_u := (hparent_call u hu_ne).1
      have hcall_v := (hparent_call v hv_ne).1
      rw [hpar_eq, hround_eq] at hcall_u
      exact Option.some.inj (hcall_u.symm.trans hcall_v)
  have hmap_rel : ∀ {u v : V}, (binomialTree k).Adj (emb u) (emb v) ↔ T.Adj u v := by
    intro u v
    constructor
    · intro hadj
      rcases binomialTree_adj_iff.mp hadj with hp | hp
      · have hv_ne : v ≠ r := by
          intro hvr; subst hvr; rw [hemb_root] at hp
          have := hp.card_eq; simp at this
        have hpar_eq : emb u = emb (hT.treeParent r v) := hp.unique_parent (hemb_parent v hv_ne)
        have hu_eq : u = hT.treeParent r v := hemb_inj hpar_eq
        rw [hu_eq]
        exact hT.adj_treeParent hv_ne
      · have hu_ne : u ≠ r := by
          intro hur; subst hur; rw [hemb_root] at hp
          have := hp.card_eq; simp at this
        have hpar_eq : emb v = emb (hT.treeParent r u) := hp.unique_parent (hemb_parent u hu_ne)
        have hv_eq : v = hT.treeParent r u := hemb_inj hpar_eq
        rw [hv_eq]
        exact (hT.adj_treeParent hu_ne).symm
    · intro hadj
      rcases hT.adj_iff_isChild_or_isChild (o := r).mp hadj with hchild | hchild
      · have hv_ne := hchild.ne_root
        have hpar := hT.isAncestor_treeParent_of_isChild hchild
        rw [← hpar]
        exact binomialTree_adj_iff.mpr (Or.inl (hemb_parent v hv_ne))
      · have hu_ne := hchild.ne_root
        have hpar := hT.isAncestor_treeParent_of_isChild hchild
        rw [← hpar]
        exact binomialTree_adj_iff.mpr (Or.inr (hemb_parent u hu_ne))
  have hrange : IsRootedSubtreeSet (Set.range emb) :=
    { empty_mem := ⟨r, hemb_root⟩
      erase_min'_mem := by
        rintro _ ⟨v, rfl⟩ hne
        have hv_ne : v ≠ r := by
          intro hvr; subst hvr; rw [hemb_root] at hne; exact Finset.not_nonempty_empty hne
        have hp := hemb_parent v hv_ne
        obtain ⟨_, heq⟩ := isBinomialParent_iff_erase_min'.mp hp
        exact ⟨hT.treeParent r v, heq⟩ }
  exact ⟨⟨⟨emb, hemb_inj⟩, hmap_rel⟩, hemb_root, hrange, hemb_card⟩

/-- Combined statement of **Fact 1.3** (`basic-fact`, `main.tex:249-251`). -/
theorem fact_binomial_tree_properties (k : ℕ) :
    Fintype.card (Finset (Fin k)) = 2 ^ k ∧
    broadcastTimeFrom (binomialTree k) ∅ = (k : ℕ∞) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      Fintype.card (truncatedBinomialSet k m) = ∑ i ∈ Finset.range (m + 1), k.choose i ∧
      (∀ x, (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) x ≤ m) ∧
      (∃ x, (truncatedBinomialTree k m).dist (truncatedBinomialRoot k m) x = m) ∧
      broadcastTimeFrom (truncatedBinomialTree k m) (truncatedBinomialRoot k m) = (k : ℕ∞)) :=
  ⟨card_binomialTree_vertices k, broadcastTimeFrom_binomialTree_empty k, fun m hm1 hmk ↦
    ⟨card_truncatedBinomialTree k m, truncatedBinomialTree_dist_le k m,
      exists_truncatedBinomialTree_dist_eq hmk, broadcastTimeFrom_truncatedBinomialTree_root hm1⟩⟩

/-! ### Involution Symmetry and Degree Distribution of `B_k` -/

/-- The last coordinate `k - 1` of `Fin k` for `1 ≤ k`. -/
def lastFin {k : ℕ} (hk : 1 ≤ k) : Fin k := ⟨k - 1, by omega⟩

/-- Value of `lastFin hk`. -/
@[simp]
theorem lastFin_val {k : ℕ} (hk : 1 ≤ k) : (lastFin hk).val = k - 1 := by rfl

/-- Toggling membership of the last element `k - 1` in `S : Finset (Fin k)`. -/
def toggleLast {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k)) : Finset (Fin k) :=
  symmDiff S {lastFin hk}

/-- `toggleLast` is an involution. -/
theorem toggleLast_involutive {k : ℕ} (hk : 1 ≤ k) : Function.Involutive (toggleLast hk) := by
  intro S
  simp only [toggleLast, symmDiff_symmDiff_cancel_right]

/-- `toggleLast` swaps `∅` and `{lastFin hk}`. -/
@[simp]
theorem toggleLast_empty {k : ℕ} (hk : 1 ≤ k) : toggleLast hk ∅ = {lastFin hk} := by
  simp [toggleLast]

/-- `toggleLast` sends `{lastFin hk}` to `∅`. -/
@[simp]
theorem toggleLast_singleton_last {k : ℕ} (hk : 1 ≤ k) : toggleLast hk {lastFin hk} = ∅ := by
  simp [toggleLast]

/-- `toggleLast` is a graph automorphism of `binomialTree k` swapping `∅` and `{k - 1}`. -/
def binomialTreeSwapLast {k : ℕ} (hk : 1 ≤ k) : binomialTree k ≃g binomialTree k where
  toFun := toggleLast hk
  invFun := toggleLast hk
  left_inv := toggleLast_involutive hk
  right_inv := toggleLast_involutive hk
  map_rel_iff' := by
    have haux : ∀ {u v : Finset (Fin k)}, IsBinomialParent u v →
        (binomialTree k).Adj (toggleLast hk u) (toggleLast hk v) := by
      rintro u v ⟨j, hj, rfl⟩
      by_cases hjlast : j = lastFin hk
      · subst hjlast
        have hu_empty : u = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
          have hlt := hj i hi
          have hi_lt := i.isLt
          change k - 1 < i.val at hlt
          omega
        subst hu_empty
        rw [toggleLast_empty]
        have hins_eq : insert (lastFin hk) ∅ = ({lastFin hk} : Finset (Fin k)) := rfl
        rw [hins_eq, toggleLast_singleton_last]
        exact binomialTree_adj_iff.mpr
          (Or.inr ⟨lastFin hk, fun _ h ↦ absurd h (Finset.notMem_empty _), rfl⟩)
      · have hj_lt : j < lastFin hk :=
          lt_of_le_of_ne (show j.val ≤ k - 1 by omega) hjlast
        refine binomialTree_adj_iff.mpr (Or.inl ⟨j, ?_, ?_⟩)
        · intro i hi
          rw [toggleLast, Finset.mem_symmDiff] at hi
          rcases hi with ⟨hiu, _⟩ | ⟨hil, _⟩
          · exact hj i hiu
          · rw [Finset.mem_singleton.mp hil]
            exact hj_lt
        · ext x
          simp only [toggleLast, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx : x = j
          · subst hx
            have hjnot : x ∉ u := fun h ↦ lt_irrefl x (hj x h)
            simp [hjlast, hjnot]
          · simp [hx]
    intro u v
    constructor
    · intro h
      have h' : (binomialTree k).Adj (toggleLast hk (toggleLast hk u))
          (toggleLast hk (toggleLast hk v)) := by
        rcases binomialTree_adj_iff.mp h with hp | hp
        · exact haux hp
        · exact (haux hp).symm
      rwa [toggleLast_involutive hk u, toggleLast_involutive hk v] at h'
    · intro h
      rcases binomialTree_adj_iff.mp h with hp | hp
      · exact haux hp
      · exact (haux hp).symm

/-- Every rooted subtree `U` of `B_k` containing both `∅` and `{k - 1}` can broadcast from
`{k - 1}` in `k` rounds (via the involution symmetry of `B_k`, `main.tex:630`). -/
theorem IsRootedSubtreeSet.canBroadcastFromIn_singleton_last {k : ℕ} (hk : 1 ≤ k)
    {U : Set (Finset (Fin k))} (hU : IsRootedSubtreeSet U) (hlast : {lastFin hk} ∈ U) :
    CanBroadcastFromIn ((binomialTree k).induce U) ⟨{lastFin hk}, hlast⟩ k := by
  let V : Set (Finset (Fin k)) := toggleLast hk '' U
  have hV : IsRootedSubtreeSet V :=
    { empty_mem := ⟨{lastFin hk}, hlast, toggleLast_singleton_last hk⟩
      erase_min'_mem := by
        rintro S ⟨T, hTU, rfl⟩ hS
        by_cases hT : T = ∅
        · subst hT
          have hmin : (toggleLast hk ∅).min' hS = lastFin hk := by
            simp [toggleLast_empty]
          rw [hmin, toggleLast_empty, Finset.erase_singleton]
          exact ⟨{lastFin hk}, hlast, toggleLast_singleton_last hk⟩
        · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
          by_cases hTl : T = {lastFin hk}
          · subst hTl
            rw [toggleLast_singleton_last] at hS
            exact absurd hS Finset.not_nonempty_empty
          · have hex : ∃ i ∈ T, i < lastFin hk := by
              by_contra hall
              push Not at hall
              have hsub : T ⊆ {lastFin hk} := by
                intro i hi
                have hge := hall i hi
                have hle : i ≤ lastFin hk := show i.val ≤ k - 1 by omega
                exact Finset.mem_singleton.mpr (le_antisymm hle hge)
              have heq : T = {lastFin hk} := by
                refine Finset.Subset.antisymm hsub ?_
                intro x hx
                rw [Finset.mem_singleton.mp hx]
                obtain ⟨y, hy⟩ := hTne
                have hy_eq := Finset.mem_singleton.mp (hsub hy)
                exact hy_eq ▸ hy
              exact hTl heq
            obtain ⟨i₀, hi₀T, hi₀lt⟩ := hex
            have hminT_lt : T.min' hTne < lastFin hk :=
              lt_of_le_of_lt (Finset.min'_le T i₀ hi₀T) hi₀lt
            have hmin_eq : (toggleLast hk T).min' hS = T.min' hTne := by
              have hmem_m : T.min' hTne ∈ toggleLast hk T := by
                rw [toggleLast, Finset.mem_symmDiff]
                exact Or.inl ⟨Finset.min'_mem T hTne, by simp [hminT_lt.ne]⟩
              refine le_antisymm (Finset.min'_le _ _ hmem_m) ?_
              rw [Finset.le_min'_iff]
              intro y hy
              rw [toggleLast, Finset.mem_symmDiff] at hy
              rcases hy with ⟨hyT, _⟩ | ⟨hyl, _⟩
              · exact Finset.min'_le T y hyT
              · rw [Finset.mem_singleton.mp hyl]
                exact hminT_lt.le
            refine ⟨T.erase (T.min' hTne), hU.erase_min'_mem T hTU hTne, ?_⟩
            rw [hmin_eq]
            ext x
            simp only [toggleLast, Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
            by_cases hx : x = T.min' hTne
            · subst hx
              simp [hminT_lt.ne]
            · simp [hx] }
  have hbV := hV.canBroadcastFromIn_root
  let e : (binomialTree k).induce V ≃g (binomialTree k).induce U :=
    { toFun := fun x ↦ ⟨toggleLast hk x.1, by
        obtain ⟨T, hTU, hT⟩ := x.2
        rw [← hT, toggleLast_involutive hk T]
        exact hTU⟩
      invFun := fun y ↦ ⟨toggleLast hk y.1, ⟨y.1, y.2, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (toggleLast_involutive hk x.1)
      right_inv := fun y ↦ Subtype.ext (toggleLast_involutive hk y.1)
      map_rel_iff' := by
        intro x y
        exact (binomialTreeSwapLast hk).map_rel_iff }
  have hbU := hbV.iso e
  have he_root : e ⟨∅, hV.empty_mem⟩ = ⟨{lastFin hk}, hlast⟩ := Subtype.ext (toggleLast_empty hk)
  rwa [he_root] at hbU

/-- The degree of the root `∅` in `binomialTree k` is `k`. -/
theorem binomialTree_degree_empty (k : ℕ) : (binomialTree k).degree ∅ = k := by
  have hnb : (binomialTree k).neighborFinset ∅ =
      (Finset.univ : Finset (Fin k)).image (fun j ↦ ({j} : Finset (Fin k))) := by
    ext S
    simp only [SimpleGraph.mem_neighborFinset, binomialTree_adj_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, hemp⟩)
      · exact ⟨j, by simp⟩
      · exact absurd (Finset.insert_nonempty j S) (hemp ▸ Finset.not_nonempty_empty)
    · rintro ⟨j, rfl⟩
      exact Or.inl ⟨j, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]

/-- For every nonempty vertex `S` of `binomialTree k`, its degree equals `(S.min' hS).val + 1`. -/
theorem binomialTree_degree_nonempty {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    (binomialTree k).degree S = (S.min' hS).val + 1 := by
  let m := S.min' hS
  let parent : Finset (Fin k) := S.erase m
  let children : Finset (Finset (Fin k)) :=
    ((Finset.univ : Finset (Fin k)).filter (fun j ↦ j < m)).image (fun j ↦ insert j S)
  have hnb : (binomialTree k).neighborFinset S = insert parent children := by
    ext T
    simp only [SimpleGraph.mem_neighborFinset, binomialTree_adj_iff, Finset.mem_insert,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, children, parent]
    constructor
    · rintro (⟨j, hj, rfl⟩ | hp)
      · right
        exact ⟨j, hj m (Finset.min'_mem S hS), rfl⟩
      · left
        obtain ⟨_, heq⟩ := isBinomialParent_iff_erase_min'.mp hp
        exact heq
    · rintro (rfl | ⟨j, hjm, rfl⟩)
      · exact Or.inr (isBinomialParent_erase_min' hS)
      · exact Or.inl ⟨j, fun i hi ↦ lt_of_lt_of_le hjm (Finset.min'_le S i hi), rfl⟩
  have hp_not : parent ∉ children := by
    intro hp
    simp only [children, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨j, hjm, heq⟩ := hp
    have hcard := congrArg Finset.card heq
    have hjnot : j ∉ S := fun h ↦ not_lt_of_ge (Finset.min'_le S j h) hjm
    have h1 : (insert j S).card = S.card + 1 := Finset.card_insert_of_notMem hjnot
    have h2 : parent.card = S.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem S hS)
    omega
  have hinj : Set.InjOn (fun j ↦ insert j S)
      ↑((Finset.univ : Finset (Fin k)).filter (fun j ↦ j < m)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj₁ hj₂
    have heq' : insert j₁ S = insert j₂ S := heq
    have hmem : j₁ ∈ insert j₂ S := heq' ▸ Finset.mem_insert_self j₁ S
    rcases Finset.mem_insert.mp hmem with rfl | hS₁
    · rfl
    · exact absurd (Finset.min'_le S j₁ hS₁) (not_le_of_gt hj₁)
  have hcard_lt : ((Finset.univ : Finset (Fin k)).filter (fun j ↦ j < m)).card = m.val := by
    have hbij : ((Finset.univ : Finset (Fin k)).filter (fun j ↦ j < m)) =
        (Finset.range m.val).attach.image
          (fun a ↦ (⟨a.1, lt_trans (Finset.mem_range.mp a.2) m.isLt⟩ : Fin k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj
        exact ⟨j.val, hj, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hp_not,
    Finset.card_image_of_injOn hinj, hcard_lt]

/-- For `1 ≤ j < k`, the number of vertices of `binomialTree k` with degree `j` is `2 ^ (k - j)`
(`main.tex:563`). -/
theorem binomialTree_card_degree_eq {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    ((Finset.univ : Finset (Finset (Fin k))).filter
      (fun S ↦ (binomialTree k).degree S = j)).card = 2 ^ (k - j) := by
  let a : Fin k := ⟨j - 1, by omega⟩
  have hfilter :
      (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ (binomialTree k).degree S = j) =
      ((Finset.univ : Finset (Fin k)).filter (fun i ↦ a < i)).powerset.image (insert a) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · intro hdeg
      by_cases hS : S = ∅
      · subst hS
        rw [binomialTree_degree_empty] at hdeg
        omega
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        rw [binomialTree_degree_nonempty hne] at hdeg
        have hmin : S.min' hne = a := Fin.ext (by change (S.min' hne).val = j - 1; omega)
        refine ⟨S.erase a, ?_, Finset.insert_erase (hmin ▸ Finset.min'_mem S hne)⟩
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiS := Finset.mem_of_mem_erase hi
        have hine := Finset.ne_of_mem_erase hi
        exact lt_of_le_of_ne (hmin ▸ Finset.min'_le S i hiS) hine.symm
    · rintro ⟨T, hT, rfl⟩
      have hne : (insert a T).Nonempty := ⟨a, Finset.mem_insert_self a T⟩
      have hmin : (insert a T).min' hne = a := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a T)) ?_
        rw [Finset.le_min'_iff]
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · exact le_rfl
        · exact (Finset.mem_filter.mp (hT hiT)).2.le
      rw [binomialTree_degree_nonempty hne, hmin]
      change j - 1 + 1 = j
      omega
  let gtSet : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i ↦ a < i)
  have hinj : Set.InjOn (insert a) (gtSet.powerset : Set (Finset (Fin k))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have ha₁ : a ∉ T₁ := fun h ↦ lt_irrefl a (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ h)).2
    have ha₂ : a ∉ T₂ := fun h ↦ lt_irrefl a (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ h)).2
    have := congrArg (fun s ↦ s.erase a) heq
    simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  have hgt_card : gtSet.card = k - j := by
    have hbij : gtSet =
        (Finset.range (k - j)).attach.image
          (fun x ↦ (⟨j + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext i
      simp only [gtSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi
        have hval : j - 1 < i.val := hi
        refine ⟨i.val - j, by omega, Fin.ext (by change j + (i.val - j) = i.val; omega)⟩
      · rintro ⟨x, hx, rfl⟩
        change j - 1 < j + x
        omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro x y hxy
      have hv : j + x.1 = j + y.1 := congrArg Fin.val hxy
      exact Subtype.ext (by omega)
  rw [hfilter]
  change (gtSet.powerset.image (insert a)).card = 2 ^ (k - j)
  rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hgt_card]

/-- For `1 ≤ k`, exactly two vertices of `binomialTree k` (`∅` and `{k - 1}`) have degree `k`
(`main.tex:563`). -/
theorem binomialTree_card_degree_top {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Finset (Fin k))).filter
      (fun S ↦ (binomialTree k).degree S = k)).card = 2 := by
  have hfilter :
      (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ (binomialTree k).degree S = k) =
      {∅, {lastFin hk}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hdeg
      by_cases hS : S = ∅
      · exact Or.inl hS
      · right
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        rw [binomialTree_degree_nonempty hne] at hdeg
        have hmin : S.min' hne = lastFin hk := Fin.ext (by change (S.min' hne).val = k - 1; omega)
        ext i
        simp only [Finset.mem_singleton]
        constructor
        · intro hi
          have hge : lastFin hk ≤ i := hmin ▸ Finset.min'_le S i hi
          have hle : i ≤ lastFin hk := show i.val ≤ k - 1 by omega
          exact le_antisymm hle hge
        · rintro rfl
          exact hmin ▸ Finset.min'_mem S hne
    · rintro (rfl | rfl)
      · exact binomialTree_degree_empty k
      · have hne : ({lastFin hk} : Finset (Fin k)).Nonempty := Finset.singleton_nonempty _
        rw [binomialTree_degree_nonempty hne, Finset.min'_singleton]
        change k - 1 + 1 = k
        omega
  rw [hfilter, Finset.card_pair]
  exact (Finset.singleton_nonempty _).ne_empty.symm

end Papers.arxiv_2607_07260
