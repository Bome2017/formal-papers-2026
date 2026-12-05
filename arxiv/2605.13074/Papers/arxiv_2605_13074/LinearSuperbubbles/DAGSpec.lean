module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.DoublingRAM
public import Papers.arxiv_2605_13074.WeakSuperbubbles
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Weak Superbubble Specification for Directed Acyclic Graphs

Pure functional specification and mathematical correctness proof for Engine 1 of the linear-time
weak superbubble algorithm (`lem:linear-superbubbles`, `main.tex:704-707`): enumerating all weak
superbubbles of an arbitrary finite DAG `G : Cslib.Algorithms.WordRAM.DFS.Graph`.

Starting a depth-first search (`Cslib.Algorithms.Lean.DFS.dfs`) from all in-degree-0 sources of a
DAG `G` produces a topological ordering `dagOrder G` in which every weak superbubble component
`V(B)` occupies a contiguous interval `[pos[s], pos[t]]`. Defining `outMax[i]` (maximum target
position of outgoing arcs from `order[i]`, or `n` if out-degree is 0) and `inMin[i]` (`1 +` minimum
source position of incoming arcs to `order[i]`, or `0` if in-degree is 0), a single `O(n)`
monotone-stack pass (`dagSuperbubbles G`) emits the exact duplicate-free list of all weak
superbubbles of `G`.

## Main definitions

* `Papers.«arxiv-2605.13074».dagSources`: in-degree-0 vertices of `G` in index order.
* `Papers.«arxiv-2605.13074».dagOrder`, `Papers.«arxiv-2605.13074».dagPos`: reverse-finishing DFS
  order from `dagSources G` and inverse position map.
* `Papers.«arxiv-2605.13074».dagOutMax`, `Papers.«arxiv-2605.13074».dagInMin`: interval boundary
  arrays indexed by `dagOrder G`.
* `Papers.«arxiv-2605.13074».dagPopWhile`, `Papers.«arxiv-2605.13074».dagStackStep`,
  `Papers.«arxiv-2605.13074».dagSuperbubbles`: `O(n)` monotone-stack enumeration of DAG weak
  superbubbles.

## Main results

* `Papers.«arxiv-2605.13074».isDigraphAcyclic_toDigraph_iff`: equivalence between
  `IsDigraphAcyclic (toDigraph G)` and `Relation.Acyclic (Edge G.adj)`.
* `Papers.«arxiv-2605.13074».isTopologicalOrder_dagOrder`: `dagOrder G` is a topological order on
  any acyclic `G`.
* `Papers.«arxiv-2605.13074».dag_ab_interval`: every AB pair `(s, t)` in a DAG forms the exact
  contiguous interval `[dagPos G s, dagPos G t]` in `dagOrder G`.
* `Papers.«arxiv-2605.13074».dag_ab_iff_outMax_inMin`: exact characterization of AB pairs via
  `dagOutMax` and `dagInMin`.
* `Papers.«arxiv-2605.13074».dagSuperbubbles_spec`: for any acyclic `G`, `dagSuperbubbles G` is
  duplicate-free and contains `(u, v)` iff `IsWeakSuperbubbleSimplified (toDigraph G) u v`.
* `Papers.«arxiv-2605.13074».length_dagSuperbubbles_le`: `(dagSuperbubbles G).length ≤ G.n`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

/-! ### Bridges between `Digraph`, `toDigraph`, and `Cslib.Algorithms.Lean.DFS.Edge` -/

theorem toDigraph_adj_iff_edge (G : Graph) (u v : Fin G.n) :
    (toDigraph G).Adj u v ↔ Edge G.adj u v := Iff.rfl

theorem isDiwalk_of_reflTransGen {G : Graph} {u v : Fin G.n}
    (h : Relation.ReflTransGen (Edge G.adj) u v) :
    ∃ p, IsDiwalk (toDigraph G) u v p := by
  induction h with
  | refl => exact ⟨[u], isDiwalk_singleton _ u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p ++ [c], by simpa [List.tail_cons] using isDiwalk_append_tail hp (isDiwalk_pair hbc)⟩

theorem reflTransGen_of_isDiwalk {G : Graph} {u v : Fin G.n} {p : List (Fin G.n)}
    (hp : IsDiwalk (toDigraph G) u v p) :
    Relation.ReflTransGen (Edge G.adj) u v := by
  induction p generalizing u with
  | nil => simp [isDiwalk_iff] at hp
  | cons a r ih =>
    have ha : a = u := Option.some.inj hp.1
    subst a
    cases r with
    | nil =>
      have huv : u = v := Option.some.inj (by simpa using hp.2.1)
      subst huv
      exact .refl
    | cons b r' =>
      have hchain := List.isChain_cons_cons.mp hp.2.2
      exact .head hchain.1 (ih ⟨rfl, by simpa using hp.2.1, hchain.2⟩)

theorem transGen_of_isDiwalk_len_ge_two {G : Graph} {u v : Fin G.n} {p : List (Fin G.n)}
    (hp : IsDiwalk (toDigraph G) u v p) (hlen : 2 ≤ p.length) :
    Relation.TransGen (Edge G.adj) u v := by
  cases p with
  | nil => simp at hlen
  | cons a r =>
    have ha : a = u := Option.some.inj hp.1
    subst a
    cases r with
    | nil => simp at hlen
    | cons b r' =>
      have hchain := List.isChain_cons_cons.mp hp.2.2
      exact Relation.TransGen.head' hchain.1
        (reflTransGen_of_isDiwalk ⟨rfl, by simpa using hp.2.1, hchain.2⟩)

theorem exists_isDiwalk_len_ge_two_of_transGen {G : Graph} {u v : Fin G.n}
    (h : Relation.TransGen (Edge G.adj) u v) :
    ∃ p, IsDiwalk (toDigraph G) u v p ∧ 2 ≤ p.length := by
  induction h with
  | @single b hab => exact ⟨[u, b], isDiwalk_pair hab, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp, hlen⟩ := ih
    exact ⟨p ++ [c], by simpa [List.tail_cons] using isDiwalk_append_tail hp (isDiwalk_pair hbc),
      by simp; omega⟩

theorem exists_isDipath_iff_reflTransGen {G : Graph} {u v : Fin G.n} :
    (∃ p, (toDigraph G).IsDipath u v p) ↔ Relation.ReflTransGen (Edge G.adj) u v := by
  constructor
  · rintro ⟨p, hp⟩; exact reflTransGen_of_isDiwalk hp.2
  · intro h
    obtain ⟨p, hp⟩ := isDiwalk_of_reflTransGen h
    obtain ⟨q, hq, _⟩ := exists_isDipath_of_isDiwalk hp
    exact ⟨q, hq⟩

theorem isDigraphAcyclic_toDigraph_iff (G : Graph) :
    IsDigraphAcyclic (toDigraph G) ↔ Relation.Acyclic (Edge G.adj) := by
  constructor
  · intro hacyc
    refine ⟨fun v hv => ?_⟩
    obtain ⟨p, hp, hlen⟩ := exists_isDiwalk_len_ge_two_of_transGen hv
    exact hacyc v p ⟨hp, hlen⟩
  · intro hacyc v p ⟨hp, hlen⟩
    exact hacyc.irrefl v (transGen_of_isDiwalk_len_ge_two hp hlen)

/-- In an acyclic digraph, every directed walk is simple (duplicate-free). -/
theorem isDipath_of_isDiwalk_acyclic {V : Type*} {D : Digraph V} (hacyc : IsDigraphAcyclic D)
    {u v : V} {p : List V} (hp : IsDiwalk D u v p) : D.IsDipath u v p := by
  have hcyc : ∀ {a b : ℕ} (ha : a < p.length) (hb : b < p.length),
      a < b → p[a] = p[b] → False := by
    intro a b ha hb hab heq
    let sub := (p.drop a).take (b - a + 1)
    have hsub_len : sub.length = b - a + 1 := by
      simp only [sub, List.length_take, List.length_drop]; omega
    have hsub_get : ∀ k (hk : k < sub.length), sub[k] = p[a + k]'(by omega) := fun k _ => by
      simp only [sub, List.getElem_take, List.getElem_drop]
    have hsub_head : sub.head? = some p[a] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; simpa using hsub_get 0 (by omega)
    have hsub_last : sub.getLast? = some p[a] := by
      have hne_s : sub ≠ [] := by intro h; simp [h] at hsub_len
      rw [List.getLast?_eq_some_getLast hne_s, List.getLast_eq_getElem]
      congr 1
      rw [hsub_get (sub.length - 1) (by omega)]
      have : p[a + (sub.length - 1)]'(by omega) = p[b] := by congr 1; omega
      exact this.trans heq.symm
    have hsub_chain : sub.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro k hk
      rw [hsub_get k (by omega), hsub_get (k + 1) hk]
      simpa [Nat.add_assoc] using List.isChain_iff_getElem.mp hp.2.2 (a + k) (by omega)
    exact hacyc p[a] sub ⟨⟨hsub_head, hsub_last, hsub_chain⟩, by omega⟩
  refine ⟨List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => ?_, hp⟩
  dsimp only at heq
  by_contra hne
  have hij : i ≠ j := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact hcyc hi hj hlt heq
  · exact hcyc hj hi hgt heq.symm

theorem mem_weakSuperbubbleComponent_acyclic_iff {G : Graph}
    (hacyc : IsDigraphAcyclic (toDigraph G)) {s t x : Fin G.n}
    (hst : Relation.ReflTransGen (Edge G.adj) s t) :
    x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts ↔
      Relation.ReflTransGen (Edge G.adj) s x ∧ Relation.ReflTransGen (Edge G.adj) x t := by
  constructor
  · rintro (rfl | rfl | ⟨p, hp, hxp⟩)
    · exact ⟨.refl, hst⟩
    · exact ⟨hst, .refl⟩
    · obtain ⟨p1, p2, hp1, hp2, _⟩ := split_isDiwalk_at_mem hp.2 hxp
      exact ⟨reflTransGen_of_isDiwalk hp1, reflTransGen_of_isDiwalk hp2⟩
  · rintro ⟨hsx, hxt⟩
    obtain ⟨p1, hp1⟩ := isDiwalk_of_reflTransGen hsx
    obtain ⟨p2, hp2⟩ := isDiwalk_of_reflTransGen hxt
    exact Or.inr (Or.inr ⟨p1 ++ p2.tail,
      isDipath_of_isDiwalk_acyclic hacyc (isDiwalk_append_tail hp1 hp2),
      List.mem_append_left _ (last_mem_of_isDiwalk hp1)⟩)

/-! ### Source-rooted DFS ordering on a DAG -/

/-- In-degree-0 vertices of `G` in index order `0, …, G.n - 1`. -/
@[expose] def dagSources (G : Graph) : List (Fin G.n) :=
  (List.finRange G.n).filter fun v => (List.finRange G.n).all fun u => decide (v ∉ G.adj u)

theorem mem_dagSources_iff (G : Graph) (v : Fin G.n) :
    v ∈ dagSources G ↔ ∀ u : Fin G.n, ¬Edge G.adj u v := by
  simp [dagSources, Edge]

theorem dagSources_pairwise_lt (G : Graph) :
    (dagSources G).Pairwise (fun a b => a.val < b.val) :=
  List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by simp [h])

/-- Reverse-finishing DFS order of `G` started solely from in-degree-0 sources `dagSources G`. -/
@[expose] def dagOrder (G : Graph) : List (Fin G.n) :=
  (dfs G.adj G.n (dagSources G)).finished

/-- Position of vertex `v` in `dagOrder G`. -/
@[expose] def dagPos (G : Graph) (v : Fin G.n) : ℕ :=
  (dagOrder G).idxOf v

/-- In a finite acyclic graph, every vertex is reachable from some in-degree-0 source. -/
theorem exists_source_reach_of_acyclic {G : Graph} (hacyc : Relation.Acyclic (Edge G.adj))
    (v : Fin G.n) : ∃ r ∈ dagSources G, Relation.ReflTransGen (Edge G.adj) r v := by
  classical
  let anc (x : Fin G.n) : Finset (Fin G.n) :=
    Finset.univ.filter fun a => Relation.TransGen (Edge G.adj) a x
  suffices ∀ k (x : Fin G.n), (anc x).card ≤ k →
      ∃ r ∈ dagSources G, Relation.ReflTransGen (Edge G.adj) r x from
    this (anc v).card v le_rfl
  intro k
  induction k with
  | zero =>
    intro x hcard
    have hempty : anc x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hsrc : x ∈ dagSources G := by
      rw [mem_dagSources_iff]
      intro u huv
      have hu : u ∈ anc x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .single huv⟩
      rw [hempty] at hu
      exact Finset.notMem_empty u hu
    exact ⟨x, hsrc, .refl⟩
  | succ k ih =>
    intro x hcard
    by_cases hsrc : x ∈ dagSources G
    · exact ⟨x, hsrc, .refl⟩
    · rw [mem_dagSources_iff] at hsrc
      push Not at hsrc
      obtain ⟨u, hux⟩ := hsrc
      have hssub : anc u ⊂ anc x := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun a ha => ?_, fun heq => ?_⟩
        · simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          exact Relation.TransGen.tail ha hux
        · have hu_in : u ∈ anc x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, .single hux⟩
          rw [← heq] at hu_in
          simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hu_in
          exact hacyc.irrefl u hu_in
      have hlt : (anc u).card < (anc x).card := Finset.card_lt_card hssub
      obtain ⟨r, hr, hru⟩ := ih u (by omega)
      exact ⟨r, hr, hru.tail hux⟩

theorem isTopologicalOrder_dagOrder {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) :
    IsTopologicalOrder G.adj (dagOrder G) := by
  have ha : Relation.Acyclic (Edge G.adj) := (isDigraphAcyclic_toDigraph_iff G).mp hacyc
  have hcard : Fintype.card (Fin G.n) ≤ G.n := by simp
  have hmem : ∀ v : Fin G.n, v ∈ dagOrder G := fun v => by
    rw [dagOrder, mem_dfs_finished_iff hcard (dagSources G) v]
    exact exists_source_reach_of_acyclic ha v
  refine ⟨nodup_dfs_finished hcard (dagSources G), hmem, fun u v huv => ?_⟩
  rcases dfs_finished_order hcard (dagSources G) (hmem u) huv with h | h
  · exact h
  · exact absurd (Relation.TransGen.head' huv h) (ha.irrefl u)

theorem length_dagOrder {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) :
    (dagOrder G).length = G.n := by
  have htop := isTopologicalOrder_dagOrder hacyc
  have huniv : (dagOrder G).toFinset = Finset.univ := by
    ext v; simp [htop.mem v]
  rw [← List.toFinset_card_of_nodup htop.nodup, huniv]
  simp

theorem dagPos_lt {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) (v : Fin G.n) :
    dagPos G v < G.n := by
  have htop := isTopologicalOrder_dagOrder hacyc
  rw [← length_dagOrder hacyc]
  exact List.idxOf_lt_length_of_mem (htop.mem v)

theorem getElem_dagOrder_dagPos {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) (v : Fin G.n) :
    (dagOrder G)[dagPos G v]'(by rw [length_dagOrder hacyc]; exact dagPos_lt hacyc v) = v := by
  exact List.getElem_idxOf _

theorem dagPos_getElem_dagOrder {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {i : ℕ} (hi : i < G.n) :
    dagPos G ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)) = i := by
  have htop := isTopologicalOrder_dagOrder hacyc
  exact List.Nodup.idxOf_getElem htop.nodup i (by rw [length_dagOrder hacyc]; exact hi)

private theorem idxOf_lt_of_sublist_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, l.Nodup → [a, b] <+ l → l.idxOf a < l.idxOf b
  | [], _, _, _, h => by simp at h
  | x :: l, a, b, hl, h => by
    rw [List.nodup_cons] at hl
    rcases List.sublist_cons_iff.1 h with h | ⟨r, hr, hrl⟩
    · have ha : x ≠ a := fun hxa => hl.1 (hxa ▸ h.subset List.mem_cons_self)
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ h.subset (by simp))
      rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ hb]
      exact Nat.succ_lt_succ (idxOf_lt_of_sublist_nodup hl.2 h)
    · obtain ⟨hxa, rfl⟩ : x = a ∧ r = [b] := by simpa using hr.symm
      subst hxa
      have hb : x ≠ b := fun hxb => hl.1 (hxb ▸ List.singleton_sublist.1 hrl)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hb]
      exact Nat.succ_pos _

theorem dagPos_lt_of_edge {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {u v : Fin G.n} (huv : Edge G.adj u v) :
    dagPos G u < dagPos G v := by
  have htop := isTopologicalOrder_dagOrder hacyc
  exact idxOf_lt_of_sublist_nodup htop.nodup (htop.sublist u v huv)

theorem dagPos_lt_of_transGen {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {u v : Fin G.n} (huv : Relation.TransGen (Edge G.adj) u v) :
    dagPos G u < dagPos G v := by
  induction huv with
  | single h => exact dagPos_lt_of_edge hacyc h
  | tail _ hbc ih => exact lt_trans ih (dagPos_lt_of_edge hacyc hbc)

theorem dagPos_le_of_reflTransGen {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {u v : Fin G.n} (huv : Relation.ReflTransGen (Edge G.adj) u v) :
    dagPos G u ≤ dagPos G v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | ht
  · exact le_rfl
  · exact le_of_lt (dagPos_lt_of_transGen hacyc ht)

theorem dagPos_injective {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {u v : Fin G.n} (h : dagPos G u = dagPos G v) : u = v := by
  have hu := getElem_dagOrder_dagPos hacyc u
  have hv := getElem_dagOrder_dagPos hacyc v
  rw [← hu, ← hv]
  congr 1

/-! ### Contiguous-interval theorem for source-rooted DFS on DAGs -/

private theorem sublist_pair_of_idxOf_lt {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l → l.idxOf a < l.idxOf b → [a, b] <+ l
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, b, ha, hb, hlt => by
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := fun h => by subst h; simp at hlt
      have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left hxb.symm
      exact List.Sublist.cons_cons x (List.singleton_sublist.mpr hb')
    · have hxb : x ≠ b := by
        intro h; subst h; rw [List.idxOf_cons_self] at hlt; omega
      have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hxb)
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hlt
      exact List.Sublist.cons x (sublist_pair_of_idxOf_lt ha' hb' (Nat.lt_of_succ_lt_succ hlt))

private theorem mem_left_of_sublist_pair_append {α : Type*} {l₁ l₂ : List α} {x t : α}
    (hsub : [x, t] <+ l₁ ++ l₂) (ht_not : t ∉ l₂) : x ∈ l₁ := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨s₁, s₂, hpair, hs₁, hs₂⟩ := hsub
  cases s₁ with
  | nil =>
    simp only [List.nil_append] at hpair
    subst hpair
    exact absurd (hs₂.subset (by simp)) ht_not
  | cons a r =>
    have ha : x = a := (List.cons.inj (by simpa [List.cons_append] using hpair)).1
    subst ha
    exact hs₁.subset List.mem_cons_self

private theorem sublist_pair_right_of_append {α : Type*} {l₁ l₂ : List α} {a b : α}
    (hsub : [a, b] <+ l₁ ++ l₂) (ha_not : a ∉ l₁) : [a, b] <+ l₂ := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨s₁, s₂, hpair, hs₁, hs₂⟩ := hsub
  cases s₁ with
  | nil =>
    simp only [List.nil_append] at hpair
    subst hpair
    exact hs₂
  | cons c r =>
    have hc : a = c := (List.cons.inj (by simpa [List.cons_append] using hpair)).1
    subst hc
    exact absurd (hs₁.subset List.mem_cons_self) ha_not

/-- Structural extension & reachability property of `visit`: newly finished vertices form a
contiguous prefix `new` of `.finished`, every vertex in `new` is reachable from `u` and was
previously unvisited, and every newly discovered vertex has all its outgoing neighbors in the
resulting visited set. -/
private theorem visit_ext_reach {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → List V) :
    ∀ (k : ℕ) (u : V) (s : State V),
      Fintype.card V - s.visited.card ≤ k →
      ∃ new : List V,
        (visit adj k u s).finished = new ++ s.finished ∧
        (∀ x ∈ new, x ∉ s.visited) ∧
        (∀ x, x ∈ (visit adj k u s).visited ↔ x ∈ s.visited ∨ x ∈ new) ∧
        (∀ x ∈ new, Relation.ReflTransGen (Edge adj) u x) ∧
        (u ∉ s.visited → u ∈ new) ∧
        (∀ w ∈ new, ∀ v ∈ adj w, v ∈ (visit adj k u s).visited)
  | 0, u, s, hk => by
    have huniv : s.visited = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
    refine ⟨[], rfl, by simp, by simp [visit], by simp, fun hu => ?_, by simp⟩
    exact absurd (huniv ▸ Finset.mem_univ u) hu
  | k + 1, u, s, hk => by
    by_cases hu : u ∈ s.visited
    · rw [visit_of_mem hu]
      exact ⟨[], rfl, by simp, by simp, by simp, fun h => absurd hu h, by simp⟩
    · have hfold : ∀ (l : List V), (∀ v ∈ l, v ∈ adj u) → ∀ (t : State V),
          Fintype.card V - t.visited.card ≤ k →
          ∃ new : List V,
            (l.foldl (fun st v => visit adj k v st) t).finished = new ++ t.finished ∧
            (∀ x ∈ new, x ∉ t.visited) ∧
            (∀ x, x ∈ (l.foldl (fun st v => visit adj k v st) t).visited ↔
              x ∈ t.visited ∨ x ∈ new) ∧
            (∀ x ∈ new, Relation.ReflTransGen (Edge adj) u x) ∧
            (∀ v ∈ l, v ∈ (l.foldl (fun st v => visit adj k v st) t).visited) ∧
            (∀ w ∈ new, ∀ y ∈ adj w,
              y ∈ (l.foldl (fun st v => visit adj k v st) t).visited) := by
        intro l
        induction l with
        | nil =>
          intro _ t _
          exact ⟨[], rfl, by simp, by simp, by simp, by simp, by simp⟩
        | cons v l ih =>
          intro hl t hkt
          have hv_edge : Edge adj u v := hl v List.mem_cons_self
          obtain ⟨n₁, hf₁, hdis₁, hvis₁, hreach₁, hv₁_mem, hcl₁⟩ := visit_ext_reach adj k v t hkt
          set t₁ := visit adj k v t
          have hsub₁ : t.visited ⊆ t₁.visited := fun x hx => (hvis₁ x).mpr (.inl hx)
          have hkt₁ : Fintype.card V - t₁.visited.card ≤ k := by
            have := Finset.card_le_card hsub₁; omega
          obtain ⟨n₂, hf₂, hdis₂, hvis₂, hreach₂, hmem₂, hcl₂⟩ :=
            ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) t₁ hkt₁
          set t₂ := l.foldl (fun st w => visit adj k w st) t₁
          have hsub₂ : t₁.visited ⊆ t₂.visited := fun x hx => (hvis₂ x).mpr (.inl hx)
          refine ⟨n₂ ++ n₁, by rw [List.foldl_cons, hf₂, hf₁, List.append_assoc],
            fun x hx => ?_, fun x => ?_, fun x hx => ?_, fun w hw => ?_, fun w hw y hy => ?_⟩
          · rcases List.mem_append.mp hx with hx₂ | hx₁
            · exact fun h => hdis₂ x hx₂ (hsub₁ h)
            · exact hdis₁ x hx₁
          · rw [List.foldl_cons, hvis₂, hvis₁, List.mem_append]; tauto
          · rcases List.mem_append.mp hx with hx₂ | hx₁
            · exact hreach₂ x hx₂
            · exact Relation.ReflTransGen.head hv_edge (hreach₁ x hx₁)
          · rw [List.foldl_cons]
            rcases List.mem_cons.mp hw with rfl | hwl
            · by_cases hw_in : w ∈ t.visited
              · exact hsub₂ (hsub₁ hw_in)
              · exact hsub₂ ((hvis₁ w).mpr (.inr (hv₁_mem hw_in)))
            · exact hmem₂ w hwl
          · rw [List.foldl_cons]
            rcases List.mem_append.mp hw with hw₂ | hw₁
            · exact hcl₂ w hw₂ y hy
            · exact hsub₂ (hcl₁ w hw₁ y hy)
      have hcard_ins : (insert u s.visited).card = s.visited.card + 1 :=
        Finset.card_insert_of_notMem hu
      have hk1 : Fintype.card V - (insert u s.visited).card ≤ k := by omega
      obtain ⟨new, hf, hdis, hvis, hreach, hmem_adj, hcl⟩ :=
        hfold (adj u) (fun _ h => h) ⟨insert u s.visited, s.finished⟩ hk1
      rw [visit_of_notMem hu]
      refine ⟨u :: new, by dsimp only; rw [hf]; rfl, fun x hx => ?_, fun x => ?_,
        fun x hx => ?_, fun _ => List.mem_cons_self, fun w hw y hy => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu
        · exact fun h => hdis x hx' (Finset.mem_insert_of_mem h)
      · dsimp only
        rw [hvis x, Finset.mem_insert, List.mem_cons]
        tauto
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact .refl
        · exact hreach x hx'
      · dsimp only
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hmem_adj y hy
        · exact hcl w hw' y hy

/-- If every vertex along a directed path from `u` to `w` lies outside `s.visited`, then `w` is
finished inside `visit adj k u s`. -/
private theorem mem_new_of_path_disjoint {V : Type*} {adj : V → List V}
    {vis vis' : Finset V} {new : List V}
    (hvis : ∀ x, x ∈ vis' ↔ x ∈ vis ∨ x ∈ new)
    (hcl : ∀ w ∈ new, ∀ y ∈ adj w, y ∈ vis')
    {u w : V} {p : List V}
    (hp_head : p.head? = some u) (hp_last : p.getLast? = some w)
    (hp_chain : p.IsChain (Edge adj))
    (hdisj : ∀ x ∈ p, x ∉ vis) (hu : u ∈ new) :
    w ∈ new := by
  induction p generalizing u with
  | nil => simp at hp_head
  | cons a r ih =>
    have ha : a = u := Option.some.inj hp_head
    subst a
    cases r with
    | nil =>
      have huw : u = w := Option.some.inj (by simpa using hp_last)
      exact huw ▸ hu
    | cons b r' =>
      have hchain := List.isChain_cons_cons.mp hp_chain
      have hb_vis' : b ∈ vis' := hcl u hu b hchain.1
      have hb_not : b ∉ vis := hdisj b (by simp)
      have hb_new : b ∈ new := ((hvis b).mp hb_vis').resolve_left hb_not
      exact ih rfl (by simpa using hp_last) hchain.2
        (fun x hx => hdisj x (List.mem_cons_of_mem u hx)) hb_new

/-- Key DFS invariant for a closed component `B` with unique entrance `s`: before `s` is discovered,
no vertex of `B` is visited; once `s` finishes, every vertex lying between `s` and `t` in the
reverse-finishing list is reachable from `s`. -/
private def ClosedDFSInv {V : Type*} (adj : V → List V) (B : Set V) (s t : V)
    (st : State V) : Prop :=
  (∀ x ∈ st.finished, x ∈ st.visited) ∧
  (s ∉ st.visited → ∀ w ∈ B, w ∉ st.visited) ∧
  (s ∈ st.finished →
    t ∈ st.finished ∧
    ∀ x, [s, x] <+ st.finished → [x, t] <+ st.finished → Relation.ReflTransGen (Edge adj) s x)

private theorem closedDFSInv_visit {V : Type*} [DecidableEq V] [Fintype V]
    (adj : V → List V) (B : Set V) (s t : V)
    (hsB : s ∈ B) (htB : t ∈ B)
    (h_in : ∀ a, a ∉ B → ∀ b ∈ B, Edge adj a b → b = s)
    (h_path : ∃ p : List V, p.head? = some s ∧ p.getLast? = some t ∧
      p.IsChain (Edge adj) ∧ ∀ x ∈ p, x ∈ B) :
    ∀ (k : ℕ) (u : V) (st : State V),
      Fintype.card V - st.visited.card ≤ k →
      ClosedDFSInv adj B s t st →
      (s ∉ st.visited → u ∉ B ∨ u = s) →
      ClosedDFSInv adj B s t (visit adj k u st)
  | 0, u, st, hk, hinv, _ => by
    rw [visit_zero]; exact hinv
  | k + 1, u, st, hk, ⟨hsub, hdisj, hfin⟩, hu_cond => by
    by_cases hu_vis : u ∈ st.visited
    · rw [visit_of_mem hu_vis]; exact ⟨hsub, hdisj, hfin⟩
    · by_cases hs_vis : s ∈ st.visited
      · -- `s` was already discovered before `visit u`; `new` is disjoint from `st.visited`.
        obtain ⟨new, hf, hnew_dis, hvis, _, _, _⟩ := visit_ext_reach adj (k + 1) u st hk
        refine ⟨fun x hx => ?_, fun hns => absurd ((hvis s).mpr (.inl hs_vis)) hns, fun hs_f => ?_⟩
        · rw [hf, List.mem_append] at hx
          rcases hx with hx | hx
          · exact (hvis x).mpr (.inr hx)
          · exact (hvis x).mpr (.inl (hsub x hx))
        · rw [hf, List.mem_append] at hs_f
          have hs_not_new : s ∉ new := fun h => hnew_dis s h hs_vis
          have hs_old : s ∈ st.finished := hs_f.resolve_left hs_not_new
          obtain ⟨ht_old, hinter⟩ := hfin hs_old
          refine ⟨by rw [hf]; exact List.mem_append_right _ ht_old, fun x hsx hxt => ?_⟩
          rw [hf] at hsx hxt
          have hsx' : [s, x] <+ st.finished := sublist_pair_right_of_append hsx hs_not_new
          have hx_old : x ∈ st.finished := hsx'.subset (by simp)
          have hx_not_new : x ∉ new := fun h => hnew_dis x h (hsub x hx_old)
          have hxt' : [x, t] <+ st.finished := sublist_pair_right_of_append hxt hx_not_new
          exact hinter x hsx' hxt'
      · -- `s ∉ st.visited`: by `hdisj`, all of `B` is unvisited.
        have hB_unvis : ∀ w ∈ B, w ∉ st.visited := hdisj hs_vis
        by_cases hus : u = s
        · subst u
          obtain ⟨new, hf, hnew_dis, hvis, hreach, hs_new, hcl⟩ :=
            visit_ext_reach adj (k + 1) s st hk
          obtain ⟨p, hp_head, hp_last, hp_chain, hpB⟩ := h_path
          have ht_new : t ∈ new := mem_new_of_path_disjoint hvis hcl hp_head hp_last hp_chain
            (fun x hx => hB_unvis x (hpB x hx)) (hs_new hu_vis)
          have ht_not_old : t ∉ st.finished := fun h => hB_unvis t htB (hsub t h)
          refine ⟨fun x hx => ?_, fun hns => absurd ((hvis s).mpr (.inr (hs_new hu_vis))) hns,
            fun _ => ⟨by rw [hf]; exact List.mem_append_left _ ht_new, fun x _ hxt => ?_⟩⟩
          · rw [hf, List.mem_append] at hx
            rcases hx with hx | hx
            · exact (hvis x).mpr (.inr hx)
            · exact (hvis x).mpr (.inl (hsub x hx))
          · rw [hf] at hxt
            exact hreach x (mem_left_of_sublist_pair_append hxt ht_not_old)
        · have hu_not_B : u ∉ B := (hu_cond hs_vis).resolve_right hus
          have hst1_inv : ClosedDFSInv adj B s t ⟨insert u st.visited, st.finished⟩ := by
            refine ⟨fun x hx => Finset.mem_insert_of_mem (hsub x hx), fun _ w hw hmem => ?_, hfin⟩
            rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact hu_not_B hw
            · exact hB_unvis w hw hmem'
          have hfold : ∀ (l : List V), (∀ v ∈ l, v ∈ adj u) → ∀ (st₀ : State V),
              Fintype.card V - st₀.visited.card ≤ k →
              ClosedDFSInv adj B s t st₀ →
              ClosedDFSInv adj B s t (l.foldl (fun acc v => visit adj k v acc) st₀) := by
            intro l
            induction l with
            | nil => intro _ st₀ _ h; exact h
            | cons v l ih =>
              intro hl st₀ hk₀ hinv₀
              have hv_cond : s ∉ st₀.visited → v ∉ B ∨ v = s := fun _ => by
                by_cases hvB : v ∈ B
                · exact Or.inr (h_in u hu_not_B v hvB (hl v List.mem_cons_self))
                · exact Or.inl hvB
              have hinv₁ := closedDFSInv_visit adj B s t hsB htB h_in h_path k v st₀ hk₀ hinv₀
                hv_cond
              obtain ⟨_, _, _, hvis₁, _, _, _⟩ := visit_ext_reach adj k v st₀ hk₀
              have hk₁ : Fintype.card V - (visit adj k v st₀).visited.card ≤ k := by
                have := Finset.card_le_card (fun x hx => (hvis₁ x).mpr (.inl hx))
                omega
              rw [List.foldl_cons]
              exact ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ hk₁ hinv₁
          have hcard_ins : (insert u st.visited).card = st.visited.card + 1 :=
            Finset.card_insert_of_notMem hu_vis
          have hk1 : Fintype.card V - (insert u st.visited).card ≤ k := by omega
          have hres := hfold (adj u) (fun _ h => h) ⟨insert u st.visited, st.finished⟩ hk1 hst1_inv
          set t' :=
            (adj u).foldl (fun acc v => visit adj k v acc) ⟨insert u st.visited, st.finished⟩
          have hu_state : u ∈ t'.visited ∧ u ∉ t'.finished := by
            have hstep : ∀ (l : List V) (st₀ : State V),
                Fintype.card V - st₀.visited.card ≤ k →
                u ∈ st₀.visited → u ∉ st₀.finished →
                u ∈ (l.foldl (fun acc v => visit adj k v acc) st₀).visited ∧
                u ∉ (l.foldl (fun acc v => visit adj k v acc) st₀).finished := by
              intro l
              induction l with
              | nil => intro _ _ h1 h2; exact ⟨h1, h2⟩
              | cons v l ih =>
                intro st₀ hk₀ hu_v hu_nf
                obtain ⟨n₁, hf₁, hdis₁, hvis₁, _, _, _⟩ := visit_ext_reach adj k v st₀ hk₀
                have hk₁ : Fintype.card V - (visit adj k v st₀).visited.card ≤ k := by
                  have := Finset.card_le_card (fun x hx => (hvis₁ x).mpr (.inl hx)); omega
                have hu_v₁ : u ∈ (visit adj k v st₀).visited := (hvis₁ u).mpr (.inl hu_v)
                have hu_nf₁ : u ∉ (visit adj k v st₀).finished := by
                  rw [hf₁, List.mem_append, not_or]
                  exact ⟨fun h => hdis₁ u h hu_v, hu_nf⟩
                rw [List.foldl_cons]
                exact ih _ hk₁ hu_v₁ hu_nf₁
            exact hstep (adj u) ⟨insert u st.visited, st.finished⟩ hk1
              (Finset.mem_insert_self u st.visited) (fun h => hu_vis (hsub u h))
          rw [visit_of_notMem hu_vis]
          refine ⟨fun x hx => ?_, hres.2.1, fun hs_f => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hu_state.1
            · exact hres.1 x hx'
          · have hs_t' : s ∈ t'.finished := (List.mem_cons.mp hs_f).resolve_left (Ne.symm hus)
            obtain ⟨ht_t', hinter⟩ := hres.2.2 hs_t'
            refine ⟨List.mem_cons_of_mem u ht_t', fun x hsx hxt => ?_⟩
            have hsx' : [s, x] <+ t'.finished :=
              sublist_pair_right_of_append (l₁ := [u]) hsx (by simp [Ne.symm hus])
            have hx_t' : x ∈ t'.finished := hsx'.subset (by simp)
            have hxu : u ≠ x := fun h => hu_state.2 (h ▸ hx_t')
            have hxt' : [x, t] <+ t'.finished :=
              sublist_pair_right_of_append (l₁ := [u]) hxt (by simp [Ne.symm hxu])
            exact hinter x hsx' hxt'

/-- **Contiguous-Interval Theorem:** For any AB pair `(s, t)` in an acyclic graph `G`, its weak
superbubble component `B` is the exact contiguous interval `[dagPos G s, dagPos G t]` in
`dagOrder G`. -/
theorem dag_ab_interval {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {s t : Fin G.n} (hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t) :
    dagPos G s < dagPos G t ∧
    ∀ x : Fin G.n,
      x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts ↔
        dagPos G s ≤ dagPos G x ∧ dagPos G x ≤ dagPos G t := by
  obtain ⟨hne, ⟨p, hp⟩, hsep, _⟩ := hab
  have hst_rt : Relation.ReflTransGen (Edge G.adj) s t := reflTransGen_of_isDiwalk hp.2
  have hst_tr : Relation.TransGen (Edge G.adj) s t := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hst_rt with rfl | h
    · exact absurd rfl hne
    · exact h
  have hlt_st : dagPos G s < dagPos G t := dagPos_lt_of_transGen hacyc hst_tr
  refine ⟨hlt_st, fun x => ⟨fun hx => ?_, fun ⟨hsx, hxt⟩ => ?_⟩⟩
  · rw [mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt] at hx
    exact ⟨dagPos_le_of_reflTransGen hacyc hx.1, dagPos_le_of_reflTransGen hacyc hx.2⟩
  · by_cases hxs : x = s
    · subst hxs; exact Or.inl rfl
    · by_cases hxt_eq : x = t
      · subst hxt_eq; exact Or.inr (Or.inl rfl)
      · have hlt_sx : dagPos G s < dagPos G x := by
          have : dagPos G s ≠ dagPos G x := fun h => hxs (dagPos_injective hacyc h).symm
          omega
        have hlt_xt : dagPos G x < dagPos G t := by
          have : dagPos G x ≠ dagPos G t := fun h => hxt_eq (dagPos_injective hacyc h)
          omega
        set B := (weakSuperbubbleComponent (toDigraph G) s t).verts
        have h_in : ∀ a, a ∉ B → ∀ b ∈ B, Edge G.adj a b → b = s := by
          intro a ha b hb hab_edge
          have hnot : ¬(weakSuperbubbleComponent (toDigraph G) s t).Adj a b := fun h =>
            ha ((weakSuperbubbleComponent (toDigraph G) s t).left_mem h)
          exact (hsep a b hab_edge hnot).2 hb
        have h_out : ∀ a ∈ B, ∀ b, b ∉ B → Edge G.adj a b → a = t := by
          intro a ha b hb hab_edge
          have hnot : ¬(weakSuperbubbleComponent (toDigraph G) s t).Adj a b := fun h =>
            hb ((weakSuperbubbleComponent (toDigraph G) s t).right_mem h)
          exact (hsep a b hab_edge hnot).1 ha
        have h_path : ∃ q : List (Fin G.n), q.head? = some s ∧ q.getLast? = some t ∧
            q.IsChain (Edge G.adj) ∧ ∀ w ∈ q, w ∈ B :=
          ⟨p, hp.2.1, hp.2.2.1, hp.2.2.2, fun w hw => Or.inr (Or.inr ⟨p, hp, hw⟩)⟩
        have h_roots : ∀ r ∈ dagSources G, r ∉ B ∨ r = s := by
          intro r hr
          by_cases hrB : r ∈ B
          · by_cases hrs : r = s
            · exact Or.inr hrs
            · rw [mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt] at hrB
              have htr : Relation.TransGen (Edge G.adj) s r := by
                rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrB.1 with h | h
                · exact absurd h hrs
                · exact h
              cases htr with
              | single hab' => exact absurd hab' ((mem_dagSources_iff G r).mp hr s)
              | tail _ har => exact absurd har ((mem_dagSources_iff G r).mp hr _)
          · exact Or.inl hrB
        have hdfs_inv : ClosedDFSInv G.adj B s t (dfs G.adj G.n (dagSources G)) := by
          have hfold : ∀ (rs : List (Fin G.n)), (∀ r ∈ rs, r ∉ B ∨ r = s) →
              ∀ (st₀ : State (Fin G.n)), ClosedDFSInv G.adj B s t st₀ →
              ClosedDFSInv G.adj B s t (rs.foldl (fun acc r => visit G.adj G.n r acc) st₀) := by
            intro rs
            induction rs with
            | nil => intro _ _ h; exact h
            | cons r rs ih =>
              intro hrs st₀ hinv₀
              have hk : Fintype.card (Fin G.n) - st₀.visited.card ≤ G.n := by
                simp only [Fintype.card_fin]; omega
              have hinv₁ := closedDFSInv_visit G.adj B s t (Or.inl rfl) (Or.inr (Or.inl rfl))
                h_in h_path G.n r st₀ hk hinv₀ (fun _ => hrs r List.mem_cons_self)
              rw [List.foldl_cons]
              exact ih (fun w hw => hrs w (List.mem_cons_of_mem _ hw)) _ hinv₁
          exact hfold (dagSources G) h_roots ⟨∅, []⟩ ⟨by simp, by simp, by simp⟩
        have htop := isTopologicalOrder_dagOrder hacyc
        have hs_mem : s ∈ dagOrder G := htop.mem s
        have hx_mem : x ∈ dagOrder G := htop.mem x
        have ht_mem : t ∈ dagOrder G := htop.mem t
        have hsx_sub : [s, x] <+ dagOrder G := sublist_pair_of_idxOf_lt hs_mem hx_mem hlt_sx
        have hxt_sub : [x, t] <+ dagOrder G := sublist_pair_of_idxOf_lt hx_mem ht_mem hlt_xt
        have hsx_reach : Relation.ReflTransGen (Edge G.adj) s x :=
          (hdfs_inv.2.2 hs_mem).2 x hsx_sub hxt_sub
        by_contra hx_not_B
        -- Since `s ∈ B`, `x ∉ B`, and `s ⇝ x`, the path must exit `B` through `t`, so `t ⇝ x`!
        have htx : Relation.ReflTransGen (Edge G.adj) t x := by
          have hexit : ∀ {a b : Fin G.n}, Relation.ReflTransGen (Edge G.adj) a b →
              a ∈ B → b ∉ B → Relation.ReflTransGen (Edge G.adj) t b := by
            intro a b hab_r haB hb_not
            induction hab_r with
            | refl => exact absurd haB hb_not
            | @tail c d hac hcd ih =>
              by_cases hcB : c ∈ B
              · have hct : c = t := h_out c hcB d hb_not hcd
                subst hct; exact Relation.ReflTransGen.single hcd
              · exact (ih hcB).tail hcd
          exact hexit hsx_reach (Or.inl rfl) hx_not_B
        have hle_tx : dagPos G t ≤ dagPos G x := dagPos_le_of_reflTransGen hacyc htx
        omega

/-! ### `dagOutMax`, `dagInMin`, and exact AB characterization -/

/-- Maximum target position of outgoing arcs from `(dagOrder G)[i]`, or `G.n` if out-degree is 0. -/
@[expose] def dagOutMax (G : Graph) (i : ℕ) : ℕ :=
  if hi : i < (dagOrder G).length then
    let u := (dagOrder G)[i]
    if (G.adj u).isEmpty then G.n
    else (G.adj u).foldl (fun acc v => max acc (dagPos G v)) 0
  else G.n

/-- `1 +` minimum source position of incoming arcs to `(dagOrder G)[i]`, or `0` if none. -/
@[expose] def dagInMin (G : Graph) (i : ℕ) : ℕ :=
  if hi : i < (dagOrder G).length then
    let v := (dagOrder G)[i]
    let preds := (List.finRange G.n).filter fun u => decide (v ∈ G.adj u)
    if preds.isEmpty then 0
    else preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1)
  else 0

theorem dagOutMax_of_lt {G : Graph} {i : ℕ} (hi : i < (dagOrder G).length) :
    dagOutMax G i = if (G.adj ((dagOrder G)[i]'hi)).isEmpty then G.n
      else (G.adj ((dagOrder G)[i]'hi)).foldl (fun acc v => max acc (dagPos G v)) 0 := by
  unfold dagOutMax; rw [dite_eq_left hi]

theorem dagInMin_of_lt {G : Graph} {i : ℕ} (hi : i < (dagOrder G).length) :
    dagInMin G i =
      let preds := (List.finRange G.n).filter fun u => decide ((dagOrder G)[i]'hi ∈ G.adj u)
      if preds.isEmpty then 0 else preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1) :=
  by unfold dagInMin; rw [dite_eq_left hi]

private theorem foldl_max_le_iff {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init B : ℕ),
      l.foldl (fun acc x => max acc (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ l, f x ≤ B
  | [], init, B => by simp
  | a :: l, init, B => by
    rw [List.foldl_cons, foldl_max_le_iff f l (max init (f a)) B, Nat.max_le]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private theorem le_foldl_min_iff {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init B : ℕ),
      B ≤ l.foldl (fun acc x => min acc (f x)) init ↔ B ≤ init ∧ ∀ x ∈ l, B ≤ f x
  | [], init, B => by simp
  | a :: l, init, B => by
    rw [List.foldl_cons, le_foldl_min_iff f l (min init (f a)) B, Nat.le_min]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem dagOutMax_le_iff {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {i r : ℕ} (hi : i < G.n) (hr : r < G.n) :
    dagOutMax G i ≤ r ↔
      (∃ v, v ∈ G.adj ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi))) ∧
      ∀ v ∈ G.adj ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)), dagPos G v ≤ r := by
  have hi' : i < (dagOrder G).length := by rw [length_dagOrder hacyc]; exact hi
  unfold dagOutMax
  rw [dite_eq_left hi']
  dsimp only
  cases h : G.adj ((dagOrder G)[i]'hi') with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact ⟨fun hle => by omega, fun ⟨⟨v, hv⟩, _⟩ => by simp at hv⟩
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_max_le_iff (dagPos G) (hd :: tl) 0 r]
    exact ⟨fun h1 => ⟨⟨hd, List.mem_cons_self⟩, h1.2⟩, fun h1 => ⟨Nat.zero_le r, h1.2⟩⟩

theorem dagOutMax_le_n {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) (i : ℕ) :
    dagOutMax G i ≤ G.n := by
  unfold dagOutMax
  by_cases hi : i < (dagOrder G).length
  · rw [dite_eq_left hi]
    dsimp only
    by_cases hemp : (G.adj ((dagOrder G)[i]'hi)).isEmpty
    · rw [ite_eq_left hemp]
    · rw [ite_eq_right hemp, foldl_max_le_iff]
      exact ⟨Nat.zero_le _, fun v _ => le_of_lt (dagPos_lt hacyc v)⟩
  · rw [dite_eq_right hi]

theorem le_dagInMin_iff {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {i l : ℕ} (hi : i < G.n) (hl : l < G.n) :
    l + 1 ≤ dagInMin G i ↔
      (∃ a : Fin G.n, Edge G.adj a ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi))) ∧
      ∀ a : Fin G.n, Edge G.adj a ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)) →
        l ≤ dagPos G a := by
  have hi' : i < (dagOrder G).length := by rw [length_dagOrder hacyc]; exact hi
  unfold dagInMin
  rw [dite_eq_left hi']
  dsimp only
  set v := (dagOrder G)[i]'hi'
  have hmem_preds : ∀ a : Fin G.n,
      a ∈ ((List.finRange G.n).filter fun u => decide (v ∈ G.adj u)) ↔ Edge G.adj a v :=
    fun a => by simp [Edge]
  cases hp : (List.finRange G.n).filter fun u => decide (v ∈ G.adj u) with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    constructor
    · intro h; omega
    · rintro ⟨⟨a, ha⟩, _⟩
      have := (hmem_preds a).mpr ha
      rw [hp] at this; simp at this
  | cons hd tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [le_foldl_min_iff (fun u => dagPos G u + 1) (hd :: tl) (G.n + 1) (l + 1)]
    have hhd : Edge G.adj hd v := (hmem_preds hd).mp (by rw [hp]; simp)
    constructor
    · intro ⟨_, hall⟩
      refine ⟨⟨hd, hhd⟩, fun a ha => ?_⟩
      have ham : a ∈ hd :: tl := by rw [← hp]; exact (hmem_preds a).mpr ha
      have := hall a ham
      omega
    · intro ⟨_, hall⟩
      refine ⟨by omega, fun a ham => ?_⟩
      have ha : Edge G.adj a v := (hmem_preds a).mp (by rw [hp]; exact ham)
      have := hall a ha
      omega

theorem dagInMin_le_n {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) (i : ℕ) :
    dagInMin G i ≤ G.n := by
  unfold dagInMin
  by_cases hi : i < (dagOrder G).length
  · rw [dite_eq_left hi]
    dsimp only
    cases hp : (List.finRange G.n).filter fun u => decide ((dagOrder G)[i]'hi ∈ G.adj u) with
    | nil => simp
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hhd_le : dagPos G hd + 1 ≤ G.n := dagPos_lt hacyc hd
      have hstep : ∀ (l : List (Fin G.n)) (init : ℕ),
          l.foldl (fun acc u => min acc (dagPos G u + 1)) init ≤ init := by
        intro l; induction l with
        | nil => intro _; exact le_rfl
        | cons a r ih =>
          intro init; rw [List.foldl_cons]; exact le_trans (ih _) (Nat.min_le_left _ _)
      rw [List.foldl_cons]
      exact le_trans (le_trans (hstep tl _) (Nat.min_le_right _ _)) hhd_le
  · rw [dite_eq_right hi]; exact Nat.zero_le _

/-- Pure interval predicate for an AB pair `(order[l], order[r])` in a DAG. -/
@[expose] def dagAB (G : Graph) (l r : ℕ) : Prop :=
  l < r ∧ r < G.n ∧
  (∀ i, l ≤ i → i < r → dagOutMax G i ≤ r) ∧
  (∀ i, l < i → i ≤ r → l + 1 ≤ dagInMin G i)

/-- **Exact `outMax`/`inMin` characterization of AB pairs in a DAG.** -/
theorem dag_ab_iff_outMax_inMin {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {l r : ℕ} (hl : l < G.n) (hr : r < G.n) :
    IsWeakSuperbubbleSimplifiedAB (toDigraph G)
      ((dagOrder G)[l]'(by rw [length_dagOrder hacyc]; exact hl))
      ((dagOrder G)[r]'(by rw [length_dagOrder hacyc]; exact hr)) ↔
    dagAB G l r := by
  set s := (dagOrder G)[l]'(by rw [length_dagOrder hacyc]; exact hl)
  set t := (dagOrder G)[r]'(by rw [length_dagOrder hacyc]; exact hr)
  have hps : dagPos G s = l := dagPos_getElem_dagOrder hacyc hl
  have hpt : dagPos G t = r := dagPos_getElem_dagOrder hacyc hr
  constructor
  · intro hab
    obtain ⟨hlt_st, hint⟩ := dag_ab_interval hacyc hab
    rw [hps, hpt] at hlt_st
    obtain ⟨_, ⟨p, hp⟩, hsep, _⟩ := hab
    have hst_rt : Relation.ReflTransGen (Edge G.adj) s t := reflTransGen_of_isDiwalk hp.2
    refine ⟨hlt_st, hr, fun i hli hir => ?_, fun i hli hir => ?_⟩
    · rw [dagOutMax_le_iff hacyc (by omega) hr]
      set u := (dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)
      have hpu : dagPos G u = i := dagPos_getElem_dagOrder hacyc (by omega)
      have huB : u ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts :=
        (hint u).mpr (by rw [hps, hpt, hpu]; omega)
      have hut : u ≠ t := fun h => by have := congrArg (dagPos G) h; omega
      have hu_reach_t : Relation.TransGen (Edge G.adj) u t := by
        have hrt := ((mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt).mp huB).2
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with h | h
        · exact absurd h.symm hut
        · exact h
      have hex_succ : ∃ w, w ∈ G.adj u :=
        Relation.TransGen.head_induction_on hu_reach_t (fun h => ⟨t, h⟩) (fun h _ _ => ⟨_, h⟩)
      refine ⟨hex_succ, fun v hv => ?_⟩
      by_contra hvr
      have hv_notB : v ∉ (weakSuperbubbleComponent (toDigraph G) s t).verts := fun hvB => by
        have := (hint v).mp hvB; omega
      have hnot_adj : ¬(weakSuperbubbleComponent (toDigraph G) s t).Adj u v := fun h =>
        hv_notB ((weakSuperbubbleComponent (toDigraph G) s t).right_mem h)
      exact hut ((hsep u v hv hnot_adj).1 huB)
    · rw [le_dagInMin_iff hacyc (by omega) hl]
      set v := (dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)
      have hpv : dagPos G v = i := dagPos_getElem_dagOrder hacyc (by omega)
      have hvB : v ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts :=
        (hint v).mpr (by rw [hps, hpt, hpv]; omega)
      have hvs : v ≠ s := fun h => by have := congrArg (dagPos G) h; omega
      have hs_reach_v : Relation.TransGen (Edge G.adj) s v := by
        have hrt := ((mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt).mp hvB).1
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrt with h | h
        · exact absurd h hvs
        · exact h
      have hex_pred : ∃ a, Edge G.adj a v := by
        cases hs_reach_v with
        | single h1 => exact ⟨s, h1⟩
        | tail _ hav => exact ⟨_, hav⟩
      refine ⟨hex_pred, fun a hav => ?_⟩
      by_contra hal
      have ha_notB : a ∉ (weakSuperbubbleComponent (toDigraph G) s t).verts := fun haB => by
        have := (hint a).mp haB; omega
      have hnot_adj : ¬(weakSuperbubbleComponent (toDigraph G) s t).Adj a v := fun h =>
        ha_notB ((weakSuperbubbleComponent (toDigraph G) s t).left_mem h)
      exact hvs ((hsep a v hav hnot_adj).2 hvB)
  · rintro ⟨hlr, -, hout, hin⟩
    have hne : s ≠ t := fun h => by have := congrArg (dagPos G) h; omega
    -- Every vertex in `[l, r]` reaches `t` (reverse induction on `r - i`).
    have hreach_t : ∀ d (i : ℕ) (hli : l ≤ i) (hir : i ≤ r), r - i ≤ d →
        Relation.ReflTransGen (Edge G.adj)
          ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)) t := by
      intro d
      induction d with
      | zero =>
        intro i hli hir hd
        have hir_eq : i = r := by omega
        subst hir_eq; exact .refl
      | succ d ih =>
        intro i hli hir hd
        by_cases hir_eq : i = r
        · subst hir_eq; exact .refl
        · have hi_lt : i < r := by omega
          obtain ⟨⟨v, hv⟩, hall⟩ := (dagOutMax_le_iff hacyc (by omega) hr).mp (hout i hli hi_lt)
          have hlt_v : i < dagPos G v := by
            have := dagPos_lt_of_edge hacyc hv
            rwa [dagPos_getElem_dagOrder hacyc (by omega)] at this
          have hle_v : dagPos G v ≤ r := hall v hv
          have hrec := ih (dagPos G v) (by omega) hle_v (by omega)
          rw [getElem_dagOrder_dagPos hacyc v] at hrec
          exact Relation.ReflTransGen.head hv hrec
    -- Every vertex in `[l, r]` is reachable from `s` (induction on `i - l`).
    have hreach_s : ∀ d (i : ℕ) (hli : l ≤ i) (hir : i ≤ r), i - l ≤ d →
        Relation.ReflTransGen (Edge G.adj) s
          ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)) := by
      intro d
      induction d with
      | zero =>
        intro i hli hir hd
        have hil_eq : i = l := by omega
        subst hil_eq; exact .refl
      | succ d ih =>
        intro i hli hir hd
        by_cases hil_eq : i = l
        · subst hil_eq; exact .refl
        · have hl_lt : l < i := by omega
          obtain ⟨⟨a, ha⟩, hall⟩ := (le_dagInMin_iff hacyc (by omega) hl).mp (hin i hl_lt hir)
          have hlt_a : dagPos G a < i := by
            have := dagPos_lt_of_edge hacyc ha
            rwa [dagPos_getElem_dagOrder hacyc (by omega)] at this
          have hle_a : l ≤ dagPos G a := hall a ha
          have hrec := ih (dagPos G a) hle_a (by omega) (by omega)
          rw [getElem_dagOrder_dagPos hacyc a] at hrec
          exact hrec.tail ha
    have hst_rt : Relation.ReflTransGen (Edge G.adj) s t :=
      hreach_t (r - l) l le_rfl (by omega) le_rfl
    have hst_path : ∃ p, (toDigraph G).IsDipath s t p :=
      exists_isDipath_iff_reflTransGen.mpr hst_rt
    have hverts : ∀ x : Fin G.n,
        x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts ↔
          l ≤ dagPos G x ∧ dagPos G x ≤ r := by
      intro x
      rw [mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt]
      constructor
      · intro ⟨h1, h2⟩
        have := dagPos_le_of_reflTransGen hacyc h1
        have := dagPos_le_of_reflTransGen hacyc h2
        omega
      · intro ⟨h1, h2⟩
        have hs' := hreach_s (dagPos G x - l) (dagPos G x) h1 h2 le_rfl
        have ht' := hreach_t (r - dagPos G x) (dagPos G x) h1 h2 le_rfl
        rw [getElem_dagOrder_dagPos hacyc x] at hs' ht'
        exact ⟨hs', ht'⟩
    refine ⟨hne, hst_path, fun x y hxy hnot_B => ?_, fun v c hc => ?_⟩
    · -- Separability: if both `x, y ∈ B`, then `s ⇝ x → y ⇝ t` is a simple `s`–`t` path!
      have hboth : ¬(x ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts ∧
          y ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts) := by
        rintro ⟨hxB, hyB⟩
        rw [mem_weakSuperbubbleComponent_acyclic_iff hacyc hst_rt] at hxB hyB
        obtain ⟨p1, hp1⟩ := isDiwalk_of_reflTransGen hxB.1
        obtain ⟨p2, hp2⟩ := isDiwalk_of_reflTransGen hyB.2
        have hw1 := isDiwalk_append_tail hp1 (isDiwalk_pair hxy)
        have hw := isDiwalk_append_tail hw1 hp2
        have hdip := isDipath_of_isDiwalk_acyclic hacyc hw
        have hmem_zip : (x, y) ∈ (p1 ++ [x, y].tail ++ p2.tail).zip
            (p1 ++ [x, y].tail ++ p2.tail).tail := by
          have hne1 : p1 ≠ [] := isDiwalk_ne_nil hp1
          have hlast1 : p1.getLast hne1 = x := by
            have := hp1.2.1
            rw [List.getLast?_eq_some_getLast hne1] at this
            exact Option.some.inj this
          have hpos1 : 0 < p1.length := List.length_pos_of_ne_nil hne1
          have hidx : (p1 ++ [x, y].tail ++ p2.tail)[p1.length - 1]'(by simp; omega) = x := by
            rw [List.getElem_append_left (by simp), List.getElem_append_left (by omega)]
            simpa [List.getLast_eq_getElem] using hlast1
          have hidx2 : (p1 ++ [x, y].tail ++ p2.tail)[p1.length - 1 + 1]'(by simp; omega) = y := by
            have hsub : p1.length - 1 + 1 = p1.length := by omega
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
            simp [hsub]
          exact mem_zip_tail_iff_exists_getElem.mpr
            ⟨p1.length - 1, by simp; omega, hidx, hidx2⟩
        exact hnot_B ⟨hxy, _, hdip, hmem_zip⟩
      constructor
      · intro hxB
        have hy_notB : y ∉ (weakSuperbubbleComponent (toDigraph G) s t).verts :=
          fun hyB => hboth ⟨hxB, hyB⟩
        by_contra hxt_ne
        have hpx := (hverts x).mp hxB
        have hpx_lt : dagPos G x < r := by
          have : dagPos G x ≠ r := fun h => hxt_ne (dagPos_injective hacyc (h.trans hpt.symm))
          omega
        have hxy_lt : dagPos G x < dagPos G y := dagPos_lt_of_edge hacyc hxy
        have hmax := (dagOutMax_le_iff hacyc (by omega) hr).mp (hout (dagPos G x) hpx.1 hpx_lt)
        have hy_mem : y ∈ G.adj ((dagOrder G)[dagPos G x]'(by
            rw [length_dagOrder hacyc]; exact dagPos_lt hacyc x)) := by
          rw [getElem_dagOrder_dagPos hacyc x]; exact hxy
        have hy_le : dagPos G y ≤ r := hmax.2 y hy_mem
        exact hy_notB ((hverts y).mpr ⟨by omega, hy_le⟩)
      · intro hyB
        have hx_notB : x ∉ (weakSuperbubbleComponent (toDigraph G) s t).verts :=
          fun hxB => hboth ⟨hxB, hyB⟩
        by_contra hys_ne
        have hpy := (hverts y).mp hyB
        have hl_lt : l < dagPos G y := by
          have : dagPos G y ≠ l := fun h => hys_ne (dagPos_injective hacyc (h.trans hps.symm))
          omega
        have hxy_lt : dagPos G x < dagPos G y := dagPos_lt_of_edge hacyc hxy
        have hmin := (le_dagInMin_iff hacyc (by omega) hl).mp (hin (dagPos G y) hl_lt hpy.2)
        have hxy' : Edge G.adj x ((dagOrder G)[dagPos G y]'(by
            rw [length_dagOrder hacyc]; exact dagPos_lt hacyc y)) := by
          rw [getElem_dagOrder_dagPos hacyc y]; exact hxy
        have hx_ge : l ≤ dagPos G x := hmin.2 x hxy'
        exact hx_notB ((hverts x).mpr ⟨hx_ge, by omega⟩)
    · -- Acyclicity: any dicycle in `B` is a dicycle in `toDigraph G`.
      exact hacyc v c ⟨⟨hc.1.1, hc.1.2.1,
        hc.1.2.2.imp fun _ _ h => (weakSuperbubbleComponent (toDigraph G) s t).adj_sub h⟩, hc.2⟩

/-- Splitting equivalence for `dagAB`: if `dagAB G l r` and `l < m < r`, then `dagAB G l m` iff
`dagAB G m r`. -/
theorem dagAB_split_iff {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {l m r : ℕ} (hlr : dagAB G l r) (hlm : l < m) (hmr : m < r) :
    dagAB G l m ↔ dagAB G m r := by
  obtain ⟨_, hr, hout_lr, hin_lr⟩ := hlr
  constructor
  · rintro ⟨_, _, hout_lm, _⟩
    refine ⟨hmr, hr, fun i hmi hir => hout_lr i (by omega) hir, fun i hmi hir => ?_⟩
    rw [le_dagInMin_iff hacyc (by omega) (by omega)]
    obtain ⟨hex, hall⟩ := (le_dagInMin_iff hacyc (by omega) (by omega)).mp
      (hin_lr i (by omega) hir)
    refine ⟨hex, fun a ha => ?_⟩
    have hal : l ≤ dagPos G a := hall a ha
    by_contra ham
    have ham_lt : dagPos G a < m := by omega
    have hmax := (dagOutMax_le_iff hacyc (by omega) (by omega)).mp (hout_lm (dagPos G a) hal ham_lt)
    have ha_adj : ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)) ∈
        G.adj ((dagOrder G)[dagPos G a]'(by rw [length_dagOrder hacyc]; omega)) := by
      rw [getElem_dagOrder_dagPos hacyc a]; exact ha
    have hi_le : dagPos G ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega)) ≤ m :=
      hmax.2 _ ha_adj
    rw [dagPos_getElem_dagOrder hacyc (by omega)] at hi_le
    omega
  · rintro ⟨_, _, _, hin_mr⟩
    refine ⟨hlm, by omega, fun i hli him => ?_, fun i hli him => hin_lr i hli (by omega)⟩
    rw [dagOutMax_le_iff hacyc (by omega) (by omega)]
    obtain ⟨hne, hall⟩ := (dagOutMax_le_iff hacyc (by omega) hr).mp (hout_lr i hli (by omega))
    refine ⟨hne, fun v hv => ?_⟩
    have hvr : dagPos G v ≤ r := hall v hv
    by_contra hvm
    have hm_lt : m < dagPos G v := by omega
    have hmin := (le_dagInMin_iff hacyc (by omega) (by omega)).mp (hin_mr (dagPos G v) hm_lt hvr)
    have he : Edge G.adj ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; omega))
        ((dagOrder G)[dagPos G v]'(by rw [length_dagOrder hacyc]; omega)) := by
      rw [getElem_dagOrder_dagPos hacyc v]; exact hv
    have hi_ge := hmin.2 _ he
    rw [dagPos_getElem_dagOrder hacyc (by omega)] at hi_ge
    omega

/-- Exact characterization of minimal weak superbubbles in a DAG via `dagAB`. -/
theorem dag_minAB_iff {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {l r : ℕ} (hl : l < G.n) (hr : r < G.n) :
    IsWeakSuperbubbleSimplified (toDigraph G)
      ((dagOrder G)[l]'(by rw [length_dagOrder hacyc]; exact hl))
      ((dagOrder G)[r]'(by rw [length_dagOrder hacyc]; exact hr)) ↔
    dagAB G l r ∧ ∀ m, l < m → m < r → ¬dagAB G m r := by
  set s := (dagOrder G)[l]'(by rw [length_dagOrder hacyc]; exact hl)
  set t := (dagOrder G)[r]'(by rw [length_dagOrder hacyc]; exact hr)
  have hps : dagPos G s = l := dagPos_getElem_dagOrder hacyc hl
  have hpt : dagPos G t = r := dagPos_getElem_dagOrder hacyc hr
  constructor
  · rintro ⟨hab, hmin⟩
    have hdab : dagAB G l r := (dag_ab_iff_outMax_inMin hacyc hl hr).mp hab
    have hint := (dag_ab_interval hacyc hab).2
    refine ⟨hdab, fun m hlm hmr hmr_ab => ?_⟩
    have hlm_ab : dagAB G l m := (dagAB_split_iff hacyc hdab hlm hmr).mpr hmr_ab
    set w := (dagOrder G)[m]'(by rw [length_dagOrder hacyc]; omega)
    have hpw : dagPos G w = m := dagPos_getElem_dagOrder hacyc (by omega)
    have hwB : w ∈ (weakSuperbubbleComponent (toDigraph G) s t).verts :=
      (hint w).mpr (by rw [hps, hpt, hpw]; omega)
    have hws : w ≠ s := fun h => by have := congrArg (dagPos G) h; omega
    have hwt : w ≠ t := fun h => by have := congrArg (dagPos G) h; omega
    exact hmin w hwB hws hwt
      ⟨(dag_ab_iff_outMax_inMin hacyc hl (by omega)).mpr hlm_ab,
       (dag_ab_iff_outMax_inMin hacyc (by omega) hr).mpr hmr_ab⟩
  · rintro ⟨hdab, hmin⟩
    have hab : IsWeakSuperbubbleSimplifiedAB (toDigraph G) s t :=
      (dag_ab_iff_outMax_inMin hacyc hl hr).mpr hdab
    have hint := (dag_ab_interval hacyc hab).2
    refine ⟨hab, fun w hwB hws hwt ⟨_, hwt_ab⟩ => ?_⟩
    have hpw := (hint w).mp hwB
    have hlm : l < dagPos G w := by
      have : dagPos G w ≠ l := fun h => hws (dagPos_injective hacyc (h.trans hps.symm))
      omega
    have hmr : dagPos G w < r := by
      have : dagPos G w ≠ r := fun h => hwt (dagPos_injective hacyc (h.trans hpt.symm))
      omega
    have hw_eq : (dagOrder G)[dagPos G w]'(by rw [length_dagOrder hacyc]; exact dagPos_lt hacyc w) =
        w := getElem_dagOrder_dagPos hacyc w
    have hmr_ab : dagAB G (dagPos G w) r :=
      (dag_ab_iff_outMax_inMin hacyc (dagPos_lt hacyc w) hr).mp (by simpa [hw_eq] using hwt_ab)
    exact hmin (dagPos G w) hlm hmr hmr_ab

/-! ### `O(n)` monotone-stack algorithm `dagSuperbubbles` and exactness proof -/

/-- Pop entries `(l, seg)` from the top while `l ≥ inMin_r`, accumulating the maximum `seg`. -/
@[expose] def dagPopWhile (inMin_r : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) × ℕ
  | [], acc => ([], acc)
  | (l, seg) :: rest, acc =>
    if inMin_r ≤ l then dagPopWhile inMin_r rest (max acc seg)
    else ((l, seg) :: rest, acc)

/-- One monotone-stack step at index `r`: pop dead candidates (`l ≥ dagInMin G r`), merge their
`outMax` into the surviving top, emit `(order[l_top], order[r])` if `seg_top ≤ r`, and push
`(r, dagOutMax G r)`. -/
@[expose] def dagStackStep (G : Graph) (r : ℕ)
    (st : List (ℕ × ℕ) × List (Fin G.n × Fin G.n)) :
    List (ℕ × ℕ) × List (Fin G.n × Fin G.n) :=
  let (stk, out) := st
  let (stk1, acc) := dagPopWhile (dagInMin G r) stk 0
  match stk1 with
  | [] => ([(r, dagOutMax G r)], out)
  | (l, seg) :: rest =>
    let newSeg := max seg acc
    let out' :=
      if h : newSeg ≤ r ∧ l < (dagOrder G).length ∧ r < (dagOrder G).length then
        out ++ [((dagOrder G)[l]'h.2.1, (dagOrder G)[r]'h.2.2)]
      else out
    ((r, dagOutMax G r) :: (l, newSeg) :: rest, out')

theorem dagPopWhile_nil (m acc : ℕ) : dagPopWhile m [] acc = ([], acc) := rfl

theorem dagPopWhile_cons (m : ℕ) (hd : ℕ × ℕ) (rest : List (ℕ × ℕ)) (acc : ℕ) :
    dagPopWhile m (hd :: rest) acc =
      if m ≤ hd.1 then dagPopWhile m rest (max acc hd.2) else (hd :: rest, acc) := rfl

theorem dagStackStep_of_pop_nil {G : Graph} {r acc : ℕ} {stk : List (ℕ × ℕ)}
    {out : List (Fin G.n × Fin G.n)} (h : dagPopWhile (dagInMin G r) stk 0 = ([], acc)) :
    dagStackStep G r (stk, out) = ([(r, dagOutMax G r)], out) := by
  unfold dagStackStep; dsimp only; rw [h]

theorem dagStackStep_of_pop_cons {G : Graph} {r l seg acc : ℕ} {stk rest : List (ℕ × ℕ)}
    {out : List (Fin G.n × Fin G.n)}
    (h : dagPopWhile (dagInMin G r) stk 0 = ((l, seg) :: rest, acc)) :
    dagStackStep G r (stk, out) = ((r, dagOutMax G r) :: (l, max seg acc) :: rest,
      if h' : max seg acc ≤ r ∧ l < (dagOrder G).length ∧ r < (dagOrder G).length then
        out ++ [((dagOrder G)[l]'h'.2.1, (dagOrder G)[r]'h'.2.2)] else out) := by
  unfold dagStackStep; dsimp only; rw [h]

/-- Pure functional specification of Engine 1: `O(n)` monotone-stack enumeration of all weak
superbubbles of a DAG `G`. -/
@[expose] def dagSuperbubbles (G : Graph) : List (Fin G.n × Fin G.n) :=
  ((List.range G.n).foldl (fun st r => dagStackStep G r st) ([], [])).2

/-- Stack invariant before processing index `r`:
1. Stack entries (top-at-head) have strictly decreasing left endpoints `< r`.
2. A left endpoint `l < r` appears on the stack iff `∀ i, l < i → i < r → l + 1 ≤ dagInMin G i`.
3. Each entry `(l, seg)` covers `[l, upper)` (where `upper` is the entry above it, or `r` for the
   top) with `∀ B, seg ≤ B ↔ ∀ i, l ≤ i → i < upper → dagOutMax G i ≤ B`. -/
private def StackSegsOK (G : Graph) : List (ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | (l, seg) :: rest, hi =>
    l < hi ∧
    (∀ B, seg ≤ B ↔ ∀ i, l ≤ i → i < hi → dagOutMax G i ≤ B) ∧
    StackSegsOK G rest l

private theorem stackSegsOK_lt {G : Graph} :
    ∀ {stk : List (ℕ × ℕ)} {hi : ℕ}, StackSegsOK G stk hi → ∀ p ∈ stk, p.1 < hi
  | [], _, _, _, hp => by simp at hp
  | (l, seg) :: rest, hi, ⟨hl, _, hrest⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hl
    · exact lt_trans (stackSegsOK_lt hrest p hp') hl

private theorem stackSegsOK_head_ge {G : Graph} {l seg hi : ℕ} {rest : List (ℕ × ℕ)}
    (hok : StackSegsOK G ((l, seg) :: rest) hi) {l' : ℕ} (hl' : ∃ s, (l', s) ∈ (l, seg) :: rest) :
    l' ≤ l := by
  obtain ⟨s, hs⟩ := hl'
  rcases List.mem_cons.mp hs with h | h
  · injection h with h1 _; exact le_of_eq h1
  · exact le_of_lt (stackSegsOK_lt hok.2.2 (l', s) h)

/-- Specification of `dagPopWhile`: pops all entries with `l ≥ thresh`, preserving `StackSegsOK`
and collecting the exact range maximum over `[hi', r)` into `acc'`. -/
private theorem dagPopWhile_spec (G : Graph) (thresh : ℕ) :
    ∀ (stk : List (ℕ × ℕ)) (hi acc r : ℕ),
      hi ≤ r →
      StackSegsOK G stk hi →
      (∀ B, acc ≤ B ↔ ∀ i, hi ≤ i → i < r → dagOutMax G i ≤ B) →
      let (stk', acc') := dagPopWhile thresh stk acc
      match stk' with
      | [] =>
        (∀ p ∈ stk, thresh ≤ p.1)
      | (l, seg) :: rest =>
        l < thresh ∧
        (∃ hi', l < hi' ∧ hi' ≤ r ∧
          StackSegsOK G ((l, seg) :: rest) hi' ∧
          (∀ B, acc' ≤ B ↔ ∀ i, hi' ≤ i → i < r → dagOutMax G i ≤ B)) ∧
        (∀ l', (∃ s, (l', s) ∈ (l, seg) :: rest) ↔ (∃ s, (l', s) ∈ stk) ∧ l' < thresh)
  | [], hi, acc, r, _, _, _ => by
    simp [dagPopWhile]
  | (l, seg) :: rest, hi, acc, r, hhir, ⟨hl_hi, hseg, hrest⟩, hacc => by
    unfold dagPopWhile
    by_cases hpop : thresh ≤ l
    · rw [ite_eq_left hpop]
      have hacc' : ∀ B, max acc seg ≤ B ↔ ∀ i, l ≤ i → i < r → dagOutMax G i ≤ B := by
        intro B
        rw [Nat.max_le, hacc B, hseg B]
        constructor
        · intro ⟨h1, h2⟩ i hli hir
          by_cases hlt : i < hi
          · exact h2 i hli hlt
          · exact h1 i (by omega) hir
        · intro h
          exact ⟨fun i h1 h2 => h i (by omega) h2, fun i h1 h2 => h i h1 (by omega)⟩
      have ih := dagPopWhile_spec G thresh rest l (max acc seg) r (by omega) hrest hacc'
      cases hres : dagPopWhile thresh rest (max acc seg) with
      | mk stk' acc' =>
        rw [hres] at ih
        cases stk' with
        | nil =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hpop
          · exact ih p hp'
        | cons top rest' =>
          rcases top with ⟨lt, st⟩
          refine ⟨ih.1, ih.2.1, fun l' => ?_⟩
          rw [ih.2.2 l']
          constructor
          · rintro ⟨⟨s, hs⟩, hlt⟩
            exact ⟨⟨s, List.mem_cons_of_mem _ hs⟩, hlt⟩
          · rintro ⟨⟨s, hs⟩, hlt⟩
            rcases List.mem_cons.mp hs with heq | hs'
            · injection heq with h1 _; omega
            · exact ⟨⟨s, hs'⟩, hlt⟩
    · rw [ite_eq_right hpop]
      refine ⟨by omega, ⟨hi, hl_hi, hhir, ⟨hl_hi, hseg, hrest⟩, hacc⟩, fun l' => ?_⟩
      constructor
      · intro ⟨s, hs⟩
        refine ⟨⟨s, hs⟩, ?_⟩
        have hle := stackSegsOK_head_ge ⟨hl_hi, hseg, hrest⟩ ⟨s, hs⟩
        omega
      · exact fun h => h.1

private def DagStackInv (G : Graph) (r : ℕ) (st : List (ℕ × ℕ) × List (Fin G.n × Fin G.n)) :
    Prop :=
  StackSegsOK G st.1 r ∧
  (∀ l, (∃ s, (l, s) ∈ st.1) ↔ l < r ∧ ∀ i, l < i → i < r → l + 1 ≤ dagInMin G i) ∧
  st.2.Nodup ∧
  st.2.length ≤ r ∧
  (∀ u v : Fin G.n, (u, v) ∈ st.2 ↔
    dagPos G v < r ∧ IsWeakSuperbubbleSimplified (toDigraph G) u v)

private theorem dagStackStep_preserves {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G))
    {r : ℕ} (hr : r < G.n) {st : List (ℕ × ℕ) × List (Fin G.n × Fin G.n)}
    (hinv : DagStackInv G r st) :
    DagStackInv G (r + 1) (dagStackStep G r st) := by
  rcases st with ⟨stk, out⟩
  obtain ⟨hsegs, hmem_stk, hnd, hlen, hout⟩ := hinv
  dsimp only at hsegs hmem_stk hnd hlen hout
  have hlen_ord : (dagOrder G).length = G.n := length_dagOrder hacyc
  have hpop := dagPopWhile_spec G (dagInMin G r) stk r 0 r le_rfl hsegs
    (fun B => ⟨fun _ i h1 h2 => absurd h1 (by omega), fun _ => Nat.zero_le B⟩)
  unfold dagStackStep
  dsimp only
  cases hpw : dagPopWhile (dagInMin G r) stk 0 with
  | mk stk1 acc =>
    rw [hpw] at hpop
    dsimp only at hpop ⊢
    have hno_in_ok : stk1 = [] → ∀ l < r, ¬(∀ i, l < i → i ≤ r → l + 1 ≤ dagInMin G i) := by
      intro hnil l hlr hok
      rw [hnil] at hpop
      obtain ⟨s, hs⟩ := (hmem_stk l).mpr ⟨hlr, fun i h1 h2 => hok i h1 (by omega)⟩
      have hge := hpop (l, s) hs
      have hle := hok r hlr le_rfl
      omega
    cases stk1 with
    | nil =>
      dsimp only
      refine ⟨⟨Nat.lt_succ_self r, fun B => ⟨fun h i _ _ => by rw [show i = r by omega]; exact h,
          fun h => h r le_rfl (Nat.lt_succ_self r)⟩, trivial⟩, fun l' => ?_, hnd,
        by dsimp only; omega, fun u v => ?_⟩
      · constructor
        · rintro ⟨s, hs⟩; simp only [List.mem_singleton, Prod.mk.injEq] at hs
          rw [hs.1]; exact ⟨Nat.lt_succ_self r, fun _ _ _ => by omega⟩
        · rintro ⟨hl', hok⟩
          by_cases hlt : l' < r
          · exact absurd (fun i h1 h2 => hok i h1 (by omega)) (hno_in_ok rfl l' hlt)
          · rw [show l' = r by omega]; exact ⟨dagOutMax G r, List.mem_singleton.mpr rfl⟩
      · rw [hout u v]; refine ⟨fun ⟨_, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ?_⟩
        by_cases hlt : dagPos G v < r
        · exact ⟨hlt, h2⟩
        · have hpv : dagPos G v = r := by omega
          have hv_eq : v = (dagOrder G)[r]'(by omega) :=
            (getElem_dagOrder_dagPos hacyc v).symm.trans (by congr 1)
          have hu_eq : u = (dagOrder G)[dagPos G u]'(by rw [hlen_ord]; exact dagPos_lt hacyc u) :=
            (getElem_dagOrder_dagPos hacyc u).symm
          have hmin := (dag_minAB_iff hacyc (dagPos_lt hacyc u) hr).mp (by
            simpa [← hu_eq, ← hv_eq] using h2)
          exact absurd hmin.1.2.2.2 (hno_in_ok rfl (dagPos G u) hmin.1.1)
    | cons top rest =>
      rcases top with ⟨l, seg⟩; dsimp only
      obtain ⟨hl_lt_min, ⟨hi', hl_hi', hhi'_r, hsegs1, hacc⟩, hmem1⟩ := hpop
      have hl_lt_r : l < r := lt_of_lt_of_le hl_hi' hhi'_r
      have hnewSeg : ∀ B, max seg acc ≤ B ↔ ∀ i, l ≤ i → i < r → dagOutMax G i ≤ B := by
        intro B; rw [Nat.max_le, hsegs1.2.1 B, hacc B]
        exact ⟨fun ⟨h1, h2⟩ i hli hir =>
            if hlt : i < hi' then h1 i hli hlt else h2 i (by omega) hir,
          fun h => ⟨fun i h1 h2 => h i h1 (by omega), fun i h1 h2 => h i (by omega) h2⟩⟩
      have hmem_stk1_iff : ∀ l',
          (∃ s, (l', s) ∈ (l, seg) :: rest) ↔
            l' < r ∧ ∀ i, l' < i → i ≤ r → l' + 1 ≤ dagInMin G i := by
        intro l'; rw [hmem1 l', hmem_stk l']
        exact ⟨fun ⟨⟨hl'r, hok⟩, hl'min⟩ => ⟨hl'r, fun i h1 h2 =>
            if hir : i < r then hok i h1 hir else by rw [show i = r by omega]; omega⟩,
          fun ⟨hl'r, hok⟩ => ⟨⟨hl'r, fun i h1 h2 => hok i h1 (by omega)⟩,
            by have := hok r hl'r le_rfl; omega⟩⟩
      have hmax_l : ∀ l', l' < r → (∀ i, l' < i → i ≤ r → l' + 1 ≤ dagInMin G i) → l' ≤ l :=
        fun l' hl'r hok => stackSegsOK_head_ge hsegs1 ((hmem_stk1_iff l').mpr ⟨hl'r, hok⟩)
      have hl_in_ok : ∀ i, l < i → i ≤ r → l + 1 ≤ dagInMin G i :=
        ((hmem_stk1_iff l).mp ⟨seg, List.mem_cons_self⟩).2
      have hsegs_next : StackSegsOK G ((r, dagOutMax G r) :: (l, max seg acc) :: rest) (r + 1) :=
        ⟨Nat.lt_succ_self r, fun _ => ⟨fun h i _ _ => by rw [show i = r by omega]; exact h,
          fun h => h r le_rfl (Nat.lt_succ_self r)⟩, hl_lt_r, hnewSeg, hsegs1.2.2⟩
      have hmem_next : ∀ l',
          (∃ s, (l', s) ∈ (r, dagOutMax G r) :: (l, max seg acc) :: rest) ↔
            l' < r + 1 ∧ ∀ i, l' < i → i < r + 1 → l' + 1 ≤ dagInMin G i := by
        intro l'
        constructor
        · rintro ⟨s, hs⟩
          rcases List.mem_cons.mp hs with h1 | hs'
          · injection h1 with h1 _; rw [h1]
            exact ⟨Nat.lt_succ_self r, fun i h1 h2 => by omega⟩
          · have hs_orig : ∃ s₀, (l', s₀) ∈ (l, seg) :: rest := by
              rcases List.mem_cons.mp hs' with h2 | h3
              · injection h2 with h2 _; rw [h2]; exact ⟨seg, List.mem_cons_self⟩
              · exact ⟨s, List.mem_cons_of_mem _ h3⟩
            obtain ⟨hl'r, hok⟩ := (hmem_stk1_iff l').mp hs_orig
            exact ⟨by omega, fun i h1 h2 => hok i h1 (by omega)⟩
        · rintro ⟨hl'r1, hok⟩
          by_cases hlt : l' < r
          · obtain ⟨s₀, hs₀⟩ := (hmem_stk1_iff l').mpr ⟨hlt, fun i h1 h2 => hok i h1 (by omega)⟩
            rcases List.mem_cons.mp hs₀ with h2 | h3
            · injection h2 with h2 _; rw [h2]
              exact ⟨max seg acc, List.mem_cons_of_mem _ List.mem_cons_self⟩
            · exact ⟨s₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)⟩
          · rw [show l' = r by omega]; exact ⟨dagOutMax G r, List.mem_cons_self⟩
      by_cases hcond : max seg acc ≤ r ∧ l < (dagOrder G).length ∧ r < (dagOrder G).length
      · rw [dite_eq_left hcond]
        set s_v := (dagOrder G)[l]'hcond.2.1
        set t_v := (dagOrder G)[r]'hcond.2.2
        have hps : dagPos G s_v = l := dagPos_getElem_dagOrder hacyc (by omega)
        have hpt : dagPos G t_v = r := dagPos_getElem_dagOrder hacyc hr
        have hmin_lr : IsWeakSuperbubbleSimplified (toDigraph G) s_v t_v := by
          rw [dag_minAB_iff hacyc (by omega) hr]
          refine ⟨⟨hl_lt_r, hr, (hnewSeg r).mp hcond.1, hl_in_ok⟩, fun m hlm hmr hm_ab => ?_⟩
          have := hmax_l m hmr hm_ab.2.2.2
          omega
        have hnot_mem : (s_v, t_v) ∉ out := fun h => by
          have := ((hout s_v t_v).mp h).1; omega
        refine ⟨hsegs_next, hmem_next, ?_, by simp; omega, fun u v => ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun p hp q hq heq => ?_⟩
          rw [List.mem_singleton] at hq
          subst hq; subst heq; exact hnot_mem hp
        · rw [List.mem_append, List.mem_singleton, Prod.mk.injEq, hout u v]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, hmin_lr⟩
          · rintro ⟨hpv, hws⟩
            by_cases hlt : dagPos G v < r
            · exact Or.inl ⟨hlt, hws⟩
            · have hpv_eq : dagPos G v = r := by omega
              have hv_eq : v = t_v := (getElem_dagOrder_dagPos hacyc v).symm.trans (by congr 1)
              subst hv_eq
              have hu_eq : u = s_v := weakSuperbubble_entrance_unique hws hmin_lr
              exact Or.inr ⟨hu_eq, rfl⟩
      · rw [dite_eq_right hcond]
        have hnot_le : ¬(max seg acc ≤ r) := fun h => hcond ⟨h, by omega, by omega⟩
        refine ⟨hsegs_next, hmem_next, hnd, by dsimp only; omega, fun u v => ?_⟩
        rw [hout u v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨hpv, hws⟩
          by_cases hlt : dagPos G v < r
          · exact ⟨hlt, hws⟩
          · have hpv_eq : dagPos G v = r := by omega
            have hv_eq : v = (dagOrder G)[r]'(by omega) :=
              (getElem_dagOrder_dagPos hacyc v).symm.trans (by congr 1)
            have hu_eq : u = (dagOrder G)[dagPos G u]'(by rw [hlen_ord]; exact dagPos_lt hacyc u) :=
              (getElem_dagOrder_dagPos hacyc u).symm
            have hmin := (dag_minAB_iff hacyc (dagPos_lt hacyc u) hr).mp (by
              simpa [← hu_eq, ← hv_eq] using hws)
            have hu_le_l : dagPos G u ≤ l := hmax_l (dagPos G u) hmin.1.1 hmin.1.2.2.2
            have hseg_le : max seg acc ≤ r :=
              (hnewSeg r).mpr fun i hli hir => hmin.1.2.2.1 i (by omega) hir
            exact absurd hseg_le hnot_le

private theorem dagStackInv_foldl {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) :
    ∀ k ≤ G.n, DagStackInv G k ((List.range k).foldl (fun st r => dagStackStep G r st) ([], []))
  | 0, _ => ⟨trivial, fun _ => by simp, List.nodup_nil, le_rfl, fun _ _ => by simp⟩
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact dagStackStep_preserves hacyc (by omega) (dagStackInv_foldl hacyc k (by omega))

/-- **Exactness of Engine 1 (`dagSuperbubbles`):** For any acyclic `G`, `dagSuperbubbles G` is
duplicate-free and contains `(u, v)` if and only if `(u, v)` is a weak superbubble of `toDigraph G`.
-/
theorem dagSuperbubbles_spec {G : Graph} (hacyc : IsDigraphAcyclic (toDigraph G)) :
    (dagSuperbubbles G).Nodup ∧
    ∀ u v : Fin G.n,
      (u, v) ∈ dagSuperbubbles G ↔ IsWeakSuperbubbleSimplified (toDigraph G) u v := by
  have hinv := dagStackInv_foldl hacyc G.n le_rfl
  refine ⟨hinv.2.2.1, fun u v => ?_⟩
  rw [dagSuperbubbles, hinv.2.2.2.2 u v]; exact ⟨fun h => h.2, fun h => ⟨dagPos_lt hacyc v, h⟩⟩

/-- Any DAG has at most `G.n` weak superbubbles emitted by `dagSuperbubbles G`. -/
theorem length_dagSuperbubbles_le (G : Graph) : (dagSuperbubbles G).length ≤ G.n := by
  have hstep : ∀ (k : ℕ),
      ((List.range k).foldl (fun st r => dagStackStep G r st) ([], [])).2.length ≤ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k).foldl (fun st r => dagStackStep G r st) ([], [])
      unfold dagStackStep; dsimp only
      rcases dagPopWhile (dagInMin G k) st.1 0 with ⟨stk1, acc⟩
      cases stk1 with
      | nil => dsimp only; omega
      | cons _ _ =>
        dsimp only; split_ifs
        · simp only [List.length_append, List.length_singleton]; omega
        · omega
  exact hstep G.n

end Papers.arxiv_2605_13074

