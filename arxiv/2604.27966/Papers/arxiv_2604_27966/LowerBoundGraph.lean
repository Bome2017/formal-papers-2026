module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2604_27966.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound Graph Constructions and Theorem 3 (`arXiv:2604.27966`, Section 5.1)

This module proves the combinatorial lower bound on the covering value of any `(L, f)`-replacement
path covering (Theorem 3, `thm:lower-bound`, `main.tex:331-336`) and formalizes the binary
inner-tree hierarchy of Section 5.1 (`subsec:lower_construction`, `main.tex:1243-1432`).

## Main definitions

* `Papers.arxiv_2604_27966.WeightedDigraph.embed`: vertex-padding embedding of a weighted
  digraph into a larger vertex type.
* `Papers.arxiv_2604_27966.cycleDigraph`: positively unit-weighted directed `k`-cycle used for
  small `n ≤ (L + 1) * min f L`.
* `Papers.arxiv_2604_27966.gridDigraph`: layered DAG compression of the inner-tree hierarchy on
  `(r + 1) * (m + 1) + 1 ≤ (L + 1) * min f L` vertices forcing `∑_{i=0}^{f-1} (L - 2).choose i`
  distinct subgraphs.

## Main results

* `Papers.arxiv_2604_27966.rpc_coveringValue_ge_of_skew_system`: general skew-Bollobás lower
  bound for any family of uniquely shortest replacement paths.
* `Papers.arxiv_2604_27966.theorem_lower_bound`: Theorem 3 (`thm:lower-bound`,
  `main.tex:331-336`) for all positive integers `n, f, L` with `L ≥ 2`.
-/

public section

namespace Papers.arxiv_2604_27966

/-! ### General Skew-Bollobás Lower Bound and Vertex Padding -/

/-- If a graph admits a family of `|ι|` replacement-path queries `(s_i, t_i, F_i)` whose unique
shortest paths `P_i` have length `≤ L` and pairwise cross-intersect (`P_i ∩ F_j ≠ ∅` or
`P_j ∩ F_i ≠ ∅` for `i ≠ j`), then every `(L, f)`-RPC has covering value at least `|ι|`. -/
theorem rpc_coveringValue_ge_of_skew_system {V ι : Type*} [Fintype ι]
    (W : WeightedDigraph V) {L f : ℕ} (C : ReplacementPathCovering W L f)
    (F : ι → Finset (V × V)) (s t : ι → V)
    (hF_adj : ∀ i, ∀ e ∈ F i, W.graph.Adj e.1 e.2)
    (hF_card : ∀ i, (F i).card ≤ f)
    (P : ∀ i, Walk (W.deleteEdges (F i : Set (V × V))).graph (s i) (t i))
    (hP_len : ∀ i, (P i).length ≤ L)
    (hP_uniq : ∀ i (q : Walk (W.deleteEdges (F i : Set (V × V))).graph (s i) (t i)),
      q.weight (W.deleteEdges (F i : Set (V × V))) ≤
        (P i).weight (W.deleteEdges (F i : Set (V × V))) →
      ∀ e ∈ (P i).edges, e ∈ q.edges)
    (hP_short : ∀ i, IsShortestPath (W.deleteEdges (F i : Set (V × V))) (P i))
    (hsep : ∀ i j, i ≠ j →
      (∃ e ∈ (P i).edges, e ∈ F j) ∨ (∃ e ∈ (P j).edges, e ∈ F i)) :
    Fintype.card ι ≤ C.coveringValue := by
  classical
  have hcov : ∀ i : ι, ∃ H ∈ C.subgraphs,
      (∀ e ∈ F i, ¬ H.Adj e.1 e.2) ∧ (∀ e ∈ (P i).edges, H.Adj e.1 e.2) := by
    intro i
    have hsp : HasHopShortReplacementPath W L (F i : Set (V × V)) (s i) (t i) :=
      ⟨P i, hP_short i, hP_len i⟩
    obtain ⟨H, hHq, q, hq_sp, _, hq_H⟩ := C.covers (F i) (hF_adj i) (hF_card i) (s i) (t i) hsp
    refine ⟨H, C.query_subset (F i) (hF_adj i) (hF_card i) hHq,
      C.avoids_faults (F i) (hF_adj i) (hF_card i) H hHq, ?_⟩
    intro e he
    have hle : q.weight (W.deleteEdges (F i : Set (V × V))) ≤
        (P i).weight (W.deleteEdges (F i : Set (V × V))) := hq_sp (P i)
    exact hq_H e (hP_uniq i q hle e he)
  choose H hH_mem hH_avoid hH_has using hcov
  have hinj : Function.Injective H := by
    intro i j hij
    by_contra hne
    rcases hsep i j hne with ⟨e, heP, heF⟩ | ⟨e, heP, heF⟩
    · have h1 := hH_has i e heP
      rw [hij] at h1
      exact hH_avoid j e heF h1
    · have h1 := hH_has j e heP
      rw [← hij] at h1
      exact hH_avoid i e heF h1
  calc Fintype.card ι
      = (Finset.univ : Finset ι).card := by simp
    _ = (Finset.univ.image H).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ C.subgraphs.card := Finset.card_le_card (by
        intro G hG
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hG
        exact hH_mem i)
    _ = C.coveringValue := rfl

/-- Embed a positively weighted digraph `W` on `α` into a larger vertex type `β` along an
injection `e : α ↪ β`, adding isolated vertices outside `Set.range e`. -/
noncomputable def WeightedDigraph.embed {α β : Type*} (W : WeightedDigraph α) (e : α ↪ β) :
    WeightedDigraph β := by
  classical
  exact
    { graph := ⟨fun x y ↦ ∃ u v, e u = x ∧ e v = y ∧ W.graph.Adj u v⟩
      weight := fun x y ↦
        if h : ∃ u v, e u = x ∧ e v = y then W.weight h.choose h.choose_spec.choose else 1
      weight_pos := by
        intro x y hxy
        obtain ⟨u, v, rfl, rfl, hadj⟩ := hxy
        have hex : ∃ u' v', e u' = e u ∧ e v' = e v := ⟨u, v, rfl, rfl⟩
        rw [dite_eq_left hex]
        have hu : hex.choose = u := e.injective hex.choose_spec.choose_spec.1
        have hv : hex.choose_spec.choose = v := e.injective hex.choose_spec.choose_spec.2
        have hwt : W.weight hex.choose hex.choose_spec.choose = W.weight u v :=
          congrArg₂ W.weight hu hv
        rw [hwt]
        exact W.weight_pos hadj }

private theorem embed_adj_iff {α β : Type*} (W : WeightedDigraph α) (e : α ↪ β) (u v : α) :
    (W.embed e).graph.Adj (e u) (e v) ↔ W.graph.Adj u v := by
  classical
  constructor
  · rintro ⟨u', v', hu, hv, hadj⟩
    rw [← e.injective hu, ← e.injective hv]
    exact hadj
  · intro hadj
    exact ⟨u, v, rfl, rfl, hadj⟩

private theorem embed_weight_eq {α β : Type*} (W : WeightedDigraph α) (e : α ↪ β) (u v : α) :
    (W.embed e).weight (e u) (e v) = W.weight u v := by
  classical
  unfold WeightedDigraph.embed
  have hex : ∃ u' v', e u' = e u ∧ e v' = e v := ⟨u, v, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hu : hex.choose = u := e.injective hex.choose_spec.choose_spec.1
  have hv : hex.choose_spec.choose = v := e.injective hex.choose_spec.choose_spec.2
  exact congrArg₂ W.weight hu hv

private def liftWalk {α β : Type*} {W : WeightedDigraph α} (e : α ↪ β)
    {F : Set (α × α)} {u v : α} :
    Walk (W.deleteEdges F).graph u v →
      Walk ((W.embed e).deleteEdges ((fun p : α × α ↦ (e p.1, e p.2)) '' F)).graph (e u) (e v)
  | .nil => .nil
  | .cons h p =>
    .cons ⟨(embed_adj_iff W e _ _).mpr h.1, by
      rintro ⟨⟨a, b⟩, hab, heq⟩
      simp only [Prod.mk.injEq] at heq
      have ha : a = _ := e.injective heq.1
      have hb : b = _ := e.injective heq.2
      subst ha; subst hb
      exact h.2 hab⟩ (liftWalk e p)

private theorem liftWalk_length {α β : Type*} {W : WeightedDigraph α} (e : α ↪ β)
    {F : Set (α × α)} {u v : α} (p : Walk (W.deleteEdges F).graph u v) :
    (liftWalk e p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem liftWalk_weight {α β : Type*} {W : WeightedDigraph α} (e : α ↪ β)
    {F : Set (α × α)} {u v : α} (p : Walk (W.deleteEdges F).graph u v) :
    (liftWalk e p).weight ((W.embed e).deleteEdges ((fun p : α × α ↦ (e p.1, e p.2)) '' F)) =
      p.weight (W.deleteEdges F) := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    change (W.embed e).weight (e _) (e _) + _ = W.weight _ _ + _
    rw [embed_weight_eq, ih]

private theorem pullWalk {α β : Type*} {W : WeightedDigraph α} (e : α ↪ β)
    {F : Set (α × α)} {F' : Set (β × β)}
    (hF' : F' = (fun p : α × α ↦ (e p.1, e p.2)) '' F) :
    ∀ {x y : β} (q : Walk ((W.embed e).deleteEdges F').graph x y)
      {u v : α} (_ : e u = x) (_ : e v = y),
      ∃ p : Walk (W.deleteEdges F).graph u v,
        p.length = q.length ∧
        p.weight (W.deleteEdges F) = q.weight ((W.embed e).deleteEdges F') ∧
        q.edges = p.edges.map (fun xy ↦ (e xy.1, e xy.2))
  | _, _, .nil, u, v, hu, hv => by
    have huv : u = v := e.injective (hu.trans hv.symm)
    subst huv
    exact ⟨.nil, rfl, rfl, rfl⟩
  | _, _, .cons h q', u, v, hu, hv => by
    obtain ⟨a, b, ha, hb, hadj⟩ := h.1
    have hua : u = a := e.injective (hu.trans ha.symm)
    subst hua
    have hnot : (u, b) ∉ F := by
      intro hmem
      apply h.2
      rw [hF']
      exact ⟨(u, b), hmem, Prod.ext ha hb⟩
    obtain ⟨p', hlen, hwt, hedges⟩ := pullWalk e hF' q' hb hv
    refine ⟨.cons ⟨hadj, hnot⟩ p', congrArg Nat.succ hlen, ?_, ?_⟩
    · change W.weight u b + p'.weight (W.deleteEdges F) =
        (W.embed e).weight _ _ + q'.weight ((W.embed e).deleteEdges F')
      have hw1 : (W.embed e).weight (e u) (e b) = W.weight u b := embed_weight_eq W e u b
      have hw2 : (W.embed e).weight (e u) (e b) = (W.embed e).weight _ _ :=
        congrArg₂ (W.embed e).weight ha hb
      linarith
    · simp only [Walk.edges_cons, hedges]
      exact congrArg (· :: _) (Prod.ext ha.symm hb.symm)

/-- Padding a weighted digraph with isolated vertices along an embedding `e : α ↪ β` preserves
every replacement-path-covering lower bound: any `(L, f)`-RPC for `W.embed e` induces an
`(L, f)`-RPC for `W` with no larger covering value. -/
theorem coveringValue_embed_ge {α β : Type*} (W : WeightedDigraph α) (e : α ↪ β) {L f : ℕ}
    (C : ReplacementPathCovering (W.embed e) L f) :
    ∃ C₀ : ReplacementPathCovering W L f, C₀.coveringValue ≤ C.coveringValue := by
  classical
  let pullGraph : Digraph β → Digraph α := fun H ↦ ⟨fun u v ↦ H.Adj (e u) (e v)⟩
  let mapEdge : α × α → β × β := fun p ↦ (e p.1, e p.2)
  refine ⟨{
    subgraphs := C.subgraphs.image pullGraph
    isSubgraph := by
      intro H hH u v huv
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
      exact (embed_adj_iff W e u v).mp (C.isSubgraph G hG huv)
    query := fun F ↦ (C.query (F.image mapEdge)).image pullGraph
    query_subset := by
      intro F hF hcard H hH
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
      have hF' : ∀ xy ∈ F.image mapEdge, (W.embed e).graph.Adj xy.1 xy.2 := by
        intro xy hxy
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hxy
        exact (embed_adj_iff W e ab.1 ab.2).mpr (hF ab hab)
      have hcard' : (F.image mapEdge).card ≤ f := Finset.card_image_le.trans hcard
      exact Finset.mem_image.mpr ⟨G, C.query_subset _ hF' hcard' hG, rfl⟩
    avoids_faults := by
      intro F hF hcard H hH ab hab hadj
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
      have hF' : ∀ xy ∈ F.image mapEdge, (W.embed e).graph.Adj xy.1 xy.2 := by
        intro xy hxy
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hxy
        exact (embed_adj_iff W e pq.1 pq.2).mpr (hF pq hpq)
      have hcard' : (F.image mapEdge).card ≤ f := Finset.card_image_le.trans hcard
      exact C.avoids_faults _ hF' hcard' G hG (mapEdge ab)
        (Finset.mem_image_of_mem mapEdge hab) hadj
    covers := by
      intro F hF hcard s t ⟨p, hp_sp, hp_len⟩
      have hF' : ∀ xy ∈ F.image mapEdge, (W.embed e).graph.Adj xy.1 xy.2 := by
        intro xy hxy
        obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hxy
        exact (embed_adj_iff W e pq.1 pq.2).mpr (hF pq hpq)
      have hcard' : (F.image mapEdge).card ≤ f := Finset.card_image_le.trans hcard
      have hset : ((F.image mapEdge : Finset (β × β)) : Set (β × β)) =
          mapEdge '' (F : Set (α × α)) := by
        ext xy; simp [mapEdge]
      have hsp' : HasHopShortReplacementPath (W.embed e) L
          ((F.image mapEdge : Finset (β × β)) : Set (β × β)) (e s) (e t) := by
        rw [hset]
        refine ⟨liftWalk e p, ?_, by rw [liftWalk_length]; exact hp_len⟩
        intro q
        obtain ⟨p', _, hp'_wt, _⟩ := pullWalk e rfl q rfl rfl
        rw [liftWalk_weight, ← hp'_wt]
        exact hp_sp p'
      obtain ⟨G, hGq, q, hq_sp, hq_len, hq_G⟩ :=
        C.covers _ hF' hcard' (e s) (e t) hsp'
      obtain ⟨p', hp'_len, hp'_wt, hp'_edges⟩ := pullWalk e hset q rfl rfl
      refine ⟨pullGraph G, Finset.mem_image.mpr ⟨G, hGq, rfl⟩, p', ?_,
        hp'_len.trans_le hq_len, ?_⟩
      · intro r
        have hlift_sp : (liftWalk e r).weight
            ((W.embed e).deleteEdges (mapEdge '' (F : Set (α × α)))) =
            r.weight (W.deleteEdges F) := liftWalk_weight e r
        have hq_le : q.weight ((W.embed e).deleteEdges
            ((F.image mapEdge : Finset (β × β)) : Set (β × β))) ≤
            r.weight (W.deleteEdges F) := by
          have hwt_cast : ∀ {S₁ S₂ : Set (β × β)} (hs : S₁ = S₂)
              (w : Walk ((W.embed e).deleteEdges S₁).graph (e s) (e t)),
              (hs ▸ w : Walk ((W.embed e).deleteEdges S₂).graph (e s) (e t)).weight
                ((W.embed e).deleteEdges S₂) =
                w.weight ((W.embed e).deleteEdges S₁) := by
            rintro _ _ rfl _; rfl
          have h1 := hq_sp (hset.symm ▸ liftWalk e r)
          have h2 := hwt_cast hset.symm (liftWalk e r)
          linarith
        linarith
      · intro ab hab
        have hmem : mapEdge ab ∈ q.edges := by
          rw [hp'_edges]
          exact List.mem_map_of_mem hab
        exact hq_G (mapEdge ab) hmem
  }, Finset.card_image_le⟩

/-! ### Shared Base-`(m + 3)` Lexicographic Comparison for Descent Weights -/

/-- Number of elements of `S ⊆ Fin m` strictly smaller than `d`. -/
@[expose] def gridLayer {m : ℕ} (S : Finset (Fin m)) (d : ℕ) : ℕ :=
  (S.filter (fun x ↦ x.val < d)).card

/-- `gridLayer S 0 = 0`. -/
theorem gridLayer_zero {m : ℕ} (S : Finset (Fin m)) : gridLayer S 0 = 0 := by
  simp [gridLayer]

/-- `gridLayer S d = 0` when every element of `S` has value at least `d`. -/
theorem gridLayer_eq_zero {m : ℕ} (S : Finset (Fin m)) (d : ℕ) (h : ∀ z ∈ S, d ≤ z.val) :
    gridLayer S d = 0 := by
  unfold gridLayer
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z hz
  have := h z hz
  omega

/-- Inserting an element `a ∉ S` with `a.val < d` increments `gridLayer S d` by `1`. -/
theorem gridLayer_insert_of_lt {m : ℕ} (S : Finset (Fin m)) {a : Fin m} {d : ℕ}
    (ha : a ∉ S) (had : a.val < d) :
    gridLayer (insert a S) d = gridLayer S d + 1 := by
  unfold gridLayer
  have hfeq : (insert a S).filter (fun z ↦ z.val < d) =
      insert a (S.filter (fun z ↦ z.val < d)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz', hzlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hz', hzlt⟩
    · rintro (rfl | ⟨hz', hzlt⟩)
      · exact ⟨Or.inl rfl, had⟩
      · exact ⟨Or.inr hz', hzlt⟩
  rw [hfeq, Finset.card_insert_of_notMem (by simp [ha])]

/-- If `S` contains an element `y` with `d ≤ y.val`, then `gridLayer S d < S.card`. -/
theorem gridLayer_lt_card {m : ℕ} (S : Finset (Fin m)) {y : Fin m} {d : ℕ}
    (hy : y ∈ S) (hdy : d ≤ y.val) :
    gridLayer S d < S.card := by
  unfold gridLayer
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq ↦ by
      have hyf : y ∈ S.filter (fun z ↦ z.val < d) := by rw [heq]; exact hy
      have := (Finset.mem_filter.mp hyf).2
      omega⟩)

/-- `gridLayer S d ≤ S.card`. -/
theorem gridLayer_le_card {m : ℕ} (S : Finset (Fin m)) (d : ℕ) :
    gridLayer S d ≤ S.card :=
  Finset.card_filter_le _ _

/-- Step formula for `gridLayer` at `d + 1`. -/
theorem gridLayer_succ {m : ℕ} (S : Finset (Fin m)) (d : Fin m) :
    gridLayer S (d.val + 1) = gridLayer S d.val + if d ∈ S then 1 else 0 := by
  unfold gridLayer
  by_cases hd : d ∈ S
  · have heq : S.filter (fun x ↦ x.val < d.val + 1) =
        insert d (S.filter (fun x ↦ x.val < d.val)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hxS, hxlt⟩
        by_cases hxeq : x = d
        · left; exact hxeq
        · right; exact ⟨hxS, by have : x.val ≠ d.val := fun h ↦ hxeq (Fin.ext h); omega⟩
      · rintro (rfl | ⟨hxS, hxlt⟩)
        · exact ⟨hd, Nat.lt_succ_self _⟩
        · exact ⟨hxS, by omega⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), ite_eq_left hd]
  · have heq : S.filter (fun x ↦ x.val < d.val + 1) = S.filter (fun x ↦ x.val < d.val) := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · intro ⟨hxS, hxlt⟩
        have hne : x ≠ d := fun h ↦ hd (h ▸ hxS)
        have hnev : x.val ≠ d.val := fun h ↦ hne (Fin.ext h)
        exact ⟨hxS, by omega⟩
      · intro ⟨hxS, hxlt⟩; exact ⟨hxS, by omega⟩
    rw [heq, ite_eq_right hd, add_zero]

private theorem baseB_sum_gap (m a : ℕ) (ha : 2 ≤ a) :
    ∑ i ∈ Finset.range a, m * (m + 3) ^ i + (m + 1) ≤ (m + 3) ^ a := by
  have hgeo : ∀ k, 1 ≤ k → (m + 2) * ∑ i ∈ Finset.range k, (m + 3) ^ i + 1 = (m + 3) ^ k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp
      | succ k' =>
        have ih' := ih (Nat.succ_pos _)
        rw [Finset.sum_range_succ, mul_add]
        calc (m + 2) * ∑ i ∈ Finset.range (k' + 1), (m + 3) ^ i +
              (m + 2) * (m + 3) ^ (k' + 1) + 1
            = ((m + 2) * ∑ i ∈ Finset.range (k' + 1), (m + 3) ^ i + 1) +
              (m + 2) * (m + 3) ^ (k' + 1) := by ring
          _ = (m + 3) ^ (k' + 1) + (m + 2) * (m + 3) ^ (k' + 1) := by rw [ih']
          _ = (m + 3) ^ (k' + 2) := by rw [pow_succ']; ring
  have hgeo_a := hgeo a (by omega)
  have hmul : ∑ i ∈ Finset.range a, m * (m + 3) ^ i = m * ∑ i ∈ Finset.range a, (m + 3) ^ i := by
    rw [Finset.mul_sum]
  rw [hmul]
  have hge : m + 3 ≤ ∑ i ∈ Finset.range a, (m + 3) ^ i := by
    have hmem : 1 ∈ Finset.range a := Finset.mem_range.mpr (by omega)
    have h1 := Finset.single_le_sum (f := fun i ↦ (m + 3) ^ i) (fun _ _ ↦ Nat.zero_le _) hmem
    simpa using h1
  nlinarith

/-- Base-`(m + 3)` lexicographic separation lemma: if `S` and `T` agree below `d₀` with
`d₀ ∈ T \ S`, then the base-`(m + 3)` weight sum of `T` exceeds that of `S` by at least `m + 1`. -/
theorem baseB_lex_gap {m r : ℕ} (S T : Finset (Fin m)) (hS : S.card ≤ r) (hT : T.card ≤ r)
    (d₀ : Fin m) (hd₀T : d₀ ∈ T) (hd₀S : d₀ ∉ S)
    (hagree : ∀ z : Fin m, z.val < d₀.val → (z ∈ T ↔ z ∈ S)) :
    ∑ x ∈ S, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val) + (m + 1) ≤
      ∑ y ∈ T, (m - y.val) * (m + 3) ^ (r - gridLayer T y.val) := by
  let S_lt := S.filter (fun x ↦ x.val < d₀.val)
  let T_lt := T.filter (fun y ↦ y.val < d₀.val)
  let S_ge := S.filter (fun x ↦ ¬ x.val < d₀.val)
  let T_ge := T.filter (fun y ↦ ¬ y.val < d₀.val)
  have hlt_eq : S_lt = T_lt := by
    ext z; simp only [S_lt, T_lt, Finset.mem_filter]
    exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨(hagree z hlt).mpr hz, hlt⟩,
           fun ⟨hz, hlt⟩ ↦ ⟨(hagree z hlt).mp hz, hlt⟩⟩
  have hlayer_lt : ∀ z : Fin m, z.val ≤ d₀.val → gridLayer S z.val = gridLayer T z.val := by
    intro z hz; unfold gridLayer; congr 1; ext w; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hw, hwlt⟩ ↦ ⟨(hagree w (lt_of_lt_of_le hwlt hz)).mpr hw, hwlt⟩,
           fun ⟨hw, hwlt⟩ ↦ ⟨(hagree w (lt_of_lt_of_le hwlt hz)).mp hw, hwlt⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ x.val < d₀.val),
      ← Finset.sum_filter_add_sum_filter_not T (fun y ↦ y.val < d₀.val)]
  have hsum_lt : ∑ x ∈ S_lt, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val) =
      ∑ y ∈ T_lt, (m - y.val) * (m + 3) ^ (r - gridLayer T y.val) := by
    rw [hlt_eq]
    refine Finset.sum_congr rfl (fun y hy ↦ ?_)
    rw [hlayer_lt y (le_of_lt (Finset.mem_filter.mp hy).2)]
  change (∑ x ∈ S_lt, _ + ∑ x ∈ S_ge, _) + (m + 1) ≤ ∑ y ∈ T_lt, _ + ∑ y ∈ T_ge, _
  rw [hsum_lt, add_assoc]
  apply Nat.add_le_add_left
  let k := gridLayer S d₀.val
  have hk_T : gridLayer T d₀.val = k := (hlayer_lt d₀ le_rfl).symm
  have hk_lt_r : k < r := by
    rw [← hk_T]
    have hlt_card : gridLayer T d₀.val < T.card := by
      unfold gridLayer
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ by
          have : d₀ ∈ T.filter (fun z ↦ z.val < d₀.val) := by rw [heq]; exact hd₀T
          simp at this⟩)
    omega
  have hd₀_in_Tge : d₀ ∈ T_ge := Finset.mem_filter.mpr ⟨hd₀T, Nat.lt_irrefl _⟩
  have hT_lower : (m - d₀.val) * (m + 3) ^ (r - k) ≤
      ∑ y ∈ T_ge, (m - y.val) * (m + 3) ^ (r - gridLayer T y.val) := by
    have := Finset.single_le_sum (f := fun y ↦ (m - y.val) * (m + 3) ^ (r - gridLayer T y.val))
      (fun _ _ ↦ Nat.zero_le _) hd₀_in_Tge
    rwa [hk_T] at this
  by_cases hSge_empty : S_ge = ∅
  · rw [hSge_empty, Finset.sum_empty, zero_add]
    have hpow : m + 3 ≤ (m + 3) ^ (r - k) := by
      calc m + 3 = (m + 3) ^ 1 := (pow_one _).symm
        _ ≤ (m + 3) ^ (r - k) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : m + 1 ≤ (m - d₀.val) * (m + 3) ^ (r - k) := by
      have : 1 ≤ m - d₀.val := by have := d₀.isLt; omega
      nlinarith
    exact h1.trans hT_lower
  · have hSge_ne : S_ge.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSge_empty
    let d₁ := S_ge.min' hSge_ne
    have hd₁_mem : d₁ ∈ S_ge := Finset.min'_mem S_ge hSge_ne
    have hd₁_S : d₁ ∈ S := (Finset.mem_filter.mp hd₁_mem).1
    have hd₁_gt : d₀.val < d₁.val := by
      have hge : d₀.val ≤ d₁.val := Nat.le_of_not_lt (Finset.mem_filter.mp hd₁_mem).2
      have hne : d₁ ≠ d₀ := fun h ↦ hd₀S (h ▸ hd₁_S)
      have hnev : d₁.val ≠ d₀.val := fun h ↦ hne (Fin.ext h)
      omega
    have hlayer_d₁ : gridLayer S d₁.val = k := by
      unfold gridLayer k; congr 1; ext z; simp only [Finset.mem_filter]
      constructor
      · intro ⟨hzS, hzlt⟩
        refine ⟨hzS, ?_⟩
        by_contra hge
        have hle := Finset.min'_le S_ge z (Finset.mem_filter.mpr ⟨hzS, hge⟩)
        exact absurd hzlt (not_lt.mpr hle)
      · intro ⟨hzS, hzlt⟩; exact ⟨hzS, lt_trans hzlt hd₁_gt⟩
    have hgl_strict : ∀ a ∈ S, ∀ b ∈ S, a.val < b.val → gridLayer S a.val < gridLayer S b.val := by
      intro a ha b _ hlt
      unfold gridLayer
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ by simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩,
         fun heq ↦ by
          have : a ∈ S.filter (fun z ↦ z.val < b.val) := Finset.mem_filter.mpr ⟨ha, hlt⟩
          rw [← heq] at this; simp at this⟩)
    have hgl_lt_card : ∀ a ∈ S, gridLayer S a.val < S.card := by
      intro a ha
      unfold gridLayer
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ by
          have : a ∈ S.filter (fun z ↦ z.val < a.val) := by rw [heq]; exact ha
          simp at this⟩)
    have hrest_le : ∑ x ∈ S_ge.erase d₁, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val) +
        (m + 1) ≤ (m + 3) ^ (r - k) := by
      by_cases hrk1 : r - k = 1
      · have herase_emp : S_ge.erase d₁ = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          simp only [Finset.mem_erase, S_ge, Finset.mem_filter] at hx
          have hle := Finset.min'_le S_ge x (Finset.mem_filter.mpr hx.2)
          have hlt : d₁.val < x.val := lt_of_le_of_ne hle (fun hh ↦ hx.1 (Fin.ext hh.symm))
          have h1 := hgl_strict d₁ hd₁_S x hx.2.1 hlt
          have h2 := hgl_lt_card x hx.2.1
          omega
        rw [herase_emp, Finset.sum_empty, zero_add, hrk1, pow_one]; omega
      · have hmaps : ∀ x ∈ S_ge.erase d₁, r - gridLayer S x.val ∈ Finset.range (r - k) := by
          intro x hx
          simp only [Finset.mem_erase, S_ge, Finset.mem_filter] at hx
          have hle := Finset.min'_le S_ge x (Finset.mem_filter.mpr hx.2)
          have hlt : d₁.val < x.val := lt_of_le_of_ne hle (fun hh ↦ hx.1 (Fin.ext hh.symm))
          have h1 := hgl_strict d₁ hd₁_S x hx.2.1 hlt
          have h2 := hgl_lt_card x hx.2.1
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun x : Fin m ↦ r - gridLayer S x.val) (S_ge.erase d₁ : Set _) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_erase, S_ge, Finset.mem_filter] at ha hb
          dsimp only at hab
          have h1 := hgl_lt_card a ha.2.1
          have h2 := hgl_lt_card b hb.2.1
          have hgl_eq : gridLayer S a.val = gridLayer S b.val := by omega
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (fun hh ↦ hne (Fin.ext hh)) with hlt | hlt
          · exact absurd (hgl_strict a ha.2.1 b hb.2.1 hlt) (by omega)
          · exact absurd (hgl_strict b hb.2.1 a ha.2.1 hlt) (by omega)
        have hbound : ∑ x ∈ S_ge.erase d₁, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val) ≤
            ∑ i ∈ Finset.range (r - k), m * (m + 3) ^ i := by
          calc ∑ x ∈ S_ge.erase d₁, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val)
              ≤ ∑ x ∈ S_ge.erase d₁, m * (m + 3) ^ (r - gridLayer S x.val) :=
                Finset.sum_le_sum (fun x _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le m x.val))
            _ = ∑ i ∈ (S_ge.erase d₁).image (fun x ↦ r - gridLayer S x.val), m * (m + 3) ^ i :=
                (Finset.sum_image (f := fun i ↦ m * (m + 3) ^ i) hinj).symm
            _ ≤ ∑ i ∈ Finset.range (r - k), m * (m + 3) ^ i :=
                Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
        exact (Nat.add_le_add_right hbound _).trans (baseB_sum_gap m (r - k) (by omega))
    have hsplit := Finset.add_sum_erase S_ge
      (fun x ↦ (m - x.val) * (m + 3) ^ (r - gridLayer S x.val)) hd₁_mem
    rw [← hsplit, hlayer_d₁, add_assoc]
    have hdigit : m - d₁.val + 1 ≤ m - d₀.val := by omega
    calc (m - d₁.val) * (m + 3) ^ (r - k) +
            (∑ x ∈ S_ge.erase d₁, (m - x.val) * (m + 3) ^ (r - gridLayer S x.val) + (m + 1))
        ≤ (m - d₁.val) * (m + 3) ^ (r - k) + (m + 3) ^ (r - k) :=
          Nat.add_le_add_left hrest_le _
      _ = (m - d₁.val + 1) * (m + 3) ^ (r - k) := by ring
      _ ≤ (m - d₀.val) * (m + 3) ^ (r - k) := Nat.mul_le_mul_right _ hdigit
      _ ≤ ∑ y ∈ T_ge, (m - y.val) * (m + 3) ^ (r - gridLayer T y.val) := hT_lower

/-- Cardinality of subsets of `Fin m` of size at most `r`. -/
theorem card_finset_card_le (m r : ℕ) :
    Fintype.card { S : Finset (Fin m) // S.card ≤ r } =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  have h1 : Fintype.card { S : Finset (Fin m) // S.card ≤ r } =
      ((Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card ≤ r)).card := by
    rw [Fintype.card_subtype]
    have hpow : (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.univ : Finset (Fin m)).powerset := by
      ext S; simp
    rw [hpow]
  rw [h1]
  have hbiUnion : (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card ≤ r) =
      (Finset.range (r + 1)).biUnion (fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, heq⟩; omega
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr (fun S hSi hSj ↦ by
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2))

/-! ### Construction 1: Directed Cycle with Contiguous Fault Blocks -/

/-- Unit-weighted directed cycle `C_k` on `Fin k` (`k ≥ 2`) with edges `i → (i + 1) mod k`. -/
def cycleDigraph (k : ℕ) : WeightedDigraph (Fin k) where
  graph := ⟨fun u v ↦ (u.val + 1) % k = v.val⟩
  weight := fun _ _ ↦ 1
  weight_pos := fun _ _ _ ↦ by norm_num

private def cycleNext {k : ℕ} (hk : 0 < k) (u : Fin k) : Fin k :=
  ⟨(u.val + 1) % k, Nat.mod_lt _ hk⟩

private def cycleAdd {k : ℕ} (hk : 0 < k) (u : Fin k) (d : ℕ) : Fin k :=
  ⟨(u.val + d) % k, Nat.mod_lt _ hk⟩

private theorem cycleAdd_zero {k : ℕ} (hk : 0 < k) (u : Fin k) : cycleAdd hk u 0 = u := by
  ext; simp [cycleAdd, Nat.mod_eq_of_lt u.isLt]

private theorem cycleAdd_succ {k : ℕ} (hk : 0 < k) (u : Fin k) (d : ℕ) :
    cycleAdd hk u (d + 1) = cycleNext hk (cycleAdd hk u d) := by
  ext
  simp only [cycleAdd, cycleNext]
  rw [Nat.mod_add_mod, add_assoc]

private def cycleEdge {k : ℕ} (hk : 0 < k) (u : Fin k) : Fin k × Fin k :=
  (u, cycleNext hk u)

private def cycleFaultBlock {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ) :
    Finset (Fin k × Fin k) :=
  (Finset.range (r + 1)).image (fun t ↦ cycleEdge hk (cycleAdd hk i t))

private theorem mem_cycleFaultBlock_iff {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ)
    (e : Fin k × Fin k) :
    e ∈ cycleFaultBlock hk i r ↔ ∃ t < r + 1, e = cycleEdge hk (cycleAdd hk i t) := by
  simp [cycleFaultBlock, eq_comm]

private theorem cycleFaultBlock_adj {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ)
    (e : Fin k × Fin k) (he : e ∈ cycleFaultBlock hk i r) :
    (cycleDigraph k).graph.Adj e.1 e.2 := by
  obtain ⟨t, _, rfl⟩ := (mem_cycleFaultBlock_iff hk i r e).mp he
  rfl

private theorem card_cycleFaultBlock_le {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ) :
    (cycleFaultBlock hk i r).card ≤ r + 1 :=
  (Finset.card_image_le).trans (by simp)

private theorem cycleAdd_inj_of_lt {k : ℕ} (hk : 0 < k) (i : Fin k) {a b : ℕ}
    (ha : a < k) (hb : b < k) (h : cycleAdd hk i a = cycleAdd hk i b) : a = b := by
  have hv : (i.val + a) % k = (i.val + b) % k := congrArg Fin.val h
  have h1 : (i.val + a) % k = if i.val + a < k then i.val + a else i.val + a - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (i.val + b) % k = if i.val + b < k then i.val + b else i.val + b - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hv
  split_ifs at hv <;> omega

private theorem cycleWalk {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ) (hr : r + 1 < k) :
    ∀ d : ℕ, d ≤ k - (r + 1) →
      ∃ p : Walk ((cycleDigraph k).deleteEdges
          (cycleFaultBlock hk i r : Set (Fin k × Fin k))).graph
        (cycleAdd hk i (k - d)) i,
        p.length = d ∧
        ∀ e : Fin k × Fin k, e ∈ p.edges ↔
          ∃ t, k - d ≤ t ∧ t < k ∧ e = cycleEdge hk (cycleAdd hk i t)
  | 0, _ => by
    have heq : cycleAdd hk i (k - 0) = i := by
      ext; simp [cycleAdd, Nat.mod_eq_of_lt i.isLt]
    rw [heq]
    exact ⟨.nil, rfl, fun e ↦ by simp; omega⟩
  | d + 1, hd => by
    obtain ⟨p, hlen, hedges⟩ := cycleWalk hk i r hr d (by omega)
    have hstep : cycleNext hk (cycleAdd hk i (k - (d + 1))) = cycleAdd hk i (k - d) := by
      rw [← cycleAdd_succ]; congr 1; omega
    have hnot : cycleEdge hk (cycleAdd hk i (k - (d + 1))) ∉
        (cycleFaultBlock hk i r : Set (Fin k × Fin k)) := by
      simp only [Finset.mem_coe, mem_cycleFaultBlock_iff]
      rintro ⟨t, ht, heq⟩
      have h2 := cycleAdd_inj_of_lt hk i (by omega) (by omega) (congrArg Prod.fst heq)
      omega
    have hadj : ((cycleDigraph k).deleteEdges
        (cycleFaultBlock hk i r : Set (Fin k × Fin k))).graph.Adj
        (cycleAdd hk i (k - (d + 1))) (cycleAdd hk i (k - d)) :=
      ⟨congrArg Fin.val hstep, by simpa [cycleEdge, hstep] using hnot⟩
    refine ⟨.cons hadj p, by simp [hlen], fun e ↦ ?_⟩
    simp only [Walk.edges_cons, List.mem_cons, hedges]
    constructor
    · rintro (rfl | ⟨t, ht1, ht2, rfl⟩)
      · exact ⟨k - (d + 1), le_rfl, by omega, by simp [cycleEdge, hstep]⟩
      · exact ⟨t, by omega, ht2, rfl⟩
    · rintro ⟨t, ht1, ht2, rfl⟩
      by_cases hteq : t = k - (d + 1)
      · left; subst hteq; simp [cycleEdge, hstep]
      · right; exact ⟨t, by omega, ht2, rfl⟩

private theorem cycle_walk_unique {k : ℕ} (hk : 0 < k) (i : Fin k) (r : ℕ)
    {u : Fin k} (p q : Walk ((cycleDigraph k).deleteEdges
      (cycleFaultBlock hk i r : Set (Fin k × Fin k))).graph u i) :
    p.edges = q.edges := by
  have hi_no_out : ∀ v : Fin k, ¬ ((cycleDigraph k).deleteEdges
      (cycleFaultBlock hk i r : Set (Fin k × Fin k))).graph.Adj i v := by
    intro v ⟨hadj, hnot⟩
    have hv : v = cycleNext hk i := by ext; exact hadj.symm
    subst hv
    apply hnot
    simp only [Finset.mem_coe, mem_cycleFaultBlock_iff]
    exact ⟨0, Nat.succ_pos r, by simp [cycleEdge, cycleAdd_zero]⟩
  suffices h : ∀ {u v : Fin k}
      (p q : Walk ((cycleDigraph k).deleteEdges
        (cycleFaultBlock hk i r : Set (Fin k × Fin k))).graph u v),
      v = i → p.edges = q.edges from h p q rfl
  intro u v p
  induction p with
  | nil =>
    intro q hv
    subst hv
    cases q with
    | nil => rfl
    | cons h _ => exact absurd h (hi_no_out _)
  | cons h p' ih =>
    intro q hv
    cases q with
    | nil =>
      subst hv
      exact absurd h (hi_no_out _)
    | cons h' q' =>
      have hnext : _ = _ := Fin.ext (h.1.symm.trans h'.1)
      subst hnext
      simp only [Walk.edges_cons, ih q' hv]

private theorem cycleFaultBlock_injective {k : ℕ} (hk : 0 < k) {i₁ i₂ : Fin k} {r₁ r₂ : ℕ}
    (hr₁ : r₁ + 1 < k) (hr₂ : r₂ + 1 < k)
    (heq : cycleFaultBlock hk i₁ r₁ = cycleFaultBlock hk i₂ r₂) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  have hcard : ∀ (i : Fin k) (r : ℕ), r + 1 < k → (cycleFaultBlock hk i r).card = r + 1 := by
    intro i r hr
    unfold cycleFaultBlock
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      exact cycleAdd_inj_of_lt hk i (by omega) (by omega) (congrArg Prod.fst hab)
  have hr : r₁ = r₂ := by
    have hc : (cycleFaultBlock hk i₁ r₁).card = (cycleFaultBlock hk i₂ r₂).card :=
      congrArg Finset.card heq
    rw [hcard i₁ r₁ hr₁, hcard i₂ r₂ hr₂] at hc; omega
  subst hr
  refine ⟨?_, rfl⟩
  have hmem : cycleEdge hk i₁ ∈ cycleFaultBlock hk i₂ r₁ := by
    rw [← heq, mem_cycleFaultBlock_iff]
    exact ⟨0, Nat.succ_pos _, by simp [cycleAdd_zero]⟩
  obtain ⟨t, ht, hteq⟩ := (mem_cycleFaultBlock_iff hk i₂ r₁ _).mp hmem
  have hi1 : i₁ = cycleAdd hk i₂ t := congrArg Prod.fst hteq
  by_cases ht0 : t = 0
  · subst ht0; simpa [cycleAdd_zero] using hi1
  · have hpred_in : cycleEdge hk (cycleAdd hk i₂ (t - 1)) ∈ cycleFaultBlock hk i₁ r₁ := by
      rw [heq, mem_cycleFaultBlock_iff]
      exact ⟨t - 1, by omega, rfl⟩
    obtain ⟨s, hs, hseq⟩ := (mem_cycleFaultBlock_iff hk i₁ r₁ _).mp hpred_in
    have h1 : cycleAdd hk i₂ (t - 1) = cycleAdd hk i₁ s := congrArg Prod.fst hseq
    have h2 : cycleAdd hk i₁ s = cycleAdd hk i₂ ((t + s) % k) := by
      ext
      simp only [hi1, cycleAdd]
      rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
    rw [h2] at h1
    have h3 := cycleAdd_inj_of_lt hk i₂ (by omega) (Nat.mod_lt _ hk) h1
    by_cases hlt : t + s < k
    · rw [Nat.mod_eq_of_lt hlt] at h3; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega

/-- Any `(L, f)`-RPC for the directed `k`-cycle `C_k` (with `2 ≤ k ≤ L + 1` and `1 ≤ f`) has
covering value at least `k * min f (k - 1)`. -/
theorem cycleDigraph_rpc_lower_bound {k L f : ℕ} (hk : 2 ≤ k) (hkL : k ≤ L + 1)
    (C : ReplacementPathCovering (cycleDigraph k) L f) :
    k * min f (k - 1) ≤ C.coveringValue := by
  have hk0 : 0 < k := by omega
  let m := min f (k - 1)
  let F : Fin k × Fin m → Finset (Fin k × Fin k) := fun ir ↦ cycleFaultBlock hk0 ir.1 ir.2.val
  let s : Fin k × Fin m → Fin k := fun ir ↦ cycleAdd hk0 ir.1 (k - (k - (ir.2.val + 1)))
  let t : Fin k × Fin m → Fin k := fun ir ↦ ir.1
  have hwalk : ∀ ir : Fin k × Fin m,
      ∃ p : Walk ((cycleDigraph k).deleteEdges (F ir : Set (Fin k × Fin k))).graph
        (s ir) (t ir),
        p.length = k - (ir.2.val + 1) ∧
        ∀ e, e ∈ p.edges ↔
          ∃ u, k - (k - (ir.2.val + 1)) ≤ u ∧ u < k ∧ e = cycleEdge hk0 (cycleAdd hk0 ir.1 u) :=
    fun ir ↦ cycleWalk hk0 ir.1 ir.2.val (by omega) (k - (ir.2.val + 1)) le_rfl
  choose P hP_len hP_edges using hwalk
  have hcard : Fintype.card (Fin k × Fin m) = k * m := by simp
  rw [← hcard]
  refine rpc_coveringValue_ge_of_skew_system (cycleDigraph k) C F s t
    (fun ir e he ↦ cycleFaultBlock_adj hk0 ir.1 ir.2.val e he)
    (fun ir ↦ (card_cycleFaultBlock_le hk0 ir.1 ir.2.val).trans (by omega))
    P (fun ir ↦ by rw [hP_len]; omega)
    (fun ir q _ e he ↦ by
      have huniq := cycle_walk_unique hk0 ir.1 ir.2.val (P ir) q
      rwa [← huniq])
    (fun ir q ↦ by
      have huniq := cycle_walk_unique hk0 ir.1 ir.2.val (P ir) q
      have hwt : ∀ {u v : Fin k} (w : Walk ((cycleDigraph k).deleteEdges
          (F ir : Set (Fin k × Fin k))).graph u v),
          w.weight ((cycleDigraph k).deleteEdges (F ir : Set (Fin k × Fin k))) =
            w.edges.length := by
        intro u v w
        induction w with
        | nil => simp
        | cons _ w' ih =>
          rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, ih, Walk.edges_cons,
            List.length_cons]
          change (1 : ℝ) + _ = _
          push_cast; ring
      rw [hwt (P ir), hwt q, huniq]) ?_
  intro ir₁ ir₂ hne
  have hFne : F ir₁ ≠ F ir₂ := by
    intro heq
    obtain ⟨hi, hr⟩ := cycleFaultBlock_injective hk0 (by omega) (by omega) heq
    exact hne (Prod.ext hi (Fin.ext hr))
  have hmem_all : ∀ ir : Fin k × Fin m, ∀ e : Fin k × Fin k,
      (cycleDigraph k).graph.Adj e.1 e.2 → e ∈ F ir ∨ e ∈ (P ir).edges := by
    intro ir e hadj
    have he : e = cycleEdge hk0 e.1 := Prod.ext rfl (Fin.ext hadj.symm)
    let u := (e.1.val + k - ir.1.val) % k
    have hu_lt : u < k := Nat.mod_lt _ hk0
    have hadd : cycleAdd hk0 ir.1 u = e.1 := by
      ext
      simp only [cycleAdd, u]
      have h1 : (ir.1.val + (e.1.val + k - ir.1.val) % k) % k =
          (ir.1.val + (e.1.val + k - ir.1.val)) % k := Nat.add_mod_mod _ _ _
      rw [h1, show ir.1.val + (e.1.val + k - ir.1.val) = e.1.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt e.1.isLt]
    rw [he, ← hadd]
    by_cases hlt : u < ir.2.val + 1
    · left; exact (mem_cycleFaultBlock_iff hk0 ir.1 ir.2.val _).mpr ⟨u, hlt, rfl⟩
    · right; exact (hP_edges ir _).mpr ⟨u, by omega, hu_lt, rfl⟩
  by_cases hsub : F ir₁ ⊆ F ir₂
  · obtain ⟨e, he2, he1⟩ : ∃ e ∈ F ir₂, e ∉ F ir₁ := by
      by_contra hall; push Not at hall
      exact hFne (Finset.Subset.antisymm hsub hall)
    rcases hmem_all ir₁ e (cycleFaultBlock_adj hk0 ir₂.1 ir₂.2.val e he2) with h1 | h1
    · exact absurd h1 he1
    · exact Or.inl ⟨e, h1, he2⟩
  · obtain ⟨e, he1, he2⟩ := Finset.not_subset.mp hsub
    rcases hmem_all ir₂ e (cycleFaultBlock_adj hk0 ir₁.1 ir₁.2.val e he1) with h2 | h2
    · exact absurd h2 he2
    · exact Or.inr ⟨e, h2, he1⟩

/-! ### Construction 2: Compressed Layered Grid DAG (`G_grid`) -/

/-- Vertex type of the layered grid DAG `G_grid(m, r)`: `some (t, d)` represents layer `t ≤ r`
at column `d ≤ m`, and `none` is the shared sink vertex `v`. -/
abbrev GridVertex (m r : ℕ) : Type := Option (Fin (r + 1) × Fin (m + 1))

/-- Positively weighted layered grid DAG `G_grid(m, r)` compressing the Section 5.1 inner-tree
hierarchy onto `(r + 1) * (m + 1) + 1` vertices. -/
def gridDigraph (m r : ℕ) : WeightedDigraph (GridVertex m r) where
  graph := ⟨fun x y ↦ match x, y with
    | some (t, d), some (t', d') =>
      d.val + 1 = d'.val ∧ (t' = t ∨ t.val + 1 = t'.val)
    | some (_, d), none => d.val = m
    | none, _ => False⟩
  weight := fun x y ↦ match x, y with
    | some (t, d), some (t', _) =>
      if t' = t then 1
      else 1 + ((m - d.val) * (m + 3) ^ (r - t.val) : ℕ)
    | _, _ => 1
  weight_pos := by
    intro x y hxy
    cases x with
    | none => cases hxy
    | some td =>
      cases y with
      | none => norm_num
      | some td' => dsimp only; split_ifs <;> positivity

private def gridFaultSet {m r : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ r) :
    Finset (GridVertex m r × GridVertex m r) :=
  S.image (fun d ↦
    (some (⟨gridLayer S d.val, by have := gridLayer_le_card S d.val; omega⟩,
           ⟨d.val, by omega⟩),
     some (⟨gridLayer S d.val, by have := gridLayer_le_card S d.val; omega⟩,
           ⟨d.val + 1, by omega⟩)))

private theorem gridFaultSet_adj {m r : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ r)
    (e : GridVertex m r × GridVertex m r) (he : e ∈ gridFaultSet S hS) :
    (gridDigraph m r).graph.Adj e.1 e.2 := by
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  exact ⟨rfl, Or.inl rfl⟩

private theorem card_gridFaultSet_le {m r : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ r) :
    (gridFaultSet S hS).card ≤ S.card :=
  Finset.card_image_le

private theorem gridPath_aux {m r : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ r) :
    ∀ k : ℕ, k ≤ m →
      let d := m - k
      let t : Fin (r + 1) := ⟨gridLayer S d, by have := gridLayer_le_card S d; omega⟩
      ∃ p : Walk ((gridDigraph m r).deleteEdges
          (gridFaultSet S hS : Set (GridVertex m r × GridVertex m r))).graph
          (some (t, ⟨d, by omega⟩)) none,
        p.length = k + 1 ∧
        p.weight ((gridDigraph m r).deleteEdges (gridFaultSet S hS : Set _)) =
          (k + 1 : ℝ) + ∑ x ∈ S.filter (fun x ↦ d ≤ x.val),
            (((m - x.val) * (m + 3) ^ (r - gridLayer S x.val) : ℕ) : ℝ) ∧
        (∀ x : Fin m, d ≤ x.val → x ∉ S →
          (some (⟨gridLayer S x.val, by have := gridLayer_le_card S x.val; omega⟩,
                 ⟨x.val, by omega⟩),
           some (⟨gridLayer S x.val, by have := gridLayer_le_card S x.val; omega⟩,
                 ⟨x.val + 1, by omega⟩)) ∈ p.edges)
  | 0, _ => by
    dsimp only
    have hadj : ((gridDigraph m r).deleteEdges
        (gridFaultSet S hS : Set (GridVertex m r × GridVertex m r))).graph.Adj
        (some (⟨gridLayer S (m - 0), by have := gridLayer_le_card S (m - 0); omega⟩,
               ⟨m - 0, by omega⟩)) none := by
      refine ⟨Nat.sub_zero m, ?_⟩
      simp only [Finset.mem_coe, gridFaultSet, Finset.mem_image]
      rintro ⟨_, _, h⟩
      have h2 := congrArg Prod.snd h
      cases h2
    refine ⟨.cons hadj .nil, rfl, ?_, fun x hx _ ↦ by omega⟩
    have hempty : S.filter (fun x ↦ m - 0 ≤ x.val) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    rw [Walk.weight_cons, Walk.weight_nil, WeightedDigraph.deleteEdges_weight, hempty,
      Finset.sum_empty]
    change (1 : ℝ) + 0 = _
    norm_num
  | k + 1, hk => by
    obtain ⟨p, hlen, hwt, hhor⟩ := gridPath_aux S hS k (by omega)
    dsimp only at p hlen hwt hhor ⊢
    let d : Fin m := ⟨m - (k + 1), by omega⟩
    have hd_succ : d.val + 1 = m - k := by simp [d]; omega
    let t : Fin (r + 1) := ⟨gridLayer S d.val, by have := gridLayer_le_card S d.val; omega⟩
    let t' : Fin (r + 1) := ⟨gridLayer S (m - k), by have := gridLayer_le_card S (m - k); omega⟩
    have hlayer_step : gridLayer S (m - k) = gridLayer S d.val + if d ∈ S then 1 else 0 := by
      rw [← hd_succ, gridLayer_succ]
    by_cases hdS : d ∈ S
    · have ht_ne : t' ≠ t := by
        intro heq; have hv := congrArg Fin.val heq
        simp only [t, t', hlayer_step, ite_eq_left hdS] at hv; omega
      have hadj : ((gridDigraph m r).deleteEdges
          (gridFaultSet S hS : Set (GridVertex m r × GridVertex m r))).graph.Adj
          (some (t, ⟨d.val, by omega⟩)) (some (t', ⟨m - k, by omega⟩)) := by
        refine ⟨⟨hd_succ, Or.inr (by simp [t, t', hlayer_step, ite_eq_left hdS])⟩, ?_⟩
        simp only [Finset.mem_coe, gridFaultSet, Finset.mem_image]
        rintro ⟨x, _, hx⟩
        have hx1 : (⟨gridLayer S x.val, by have := gridLayer_le_card S x.val; omega⟩ :
            Fin (r + 1)) = t := by
          simpa using congrArg Prod.fst (Option.some.inj (congrArg Prod.fst hx))
        have hx2 : (⟨gridLayer S x.val, by have := gridLayer_le_card S x.val; omega⟩ :
            Fin (r + 1)) = t' := by
          simpa using congrArg Prod.fst (Option.some.inj (congrArg Prod.snd hx))
        exact ht_ne (hx2.symm.trans hx1)
      have hfilt : S.filter (fun x ↦ m - (k + 1) ≤ x.val) =
          insert d (S.filter (fun x ↦ m - k ≤ x.val)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · intro ⟨hxS, hxge⟩
          by_cases hxeq : x = d
          · left; exact hxeq
          · right; have hnev : x.val ≠ d.val := fun h ↦ hxeq (Fin.ext h)
            exact ⟨hxS, by simp only [d] at hnev; omega⟩
        · rintro (rfl | ⟨hxS, hxge⟩)
          · exact ⟨hdS, le_rfl⟩
          · exact ⟨hxS, by omega⟩
      have hd_not : d ∉ S.filter (fun x ↦ m - k ≤ x.val) := by
        simp only [Finset.mem_filter, d]; omega
      refine ⟨.cons hadj p, by simp [hlen], ?_, ?_⟩
      · rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, hwt, hfilt,
          Finset.sum_insert hd_not]
        have hw : (gridDigraph m r).weight (some (t, ⟨d.val, by omega⟩))
            (some (t', ⟨m - k, by omega⟩)) =
            1 + (((m - d.val) * (m + 3) ^ (r - t.val) : ℕ) : ℝ) := by
          simp only [gridDigraph, ite_eq_right ht_ne]
        rw [hw]
        simp only [t, d]
        push_cast; ring
      · intro x hx hxnot
        have hne : x ≠ d := fun h ↦ hxnot (h ▸ hdS)
        have hnev : x.val ≠ d.val := fun h ↦ hne (Fin.ext h)
        exact List.mem_cons_of_mem _ (hhor x (by simp only [d] at hnev; omega) hxnot)
    · have ht_eq : t' = t := by ext; simp [t, t', hlayer_step, ite_eq_right hdS]
      have hadj : ((gridDigraph m r).deleteEdges
          (gridFaultSet S hS : Set (GridVertex m r × GridVertex m r))).graph.Adj
          (some (t, ⟨d.val, by omega⟩)) (some (t', ⟨m - k, by omega⟩)) := by
        refine ⟨⟨hd_succ, Or.inl ht_eq⟩, ?_⟩
        simp only [Finset.mem_coe, gridFaultSet, Finset.mem_image]
        rintro ⟨x, hxS, hx⟩
        have hdx : x.val = d.val := by
          simpa using congrArg (fun p : Fin (r + 1) × Fin (m + 1) ↦ p.2.val)
            (Option.some.inj (congrArg Prod.fst hx))
        exact hdS (Fin.ext hdx ▸ hxS)
      have hfilt : S.filter (fun x ↦ m - (k + 1) ≤ x.val) =
          S.filter (fun x ↦ m - k ≤ x.val) := by
        ext x; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hxS, hxge⟩
          have hne : x ≠ d := fun h ↦ hdS (h ▸ hxS)
          have hnev : x.val ≠ d.val := fun h ↦ hne (Fin.ext h)
          simp only [d] at hnev; exact ⟨hxS, by omega⟩
        · intro ⟨hxS, hxge⟩; exact ⟨hxS, by omega⟩
      refine ⟨.cons hadj p, by simp [hlen], ?_, ?_⟩
      · rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, hwt, hfilt]
        have hw : (gridDigraph m r).weight (some (t, ⟨d.val, by omega⟩))
            (some (t', ⟨m - k, by omega⟩)) = 1 := by
          simp only [gridDigraph, ite_eq_left ht_eq]
        rw [hw]
        push_cast; ring
      · intro x hx hxnot
        simp only [Walk.edges_cons, List.mem_cons]
        by_cases hxeq : x = d
        · subst hxeq; left
          refine Prod.ext rfl ?_
          exact congrArg Option.some (Prod.ext ht_eq.symm (Fin.ext hd_succ))
        · have hnev : x.val ≠ d.val := fun h ↦ hxeq (Fin.ext h)
          right; exact hhor x (by simp only [d] at hnev; omega) hxnot

private def gridWalkSetAux {m r : ℕ} {F : Set (GridVertex m r × GridVertex m r)} :
    ∀ {x : GridVertex m r}, Walk ((gridDigraph m r).deleteEdges F).graph x none → Finset (Fin m)
  | _, .nil => ∅
  | none, .cons h _ => False.elim h.1
  | some (t, d), .cons (v := none) _ _ => ∅
  | some (t, d), .cons (v := some (t', d')) h q' =>
    let dFin : Fin m := ⟨d.val, by have := h.1.1; have := d'.isLt; omega⟩
    if t' = t then gridWalkSetAux q' else insert dFin (gridWalkSetAux q')

private theorem gridWalkSetAux_ge {m r : ℕ} {F : Set (GridVertex m r × GridVertex m r)} :
    ∀ {x : GridVertex m r} (q : Walk ((gridDigraph m r).deleteEdges F).graph x none)
      {t : Fin (r + 1)} {d : Fin (m + 1)}, x = some (t, d) →
      ∀ y ∈ gridWalkSetAux q, d.val ≤ y.val
  | _, .nil, _, _, hx => by cases hx
  | none, .cons h _, _, _, _ => False.elim h.1
  | some (_, _), .cons (v := none) _ _, _, _, _ => by simp [gridWalkSetAux]
  | some (t, d), .cons (v := some (t', d')) h q', t₀, d₀, hx => by
    have htd := Option.some.inj hx
    cases htd
    intro y hy
    simp only [gridWalkSetAux] at hy
    have hd' : d.val + 1 = d'.val := h.1.1
    split_ifs at hy
    · have := gridWalkSetAux_ge q' rfl y hy; omega
    · rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · have := gridWalkSetAux_ge q' rfl y hy'; omega

private theorem gridWalkSetAux_card {m r : ℕ} {F : Set (GridVertex m r × GridVertex m r)} :
    ∀ {x : GridVertex m r} (q : Walk ((gridDigraph m r).deleteEdges F).graph x none)
      {t : Fin (r + 1)} {d : Fin (m + 1)}, x = some (t, d) →
      t.val + (gridWalkSetAux q).card ≤ r
  | _, .nil, _, _, hx => by cases hx
  | none, .cons h _, _, _, _ => False.elim h.1
  | some (t, d), .cons (v := none) _ _, t₀, d₀, hx => by
    cases Option.some.inj hx; simp [gridWalkSetAux]; omega
  | some (t, d), .cons (v := some (t', d')) h q', t₀, d₀, hx => by
    cases Option.some.inj hx
    have ih := gridWalkSetAux_card q' rfl
    simp only [gridWalkSetAux]
    split_ifs with heq
    · subst heq; exact ih
    · have hsucc : t.val + 1 = t'.val := h.1.2.resolve_left heq
      have hnot :
          (⟨d.val, by have := h.1.1; have := d'.isLt; omega⟩ : Fin m) ∉ gridWalkSetAux q' := by
        intro hm
        have hge := gridWalkSetAux_ge q' rfl ⟨d.val, by have := h.1.1; have := d'.isLt; omega⟩ hm
        dsimp only at hge
        have := h.1.1; omega
      rw [Finset.card_insert_of_notMem hnot]
      omega

private theorem gridWalkSetAux_weight {m r : ℕ} {F : Set (GridVertex m r × GridVertex m r)} :
    ∀ {x : GridVertex m r} (q : Walk ((gridDigraph m r).deleteEdges F).graph x none)
      {t : Fin (r + 1)} {d : Fin (m + 1)}, x = some (t, d) →
      q.weight ((gridDigraph m r).deleteEdges F) =
        ((m - d.val + 1 : ℕ) : ℝ) +
          ∑ y ∈ gridWalkSetAux q,
            (((m - y.val) * (m + 3) ^ (r - (t.val + gridLayer (gridWalkSetAux q) y.val)) : ℕ) : ℝ)
  | _, .nil, _, _, hx => by cases hx
  | none, .cons h _, _, _, _ => False.elim h.1
  | some (t, d), .cons (v := none) h q', t₀, d₀, hx => by
    cases Option.some.inj hx
    cases q' with
    | nil =>
      have hdm : d.val = m := h.1
      rw [Walk.weight_cons, Walk.weight_nil, WeightedDigraph.deleteEdges_weight]
      simp only [gridWalkSetAux, Finset.sum_empty, hdm, Nat.sub_self]
      change (1 : ℝ) + 0 = _
      norm_num
    | cons h₂ _ => exact False.elim h₂.1
  | some (t, d), .cons (v := some (t', d')) h q', t₀, d₀, hx => by
    cases Option.some.inj hx
    have ih := gridWalkSetAux_weight q' rfl
    have hd' : d.val + 1 = d'.val := h.1.1
    rw [Walk.weight_cons, WeightedDigraph.deleteEdges_weight, ih]
    simp only [gridWalkSetAux]
    split_ifs with heq
    · subst heq
      have hw : (gridDigraph m r).weight (some (t', d)) (some (t', d')) = 1 := by
        simp [gridDigraph]
      rw [hw, show m - d.val + 1 = (m - d'.val + 1) + 1 by omega]
      push_cast; ring
    · have hsucc : t.val + 1 = t'.val := h.1.2.resolve_left heq
      have hw : (gridDigraph m r).weight (some (t, d)) (some (t', d')) =
          1 + (((m - d.val) * (m + 3) ^ (r - t.val) : ℕ) : ℝ) := by
        simp only [gridDigraph, ite_eq_right heq]
      let dFin : Fin m := ⟨d.val, by have := d'.isLt; omega⟩
      have hd_not : dFin ∉ gridWalkSetAux q' := fun hm ↦ by
        have := gridWalkSetAux_ge q' rfl dFin hm; simp only [dFin] at this; omega
      have hgl_d : gridLayer (insert dFin (gridWalkSetAux q')) dFin.val = 0 := by
        unfold gridLayer; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp
        · have := gridWalkSetAux_ge q' rfl z hz'; simp only [dFin]; omega
      have hgl_gt : ∀ y ∈ gridWalkSetAux q',
          gridLayer (insert dFin (gridWalkSetAux q')) y.val =
            gridLayer (gridWalkSetAux q') y.val + 1 := by
        intro y hy
        have hyd : dFin.val < y.val := by
          have := gridWalkSetAux_ge q' rfl y hy; simp only [dFin]; omega
        unfold gridLayer
        have hfeq : (insert dFin (gridWalkSetAux q')).filter (fun z ↦ z.val < y.val) =
            insert dFin ((gridWalkSetAux q').filter (fun z ↦ z.val < y.val)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz', hzlt⟩
            · left; rfl
            · right; exact ⟨hz', hzlt⟩
          · rintro (rfl | ⟨hz', hzlt⟩)
            · exact ⟨Or.inl rfl, hyd⟩
            · exact ⟨Or.inr hz', hzlt⟩
        rw [hfeq, Finset.card_insert_of_notMem (by simp [hd_not])]
      rw [hw, Finset.sum_insert hd_not, hgl_d, add_zero]
      have hsum_eq : ∑ y ∈ gridWalkSetAux q',
          (((m - y.val) * (m + 3) ^ (r - (t'.val + gridLayer (gridWalkSetAux q') y.val)) : ℕ) : ℝ) =
          ∑ y ∈ gridWalkSetAux q',
          (((m - y.val) * (m + 3) ^
            (r - (t.val + gridLayer (insert dFin (gridWalkSetAux q')) y.val)) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun y hy ↦ ?_)
        rw [hgl_gt y hy]; congr 4; omega
      rw [hsum_eq, show m - d.val + 1 = (m - d'.val + 1) + 1 by omega]
      dsimp only [dFin]; push_cast; ring

private theorem gridWalkSetAux_edges_eq {m r : ℕ} {F : Set (GridVertex m r × GridVertex m r)} :
    ∀ {x : GridVertex m r}
      (q₁ q₂ : Walk ((gridDigraph m r).deleteEdges F).graph x none),
      gridWalkSetAux q₁ = gridWalkSetAux q₂ → q₁.edges = q₂.edges
  | none, .nil, .nil, _ => rfl
  | none, .cons h _, _, _ => False.elim h.1
  | none, .nil, .cons h _, _ => False.elim h.1
  | some (t, d), .cons (v := none) h₁ q₁', .cons (v := none) h₂ q₂', _ => by
    cases q₁' with
    | nil =>
      cases q₂' with
      | nil => rfl
      | cons h₃ _ => exact False.elim h₃.1
    | cons h₃ _ => exact False.elim h₃.1
  | some (t, d), .cons (v := none) h₁ _, .cons (v := some (_, d₂)) h₂ _, _ => by
    have hdm : d.val = m := h₁.1; have := h₂.1.1; have := d₂.isLt; omega
  | some (t, d), .cons (v := some (_, d₁)) h₁ _, .cons (v := none) h₂ _, _ => by
    have hdm : d.val = m := h₂.1; have := h₁.1.1; have := d₁.isLt; omega
  | some (t, d), .cons (v := some (t₁, d₁)) h₁ q₁', .cons (v := some (t₂, d₂)) h₂ q₂', hset => by
    have hd_eq : d₁ = d₂ := Fin.ext (h₁.1.1.symm.trans h₂.1.1)
    subst hd_eq
    let dFin : Fin m := ⟨d.val, by have := h₁.1.1; have := d₁.isLt; omega⟩
    have hnot1 : dFin ∉ gridWalkSetAux q₁' := fun hm ↦ by
      have hge := gridWalkSetAux_ge q₁' rfl dFin hm
      have := h₁.1.1; dsimp only [dFin] at hge; omega
    have hnot2 : dFin ∉ gridWalkSetAux q₂' := fun hm ↦ by
      have hge := gridWalkSetAux_ge q₂' rfl dFin hm
      have := h₂.1.1; dsimp only [dFin] at hge; omega
    simp only [gridWalkSetAux] at hset
    have ht_iff : t₁ = t ↔ t₂ = t := by
      have hmem : dFin ∈ (if t₁ = t then gridWalkSetAux q₁' else insert dFin (gridWalkSetAux q₁')) ↔
          dFin ∈ (if t₂ = t then gridWalkSetAux q₂' else insert dFin (gridWalkSetAux q₂')) := by
        rw [hset]
      by_cases c1 : t₁ = t <;> by_cases c2 : t₂ = t
      · exact iff_of_true c1 c2
      · rw [ite_eq_left c1, ite_eq_right c2] at hmem
        exact absurd (hmem.mpr (Finset.mem_insert_self _ _)) hnot1
      · rw [ite_eq_right c1, ite_eq_left c2] at hmem
        exact absurd (hmem.mp (Finset.mem_insert_self _ _)) hnot2
      · exact iff_of_false c1 c2
    have ht_eq : t₁ = t₂ := by
      by_cases c1 : t₁ = t
      · rw [c1, (ht_iff.mp c1).symm]
      · have c2 : t₂ ≠ t := fun hh ↦ c1 (ht_iff.mpr hh)
        exact Fin.ext ((h₁.1.2.resolve_left c1).symm.trans (h₂.1.2.resolve_left c2))
    subst ht_eq
    have hset' : gridWalkSetAux q₁' = gridWalkSetAux q₂' := by
      by_cases c1 : t₁ = t
      · rw [ite_eq_left c1, ite_eq_left c1] at hset; exact hset
      · rw [ite_eq_right c1, ite_eq_right c1] at hset
        ext y
        by_cases hy : y = dFin
        · subst hy; exact iff_of_false hnot1 hnot2
        · have := Finset.ext_iff.mp hset y
          simpa [dFin, Finset.mem_insert, hy] using this
    simp only [Walk.edges_cons, gridWalkSetAux_edges_eq q₁' q₂' hset']

private theorem gridWalkSetAux_avoid {m r : ℕ} {S : Finset (Fin m)} {hS : S.card ≤ r} :
    ∀ {x : GridVertex m r}
      (q : Walk ((gridDigraph m r).deleteEdges (gridFaultSet S hS : Set _)).graph x none)
      {t : Fin (r + 1)} {d : Fin (m + 1)}, x = some (t, d) →
      t.val = gridLayer S d.val →
      ∀ y ∈ S, d.val ≤ y.val →
      (∀ z : Fin m, d.val ≤ z.val → z.val < y.val → (z ∈ gridWalkSetAux q ↔ z ∈ S)) →
      y ∈ gridWalkSetAux q
  | _, .nil, _, _, hx => by cases hx
  | none, .cons h _, _, _, _ => False.elim h.1
  | some (t, d), .cons (v := none) h _, t₀, d₀, hx => by
    cases Option.some.inj hx
    intro _ y _ hy _; have hdm : d.val = m := h.1; have := y.isLt; omega
  | some (t, d), .cons (v := some (t', d')) h q', t₀, d₀, hx => by
    cases Option.some.inj hx
    intro hlay y hyS hyge hagree
    have hd' : d.val + 1 = d'.val := h.1.1
    let dFin : Fin m := ⟨d.val, by have := d'.isLt; omega⟩
    have hd_not : dFin ∉ gridWalkSetAux q' := fun hm ↦ by
      have := gridWalkSetAux_ge q' rfl dFin hm; simp only [dFin] at this; omega
    simp only [gridWalkSetAux] at hagree ⊢
    by_cases heq : t' = t
    · rw [ite_eq_left heq]
      have hagree' : ∀ z : Fin m, d.val ≤ z.val → z.val < y.val →
          (z ∈ gridWalkSetAux q' ↔ z ∈ S) := fun z hz1 hz2 ↦ by
        have h1 := hagree z hz1 hz2
        rwa [ite_eq_left heq] at h1
      subst heq
      by_cases hyd : y = dFin
      · exfalso
        have hdS : dFin ∈ S := hyd ▸ hyS
        apply h.2
        simp only [Finset.mem_coe, gridFaultSet, Finset.mem_image]
        refine ⟨dFin, hdS, Prod.ext ?_ ?_⟩
        · exact congrArg Option.some (Prod.ext (Fin.ext hlay.symm) (Fin.ext rfl))
        · exact congrArg Option.some (Prod.ext (Fin.ext hlay.symm) (Fin.ext hd'))
      · have hy_gt : d'.val ≤ y.val := by
          have hnev : y.val ≠ dFin.val := fun hh ↦ hyd (Fin.ext hh)
          dsimp only [dFin] at hnev; omega
        have hd_notS : dFin ∉ S := fun hm ↦
          hd_not ((hagree' dFin le_rfl (by dsimp only [dFin]; omega)).mpr hm)
        have hlay' : t'.val = gridLayer S d'.val := by
          rw [← hd', gridLayer_succ S dFin, ite_eq_right hd_notS, add_zero, hlay]
        exact gridWalkSetAux_avoid q' rfl hlay' y hyS hy_gt
          (fun z hz1 hz2 ↦ hagree' z (by omega) hz2)
    · rw [ite_eq_right heq]
      have hagree_ins : ∀ z : Fin m, d.val ≤ z.val → z.val < y.val →
          (z ∈ insert dFin (gridWalkSetAux q') ↔ z ∈ S) := fun z hz1 hz2 ↦ by
        have h1 := hagree z hz1 hz2
        rwa [ite_eq_right heq] at h1
      by_cases hyd : y = dFin
      · rw [hyd]; exact Finset.mem_insert_self _ _
      · have hy_gt : d'.val ≤ y.val := by
          have hnev : y.val ≠ dFin.val := fun hh ↦ hyd (Fin.ext hh)
          dsimp only [dFin] at hnev; omega
        have hsucc : t.val + 1 = t'.val := h.1.2.resolve_left heq
        have hd_inS : dFin ∈ S :=
          (hagree_ins dFin le_rfl (by dsimp only [dFin]; omega)).mp (Finset.mem_insert_self _ _)
        have hlay' : t'.val = gridLayer S d'.val := by
          rw [← hd', gridLayer_succ S dFin, ite_eq_left hd_inS, ← hlay]; omega
        have hagree' : ∀ z : Fin m, d'.val ≤ z.val → z.val < y.val →
            (z ∈ gridWalkSetAux q' ↔ z ∈ S) := by
          intro z hz1 hz2
          have hz_ne : z ≠ dFin := fun hh ↦ by
            have := congrArg Fin.val hh; dsimp only [dFin] at this; omega
          simpa [Finset.mem_insert, hz_ne] using hagree_ins z (by omega) hz2
        exact Finset.mem_insert_of_mem (gridWalkSetAux_avoid q' rfl hlay' y hyS hy_gt hagree')

/-- Any `(L, f)`-RPC for the layered grid DAG `gridDigraph m r` (with `m + 1 ≤ L` and `r ≤ f`)
has covering value at least `∑ i ∈ Finset.range (r + 1), m.choose i`. -/
theorem gridDigraph_rpc_lower_bound {m r L f : ℕ} (hmL : m + 1 ≤ L) (hrf : r ≤ f)
    (C : ReplacementPathCovering (gridDigraph m r) L f) :
    ∑ i ∈ Finset.range (r + 1), m.choose i ≤ C.coveringValue := by
  classical
  let ι := { S : Finset (Fin m) // S.card ≤ r }
  let F : ι → Finset (GridVertex m r × GridVertex m r) := fun S ↦ gridFaultSet S.1 S.2
  let s : ι → GridVertex m r := fun _ ↦ some (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
  let t : ι → GridVertex m r := fun _ ↦ none
  have hwalk : ∀ S : ι,
      ∃ p : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph (s S) (t S),
        p.length = m + 1 ∧
        p.weight ((gridDigraph m r).deleteEdges (F S : Set _)) =
          (m + 1 : ℝ) + ∑ x ∈ S.1,
            (((m - x.val) * (m + 3) ^ (r - gridLayer S.1 x.val) : ℕ) : ℝ) ∧
        (∀ x : Fin m, x ∉ S.1 →
          (some (⟨gridLayer S.1 x.val, by have := gridLayer_le_card S.1 x.val; omega⟩,
                 ⟨x.val, by omega⟩),
           some (⟨gridLayer S.1 x.val, by have := gridLayer_le_card S.1 x.val; omega⟩,
                 ⟨x.val + 1, by omega⟩)) ∈ p.edges) := by
    intro S
    obtain ⟨p, hlen, hwt, hhor⟩ := gridPath_aux S.1 S.2 m le_rfl
    have hz : m - m = 0 := Nat.sub_self m
    have hgl0 : gridLayer S.1 (m - m) = 0 := by rw [hz, gridLayer_zero]
    have hfilt0 : S.1.filter (fun x ↦ m - m ≤ x.val) = S.1 := by ext x; simp
    rw [hfilt0] at hwt
    have hs_eq : (some (⟨gridLayer S.1 (m - m), by have := gridLayer_le_card S.1 (m - m); omega⟩,
        ⟨m - m, by omega⟩) : GridVertex m r) = s S := by
      congr 1; exact Prod.ext (Fin.ext hgl0) (Fin.ext hz)
    have hcast_walk : ∀ {a b : GridVertex m r} (heq : a = b)
        (w : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph a none),
        (heq ▸ w : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph b none).length =
          w.length ∧
        (heq ▸ w : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph b none).weight
          ((gridDigraph m r).deleteEdges (F S : Set _)) =
          w.weight ((gridDigraph m r).deleteEdges (F S : Set _)) ∧
        (heq ▸ w : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph b none).edges =
          w.edges := by
      rintro _ _ rfl _; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨hc_len, hc_wt, hc_edg⟩ := hcast_walk hs_eq p
    refine ⟨hs_eq ▸ p, hc_len.trans hlen, hc_wt.trans hwt, fun x hx ↦ ?_⟩
    rw [hc_edg]; exact hhor x (by omega) hx
  choose P hP_len hP_wt hP_hor using hwalk
  have hwt_lt_of_ne : ∀ (S : ι)
      (q : Walk ((gridDigraph m r).deleteEdges (F S : Set _)).graph (s S) (t S)),
      gridWalkSetAux q ≠ S.1 →
      (P S).weight ((gridDigraph m r).deleteEdges (F S : Set _)) <
        q.weight ((gridDigraph m r).deleteEdges (F S : Set _)) := by
    intro S q hne
    have hdiff_ne : (symmDiff (gridWalkSetAux q) S.1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; exact hne (symmDiff_eq_bot.mp hemp)
    let d₀ := (symmDiff (gridWalkSetAux q) S.1).min' hdiff_ne
    have hd₀_mem : d₀ ∈ symmDiff (gridWalkSetAux q) S.1 := Finset.min'_mem _ hdiff_ne
    have hagree : ∀ z : Fin m, z.val < d₀.val → (z ∈ gridWalkSetAux q ↔ z ∈ S.1) := by
      intro z hz
      have hnot : z ∉ symmDiff (gridWalkSetAux q) S.1 := fun hm ↦
        not_le.mpr hz (Finset.min'_le _ z hm)
      simp only [Finset.mem_symmDiff, not_or, not_and_or, not_not] at hnot
      tauto
    rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨hd₀T, hd₀S⟩ | ⟨hd₀S, hd₀T⟩
    · have hcard := gridWalkSetAux_card q rfl
      simp only [zero_add] at hcard
      have hgap := baseB_lex_gap S.1 (gridWalkSetAux q) S.2 hcard d₀ hd₀T hd₀S hagree
      have hlt_nat : ∑ x ∈ S.1, (m - x.val) * (m + 3) ^ (r - gridLayer S.1 x.val) <
          ∑ y ∈ gridWalkSetAux q,
            (m - y.val) * (m + 3) ^ (r - gridLayer (gridWalkSetAux q) y.val) := by
        omega
      have hlt_real : (∑ x ∈ S.1, (((m - x.val) * (m + 3) ^ (r - gridLayer S.1 x.val) : ℕ) : ℝ)) <
          ∑ y ∈ gridWalkSetAux q,
            (((m - y.val) * (m + 3) ^ (r - gridLayer (gridWalkSetAux q) y.val) : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      have hq_wt := gridWalkSetAux_weight q rfl
      simp only [Nat.sub_zero, zero_add] at hq_wt
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      rw [hq_wt, hP_wt S, hcast]
      linarith
    · exact absurd (gridWalkSetAux_avoid q rfl (by simp [gridLayer_zero]) d₀ hd₀S (Nat.zero_le _)
        (fun z _ hz ↦ hagree z hz)) hd₀T
  have hP_set : ∀ S : ι, gridWalkSetAux (P S) = S.1 := by
    intro S
    by_contra hne
    exact lt_irrefl _ (hwt_lt_of_ne S (P S) hne)
  rw [← card_finset_card_le m r]
  refine rpc_coveringValue_ge_of_skew_system (gridDigraph m r) C F s t
    (fun S e he ↦ gridFaultSet_adj S.1 S.2 e he)
    (fun S ↦ (card_gridFaultSet_le S.1 S.2).trans (S.2.trans hrf))
    P (fun S ↦ by rw [hP_len]; exact hmL)
    (fun S q hle e he ↦ by
      have hset : gridWalkSetAux q = S.1 := by
        by_contra hne
        exact not_lt.mpr hle (hwt_lt_of_ne S q hne)
      have hedges := gridWalkSetAux_edges_eq (P S) q ((hP_set S).trans hset.symm)
      rwa [← hedges])
    (fun S q ↦ by
      by_cases hset : gridWalkSetAux q = S.1
      · have hq_wt := gridWalkSetAux_weight q rfl
        simp only [Nat.sub_zero, zero_add, hset] at hq_wt
        rw [hq_wt, hP_wt S]; push_cast; linarith
      · exact le_of_lt (hwt_lt_of_ne S q hset)) ?_
  intro S₁ S₂ hne
  have hdiff_ne : (symmDiff S₁.1 S₂.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; exact hne (Subtype.ext (symmDiff_eq_bot.mp hemp))
  let d₀ := (symmDiff S₁.1 S₂.1).min' hdiff_ne
  have hd₀_mem : d₀ ∈ symmDiff S₁.1 S₂.1 := Finset.min'_mem _ hdiff_ne
  have hagree : ∀ z : Fin m, z.val < d₀.val → (z ∈ S₁.1 ↔ z ∈ S₂.1) := by
    intro z hz
    have hnot : z ∉ symmDiff S₁.1 S₂.1 := fun hm ↦
      not_le.mpr hz (Finset.min'_le _ z hm)
    simp only [Finset.mem_symmDiff, not_or, not_and_or, not_not] at hnot
    tauto
  have hlay : gridLayer S₁.1 d₀.val = gridLayer S₂.1 d₀.val := by
    unfold gridLayer; congr 1; ext z; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨(hagree z hlt).mp hz, hlt⟩,
           fun ⟨hz, hlt⟩ ↦ ⟨(hagree z hlt).mpr hz, hlt⟩⟩
  rcases Finset.mem_symmDiff.mp hd₀_mem with ⟨hd₁, hd₂⟩ | ⟨hd₂, hd₁⟩
  · right
    refine ⟨(some (⟨gridLayer S₂.1 d₀.val, by have := gridLayer_le_card S₂.1 d₀.val; omega⟩,
                   ⟨d₀.val, by omega⟩),
             some (⟨gridLayer S₂.1 d₀.val, by have := gridLayer_le_card S₂.1 d₀.val; omega⟩,
                   ⟨d₀.val + 1, by omega⟩)),
      hP_hor S₂ d₀ hd₂, ?_⟩
    simp only [F, gridFaultSet, Finset.mem_image]
    refine ⟨d₀, hd₁, Prod.ext ?_ ?_⟩
    · exact congrArg Option.some (Prod.ext (Fin.ext hlay) rfl)
    · exact congrArg Option.some (Prod.ext (Fin.ext hlay) rfl)
  · left
    refine ⟨(some (⟨gridLayer S₁.1 d₀.val, by have := gridLayer_le_card S₁.1 d₀.val; omega⟩,
                   ⟨d₀.val, by omega⟩),
             some (⟨gridLayer S₁.1 d₀.val, by have := gridLayer_le_card S₁.1 d₀.val; omega⟩,
                   ⟨d₀.val + 1, by omega⟩)),
      hP_hor S₁ d₀ hd₁, ?_⟩
    simp only [F, gridFaultSet, Finset.mem_image]
    refine ⟨d₀, hd₂, Prod.ext ?_ ?_⟩
    · exact congrArg Option.some (Prod.ext (Fin.ext hlay.symm) rfl)
    · exact congrArg Option.some (Prod.ext (Fin.ext hlay.symm) rfl)


/-! ### Theorem 3 (`thm:lower-bound`, `main.tex:331-336`) -/

/-- **Theorem 3** (`thm:lower-bound`, `main.tex:331-336`):
For all positive integers `n, f, L` with `L ≥ 2`, there exists an `n`-vertex positively
edge-weighted directed graph `W` on `Fin n` such that every `(L, f)`-replacement path covering
for `W` has covering value at least `min (∑ i ∈ Finset.range f, (L - 2).choose i) n`. -/
theorem theorem_lower_bound {n f L : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) (hL : 2 ≤ L) :
    ∃ W : WeightedDigraph (Fin n),
      ∀ C : ReplacementPathCovering W L f,
        min (∑ i ∈ Finset.range f, (L - 2).choose i) n ≤ C.coveringValue := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨⟨⊥, fun _ _ ↦ 1, fun _ _ h ↦ False.elim h⟩, fun C ↦ ?_⟩
    exact (Nat.min_le_right _ 1).trans C.one_le_coveringValue
  · have hn2 : 2 ≤ n := by omega
    by_cases hsmall : n ≤ (L + 1) * min f L
    · let k := min n (L + 1)
      have hk2 : 2 ≤ k := le_min hn2 (by omega)
      have hkn : k ≤ n := Nat.min_le_left n (L + 1)
      have hkL : k ≤ L + 1 := Nat.min_le_right n (L + 1)
      let e : Fin k ↪ Fin n := Fin.castLEEmb hkn
      refine ⟨(cycleDigraph k).embed e, fun C ↦ ?_⟩
      obtain ⟨C₀, hC₀⟩ := coveringValue_embed_ge (cycleDigraph k) e C
      have hlb := cycleDigraph_rpc_lower_bound hk2 hkL C₀
      have hn_le : n ≤ k * min f (k - 1) := by
        by_cases hle : n ≤ L + 1
        · have hk_eq : k = n := Nat.min_eq_left hle
          rw [hk_eq]
          have hpos : 1 ≤ min f (n - 1) := le_min hf (by omega)
          exact Nat.le_mul_of_pos_right n hpos
        · have hk_eq : k = L + 1 := Nat.min_eq_right (by omega)
          rw [hk_eq, show L + 1 - 1 = L by omega]
          exact hsmall
      exact (Nat.min_le_right _ n).trans (hn_le.trans (hlb.trans hC₀))
    · let m := L - 2
      let r := min (f - 1) m
      have hcard_grid : Fintype.card (GridVertex m r) ≤ n := by
        have h1 : Fintype.card (GridVertex m r) = (r + 1) * (m + 1) + 1 := by
          simp [GridVertex]
        rw [h1]
        have hr1 : r + 1 ≤ min f L := by omega
        have hm1 : m + 1 ≤ L - 1 := by omega
        have hmin_pos : 1 ≤ min f L := le_min hf (by omega)
        have hstep : (r + 1) * (m + 1) + 1 ≤ (L + 1) * min f L := by
          calc (r + 1) * (m + 1) + 1
              ≤ min f L * (L - 1) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul hr1 hm1) 1
            _ ≤ min f L * (L - 1) + 2 * min f L := by omega
            _ = (L - 1 + 2) * min f L := by ring
            _ = (L + 1) * min f L := by congr 1; omega
        omega
      let e : GridVertex m r ↪ Fin n :=
        (Fintype.equivFin (GridVertex m r)).toEmbedding.trans (Fin.castLEEmb hcard_grid)
      refine ⟨(gridDigraph m r).embed e, fun C ↦ ?_⟩
      obtain ⟨C₀, hC₀⟩ := coveringValue_embed_ge (gridDigraph m r) e C
      have hlb := gridDigraph_rpc_lower_bound (m := m) (r := r) (by omega) (by omega) C₀
      have hsum_eq : ∑ i ∈ Finset.range f, (L - 2).choose i =
          ∑ i ∈ Finset.range (r + 1), m.choose i := by
        by_cases hfm : f - 1 ≤ m
        · rw [show r + 1 = f by omega]
        · rw [show r = m by omega]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) (fun i hi hnot ↦ ?_)
          simp only [Finset.mem_range] at hi hnot
          exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hsum_eq]
      exact (Nat.min_le_left _ n).trans (hlb.trans hC₀)

attribute [nolint defsWithUnderscore]
  WeightedDigraph.embed cycleDigraph GridVertex gridLayer gridDigraph

end Papers.arxiv_2604_27966
