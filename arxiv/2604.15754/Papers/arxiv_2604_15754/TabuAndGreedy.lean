module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Suguira, Kam-Fung Cheung, Michael
   G. H. Bell, Hitomi Nakanishi, Fumitaka Kurauchi, Supun Perera, Yogi Vidyattama, "Urban
   transit network design using spanning tree: A case study of Canberra transit network",
   arXiv:2604.15754, https://arxiv.org/abs/2604.15754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2604_15754.SwapObjective
public import Papers.arxiv_2604_15754.TreeSwap

import Mathlib.Tactic.Linarith

/-!
# Link Swapping with Tabu Search and Greedy Link Addition (`arXiv:2604.15754`)

Formalizes the Tabu Search heuristic of Sections 2.4–2.5 (`fig:pseudo_code`,
`spt_tabu_search.tex` lines 290–305 and 404–479) and the greedy link-addition relaxation of
Section 4 (`eq:greedy_algorithm_with_additional_links`, lines 632–658):

1. **FIFO tabu list (`tabuEnqueue`, `tabuCapDefault`)**: bounded chronological queue of swapped
   link pairs `(a, b)` evicting the oldest entry upon reaching capacity, together with
   `tabuCapDefault n = n / 4 ≤ n / 2` (`spt_tabu_search.tex` lines 407–412).
2. **Link Swapping with Tabu Search (`SwapStep`, `TabuIterate`, `tabuStep`, `tabuRun`)**:
   - Kruskal initialization (`initTabuFromKruskal`) constructing a valid initial `G.SpanningTree`.
   - `tabuStep` implementing Algorithm 1 (`fig:pseudo_code` lines 442–459): global aspiration when
     `Z(T') < bestObj` (accepting even tabu moves), non-tabu minimum selection otherwise
     (permitting worse moves to escape local optima), and FIFO tabu update.
   - `tabuStep_invariant`, `tabuRun_invariant`, and `tabuRun_bestObj_antitone` establishing tree
     preservation, tabu-size bounds, and antitone best objective values.
3. **Greedy link-addition relaxation (`addEdgeGraph`, `greedyAddStep`, `greedyAddChain`)**:
   - Iterative relaxation `T_{+α}^* = T_{+α-1}^* ∪ argmin_{e} Z(T_{+α-1}^* ∪ e)` from an initial
     spanning tree `T₀` inside `G`.
   - Monotone graph chain (`greedyAddChain_mono`), connectivity preservation, exact edge-count
     progression `(Fintype.card V - 1) + α` reaching `G`, antitone passenger-kilometers
     (`passengerKmObj_greedyAddChain_antitone`), one-step `argmin` optimality
     (`greedyAddChain_one_step_optimal`), and `tdLowerBound` / `passengerKmObj G` lower bounds.

## Main declarations

- `Papers.arxiv_2604_15754.tabuEnqueue`, `Papers.arxiv_2604_15754.tabuEnqueue_length_le`,
  `Papers.arxiv_2604_15754.tabuEnqueue_evicts_oldest`,
  `Papers.arxiv_2604_15754.tabuCapDefault_le_half`
- `Papers.arxiv_2604_15754.SwapStep`, `Papers.arxiv_2604_15754.IsSwapNeighbor`,
  `Papers.arxiv_2604_15754.swapStepOfCut`, `Papers.arxiv_2604_15754.TabuIterate`,
  `Papers.arxiv_2604_15754.TabuIterateInvariant`, `Papers.arxiv_2604_15754.initTabuFromKruskal`,
  `Papers.arxiv_2604_15754.tabuStep`, `Papers.arxiv_2604_15754.tabuRun`,
  - `Papers.arxiv_2604_15754.tabuStep_invariant`, `Papers.arxiv_2604_15754.tabuStep_aspiration`,
    `Papers.arxiv_2604_15754.tabuRun_invariant`,
    `Papers.arxiv_2604_15754.tabuRun_bestObj_antitone`
- `Papers.arxiv_2604_15754.addEdgeGraph`, `Papers.arxiv_2604_15754.greedyAddStep`,
  `Papers.arxiv_2604_15754.greedyAddChain`, `Papers.arxiv_2604_15754.greedyAddChain_mono`,
  `Papers.arxiv_2604_15754.greedyAddChain_connected`,
  `Papers.arxiv_2604_15754.greedyAddChain_ncard_edgeSet`,
  `Papers.arxiv_2604_15754.greedyAddChain_one_step_optimal`,
  `Papers.arxiv_2604_15754.passengerKmObj_greedyAddChain_antitone`,
  `Papers.arxiv_2604_15754.tdLowerBound_le_passengerKmObj_greedyAddChain`
-/

public section

namespace Papers.arxiv_2604_15754

open SimpleGraph

/-! ### Section 1: FIFO Tabu Queue and Capacity Bounds (`spt_tabu_search.tex` lines 404–412) -/

section TabuQueue

/-- Chronological FIFO update of a bounded tabu list of maximum length `cap`: appends `x` and
evicts the oldest head element if `L` is already at capacity (`spt_tabu_search.tex` lines
408, 457). -/
@[expose] def tabuEnqueue {α : Type*} (cap : ℕ) (L : List α) (x : α) : List α :=
  if cap = 0 then []
  else if L.length < cap then L ++ [x]
  else L.drop 1 ++ [x]

/-- Definitional formula for `tabuEnqueue`. -/
theorem tabuEnqueue_def {α : Type*} (cap : ℕ) (L : List α) (x : α) :
    tabuEnqueue cap L x =
      if cap = 0 then []
      else if L.length < cap then L ++ [x]
      else L.drop 1 ++ [x] := rfl

@[simp, grind =]
theorem tabuEnqueue_zero {α : Type*} (L : List α) (x : α) :
    tabuEnqueue 0 L x = [] := rfl

/-- When `L` has strictly fewer than `cap` entries, `tabuEnqueue` appends `x` without eviction. -/
theorem tabuEnqueue_of_lt {α : Type*} {cap : ℕ} {L : List α} (h : L.length < cap) (x : α) :
    tabuEnqueue cap L x = L ++ [x] := by
  have hne : cap ≠ 0 := by omega
  simp [tabuEnqueue_def, hne, h]

/-- Enqueuing preserves the capacity upper bound `L.length ≤ cap`. -/
theorem tabuEnqueue_length_le {α : Type*} {cap : ℕ} {L : List α} (hL : L.length ≤ cap)
    (x : α) : (tabuEnqueue cap L x).length ≤ cap := by
  by_cases h0 : cap = 0
  · subst h0; simp
  · by_cases hlt : L.length < cap
    · rw [tabuEnqueue_of_lt hlt x, List.length_append, List.length_singleton]
      omega
    · have heq : L.length = cap := by omega
      simp only [tabuEnqueue_def, h0, ↓reduceIte, hlt, List.length_append, List.length_drop,
        List.length_singleton]
      omega

/-- The newly inserted element always lies in `tabuEnqueue cap L x` when `0 < cap`. -/
theorem mem_tabuEnqueue_of_pos {α : Type*} {cap : ℕ} (hpos : 0 < cap) (L : List α) (x : α) :
    x ∈ tabuEnqueue cap L x := by
  have hne : cap ≠ 0 := by omega
  simp only [tabuEnqueue_def, hne, ↓reduceIte]
  split_ifs <;> simp

/-- When `L = y :: rest` has full length `cap > 0`, `tabuEnqueue` evicts the oldest entry `y`
and appends `x`. -/
theorem tabuEnqueue_evicts_oldest {α : Type*} {cap : ℕ} (hpos : 0 < cap) {y : α}
    {rest L : List α} (hcons : L = y :: rest) (hlen : L.length = cap) (x : α) :
    tabuEnqueue cap L x = rest ++ [x] := by
  subst hcons
  have hne : cap ≠ 0 := by omega
  have hnlt : ¬ (y :: rest).length < cap := by omega
  simp only [tabuEnqueue_def, hne, ↓reduceIte, hnlt, List.drop_succ_cons, List.drop_zero]

/-- Default tabu list length `⌊N / 4⌋` adopted in Section 2.4 (`spt_tabu_search.tex` line 412). -/
@[expose] def tabuCapDefault (n : ℕ) : ℕ := n / 4

/-- Definitional formula for `tabuCapDefault`. -/
theorem tabuCapDefault_def (n : ℕ) : tabuCapDefault n = n / 4 := rfl

/-- The default capacity `⌊N / 4⌋` stays within the `N / 2` degradation threshold of
Tsubakitani and Evans (1998) (`spt_tabu_search.tex` line 411). -/
theorem tabuCapDefault_le_half (n : ℕ) : tabuCapDefault n ≤ n / 2 := by
  rw [tabuCapDefault_def]
  omega

end TabuQueue

/-! ### Section 2: Link Swapping with Tabu Search (`fig:pseudo_code`, Algorithm 1) -/

section TabuSearch

/-- A candidate swapping step storing the removed link `delLink`, the added link `addLink`, and
the resulting spanning tree `nextTree : G.SpanningTree`. -/
@[ext]
structure SwapStep {V : Type*} (G : SimpleGraph V) where
  /-- Removed link `a ∈ E(T)`. -/
  delLink : Sym2 V
  /-- Added link `b ∈ E(G)` reconnecting the two components of `T - a`. -/
  addLink : Sym2 V
  /-- Resulting spanning tree `T_{-a}^{+b}` of `G`. -/
  nextTree : G.SpanningTree

/-- Certificate that `c : SwapStep G` arises from `T` by Proposition 1's valid edge swap across
the cut of an edge `T.toSimpleGraph.Adj u v`. -/
@[expose] def IsSwapNeighbor {V : Type*} {G : SimpleGraph V} (T : G.SpanningTree)
    (c : SwapStep G) : Prop :=
  ∃ u v b₁ b₂ : V,
    T.toSimpleGraph.Adj u v ∧
    G.Adj b₁ b₂ ∧
    b₁ ∈ T.toSimpleGraph.bridgeReachSet u v ∧
    b₂ ∈ T.toSimpleGraph.bridgeReachSet v u ∧
    c.delLink = s(u, v) ∧
    c.addLink = s(b₁, b₂) ∧
    c.nextTree.toSimpleGraph = swapEdgeGraph T.toSimpleGraph u v b₁ b₂

/-- Definitional formula for `IsSwapNeighbor`. -/
theorem isSwapNeighbor_def {V : Type*} {G : SimpleGraph V} (T : G.SpanningTree)
    (c : SwapStep G) :
    IsSwapNeighbor T c =
      (∃ u v b₁ b₂ : V,
        T.toSimpleGraph.Adj u v ∧
        G.Adj b₁ b₂ ∧
        b₁ ∈ T.toSimpleGraph.bridgeReachSet u v ∧
        b₂ ∈ T.toSimpleGraph.bridgeReachSet v u ∧
        c.delLink = s(u, v) ∧
        c.addLink = s(b₁, b₂) ∧
        c.nextTree.toSimpleGraph = swapEdgeGraph T.toSimpleGraph u v b₁ b₂) := rfl

/-- Construct a `SwapStep G` from a valid bridge-cut edge swap (`prop:swapping_procedure`). -/
@[expose] def swapStepOfCut {V : Type*} {G : SimpleGraph V} (T : G.SpanningTree)
    {u v b₁ b₂ : V} (hadj : T.toSimpleGraph.Adj u v) (hbG : G.Adj b₁ b₂)
    (hb₁ : b₁ ∈ T.toSimpleGraph.bridgeReachSet u v)
    (hb₂ : b₂ ∈ T.toSimpleGraph.bridgeReachSet v u) : SwapStep G where
  delLink := s(u, v)
  addLink := s(b₁, b₂)
  nextTree := swapSpanningTree T hadj hbG hb₁ hb₂

/-- `swapStepOfCut` satisfies `IsSwapNeighbor`. -/
theorem isSwapNeighbor_swapStepOfCut {V : Type*} {G : SimpleGraph V} (T : G.SpanningTree)
    {u v b₁ b₂ : V} (hadj : T.toSimpleGraph.Adj u v) (hbG : G.Adj b₁ b₂)
    (hb₁ : b₁ ∈ T.toSimpleGraph.bridgeReachSet u v)
    (hb₂ : b₂ ∈ T.toSimpleGraph.bridgeReachSet v u) :
    IsSwapNeighbor T (swapStepOfCut T hadj hbG hb₁ hb₂) :=
  ⟨u, v, b₁, b₂, hadj, hbG, hb₁, hb₂, rfl, rfl, rfl⟩

/-- Lift a `Finset`-level `G.IsSpanningTree` to a bundled `G.SpanningTree`. -/
@[expose] def spanningTreeOfIsSpanningTree {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsSpanningTree F) : G.SpanningTree where
  toSimpleGraph := fromEdgeSet (F : Set (Sym2 V))
  le := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF.1)
  isTree := hF.2

/-- Edge set of `spanningTreeOfIsSpanningTree hF` equals `F`. -/
theorem edgeSet_spanningTreeOfIsSpanningTree {V : Type*} {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : G.IsSpanningTree F) :
    (spanningTreeOfIsSpanningTree hF).toSimpleGraph.edgeSet = (F : Set (Sym2 V)) := by
  change (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V))
  rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr
    (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hF.1 he))]

/-- Iterate snapshot of Link Swapping with Tabu Search (`fig:pseudo_code` lines 424–460):
current spanning tree `_n T`, incumbent best tree `T*`, incumbent objective `Z*`, tabu list `ℒ`,
and iteration counter `n`. -/
@[ext]
structure TabuIterate {V : Type*} (G : SimpleGraph V) where
  /-- Current spanning tree `_n T`. -/
  curr : G.SpanningTree
  /-- Best spanning tree `T*` found so far. -/
  best : G.SpanningTree
  /-- Best objective value `Z* = Z(T*)`. -/
  bestObj : ℝ
  /-- Chronological tabu list `ℒ` of swapped link pairs `(a, b)`. -/
  tabuList : List (Sym2 V × Sym2 V)
  /-- Iteration counter `n`. -/
  iter : ℕ

/-- Core invariant maintained across all iterations of Algorithm 1: `bestObj = Z(best)`,
`bestObj ≤ Z(curr)`, and `tabuList.length ≤ cap`. -/
@[expose] noncomputable def TabuIterateInvariant {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t d : V → V → ℝ) (cap : ℕ) (s : TabuIterate G) : Prop :=
  s.bestObj = passengerKmObj s.best.toSimpleGraph t d ∧
    s.bestObj ≤ passengerKmObj s.curr.toSimpleGraph t d ∧
    s.tabuList.length ≤ cap

/-- Definitional formula for `TabuIterateInvariant`. -/
theorem tabuIterateInvariant_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t d : V → V → ℝ) (cap : ℕ) (s : TabuIterate G) :
    TabuIterateInvariant G t d cap s =
      (s.bestObj = passengerKmObj s.best.toSimpleGraph t d ∧
        s.bestObj ≤ passengerKmObj s.curr.toSimpleGraph t d ∧
        s.tabuList.length ≤ cap) := rfl

/-- Initialize a `TabuIterate G` from any starting spanning tree `T₀ : G.SpanningTree`
(`fig:pseudo_code` lines 424–429). -/
@[expose] noncomputable def initTabuIterate {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T₀ : G.SpanningTree) (t d : V → V → ℝ) : TabuIterate G where
  curr := T₀
  best := T₀
  bestObj := passengerKmObj T₀.toSimpleGraph t d
  tabuList := []
  iter := 0

/-- `initTabuIterate` satisfies `TabuIterateInvariant`. -/
theorem initTabuIterate_invariant {V : Type*} [Fintype V] {G : SimpleGraph V}
    (T₀ : G.SpanningTree) (t d : V → V → ℝ) (cap : ℕ) :
    TabuIterateInvariant G t d cap (initTabuIterate T₀ t d) := by
  refine ⟨rfl, le_rfl, ?_⟩
  simp [initTabuIterate]

/-- Initialize Algorithm 1 using Kruskal's minimum spanning tree `G.kruskalFinset τ`
(`fig:pseudo_code` line 425). -/
@[expose] noncomputable def initTabuFromKruskal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (t d : V → V → ℝ)
    {m : ℕ} (τ : Fin m ≃ ↥G.edgeFinset) : TabuIterate G :=
  initTabuIterate (spanningTreeOfIsSpanningTree (hG.isSpanningTree_kruskalFinset τ)) t d

/-- Kruskal initialization establishes `TabuIterateInvariant`, sets `iter = 0`, matches the
Kruskal edge set, and yields a spanning tree minimizing total link distance `∑ e, w e` when `τ`
orders `w` nondecreasingly. -/
theorem initTabuFromKruskal_props {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (t d : V → V → ℝ)
    {m : ℕ} (τ : Fin m ≃ ↥G.edgeFinset) (cap : ℕ)
    {w : Sym2 V → ℝ} (hwτ : Monotone (fun i ↦ w (τ i))) :
    let s₀ := initTabuFromKruskal hG t d τ
    TabuIterateInvariant G t d cap s₀ ∧
      s₀.iter = 0 ∧
      s₀.best.toSimpleGraph.edgeSet = (G.kruskalFinset τ : Set (Sym2 V)) ∧
      ∀ T' : Finset (Sym2 V), G.IsSpanningTree T' →
        ∑ e ∈ G.kruskalFinset τ, w e ≤ ∑ e ∈ T', w e := by
  intro s₀
  refine ⟨initTabuIterate_invariant _ t d cap, rfl, ?_, fun T' hT' ↦ ?_⟩
  · exact edgeSet_spanningTreeOfIsSpanningTree (hG.isSpanningTree_kruskalFinset τ)
  · exact hG.sum_kruskalFinset_le_sum_of_isSpanningTree hwτ hT'

/-- Select a minimum-score element from a list (`none` on `[]`). -/
@[expose] noncomputable def argminBy {α : Type*} (score : α → ℝ) : List α → Option α
  | [] => none
  | a :: l =>
    match argminBy score l with
    | none => some a
    | some b => if score a ≤ score b then some a else some b

/-- `argminBy` returns `some` whenever the list is nonempty. -/
theorem argminBy_ne_none {α : Type*} (score : α → ℝ) :
    ∀ {l : List α}, l ≠ [] → ∃ a, argminBy score l = some a
  | [], h => (h rfl).elim
  | x :: l, _ => by
    cases hrec : argminBy score l with
    | none => exact ⟨x, by simp [argminBy, hrec]⟩
    | some b =>
      by_cases hxb : score x ≤ score b
      · exact ⟨x, by simp [argminBy, hrec, hxb]⟩
      · exact ⟨b, by simp [argminBy, hrec, hxb]⟩

/-- Any element returned by `argminBy` belongs to the input list. -/
theorem argminBy_mem {α : Type*} (score : α → ℝ) :
    ∀ {l : List α} {a : α}, argminBy score l = some a → a ∈ l
  | [], _, h => by simp [argminBy] at h
  | x :: l, a, h => by
    simp only [argminBy] at h
    cases hrec : argminBy score l with
    | none =>
      rw [hrec] at h
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    | some b =>
      rw [hrec] at h
      dsimp only at h
      split_ifs at h
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_self
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_of_mem x (argminBy_mem score hrec)

/-- Any element returned by `argminBy` minimizes `score` across the input list. -/
theorem argminBy_le {α : Type*} (score : α → ℝ) :
    ∀ {l : List α} {a : α}, argminBy score l = some a → ∀ y ∈ l, score a ≤ score y
  | [], _, _, _, hy => by simp at hy
  | x :: l, a, h, y, hy => by
    simp only [argminBy] at h
    cases hrec : argminBy score l with
    | none =>
      rw [hrec] at h
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.mp hy with rfl | hyl
      · exact le_rfl
      · exfalso
        obtain ⟨b, hb⟩ := argminBy_ne_none score (List.ne_nil_of_mem hyl)
        rw [hrec] at hb
        simp at hb
    | some b =>
      rw [hrec] at h
      dsimp only at h
      have hmin_l : ∀ z ∈ l, score b ≤ score z := argminBy_le score hrec
      split_ifs at h with hxb
      · obtain rfl := Option.some.inj h
        rcases List.mem_cons.mp hy with rfl | hyl
        · exact le_rfl
        · exact hxb.trans (hmin_l y hyl)
      · obtain rfl := Option.some.inj h
        rcases List.mem_cons.mp hy with rfl | hyl
        · exact (lt_of_not_ge hxb).le
        · exact hmin_l y hyl

/-- One iteration of Link Swapping with Tabu Search (`fig:pseudo_code` lines 442–459):
given candidate swaps `cands`, evaluates `Z(nextTree)` on all candidates, checks the global
aspiration criterion `γ_{(a', b')} < Z*` (accepting even tabu swaps), and otherwise picks the
lowest-objective non-tabu candidate and updates the FIFO tabu list `ℒ`. -/
@[expose] noncomputable def tabuStep {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (cands : List (SwapStep G)) (s : TabuIterate G) :
    TabuIterate G := by
  classical
  exact match argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) cands with
  | none => { s with iter := s.iter + 1 }
  | some cBest =>
    if passengerKmObj cBest.nextTree.toSimpleGraph t d < s.bestObj then
      { curr := cBest.nextTree
        best := cBest.nextTree
        bestObj := passengerKmObj cBest.nextTree.toSimpleGraph t d
        tabuList := s.tabuList
        iter := s.iter + 1 }
    else
      let nonTabu := cands.filter (fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList))
      match argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) nonTabu with
      | none => { s with iter := s.iter + 1 }
      | some cNext =>
        { curr := cNext.nextTree
          best := s.best
          bestObj := s.bestObj
          tabuList := tabuEnqueue cap s.tabuList (cNext.delLink, cNext.addLink)
          iter := s.iter + 1 }

/-- `tabuStep` increments the iteration counter by `1`. -/
theorem tabuStep_iter {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (cands : List (SwapStep G)) (s : TabuIterate G) :
    (tabuStep t d cap cands s).iter = s.iter + 1 := by
  classical
  simp only [tabuStep]
  cases h1 : argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) cands with
  | none => rfl
  | some cBest =>
    dsimp only
    split_ifs
    · rfl
    · cases h2 : argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d)
          (cands.filter fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList)) <;> rfl

/-- `tabuStep` preserves `TabuIterateInvariant` (exact `bestObj`, `bestObj ≤ Z(curr)`, and
`tabuList.length ≤ cap`). -/
theorem tabuStep_invariant {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (cands : List (SwapStep G)) {s : TabuIterate G}
    (hs : TabuIterateInvariant G t d cap s) :
    TabuIterateInvariant G t d cap (tabuStep t d cap cands s) := by
  classical
  rcases hs with ⟨hbest, hcurr, hlen⟩
  simp only [TabuIterateInvariant, tabuStep]
  cases h1 : argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) cands with
  | none => exact ⟨hbest, hcurr, hlen⟩
  | some cBest =>
    dsimp only
    split_ifs with himp
    · exact ⟨rfl, le_rfl, hlen⟩
    · set nonTabu := cands.filter (fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList))
      cases h2 :
          argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) nonTabu with
      | none => exact ⟨hbest, hcurr, hlen⟩
      | some cNext =>
        have hmem_f : cNext ∈ nonTabu := argminBy_mem _ h2
        have hmem : cNext ∈ cands := (List.mem_filter.mp hmem_f).1
        have hle_best : passengerKmObj cBest.nextTree.toSimpleGraph t d ≤
            passengerKmObj cNext.nextTree.toSimpleGraph t d :=
          argminBy_le _ h1 cNext hmem
        have hnot_lt : s.bestObj ≤ passengerKmObj cBest.nextTree.toSimpleGraph t d :=
          le_of_not_gt himp
        exact ⟨hbest, hnot_lt.trans hle_best, tabuEnqueue_length_le hlen _⟩

/-- `tabuStep` never increases the incumbent best objective `bestObj`. -/
theorem tabuStep_bestObj_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (cands : List (SwapStep G)) (s : TabuIterate G) :
    (tabuStep t d cap cands s).bestObj ≤ s.bestObj := by
  classical
  simp only [tabuStep]
  cases h1 : argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d) cands with
  | none => exact le_rfl
  | some cBest =>
    dsimp only
    split_ifs with himp
    · exact himp.le
    · cases h2 : argminBy (fun c : SwapStep G ↦ passengerKmObj c.nextTree.toSimpleGraph t d)
          (cands.filter fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList)) <;> exact le_rfl

/-- **Aspiration criterion (`spt_tabu_search.tex` line 409, `fig:pseudo_code` lines 444–447)**:
if some candidate `c ∈ cands` strictly improves `s.bestObj`, then `tabuStep` strictly decreases
`bestObj` to at most `Z(c.nextTree)` regardless of whether `(c.delLink, c.addLink)` is in
`s.tabuList`. -/
theorem tabuStep_aspiration {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) {cands : List (SwapStep G)} {s : TabuIterate G}
    {c : SwapStep G} (hc : c ∈ cands)
    (hlt : passengerKmObj c.nextTree.toSimpleGraph t d < s.bestObj) :
    (tabuStep t d cap cands s).bestObj < s.bestObj ∧
      (tabuStep t d cap cands s).bestObj ≤ passengerKmObj c.nextTree.toSimpleGraph t d := by
  classical
  have hne : cands ≠ [] := List.ne_nil_of_mem hc
  obtain ⟨cBest, h1⟩ := argminBy_ne_none
    (fun x : SwapStep G ↦ passengerKmObj x.nextTree.toSimpleGraph t d) hne
  have hle : passengerKmObj cBest.nextTree.toSimpleGraph t d ≤
      passengerKmObj c.nextTree.toSimpleGraph t d := argminBy_le _ h1 c hc
  have himp : passengerKmObj cBest.nextTree.toSimpleGraph t d < s.bestObj :=
    hle.trans_lt hlt
  have hbest_eq : (tabuStep t d cap cands s).bestObj =
      passengerKmObj cBest.nextTree.toSimpleGraph t d := by
    simp only [tabuStep, h1, himp, ↓reduceIte]
  rw [hbest_eq]
  exact ⟨himp, hle⟩

/-- On a singleton candidate list `[c]` that strictly improves `s.bestObj`, `tabuStep` updates
`bestObj` directly to `Z(c.nextTree)`. -/
theorem tabuStep_aspiration_singleton {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) {s : TabuIterate G} (c : SwapStep G)
    (hlt : passengerKmObj c.nextTree.toSimpleGraph t d < s.bestObj) :
    (tabuStep t d cap [c] s).bestObj = passengerKmObj c.nextTree.toSimpleGraph t d := by
  classical
  simp only [tabuStep, argminBy, hlt, ↓reduceIte]

/-- **Non-improving move acceptance (`spt_tabu_search.tex` lines 300, 448–458)**: when no
candidate beats `s.bestObj`, `tabuStep` selects a minimum-objective non-tabu candidate (even if
worse than `s.curr`) and inserts its link pair into the tabu list when `0 < cap`. -/
theorem tabuStep_non_improving_selects_nonTabu {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) {cap : ℕ} (hcap : 0 < cap) {cands : List (SwapStep G)}
    {s : TabuIterate G} (hno : ∀ c ∈ cands, s.bestObj ≤ passengerKmObj c.nextTree.toSimpleGraph t d)
    {c₀ : SwapStep G} (hc₀ : c₀ ∈ cands) (hnt₀ : (c₀.delLink, c₀.addLink) ∉ s.tabuList) :
    ∃ cNext ∈ cands,
      (cNext.delLink, cNext.addLink) ∉ s.tabuList ∧
      (∀ y ∈ cands, (y.delLink, y.addLink) ∉ s.tabuList →
        passengerKmObj cNext.nextTree.toSimpleGraph t d ≤
          passengerKmObj y.nextTree.toSimpleGraph t d) ∧
      (tabuStep t d cap cands s).curr = cNext.nextTree ∧
      (cNext.delLink, cNext.addLink) ∈ (tabuStep t d cap cands s).tabuList := by
  classical
  have hne : cands ≠ [] := List.ne_nil_of_mem hc₀
  obtain ⟨cBest, h1⟩ := argminBy_ne_none
    (fun x : SwapStep G ↦ passengerKmObj x.nextTree.toSimpleGraph t d) hne
  have hcBest_mem : cBest ∈ cands := argminBy_mem _ h1
  have hnlt : ¬ passengerKmObj cBest.nextTree.toSimpleGraph t d < s.bestObj :=
    not_lt.mpr (hno cBest hcBest_mem)
  let nonTabu := cands.filter (fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList))
  have hc₀_f : c₀ ∈ nonTabu := List.mem_filter.mpr ⟨hc₀, decide_eq_true hnt₀⟩
  obtain ⟨cNext, h2⟩ := argminBy_ne_none
    (fun x : SwapStep G ↦ passengerKmObj x.nextTree.toSimpleGraph t d)
    (List.ne_nil_of_mem hc₀_f)
  have hmem_f : cNext ∈ nonTabu := argminBy_mem _ h2
  have hmem_c : cNext ∈ cands := (List.mem_filter.mp hmem_f).1
  have hnt_c : (cNext.delLink, cNext.addLink) ∉ s.tabuList := by
    have := (List.mem_filter.mp hmem_f).2
    simpa using this
  have hstep_eq : tabuStep t d cap cands s =
      { curr := cNext.nextTree
        best := s.best
        bestObj := s.bestObj
        tabuList := tabuEnqueue cap s.tabuList (cNext.delLink, cNext.addLink)
        iter := s.iter + 1 } := by
    unfold tabuStep
    rw [h1]
    simp only [hnlt, ↓reduceIte]
    have h2' : argminBy (fun c ↦ passengerKmObj c.nextTree.toSimpleGraph t d)
        (List.filter (fun c ↦ decide ((c.delLink, c.addLink) ∉ s.tabuList)) cands) =
          some cNext := by
      convert h2 using 2
    rw [h2']
  refine ⟨cNext, hmem_c, hnt_c, fun y hy hny ↦ ?_, ?_, ?_⟩
  · exact argminBy_le _ h2 y (List.mem_filter.mpr ⟨hy, decide_eq_true hny⟩)
  · rw [hstep_eq]
  · rw [hstep_eq]
    exact mem_tabuEnqueue_of_pos hcap s.tabuList (cNext.delLink, cNext.addLink)

/-- Execute `n` iterations of `tabuStep` using a candidate-generation schedule
`schedule : ℕ → TabuIterate G → List (SwapStep G)` (`fig:pseudo_code` lines 430–460). -/
@[expose] noncomputable def tabuRun {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (schedule : ℕ → TabuIterate G → List (SwapStep G)) :
    ℕ → TabuIterate G → TabuIterate G
  | 0, s => s
  | n + 1, s =>
    let s' := tabuRun t d cap schedule n s
    tabuStep t d cap (schedule n s') s'

/-- `tabuRun` advances the iteration counter by `n`. -/
theorem tabuRun_iter {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (schedule : ℕ → TabuIterate G → List (SwapStep G))
    (n : ℕ) (s : TabuIterate G) :
    (tabuRun t d cap schedule n s).iter = s.iter + n := by
  induction n with
  | zero => simp [tabuRun]
  | succ n ih =>
    rw [tabuRun, tabuStep_iter, ih]
    omega

/-- `tabuRun` preserves `TabuIterateInvariant` across any number of iterations `n`. -/
theorem tabuRun_invariant {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (schedule : ℕ → TabuIterate G → List (SwapStep G))
    (n : ℕ) {s : TabuIterate G} (hs : TabuIterateInvariant G t d cap s) :
    TabuIterateInvariant G t d cap (tabuRun t d cap schedule n s) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact tabuStep_invariant t d cap _ ih

/-- The incumbent best objective along `tabuRun` is antitone in the iteration count `n`. -/
theorem tabuRun_bestObj_antitone {V : Type*} [Fintype V] {G : SimpleGraph V}
    (t d : V → V → ℝ) (cap : ℕ) (schedule : ℕ → TabuIterate G → List (SwapStep G))
    (s : TabuIterate G) :
    Antitone (fun n ↦ (tabuRun t d cap schedule n s).bestObj) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact tabuStep_bestObj_le t d cap _ _

end TabuSearch

/-! ### Section 3: Greedy Link-Addition Relaxation (`eq:greedy_algorithm_with_additional_links`,
Section 4) -/

section GreedyRelaxation

variable {V : Type*}

/-- Graph obtained by adding edge `e : Sym2 V` to `H : SimpleGraph V`. -/
@[expose] def addEdgeGraph (H : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  H ⊔ fromEdgeSet {e}

/-- Definitional formula for `addEdgeGraph`. -/
theorem addEdgeGraph_def (H : SimpleGraph V) (e : Sym2 V) :
    addEdgeGraph H e = H ⊔ fromEdgeSet {e} := rfl

/-- `H` is always a subgraph of `addEdgeGraph H e`. -/
theorem le_addEdgeGraph (H : SimpleGraph V) (e : Sym2 V) : H ≤ addEdgeGraph H e :=
  le_sup_left

/-- Adding an edge `e ∈ G.edgeSet` to `H ≤ G` stays inside `G`. -/
theorem addEdgeGraph_le_of_mem {H G : SimpleGraph V} (hHG : H ≤ G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : addEdgeGraph H e ≤ G :=
  sup_le hHG (G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (Set.singleton_subset_iff.mpr he)))

/-- Adding a non-diagonal edge `e` inserts `e` into `H.edgeSet`. -/
theorem edgeSet_addEdgeGraph {H : SimpleGraph V} {e : Sym2 V} (hnd : ¬ e.IsDiag) :
    (addEdgeGraph H e).edgeSet = insert e H.edgeSet := by
  rw [addEdgeGraph_def, edgeSet_sup, edgeSet_fromEdgeSet]
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro (hx | ⟨rfl, _⟩)
    · exact Or.inr hx
    · exact Or.inl rfl
  · rintro (rfl | hx)
    · exact Or.inr ⟨rfl, hnd⟩
    · exact Or.inl hx

/-- Adding a non-diagonal edge `e` inserts `e` into `H.edgeFinset`. -/
theorem edgeFinset_addEdgeGraph [Fintype V] [DecidableEq V] {H : SimpleGraph V} {e : Sym2 V}
    [DecidableRel H.Adj] [Fintype (addEdgeGraph H e).edgeSet] (hnd : ¬ e.IsDiag) :
    (addEdgeGraph H e).edgeFinset = insert e H.edgeFinset := by
  apply Finset.coe_injective
  push_cast
  exact edgeSet_addEdgeGraph hnd

/-- One greedy relaxation step (`eq:greedy_algorithm_with_additional_links`): among all edges in
`G.edgeFinset \ H.edgeFinset`, selects one minimizing `passengerKmObj (addEdgeGraph H e) t d`,
leaving `H` unchanged if no edges remain. -/
@[expose] noncomputable def greedyAddStep [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (H : SimpleGraph V) : SimpleGraph V := by
  classical
  exact match argminBy (fun e : Sym2 V ↦ passengerKmObj (addEdgeGraph H e) t d)
      (G.edgeFinset \ H.edgeFinset).toList with
  | none => H
  | some e => addEdgeGraph H e

/-- The greedy sequence `T_{+α}^*` starting from `T₀ : G.SpanningTree`
(`eq:greedy_algorithm_with_additional_links`, `spt_tabu_search.tex` line 637). -/
@[expose] noncomputable def greedyAddChain [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) : ℕ → SimpleGraph V
  | 0 => T₀.toSimpleGraph
  | α + 1 => greedyAddStep G t d (greedyAddChain G t d T₀ α)

/-- Definitional base case `T_{+0}^* = T₀`. -/
@[simp, grind =]
theorem greedyAddChain_zero [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) :
    greedyAddChain G t d T₀ 0 = T₀.toSimpleGraph := rfl

/-- Definitional successor case `T_{+(α+1)}^* = greedyAddStep G t d T_{+α}^*`. -/
@[simp, grind =]
theorem greedyAddChain_succ [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) (α : ℕ) :
    greedyAddChain G t d T₀ (α + 1) =
      greedyAddStep G t d (greedyAddChain G t d T₀ α) := rfl

/-- One greedy step enlarges or preserves `H`. -/
theorem le_greedyAddStep [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (H : SimpleGraph V) : H ≤ greedyAddStep G t d H := by
  classical
  simp only [greedyAddStep]
  cases argminBy _ (G.edgeFinset \ H.edgeFinset).toList with
  | none => exact le_rfl
  | some e => exact le_addEdgeGraph H e

/-- If `H ≤ G`, then `greedyAddStep G t d H ≤ G`. -/
theorem greedyAddStep_le_of_le [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (t d : V → V → ℝ) {H : SimpleGraph V} (hHG : H ≤ G) : greedyAddStep G t d H ≤ G := by
  classical
  simp only [greedyAddStep]
  cases h : argminBy (fun e : Sym2 V ↦ passengerKmObj (addEdgeGraph H e) t d)
      (G.edgeFinset \ H.edgeFinset).toList with
  | none => exact hHG
  | some e =>
    have he : e ∈ G.edgeFinset \ H.edgeFinset := Finset.mem_toList.mp (argminBy_mem _ h)
    have heG : e ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
    exact addEdgeGraph_le_of_mem hHG heG

/-- Every greedy stage `greedyAddChain G t d T₀ α` is monotone in `α`. -/
theorem greedyAddChain_mono [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) :
    Monotone (greedyAddChain G t d T₀) := by
  refine monotone_nat_of_le_succ fun α ↦ ?_
  exact le_greedyAddStep G t d _

/-- Every greedy stage `greedyAddChain G t d T₀ α` remains a subgraph of `G`. -/
theorem greedyAddChain_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) (α : ℕ) :
    greedyAddChain G t d T₀ α ≤ G := by
  induction α with
  | zero => exact T₀.le
  | succ α ih => exact greedyAddStep_le_of_le t d ih

/-- Every greedy stage `greedyAddChain G t d T₀ α` is connected because it contains `T₀`. -/
theorem greedyAddChain_connected [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (t d : V → V → ℝ) (T₀ : G.SpanningTree) (α : ℕ) :
    (greedyAddChain G t d T₀ α).Connected :=
  T₀.isTree.connected.mono (greedyAddChain_mono G t d T₀ (Nat.zero_le α))

/-- **One-step `argmin` optimality (`eq:greedy_algorithm_with_additional_links`)**:
for any edge `e ∈ G.edgeFinset`, `greedyAddChain ... (α + 1)` achieves passenger-kilometers at
most `passengerKmObj (addEdgeGraph (greedyAddChain ... α) e) t d` (assuming nonnegative
distances and demands). -/
theorem greedyAddChain_one_step_optimal [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {t d : V → V → ℝ} (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y)
    (hd : ∀ i j : V, 0 ≤ d i j) (T₀ : G.SpanningTree) (α : ℕ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    passengerKmObj (greedyAddChain G t d T₀ (α + 1)) t d ≤
      passengerKmObj (addEdgeGraph (greedyAddChain G t d T₀ α) e) t d := by
  classical
  set H := greedyAddChain G t d T₀ α
  have hH_conn : H.Connected := greedyAddChain_connected G t d T₀ α
  have hHG : H ≤ G := greedyAddChain_le G t d T₀ α
  by_cases heH : e ∈ H.edgeFinset
  · have hadd_eq : addEdgeGraph H e = H := by
      apply le_antisymm _ (le_addEdgeGraph H e)
      exact addEdgeGraph_le_of_mem le_rfl (mem_edgeFinset.mp heH)
    rw [greedyAddChain_succ, hadd_eq]
    exact passengerKmObj_le_of_le (le_greedyAddStep G t d H) hH_conn
      (fun x y hxy ↦ ht (greedyAddStep_le_of_le t d hHG hxy)) hd
  · have he_diff : e ∈ (G.edgeFinset \ H.edgeFinset).toList :=
      Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨he, heH⟩)
    obtain ⟨eBest, hmin⟩ := argminBy_ne_none
      (fun x : Sym2 V ↦ passengerKmObj (addEdgeGraph H x) t d) (List.ne_nil_of_mem he_diff)
    have hstep : greedyAddStep G t d H = addEdgeGraph H eBest := by
      unfold greedyAddStep
      rw [hmin]
    rw [greedyAddChain_succ, hstep]
    exact argminBy_le _ hmin e he_diff

/-- Total passenger-kilometers along `greedyAddChain` is antitone in the number of added links
`α` (`spt_tabu_search.tex` line 643). -/
theorem passengerKmObj_greedyAddChain_antitone [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {t d : V → V → ℝ} (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y)
    (hd : ∀ i j : V, 0 ≤ d i j) (T₀ : G.SpanningTree) :
    Antitone (fun α ↦ passengerKmObj (greedyAddChain G t d T₀ α) t d) := by
  refine antitone_nat_of_succ_le fun α ↦ ?_
  have hH_conn : (greedyAddChain G t d T₀ α).Connected :=
    greedyAddChain_connected G t d T₀ α
  have hle_step : greedyAddChain G t d T₀ α ≤ greedyAddChain G t d T₀ (α + 1) :=
    le_greedyAddStep G t d _
  have ht_step : ∀ ⦃x y : V⦄, (greedyAddChain G t d T₀ (α + 1)).Adj x y → 0 ≤ t x y :=
    fun x y hxy ↦ ht (greedyAddChain_le G t d T₀ (α + 1) hxy)
  exact passengerKmObj_le_of_le hle_step hH_conn ht_step hd

/-- Each greedy step either adds exactly `1` edge (`|E| + 1`) when `H < G` or
leaves `H = G` unchanged when all links of `G` have been added. -/
theorem greedyAddChain_ncard_edgeSet [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (t d : V → V → ℝ) (T₀ : G.SpanningTree) (α : ℕ) :
    let m := G.edgeFinset.card - (Fintype.card V - 1)
    (greedyAddChain G t d T₀ α).edgeSet.ncard =
      if α ≤ m then (Fintype.card V - 1) + α else G.edgeFinset.card := by
  classical
  have hbase : T₀.toSimpleGraph.edgeFinset.card = Fintype.card V - 1 := by
    have hc := T₀.isTree.card_edgeFinset
    omega
  have hT₀_sub : T₀.toSimpleGraph.edgeFinset ⊆ G.edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono T₀.le (mem_edgeFinset.mp he))
  have hcard_le_G : Fintype.card V - 1 ≤ G.edgeFinset.card := by
    rw [← hbase]
    exact Finset.card_le_card hT₀_sub
  suffices h : ∀ k : ℕ,
      (greedyAddChain G t d T₀ k).edgeFinset.card =
        if k ≤ G.edgeFinset.card - (Fintype.card V - 1) then
          (Fintype.card V - 1) + k
        else G.edgeFinset.card by
    intro m
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact h α
  intro k
  induction k with
  | zero =>
    simp only [greedyAddChain_zero, Nat.zero_le, ↓reduceIte, add_zero]
    exact hbase
  | succ k ih =>
    let H := greedyAddChain G t d T₀ k
    have ih' : H.edgeFinset.card =
        if k ≤ G.edgeFinset.card - (Fintype.card V - 1) then (Fintype.card V - 1) + k
        else G.edgeFinset.card := ih
    have hHG : H ≤ G := greedyAddChain_le G t d T₀ k
    have hH_sub : H.edgeFinset ⊆ G.edgeFinset := fun e he ↦
      mem_edgeFinset.mpr (edgeSet_mono hHG (mem_edgeFinset.mp he))
    by_cases hlt : k < G.edgeFinset.card - (Fintype.card V - 1)
    · have hk_le : k ≤ G.edgeFinset.card - (Fintype.card V - 1) := hlt.le
      have hk1_le : k + 1 ≤ G.edgeFinset.card - (Fintype.card V - 1) := hlt
      simp only [hk_le, ↓reduceIte] at ih'
      simp only [hk1_le, ↓reduceIte]
      have hcard_lt : H.edgeFinset.card < G.edgeFinset.card := by omega
      have hne_empty : G.edgeFinset \ H.edgeFinset ≠ ∅ := by
        intro hemp
        have hsub' : G.edgeFinset ⊆ H.edgeFinset := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub'
        omega
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne_empty
      obtain ⟨e, hmin⟩ := argminBy_ne_none
        (fun x : Sym2 V ↦ passengerKmObj (addEdgeGraph H x) t d)
        (List.ne_nil_of_mem (Finset.mem_toList.mpr he₀))
      have he_mem : e ∈ G.edgeFinset \ H.edgeFinset := Finset.mem_toList.mp (argminBy_mem _ hmin)
      have heG : e ∈ G.edgeSet := mem_edgeFinset.mp (Finset.mem_sdiff.mp he_mem).1
      have heH : e ∉ H.edgeFinset := (Finset.mem_sdiff.mp he_mem).2
      have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet heG
      have hstep : greedyAddStep G t d H = addEdgeGraph H e := by
        unfold greedyAddStep
        rw [hmin]
      change (greedyAddStep G t d H).edgeFinset.card = _
      rw [hstep, edgeFinset_addEdgeGraph hnd, Finset.card_insert_of_notMem heH, ih']
      omega
    · have hk_ge : G.edgeFinset.card - (Fintype.card V - 1) ≤ k := not_lt.mp hlt
      have hk1_nle : ¬ k + 1 ≤ G.edgeFinset.card - (Fintype.card V - 1) := by omega
      simp only [hk1_nle, ↓reduceIte]
      have hH_card : H.edgeFinset.card = G.edgeFinset.card := by
        by_cases heq_k : k = G.edgeFinset.card - (Fintype.card V - 1)
        · have hk_le : k ≤ G.edgeFinset.card - (Fintype.card V - 1) := heq_k.le
          simp only [hk_le, ↓reduceIte] at ih'
          omega
        · have hk_nle : ¬ k ≤ G.edgeFinset.card - (Fintype.card V - 1) := by omega
          simp only [hk_nle, ↓reduceIte] at ih'
          exact ih'
      have heq_set : H.edgeFinset = G.edgeFinset :=
        Finset.eq_of_subset_of_card_le hH_sub hH_card.ge
      have hemp : (G.edgeFinset \ H.edgeFinset).toList = [] := by
        rw [heq_set, Finset.sdiff_self, Finset.toList_empty]
      have hstep : greedyAddStep G t d H = H := by
        unfold greedyAddStep
        rw [hemp]
        rfl
      change (greedyAddStep G t d H).edgeFinset.card = G.edgeFinset.card
      rw [hstep, hH_card]

/-- Every greedy stage `greedyAddChain G t d T₀ α` is bounded below by `passengerKmObj G t d` and
(under zero-diagonal triangle-inequality link distances) by `tdLowerBound t d`
(`spt_tabu_search.tex` line 643). -/
theorem tdLowerBound_le_passengerKmObj_greedyAddChain [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {t d : V → V → ℝ}
    (ht : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ t x y) (hd : ∀ i j : V, 0 ≤ d i j)
    (T₀ : G.SpanningTree) (α : ℕ) :
    passengerKmObj G t d ≤ passengerKmObj (greedyAddChain G t d T₀ α) t d ∧
      ((∀ x : V, t x x ≤ 0) → (∀ x y z : V, t x z ≤ t x y + t y z) →
        tdLowerBound t d ≤ passengerKmObj (greedyAddChain G t d T₀ α) t d) := by
  have hconn := greedyAddChain_connected G t d T₀ α
  have hle := greedyAddChain_le G t d T₀ α
  refine ⟨passengerKmObj_le_of_le hle hconn ht hd, fun hdiag htri ↦ ?_⟩
  exact tdLowerBound_le_passengerKmObj hconn hdiag htri hd

end GreedyRelaxation

end Papers.arxiv_2604_15754
