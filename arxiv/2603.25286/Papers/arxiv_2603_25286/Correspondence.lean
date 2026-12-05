module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25286.Defs

/-!
# Edge-Graphs and the NAS–Eulerian Digraph Correspondence

This module formalizes the edge-graph $E_n(S)$ of a periodic $n$-window sequence and the
bijective correspondence between $\mathcal{NAS}_k(n)$ of period $m$ and antinegative Eulerian
subgraphs of $B_k(n - 1)$ with $m$ edges (Mitchell and Wild, *Negative Avoiding Sequences*,
`arXiv:2603.25286`, Section 3.2):

1. **Edge-graph $E_n(S)$ (`edgeGraph`)**:
   the subdigraph of $B_k(n - 1)$ with edges corresponding to the $n$-tuples
   $\mathbf{s}_n(0), \dots, \mathbf{s}_n(m - 1)$ and vertices having in-degree at least one.
2. **Antinegativity equivalence (`isNAS_iff_isAntinegative_edgeGraph`)**:
   a periodic $n$-window sequence $S$ is an $\mathcal{NAS}_k(n)$ iff $E_n(S)$ is antinegative.
3. **Eulerian correspondence (`eulerianSubgraph_edgeGraph_of_isNAS` and
   `exists_isNAS_of_eulerianSubgraph`)**:
   $E_n(S)$ is an antinegative Eulerian subgraph of $B_k(n - 1)$ with $m$ edges whenever $S$ is
   an $\mathcal{NAS}_k(n)$ of period $m$; conversely, every antinegative Eulerian subgraph $T$ of
   $B_k(n - 1)$ with $m \ge 1$ edges equals $E_n(S)$ for some $\mathcal{NAS}_k(n)$ $S$ of
   period $m$.

## Main declarations

- `Papers.«arxiv-2603.25286».windowPred`, `Papers.«arxiv-2603.25286».edgeGraph`
- `Papers.«arxiv-2603.25286».edgeSetOf_edgeGraph`,
  `Papers.«arxiv-2603.25286».verts_edgeGraph_eq_inDegree_pos`
- `Papers.«arxiv-2603.25286».isNAS_iff_isAntinegative_edgeGraph`
- `Papers.«arxiv-2603.25286».eulerianSubgraph_edgeGraph_of_isNAS`
- `Papers.«arxiv-2603.25286».exists_isWindowSeq_of_eulerianSubgraph`
- `Papers.«arxiv-2603.25286».exists_isNAS_of_eulerianSubgraph`

## Source correspondence

- `NAS_combined_260423_w_bbl.tex`:
  - Definition 3.4 (`\label{definition:En(s)}`): `edgeGraph`, `edgeSetOf_edgeGraph`,
    `verts_edgeGraph_eq_inDegree_pos`.
  - Lemma 3.1 (`\label{lemma:NAS_iff_antinegative}`): `isNAS_iff_isAntinegative_edgeGraph`.
  - Theorem 3.2 (`\label{theorem:correspondence}`): `eulerianSubgraph_edgeGraph_of_isNAS`,
    `exists_isNAS_of_eulerianSubgraph` (with the standing assumption $m \ge 1$ from
    Definition 3.4 made explicit).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2603_25286

section EdgeGraphAndCorrespondence

/-- Reindexed `n`-tuple window `window S n i` as a `(n - 1 + 1)`-tuple edge label in `B_k(n - 1)`
when `1 ≤ n`. -/
def windowPred {k n : ℕ} (hn : 1 ≤ n) (S : ℕ → ZMod k) (i : ℕ) : Fin (n - 1 + 1) → ZMod k :=
  tupleCast (Nat.sub_add_cancel hn).symm (window S n i)

@[simp]
theorem windowPred_inj {k n : ℕ} (hn : 1 ≤ n) {S₁ S₂ : ℕ → ZMod k} {i j : ℕ} :
    windowPred hn S₁ i = windowPred hn S₂ j ↔ window S₁ n i = window S₂ n j := by
  change (tupleCastEquiv k (Nat.sub_add_cancel hn).symm) (window S₁ n i) =
    (tupleCastEquiv k (Nat.sub_add_cancel hn).symm) (window S₂ n j) ↔ _
  exact (tupleCastEquiv k (Nat.sub_add_cancel hn).symm).injective.eq_iff

theorem windowPred_eq_neg_iff {k n : ℕ} (hn : 1 ≤ n) {S : ℕ → ZMod k} {i j : ℕ} :
    windowPred hn S i = -windowPred hn S j ↔ window S n i = -window S n j := by
  rw [windowPred, windowPred, ← tupleCast_neg]
  change (tupleCastEquiv k (Nat.sub_add_cancel hn).symm) (window S n i) =
    (tupleCastEquiv k (Nat.sub_add_cancel hn).symm) (-window S n j) ↔ _
  exact (tupleCastEquiv k (Nat.sub_add_cancel hn).symm).injective.eq_iff

theorem windowPred_mod {k n m : ℕ} (hn : 1 ≤ n) {S : ℕ → ZMod k} (hS : Function.Periodic S m)
    (i : ℕ) :
    windowPred hn S (i % m) = windowPred hn S i := by
  simp only [windowPred, window_mod hS]

/-- For `2 ≤ n`, `edgeSrc (windowPred hn S i) = window S (n - 1) i`. -/
@[simp]
theorem edgeSrc_windowPred {k n : ℕ} (hn : 2 ≤ n) (S : ℕ → ZMod k) (i : ℕ) :
    edgeSrc (windowPred (by omega) S i) = window S (n - 1) i := by
  ext ⟨j, hj⟩
  rfl

/-- For `2 ≤ n`, `edgeTgt (windowPred hn S i) = window S (n - 1) (i + 1)`. -/
@[simp]
theorem edgeTgt_windowPred {k n : ℕ} (hn : 2 ≤ n) (S : ℕ → ZMod k) (i : ℕ) :
    edgeTgt (windowPred (by omega) S i) = window S (n - 1) (i + 1) := by
  ext ⟨j, hj⟩
  dsimp only [edgeTgt_apply, windowPred, tupleCast_apply, window_apply, Fin.succ, Fin.cast]
  congr 1
  omega

/-- The edge-graph `E_n(S)` of a `k`-ary sequence `S` of period `m`: the subgraph of `B_k(n - 1)`
whose edges correspond to the `n`-tuples `window S n i` (`0 ≤ i < m`) and whose vertices are the
vertices incident to these edges (equivalently, vertices with in-degree at least one when `S` is
periodic). -/
def edgeGraph (k n m : ℕ) (S : ℕ → ZMod k) : (deBruijnDigraphZMod k (n - 1)).Subgraph :=
  if hn : 1 ≤ n then
    subgraphOfEdges k (n - 1) { windowPred hn S i | i < m }
  else ⊥

/-- For `1 ≤ n`, `edgeGraph k n m S` unfolds to
`subgraphOfEdges k (n - 1) { windowPred hn S i | i < m }`. -/
theorem edgeGraph_of_one_le {k n m : ℕ} (hn : 1 ≤ n) (S : ℕ → ZMod k) :
    edgeGraph k n m S = subgraphOfEdges k (n - 1) { windowPred hn S i | i < m } := by
  simp [edgeGraph, hn]

/-- For `2 ≤ n`, `edgeSetOf (edgeGraph k n m S)` is `{ windowPred _ S i | i < m }`. -/
theorem edgeSetOf_edgeGraph {k n m : ℕ} (hn : 2 ≤ n) (S : ℕ → ZMod k) :
    edgeSetOf (edgeGraph k n m S) = { windowPred (by omega) S i | i < m } := by
  rw [edgeGraph_of_one_le (by omega), edgeSetOf_subgraphOfEdges (by omega)]

/-- When `2 ≤ n`, `0 < m`, and `S` is `m`-periodic, `edgeSetOf (edgeGraph k n m S)` equals the set
of all `n`-tuples occurring anywhere in `S` (reindexed to `Fin (n - 1 + 1) → ZMod k`). -/
theorem edgeSetOf_edgeGraph_eq_range {k n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {S : ℕ → ZMod k} (hS : Function.Periodic S m) :
    edgeSetOf (edgeGraph k n m S) = Set.range (windowPred (by omega) S) := by
  rw [edgeSetOf_edgeGraph hn]
  ext e
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i % m, Nat.mod_lt i hm, ?_⟩⟩
  rw [windowPred_mod (by omega) hS, hi]

/-- For `2 ≤ n`, `0 < m`, and `m`-periodic `S`, the vertex set of `edgeGraph k n m S` consists
precisely of those vertices in `B_k(n - 1)` having in-degree at least `1` in `edgeGraph k n m S`. -/
theorem verts_edgeGraph_eq_inDegree_pos {k n m : ℕ} [Finite (ZMod k)] (hn : 2 ≤ n) (hm : 0 < m)
    {S : ℕ → ZMod k} (hS : Function.Periodic S m) :
    (edgeGraph k n m S).verts = { v | 0 < (edgeGraph k n m S).inDegree v } := by
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [edgeGraph_of_one_le (by omega)] at hv ⊢
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl | rfl⟩ := hv
    · have hi' : (i + m - 1) % m < m := Nat.mod_lt _ hm
      have hadj : (subgraphOfEdges k (n - 1) { windowPred (by omega) S i | i < m }).Adj
          (window S (n - 1) ((i + m - 1) % m)) (window S (n - 1) i) := by
        rw [subgraphOfEdges_adj_iff (by omega)]
        refine ⟨windowPred (by omega) S ((i + m - 1) % m), ⟨(i + m - 1) % m, hi', rfl⟩,
          edgeSrc_windowPred hn S _, ?_⟩
        rw [edgeTgt_windowPred hn S _]
        have hmod : ((i + m - 1) % m + 1) % m = i := by
          rw [Nat.mod_add_mod, show i + m - 1 + 1 = i + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        rw [← window_mod hS, hmod]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨window S (n - 1) ((i + m - 1) % m), hadj⟩
    · have hadj : (subgraphOfEdges k (n - 1) { windowPred (by omega) S i | i < m }).Adj
          (window S (n - 1) i) (window S (n - 1) (i + 1)) := by
        rw [subgraphOfEdges_adj_iff (by omega)]
        exact ⟨windowPred (by omega) S i, ⟨i, hi, rfl⟩,
          edgeSrc_windowPred hn S i, edgeTgt_windowPred hn S i⟩
      exact (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨window S (n - 1) i, (edgeTgt_windowPred hn S i).symm ▸ hadj⟩
  · obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp hv
    exact (edgeGraph k n m S).tail_vert hu

/-- A periodic `n`-window sequence `S` is a Negative Avoiding Sequence if and only if its
edge-graph `E_n(S)` is antinegative in `B_k(n - 1)`. -/
theorem isNAS_iff_isAntinegative_edgeGraph {k n m : ℕ} (hn : 2 ≤ n)
    {S : ℕ → ZMod k} (hwin : IsWindowSeq k n m S) :
    IsNAS k n m S ↔ IsAntinegative (edgeGraph k n m S) := by
  rw [isNAS_def, and_iff_right hwin, isAntinegative_iff_edgeSetOf (by omega),
    edgeSetOf_edgeGraph_eq_range hn hwin.1 hwin.2.1]
  refine ⟨fun h _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, fun h i j hij ↦ ?_⟩
  · apply h j i
    rw [← windowPred_eq_neg_iff (by omega), hi, hj]
  · exact h (windowPred (by omega) S j) ⟨j, rfl⟩ ⟨i, (windowPred_eq_neg_iff (by omega)).mpr hij⟩

/-- If `S` is a `k`-ary Negative Avoiding Sequence of span `n` (`2 ≤ n`) and period `m`, then
`E_n(S)` is an antinegative Eulerian subgraph of `B_k(n - 1)` containing `m` edges. -/
theorem eulerianSubgraph_edgeGraph_of_isNAS {k n m : ℕ} [Fintype (ZMod k)] (hn : 2 ≤ n)
    {S : ℕ → ZMod k} (hnas : IsNAS k n m S) :
    IsAntinegative (edgeGraph k n m S) ∧
      IsEulerianSubgraph (edgeGraph k n m S) ∧
      edgeCount (edgeGraph k n m S) = m := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnp : 1 ≤ n - 1 := by omega
  have hm : 0 < m := hnas.1.1
  have hper : Function.Periodic S m := hnas.1.2.1
  have huniq := hnas.1.2.2
  have hant : IsAntinegative (edgeGraph k n m S) :=
    (isNAS_iff_isAntinegative_edgeGraph hn hnas.1).mp hnas
  have hinj : Set.InjOn (windowPred hn1 S) (Finset.range m) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact Nat.ModEq.eq_of_lt_of_lt (huniq i j ((windowPred_inj hn1).mp hij)) hi hj
  have hcard : edgeCount (edgeGraph k n m S) = m := by
    have hfin : (edgeSetOf (edgeGraph k n m S)).Finite := Set.toFinite _
    rw [edgeCount_def, ← hfin.coe_toFinset]
    have htofin : hfin.toFinset = (Finset.range m).image (windowPred hn1 S) := by
      ext e
      simp [edgeSetOf_edgeGraph hn]
    rw [htofin, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hbal : (edgeGraph k n m S).spanningCoe.IsBalanced := by
    intro v
    rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
    let Efin : Finset (Fin (n - 1 + 1) → ZMod k) := (edgeSetOf (edgeGraph k n m S)).toFinset
    have hEfin_mem : ∀ e, e ∈ Efin ↔ e ∈ edgeSetOf (edgeGraph k n m S) := fun e ↦ Set.mem_toFinset
    have hInEq : #{u | (edgeGraph k n m S).spanningCoe.Adj u v} =
        #{e ∈ Efin | edgeTgt e = v} := by
      refine Finset.card_bij (fun u _ ↦ edgeLabel hnp u v)
        (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj] at hu
        rw [Finset.mem_filter, hEfin_mem]
        exact ⟨(adj_iff_mem_edgeSetOf hnp).mp hu |>.2,
          edgeTgt_edgeLabel hnp ((edgeGraph k n m S).adj_sub hu)⟩
      · have hs := congrArg edgeSrc h
        simpa only [edgeSrc_edgeLabel] using hs
      · rw [Finset.mem_filter, hEfin_mem, mem_edgeSetOf_iff] at he
        refine ⟨edgeSrc e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Digraph.Subgraph.spanningCoe_adj]
          exact he.2 ▸ he.1
        · rw [← he.2, edgeLabel_edgeSrc_edgeTgt hnp e]
    have hOutEq : #{w | (edgeGraph k n m S).spanningCoe.Adj v w} =
        #{e ∈ Efin | edgeSrc e = v} := by
      refine Finset.card_bij (fun w _ ↦ edgeLabel hnp v w)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj] at hw
        rw [Finset.mem_filter, hEfin_mem]
        exact ⟨(adj_iff_mem_edgeSetOf hnp).mp hw |>.2, edgeSrc_edgeLabel _ _ _⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Digraph.Subgraph.spanningCoe_adj] at hw₁ hw₂
        have ht := congrArg edgeTgt h
        rwa [edgeTgt_edgeLabel hnp ((edgeGraph k n m S).adj_sub hw₁),
          edgeTgt_edgeLabel hnp ((edgeGraph k n m S).adj_sub hw₂)] at ht
      · rw [Finset.mem_filter, hEfin_mem, mem_edgeSetOf_iff] at he
        refine ⟨edgeTgt e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Digraph.Subgraph.spanningCoe_adj]
          exact he.2 ▸ he.1
        · rw [← he.2, edgeLabel_edgeSrc_edgeTgt hnp e]
    have hWinIn : #{e ∈ Efin | edgeTgt e = v} =
        #{i ∈ Finset.range m | window S (n - 1) ((i + 1) % m) = v} := by
      symm
      refine Finset.card_bij (fun i _ ↦ windowPred hn1 S i)
        (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        rw [hEfin_mem, edgeSetOf_edgeGraph hn]
        refine ⟨⟨i, hi.1, rfl⟩, ?_⟩
        rw [edgeTgt_windowPred hn S i, ← window_mod hper, hi.2]
      · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi.1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1)) h
      · rw [Finset.mem_filter, hEfin_mem, edgeSetOf_edgeGraph hn] at he
        obtain ⟨⟨i, hi, rfl⟩, htgt⟩ := he
        refine ⟨i, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hi, ?_⟩
        rw [window_mod hper (n - 1) (i + 1), ← edgeTgt_windowPred hn S i, htgt]
    have hWinOut : #{e ∈ Efin | edgeSrc e = v} =
        #{i ∈ Finset.range m | window S (n - 1) i = v} := by
      symm
      refine Finset.card_bij (fun i _ ↦ windowPred hn1 S i)
        (fun i hi ↦ ?_) (fun i hi j hj h ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        rw [hEfin_mem, edgeSetOf_edgeGraph hn]
        exact ⟨⟨i, hi.1, rfl⟩, by rw [edgeSrc_windowPred hn S i, hi.2]⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        exact hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hi.1))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hj.1)) h
      · rw [Finset.mem_filter, hEfin_mem, edgeSetOf_edgeGraph hn] at he
        obtain ⟨⟨i, hi, rfl⟩, hsrc⟩ := he
        refine ⟨i, ?_, rfl⟩
        simp [Finset.mem_filter, Finset.mem_range, hi, ← edgeSrc_windowPred hn S i, hsrc]
    have hRot : #{i ∈ Finset.range m | window S (n - 1) ((i + 1) % m) = v} =
        #{i ∈ Finset.range m | window S (n - 1) i = v} := by
      refine Finset.card_bij (fun i _ ↦ (i + 1) % m) (fun i hi ↦ ?_)
        (fun i hi j hj h ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact ⟨Nat.mod_lt _ hm, hi.2⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
        have hmod1 : (i + 1 + (m - 1)) % m = i := by
          rw [show i + 1 + (m - 1) = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi.1]
        have hmod2 : (j + 1 + (m - 1)) % m = j := by
          rw [show j + 1 + (m - 1) = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
        rw [← hmod1, ← hmod2, ← Nat.mod_add_mod, h, Nat.mod_add_mod]
      · simp only [Finset.mem_filter, Finset.mem_range] at hj
        let i := (j + m - 1) % m
        have hi_lt : i < m := Nat.mod_lt _ hm
        have hstep : (i + 1) % m = j := by
          dsimp only [i]
          rw [Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj.1]
        exact ⟨i, by simp [Finset.mem_filter, Finset.mem_range, hi_lt, hstep, hj.2], hstep⟩
    rw [hInEq, hWinIn, hRot, ← hWinOut, ← hOutEq]
  have hconn : (edgeGraph k n m S).coe.toSimpleGraphInclusive.Connected := by
    have hr : window S (n - 1) 0 ∈ (edgeGraph k n m S).verts := by
      rw [edgeGraph_of_one_le hn1]
      exact ⟨windowPred hn1 S 0, ⟨0, hm, rfl⟩, .inl (edgeSrc_windowPred hn S 0)⟩
    have hwalk : ∀ i : ℕ, Relation.ReflTransGen (edgeGraph k n m S).Adj
        (window S (n - 1) 0) (window S (n - 1) i) := by
      intro i
      induction i with
      | zero => exact .refl
      | succ i ih =>
        refine ih.tail ?_
        rw [edgeGraph_of_one_le hn1, subgraphOfEdges_adj_iff hnp]
        exact ⟨windowPred hn1 S i,
          ⟨i % m, Nat.mod_lt i hm, windowPred_mod hn1 hper i⟩,
          edgeSrc_windowPred hn S i, edgeTgt_windowPred hn S i⟩
    have hlift : ∀ {x y : Fin (n - 1) → ZMod k} (hx : x ∈ (edgeGraph k n m S).verts)
        (hy : y ∈ (edgeGraph k n m S).verts),
        Relation.ReflTransGen (edgeGraph k n m S).Adj x y →
          (edgeGraph k n m S).coe.toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hx hy hxy
      have hcoe : Relation.ReflTransGen (edgeGraph k n m S).coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        induction hxy with
        | refl => exact .refl
        | @tail a b hab hbc ih => exact (ih ((edgeGraph k n m S).head_vert hbc)).tail hbc
      exact Digraph.reflTransGen_imp_reachable hcoe
    have hreach_r : ∀ u : (edgeGraph k n m S).verts,
        (edgeGraph k n m S).coe.toSimpleGraphInclusive.Reachable ⟨window S (n - 1) 0, hr⟩ u := by
      rintro ⟨u, hu⟩
      rw [edgeGraph_of_one_le hn1] at hu
      obtain ⟨_, ⟨i, _, rfl⟩, rfl | rfl⟩ := hu
      · exact hlift hr _ (by rw [edgeSrc_windowPred hn S i]; exact hwalk i)
      · exact hlift hr _ (by rw [edgeTgt_windowPred hn S i]; exact hwalk (i + 1))
    have : Nonempty (edgeGraph k n m S).verts := ⟨⟨window S (n - 1) 0, hr⟩⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach_r u).symm.trans (hreach_r v)
  exact ⟨hant, ⟨hbal, hconn⟩, hcard⟩

private lemma path_vertices_length {U : Type*} {Q : U → U → Type*} {s t : U}
    (p : TauCeti.ArrowWalk Q s t) : p.vertices.length = p.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

private lemma path_vertices_zero {U : Type*} {Q : U → U → Type*} {s t : U}
    (p : TauCeti.ArrowWalk Q s t) :
    p.vertices[0]'(by rw [path_vertices_length]; exact Nat.succ_pos _) = s := by
  simp only [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.getElem_cons_zero]

private lemma path_vertices_last {U : Type*} {Q : U → U → Type*} {s t : U}
    (p : TauCeti.ArrowWalk Q s t) :
    p.vertices[p.length]'(by rw [path_vertices_length]; exact Nat.lt_succ_self _) = t := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    have hlen : (TauCeti.ArrowWalk.vertices p).length = TauCeti.ArrowWalk.length p + 1 :=
      path_vertices_length p
    have hcons : (TauCeti.ArrowWalk.cons p e).vertices =
        (TauCeti.ArrowWalk.vertices p) ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have hlen_c : (TauCeti.ArrowWalk.cons p e).length = TauCeti.ArrowWalk.length p + 1 := rfl
    simp only [hcons, hlen_c]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) :
    l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h
  rfl

private lemma path_arrows_getElem {U : Type*} {Q : U → U → Type*} {s t : U}
    (p : TauCeti.ArrowWalk Q s t) (r : ℕ) (hr : r < p.length) :
    ((TauCeti.ArrowWalk.arrows p)[r]'(by rw [TauCeti.ArrowWalk.length_arrows]; exact hr)).1 =
      p.vertices[r]'(by rw [path_vertices_length]; omega) ∧
    ((TauCeti.ArrowWalk.arrows p)[r]'(by rw [TauCeti.ArrowWalk.length_arrows]; exact hr)).2.1 =
      p.vertices[r + 1]'(by rw [path_vertices_length]; omega) := by
  induction p with
  | nil => simp at hr
  | @cons y z p e ih =>
    have hlen_a : (TauCeti.ArrowWalk.arrows p).length = TauCeti.ArrowWalk.length p :=
      TauCeti.ArrowWalk.length_arrows p
    have hlen_v : (TauCeti.ArrowWalk.vertices p).length = TauCeti.ArrowWalk.length p + 1 :=
      path_vertices_length p
    have hcons_a : TauCeti.ArrowWalk.arrows (TauCeti.ArrowWalk.cons p e) =
        TauCeti.ArrowWalk.arrows p ++ [⟨y, z, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons p e
    have hcons_v : (TauCeti.ArrowWalk.cons p e).vertices =
        (TauCeti.ArrowWalk.vertices p) ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    change r < TauCeti.ArrowWalk.length p + 1 at hr
    by_cases hrp : r < TauCeti.ArrowWalk.length p
    · obtain ⟨h1, h2⟩ := ih hrp
      refine ⟨?_, ?_⟩
      · rw [list_getElem_congr hcons_a r _ (by simp [hlen_a]; omega),
          list_getElem_congr hcons_v r _ (by simp [hlen_v]; omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact h1
      · rw [list_getElem_congr hcons_a r _ (by simp [hlen_a]; omega),
          list_getElem_congr hcons_v (r + 1) _ (by simp [hlen_v]; omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact h2
    · have hreq : r = TauCeti.ArrowWalk.length p := by omega
      subst hreq
      refine ⟨?_, ?_⟩
      · rw [list_getElem_congr hcons_a _ _ (by simp [hlen_a]),
          list_getElem_congr hcons_v _ _ (by simp [hlen_v]),
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp only [hlen_a, Nat.sub_self, List.getElem_singleton]
        exact (path_vertices_last p).symm
      · rw [list_getElem_congr hcons_a _ _ (by simp [hlen_a]),
          list_getElem_congr hcons_v _ _ (by simp [hlen_v]),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [hlen_v, Nat.sub_self, List.getElem_singleton]
        have hidx0 : TauCeti.ArrowWalk.length p - (TauCeti.ArrowWalk.arrows p).length = 0 := by
          omega
        let single : List (Σ x y, Q x y) := [⟨y, z, e⟩]
        have hfin : (⟨TauCeti.ArrowWalk.length p - (TauCeti.ArrowWalk.arrows p).length,
            by simp [single]⟩ : Fin single.length) = ⟨0, by simp [single]⟩ :=
          Fin.ext hidx0
        exact congrArg (fun idx : Fin single.length ↦ (single[idx.1]'idx.2).2.1) hfin

/-- Every Eulerian subgraph `T` of `B_k(n - 1)` with `m ≥ 1` edges equals `E_n(S)` for some
periodic `n`-window sequence `S` of period `m`. -/
theorem exists_isWindowSeq_of_eulerianSubgraph {k n m : ℕ} [Fintype (ZMod k)] (hn : 2 ≤ n)
    (hm : 1 ≤ m) {T : (deBruijnDigraphZMod k (n - 1)).Subgraph}
    (heul : IsEulerianSubgraph T) (hcard : edgeCount T = m) :
    ∃ S : ℕ → ZMod k, IsWindowSeq k n m S ∧ edgeGraph k n m S = T := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnp : 1 ≤ n - 1 := by omega
  have hm0 : 0 < m := by omega
  have : Nonempty T.verts := heul.2.nonempty
  let v₀ : T.verts := Classical.arbitrary T.verts
  let f : T.coe.toSimpleGraphInclusive →g T.spanningCoe.toSimpleGraphInclusive :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hadj
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
          Digraph.Subgraph.coe_adj, Digraph.Subgraph.spanningCoe_adj] at hadj ⊢
        exact ⟨Subtype.coe_ne_coe.mpr hadj.1, hadj.2⟩ }
  have hreach_span : ∀ u : Fin (n - 1) → ZMod k, T.spanningCoe.IsActive u →
      T.spanningCoe.toSimpleGraphInclusive.Reachable v₀.1 u := by
    rintro u ⟨w, hw | hw⟩
    · have hu : u ∈ T.verts := T.head_vert hw
      exact (heul.2.preconnected v₀ ⟨u, hu⟩).map f
    · have hu : u ∈ T.verts := T.tail_vert hw
      exact (heul.2.preconnected v₀ ⟨u, hu⟩).map f
  obtain ⟨p, hp⟩ := (Digraph.exists_closed_isEulerianTrail_iff T.spanningCoe v₀.1).mpr
    ⟨heul.1, hreach_span⟩
  have hp_len : p.length = m := by
    rw [hp.length_eq_arcCount, ← edgeCount_eq_arcCount hnp T, hcard]
  have hv_len : p.vertices.length = m + 1 := by
    rw [path_vertices_length p, hp_len]
  let arrs := TauCeti.ArrowWalk.arrows p
  have harrs_len : arrs.length = m := by
    rw [← hp_len]
    exact TauCeti.ArrowWalk.length_arrows p
  have harr_lt : ∀ t : ℕ, t % m < arrs.length := fun t ↦ harrs_len.symm ▸ Nat.mod_lt t hm0
  let vSeq : ℕ → Fin (n - 1) → ZMod k :=
    fun t ↦ p.vertices[t % m]'(by rw [hv_len]; exact Nat.lt_succ_of_lt (Nat.mod_lt t hm0))
  let S : ℕ → ZMod k := fun t ↦ vSeq t ⟨0, by omega⟩
  have hper : Function.Periodic S m := by
    intro t
    dsimp only [S, vSeq]
    have hidx : (⟨(t + m) % m, by rw [hv_len]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ hm0)⟩ :
        Fin p.vertices.length) =
        ⟨t % m, by rw [hv_len]; exact Nat.lt_succ_of_lt (Nat.mod_lt t hm0)⟩ :=
      Fin.ext (Nat.add_mod_right t m)
    exact congrFun
      (congrArg (fun idx : Fin p.vertices.length ↦ p.vertices[idx.1]'idx.2) hidx)
      ⟨0, by omega⟩
  have hstep : ∀ t : ℕ,
      vSeq t = (arrs[t % m]'(harr_lt t)).1 ∧
      vSeq (t + 1) = (arrs[t % m]'(harr_lt t)).2.1 := by
    intro t
    have hr_lt : t % m < p.length := by rw [hp_len]; exact Nat.mod_lt t hm0
    obtain ⟨h1, h2⟩ := path_arrows_getElem p (t % m) hr_lt
    refine ⟨h1.symm, ?_⟩
    change vSeq (t + 1) = ((TauCeti.ArrowWalk.arrows p)[t % m]'(by
      rw [TauCeti.ArrowWalk.length_arrows]; exact hr_lt)).2.1
    rw [h2]
    by_cases hwrap : t % m + 1 < m
    · have hmod : (t + 1) % m = t % m + 1 := by
        have hdiv := Nat.div_add_mod t m
        have heq : t + 1 = (t % m + 1) + m * (t / m) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
      dsimp only [vSeq]
      congr 2
    · have hwrap_eq : t % m + 1 = m := by omega
      have hmod : (t + 1) % m = 0 := by
        have hdiv := Nat.div_add_mod t m
        have heq : t + 1 = m * (t / m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq, Nat.mul_mod_right]
      have hzero : p.vertices[0]'(by rw [hv_len]; omega) =
          p.vertices[t % m + 1]'(by rw [hv_len]; omega) := by
        have h0 := path_vertices_zero p
        have hlast := path_vertices_last p
        have hidx : (⟨t % m + 1, by rw [hv_len]; omega⟩ : Fin p.vertices.length) =
            ⟨p.length, by rw [path_vertices_length p]; exact Nat.lt_succ_self _⟩ := by
          ext; simp [hp_len, hwrap_eq]
        exact h0.trans (hlast.symm.trans
          (congrArg (fun idx : Fin p.vertices.length ↦ p.vertices[idx.1]'idx.2) hidx.symm))
      dsimp only [vSeq]
      calc
        p.vertices[(t + 1) % m]'(by rw [hv_len]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ hm0)) =
            p.vertices[0]'(by rw [hv_len]; omega) := by congr 2
        _ = p.vertices[t % m + 1]'(by rw [hv_len]; omega) := hzero
  have hadj_seq : ∀ t : ℕ, T.Adj (vSeq t) (vSeq (t + 1)) := by
    intro t
    obtain ⟨h1, h2⟩ := hstep t
    rw [h1, h2]
    exact (arrs[t % m]'(harr_lt t)).2.2.down
  have hvSeq_coord : ∀ (j : ℕ) (hj : j < n - 1) (t : ℕ), vSeq t ⟨j, hj⟩ = S (t + j) := by
    intro j
    induction j with
    | zero => intro _ t; rfl
    | succ j ih =>
      intro hj t
      have hadj := (deBruijnDigraphZMod_adj_iff hnp).mp (T.adj_sub (hadj_seq t)) j hj
      rw [← hadj, ih (by omega) (t + 1)]
      simp only [S]
      congr 1
      omega
  have hwin_eq : ∀ t : ℕ,
      windowPred hn1 S t = edgeLabel hnp (vSeq t) (vSeq (t + 1)) := by
    intro t
    ext ⟨j, hj⟩
    simp only [windowPred, tupleCast_apply, window_apply]
    by_cases hlt : j < n - 1
    · have hcast : (⟨j, hj⟩ : Fin (n - 1 + 1)) = (⟨j, hlt⟩ : Fin (n - 1)).castSucc := rfl
      rw [hcast, edgeLabel_def, Fin.snoc_castSucc, hvSeq_coord j hlt t]
      rfl
    · have hj_last : j = n - 1 := by omega
      subst hj_last
      have hlast : (⟨n - 1, hj⟩ : Fin (n - 1 + 1)) = Fin.last (n - 1) := by ext; simp
      rw [hlast, edgeLabel_def, Fin.snoc_last, hvSeq_coord (n - 1 - 1) (by omega) (t + 1)]
      simp only [S, Fin.val_cast, Fin.val_last]
      congr 1
      omega
  have hwin : IsWindowSeq k n m S := by
    refine ⟨hm0, hper, fun i j hij ↦ ?_⟩
    rw [← windowPred_inj hn1, hwin_eq i, hwin_eq j] at hij
    have hsrc : vSeq i = vSeq j := by
      have h := congrArg edgeSrc hij; simpa only [edgeSrc_edgeLabel] using h
    have htgt : vSeq (i + 1) = vSeq (j + 1) := by
      have h := congrArg edgeTgt hij
      rwa [edgeTgt_edgeLabel hnp (T.adj_sub (hadj_seq i)),
        edgeTgt_edgeLabel hnp (T.adj_sub (hadj_seq j))] at h
    obtain ⟨hi1, hi2⟩ := hstep i
    obtain ⟨hj1, hj2⟩ := hstep j
    have harr_eq : arrs[i % m]'(harr_lt i) = arrs[j % m]'(harr_lt j) := by
      rcases h1 : arrs[i % m]'(harr_lt i) with ⟨x₁, y₁, e₁⟩
      rcases h2 : arrs[j % m]'(harr_lt j) with ⟨x₂, y₂, e₂⟩
      rw [h1] at hi1 hi2
      rw [h2] at hj1 hj2
      have hx : x₁ = x₂ := hi1.symm.trans (hsrc.trans hj1)
      have hy : y₁ = y₂ := hi2.symm.trans (htgt.trans hj2)
      subst hx hy
      simp [Subsingleton.elim e₁ e₂]
    exact (hp.nodup_arrows.getElem_inj_iff).mp harr_eq
  have hedge_eq : edgeSetOf (edgeGraph k n m S) = edgeSetOf T := by
    rw [edgeSetOf_edgeGraph hn]
    ext e
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨i, _, rfl⟩
      rw [hwin_eq i, mem_edgeSetOf_iff, edgeSrc_edgeLabel,
        edgeTgt_edgeLabel hnp (T.adj_sub (hadj_seq i))]
      exact hadj_seq i
    · rw [mem_edgeSetOf_iff] at he
      let arr : Σ x y : Fin (n - 1) → ZMod k, T.spanningCoe.AdjHom x y :=
        ⟨edgeSrc e, edgeTgt e, ⟨he⟩⟩
      obtain ⟨r, hr, harr⟩ := List.getElem_of_mem (hp.mem_arrows arr)
      rw [TauCeti.ArrowWalk.length_arrows, hp_len] at hr
      refine ⟨r, hr, ?_⟩
      rw [hwin_eq r]
      obtain ⟨hr1, hr2⟩ := hstep r
      have hr_mod : r % m = r := Nat.mod_eq_of_lt hr
      have harr' : arrs[r % m]'(harr_lt r) = arr := by
        have hidx : (⟨r % m, harr_lt r⟩ : Fin arrs.length) =
            ⟨r, by rw [harrs_len]; exact hr⟩ := Fin.ext hr_mod
        exact (congrArg (fun idx : Fin arrs.length ↦ arrs[idx.1]'idx.2) hidx).trans harr
      rw [harr'] at hr1 hr2
      rw [hr1, hr2, edgeLabel_edgeSrc_edgeTgt hnp e]
  have hsub_eq : edgeGraph k n m S = T := by
    have hadj_eq : ∀ x y, (edgeGraph k n m S).Adj x y ↔ T.Adj x y := by
      intro x y
      rw [adj_iff_mem_edgeSetOf hnp, adj_iff_mem_edgeSetOf hnp,
        edgeSetOf_edgeGraph hn, ← edgeSetOf_edgeGraph hn, hedge_eq]
    have hstep_walk : ∀ {u v : T.verts},
        T.coe.toSimpleGraphInclusive.Walk u v → u ≠ v →
          ∃ w : T.verts, T.coe.toSimpleGraphInclusive.Adj u w := by
      intro u v wlk hne
      cases wlk with
      | nil => exact False.elim (hne rfl)
      | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    ext x y
    · refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [edgeGraph_of_one_le hn1] at hx
        obtain ⟨_, ⟨i, _, rfl⟩, rfl | rfl⟩ := hx
        · exact T.head_vert ((hadj_eq _ _).mp (by
            rw [edgeGraph_of_one_le hn1, subgraphOfEdges_adj_iff hnp]
            exact ⟨windowPred hn1 S i, ⟨i, ‹_›, rfl⟩, rfl, rfl⟩))
        · exact T.tail_vert ((hadj_eq _ _).mp (by
            rw [edgeGraph_of_one_le hn1, subgraphOfEdges_adj_iff hnp]
            exact ⟨windowPred hn1 S i, ⟨i, ‹_›, rfl⟩, rfl, rfl⟩))
      · have hact : ∃ w, T.Adj x w ∨ T.Adj w x := by
          by_cases hxv : (⟨x, hx⟩ : T.verts) = v₀
          · have hr0 : 0 < p.length := by rw [hp_len]; omega
            obtain ⟨h01, _⟩ := path_arrows_getElem p 0 hr0
            have h0v : p.vertices[0]'(by rw [path_vertices_length p]; omega) = v₀.1 :=
              path_vertices_zero p
            let arr0 := arrs[0]'(harrs_len.symm ▸ (hp_len ▸ hr0))
            refine ⟨arr0.2.1, .inl ?_⟩
            have hadj0 : T.Adj arr0.1 arr0.2.1 := arr0.2.2.down
            have hsrc0 : arr0.1 = x := (h01.trans h0v).trans (congrArg Subtype.val hxv.symm)
            rwa [← hsrc0]
          · obtain ⟨walk⟩ := heul.2.preconnected ⟨x, hx⟩ v₀
            obtain ⟨w, hadj_w⟩ := hstep_walk walk hxv
            rcases hadj_w.2 with h1 | h2
            · exact ⟨w.1, .inl h1⟩
            · exact ⟨w.1, .inr h2⟩
        obtain ⟨w, hw | hw⟩ := hact
        · have hw' := (hadj_eq x w).mpr hw
          exact (edgeGraph k n m S).head_vert hw'
        · have hw' := (hadj_eq w x).mpr hw
          exact (edgeGraph k n m S).tail_vert hw'
    · exact hadj_eq x y
  exact ⟨S, hwin, hsub_eq⟩

/-- For every antinegative Eulerian subgraph `T` of `B_k(n - 1)` (`2 ≤ n`) with `m ≥ 1` edges,
there exists a `k`-ary Negative Avoiding Sequence `S` of span `n` and period `m` whose edge-graph
`E_n(S)` equals `T`. -/
theorem exists_isNAS_of_eulerianSubgraph {k n m : ℕ} [Fintype (ZMod k)] (hn : 2 ≤ n) (hm : 1 ≤ m)
    {T : (deBruijnDigraphZMod k (n - 1)).Subgraph} (hant : IsAntinegative T)
    (heul : IsEulerianSubgraph T) (hcard : edgeCount T = m) :
    ∃ S : ℕ → ZMod k, IsNAS k n m S ∧ edgeGraph k n m S = T := by
  obtain ⟨S, hwin, hsub⟩ := exists_isWindowSeq_of_eulerianSubgraph hn hm heul hcard
  exact ⟨S, (isNAS_iff_isAntinegative_edgeGraph hn hwin).mpr (hsub ▸ hant), hsub⟩

end EdgeGraphAndCorrespondence

end Papers.arxiv_2603_25286
