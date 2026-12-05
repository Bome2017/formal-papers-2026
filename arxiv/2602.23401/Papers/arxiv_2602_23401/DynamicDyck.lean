module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckConn

import Mathlib.Tactic.Ring

/-!
# Fully Dynamic All-Pairs Bidirected `Dyck_k` Reachability Index (Theorem 4.2)

This module proves Theorem 4.2 (`thm:dyn-dyck`, `main.tex:550-571`) of Alpay & Sarioglu
(`arXiv:2602.23401`, citing Li–Satya–Zhang 2022) unconditionally under standard
Lean axioms by combining:

1. The algebraic equivalence `cfrQuery_dyck_iff_mergeClosure`, the bipartite port-graph reduction
   `mergeClosure_iff_portMerge`, and the static `O((k + 1) · n · α(n))` `UnionFind` merge-closure
   extractor `mergeClosureFromComp_spec` (`DynamicDyckStatic.lean`); and
2. The de-amortized unbounded fully dynamic undirected connectivity engine `DynConn`
   (`DynamicDyckConn.lean`) on `N = (k + 1) · n` vertices.

## Main definitions

- `DyckUpdate n k`, `applyDyckUpdate`, `applyDyckUpdates`, `hasOpenOfEdgeList`: single-edge
  insertion/deletion updates on bidirected `Dyck_k` open-parenthesis edge sets.
- `DynamicDyckIndex n k`, `DynamicDyckIndex.init`, `DynamicDyckIndex.update`,
  `DynamicDyckIndex.query`, `DynamicDyckIndex.runUpdates`: the fully dynamic bidirected `Dyck_k`
  reachability index with explicit step accounting.
- `dynDyckUpdateCap`, `dynDyckConst`: explicit worst-case per-update step cap
  `O_k(n · α(n))` (`≤ dynDyckConst k * (n * α(n))`).

## Main results

- `DynamicDyckIndex.init_spec`: `O(m₀ + (k + 1) · n · α(n))` preprocessing
  (`≤ 37 * m₀ + (k + 1) * n * (5 * α(n) + 25) + 1`, and `≤ 38 * m₀ + 1` whenever
  `(k + 1) * n * (5 * α(n) + 25) ≤ m₀`).
- `DynamicDyckIndex.update_spec`: `O_k(n · α(n))` worst-case single-edge update for arbitrarily
  long update sequences (`≤ dynDyckUpdateCap n k ≤ dynDyckConst k * (n * α(n))`).
- `DynamicDyckIndex.query_spec` & `DynamicDyckIndex.query_iff_cfrQuery`: `O(1)` (`1`-step) exact
  all-pairs bidirected `Dyck_k` reachability query.
- `dynamicBidirectedDyck_theorem`: packaged Theorem 4.2 over arbitrary update sequences.
-/

namespace Papers.arxiv_2602_23401

open Cslib.DataStructure.DisjointSet

public section

/-! ### Dynamic bidirected `Dyck_k` updates and bipartite adjacency correspondence -/

/-- Single-edge dynamic update on a bidirected `Dyck_k` graph over `Fin n`: inserts or deletes
the matched bidirected pair `(u -L_i-> v, v -M_i-> u)`. -/
inductive DyckUpdate (n k : ℕ) where
  /-- Insert open edge `u -L_i-> v` (and its matched close edge `v -M_i-> u`). -/
  | insertOpen (u v : Fin n) (i : Fin k)
  /-- Delete open edge `u -L_i-> v` (and its matched close edge `v -M_i-> u`). -/
  | deleteOpen (u v : Fin n) (i : Fin k)
  deriving DecidableEq

/-- Update an open-parenthesis adjacency predicate by one `DyckUpdate`. -/
@[expose] def applyDyckUpdate {n k : ℕ} (hasOpen : Fin n → Fin n → Fin k → Bool) :
    DyckUpdate n k → (Fin n → Fin n → Fin k → Bool)
  | .insertOpen u v i => fun x y j ↦ if x = u ∧ y = v ∧ j = i then true else hasOpen x y j
  | .deleteOpen u v i => fun x y j ↦ if x = u ∧ y = v ∧ j = i then false else hasOpen x y j

/-- Sequentially apply a list of `DyckUpdate` operations to an open-parenthesis table. -/
@[expose] def applyDyckUpdates {n k : ℕ} (hasOpen : Fin n → Fin n → Fin k → Bool)
    (ops : List (DyckUpdate n k)) : Fin n → Fin n → Fin k → Bool :=
  ops.foldl applyDyckUpdate hasOpen

/-- Initial open-parenthesis boolean table constructed from an edge list `E₀`. -/
@[expose] def hasOpenOfEdgeList {n k : ℕ} (E₀ : List (OpenEdge n k)) :
    Fin n → Fin n → Fin k → Bool :=
  E₀.foldl
    (fun f e x y j ↦ if x = e.1 ∧ y = e.2.1 ∧ j = e.2.2 then true else f x y j)
    (fun _ _ _ ↦ false)

/-- Translate a `DyckUpdate` into the corresponding undirected edge update on `B_G`. -/
@[expose] def dyckUpdateToConnOp {n k : ℕ} : DyckUpdate n k → ConnOp (bipartiteSize n k)
  | .insertOpen u v i => .insert (leftVertex u) (rightPort v i)
  | .deleteOpen u v i => .delete (leftVertex u) (rightPort v i)

/-- Invariant asserting that the canonical adjacency matrix `adj` on `Fin (bipartiteSize n k)`
contains exactly the bipartite port-graph edges corresponding to `hasOpen`. -/
def BipartiteAdjMatches {n k : ℕ} (hasOpen : Fin n → Fin n → Fin k → Bool)
    (adj : Fin (bipartiteSize n k) → Fin (bipartiteSize n k) → Bool) : Prop :=
  ∀ x y : Fin (bipartiteSize n k),
    (x.1 ≤ y.1 ∧ adj x y = true) ↔
      ∃ u v i, hasOpen u v i = true ∧ x = leftVertex u ∧ y = rightPort v i

/-- Membership characterization of `hasOpenOfEdgeList`. -/
theorem hasOpenOfEdgeList_eq_true_iff {n k : ℕ} (E₀ : List (OpenEdge n k))
    (u v : Fin n) (i : Fin k) :
    hasOpenOfEdgeList E₀ u v i = true ↔ (u, v, i) ∈ E₀ := by
  suffices h : ∀ (l : List (OpenEdge n k)) (f : Fin n → Fin n → Fin k → Bool),
      (l.foldl (fun g e x y j ↦
        if x = e.1 ∧ y = e.2.1 ∧ j = e.2.2 then true else g x y j) f) u v i = true ↔
        f u v i = true ∨ (u, v, i) ∈ l by
    simpa [hasOpenOfEdgeList] using h E₀ (fun _ _ _ ↦ false)
  intro l
  induction l with
  | nil => intro f; simp
  | cons hd tl ih =>
    intro f
    rw [List.foldl_cons, ih]
    by_cases heq : u = hd.1 ∧ v = hd.2.1 ∧ i = hd.2.2
    · have ht :
          (if u = hd.1 ∧ v = hd.2.1 ∧ i = hd.2.2 then true else f u v i) = true := by
        simp [heq]
      rw [ht]
      simp only [true_or, true_iff]
      exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))))
    · simp only [heq, ↓reduceIte]
      constructor
      · rintro (hf | htl)
        · exact Or.inl hf
        · exact Or.inr (List.mem_cons_of_mem _ htl)
      · rintro (hf | hmem)
        · exact Or.inl hf
        · rcases List.mem_cons.mp hmem with hhd | htl
          · exact absurd ⟨congrArg Prod.fst hhd,
              congrArg (fun p ↦ p.2.1) hhd, congrArg (fun p ↦ p.2.2) hhd⟩ heq
          · exact Or.inr htl

private theorem canonEdge_leftVertex_rightPort {n k : ℕ} (u v : Fin n) (i : Fin k) :
    canonEdge (leftVertex (n := n) (k := k) u) (rightPort v i) =
      (leftVertex u, rightPort v i) :=
  canonEdge_of_le (Nat.le_of_lt (leftVertex_val_lt_rightPort_val u v i))

private theorem bipartiteAdjMatches_init {n k : ℕ} (E₀ : List (OpenEdge n k)) :
    BipartiteAdjMatches (hasOpenOfEdgeList E₀) (adjOfEdgeList (E₀.map bipartiteEndpts)) := by
  intro x y
  constructor
  · rintro ⟨_, hadj⟩
    obtain ⟨e', he', hc⟩ := (adjOfEdgeList_eq_true_iff _ x y).mp hadj
    obtain ⟨⟨u, v, i⟩, hmem, rfl⟩ := List.mem_map.mp he'
    rw [bipartiteEndpts_fst, bipartiteEndpts_snd, canonEdge_leftVertex_rightPort] at hc
    exact ⟨u, v, i, (hasOpenOfEdgeList_eq_true_iff E₀ u v i).mpr hmem,
      (congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩
  · rintro ⟨u, v, i, hopen, rfl, rfl⟩
    refine ⟨Nat.le_of_lt (leftVertex_val_lt_rightPort_val u v i), ?_⟩
    rw [adjOfEdgeList_eq_true_iff]
    refine ⟨bipartiteEndpts (u, v, i),
      List.mem_map.mpr ⟨(u, v, i), (hasOpenOfEdgeList_eq_true_iff E₀ u v i).mp hopen, rfl⟩,
      by rw [bipartiteEndpts_fst, bipartiteEndpts_snd, canonEdge_leftVertex_rightPort]⟩

private theorem bipartiteAdjMatches_update {n k : ℕ}
    {hasOpen : Fin n → Fin n → Fin k → Bool}
    {adj : Fin (bipartiteSize n k) → Fin (bipartiteSize n k) → Bool}
    (hmatch : BipartiteAdjMatches hasOpen adj) (op : DyckUpdate n k) :
    BipartiteAdjMatches (applyDyckUpdate hasOpen op) (applyConnOp adj (dyckUpdateToConnOp op)) := by
  cases op with
  | insertOpen u v i =>
    intro x y
    unfold dyckUpdateToConnOp applyDyckUpdate
    dsimp only
    rw [applyConnOp_insert, canonEdge_leftVertex_rightPort]
    by_cases hxy : x = leftVertex u ∧ y = rightPort v i
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Nat.le_of_lt (leftVertex_val_lt_rightPort_val u v i),
        true_iff]
      exact ⟨u, v, i, by simp, rfl, rfl⟩
    · simp only [hxy, ↓reduceIte]
      rw [hmatch x y]
      constructor
      · rintro ⟨u', v', i', hopen, rfl, rfl⟩
        refine ⟨u', v', i', ?_, rfl, rfl⟩
        have hne : ¬ (u' = u ∧ v' = v ∧ i' = i) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hxy ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte]; exact hopen
      · rintro ⟨u', v', i', hopen, rfl, rfl⟩
        have hne : ¬ (u' = u ∧ v' = v ∧ i' = i) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hxy ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte] at hopen
        exact ⟨u', v', i', hopen, rfl, rfl⟩
  | deleteOpen u v i =>
    intro x y
    unfold dyckUpdateToConnOp applyDyckUpdate
    dsimp only
    rw [applyConnOp_delete, canonEdge_leftVertex_rightPort]
    by_cases hxy : x = leftVertex u ∧ y = rightPort v i
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Bool.false_eq_true, and_false, false_iff, not_exists]
      rintro u' v' i' ⟨hopen, hu, hv⟩
      obtain rfl := leftVertex_injective hu
      obtain ⟨rfl, rfl⟩ := rightPort_injective hv
      simp at hopen
    · simp only [hxy, ↓reduceIte]
      rw [hmatch x y]
      constructor
      · rintro ⟨u', v', i', hopen, rfl, rfl⟩
        refine ⟨u', v', i', ?_, rfl, rfl⟩
        have hne : ¬ (u' = u ∧ v' = v ∧ i' = i) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hxy ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte]; exact hopen
      · rintro ⟨u', v', i', hopen, rfl, rfl⟩
        have hne : ¬ (u' = u ∧ v' = v ∧ i' = i) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hxy ⟨rfl, rfl⟩
        simp only [hne, ↓reduceIte] at hopen
        exact ⟨u', v', i', hopen, rfl, rfl⟩

/-- `Cslib.DataStructure.DisjointSet.Partition` induced by a component-representative function
`comp : Fin N → Fin N`. -/
private def partitionOfComp {N : ℕ} (comp : Fin N → Fin N) : Partition N where
  rel x y := decide (comp x = comp y)
  refl _ := decide_eq_true rfl
  symm h := decide_eq_true (of_decide_eq_true h).symm
  trans h₁ h₂ := decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂))

private theorem compRepresents_partitionOfComp {N : ℕ} (comp : Fin N → Fin N) :
    CompRepresents (partitionOfComp comp) comp :=
  (compRepresents_iff _ _).mpr fun x y ↦ by
    dsimp only [partitionOfComp]
    exact decide_eq_true_iff

private theorem eqvGen_iff_of_rel_iff {α : Type*} {r s : α → α → Prop}
    (h : ∀ a b, r a b ↔ s a b) (x y : α) :
    Relation.EqvGen r x y ↔ Relation.EqvGen s x y := by
  constructor
  · intro hr
    induction hr with
    | rel a b hab => exact .rel a b ((h a b).mp hab)
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro hs
    induction hs with
    | rel a b hab => exact .rel a b ((h a b).mpr hab)
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem isBipartitePartition_of_dynConn {n k : ℕ}
    {hasOpen : Fin n → Fin n → Fin k → Bool}
    {dc : DynConn (bipartiteSize n k)}
    (hdc : dc.Valid) (hmatch : BipartiteAdjMatches hasOpen dc.adj) :
    IsBipartitePartition (fun u v i ↦ hasOpen u v i = true) (partitionOfComp dc.comp) := by
  rw [isBipartitePartition_iff]
  intro x y
  dsimp only [partitionOfComp]
  rw [decide_eq_true_eq, (dc.query_spec hdc x y).1, adjConn_iff]
  exact eqvGen_iff_of_rel_iff hmatch x y

/-! ### Fully dynamic bidirected `Dyck_k` reachability index -/

/-- Fully dynamic all-pairs bidirected `Dyck_k` reachability index on `Fin n`. -/
structure DynamicDyckIndex (n k : ℕ) where
  /-- Current open-parenthesis adjacency predicate `u -L_i-> v`. -/
  hasOpen : Fin n → Fin n → Fin k → Bool
  /-- De-amortized fully dynamic connectivity engine on the bipartite port graph `B_G`. -/
  conn : DynConn (bipartiteSize n k)
  /-- Cached `O(1)` vertex-level `Dyck_k` reachability component table. -/
  comp : Fin n → Fin n

/-- Well-formedness invariant of `DynamicDyckIndex n k`. -/
def DynamicDyckIndex.Valid {n k : ℕ} (idx : DynamicDyckIndex n k) : Prop :=
  idx.conn.Valid ∧
  BipartiteAdjMatches idx.hasOpen idx.conn.adj ∧
  ∀ u v : Fin n, idx.comp u = idx.comp v ↔
    MergeClosure (fun x y i ↦ idx.hasOpen x y i = true) u v

/-- Exact `O(1)` (`1`-step) all-pairs bidirected `Dyck_k` reachability query. -/
def DynamicDyckIndex.query {n k : ℕ} (idx : DynamicDyckIndex n k) (u v : Fin n) : Bool :=
  decide (idx.comp u = idx.comp v)

/-- Initialize `DynamicDyckIndex n k` from a `Nodup` list of initial open-parenthesis edges `E₀`.
Returns `(index, steps)`. -/
def DynamicDyckIndex.init {n k : ℕ} (E₀ : List (OpenEdge n k)) : DynamicDyckIndex n k × ℕ :=
  let bipEdges := E₀.map bipartiteEndpts
  let pconn := DynConn.init bipEdges
  let pmc := mergeClosureFromComp (n := n) (k := k) pconn.1.comp
  ({ hasOpen := hasOpenOfEdgeList E₀, conn := pconn.1, comp := pmc.1 },
    E₀.length + pconn.2 + pmc.2)

/-- Execute one single-edge insertion or deletion on `DynamicDyckIndex n k`.
Returns `(updatedIndex, steps)`. -/
def DynamicDyckIndex.update {n k : ℕ} (idx : DynamicDyckIndex n k) (op : DyckUpdate n k) :
    DynamicDyckIndex n k × ℕ :=
  let pconn := idx.conn.update (dyckUpdateToConnOp op)
  let pmc := mergeClosureFromComp (n := n) (k := k) pconn.1.comp
  ({ hasOpen := applyDyckUpdate idx.hasOpen op, conn := pconn.1, comp := pmc.1 },
    pconn.2 + pmc.2)

/-- Execute a finite sequence of updates, returning the final index and the list of per-update
worst-case step counts. -/
def DynamicDyckIndex.runUpdates {n k : ℕ} (idx : DynamicDyckIndex n k) :
    List (DyckUpdate n k) → DynamicDyckIndex n k × List ℕ
  | [] => (idx, [])
  | op :: rest =>
    let p := idx.update op
    let r := p.1.runUpdates rest
    (r.1, p.2 :: r.2)

/-- Explicit worst-case per-update step cap of `DynamicDyckIndex.update`. -/
@[expose] def dynDyckUpdateCap (n k : ℕ) : ℕ :=
  2101 * (k + 1) * n *
    (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55)

/-- Explicit `k`-dependent constant factor in the `O_k(n · α(n))` worst-case update bound. -/
@[expose] def dynDyckConst (k : ℕ) : ℕ :=
  2101 * (k + 1) * (5 * Nat.inverseAckermann (6 * (k + 1)) + 60)

/-- The explicit per-update cap `dynDyckUpdateCap n k` is bounded by
`dynDyckConst k * (n * α(n))` for all `n, k : ℕ`. -/
theorem dynDyckUpdateCap_le_const_mul (n k : ℕ) :
    dynDyckUpdateCap n k ≤ dynDyckConst k * (n * Nat.inverseAckermann n) := by
  unfold dynDyckUpdateCap dynDyckConst
  have h1 : 1 ≤ Nat.inverseAckermann n := Nat.one_le_inverseAckermann n
  have hinner : 5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55 ≤
      (5 * Nat.inverseAckermann (6 * (k + 1)) + 60) * Nat.inverseAckermann n := by
    have h55 : 5 * Nat.inverseAckermann (6 * (k + 1)) + 55 ≤
        (5 * Nat.inverseAckermann (6 * (k + 1)) + 55) * Nat.inverseAckermann n :=
      Nat.le_mul_of_pos_right _ h1
    have hsplit : (5 * Nat.inverseAckermann (6 * (k + 1)) + 60) * Nat.inverseAckermann n =
        5 * Nat.inverseAckermann n +
          (5 * Nat.inverseAckermann (6 * (k + 1)) + 55) * Nat.inverseAckermann n := by ring
    omega
  calc 2101 * (k + 1) * n *
        (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55)
      ≤ 2101 * (k + 1) * n *
        ((5 * Nat.inverseAckermann (6 * (k + 1)) + 60) * Nat.inverseAckermann n) :=
          Nat.mul_le_mul_left _ hinner
    _ = 2101 * (k + 1) * (5 * Nat.inverseAckermann (6 * (k + 1)) + 60) *
        (n * Nat.inverseAckermann n) := by ring

/-! ### Correctness and complexity specifications -/

/-- **Exact `O(1)` (`1`-step) query specification**: for any valid `DynamicDyckIndex`,
`idx.query u v = true` iff `u` and `v` are in the same `MergeClosure` class. -/
theorem DynamicDyckIndex.query_spec {n k : ℕ} {idx : DynamicDyckIndex n k}
    (hv : idx.Valid) (u v : Fin n) :
    idx.query u v = true ↔ MergeClosure (fun x y i ↦ idx.hasOpen x y i = true) u v := by
  unfold DynamicDyckIndex.query
  rw [decide_eq_true_eq]
  exact hv.2.2 u v

/-- **Exact graph-level `Dyck_k` CFR query specification**: if `G` is a bidirected `Dyck_k` graph
whose open-parenthesis edges agree with `idx.hasOpen`, then `idx.query u v = true` iff
`cfrQuery G (dyckGrammar k) u v`. -/
theorem DynamicDyckIndex.query_iff_cfrQuery {n k : ℕ} {idx : DynamicDyckIndex n k}
    (hv : idx.Valid) {G : LabeledDigraph (Fin n) (DyckSymbol k)}
    (hbi : IsBidirectedDyck G)
    (hmatch : ∀ u v i, G.edgeLabel u v = some (openParen i) ↔ idx.hasOpen u v i = true)
    (u v : Fin n) :
    idx.query u v = true ↔ cfrQuery G (dyckGrammar k) u v := by
  rw [idx.query_spec hv u v, cfrQuery_dyck_iff_mergeClosure hbi u v]
  have hfun : (fun x y i ↦ G.edgeLabel x y = some (openParen i)) =
      (fun x y i ↦ idx.hasOpen x y i = true) :=
    funext fun x ↦ funext fun y ↦ funext fun i ↦ propext (hmatch x y i)
  rw [hfun]

/-- **Preprocessing specification (`O(m₀ + (k + 1) · n · α(n))` steps)**: for any `n ≥ 1` and
`Nodup` initial open-edge list `E₀`, `DynamicDyckIndex.init E₀` produces a valid index tracking
`hasOpenOfEdgeList E₀` in strictly `≤ 37 * E₀.length + (k + 1) * n * (5 * α(n) + 25) + 1`
steps. -/
theorem DynamicDyckIndex.init_spec {n k : ℕ} (hn : 0 < n) {E₀ : List (OpenEdge n k)}
    (hnd : E₀.Nodup) :
    let res := DynamicDyckIndex.init E₀
    res.1.hasOpen = hasOpenOfEdgeList E₀ ∧
    res.1.Valid ∧
    res.2 ≤ 37 * E₀.length + (k + 1) * n * (5 * Nat.inverseAckermann n + 25) + 1 := by
  have hN : 0 < bipartiteSize n k := Nat.mul_pos (Nat.succ_pos k) hn
  have hndB : (E₀.map bipartiteEndpts).Nodup := hnd.map bipartiteEndpts_injective
  have hcanB : ∀ e ∈ E₀.map bipartiteEndpts, e.1.1 ≤ e.2.1 := by
    intro e he
    obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
    exact Nat.le_of_lt (leftVertex_val_lt_rightPort_val e₀.1 e₀.2.1 e₀.2.2)
  obtain ⟨hadj, hconnV, hconnSteps⟩ := DynConn.init_spec hN hndB hcanB
  have hmatch : BipartiteAdjMatches (hasOpenOfEdgeList E₀)
      (DynConn.init (E₀.map bipartiteEndpts)).1.adj := by
    rw [hadj]
    exact bipartiteAdjMatches_init E₀
  have hbipP := isBipartitePartition_of_dynConn hconnV hmatch
  have hrep := compRepresents_partitionOfComp (DynConn.init (E₀.map bipartiteEndpts)).1.comp
  obtain ⟨hpm, hmcSteps⟩ := mergeClosureFromComp_spec hrep
  unfold DynamicDyckIndex.init
  dsimp only
  refine ⟨rfl, ⟨hconnV, hmatch, fun u v ↦ ?_⟩, ?_⟩
  · rw [hpm u v, mergeClosure_iff_portMerge hbipP u v]
  · have hconnSteps' : (DynConn.init (E₀.map bipartiteEndpts)).2 ≤
        19 * ((k + 1) * n) + 36 * E₀.length + 1 := by
      have h1 : (E₀.map bipartiteEndpts).length = E₀.length := List.length_map bipartiteEndpts
      have h2 : bipartiteSize n k = (k + 1) * n := rfl
      exact hconnSteps.trans (by rw [h1, h2])
    have hring : (k + 1) * n * (5 * Nat.inverseAckermann n + 25) =
        19 * ((k + 1) * n) + (k + 1) * n * (5 * Nat.inverseAckermann n + 6) := by ring
    calc E₀.length + (DynConn.init (E₀.map bipartiteEndpts)).2 +
          (mergeClosureFromComp (n := n) (k := k)
            (DynConn.init (E₀.map bipartiteEndpts)).1.comp).2
        ≤ E₀.length + (19 * ((k + 1) * n) + 36 * E₀.length + 1) +
            (k + 1) * n * (5 * Nat.inverseAckermann n + 6) :=
          Nat.add_le_add (Nat.add_le_add_left hconnSteps' _) hmcSteps
      _ = 37 * E₀.length + (k + 1) * n * (5 * Nat.inverseAckermann n + 25) + 1 := by omega

/-- **Unbounded worst-case update specification (`O_k(n · α(n))` steps)**: for any `n ≥ 1`, any
valid `DynamicDyckIndex n k`, and any single-edge insertion or deletion `op`, `idx.update op`
maintains `Valid` with updated open-edge table `applyDyckUpdate idx.hasOpen op` in worst-case
`≤ dynDyckUpdateCap n k` (hence `≤ dynDyckConst k * (n * α(n))`) steps. -/
theorem DynamicDyckIndex.update_spec {n k : ℕ} (hn : 0 < n) {idx : DynamicDyckIndex n k}
    (hv : idx.Valid) (op : DyckUpdate n k) :
    let res := idx.update op
    res.1.hasOpen = applyDyckUpdate idx.hasOpen op ∧
    res.1.Valid ∧
    res.2 ≤ dynDyckUpdateCap n k := by
  have hN : 0 < bipartiteSize n k := Nat.mul_pos (Nat.succ_pos k) hn
  obtain ⟨hconnV, hmatch, _⟩ := hv
  obtain ⟨hadj', hconnV', hconnSteps⟩ := idx.conn.update_spec hN hconnV (dyckUpdateToConnOp op)
  have hmatch' : BipartiteAdjMatches (applyDyckUpdate idx.hasOpen op)
      (idx.conn.update (dyckUpdateToConnOp op)).1.adj := by
    rw [hadj']
    exact bipartiteAdjMatches_update hmatch op
  have hbipP := isBipartitePartition_of_dynConn hconnV' hmatch'
  have hrep := compRepresents_partitionOfComp (idx.conn.update (dyckUpdateToConnOp op)).1.comp
  obtain ⟨hpm, hmcSteps⟩ := mergeClosureFromComp_spec hrep
  unfold DynamicDyckIndex.update
  dsimp only
  refine ⟨rfl, ⟨hconnV', hmatch', fun u v ↦ ?_⟩, ?_⟩
  · rw [hpm u v, mergeClosure_iff_portMerge hbipP u v]
  · have hconnSteps' : (idx.conn.update (dyckUpdateToConnOp op)).2 ≤
        2100 * ((k + 1) * n) * (5 * Nat.inverseAckermann (6 * ((k + 1) * n)) + 50) := hconnSteps
    have hmul6 : 6 * ((k + 1) * n) = (6 * (k + 1)) * n := by ring
    have hα : Nat.inverseAckermann (6 * ((k + 1) * n)) ≤
        Nat.inverseAckermann n + Nat.inverseAckermann (6 * (k + 1)) + 1 := by
      rw [hmul6]
      have hle := inverseAckermann_mul_le (6 * (k + 1)) n
      have hmax : max (Nat.inverseAckermann (6 * (k + 1))) (Nat.inverseAckermann n) ≤
          Nat.inverseAckermann n + Nat.inverseAckermann (6 * (k + 1)) :=
        max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      omega
    have h1 : 2100 * ((k + 1) * n) * (5 * Nat.inverseAckermann (6 * ((k + 1) * n)) + 50) ≤
        2100 * (k + 1) * n *
          (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) := by
      have heq : 2100 * ((k + 1) * n) = 2100 * (k + 1) * n := by ring
      rw [heq]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : (k + 1) * n * (5 * Nat.inverseAckermann n + 6) ≤
        (k + 1) * n *
          (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsum : dynDyckUpdateCap n k =
        2100 * (k + 1) * n *
          (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) +
        (k + 1) * n *
          (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) := by
      unfold dynDyckUpdateCap; ring
    calc (idx.conn.update (dyckUpdateToConnOp op)).2 +
          (mergeClosureFromComp (n := n) (k := k)
            (idx.conn.update (dyckUpdateToConnOp op)).1.comp).2
        ≤ 2100 * ((k + 1) * n) * (5 * Nat.inverseAckermann (6 * ((k + 1) * n)) + 50) +
            (k + 1) * n * (5 * Nat.inverseAckermann n + 6) :=
          Nat.add_le_add hconnSteps' hmcSteps
      _ ≤ 2100 * (k + 1) * n *
            (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) +
          (k + 1) * n *
            (5 * Nat.inverseAckermann n + 5 * Nat.inverseAckermann (6 * (k + 1)) + 55) :=
          Nat.add_le_add h1 h2
      _ = dynDyckUpdateCap n k := hsum.symm

/-- Multi-step specification of `DynamicDyckIndex.runUpdates` over an arbitrary finite update
sequence `ops`: preserves `Valid`, tracks `applyDyckUpdates`, and bounds **every** update step by
`dynDyckUpdateCap n k` (hence `dynDyckConst k * (n * α(n))`). -/
theorem DynamicDyckIndex.runUpdates_spec {n k : ℕ} (hn : 0 < n) :
    ∀ (ops : List (DyckUpdate n k)) (idx : DynamicDyckIndex n k),
      idx.Valid →
      let res := idx.runUpdates ops
      res.1.hasOpen = applyDyckUpdates idx.hasOpen ops ∧
      res.1.Valid ∧
      res.2.length = ops.length ∧
      ∀ s ∈ res.2, s ≤ dynDyckUpdateCap n k
  | [], idx, hv => ⟨rfl, hv, rfl, fun _ h ↦ by cases h⟩
  | op :: rest, idx, hv => by
    unfold DynamicDyckIndex.runUpdates applyDyckUpdates
    dsimp only
    rw [List.foldl_cons]
    obtain ⟨hopen1, hv1, hst1⟩ := idx.update_spec hn hv op
    obtain ⟨hopen2, hv2, hlen2, hbound2⟩ :=
      DynamicDyckIndex.runUpdates_spec hn rest (idx.update op).1 hv1
    refine ⟨by rw [hopen2, hopen1]; rfl, hv2, by simp [hlen2], fun s hs ↦ ?_⟩
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact hst1
    · exact hbound2 s hmem

/-- **Theorem 4.2 (`thm:dyn-dyck`, `main.tex:559-565`)**: Unconditional fully dynamic all-pairs
bidirected `Dyck_k` reachability theorem.

For any `n ≥ 1`, any fixed number `k` of parenthesis types, any `Nodup` initial open-edge list
`E₀` (size `m₀ = E₀.length`), and any arbitrary finite sequence of insertions and deletions
`ops : List (DyckUpdate n k)`:
1. **Preprocessing**: `DynamicDyckIndex.init E₀` runs in
   `≤ 37 * m₀ + (k + 1) * n * (5 * α(n) + 25) + 1` steps (`O(m₀ + (k + 1) · n · α(n))`; in
   particular `≤ 38 * m₀ + 1 = O(m₀)` whenever `m₀ ≥ (k + 1) * n * (5 * α(n) + 25)`).
2. **Worst-case update**: every update in `ops` executes in at most
   `dynDyckConst k * (n * α(n))` steps (`O_k(n · α(n))` worst-case, unbounded sequence length).
3. **Exact `O(1)` (`1`-step) queries**: after processing `ops`, for every pair `(u, v)` and every
   bidirected `Dyck_k` graph `G` matching the updated open-edge table `applyDyckUpdates`,
   `finalIdx.query u v = true ↔ cfrQuery G (dyckGrammar k) u v`. -/
theorem dynamicBidirectedDyck_theorem {n k : ℕ} (hn : 0 < n)
    {E₀ : List (OpenEdge n k)} (hnd : E₀.Nodup) (ops : List (DyckUpdate n k)) :
    let initRes := DynamicDyckIndex.init E₀
    let runRes := initRes.1.runUpdates ops
    initRes.2 ≤ 37 * E₀.length + (k + 1) * n * (5 * Nat.inverseAckermann n + 25) + 1 ∧
    ((k + 1) * n * (5 * Nat.inverseAckermann n + 25) ≤ E₀.length →
      initRes.2 ≤ 38 * E₀.length + 1) ∧
    runRes.2.length = ops.length ∧
    (∀ s ∈ runRes.2, s ≤ dynDyckConst k * (n * Nat.inverseAckermann n)) ∧
    runRes.1.hasOpen = applyDyckUpdates (hasOpenOfEdgeList E₀) ops ∧
    (∀ u v : Fin n, runRes.1.query u v = true ↔
      MergeClosure (fun x y i ↦ applyDyckUpdates (hasOpenOfEdgeList E₀) ops x y i = true) u v) ∧
    (∀ (G : LabeledDigraph (Fin n) (DyckSymbol k)),
      IsBidirectedDyck G →
      (∀ u v i, G.edgeLabel u v = some (openParen i) ↔
        applyDyckUpdates (hasOpenOfEdgeList E₀) ops u v i = true) →
      ∀ u v : Fin n, runRes.1.query u v = true ↔ cfrQuery G (dyckGrammar k) u v) := by
  obtain ⟨hopen0, hv0, hinitSteps⟩ := DynamicDyckIndex.init_spec hn hnd
  obtain ⟨hopenF, hvF, hlen, hupdBounds⟩ :=
    DynamicDyckIndex.runUpdates_spec hn ops (DynamicDyckIndex.init E₀).1 hv0
  dsimp only
  have hopen_eq : ((DynamicDyckIndex.init E₀).1.runUpdates ops).1.hasOpen =
      applyDyckUpdates (hasOpenOfEdgeList E₀) ops := by
    rw [hopenF, hopen0]
  refine ⟨hinitSteps, fun hdense ↦ by omega, hlen,
    fun s hs ↦ le_trans (hupdBounds s hs) (dynDyckUpdateCap_le_const_mul n k),
    hopen_eq, fun u v ↦ ?_, fun G hbi hG u v ↦ ?_⟩
  · rw [((DynamicDyckIndex.init E₀).1.runUpdates ops).1.query_spec hvF u v, hopen_eq]
  · exact ((DynamicDyckIndex.init E₀).1.runUpdates ops).1.query_iff_cfrQuery hvF hbi
      (fun x y i ↦ by rw [hopen_eq]; exact hG x y i) u v

end

end Papers.arxiv_2602_23401
