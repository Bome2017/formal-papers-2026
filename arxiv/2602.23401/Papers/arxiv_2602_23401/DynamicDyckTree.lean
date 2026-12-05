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

public import Papers.arxiv_2602_23401.DynamicDyckStatic
public import CslibFrontier.DataStructure.DisjointSet.Spec

import CslibFrontier.DataStructure.DisjointSet.Tarjan
import CslibFrontier.DataStructure.DisjointSet.UnionFind
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Linear-Time BFS Spanning Forest, Union-Find Compressor, and Budgeted Task Stepper

This module provides the foundational undirected graph-connectivity engines used in our
unconditional formalization of Theorem 4.2 (`thm:dyn-dyck`, `main.tex:550-571`):

- **`bfsSpanningForest` / `bfsSpanningForestAdj`**: exact linear-time (`O(M + |E|)`) undirected
  BFS spanning forest with parent pointers, component roots, and post-order vertex traversal
  (`children` strictly before `parent`), used both to build leaf forests of the block-pair tree
  without an `α`-factor on `m₀` and to build the degree-3 spanning forest `F₀*`.
- **`ufSpanningForest` / `ufCompFromEdges`**: `Cslib.DataStructure.DisjointSet.UnionFind`
  (`spanningForestEdges`, `tarjan_run_correct`) spanning-forest compressor and component-table
  extractor on `Fin M` in `O(|E| · α(M) + M)` steps.
- **`runBudgetedStage` / `runBudgetedStages_spec`**: generic live-cost budgeted task stepper
  proving that any deterministic task sequence with per-task cost `≤ W` and total cost `≤ K · W`
  completes in `≤ K + 1` stages of cost `≤ 2 · W` each.
-/

namespace Papers.arxiv_2602_23401

open Cslib.DataStructure Cslib.DataStructure.DisjointSet

public section

/-! ### Canonical undirected edges and dynamic connectivity operations -/

/-- Canonical orientation of an undirected edge on `Fin N` with first endpoint `≤` second. -/
@[expose] def canonEdge {N : ℕ} (u v : Fin N) : Fin N × Fin N :=
  if u.1 ≤ v.1 then (u, v) else (v, u)

theorem canonEdge_le {N : ℕ} (u v : Fin N) : (canonEdge u v).1.1 ≤ (canonEdge u v).2.1 := by
  unfold canonEdge
  split_ifs with h
  · exact h
  · dsimp only; omega

theorem canonEdge_symm {N : ℕ} (u v : Fin N) : canonEdge u v = canonEdge v u := by
  unfold canonEdge
  split_ifs with h1 h2
  · have : u = v := Fin.ext (by omega)
    subst this; rfl
  · rfl
  · rfl
  · omega

theorem canonEdge_of_le {N : ℕ} {u v : Fin N} (h : u.1 ≤ v.1) : canonEdge u v = (u, v) := by
  unfold canonEdge
  simp only [h, ↓reduceIte]

/-- Single-edge dynamic connectivity update on `Fin N`. -/
inductive ConnOp (N : ℕ) where
  /-- Insert undirected edge `{u, v}`. -/
  | insert (u v : Fin N)
  /-- Delete undirected edge `{u, v}`. -/
  | delete (u v : Fin N)
  deriving DecidableEq

/-- Canonical upper-triangular adjacency predicate updated by a `ConnOp`. -/
@[expose] def applyConnOp {N : ℕ} (adj : Fin N → Fin N → Bool) :
    ConnOp N → (Fin N → Fin N → Bool)
  | .insert u v =>
    let e := canonEdge u v
    fun x y ↦ if x = e.1 ∧ y = e.2 then true else adj x y
  | .delete u v =>
    let e := canonEdge u v
    fun x y ↦ if x = e.1 ∧ y = e.2 then false else adj x y

@[simp]
theorem applyConnOp_insert {N : ℕ} (adj : Fin N → Fin N → Bool) (u v x y : Fin N) :
    applyConnOp adj (.insert u v) x y =
      if x = (canonEdge u v).1 ∧ y = (canonEdge u v).2 then true else adj x y :=
  rfl

@[simp]
theorem applyConnOp_delete {N : ℕ} (adj : Fin N → Fin N → Bool) (u v x y : Fin N) :
    applyConnOp adj (.delete u v) x y =
      if x = (canonEdge u v).1 ∧ y = (canonEdge u v).2 then false else adj x y :=
  rfl

/-- Canonical adjacency table built from an initial edge list `es`. -/
@[expose] def adjOfEdgeList {N : ℕ} (es : List (Fin N × Fin N)) : Fin N → Fin N → Bool :=
  es.foldl (fun adj e ↦
    let c := canonEdge e.1 e.2
    fun x y ↦ if x = c.1 ∧ y = c.2 then true else adj x y) (fun _ _ ↦ false)

theorem adjOfEdgeList_eq_true_iff {N : ℕ} (es : List (Fin N × Fin N)) (x y : Fin N) :
    adjOfEdgeList es x y = true ↔ ∃ e ∈ es, canonEdge e.1 e.2 = (x, y) := by
  suffices h : ∀ (l : List (Fin N × Fin N)) (a : Fin N → Fin N → Bool),
      (l.foldl (fun adj e ↦ let c := canonEdge e.1 e.2
        fun p q ↦ if p = c.1 ∧ q = c.2 then true else adj p q) a) x y = true ↔
        a x y = true ∨ ∃ e ∈ l, canonEdge e.1 e.2 = (x, y) by
    simpa [adjOfEdgeList] using h es (fun _ _ ↦ false)
  intro l
  induction l with
  | nil => intro a; simp
  | cons hd tl ih =>
    intro a
    rw [List.foldl_cons, ih]
    by_cases hxy : x = (canonEdge hd.1 hd.2).1 ∧ y = (canonEdge hd.1 hd.2).2
    · have ht :
          (if x = (canonEdge hd.1 hd.2).1 ∧ y = (canonEdge hd.1 hd.2).2 then true else a x y) =
            true := by simp [hxy]
      rw [ht]
      simp only [true_or, true_iff]
      exact Or.inr ⟨hd, List.mem_cons_self, Prod.ext hxy.1.symm hxy.2.symm⟩
    · simp only [hxy, ↓reduceIte]
      constructor
      · rintro (ha | ⟨e, he, hc⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · rintro (ha | ⟨e, he, hc⟩)
        · exact Or.inl ha
        · rcases List.mem_cons.mp he with rfl | htl
          · exact absurd ⟨(congrArg Prod.fst hc).symm, (congrArg Prod.snd hc).symm⟩ hxy
          · exact Or.inr ⟨e, htl, hc⟩

/-- Undirected graph connectivity induced by a canonical adjacency predicate `adj`. -/
def AdjConn {N : ℕ} (adj : Fin N → Fin N → Bool) : Fin N → Fin N → Prop :=
  Relation.EqvGen fun u v ↦ u.1 ≤ v.1 ∧ adj u v = true

theorem adjConn_iff {N : ℕ} (adj : Fin N → Fin N → Bool) (x y : Fin N) :
    AdjConn adj x y ↔ Relation.EqvGen (fun u v ↦ u.1 ≤ v.1 ∧ adj u v = true) x y := by
  rfl

theorem adjConn_of_adjOfEdgeList {N : ℕ} (es : List (Fin N × Fin N)) (x y : Fin N) :
    AdjConn (adjOfEdgeList es) x y ↔ Relation.EqvGen (fun u v ↦ (u, v) ∈ es) x y := by
  unfold AdjConn
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      obtain ⟨e, he, hc⟩ := (adjOfEdgeList_eq_true_iff es u v).mp huv.2
      unfold canonEdge at hc
      split_ifs at hc
      · have h1 : e.1 = u := congrArg Prod.fst hc
        have h2 : e.2 = v := congrArg Prod.snd hc
        have : (u, v) = e := Prod.ext h1.symm h2.symm
        exact .rel u v (this ▸ he)
      · have h1 : e.2 = u := congrArg Prod.fst hc
        have h2 : e.1 = v := congrArg Prod.snd hc
        have : (v, u) = e := Prod.ext h2.symm h1.symm
        exact .symm v u (.rel v u (this ▸ he))
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv =>
      have hadj : adjOfEdgeList es (canonEdge u v).1 (canonEdge u v).2 = true :=
        (adjOfEdgeList_eq_true_iff es _ _).mpr ⟨(u, v), huv, rfl⟩
      have hle := canonEdge_le u v
      have hrel := Relation.EqvGen.rel (r := fun a b ↦ a.1 ≤ b.1 ∧ adjOfEdgeList es a b = true)
        (canonEdge u v).1 (canonEdge u v).2 ⟨hle, hadj⟩
      unfold canonEdge at hrel
      split_ifs at hrel
      · exact hrel
      · exact .symm _ _ hrel
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### Linear-time undirected BFS spanning forest with post-order -/

/-- Output of the linear-time undirected BFS spanning forest on `Fin M`. -/
structure BfsResult (M : ℕ) where
  /-- Spanning forest edges `(parent, child)`. -/
  forest : List (Fin M × Fin M)
  /-- Parent pointer in the BFS forest (`none` for component roots). -/
  parent : Fin M → Option (Fin M)
  /-- Component root of each vertex (`comp u = comp v` iff connected). -/
  comp : Fin M → Fin M
  /-- Exact post-order of `Fin M`: every child appears strictly before its parent. -/
  postOrder : List (Fin M)
  /-- Elementary steps performed. -/
  steps : ℕ

private structure BfsState (M : ℕ) where
  visited : Fin M → Bool
  parent : Fin M → Option (Fin M)
  comp : Fin M → Fin M
  forest : List (Fin M × Fin M)
  postOrder : List (Fin M)
  queue : List (Fin M)
  steps : ℕ

/-- Build symmetric undirected adjacency lists on `Fin M` from an edge list in `O(M + |es|)`
steps. -/
def buildAdjList {M : ℕ} (es : List (Fin M × Fin M)) : (Fin M → List (Fin M)) × ℕ :=
  let adj := es.foldl (fun a e ↦ fun v ↦
    let l1 := if v = e.1 then e.2 :: a v else a v
    if v = e.2 then e.1 :: l1 else l1) (fun _ ↦ [])
  (adj, M + 2 * es.length)

theorem buildAdjList_mem_iff {M : ℕ} (es : List (Fin M × Fin M)) (u v : Fin M) :
    v ∈ (buildAdjList es).1 u ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  suffices h : ∀ (l : List (Fin M × Fin M)) (a : Fin M → List (Fin M)),
      v ∈ (l.foldl (fun a e ↦ fun x ↦
        let l1 := if x = e.1 then e.2 :: a x else a x
        if x = e.2 then e.1 :: l1 else l1) a) u ↔
        v ∈ a u ∨ (u, v) ∈ l ∨ (v, u) ∈ l by
    simpa [buildAdjList] using h es (fun _ ↦ [])
  intro l
  induction l with
  | nil => intro a; simp
  | cons hd tl ih =>
    intro a
    rw [List.foldl_cons, ih]
    rcases hd with ⟨p, q⟩
    dsimp only
    by_cases h1 : u = p <;> by_cases h2 : u = q
    · subst h1; subst h2; simp; tauto
    · subst h1; simp [h2]; tauto
    · subst h2; simp [h1]; tauto
    · simp [h1, h2]

theorem buildAdjList_symm {M : ℕ} (es : List (Fin M × Fin M)) (u v : Fin M) :
    v ∈ (buildAdjList es).1 u → u ∈ (buildAdjList es).1 v := by
  rw [buildAdjList_mem_iff, buildAdjList_mem_iff]
  exact Or.symm

theorem buildAdjList_sum_length {M : ℕ} (es : List (Fin M × Fin M)) :
    (Finset.univ.sum fun v : Fin M ↦ ((buildAdjList es).1 v).length) = 2 * es.length := by
  suffices h : ∀ (l : List (Fin M × Fin M)) (a : Fin M → List (Fin M)),
      (Finset.univ.sum fun v : Fin M ↦
        (l.foldl (fun a e ↦ fun x ↦
          let l1 := if x = e.1 then e.2 :: a x else a x
          if x = e.2 then e.1 :: l1 else l1) a v).length) =
        (Finset.univ.sum fun v : Fin M ↦ (a v).length) + 2 * l.length by
    simpa [buildAdjList] using h es (fun _ ↦ [])
  intro l
  induction l with
  | nil => intro a; simp
  | cons hd tl ih =>
    intro a
    rw [List.foldl_cons, ih]
    rcases hd with ⟨p, q⟩
    have hstep : (Finset.univ.sum fun v : Fin M ↦
        (let l1 := if v = p then q :: a v else a v
         if v = q then p :: l1 else l1).length) =
        (Finset.univ.sum fun v : Fin M ↦ (a v).length) + 2 := by
      have hlen : ∀ v : Fin M,
          (let l1 := if v = p then q :: a v else a v
           if v = q then p :: l1 else l1).length =
          (a v).length + (if v = p then 1 else 0) + (if v = q then 1 else 0) := by
        intro v
        dsimp only
        by_cases h1 : v = p <;> by_cases h2 : v = q
        · subst h1; subst h2; simp
        · subst h1; simp [h2]
        · subst h2; simp [h1]
        · simp [h1, h2]
      simp_rw [hlen, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hstep, List.length_cons]
    omega

private def bfsRelaxNbrs {M : ℕ} (root u : Fin M) :
    List (Fin M) → BfsState M → BfsState M
  | [], st => st
  | w :: ws, st =>
    if st.visited w then
      bfsRelaxNbrs root u ws { st with steps := st.steps + 1 }
    else
      bfsRelaxNbrs root u ws
        { visited := fun x ↦ if x = w then true else st.visited x
          parent := fun x ↦ if x = w then some u else st.parent x
          comp := fun x ↦ if x = w then root else st.comp x
          forest := (u, w) :: st.forest
          postOrder := w :: st.postOrder
          queue := st.queue ++ [w]
          steps := st.steps + 1 }

private def bfsDrain {M : ℕ} (adj : Fin M → List (Fin M)) (root : Fin M) :
    ℕ → BfsState M → BfsState M
  | 0, st => st
  | fuel + 1, st =>
    match st.queue with
    | [] => st
    | u :: qrest =>
      let st1 := bfsRelaxNbrs root u (adj u) { st with queue := qrest, steps := st.steps + 1 }
      bfsDrain adj root fuel st1

private def bfsOuter {M : ℕ} (adj : Fin M → List (Fin M)) :
    List (Fin M) → BfsState M → BfsState M
  | [], st => st
  | r :: rs, st =>
    if st.visited r then
      bfsOuter adj rs { st with steps := st.steps + 1 }
    else
      let st1 : BfsState M :=
        { visited := fun x ↦ if x = r then true else st.visited x
          parent := st.parent
          comp := fun x ↦ if x = r then r else st.comp x
          forest := st.forest
          postOrder := r :: st.postOrder
          queue := [r]
          steps := st.steps + 1 }
      bfsOuter adj rs (bfsDrain adj r M st1)

/-- Linear-time undirected BFS spanning forest on `Fin M` from symmetric adjacency lists `adj`. -/
def bfsSpanningForestAdj {M : ℕ} (adj : Fin M → List (Fin M)) : BfsResult M :=
  let st0 : BfsState M :=
    { visited := fun _ ↦ false
      parent := fun _ ↦ none
      comp := fun x ↦ x
      forest := []
      postOrder := []
      queue := []
      steps := 0 }
  let stf := bfsOuter adj (List.finRange M) st0
  { forest := stf.forest
    parent := stf.parent
    comp := stf.comp
    postOrder := stf.postOrder
    steps := stf.steps }

/-- Linear-time undirected BFS spanning forest on `Fin M` directly from an edge list `es`. -/
def bfsSpanningForest {M : ℕ} (es : List (Fin M × Fin M)) : BfsResult M :=
  let (adj, adjSteps) := buildAdjList es
  let res := bfsSpanningForestAdj adj
  { res with steps := adjSteps + res.steps }

private def visitedCount {M : ℕ} (vis : Fin M → Bool) : ℕ :=
  (Finset.univ.filter fun v : Fin M ↦ vis v = true).card

private def poppedCount {M : ℕ} (vis : Fin M → Bool) (q : List (Fin M)) : ℕ :=
  (Finset.univ.filter fun v : Fin M ↦ vis v = true ∧ v ∉ q).card

private def poppedSum {M : ℕ} (adj : Fin M → List (Fin M)) (vis : Fin M → Bool)
    (q : List (Fin M)) : ℕ :=
  Finset.univ.sum fun v : Fin M ↦
    if vis v = true ∧ v ∉ q then (adj v).length + 1 else 0

private theorem visitedCount_set_true {M : ℕ} {vis : Fin M → Bool} {w : Fin M}
    (hw : vis w = false) :
    visitedCount (fun x ↦ if x = w then true else vis x) = visitedCount vis + 1 := by
  unfold visitedCount
  have hset : (Finset.univ.filter fun v : Fin M ↦ (if v = w then true else vis v) = true) =
      insert w (Finset.univ.filter fun v : Fin M ↦ vis v = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hvw : v = w <;> simp [hvw]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hw]

private theorem visitedCount_le {M : ℕ} (vis : Fin M → Bool) : visitedCount vis ≤ M := by
  unfold visitedCount
  calc (Finset.univ.filter fun v : Fin M ↦ vis v = true).card
      ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := Fintype.card_fin M

private theorem poppedCount_le {M : ℕ} (vis : Fin M → Bool) (q : List (Fin M)) :
    poppedCount vis q ≤ M := by
  unfold poppedCount
  calc (Finset.univ.filter fun v : Fin M ↦ vis v = true ∧ v ∉ q).card
      ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := Fintype.card_fin M

private theorem poppedSum_le {M : ℕ} (adj : Fin M → List (Fin M)) (vis : Fin M → Bool)
    (q : List (Fin M)) :
    poppedSum adj vis q ≤ M + Finset.univ.sum fun v : Fin M ↦ (adj v).length := by
  unfold poppedSum
  have h1 : (Finset.univ.sum fun v : Fin M ↦
      if vis v = true ∧ v ∉ q then (adj v).length + 1 else 0) ≤
      Finset.univ.sum fun v : Fin M ↦ ((adj v).length + 1) :=
    Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h1
  omega

private theorem poppedCount_discover {M : ℕ} {vis : Fin M → Bool} {q : List (Fin M)} {w : Fin M}
    (hw : vis w = false) :
    poppedCount (fun x ↦ if x = w then true else vis x) (q ++ [w]) = poppedCount vis q := by
  unfold poppedCount
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append, List.mem_singleton]
  by_cases hvw : v = w
  · subst hvw; simp [hw]
  · simp [hvw]

private theorem poppedSum_discover {M : ℕ} (adj : Fin M → List (Fin M))
    {vis : Fin M → Bool} {q : List (Fin M)} {w : Fin M} (hw : vis w = false) :
    poppedSum adj (fun x ↦ if x = w then true else vis x) (q ++ [w]) = poppedSum adj vis q := by
  unfold poppedSum
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hvw : v = w
  · subst hvw; simp [hw]
  · simp [hvw]

private theorem poppedCount_pop {M : ℕ} {vis : Fin M → Bool} {u : Fin M} {qrest : List (Fin M)}
    (hu : vis u = true) (hnd : u ∉ qrest) :
    poppedCount vis qrest = poppedCount vis (u :: qrest) + 1 := by
  unfold poppedCount
  have hset : (Finset.univ.filter fun v : Fin M ↦ vis v = true ∧ v ∉ qrest) =
      insert u (Finset.univ.filter fun v : Fin M ↦ vis v = true ∧ v ∉ u :: qrest) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons,
      not_or]
    by_cases hvu : v = u
    · subst hvu; simp [hu, hnd]
    · simp [hvu]
  rw [hset, Finset.card_insert_of_notMem]
  simp

private theorem poppedSum_pop {M : ℕ} (adj : Fin M → List (Fin M))
    {vis : Fin M → Bool} {u : Fin M} {qrest : List (Fin M)}
    (hu : vis u = true) (hnd : u ∉ qrest) :
    poppedSum adj vis qrest = poppedSum adj vis (u :: qrest) + (adj u).length + 1 := by
  unfold poppedSum
  have hdiff : ∀ v : Fin M,
      (if vis v = true ∧ v ∉ qrest then (adj v).length + 1 else 0) =
      (if vis v = true ∧ v ∉ u :: qrest then (adj v).length + 1 else 0) +
        (if v = u then (adj u).length + 1 else 0) := by
    intro v
    by_cases hvu : v = u
    · subst hvu; simp [hu, hnd]
    · simp [hvu]
  simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  omega

private structure BfsCoreInv {M : ℕ} (adj : Fin M → List (Fin M)) (root : Fin M)
    (st : BfsState M) : Prop where
  forest_sub : ∀ e ∈ st.forest, e.2 ∈ adj e.1
  forest_vis : ∀ e ∈ st.forest, st.visited e.1 = true ∧ st.visited e.2 = true
  forest_len : st.forest.length ≤ visitedCount st.visited
  parent_some : ∀ x p, st.parent x = some p →
    (p, x) ∈ st.forest ∧ st.visited x = true ∧ st.visited p = true ∧ st.comp x = st.comp p
  parent_none_vis : ∀ x, st.visited x = false → st.parent x = none
  forest_parent : ∀ e ∈ st.forest, st.parent e.2 = some e.1
  parent_none_comp : ∀ x, st.visited x = true → st.parent x = none → st.comp x = x
  comp_vis : ∀ x, st.visited x = true → st.visited (st.comp x) = true
  comp_vis_eq : ∀ x y, st.visited x = true → st.visited y = true →
    (st.comp x = st.comp y ↔ Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) x y)
  queue_vis : ∀ v ∈ st.queue, st.visited v = true
  queue_comp : ∀ v ∈ st.queue, st.comp v = root
  queue_nodup : st.queue.Nodup
  post_nodup : st.postOrder.Nodup
  post_mem : ∀ x, x ∈ st.postOrder ↔ st.visited x = true
  post_order : ∀ x p, st.parent x = some p → st.postOrder.idxOf x < st.postOrder.idxOf p

private theorem bfsRelaxNbrs_preserves {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) {root u : Fin M} :
    ∀ (ws : List (Fin M)) (st : BfsState M),
      BfsCoreInv adj root st →
      (∀ w ∈ ws, w ∈ adj u) →
      st.visited u = true →
      u ∉ st.queue →
      st.comp u = root →
      (∀ w, w ∈ adj u → w ∉ ws → st.visited w = true ∧ st.comp u = st.comp w) →
      (∀ x y, st.visited x = true → x ∉ st.queue → x ≠ u → y ∈ adj x →
        st.visited y = true ∧ st.comp x = st.comp y) →
      let st' := bfsRelaxNbrs root u ws st
      BfsCoreInv adj root st' ∧
      (∀ x y, st'.visited x = true → x ∉ st'.queue → y ∈ adj x →
        st'.visited y = true ∧ st'.comp x = st'.comp y) ∧
      (∀ x, st.visited x = true → st'.visited x = true) ∧
      poppedCount st'.visited st'.queue = poppedCount st.visited st.queue ∧
      poppedSum adj st'.visited st'.queue = poppedSum adj st.visited st.queue ∧
      st'.steps = st.steps + ws.length
  | [], st, hcore, _, hu_vis, hu_nq, hu_comp, hdone, hclosed => by
    refine ⟨hcore, ?_, fun _ h ↦ h, rfl, rfl, by simp [bfsRelaxNbrs]⟩
    intro x y hx hnq hy
    by_cases hxu : x = u
    · subst hxu; exact hdone y hy (by simp)
    · exact hclosed x y hx hnq hxu hy
  | w :: ws, st, hcore, hws, hu_vis, hu_nq, hu_comp, hdone, hclosed => by
    have hw_adj : w ∈ adj u := hws w List.mem_cons_self
    have hws' : ∀ z ∈ ws, z ∈ adj u := fun z hz ↦ hws z (List.mem_cons_of_mem _ hz)
    unfold bfsRelaxNbrs
    split_ifs with hwv
    · have hwu_comp : st.comp u = st.comp w := by
        by_cases hwq : w ∈ st.queue
        · rw [hu_comp, hcore.queue_comp w hwq]
        · by_cases hwu : w = u
          · subst hwu; rfl
          · exact (hclosed w u hwv hwq hwu (hsym u w hw_adj)).2.symm
      set st1 : BfsState M := { st with steps := st.steps + 1 }
      have hcore1 : BfsCoreInv adj root st1 :=
        ⟨hcore.forest_sub, hcore.forest_vis, hcore.forest_len, hcore.parent_some,
         hcore.parent_none_vis, hcore.forest_parent, hcore.parent_none_comp, hcore.comp_vis,
         hcore.comp_vis_eq, hcore.queue_vis, hcore.queue_comp, hcore.queue_nodup, hcore.post_nodup,
         hcore.post_mem, hcore.post_order⟩
      have hdone1 : ∀ z, z ∈ adj u → z ∉ ws → st1.visited z = true ∧ st1.comp u = st1.comp z := by
        intro z hz hzn
        by_cases hzw : z = w
        · subst hzw; exact ⟨hwv, hwu_comp⟩
        · exact hdone z hz (by simp [hzw, hzn])
      obtain ⟨hc', hcl', hmono', hpc', hps', hst'⟩ :=
        bfsRelaxNbrs_preserves hsym ws st1 hcore1 hws' hu_vis hu_nq hu_comp hdone1 hclosed
      exact ⟨hc', hcl', hmono', hpc', hps',
        by rw [hst']; simp only [st1, List.length_cons]; omega⟩
    · have hw_false : st.visited w = false := by cases h : st.visited w <;> simp_all
      have hw_ne_u : w ≠ u := fun h ↦ by subst h; simp [hu_vis] at hw_false
      have hw_nq : w ∉ st.queue := fun h ↦ by simp [hcore.queue_vis w h] at hw_false
      have hw_npost : w ∉ st.postOrder := fun h ↦ by
        simp [(hcore.post_mem w).mp h] at hw_false
      have hroot_vis : st.visited root = true := hu_comp ▸ hcore.comp_vis u hu_vis
      set st1 : BfsState M :=
        { visited := fun x ↦ if x = w then true else st.visited x
          parent := fun x ↦ if x = w then some u else st.parent x
          comp := fun x ↦ if x = w then root else st.comp x
          forest := (u, w) :: st.forest
          postOrder := w :: st.postOrder
          queue := st.queue ++ [w]
          steps := st.steps + 1 }
      have hvis1_mono : ∀ x, st.visited x = true → st1.visited x = true := by
        intro x hx; dsimp only [st1]; by_cases h : x = w <;> simp [h, hx]
      have hcore1 : BfsCoreInv adj root st1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact hw_adj
          · exact hcore.forest_sub e hmem
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact ⟨hvis1_mono u hu_vis, by simp [st1]⟩
          · exact ⟨hvis1_mono _ (hcore.forest_vis e hmem).1,
              hvis1_mono _ (hcore.forest_vis e hmem).2⟩
        · change (st.forest.length + 1) ≤ visitedCount st1.visited
          rw [visitedCount_set_true hw_false]
          have := hcore.forest_len; omega
        · intro x p hp
          dsimp only [st1] at hp
          split_ifs at hp with hxw
          · subst hxw
            have := Option.some.inj hp; subst this
            refine ⟨List.mem_cons_self, by simp [st1], hvis1_mono u hu_vis, ?_⟩
            simp [st1, hw_ne_u.symm, hu_comp]
          · obtain ⟨hf, hvx, hvp, hcp⟩ := hcore.parent_some x p hp
            have hp_ne_w : p ≠ w := fun h ↦ by subst h; simp [hvp] at hw_false
            refine ⟨List.mem_cons_of_mem _ hf, hvis1_mono x hvx, hvis1_mono p hvp, ?_⟩
            simp [st1, hxw, hp_ne_w, hcp]
        · intro x hx
          dsimp only [st1] at hx ⊢
          by_cases hxw : x = w
          · subst hxw; simp at hx
          · simp only [hxw, ↓reduceIte] at hx ⊢
            exact hcore.parent_none_vis x hx
        · intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · simp [st1]
          · have hne : e.2 ≠ w := fun h ↦ by
              have := (hcore.forest_vis e hmem).2; rw [h] at this; simp [hw_false] at this
            simp [st1, hne, hcore.forest_parent e hmem]
        · intro x hx hp
          dsimp only [st1] at hx hp ⊢
          by_cases hxw : x = w
          · subst hxw; simp at hp
          · simp only [hxw, ↓reduceIte] at hx hp ⊢
            exact hcore.parent_none_comp x hx hp
        · intro x hx
          dsimp only [st1] at hx ⊢
          by_cases hxw : x = w
          · subst hxw; simp only [↓reduceIte]; exact hvis1_mono root hroot_vis
          · simp only [hxw, ↓reduceIte] at hx ⊢
            exact hvis1_mono (st.comp x) (hcore.comp_vis x hx)
        · intro x y hx hy
          have hlift : ∀ a b, Relation.EqvGen (fun p q ↦ (p, q) ∈ st.forest) a b →
              Relation.EqvGen (fun p q ↦ (p, q) ∈ st1.forest) a b :=
            fun a b h ↦ h.mono fun _ _ hm ↦ List.mem_cons_of_mem _ hm
          have hwu_eqv : Relation.EqvGen (fun p q ↦ (p, q) ∈ st1.forest) u w :=
            .rel u w List.mem_cons_self
          have heqv_drop : ∀ a b, st.visited a = true → st.visited b = true →
              Relation.EqvGen (fun p q ↦ (p, q) ∈ st1.forest) a b →
              Relation.EqvGen (fun p q ↦ (p, q) ∈ st.forest) a b := by
            intro a b ha hb hab
            let f : Fin M → Fin M := fun z ↦ if z = w then u else z
            have hstep : ∀ p q, Relation.EqvGen (fun r s ↦ (r, s) ∈ st1.forest) p q →
                Relation.EqvGen (fun r s ↦ (r, s) ∈ st.forest) (f p) (f q) := by
              intro p q hpq
              induction hpq with
              | rel r s hrs =>
                rcases List.mem_cons.mp hrs with heq | hmem
                · cases heq; dsimp only [f]; simp only [hw_ne_u.symm, ↓reduceIte]; exact .refl u
                · have hrw : r ≠ w := fun h ↦ by
                    subst h; simp [(hcore.forest_vis _ hmem).1] at hw_false
                  have hsw : s ≠ w := fun h ↦ by
                    subst h; simp [(hcore.forest_vis _ hmem).2] at hw_false
                  dsimp only [f]; simp only [hrw, hsw, ↓reduceIte]
                  exact .rel r s hmem
              | refl z => exact .refl (f z)
              | symm _ _ _ ih => exact .symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
            have hfa : f a = a := by
              dsimp only [f]; have : a ≠ w := fun h ↦ by subst h; simp [ha] at hw_false
              simp [this]
            have hfb : f b = b := by
              dsimp only [f]; have : b ≠ w := fun h ↦ by subst h; simp [hb] at hw_false
              simp [this]
            simpa [hfa, hfb] using hstep a b hab
          by_cases hxw : x = w <;> by_cases hyw : y = w
          · subst hxw hyw; exact ⟨fun _ ↦ .refl _, fun _ ↦ rfl⟩
          · subst hxw
            have hyv : st.visited y = true := by simpa [st1, hyw] using hy
            simp only [st1, ↓reduceIte, hyw]
            constructor
            · intro hcy
              have heqv_uy : Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) u y :=
                (hcore.comp_vis_eq u y hu_vis hyv).mp (hu_comp.trans hcy)
              exact .trans _ _ _ (.symm _ _ hwu_eqv) (hlift u y heqv_uy)
            · intro heqv_wy
              have heqv_uy : Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) u y :=
                heqv_drop u y hu_vis hyv (.trans _ _ _ hwu_eqv heqv_wy)
              exact hu_comp.symm.trans ((hcore.comp_vis_eq u y hu_vis hyv).mpr heqv_uy)
          · subst hyw
            have hxv : st.visited x = true := by simpa [st1, hxw] using hx
            simp only [st1, hxw, ↓reduceIte]
            constructor
            · intro hcx
              have heqv_xu : Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) x u :=
                (hcore.comp_vis_eq x u hxv hu_vis).mp (hcx.trans hu_comp.symm)
              exact .trans _ _ _ (hlift x u heqv_xu) hwu_eqv
            · intro heqv_xw
              have heqv_xu : Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) x u :=
                heqv_drop x u hxv hu_vis (.trans _ _ _ heqv_xw (.symm _ _ hwu_eqv))
              exact ((hcore.comp_vis_eq x u hxv hu_vis).mpr heqv_xu).trans hu_comp
          · have hxv : st.visited x = true := by simpa [st1, hxw] using hx
            have hyv : st.visited y = true := by simpa [st1, hyw] using hy
            simp only [st1, hxw, hyw, ↓reduceIte]
            constructor
            · intro hxy; exact hlift x y ((hcore.comp_vis_eq x y hxv hyv).mp hxy)
            · intro hxy; exact (hcore.comp_vis_eq x y hxv hyv).mpr (heqv_drop x y hxv hyv hxy)
        · intro v hv
          rcases List.mem_append.mp hv with hq | hsing
          · exact hvis1_mono v (hcore.queue_vis v hq)
          · obtain rfl := List.mem_singleton.mp hsing; simp [st1]
        · intro v hv
          rcases List.mem_append.mp hv with hq | hsing
          · have hvw : v ≠ w := fun h ↦ by subst h; exact hw_nq hq
            simp [st1, hvw, hcore.queue_comp v hq]
          · obtain rfl := List.mem_singleton.mp hsing; simp [st1]
        · exact List.nodup_append.mpr
            ⟨hcore.queue_nodup, List.nodup_singleton w, fun a ha b hb h ↦ by
              obtain rfl := List.mem_singleton.mp hb; subst h; exact hw_nq ha⟩
        · exact List.nodup_cons.mpr ⟨hw_npost, hcore.post_nodup⟩
        · intro x
          simp only [st1, List.mem_cons, hcore.post_mem]
          by_cases hxw : x = w <;> simp [hxw]
        · intro x p hp
          dsimp only [st1] at hp
          split_ifs at hp with hxw
          · have := Option.some.inj hp; subst this
            change (w :: st.postOrder).idxOf x < (w :: st.postOrder).idxOf u
            rw [hxw, List.idxOf_cons_self, List.idxOf_cons_ne st.postOrder hw_ne_u]
            omega
          · have hlt := hcore.post_order x p hp
            have hpv := (hcore.parent_some x p hp).2.2.1
            have hpw : p ≠ w := fun h ↦ by subst h; simp [hpv] at hw_false
            change (w :: st.postOrder).idxOf x < (w :: st.postOrder).idxOf p
            rw [List.idxOf_cons_ne st.postOrder (Ne.symm hxw),
              List.idxOf_cons_ne st.postOrder (Ne.symm hpw)]
            omega
      have hu_vis1 : st1.visited u = true := hvis1_mono u hu_vis
      have hu_nq1 : u ∉ st1.queue := by simp [st1, hu_nq, hw_ne_u.symm]
      have hu_comp1 : st1.comp u = root := by simp [st1, hw_ne_u.symm, hu_comp]
      have hdone1 : ∀ z, z ∈ adj u → z ∉ ws → st1.visited z = true ∧ st1.comp u = st1.comp z := by
        intro z hz hzn
        by_cases hzw : z = w
        · subst hzw; simp [st1, hw_ne_u.symm, hu_comp]
        · obtain ⟨hvz, hcz⟩ := hdone z hz (by simp [hzw, hzn])
          exact ⟨hvis1_mono z hvz, by simp [st1, hw_ne_u.symm, hzw, hcz]⟩
      have hclosed1 : ∀ x y, st1.visited x = true → x ∉ st1.queue → x ≠ u → y ∈ adj x →
          st1.visited y = true ∧ st1.comp x = st1.comp y := by
        intro x y hx hnq hxu hy
        have hxw : x ≠ w := fun h ↦ by subst h; exact hnq (by simp [st1])
        have hxv : st.visited x = true := by simpa [st1, hxw] using hx
        have hnq0 : x ∉ st.queue := fun h ↦ hnq (List.mem_append_left _ h)
        obtain ⟨hyv, hxy⟩ := hclosed x y hxv hnq0 hxu hy
        have hyw : y ≠ w := fun h ↦ by subst h; simp [hyv] at hw_false
        exact ⟨hvis1_mono y hyv, by simp [st1, hxw, hyw, hxy]⟩
      obtain ⟨hc', hcl', hmono', hpc', hps', hst'⟩ :=
        bfsRelaxNbrs_preserves hsym ws st1 hcore1 hws' hu_vis1 hu_nq1 hu_comp1 hdone1 hclosed1
      refine ⟨hc', hcl', fun x hx ↦ hmono' x (hvis1_mono x hx), ?_, ?_, ?_⟩
      · rw [hpc']; exact poppedCount_discover hw_false
      · rw [hps']; exact poppedSum_discover adj hw_false
      · rw [hst']; simp only [st1, List.length_cons]; omega

private theorem bfsDrain_preserves {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) (root : Fin M) :
    ∀ (fuel : ℕ) (st : BfsState M),
      BfsCoreInv adj root st →
      (∀ x y, st.visited x = true → x ∉ st.queue → y ∈ adj x →
        st.visited y = true ∧ st.comp x = st.comp y) →
      poppedCount st.visited st.queue + fuel ≥ M →
      let st' := bfsDrain adj root fuel st
      BfsCoreInv adj root st' ∧
      st'.queue = [] ∧
      (∀ x, st.visited x = true → st'.visited x = true) ∧
      (∀ x y, st'.visited x = true → y ∈ adj x →
        st'.visited y = true ∧ st'.comp x = st'.comp y) ∧
      st'.steps + poppedSum adj st.visited st.queue =
        st.steps + poppedSum adj st'.visited st'.queue
  | 0, st, hcore, hclosed, hfuel => by
    have hq : st.queue = [] := by
      cases hql : st.queue with
      | nil => rfl
      | cons u qrest =>
        exfalso
        have hu_in : u ∈ st.queue := by rw [hql]; exact List.mem_cons_self
        have hlt : poppedCount st.visited st.queue < M := by
          unfold poppedCount
          have hsub : (Finset.univ.filter fun v : Fin M ↦ st.visited v = true ∧ v ∉ st.queue) ⊂
              Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
            have : u ∈ Finset.univ.filter (fun v : Fin M ↦ st.visited v = true ∧ v ∉ st.queue) := by
              rw [heq]; exact Finset.mem_univ u
            simp [hu_in] at this
          calc (Finset.univ.filter fun v : Fin M ↦ st.visited v = true ∧ v ∉ st.queue).card
              < (Finset.univ : Finset (Fin M)).card := Finset.card_lt_card hsub
            _ = M := Fintype.card_fin M
        omega
    refine ⟨hcore, hq, fun _ h ↦ h, ?_, by simp [bfsDrain]⟩
    intro x y hx hy
    exact hclosed x y hx (by simp [hq]) hy
  | fuel + 1, st, hcore, hclosed, hfuel => by
    unfold bfsDrain
    cases hql : st.queue with
    | nil =>
      refine ⟨hcore, hql, fun _ h ↦ h, ?_, by simp [hql]⟩
      intro x y hx hy
      exact hclosed x y hx (by simp [hql]) hy
    | cons u qrest =>
      dsimp only
      have hu_vis : st.visited u = true := hcore.queue_vis u (by rw [hql]; exact List.mem_cons_self)
      have hu_comp : st.comp u = root := hcore.queue_comp u (by rw [hql]; exact List.mem_cons_self)
      have hnd : u ∉ qrest ∧ qrest.Nodup := List.nodup_cons.mp (hql ▸ hcore.queue_nodup)
      set st0 : BfsState M := { st with queue := qrest, steps := st.steps + 1 }
      have hcore0 : BfsCoreInv adj root st0 :=
        ⟨hcore.forest_sub, hcore.forest_vis, hcore.forest_len, hcore.parent_some,
         hcore.parent_none_vis, hcore.forest_parent, hcore.parent_none_comp, hcore.comp_vis,
         hcore.comp_vis_eq,
         fun v hv ↦ hcore.queue_vis v (by rw [hql]; exact List.mem_cons_of_mem _ hv),
         fun v hv ↦ hcore.queue_comp v (by rw [hql]; exact List.mem_cons_of_mem _ hv),
         hnd.2, hcore.post_nodup, hcore.post_mem, hcore.post_order⟩
      have hclosed0 : ∀ x y, st0.visited x = true → x ∉ st0.queue → x ≠ u → y ∈ adj x →
          st0.visited y = true ∧ st0.comp x = st0.comp y := by
        intro x y hx hnq hxu hy
        change x ∉ qrest at hnq
        exact hclosed x y hx (by rw [hql]; simp [hxu, hnq]) hy
      obtain ⟨hcore1, hclosed1, hmono1, hpc1, hps1, hst1⟩ :=
        bfsRelaxNbrs_preserves hsym (adj u) st0 hcore0 (fun _ h ↦ h) hu_vis hnd.1 hu_comp
          (fun _ h hn ↦ absurd h hn) hclosed0
      have hpc_pop : poppedCount st0.visited st0.queue = poppedCount st.visited st.queue + 1 := by
        change poppedCount st.visited qrest = poppedCount st.visited st.queue + 1
        rw [hql]; exact poppedCount_pop hu_vis hnd.1
      have hps_pop : poppedSum adj st0.visited st0.queue =
          poppedSum adj st.visited st.queue + (adj u).length + 1 := by
        change poppedSum adj st.visited qrest =
          poppedSum adj st.visited st.queue + (adj u).length + 1
        rw [hql]; exact poppedSum_pop adj hu_vis hnd.1
      obtain ⟨hcoref, hqf, hmonof, hclosedf, hstf⟩ :=
        bfsDrain_preserves hsym root fuel (bfsRelaxNbrs root u (adj u) st0) hcore1 hclosed1
          (by omega)
      refine ⟨hcoref, hqf, fun x hx ↦ hmonof x (hmono1 x hx), hclosedf, ?_⟩
      rw [← hql]
      have hst0_eq : st0.steps = st.steps + 1 := rfl
      omega

private structure BfsOuterInv {M : ℕ} (adj : Fin M → List (Fin M)) (st : BfsState M) : Prop where
  queue_nil : st.queue = []
  forest_sub : ∀ e ∈ st.forest, e.2 ∈ adj e.1
  forest_vis : ∀ e ∈ st.forest, st.visited e.1 = true ∧ st.visited e.2 = true
  forest_len : st.forest.length ≤ visitedCount st.visited
  parent_some : ∀ x p, st.parent x = some p →
    (p, x) ∈ st.forest ∧ st.visited x = true ∧ st.visited p = true ∧ st.comp x = st.comp p
  parent_none_vis : ∀ x, st.visited x = false → st.parent x = none
  forest_parent : ∀ e ∈ st.forest, st.parent e.2 = some e.1
  parent_none_comp : ∀ x, st.visited x = true → st.parent x = none → st.comp x = x
  comp_vis : ∀ x, st.visited x = true → st.visited (st.comp x) = true
  comp_vis_eq : ∀ x y, st.visited x = true → st.visited y = true →
    (st.comp x = st.comp y ↔ Relation.EqvGen (fun a b ↦ (a, b) ∈ st.forest) x y)
  closed : ∀ x y, st.visited x = true → y ∈ adj x → st.visited y = true ∧ st.comp x = st.comp y
  post_nodup : st.postOrder.Nodup
  post_mem : ∀ x, x ∈ st.postOrder ↔ st.visited x = true
  post_order : ∀ x p, st.parent x = some p → st.postOrder.idxOf x < st.postOrder.idxOf p

private theorem bfsOuter_preserves {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) :
    ∀ (rs : List (Fin M)) (st : BfsState M),
      BfsOuterInv adj st →
      let st' := bfsOuter adj rs st
      BfsOuterInv adj st' ∧
      (∀ r ∈ rs, st'.visited r = true) ∧
      (∀ x, st.visited x = true → st'.visited x = true) ∧
      st'.steps + poppedSum adj st.visited st.queue =
        st.steps + rs.length + poppedSum adj st'.visited st'.queue
  | [], st, hinv => ⟨hinv, (fun _ h ↦ by cases h), fun _ h ↦ h, by simp [bfsOuter]⟩
  | r :: rs, st, hinv => by
    unfold bfsOuter
    split_ifs with hrv
    · set st1 : BfsState M := { st with steps := st.steps + 1 }
      have hinv1 : BfsOuterInv adj st1 :=
        ⟨hinv.queue_nil, hinv.forest_sub, hinv.forest_vis, hinv.forest_len, hinv.parent_some,
         hinv.parent_none_vis, hinv.forest_parent, hinv.parent_none_comp, hinv.comp_vis,
         hinv.comp_vis_eq, hinv.closed, hinv.post_nodup, hinv.post_mem, hinv.post_order⟩
      obtain ⟨hinv', hr', hmono', hst'⟩ := bfsOuter_preserves hsym rs st1 hinv1
      refine ⟨hinv', fun x hx ↦ ?_, hmono', ?_⟩
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hmono' x hrv
        · exact hr' x htl
      · change (bfsOuter adj rs st1).steps + poppedSum adj st1.visited st1.queue =
          st.steps + (r :: rs).length +
            poppedSum adj (bfsOuter adj rs st1).visited (bfsOuter adj rs st1).queue
        have hst1_eq : st1.steps = st.steps + 1 := rfl
        simp only [List.length_cons]; omega
    · have hr_false : st.visited r = false := by cases h : st.visited r <;> simp_all
      have hr_npost : r ∉ st.postOrder := fun h ↦ by simp [(hinv.post_mem r).mp h] at hr_false
      set st1 : BfsState M :=
        { visited := fun x ↦ if x = r then true else st.visited x
          parent := st.parent
          comp := fun x ↦ if x = r then r else st.comp x
          forest := st.forest
          postOrder := r :: st.postOrder
          queue := [r]
          steps := st.steps + 1 }
      have hvis1_mono : ∀ x, st.visited x = true → st1.visited x = true := by
        intro x hx; dsimp only [st1]; by_cases h : x = r <;> simp [h, hx]
      have hnor : ∀ a b, Relation.EqvGen (fun p q ↦ (p, q) ∈ st.forest) a b →
          (a = r ↔ b = r) := by
        intro a b hab
        induction hab with
        | rel p q hpq =>
          have hp : p ≠ r := fun h ↦ by subst h; simp [(hinv.forest_vis _ hpq).1] at hr_false
          have hq : q ≠ r := fun h ↦ by subst h; simp [(hinv.forest_vis _ hpq).2] at hr_false
          simp [hp, hq]
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hcore1 : BfsCoreInv adj r st1 := by
        refine ⟨hinv.forest_sub,
          fun e he ↦ ⟨hvis1_mono _ (hinv.forest_vis e he).1, hvis1_mono _ (hinv.forest_vis e he).2⟩,
          ?_, ?_, ?_, hinv.forest_parent, ?_, ?_, ?_, ?_, ?_, List.nodup_singleton r,
          List.nodup_cons.mpr ⟨hr_npost, hinv.post_nodup⟩, ?_, ?_⟩
        · change st.forest.length ≤ visitedCount st1.visited
          rw [visitedCount_set_true hr_false]; have := hinv.forest_len; omega
        · intro x p hp
          obtain ⟨hf, hvx, hvp, hcp⟩ := hinv.parent_some x p hp
          have hxr : x ≠ r := fun h ↦ by subst h; simp [hvx] at hr_false
          have hpr : p ≠ r := fun h ↦ by subst h; simp [hvp] at hr_false
          exact ⟨hf, hvis1_mono x hvx, hvis1_mono p hvp, by simp [st1, hxr, hpr, hcp]⟩
        · intro x hx
          dsimp only [st1] at hx
          by_cases hxr : x = r
          · subst hxr; simp at hx
          · simp only [hxr, ↓reduceIte] at hx; exact hinv.parent_none_vis x hx
        · intro x hx hp
          dsimp only [st1] at hx hp ⊢
          by_cases hxr : x = r
          · subst hxr; simp
          · simp only [hxr, ↓reduceIte] at hx hp ⊢
            exact hinv.parent_none_comp x hx hp
        · intro x hx
          dsimp only [st1] at hx ⊢
          by_cases hxr : x = r
          · subst hxr; simp
          · simp only [hxr, ↓reduceIte] at hx ⊢
            exact hvis1_mono (st.comp x) (hinv.comp_vis x hx)
        · intro x y hx hy
          by_cases hxr : x = r <;> by_cases hyr : y = r
          · subst hxr hyr; exact ⟨fun _ ↦ .refl _, fun _ ↦ rfl⟩
          · subst hxr
            have hyv : st.visited y = true := by simpa [st1, hyr] using hy
            have hcy_ne : st.comp y ≠ x := fun h ↦ by
              have := hinv.comp_vis y hyv; rw [h] at this; simp [hr_false] at this
            simp only [st1, ↓reduceIte, hyr]
            exact ⟨fun h ↦ absurd h.symm hcy_ne, fun h ↦ absurd ((hnor x y h).mp rfl) hyr⟩
          · subst hyr
            have hxv : st.visited x = true := by simpa [st1, hxr] using hx
            have hcx_ne : st.comp x ≠ y := fun h ↦ by
              have := hinv.comp_vis x hxv; rw [h] at this; simp [hr_false] at this
            simp only [st1, hxr, ↓reduceIte]
            exact ⟨fun h ↦ absurd h hcx_ne, fun h ↦ absurd ((hnor x y h).mpr rfl) hxr⟩
          · have hxv : st.visited x = true := by simpa [st1, hxr] using hx
            have hyv : st.visited y = true := by simpa [st1, hyr] using hy
            simp only [st1, hxr, hyr, ↓reduceIte]
            exact hinv.comp_vis_eq x y hxv hyv
        · intro v hv; obtain rfl := List.mem_singleton.mp hv; simp [st1]
        · intro v hv; obtain rfl := List.mem_singleton.mp hv; simp [st1]
        · intro x
          simp only [st1, List.mem_cons, hinv.post_mem]
          by_cases hxr : x = r <;> simp [hxr]
        · intro x p hp
          have hlt := hinv.post_order x p hp
          have hvx := (hinv.parent_some x p hp).2.1
          have hvp := (hinv.parent_some x p hp).2.2.1
          have hxr : x ≠ r := fun h ↦ by subst h; simp [hvx] at hr_false
          have hpr : p ≠ r := fun h ↦ by subst h; simp [hvp] at hr_false
          change (r :: st.postOrder).idxOf x < (r :: st.postOrder).idxOf p
          rw [List.idxOf_cons_ne st.postOrder (Ne.symm hxr),
            List.idxOf_cons_ne st.postOrder (Ne.symm hpr)]
          omega
      have hclosed1 : ∀ x y, st1.visited x = true → x ∉ st1.queue → y ∈ adj x →
          st1.visited y = true ∧ st1.comp x = st1.comp y := by
        intro x y hx hnq hy
        have hxr : x ≠ r := fun h ↦ by subst h; exact hnq (by simp [st1])
        have hxv : st.visited x = true := by simpa [st1, hxr] using hx
        obtain ⟨hyv, hxy⟩ := hinv.closed x y hxv hy
        have hyr : y ≠ r := fun h ↦ by subst h; simp [hyv] at hr_false
        exact ⟨hvis1_mono y hyv, by simp [st1, hxr, hyr, hxy]⟩
      have hps1 : poppedSum adj st1.visited st1.queue = poppedSum adj st.visited st.queue := by
        change poppedSum adj st1.visited ([] ++ [r]) = poppedSum adj st.visited st.queue
        rw [hinv.queue_nil]
        exact poppedSum_discover adj hr_false
      obtain ⟨hcore2, hq2, hmono2, hclosed2, hst2⟩ :=
        bfsDrain_preserves hsym r M st1 hcore1 hclosed1 (by omega)
      have hinv2 : BfsOuterInv adj (bfsDrain adj r M st1) :=
        ⟨hq2, hcore2.forest_sub, hcore2.forest_vis, hcore2.forest_len, hcore2.parent_some,
         hcore2.parent_none_vis, hcore2.forest_parent, hcore2.parent_none_comp, hcore2.comp_vis,
         hcore2.comp_vis_eq, hclosed2, hcore2.post_nodup, hcore2.post_mem, hcore2.post_order⟩
      obtain ⟨hinv', hr', hmono', hst'⟩ :=
        bfsOuter_preserves hsym rs (bfsDrain adj r M st1) hinv2
      refine ⟨hinv', fun x hx ↦ ?_, fun x hx ↦ hmono' x (hmono2 x (hvis1_mono x hx)), ?_⟩
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact hmono' x (hmono2 x (by simp [st1]))
        · exact hr' x htl
      · have hst1_eq : st1.steps = st.steps + 1 := rfl
        simp only [List.length_cons] at hst' ⊢
        change (bfsOuter adj rs (bfsDrain adj r M st1)).steps + poppedSum adj st.visited st.queue =
          st.steps + (rs.length + 1) +
            poppedSum adj (bfsOuter adj rs (bfsDrain adj r M st1)).visited
              (bfsOuter adj rs (bfsDrain adj r M st1)).queue
        omega

/-- Complete specification of `bfsSpanningForestAdj`: exact connectivity, spanning forest size
`≤ M`, parent-child and post-order invariants, and strict linear step bound
`≤ 2 * M + ∑ v, (adj v).length`. -/
theorem bfsSpanningForestAdj_spec {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) :
    let res := bfsSpanningForestAdj adj
    (∀ e ∈ res.forest, e.2 ∈ adj e.1) ∧
    res.forest.length ≤ M ∧
    (∀ x y : Fin M, res.comp x = res.comp y ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ res.forest) x y) ∧
    (∀ x y : Fin M, res.comp x = res.comp y ↔
      Relation.EqvGen (fun a b ↦ b ∈ adj a) x y) ∧
    (∀ x p : Fin M, res.parent x = some p → (p, x) ∈ res.forest ∧ res.comp x = res.comp p) ∧
    res.postOrder.Nodup ∧
    (∀ x : Fin M, x ∈ res.postOrder) ∧
    (∀ x p : Fin M, res.parent x = some p →
      res.postOrder.idxOf x < res.postOrder.idxOf p) ∧
    res.steps ≤ 2 * M + Finset.univ.sum fun v : Fin M ↦ (adj v).length := by
  unfold bfsSpanningForestAdj
  dsimp only
  set st0 : BfsState M :=
    { visited := fun _ ↦ false, parent := fun _ ↦ none, comp := fun x ↦ x,
      forest := [], postOrder := [], queue := [], steps := 0 }
  have hinv0 : BfsOuterInv adj st0 :=
    ⟨rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), Nat.zero_le _,
     (fun _ _ h ↦ by cases h), (fun _ _ ↦ rfl), (fun _ h ↦ by cases h),
     (fun _ h ↦ by simp [st0] at h), (fun _ h ↦ by simp [st0] at h),
     (fun _ _ h ↦ by simp [st0] at h), (fun _ _ h ↦ by simp [st0] at h),
     List.nodup_nil, (fun x ↦ by simp [st0]), (fun _ _ h ↦ by cases h)⟩
  obtain ⟨hinvf, hall, -, hstf⟩ := bfsOuter_preserves hsym (List.finRange M) st0 hinv0
  have hvis : ∀ x : Fin M, (bfsOuter adj (List.finRange M) st0).visited x = true :=
    fun x ↦ hall x (List.mem_finRange x)
  have hps0 : poppedSum adj st0.visited st0.queue = 0 := by
    unfold poppedSum; simp [st0]
  have hlen_fin : (List.finRange M).length = M := List.length_finRange
  have hcomp_adj : ∀ x y : Fin M,
      (bfsOuter adj (List.finRange M) st0).comp x = (bfsOuter adj (List.finRange M) st0).comp y ↔
        Relation.EqvGen (fun a b ↦ b ∈ adj a) x y := by
    intro x y
    constructor
    · intro hxy
      exact ((hinvf.comp_vis_eq x y (hvis x) (hvis y)).mp hxy).mono fun a b hab ↦
        hinvf.forest_sub (a, b) hab
    · intro heqv
      induction heqv with
      | rel a b hab => exact (hinvf.closed a b (hvis a) hab).2
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨hinvf.forest_sub, le_trans hinvf.forest_len (visitedCount_le _),
    fun x y ↦ hinvf.comp_vis_eq x y (hvis x) (hvis y), hcomp_adj,
    fun x p hp ↦ ⟨(hinvf.parent_some x p hp).1, (hinvf.parent_some x p hp).2.2.2⟩,
    hinvf.post_nodup, fun x ↦ (hinvf.post_mem x).mpr (hvis x), hinvf.post_order, ?_⟩
  have hps_le := poppedSum_le adj (bfsOuter adj (List.finRange M) st0).visited
    (bfsOuter adj (List.finRange M) st0).queue
  have hst0_eq : st0.steps = 0 := rfl
  rw [hps0, hlen_fin, hst0_eq] at hstf
  omega

/-- Companion parent-tree invariants of `bfsSpanningForestAdj`: every forest edge is a parent edge
and every root (`parent x = none`) satisfies `comp x = x`. -/
theorem bfsSpanningForestAdj_tree_spec {M : ℕ} {adj : Fin M → List (Fin M)}
    (hsym : ∀ a b, b ∈ adj a → a ∈ adj b) :
    let res := bfsSpanningForestAdj adj
    (∀ e ∈ res.forest, res.parent e.2 = some e.1) ∧
    (∀ x : Fin M, res.parent x = none → res.comp x = x) := by
  unfold bfsSpanningForestAdj
  dsimp only
  set st0 : BfsState M :=
    { visited := fun _ ↦ false, parent := fun _ ↦ none, comp := fun x ↦ x,
      forest := [], postOrder := [], queue := [], steps := 0 }
  have hinv0 : BfsOuterInv adj st0 :=
    ⟨rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), Nat.zero_le _,
     (fun _ _ h ↦ by cases h), (fun _ _ ↦ rfl), (fun _ h ↦ by cases h),
     (fun _ h ↦ by simp [st0] at h), (fun _ h ↦ by simp [st0] at h),
     (fun _ _ h ↦ by simp [st0] at h), (fun _ _ h ↦ by simp [st0] at h),
     List.nodup_nil, (fun x ↦ by simp [st0]), (fun _ _ h ↦ by cases h)⟩
  obtain ⟨hinvf, hall, -, -⟩ := bfsOuter_preserves hsym (List.finRange M) st0 hinv0
  exact ⟨hinvf.forest_parent,
    fun x hx ↦ hinvf.parent_none_comp x (hall x (List.mem_finRange x)) hx⟩

/-- Complete specification of `bfsSpanningForest`: computes a spanning forest of `es` on `Fin M`
in strictly `≤ 3 * M + 4 * es.length` steps. -/
theorem bfsSpanningForest_spec {M : ℕ} (es : List (Fin M × Fin M)) :
    let res := bfsSpanningForest es
    (∀ e ∈ res.forest, (e.1, e.2) ∈ es ∨ (e.2, e.1) ∈ es) ∧
    res.forest.length ≤ M ∧
    (∀ x y : Fin M, res.comp x = res.comp y ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ res.forest) x y) ∧
    (∀ x y : Fin M, res.comp x = res.comp y ↔
      Relation.EqvGen (fun a b ↦ (a, b) ∈ es) x y) ∧
    res.steps ≤ 3 * M + 4 * es.length := by
  unfold bfsSpanningForest
  dsimp only
  have hsym := buildAdjList_symm es
  obtain ⟨hsub, hlen, hcf, hca, -, -, -, -, hsteps⟩ := bfsSpanningForestAdj_spec hsym
  have hsum := buildAdjList_sum_length es
  refine ⟨fun e he ↦ (buildAdjList_mem_iff es e.1 e.2).mp (hsub e he), hlen, hcf, fun x y ↦ ?_, ?_⟩
  · rw [hca x y]
    constructor
    · intro h
      induction h with
      | rel a b hab =>
        rcases (buildAdjList_mem_iff es a b).mp hab with h1 | h2
        · exact .rel a b h1
        · exact .symm b a (.rel b a h2)
      | refl a => exact .refl a
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    · intro h
      exact h.mono fun a b hab ↦ (buildAdjList_mem_iff es a b).mpr (Or.inl hab)
  · rw [hsum] at hsteps
    change (M + 2 * es.length) + (bfsSpanningForestAdj (buildAdjList es).1).steps ≤
      3 * M + 4 * es.length
    omega

/-! ### `UnionFind` spanning-forest compressor and component extractor on `Fin M` -/

private def ufRootFin {M : ℕ} (s : UnionFind.State M) (x : Fin M) : Fin M :=
  ⟨s.uf.rootD x.1,
    Nat.lt_of_lt_of_eq
      (Batteries.UnionFind.rootD_lt.mpr (Nat.lt_of_lt_of_eq x.2 s.size_eq.symm)) s.size_eq⟩

/-- Compress an edge list `es` with endpoints in `Fin M` into a spanning forest sublist of length
`≤ M` via `Cslib.DataStructure.DisjointSet.UnionFind` (`spanningForestEdges`,
`tarjan_run_correct`), returning `(forest, comp, steps)`. -/
def ufSpanningForest {M : ℕ} {E : Type} (endpts : E → Fin M × Fin M) (es : List E) :
    List E × (Fin M → Fin M) × ℕ :=
  let runRes := UnionFind.run (UnionFind.init M) (spanningForestEdges endpts es)
  (runRes.value, fun x ↦ ufRootFin runRes.state x, M + total id runRes.traces + M)

/-- Exact specification of `ufSpanningForest`: the returned forest is a sublist of `es` of length
`≤ M`, preserves exact connectivity `EqvGen` on `Fin M`, `comp` decides `EqvGen`, and total steps
are `≤ 2 * M + es.length * (5 * α(M) + 2)`. -/
theorem ufSpanningForest_spec {M : ℕ} {E : Type} (endpts : E → Fin M × Fin M) (es : List E) :
    let res := ufSpanningForest endpts es
    res.1.Sublist es ∧
    res.1.length ≤ M ∧
    (∀ x y : Fin M, res.2.1 x = res.2.1 y ↔
      Relation.EqvGen (fun u v ↦ ∃ e ∈ es, u = (endpts e).1 ∧ v = (endpts e).2) x y) ∧
    (∀ x y : Fin M, res.2.1 x = res.2.1 y ↔
      Relation.EqvGen (fun u v ↦ ∃ e ∈ res.1, u = (endpts e).1 ∧ v = (endpts e).2) x y) ∧
    res.2.2 ≤ 2 * M + es.length * (5 * Nat.inverseAckermann M + 2) := by
  unfold ufSpanningForest
  dsimp only
  have hrun := UnionFind.tarjan_run_correct (spanningForestEdges endpts es)
  dsimp only at hrun
  obtain ⟨hval, hrep, -, htrace⟩ := hrun
  have hhist : ((spec M).clientHistory (Partition.discrete M)
      (spanningForestEdges endpts es)).length = es.length :=
    runClient_spanningForestEdges_length endpts es (Partition.discrete M)
  have heval_eq :
      ((spec M).runClient (Partition.discrete M) (spanningForestEdges endpts es)).1 =
        (eval (spec M) (spanningForestEdges endpts es) (Partition.discrete M)).1 := rfl
  have hpart_eq :
      ((spec M).runClient (Partition.discrete M) (spanningForestEdges endpts es)).2.1 =
        (eval (spec M) (spanningForestEdges endpts es) (Partition.discrete M)).2 := rfl
  have hsub :
      (UnionFind.run (UnionFind.init M) (spanningForestEdges endpts es)).value.Sublist es := by
    rw [hval, heval_eq]; exact spanningForestEdges_sublist endpts es (Partition.discrete M)
  have hlen :
      (UnionFind.run (UnionFind.init M) (spanningForestEdges endpts es)).value.length ≤ M := by
    rw [hval, heval_eq]
    have hcons := spanningForestEdges_numComponents_add_length endpts es (Partition.discrete M)
    rw [Partition.numComponents_discrete] at hcons
    omega
  have hrel_comp : ∀ x y : Fin M,
      ufRootFin (UnionFind.run (UnionFind.init M) (spanningForestEdges endpts es)).state x =
      ufRootFin (UnionFind.run (UnionFind.init M) (spanningForestEdges endpts es)).state y ↔
      (eval (spec M) (spanningForestEdges endpts es) (Partition.discrete M)).2.rel x y = true := by
    intro x y
    rw [← hpart_eq, hrep.rel_iff_equiv]
    exact ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
  have heqv_drop_disc : ∀ (l : List E) (x y : Fin M),
      Relation.EqvGen
        (fun u v ↦ (Partition.discrete M).rel u v = true ∨
          ∃ e ∈ l, u = (endpts e).1 ∧ v = (endpts e).2) x y ↔
      Relation.EqvGen (fun u v ↦ ∃ e ∈ l, u = (endpts e).1 ∧ v = (endpts e).2) x y := by
    intro l x y
    constructor
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with hd | he
        · obtain rfl := Partition.rel_discrete_eq_true.mp hd; exact .refl u
        · exact .rel u v he
      | refl a => exact .refl a
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    · exact fun h ↦ h.mono fun _ _ he ↦ Or.inr he
  refine ⟨hsub, hlen, ?_, ?_, ?_⟩
  · intro x y
    rw [hrel_comp x y, spanningForestEdges_rel_iff_eqvGen, heqv_drop_disc]
  · intro x y
    rw [hrel_comp x y, ← spanningForestEdges_idempotent_partition endpts es (Partition.discrete M),
      spanningForestEdges_rel_iff_eqvGen, heqv_drop_disc, hval, heval_eq]
  · have hhist_eq :
        ((spec M).runClient (Partition.discrete M) (spanningForestEdges endpts es)).2.2 =
          (spec M).clientHistory (Partition.discrete M) (spanningForestEdges endpts es) := rfl
    rw [hhist_eq, hhist] at htrace
    omega

/-! ### Generic live-cost budgeted task stepper (for de-amortization) -/

/-- Run a sequential list of tasks from initial state `s`, recording the final state and total
live step count. -/
def runAllTasks {S T : Type} (step : S → T → S × ℕ) : S → List T → S × ℕ
  | s, [] => (s, 0)
  | s, t :: ts =>
    let (s1, c1) := step s t
    let (s2, c2) := runAllTasks step s1 ts
    (s2, c1 + c2)

theorem runAllTasks_nil {S T : Type} (step : S → T → S × ℕ) (s : S) :
    runAllTasks step s [] = (s, 0) := by rfl

theorem runAllTasks_cons {S T : Type} (step : S → T → S × ℕ) (s : S) (t : T) (ts : List T) :
    runAllTasks step s (t :: ts) =
      let r1 := step s t
      let r2 := runAllTasks step r1.1 ts
      (r2.1, r1.2 + r2.2) := by rfl

theorem runAllTasks_append {S T : Type} (step : S → T → S × ℕ) (s : S) (l₁ l₂ : List T) :
    runAllTasks step s (l₁ ++ l₂) =
      let r₁ := runAllTasks step s l₁
      let r₂ := runAllTasks step r₁.1 l₂
      (r₂.1, r₁.2 + r₂.2) := by
  induction l₁ generalizing s with
  | nil => simp [runAllTasks]
  | cons t ts ih =>
    simp only [List.cons_append, runAllTasks, ih]
    ext <;> [rfl; omega]

/-- Execute one budgeted stage of tasks with budget `budget`: pops tasks while
`used + cost ≤ budget`, returning `(nextState, remainingTasks, stepsUsed)`. -/
def runBudgetedStage {S T : Type} (step : S → T → S × ℕ) (budget : ℕ) :
    S → List T → ℕ → S × List T × ℕ
  | s, [], used => (s, [], used)
  | s, t :: ts, used =>
    let (s1, c) := step s t
    if used + c ≤ budget then
      runBudgetedStage step budget s1 ts (used + c)
    else
      (s, t :: ts, used)

/-- Execute `stages` budgeted stages in sequence, returning `(finalState, remainingTasks)` and
preserving exact sequential execution equivalence with `runAllTasks`. -/
def runBudgetedStages {S T : Type} (step : S → T → S × ℕ) (budget : ℕ) :
    ℕ → S → List T → S × List T
  | 0, s, ts => (s, ts)
  | n + 1, s, ts =>
    let (s1, ts1, _) := runBudgetedStage step budget s ts 0
    runBudgetedStages step budget n s1 ts1

/-- Invariant-aware single-stage specification for `runBudgetedStage`. -/
theorem runBudgetedStage_inv_spec {S T : Type} (step : S → T → S × ℕ) (Inv : S → Prop)
    (budget W : ℕ) (hbw : 2 * W ≤ budget)
    (hpres : ∀ s t, Inv s → Inv (step s t).1)
    (hcap : ∀ s t, Inv s → (step s t).2 ≤ W) :
    ∀ (ts : List T) (s : S) (used : ℕ),
      Inv s →
      used ≤ budget →
      let res := runBudgetedStage step budget s ts used
      let full := runAllTasks step s ts
      let remFull := runAllTasks step res.1 res.2.1
      Inv res.1 ∧
      remFull.1 = full.1 ∧
      res.2.2 + remFull.2 = used + full.2 ∧
      res.2.2 ≤ budget ∧
      (res.2.1 ≠ [] → W < res.2.2)
  | [], s, used, hinv, hub =>
    ⟨hinv, rfl, by simp [runBudgetedStage, runAllTasks], hub, fun h ↦ absurd rfl h⟩
  | t :: ts, s, used, hinv, hub => by
    unfold runBudgetedStage
    dsimp only
    have hfull1 : (runAllTasks step s (t :: ts)).1 = (runAllTasks step (step s t).1 ts).1 := rfl
    have hfull2 : (runAllTasks step s (t :: ts)).2 =
        (step s t).2 + (runAllTasks step (step s t).1 ts).2 := rfl
    split_ifs with hfit
    · have ih := runBudgetedStage_inv_spec step Inv budget W hbw hpres hcap ts
        (step s t).1 (used + (step s t).2) (hpres s t hinv) hfit
      dsimp only at ih ⊢
      refine ⟨ih.1, ih.2.1.trans hfull1.symm, ?_, ih.2.2.2.1, ih.2.2.2.2⟩
      rw [hfull2]
      omega
    · refine ⟨hinv, rfl, by simp, hub, fun _ ↦ ?_⟩
      have hc := hcap s t hinv
      dsimp only
      omega

/-- **Generic de-amortization theorem for budgeted task queues**: if `Inv` is preserved by `step`,
every individual task costs at most `W` under `Inv`, and the full run of `ts` from `s` costs at
most `K * W`, then `K + 1` stages of `runBudgetedStage` with budget `2 * W` execute `ts`
completely (leaving `[]`), producing the exact same final state as `runAllTasks step s ts`, with
every single stage costing `≤ 2 * W`. -/
theorem runBudgetedStages_spec {S T : Type} (step : S → T → S × ℕ) (Inv : S → Prop) (W : ℕ)
    (hpres : ∀ s t, Inv s → Inv (step s t).1)
    (hcap : ∀ s t, Inv s → (step s t).2 ≤ W) :
    ∀ (K : ℕ) (s : S) (ts : List T),
      Inv s →
      (runAllTasks step s ts).2 ≤ K * W →
      let res := runBudgetedStages step (2 * W) (K + 1) s ts
      res.2 = [] ∧ res.1 = (runAllTasks step s ts).1
  | 0, s, ts, hinv, htot => by
    unfold runBudgetedStages
    dsimp only
    have hst := runBudgetedStage_inv_spec step Inv (2 * W) W (Nat.le_refl _) hpres hcap ts s 0
      hinv (Nat.zero_le _)
    dsimp only at hst
    have hrem : (runBudgetedStage step (2 * W) s ts 0).2.1 = [] := by
      by_contra hne
      have hgt := hst.2.2.2.2 hne
      omega
    rw [hrem] at hst ⊢
    exact ⟨rfl, hst.2.1⟩
  | K + 1, s, ts, hinv, htot => by
    unfold runBudgetedStages
    dsimp only
    have hst := runBudgetedStage_inv_spec step Inv (2 * W) W (Nat.le_refl _) hpres hcap ts s 0
      hinv (Nat.zero_le _)
    dsimp only at hst
    set s1 := (runBudgetedStage step (2 * W) s ts 0).1
    set ts1 := (runBudgetedStage step (2 * W) s ts 0).2.1
    by_cases hemp : ts1 = []
    · have hfin : ∀ (m : ℕ) (x : S), runBudgetedStages step (2 * W) m x [] = (x, []) := by
        intro m
        induction m with
        | zero => intro x; rfl
        | succ m ih => intro x; unfold runBudgetedStages runBudgetedStage; exact ih x
      rw [hemp] at hst ⊢
      rw [hfin]
      exact ⟨rfl, hst.2.1⟩
    · have hgt : W < (runBudgetedStage step (2 * W) s ts 0).2.2 := hst.2.2.2.2 hemp
      have hrem_cost : (runAllTasks step s1 ts1).2 ≤ K * W := by
        have hmul : (K + 1) * W = K * W + W := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have ih := runBudgetedStages_spec step Inv W hpres hcap K s1 ts1 hst.1 hrem_cost
      dsimp only at ih ⊢
      exact ⟨ih.1, ih.2.trans hst.2.1⟩

end

end Papers.arxiv_2602_23401
