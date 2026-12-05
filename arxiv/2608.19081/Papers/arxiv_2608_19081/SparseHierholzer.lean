module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.WeightedEdges

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Iterative Hierholzer Decomposition for Sparse Even Multigraphs

This module implements standard linear-time, linear-space iterative Hierholzer's algorithm
(`main.tex` Section 2, Preliminaries; used in both the Setup Phase on `T + F` and each batch of
the Main Phase on `(F_{i-1} + N_i + ... + N_j) - F_j`) on explicit edge-indexed sparse even
multigraphs with parallel edges, self-loops, and optional odd multiplicity weights:

- `HierholzerState n`, `hierholzerMachine n`: pure in-memory Word-RAM `StepMachine`
  (`query := .none`) decomposing any even sparse multigraph of `E` weighted edges into pairwise
  edge-disjoint non-empty closed trails (one per non-empty connected component) in
  `O(n + E)` steps and `O(n + E)` words of working memory.
- `hierholzerMachine_executesWithin`: proves exact termination, `O(n + E)` step and word bounds,
  exact edge-index partition (`Perm (List.range edges.length)`), non-empty closed-walk validity
  of every output circuit, and exact preservation of edge multiplicities and weights.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Incidence-List Properties and Iterative Hierholzer Machine -/

section HierholzerMachine

/-- Working-memory state of `hierholzerMachine n`, executing linear-time iterative Hierholzer
decomposition on an explicit sparse weighted multigraph (`query := .none`). -/
structure HierholzerState (n : ℕ) where
  /-- Phase `0` = build incidence lists from `remBuild`, `1` = iterative Hierholzer traversal. -/
  phase : ℕ
  /-- Total edge count `E` of the input sparse graph (constant after init). -/
  numE : ℕ
  /-- Next edge ID to assign while building incidence lists in Phase 0. -/
  buildId : ℕ
  /-- Remaining input edges to insert into `inc` in Phase 0. -/
  remBuild : List (WeightedEdge n)
  /-- Vertex-indexed incidence lists `(eid, otherEnd, weight)`. -/
  inc : Fin n → List (IncEntry n)
  /-- Bitvector of used edge IDs of length `numE` (stored as `Fin numE → Bool`). -/
  used : Fin numE → Bool
  /-- Monotonic incidence-list cursor per vertex. -/
  cursor : Fin n → ℕ
  /-- Active Hierholzer traversal stack: `(v, incomingEdge)`. -/
  stack : List (Fin n × Option (Fin n × ℕ × ℕ))
  /-- Current circuit being assembled during backtracking. -/
  curCircuit : List (IdEdge n)
  /-- Completed non-empty component circuits `(startVertex, idEdges)`. -/
  circuits : List (Fin n × List (IdEdge n))
  /-- Outer vertex scan cursor `0 ≤ scanV ≤ n`. -/
  scanV : ℕ

/-- Prefix-free injective word serialization of `HierholzerState n`. -/
def encodeHierholzerState {n : ℕ} (s : HierholzerState n) : List ℕ :=
  [s.phase, s.numE, s.buildId, s.scanV] ++
    encodeList (encodeWeightedEdgeList s.remBuild) ++
    encodeFinInc s.inc ++
    encodeList (encodeFinFun fun i : Fin s.numE ↦ encodeBool (s.used i)) ++
    encodeFinFun s.cursor ++
    encodeList (encodeHierStack s.stack) ++
    encodeList (encodeIdEdgeList s.curCircuit) ++
    encodeList (encodeCircuitList s.circuits)

/-- `encodeHierholzerState` is injective. -/
theorem encodeHierholzerState_injective {n : ℕ} :
    Function.Injective (@encodeHierholzerState n) := by
  intro s₁ s₂ h
  simp only [encodeHierholzerState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hph, hE, hbid, hsc, hrest⟩ := h
  cases s₁ with | mk ph₁ E₁ bid₁ rem₁ inc₁ used₁ cur₁ st₁ cc₁ cs₁ sc₁ =>
  cases s₂ with | mk ph₂ E₂ bid₂ rem₂ inc₂ used₂ cur₂ st₂ cc₂ cs₂ sc₂ =>
  simp only at hph hE hbid hsc hrest
  subst hph; subst hE; subst hbid; subst hsc
  simp only [List.append_assoc] at hrest
  obtain ⟨hremE, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hinc, hrest⟩ := encodeFinInc_append_inj hrest
  obtain ⟨husedE, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hcur, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hstE, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hccE, hrest⟩ := encodeList_append_inj hrest
  have hcsE : encodeCircuitList cs₁ = encodeCircuitList cs₂ := by
    have h' : encodeList (encodeCircuitList cs₁) ++ [] =
        encodeList (encodeCircuitList cs₂) ++ [] := by simpa using hrest
    exact (encodeList_append_inj h').1
  have hrem : rem₁ = rem₂ := encodeWeightedEdgeList_injective hremE
  have hused : used₁ = used₂ := by
    have h' : encodeFinFun (fun i : Fin E₁ ↦ encodeBool (used₁ i)) ++ [] =
        encodeFinFun (fun i : Fin E₁ ↦ encodeBool (used₂ i)) ++ [] := by simpa using husedE
    have hf := (encodeFinFun_append_inj h').1
    exact funext fun i ↦ encodeBool_injective (congrFun hf i)
  have hst : st₁ = st₂ := encodeHierStack_injective hstE
  have hcc : cc₁ = cc₂ := encodeIdEdgeList_injective hccE
  have hcs : cs₁ = cs₂ := encodeCircuitList_injective hcsE
  subst hrem; subst hinc; subst hused; subst hcur; subst hst; subst hcc; subst hcs
  rfl

/-- Exact word length of `encodeHierholzerState s`. -/
theorem length_encodeHierholzerState {n : ℕ} (s : HierholzerState n) :
    (encodeHierholzerState s).length =
      3 * s.remBuild.length + 3 * (∑ v : Fin n, (s.inc v).length) + s.numE + 2 * n +
        5 * s.stack.length + 4 * s.curCircuit.length +
        4 * (s.circuits.map fun c ↦ c.2.length).sum + 2 * s.circuits.length + 9 := by
  simp only [encodeHierholzerState, List.length_append, List.length_cons, List.length_nil,
    length_encodeList, length_encodeWeightedEdgeList, length_encodeFinInc, length_encodeFinFun,
    length_encodeHierStack, length_encodeIdEdgeList, length_encodeCircuitList]
  omega

/-- Pure in-memory Word-RAM `StepMachine` (`query := .none`) implementing linear-time,
linear-space iterative Hierholzer decomposition of an explicit sparse weighted multigraph into
non-empty component circuits (`main.tex` Sections 2 & 3). -/
@[expose]
def hierholzerMachine (n : ℕ) :
    StepMachine n (List (WeightedEdge n)) (List (Fin n × List (IdEdge n))) where
  State := HierholzerState n
  encode := encodeHierholzerState
  encode_injective := encodeHierholzerState_injective
  init edges :=
    { phase := 0
      numE := edges.length
      buildId := 0
      remBuild := edges
      inc := fun _ ↦ []
      used := fun _ ↦ false
      cursor := fun _ ↦ 0
      stack := []
      curCircuit := []
      circuits := []
      scanV := 0 }
  isHalted s := decide (s.phase = 1) && s.stack.isEmpty && decide (n ≤ s.scanV)
  query _ := .none
  transition s _ :=
    if s.phase = 0 then
      match s.remBuild with
      | [] => ({ s with phase := 1 }, none)
      | (a, b, w) :: rest =>
        if a = b then
          ({ s with
            buildId := s.buildId + 1,
            remBuild := rest,
            inc := Function.update s.inc a ((s.buildId, a, w) :: s.inc a) }, none)
        else
          let inc1 := Function.update s.inc a ((s.buildId, b, w) :: s.inc a)
          let inc2 := Function.update inc1 b ((s.buildId, a, w) :: inc1 b)
          ({ s with buildId := s.buildId + 1, remBuild := rest, inc := inc2 }, none)
    else
      match s.stack with
      | [] =>
        if hv : s.scanV < n then
          let v : Fin n := ⟨s.scanV, hv⟩
          if hcur : s.cursor v < (s.inc v).length then
            let entry := (s.inc v)[s.cursor v]'hcur
            let cur' := Function.update s.cursor v (s.cursor v + 1)
            if he : entry.1 < s.numE then
              let eid : Fin s.numE := ⟨entry.1, he⟩
              if s.used eid then
                ({ s with cursor := cur' }, none)
              else
                ({ s with
                  used := Function.update s.used eid true,
                  cursor := cur',
                  stack := [(entry.2.1, some (v, entry.1, entry.2.2)), (v, none)],
                  curCircuit := [] }, none)
            else ({ s with cursor := cur' }, none)
          else
            ({ s with scanV := s.scanV + 1 }, none)
        else (s, none)
      | (v, incOpt) :: rest =>
        if hcur : s.cursor v < (s.inc v).length then
          let entry := (s.inc v)[s.cursor v]'hcur
          let cur' := Function.update s.cursor v (s.cursor v + 1)
          if he : entry.1 < s.numE then
            let eid : Fin s.numE := ⟨entry.1, he⟩
            if s.used eid then
              ({ s with cursor := cur' }, none)
            else
              ({ s with
                used := Function.update s.used eid true,
                cursor := cur',
                stack := (entry.2.1, some (v, entry.1, entry.2.2)) :: (v, incOpt) :: rest }, none)
          else ({ s with cursor := cur' }, none)
        else
          match incOpt with
          | some (prevV, eid, wt) =>
            ({ s with
              stack := rest,
              curCircuit := (prevV, v, eid, wt) :: s.curCircuit }, none)
          | none =>
            ({ s with
              stack := [],
              curCircuit := [],
              circuits := (v, s.curCircuit) :: s.circuits }, none)
  result s := s.circuits

/-- Oriented edge list stored along the active Hierholzer stack from bottom (`sStart`) to top. -/
private def stackWalk {n : ℕ} : List (Fin n × Option (Fin n × ℕ × ℕ)) → List (IdEdge n)
  | [] => []
  | (_, none) :: _ => []
  | (v, some (p, eid, wt)) :: rest => stackWalk rest ++ [(p, v, eid, wt)]

/-- All edge IDs currently accounted for in `stack`, `curCircuit`, and completed `circuits`. -/
private def allUsedIds {n : ℕ} (s : HierholzerState n) : List ℕ :=
  idEdgeIds (stackWalk s.stack) ++ idEdgeIds s.curCircuit ++
    (s.circuits.flatMap fun c ↦ idEdgeIds c.2)

/-- All oriented plain edges currently accounted for in `stack`, `curCircuit`, and `circuits`. -/
private def allUsedEdges {n : ℕ} (s : HierholzerState n) : List (Fin n × Fin n) :=
  stripIdWeights (stackWalk s.stack) ++ stripIdWeights s.curCircuit ++
    (s.circuits.flatMap fun c ↦ stripIdWeights c.2)

private def hierMeasure {n : ℕ} (s : HierholzerState n) : ℕ :=
  (n - s.scanV) +
    (∑ v : Fin n, ((s.inc v).length - s.cursor v)) +
    2 * (Finset.univ.filter fun e : Fin s.numE ↦ s.used e = false).card +
    s.stack.length

/-- Inductive well-formedness of a non-empty Hierholzer stack from bottom vertex `sStart` to top
vertex `top`. -/
private inductive ValidHierStack {n : ℕ} (sStart : Fin n) :
    List (Fin n × Option (Fin n × ℕ × ℕ)) → Fin n → Prop
  | base : ValidHierStack sStart [(sStart, none)] sStart
  | push {v w : Fin n} {eid wt : ℕ} {rest : List (Fin n × Option (Fin n × ℕ × ℕ))} :
      ValidHierStack sStart rest v →
      ValidHierStack sStart ((w, some (v, eid, wt)) :: rest) w

private theorem ValidHierStack.walk {n : ℕ} {sStart top : Fin n}
    {st : List (Fin n × Option (Fin n × ℕ × ℕ))}
    (h : ValidHierStack sStart st top) :
    IsValidWalk (stripIdWeights (stackWalk st)) sStart top := by
  induction h with
  | base =>
    rw [stackWalk, stripIdWeights_nil]
    exact IsValidWalk.nil sStart
  | @push v w eid wt rest _ ih =>
    simp only [stackWalk, stripIdWeights_append, stripIdWeights_cons, stripIdWeights_nil]
    exact ih.append (IsValidWalk.cons (IsValidWalk.nil w))

private theorem ValidHierStack.length_eq {n : ℕ} {sStart top : Fin n}
    {st : List (Fin n × Option (Fin n × ℕ × ℕ))}
    (h : ValidHierStack sStart st top) :
    st.length = (stackWalk st).length + 1 := by
  induction h with
  | base => rfl
  | @push v w eid wt rest _ ih =>
    simp only [List.length_cons, stackWalk, List.length_append, List.length_nil, ih]

private theorem ValidHierStack.head_eq {n : ℕ} {sStart top v : Fin n}
    {io : Option (Fin n × ℕ × ℕ)} {rest : List (Fin n × Option (Fin n × ℕ × ℕ))}
    (h : ValidHierStack sStart ((v, io) :: rest) top) :
    top = v := by
  cases h <;> rfl

/-- Main Phase-1 invariant of `hierholzerMachine n` on an even sparse multigraph `edges`. -/
private structure HierInv {n : ℕ} (edges : List (WeightedEdge n)) (s : HierholzerState n) : Prop
    where
  phase_eq : s.phase = 1
  numE_eq : s.numE = edges.length
  remBuild_eq : s.remBuild = []
  inc_eq : s.inc = buildInc edges
  scanV_le : s.scanV ≤ n
  cursor_le : ∀ v : Fin n, s.cursor v ≤ (s.inc v).length
  used_nodup : (allUsedIds s).Nodup
  used_iff : ∀ e : Fin s.numE, s.used e = true ↔ e.val ∈ allUsedIds s
  idEdge_valid : ∀ e : IdEdge n,
    (e ∈ stackWalk s.stack ∨ e ∈ s.curCircuit ∨ ∃ c ∈ s.circuits, e ∈ c.2) →
    ∃ hk : e.2.2.1 < edges.length,
      s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
      e.2.2.2 = (edges[e.2.2.1]'hk).2.2
  circuits_valid : ∀ c ∈ s.circuits, c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1
  stack_inv :
    (s.stack = [] ∧ s.curCircuit = []) ∨
    ∃ sStart top curStart : Fin n,
      ValidHierStack sStart s.stack top ∧
      IsValidWalk (stripIdWeights s.curCircuit) curStart sStart ∧
      0 < (stackWalk s.stack).length + s.curCircuit.length
  cursor_used : ∀ (v : Fin n) (k : ℕ) (hk : k < s.cursor v),
    let entry := (s.inc v)[k]'(lt_of_lt_of_le hk (cursor_le v))
    ∃ he : entry.1 < s.numE, s.used ⟨entry.1, he⟩ = true
  scanned_done : ∀ v : Fin n, v.val < s.scanV → s.cursor v = (s.inc v).length
  curCircuit_exhausted : ∀ e ∈ s.curCircuit, s.cursor e.2.1 = (s.inc e.2.1).length
  circuits_exhausted : ∀ c ∈ s.circuits, ∀ u ∈ walkVertices c.1 (stripIdWeights c.2),
    s.cursor u = (s.inc u).length
  circuits_disjoint : s.circuits.Pairwise fun c₁ c₂ ↦
    ∀ u, u ∈ walkVertices c₁.1 (stripIdWeights c₁.2) →
      u ∉ walkVertices c₂.1 (stripIdWeights c₂.2)
  active_disjoint : ∀ c ∈ s.circuits, ∀ u ∈ walkVertices c.1 (stripIdWeights c.2),
    (∀ e ∈ stackWalk s.stack, e.1 ≠ u ∧ e.2.1 ≠ u) ∧
    (∀ e ∈ s.curCircuit, e.1 ≠ u ∧ e.2.1 ≠ u)

private theorem cursor_done_update {n : ℕ} {s : HierholzerState n} {v u : Fin n}
    (hcur : s.cursor v < (s.inc v).length) (hdone : s.cursor u = (s.inc u).length) :
    Function.update s.cursor v (s.cursor v + 1) u = (s.inc u).length := by
  have huv : u ≠ v := fun hEq ↦ by rw [hEq] at hdone; omega
  rw [Function.update_of_ne huv]
  exact hdone

private theorem unused_edge_endpoints_ne {n : ℕ} {edges : List (WeightedEdge n)}
    {s : HierholzerState n} (inv : HierInv edges s) {v w : Fin n} {k : ℕ}
    (hk : k < edges.length) (hcur : s.cursor v < (s.inc v).length)
    (hsym : s(v, w) = s((edges[k]'hk).1, (edges[k]'hk).2.1))
    (heLt : k < s.numE) (hused : s.used ⟨k, heLt⟩ ≠ true)
    {c : Fin n × List (IdEdge n)} (hc : c ∈ s.circuits)
    {u : Fin n} (hu : u ∈ walkVertices c.1 (stripIdWeights c.2)) :
    v ≠ u ∧ w ≠ u := by
  have hdone : s.cursor u = (s.inc u).length := inv.circuits_exhausted c hc u hu
  refine ⟨fun hEq ↦ by rw [hEq] at hcur; omega, fun hEq ↦ ?_⟩
  subst hEq
  have hmem : w = (edges[k]'hk).1 ∨ w = (edges[k]'hk).2.1 := by
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr h2
    · exact Or.inl h2
  obtain ⟨hm1, hm2⟩ := (buildIncAux_spec 0 edges (fun _ ↦ [])).2.2 k hk
  have hmemInc : ∃ e ∈ s.inc w, e.1 = k := by
    rw [inv.inc_eq, buildInc_eq]
    rcases hmem with h1 | h2
    · exact ⟨(0 + k, (edges[k]'hk).2.1, (edges[k]'hk).2.2), h1 ▸ hm1, by simp⟩
    · exact ⟨(0 + k, (edges[k]'hk).1, (edges[k]'hk).2.2), h2 ▸ hm2, by simp⟩
  obtain ⟨ent, hentMem, hentId⟩ := hmemInc
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hentMem
  have hidx' : idx < s.cursor w := hdone ▸ hidx
  obtain ⟨he0, hu0⟩ := inv.cursor_used w idx hidx'
  simp only [hget, hentId] at he0 hu0
  exact hused hu0

private theorem edgeListDegree_allUsed_eq_of_cursor_done {n : ℕ} (edges : List (WeightedEdge n))
    (s : HierholzerState n) (inv : HierInv edges s) {v : Fin n}
    (hdone : s.cursor v = (s.inc v).length) :
    edgeListDegree (allUsedEdges s) v = edgeListDegree (stripWeights edges) v := by
  -- Every edge `k < edges.length` incident to `v` appears in `buildInc edges v`, hence has
  -- `s.used ⟨k, _⟩ = true`, hence `k ∈ allUsedIds s`!
  -- And `allUsedIds s` is `Nodup`, with each `e ∈ allUsedEdges` corresponding to a unique `k`.
  have hinc_spec := buildIncAux_spec 0 edges (fun _ ↦ [])
  have hcov : ∀ k : ℕ, ∀ hk : k < edges.length,
      (edges[k]'hk).1 = v ∨ (edges[k]'hk).2.1 = v → k ∈ allUsedIds s := by
    intro k hk hvInc
    obtain ⟨hm1, hm2⟩ := hinc_spec.2.2 k hk
    have hmemInc : ∃ e ∈ s.inc v, e.1 = k := by
      rw [inv.inc_eq, buildInc_eq]
      rcases hvInc with h1 | h2
      · exact ⟨(0 + k, (edges[k]'hk).2.1, (edges[k]'hk).2.2), h1 ▸ hm1, by simp⟩
      · exact ⟨(0 + k, (edges[k]'hk).1, (edges[k]'hk).2.2), h2 ▸ hm2, by simp⟩
    obtain ⟨entry, hentMem, hentId⟩ := hmemInc
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hentMem
    have hidx' : idx < s.cursor v := by rw [hdone]; exact hidx
    obtain ⟨he, hused⟩ := inv.cursor_used v idx hidx'
    simp only [hget, hentId] at he hused
    exact (inv.used_iff ⟨k, he⟩).mp hused
  -- Compare `edgeListDegree` by counting `(if a = v then 1 else 0) + (if b = v then 1 else 0)`
  -- over all `IdEdge`s vs over `List.finRange edges.length`.
  let contrib : Fin n × Fin n → ℕ := fun e ↦ (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)
  have hdegEq : ∀ l : List (Fin n × Fin n), edgeListDegree l v = (l.map contrib).sum := by
    intro l
    induction l with
    | nil => simp [edgeListDegree_nil]
    | cons e t ih =>
      rcases e with ⟨a, b⟩
      rw [edgeListDegree_cons, ih, List.map_cons, List.sum_cons]
      simp only [contrib]; omega
  let idList : List (IdEdge n) :=
    stackWalk s.stack ++ s.curCircuit ++ (s.circuits.flatMap fun c ↦ c.2)
  have hallEdges : allUsedEdges s = stripIdWeights idList := by
    simp only [allUsedEdges, idList, stripIdWeights_append]
    congr 1
    induction s.circuits with
    | nil => simp [stripIdWeights_nil]
    | cons c cs ih => simp only [List.flatMap_cons, stripIdWeights_append, ih]
  have hallIds : allUsedIds s = idEdgeIds idList := by
    simp only [allUsedIds, idList, idEdgeIds_append]
    congr 1
    induction s.circuits with
    | nil => simp [idEdgeIds_nil]
    | cons c cs ih => simp only [List.flatMap_cons, idEdgeIds_append, ih]
  have hcontribSym : ∀ a b c d : Fin n, s(a, b) = s(c, d) → contrib (a, b) = contrib (c, d) := by
    intro a b c d hsym
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [contrib]; omega
  -- Map `idList` to `Fin edges.length` via `eid`, covering every `v`-incident `k`.
  have hvalidId : ∀ e ∈ idList,
      ∃ hk : e.2.2.1 < edges.length,
        contrib (e.1, e.2.1) = contrib ((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) := by
    intro e he
    have he' : e ∈ stackWalk s.stack ∨ e ∈ s.curCircuit ∨ ∃ c ∈ s.circuits, e ∈ c.2 := by
      simp only [idList, List.mem_append, List.mem_flatMap] at he
      rcases he with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    obtain ⟨hk, hsym, _⟩ := inv.idEdge_valid e he'
    exact ⟨hk, hcontribSym _ _ _ _ hsym⟩
  have hsumId : (stripIdWeights idList |>.map contrib).sum =
      ∑ k ∈ (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds idList),
        contrib ((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1) := by
    have hndIds : (idEdgeIds idList).Nodup := hallIds ▸ inv.used_nodup
    have haux : ∀ (l : List (IdEdge n)),
        (∀ e ∈ l, ∃ hk : e.2.2.1 < edges.length,
          contrib (e.1, e.2.1) =
            contrib ((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1)) →
        (idEdgeIds l).Nodup →
        (stripIdWeights l |>.map contrib).sum =
          ∑ k ∈ (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds l),
            contrib ((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons e rest ih =>
        intro hvalidL hndL
        rw [idEdgeIds_cons, List.nodup_cons] at hndL
        obtain ⟨hk, hce⟩ := hvalidL e List.mem_cons_self
        let k₀ : Fin edges.length := ⟨e.2.2.1, hk⟩
        have hnotMem :
            k₀ ∉ Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds rest := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]
          exact hndL.1
        have hfiltEq : (Finset.univ.filter fun k : Fin edges.length ↦
            k.val ∈ idEdgeIds (e :: rest)) =
            insert k₀ (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds rest) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idEdgeIds_cons, List.mem_cons,
            Finset.mem_insert, k₀]
          constructor
          · rintro (hEq | hR)
            · exact Or.inl (Fin.ext hEq)
            · exact Or.inr hR
          · rintro (rfl | hR)
            · exact Or.inl rfl
            · exact Or.inr hR
        rw [stripIdWeights_cons, List.map_cons, List.sum_cons, hfiltEq,
          Finset.sum_insert hnotMem,
          ← ih (fun x hx ↦ hvalidL x (List.mem_cons_of_mem e hx)) hndL.2, hce]
    exact haux idList hvalidId hndIds
  have hsumAll : (stripWeights edges |>.map contrib).sum =
      ∑ k : Fin edges.length, contrib ((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1) := by
    have hofFn : edges = List.ofFn (fun k : Fin edges.length ↦ edges[k.val]'k.isLt) :=
      List.ext_getElem (by simp) (fun i hi _ ↦ by simp)
    conv_lhs => rw [hofFn]
    rw [stripWeights_ofFn, List.map_ofFn]
    have hsumOfFn : ∀ {m : ℕ} (g : Fin m → ℕ), (List.ofFn g).sum = ∑ i : Fin m, g i := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro g; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
    rw [hsumOfFn]
    rfl
  rw [hdegEq, hdegEq, hallEdges, hsumId, hsumAll]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkNot ↦ ?_
  have hnotIn : k.val ∉ allUsedIds s := by
    rw [hallIds]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hkNot
  have h1 : (edges[k.val]'k.isLt).1 ≠ v := fun hEq ↦ hnotIn (hcov k.val k.isLt (Or.inl hEq))
  have h2 : (edges[k.val]'k.isLt).2.1 ≠ v := fun hEq ↦ hnotIn (hcov k.val k.isLt (Or.inr hEq))
  simp [contrib, h1, h2]

private theorem hier_step_sim {n : ℕ} (edges : List (WeightedEdge n))
    (heven : ∀ v : Fin n, Even (edgeListDegree (stripWeights edges) v))
    {s : HierholzerState n} (inv : HierInv edges s)
    (hnot : (hierholzerMachine n).isHalted s = false) :
    let tr := (hierholzerMachine n).transition s 0
    tr.2 = none ∧ HierInv edges tr.1 ∧ hierMeasure tr.1 < hierMeasure s := by
  have hph : s.phase = 1 := inv.phase_eq
  have hne0 : s.phase ≠ 0 := by omega
  have hinc_spec := buildIncAux_spec 0 edges (fun _ ↦ [])
  cases hst : s.stack with
  | nil =>
    have hscLt : s.scanV < n := by
      simp only [hierholzerMachine, hph, decide_true, Bool.true_and, hst, List.isEmpty_nil,
        decide_eq_false_iff_not, not_le] at hnot
      exact hnot
    let v : Fin n := ⟨s.scanV, hscLt⟩
    by_cases hcur : s.cursor v < (s.inc v).length
    · let entry := (s.inc v)[s.cursor v]'hcur
      have hentMem : entry ∈ buildInc edges v := by
        rw [← inv.inc_eq]; exact List.getElem_mem hcur
      have hentInfo : ∃ k : ℕ, ∃ hk : k < edges.length,
          entry.1 = k ∧ entry.2.2 = (edges[k]'hk).2.2 ∧
          s(v, entry.2.1) = s((edges[k]'hk).1, (edges[k]'hk).2.1) := by
        rw [buildInc_eq] at hentMem
        rcases hinc_spec.2.1 v entry hentMem with h0 | ⟨k, hk, h1, h2, h3⟩
        · exact (List.not_mem_nil h0).elim
        · exact ⟨k, hk, by omega, h2, h3⟩
      obtain ⟨k, hk, hkEq, hwtEq, hsymEq⟩ := hentInfo
      have heLt : entry.1 < s.numE := by rw [inv.numE_eq, hkEq]; exact hk
      let eid : Fin s.numE := ⟨entry.1, heLt⟩
      let cur' := Function.update s.cursor v (s.cursor v + 1)
      have hcurDec := sum_sub_update_succ s.inc s.cursor hcur
      have hcurLe' : ∀ w : Fin n, cur' w ≤ (s.inc w).length := fun w ↦ by
        dsimp only [cur']
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hwv]; exact inv.cursor_le w
      by_cases hused : s.used eid = true
      · have htr : (hierholzerMachine n).transition s 0 = ({ s with cursor := cur' }, none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_left hscLt]
          dsimp only [v, entry, eid, cur'] at hcur heLt hused ⊢
          simp only [dite_eq_left hcur, dite_eq_left heLt, ite_eq_left hused]
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := hcurLe'
              used_nodup := inv.used_nodup
              used_iff := inv.used_iff
              idEdge_valid := inv.idEdge_valid
              circuits_valid := inv.circuits_valid
              stack_inv := inv.stack_inv
              cursor_used := fun w idx hidx ↦ by
                by_cases hwv : w = v
                · subst w
                  simp only [cur', Function.update_self] at hidx
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hEq
                  · exact inv.cursor_used v idx hlt
                  · subst hEq; exact ⟨heLt, hused⟩
                · simp only [cur', Function.update_of_ne hwv] at hidx
                  exact inv.cursor_used w idx hidx
              scanned_done := fun w hw ↦ by
                dsimp only [cur']
                have hwv : w ≠ v := fun hEq ↦ by rw [hEq] at hw; exact Nat.lt_irrefl _ hw
                rw [Function.update_of_ne hwv]; exact inv.scanned_done w hw
              curCircuit_exhausted := fun e he ↦
                cursor_done_update hcur (inv.curCircuit_exhausted e he)
              circuits_exhausted := fun c hc u hu ↦
                cursor_done_update hcur (inv.circuits_exhausted c hc u hu)
              circuits_disjoint := inv.circuits_disjoint
              active_disjoint := inv.active_disjoint }
        · simp only [hierMeasure]; dsimp only [cur']; omega
      · have husedF : s.used eid = false := Bool.eq_false_iff.mpr hused
        have heidNot : entry.1 ∉ allUsedIds s := fun hm ↦
          hused ((inv.used_iff eid).mpr hm)
        let s' : HierholzerState n :=
          { s with
            used := Function.update s.used eid true,
            cursor := cur',
            stack := [(entry.2.1, some (v, entry.1, entry.2.2)), (v, none)],
            curCircuit := [] }
        have htr : (hierholzerMachine n).transition s 0 = (s', none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_left hscLt]
          dsimp only [v, entry, eid, cur', s'] at hcur heLt hused ⊢
          simp only [dite_eq_left hcur, dite_eq_left heLt, ite_eq_right hused]
        have hccNil : s.curCircuit = [] := by
          rcases inv.stack_inv with ⟨_, hcc⟩ | ⟨_, _, _, hv, _, _⟩
          · exact hcc
          · rw [hst] at hv; exact nomatch hv
        have hsw' : stackWalk s'.stack = [(v, entry.2.1, entry.1, entry.2.2)] := by rfl
        have hall' : allUsedIds s' = entry.1 :: allUsedIds s := by
          simp only [allUsedIds, s', idEdgeIds_cons, idEdgeIds_nil, hst, stackWalk, hccNil,
            List.nil_append, List.cons_append]
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := hcurLe'
              used_nodup := by rw [hall']; exact List.nodup_cons.mpr ⟨heidNot, inv.used_nodup⟩
              used_iff := fun e ↦ by
                rw [hall', List.mem_cons]
                by_cases hee : e = eid
                · subst hee; simp [s', Function.update_self, eid]
                · have hneVal : e.val ≠ entry.1 := fun hEq ↦ hee (Fin.ext hEq)
                  simp [s', Function.update_of_ne hee, inv.used_iff e, hneVal]
              idEdge_valid := fun e he ↦ by
                rcases he with h1 | h2 | h3
                · rw [hsw', List.mem_singleton] at h1; subst h1
                  refine ⟨hkEq.symm ▸ hk, ?_, ?_⟩
                  · simpa [hkEq] using hsymEq
                  · simpa [hkEq] using hwtEq
                · exact (List.not_mem_nil h2).elim
                · exact inv.idEdge_valid e (Or.inr (Or.inr h3))
              circuits_valid := inv.circuits_valid
              stack_inv := Or.inr ⟨v, entry.2.1, v, ValidHierStack.push ValidHierStack.base,
                by simp only [s', stripIdWeights_nil]; exact IsValidWalk.nil v,
                by simp [s', stackWalk]⟩
              cursor_used := fun w idx hidx ↦ by
                by_cases hwv : w = v
                · subst hwv
                  simp only [s', cur', Function.update_self] at hidx
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hEq
                  · obtain ⟨he0, hu0⟩ := inv.cursor_used v idx hlt
                    refine ⟨he0, ?_⟩
                    by_cases h0 : (⟨((s.inc v)[idx]'(lt_of_lt_of_le hlt (inv.cursor_le v))).1,
                        he0⟩ : Fin s.numE) = eid
                    · simp [s', h0, Function.update_self]
                    · simp [s', Function.update_of_ne h0, hu0]
                  · subst hEq
                    refine ⟨heLt, ?_⟩
                    dsimp only [s', entry, eid]
                    rw [Function.update_self]
                · simp only [s', cur', Function.update_of_ne hwv] at hidx
                  obtain ⟨he0, hu0⟩ := inv.cursor_used w idx hidx
                  refine ⟨he0, ?_⟩
                  by_cases h0 : (⟨((s.inc w)[idx]'(lt_of_lt_of_le hidx (inv.cursor_le w))).1,
                      he0⟩ : Fin s.numE) = eid
                  · simp [s', h0, Function.update_self]
                  · simp [s', Function.update_of_ne h0, hu0]
              scanned_done := fun w hw ↦ by
                dsimp only [s', cur']
                have hwv : w ≠ v := fun hEq ↦ by rw [hEq] at hw; exact Nat.lt_irrefl _ hw
                rw [Function.update_of_ne hwv]; exact inv.scanned_done w hw
              curCircuit_exhausted := fun _ he ↦ (List.not_mem_nil he).elim
              circuits_exhausted := fun c hc u hu ↦
                cursor_done_update hcur (inv.circuits_exhausted c hc u hu)
              circuits_disjoint := inv.circuits_disjoint
              active_disjoint := fun c hc u hu ↦ by
                refine ⟨fun e he ↦ ?_, fun _ he ↦ (List.not_mem_nil he).elim⟩
                rw [hsw', List.mem_singleton] at he; subst he
                exact unused_edge_endpoints_ne inv hk hcur hsymEq (hkEq ▸ heLt)
                  (by simpa [hkEq, eid] using hused) hc hu }
        · simp only [hierMeasure, s', hst, List.length_cons, List.length_nil]
          have hcard := card_filter_update_true s.used husedF
          dsimp only [cur', eid] at hcard ⊢
          omega
    · have hcurEq : s.cursor v = (s.inc v).length := le_antisymm (inv.cursor_le v) (not_lt.mp hcur)
      have htr :
          (hierholzerMachine n).transition s 0 = ({ s with scanV := s.scanV + 1 }, none) := by
        simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_left hscLt]
        dsimp only [v] at hcur
        rw [dite_eq_right hcur]
      rw [htr]
      refine ⟨rfl, ?_, ?_⟩
      · refine
          { phase_eq := inv.phase_eq
            numE_eq := inv.numE_eq
            remBuild_eq := inv.remBuild_eq
            inc_eq := inv.inc_eq
            scanV_le := hscLt
            cursor_le := inv.cursor_le
            used_nodup := inv.used_nodup
            used_iff := inv.used_iff
            idEdge_valid := inv.idEdge_valid
            circuits_valid := inv.circuits_valid
            stack_inv := inv.stack_inv
            cursor_used := inv.cursor_used
            scanned_done := fun w hw ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | hEq
              · exact inv.scanned_done w hlt
              · have hwv : w = v := Fin.ext hEq
                exact hwv ▸ hcurEq
            curCircuit_exhausted := inv.curCircuit_exhausted
            circuits_exhausted := inv.circuits_exhausted
            circuits_disjoint := inv.circuits_disjoint
            active_disjoint := inv.active_disjoint }
      · simp only [hierMeasure]; omega
  | cons frame rest =>
    rcases frame with ⟨v, incOpt⟩
    obtain ⟨sStart, top, curStart, hvs, hWcc, hpos⟩ : ∃ sStart top curStart,
        ValidHierStack sStart s.stack top ∧
        IsValidWalk (stripIdWeights s.curCircuit) curStart sStart ∧
        0 < (stackWalk s.stack).length + s.curCircuit.length := by
      rcases inv.stack_inv with ⟨hnil, _⟩ | hok
      · rw [hst] at hnil; cases hnil
      · exact hok
    have htopEq : top = v := (hst ▸ hvs).head_eq
    subst top
    by_cases hcur : s.cursor v < (s.inc v).length
    · let entry := (s.inc v)[s.cursor v]'hcur
      have hentMem : entry ∈ buildInc edges v := by
        rw [← inv.inc_eq]; exact List.getElem_mem hcur
      have hentInfo : ∃ k : ℕ, ∃ hk : k < edges.length,
          entry.1 = k ∧ entry.2.2 = (edges[k]'hk).2.2 ∧
          s(v, entry.2.1) = s((edges[k]'hk).1, (edges[k]'hk).2.1) := by
        rw [buildInc_eq] at hentMem
        rcases hinc_spec.2.1 v entry hentMem with h0 | ⟨k, hk, h1, h2, h3⟩
        · exact (List.not_mem_nil h0).elim
        · exact ⟨k, hk, by omega, h2, h3⟩
      obtain ⟨k, hk, hkEq, hwtEq, hsymEq⟩ := hentInfo
      have heLt : entry.1 < s.numE := by rw [inv.numE_eq, hkEq]; exact hk
      let eid : Fin s.numE := ⟨entry.1, heLt⟩
      let cur' := Function.update s.cursor v (s.cursor v + 1)
      have hcurDec := sum_sub_update_succ s.inc s.cursor hcur
      have hcurLe' : ∀ w : Fin n, cur' w ≤ (s.inc w).length := fun w ↦ by
        dsimp only [cur']
        by_cases hwv : w = v
        · subst hwv; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hwv]; exact inv.cursor_le w
      by_cases hused : s.used eid = true
      · have htr : (hierholzerMachine n).transition s 0 = ({ s with cursor := cur' }, none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_left hcur]
          dsimp only [entry, eid, cur'] at heLt hused ⊢
          simp only [dite_eq_left heLt, ite_eq_left hused]
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := hcurLe'
              used_nodup := inv.used_nodup
              used_iff := inv.used_iff
              idEdge_valid := inv.idEdge_valid
              circuits_valid := inv.circuits_valid
              stack_inv := inv.stack_inv
              cursor_used := fun w idx hidx ↦ by
                by_cases hwv : w = v
                · subst w
                  simp only [cur', Function.update_self] at hidx
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hEq
                  · exact inv.cursor_used v idx hlt
                  · subst hEq; exact ⟨heLt, hused⟩
                · simp only [cur', Function.update_of_ne hwv] at hidx
                  exact inv.cursor_used w idx hidx
              scanned_done := fun w hw ↦ by
                dsimp only [cur']
                have hdone := inv.scanned_done w hw
                by_cases hwv : w = v
                · subst hwv; omega
                · rw [Function.update_of_ne hwv]; exact hdone
              curCircuit_exhausted := fun e he ↦
                cursor_done_update hcur (inv.curCircuit_exhausted e he)
              circuits_exhausted := fun c hc u hu ↦
                cursor_done_update hcur (inv.circuits_exhausted c hc u hu)
              circuits_disjoint := inv.circuits_disjoint
              active_disjoint := inv.active_disjoint }
        · simp only [hierMeasure]; dsimp only [cur']; omega
      · have husedF : s.used eid = false := Bool.eq_false_iff.mpr hused
        have heidNot : entry.1 ∉ allUsedIds s := fun hm ↦
          hused ((inv.used_iff eid).mpr hm)
        let s' : HierholzerState n :=
          { s with
            used := Function.update s.used eid true,
            cursor := cur',
            stack := (entry.2.1, some (v, entry.1, entry.2.2)) :: (v, incOpt) :: rest }
        have htr : (hierholzerMachine n).transition s 0 = (s', none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_left hcur]
          dsimp only [entry, eid, cur', s'] at heLt hused ⊢
          simp only [dite_eq_left heLt, ite_eq_right hused]
        have hsw' : stackWalk s'.stack =
            stackWalk s.stack ++ [(v, entry.2.1, entry.1, entry.2.2)] := by
          simp only [s', stackWalk, hst]
        have hperm : (allUsedIds s').Perm (entry.1 :: allUsedIds s) := by
          simp only [allUsedIds, s', hsw', idEdgeIds_append, idEdgeIds_cons, idEdgeIds_nil,
            List.append_assoc, List.nil_append, List.cons_append]
          have h1 : (idEdgeIds (stackWalk s.stack) ++ entry.1 ::
              (idEdgeIds s.curCircuit ++ s.circuits.flatMap fun c ↦ idEdgeIds c.2)).Perm
              (entry.1 :: (idEdgeIds (stackWalk s.stack) ++
                (idEdgeIds s.curCircuit ++ s.circuits.flatMap fun c ↦ idEdgeIds c.2))) :=
            List.perm_middle
          simpa only [List.append_assoc] using h1
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := hcurLe'
              used_nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨heidNot, inv.used_nodup⟩)
              used_iff := fun e ↦ by
                rw [hperm.mem_iff, List.mem_cons]
                by_cases hee : e = eid
                · subst hee; simp [s', Function.update_self, eid]
                · have hneVal : e.val ≠ entry.1 := fun hEq ↦ hee (Fin.ext hEq)
                  simp [s', Function.update_of_ne hee, inv.used_iff e, hneVal]
              idEdge_valid := fun e he ↦ by
                rcases he with h1 | h2 | h3
                · rw [hsw', List.mem_append, List.mem_singleton] at h1
                  rcases h1 with h1' | rfl
                  · exact inv.idEdge_valid e (Or.inl h1')
                  · refine ⟨hkEq.symm ▸ hk, ?_, ?_⟩
                    · simpa [hkEq] using hsymEq
                    · simpa [hkEq] using hwtEq
                · exact inv.idEdge_valid e (Or.inr (Or.inl h2))
                · exact inv.idEdge_valid e (Or.inr (Or.inr h3))
              circuits_valid := inv.circuits_valid
              stack_inv := Or.inr ⟨sStart, entry.2.1, curStart,
                ValidHierStack.push (hst ▸ hvs), hWcc,
                by dsimp only; rw [hsw', List.length_append, List.length_singleton]; omega⟩
              cursor_used := fun w idx hidx ↦ by
                by_cases hwv : w = v
                · subst w
                  simp only [s', cur', Function.update_self] at hidx
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hEq
                  · obtain ⟨he0, hu0⟩ := inv.cursor_used v idx hlt
                    refine ⟨he0, ?_⟩
                    by_cases h0 : (⟨((s.inc v)[idx]'(lt_of_lt_of_le hlt (inv.cursor_le v))).1,
                        he0⟩ : Fin s.numE) = eid
                    · simp [s', h0, Function.update_self]
                    · simp [s', Function.update_of_ne h0, hu0]
                  · subst hEq
                    refine ⟨heLt, ?_⟩
                    dsimp only [s', entry, eid]
                    rw [Function.update_self]
                · simp only [s', cur', Function.update_of_ne hwv] at hidx
                  obtain ⟨he0, hu0⟩ := inv.cursor_used w idx hidx
                  refine ⟨he0, ?_⟩
                  by_cases h0 : (⟨((s.inc w)[idx]'(lt_of_lt_of_le hidx (inv.cursor_le w))).1,
                      he0⟩ : Fin s.numE) = eid
                  · simp [s', h0, Function.update_self]
                  · simp [s', Function.update_of_ne h0, hu0]
              scanned_done := fun w hw ↦ by
                dsimp only [s', cur']
                have hdone := inv.scanned_done w hw
                by_cases hwv : w = v
                · subst hwv; omega
                · rw [Function.update_of_ne hwv]; exact hdone
              curCircuit_exhausted := fun e he ↦
                cursor_done_update hcur (inv.curCircuit_exhausted e he)
              circuits_exhausted := fun c hc u hu ↦
                cursor_done_update hcur (inv.circuits_exhausted c hc u hu)
              circuits_disjoint := inv.circuits_disjoint
              active_disjoint := fun c hc u hu ↦ by
                obtain ⟨h1, h2⟩ := inv.active_disjoint c hc u hu
                refine ⟨fun e he ↦ ?_, h2⟩
                rw [hsw', List.mem_append, List.mem_singleton] at he
                rcases he with he' | rfl
                · exact h1 e he'
                · exact unused_edge_endpoints_ne inv hk hcur hsymEq (hkEq ▸ heLt)
                    (by simpa [hkEq, eid] using hused) hc hu }
        · simp only [hierMeasure, s', hst, List.length_cons]
          have hcard := card_filter_update_true s.used husedF
          dsimp only [cur', eid] at hcard ⊢
          omega
    · have hcurEq : s.cursor v = (s.inc v).length := le_antisymm (inv.cursor_le v) (not_lt.mp hcur)
      have hWst : IsValidWalk (stripIdWeights (stackWalk s.stack)) sStart v := hvs.walk
      have hdegEven : Even (edgeListDegree (allUsedEdges s) v) := by
        rw [edgeListDegree_allUsed_eq_of_cursor_done edges s inv hcurEq]
        exact heven v
      have hcircEven : Even (edgeListDegree (s.circuits.flatMap fun c ↦ stripIdWeights c.2) v) := by
        have haux : ∀ cs : List (Fin n × List (IdEdge n)),
            (∀ c ∈ cs, IsValidWalk (stripIdWeights c.2) c.1 c.1) →
            Even (edgeListDegree (cs.flatMap fun c ↦ stripIdWeights c.2) v) := by
          intro cs hcs
          induction cs with
          | nil => rw [List.flatMap_nil, edgeListDegree_nil]; exact Even.zero
          | cons c t ih =>
            rw [List.flatMap_cons, edgeListDegree_append]
            exact (hcs c List.mem_cons_self).even_edgeListDegree v |>.add
              (ih fun x hx ↦ hcs x (List.mem_cons_of_mem c hx))
        exact haux s.circuits fun c hc ↦ (inv.circuits_valid c hc).2
      have hconcatWalk :
          IsValidWalk (stripIdWeights s.curCircuit ++ stripIdWeights (stackWalk s.stack))
            curStart v := hWcc.append hWst
      have hmod := hconcatWalk.edgeListDegree_mod_two v
      have hcurStartEq : curStart = v := by
        have hallDeg : edgeListDegree (allUsedEdges s) v =
            edgeListDegree (stripIdWeights s.curCircuit ++ stripIdWeights (stackWalk s.stack)) v +
            edgeListDegree (s.circuits.flatMap fun c ↦ stripIdWeights c.2) v := by
          simp only [allUsedEdges, edgeListDegree_append]
          omega
        rw [hallDeg] at hdegEven
        obtain ⟨a, ha⟩ := hdegEven
        obtain ⟨b, hb⟩ := hcircEven
        by_contra hne
        rw [ite_eq_right hne, ite_eq_left rfl] at hmod
        omega
      subst curStart
      have hvs' : ValidHierStack sStart ((v, incOpt) :: rest) v := hst ▸ hvs
      cases hvs' with
      | base =>
        have hccNe : s.curCircuit ≠ [] := by
          intro hnil
          simp only [hst, stackWalk, hnil, List.length_nil] at hpos
          omega
        let s' : HierholzerState n :=
          { s with stack := [], curCircuit := [], circuits := (v, s.curCircuit) :: s.circuits }
        have htr : (hierholzerMachine n).transition s 0 = (s', none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_right hcur]; rfl
        have hallEq : allUsedIds s' = allUsedIds s := by
          simp only [allUsedIds, s', hst, stackWalk, idEdgeIds_nil, List.nil_append,
            List.flatMap_cons]
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := inv.cursor_le
              used_nodup := hallEq ▸ inv.used_nodup
              used_iff := fun e ↦ hallEq ▸ inv.used_iff e
              idEdge_valid := fun e he ↦ by
                rcases he with h1 | h2 | ⟨c, hc, hec⟩
                · exact (List.not_mem_nil h1).elim
                · exact (List.not_mem_nil h2).elim
                · rcases List.mem_cons.mp hc with rfl | hc'
                  · exact inv.idEdge_valid e (Or.inr (Or.inl hec))
                  · exact inv.idEdge_valid e (Or.inr (Or.inr ⟨c, hc', hec⟩))
              circuits_valid := fun c hc ↦ by
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact ⟨hccNe, hWcc⟩
                · exact inv.circuits_valid c hc'
              stack_inv := Or.inl ⟨rfl, rfl⟩
              cursor_used := inv.cursor_used
              scanned_done := inv.scanned_done
              curCircuit_exhausted := fun _ he ↦ (List.not_mem_nil he).elim
              circuits_exhausted := fun c hc u hu ↦ by
                rcases List.mem_cons.mp hc with rfl | hc'
                · rcases mem_walkVertices_imp_eq_or_snd hWcc hu with rfl | ⟨e, he, h2⟩
                  · exact hcurEq
                  · rw [mem_stripIdWeights_iff] at he
                    obtain ⟨e', he', rfl⟩ := he
                    exact h2 ▸ inv.curCircuit_exhausted e' he'
                · exact inv.circuits_exhausted c hc' u hu
              circuits_disjoint := List.pairwise_cons.mpr ⟨fun c' hc' u huNew huOld ↦ by
                have hneW : stripIdWeights s.curCircuit ≠ [] := by
                  intro h0; exact hccNe (List.eq_nil_of_length_eq_zero (by
                    rw [← length_stripIdWeights, h0]; rfl))
                obtain ⟨e, he, hend⟩ := mem_walkVertices_imp_endpoint hWcc hneW huNew
                rw [mem_stripIdWeights_iff] at he
                obtain ⟨e', he', rfl⟩ := he
                obtain ⟨hne1, hne2⟩ := (inv.active_disjoint c' hc' u huOld).2 e' he'
                exact hend.elim hne1 hne2, inv.circuits_disjoint⟩
              active_disjoint := fun _ _ _ _ ↦
                ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim⟩ }
        · simp only [hierMeasure, s', hst, List.length_nil, List.length_singleton]; omega
      | @push prevV _ eidVal wtVal _ hvRest =>
        let s' : HierholzerState n :=
          { s with stack := rest, curCircuit := (prevV, v, eidVal, wtVal) :: s.curCircuit }
        have htr : (hierholzerMachine n).transition s 0 = (s', none) := by
          simp only [hierholzerMachine, ite_eq_right hne0, hst, dite_eq_right hcur]; rfl
        have hsw : stackWalk s.stack = stackWalk rest ++ [(prevV, v, eidVal, wtVal)] := by
          simp only [hst, stackWalk]
        have hallEq : allUsedIds s' = allUsedIds s := by
          simp only [allUsedIds, s', hsw, idEdgeIds_append, idEdgeIds_cons, idEdgeIds_nil,
            List.append_assoc, List.singleton_append]
        rw [htr]
        refine ⟨rfl, ?_, ?_⟩
        · refine
            { phase_eq := inv.phase_eq
              numE_eq := inv.numE_eq
              remBuild_eq := inv.remBuild_eq
              inc_eq := inv.inc_eq
              scanV_le := inv.scanV_le
              cursor_le := inv.cursor_le
              used_nodup := hallEq ▸ inv.used_nodup
              used_iff := fun e ↦ hallEq ▸ inv.used_iff e
              idEdge_valid := fun e he ↦ by
                rcases he with h1 | h2 | h3
                · exact inv.idEdge_valid e (Or.inl (by rw [hsw]; exact List.mem_append_left _ h1))
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact inv.idEdge_valid _ (Or.inl (by rw [hsw]; simp))
                  · exact inv.idEdge_valid e (Or.inr (Or.inl h2'))
                · exact inv.idEdge_valid e (Or.inr (Or.inr h3))
              circuits_valid := inv.circuits_valid
              stack_inv := Or.inr ⟨sStart, prevV, prevV, hvRest,
                by dsimp only [s']; rw [stripIdWeights_cons]; exact IsValidWalk.cons hWcc,
                by simp only [s', List.length_cons]; omega⟩
              cursor_used := inv.cursor_used
              scanned_done := inv.scanned_done
              curCircuit_exhausted := fun e he ↦ by
                rcases List.mem_cons.mp he with rfl | he'
                · exact hcurEq
                · exact inv.curCircuit_exhausted e he'
              circuits_exhausted := inv.circuits_exhausted
              circuits_disjoint := inv.circuits_disjoint
              active_disjoint := fun c hc u hu ↦ by
                obtain ⟨h1, h2⟩ := inv.active_disjoint c hc u hu
                refine ⟨fun e he ↦ h1 e (by rw [hsw]; exact List.mem_append_left _ he),
                  fun e he ↦ ?_⟩
                rcases List.mem_cons.mp he with rfl | he'
                · exact h1 _ (by rw [hsw]; simp)
                · exact h2 e he' }
        · simp only [hierMeasure, s', hst, List.length_cons]; omega

private theorem circuits_length_le_sum {n : ℕ} (cs : List (Fin n × List (IdEdge n)))
    (hne : ∀ c ∈ cs, c.2 ≠ []) :
    cs.length ≤ (cs.map fun c ↦ c.2.length).sum ∧
    (cs.flatMap fun c ↦ idEdgeIds c.2).length = (cs.map fun c ↦ c.2.length).sum := by
  induction cs with
  | nil => exact ⟨le_refl 0, rfl⟩
  | cons c rest ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx ↦ hne x (List.mem_cons_of_mem c hx)
    have hpos : 0 < c.2.length := List.length_pos_iff.mpr (hne c List.mem_cons_self)
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    · simp only [List.flatMap_cons, List.length_append, length_idEdgeIds,
        List.map_cons, List.sum_cons, h2]

private theorem hier_wordSize_le {n : ℕ} (edges : List (WeightedEdge n))
    {s : HierholzerState n} (inv : HierInv edges s) :
    (hierholzerMachine n).wordSize s ≤ 13 * edges.length + 2 * n + 14 := by
  change (encodeHierholzerState s).length ≤ 13 * edges.length + 2 * n + 14
  rw [length_encodeHierholzerState, inv.remBuild_eq, inv.numE_eq, List.length_nil]
  have hincSum : (∑ v : Fin n, (s.inc v).length) ≤ 2 * edges.length := by
    rw [inv.inc_eq, buildInc_eq]
    simpa using (buildIncAux_spec 0 edges (fun _ ↦ [])).1
  have hallLen : (allUsedIds s).length ≤ edges.length := by
    rw [← List.toFinset_card_of_nodup inv.used_nodup]
    have hsub : (allUsedIds s).toFinset ⊆ Finset.range edges.length := by
      intro x hx
      have hx' := List.mem_toFinset.mp hx
      simp only [allUsedIds, List.mem_append, List.mem_flatMap, mem_idEdgeIds_iff] at hx'
      refine Finset.mem_range.mpr ?_
      rcases hx' with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨c, hc, e, he, rfl⟩
      · exact (inv.idEdge_valid e (Or.inl he)).1
      · exact (inv.idEdge_valid e (Or.inr (Or.inl he))).1
      · exact (inv.idEdge_valid e (Or.inr (Or.inr ⟨c, hc, he⟩))).1
    exact le_trans (Finset.card_le_card hsub) (by simp)
  obtain ⟨hcsLe, hcsFlat⟩ :=
    circuits_length_le_sum s.circuits fun c hc ↦ (inv.circuits_valid c hc).1
  have hstackLe : s.stack.length ≤ (stackWalk s.stack).length + 1 := by
    rcases inv.stack_inv with ⟨hnil, _⟩ | ⟨_, _, _, hvs, _, _⟩
    · rw [hnil]; simp
    · rw [hvs.length_eq]
  have hallDecomp : (allUsedIds s).length =
      (stackWalk s.stack).length + s.curCircuit.length +
        (s.circuits.map fun c ↦ c.2.length).sum := by
    simp only [allUsedIds, List.length_append, length_idEdgeIds, hcsFlat]
  omega

private theorem hier_phase0_run {n : ℕ} (G : AdjArrayGraph n) (E : ℕ) :
    ∀ (rem : List (WeightedEdge n)) (bid : ℕ) (inc : Fin n → List (IncEntry n)),
      let s0 : HierholzerState n :=
        { phase := 0, numE := E, buildId := bid, remBuild := rem, inc := inc,
          used := fun _ ↦ false, cursor := fun _ ↦ 0, stack := [], curCircuit := [],
          circuits := [], scanV := 0 }
      let s1 : HierholzerState n :=
        { s0 with
          phase := 1,
          buildId := bid + rem.length,
          remBuild := [],
          inc := buildIncAux bid rem inc }
      (hierholzerMachine n).run G (rem.length + 1) s0 = (s1, []) ∧
      ∀ t ≤ rem.length + 1,
        (hierholzerMachine n).wordSize ((hierholzerMachine n).run G t s0).1 ≤
          3 * (∑ v : Fin n, (inc v).length) + 6 * rem.length + E + 2 * n + 9 := by
  intro rem
  induction rem with
  | nil =>
    intro bid inc
    let s0 : HierholzerState n :=
      { phase := 0, numE := E, buildId := bid, remBuild := [], inc := inc,
        used := fun _ ↦ false, cursor := fun _ ↦ 0, stack := [], curCircuit := [],
        circuits := [], scanV := 0 }
    let s1 : HierholzerState n := { s0 with phase := 1 }
    have hnot : (hierholzerMachine n).isHalted s0 = false := by simp [hierholzerMachine, s0]
    have hstep : (hierholzerMachine n).transition s0
        (G.answer ((hierholzerMachine n).query s0)) = (s1, none) := by
      simp [hierholzerMachine, s0, s1]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change (s1, []) = _
      simp only [s1, s0, buildIncAux_nil]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · change (encodeHierholzerState s0).length ≤ _
        rw [length_encodeHierholzerState]
        simp only [s0, List.length_nil, List.map_nil, List.sum_nil]
        omega
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change (encodeHierholzerState s1).length ≤ _
        rw [length_encodeHierholzerState]
        simp only [s1, s0, List.length_nil, List.map_nil, List.sum_nil]
        omega
  | cons ed rest ih =>
    intro bid inc
    rcases ed with ⟨a, b, w⟩
    let s0 : HierholzerState n :=
      { phase := 0, numE := E, buildId := bid, remBuild := (a, b, w) :: rest, inc := inc,
        used := fun _ ↦ false, cursor := fun _ ↦ 0, stack := [], curCircuit := [],
        circuits := [], scanV := 0 }
    have hnot : (hierholzerMachine n).isHalted s0 = false := by simp [hierholzerMachine, s0]
    let inc' : Fin n → List (IncEntry n) :=
      if a = b then Function.update inc a ((bid, a, w) :: inc a)
      else Function.update (Function.update inc a ((bid, b, w) :: inc a)) b
        ((bid, a, w) :: (Function.update inc a ((bid, b, w) :: inc a)) b)
    have hsumLe : (∑ v : Fin n, (inc' v).length) ≤ (∑ v : Fin n, (inc v).length) + 2 := by
      have hupd : ∀ (f : Fin n → List (IncEntry n)) (x : Fin n) (e : IncEntry n),
          (∑ v : Fin n, (Function.update f x (e :: f x) v).length) =
            (∑ v : Fin n, (f v).length) + 1 := by
        intro f x e
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun v ↦ (f v).length) (Finset.mem_univ x)]
        have hr : (∑ v ∈ Finset.univ.erase x, (Function.update f x (e :: f x) v).length) =
            ∑ v ∈ Finset.univ.erase x, (f v).length :=
          Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        rw [hr, Function.update_self, List.length_cons]; omega
      simp only [inc']
      split_ifs
      · rw [hupd]; omega
      · rw [hupd, hupd]
    let sMid : HierholzerState n :=
      { s0 with buildId := bid + 1, remBuild := rest, inc := inc' }
    have hstep : (hierholzerMachine n).transition s0
        (G.answer ((hierholzerMachine n).query s0)) = (sMid, none) := by
      simp only [hierholzerMachine, s0, sMid, inc']
      split_ifs <;> rfl
    have hbuildEq : buildIncAux bid ((a, b, w) :: rest) inc =
        buildIncAux (bid + 1) rest inc' := by
      rw [buildIncAux_cons]
      simp only [inc']
      split_ifs <;> rfl
    obtain ⟨hrunR, hspR⟩ := ih (bid + 1) inc'
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
        hstep]
      dsimp only
      rw [hrunR]
      dsimp only [sMid, s0]
      simp only [hbuildEq, Nat.add_assoc, Nat.add_comm 1 rest.length]
      rfl
    · cases t with
      | zero =>
        change (encodeHierholzerState s0).length ≤ _
        rw [length_encodeHierholzerState]
        simp only [s0, List.length_cons, List.length_nil, List.map_nil, List.sum_nil]
        omega
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        have h1 := hspR t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [sMid, s0] at h1 ⊢
        simp only [List.length_cons]
        omega

private theorem hier_phase1_run {n : ℕ} (G : AdjArrayGraph n) (edges : List (WeightedEdge n))
    (heven : ∀ v : Fin n, Even (edgeListDegree (stripWeights edges) v)) :
    ∀ (m : ℕ) (s : HierholzerState n), HierInv edges s → hierMeasure s ≤ m →
      ∃ t ≤ m, ∃ sf : HierholzerState n,
        (hierholzerMachine n).run G t s = (sf, []) ∧
        (hierholzerMachine n).isHalted sf = true ∧
        HierInv edges sf ∧
        ∀ t' ≤ t, HierInv edges ((hierholzerMachine n).run G t' s).1 := by
  intro m
  induction m with
  | zero =>
    intro s inv hm
    by_cases hh : (hierholzerMachine n).isHalted s = true
    · exact ⟨0, le_refl 0, s, rfl, hh, inv,
        fun t' ht' ↦ by rw [Nat.eq_zero_of_le_zero ht']; exact inv⟩
    · have hnot : (hierholzerMachine n).isHalted s = false := Bool.eq_false_iff.mpr hh
      have hlt := (hier_step_sim edges heven inv hnot).2.2
      omega
  | succ m ih =>
    intro s inv hm
    by_cases hh : (hierholzerMachine n).isHalted s = true
    · exact ⟨0, Nat.zero_le _, s, rfl, hh, inv,
        fun t' ht' ↦ by rw [Nat.eq_zero_of_le_zero ht']; exact inv⟩
    · have hnot : (hierholzerMachine n).isHalted s = false := Bool.eq_false_iff.mpr hh
      obtain ⟨hout, hinv', hlt⟩ := hier_step_sim edges heven inv hnot
      have hq : G.answer ((hierholzerMachine n).query s) = 0 := G.answer_none
      let s' := ((hierholzerMachine n).transition s 0).1
      have hstep : (hierholzerMachine n).transition s
          (G.answer ((hierholzerMachine n).query s)) = (s', none) := by
        rw [hq]; exact Prod.ext rfl hout
      obtain ⟨t, htLe, sf, hrun', hhalt', hinvF, hall'⟩ := ih s' hinv' (by dsimp only [s']; omega)
      refine ⟨t + 1, Nat.succ_le_succ htLe, sf, ?_, hhalt', hinvF, fun t' ht' ↦ ?_⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact hrun'
      · cases t' with
        | zero => exact inv
        | succ t'' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact hall' t'' (Nat.le_of_succ_le_succ ht')

/-- **Linear-Time Iterative Hierholzer Execution Theorem**: on any even sparse weighted multigraph
`edges` with `edges.length ≤ B_E`, `hierholzerMachine n` executes in at most `5 * B_E + n + 1`
steps and `13 * B_E + 2 * n + 14` words of working memory (with zero graph oracle queries and zero
output emissions), partitioning the edge indices `0 .. edges.length - 1` into pairwise edge-disjoint
non-empty valid closed trails preserving exact endpoints and multiplicity weights. -/
theorem hierholzerMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (edges : List (WeightedEdge n)) (B_E : ℕ) (hB : edges.length ≤ B_E)
    (heven : ∀ v : Fin n, Even (edgeListDegree (stripWeights edges) v)) :
    ∃ sf : HierholzerState n,
      (hierholzerMachine n).ExecutesWithin G edges
        (5 * B_E + n + 1) (13 * B_E + 2 * n + 14) sf [] ∧
      (∀ c ∈ (hierholzerMachine n).result sf,
        c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1) ∧
      (((hierholzerMachine n).result sf).flatMap fun c ↦ idEdgeIds c.2).Perm
        (List.range edges.length) ∧
      (∀ c ∈ (hierholzerMachine n).result sf, ∀ e ∈ c.2,
        ∃ hk : e.2.2.1 < edges.length,
          s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
          e.2.2.2 = (edges[e.2.2.1]'hk).2.2) ∧
      ((hierholzerMachine n).result sf).Pairwise fun c₁ c₂ ↦
        ∀ u, u ∈ walkVertices c₁.1 (stripIdWeights c₁.2) →
          u ∉ walkVertices c₂.1 (stripIdWeights c₂.2) := by
  obtain ⟨hrun0, hsp0⟩ := hier_phase0_run G edges.length edges 0 (fun _ ↦ [])
  let s1 : HierholzerState n :=
    { phase := 1, numE := edges.length, buildId := edges.length, remBuild := [],
      inc := buildInc edges, used := fun _ ↦ false, cursor := fun _ ↦ 0,
      stack := [], curCircuit := [], circuits := [], scanV := 0 }
  have hrun0' : (hierholzerMachine n).run G (edges.length + 1)
      ((hierholzerMachine n).init edges) = (s1, []) := by
    simpa [hierholzerMachine, s1, buildInc_eq] using hrun0
  have hinv1 : HierInv edges s1 :=
    { phase_eq := by rfl
      numE_eq := rfl
      remBuild_eq := rfl
      inc_eq := rfl
      scanV_le := Nat.zero_le n
      cursor_le := fun _ ↦ Nat.zero_le _
      used_nodup := by simp [allUsedIds, s1, stackWalk, idEdgeIds_nil]
      used_iff := fun _ ↦ by simp [s1, allUsedIds, stackWalk]
      idEdge_valid := fun _ h ↦ by
        rcases h with h1 | h2 | ⟨_, hc, _⟩
        · exact (List.not_mem_nil h1).elim
        · exact (List.not_mem_nil h2).elim
        · exact (List.not_mem_nil hc).elim
      circuits_valid := fun _ hc ↦ (List.not_mem_nil hc).elim
      stack_inv := Or.inl ⟨rfl, rfl⟩
      cursor_used := fun _ _ hk ↦ (Nat.not_lt_zero _ hk).elim
      scanned_done := fun _ hv ↦ (Nat.not_lt_zero _ hv).elim
      curCircuit_exhausted := fun _ h ↦ (List.not_mem_nil h).elim
      circuits_exhausted := fun _ h ↦ (List.not_mem_nil h).elim
      circuits_disjoint := List.Pairwise.nil
      active_disjoint := fun _ h ↦ (List.not_mem_nil h).elim }
  have hmeas1 : hierMeasure s1 ≤ n + 4 * edges.length := by
    have hincSum : (∑ v : Fin n, (buildInc edges v).length) ≤ 2 * edges.length := by
      rw [buildInc_eq]
      simpa using (buildIncAux_spec 0 edges (fun _ ↦ [])).1
    have hcard : (Finset.univ.filter fun e : Fin s1.numE ↦ s1.used e = false).card =
        edges.length := by
      simp [s1]
    simp only [hierMeasure]
    rw [hcard]
    simp only [s1, Nat.sub_zero, List.length_nil, add_zero]
    omega
  obtain ⟨t1, ht1Le, sf, hrun1, hhaltF, hinvF, hall1⟩ :=
    hier_phase1_run G edges heven (n + 4 * edges.length) s1 hinv1 hmeas1
  have hrunTot : (hierholzerMachine n).run G (edges.length + 1 + t1)
      ((hierholzerMachine n).init edges) = (sf, []) := by
    rw [StepMachine.run_add, hrun0']
    dsimp only
    rw [hrun1, List.nil_append]
    rfl
  have hspaceTot : ∀ t ≤ edges.length + 1 + t1,
      (hierholzerMachine n).wordSize
        ((hierholzerMachine n).run G t ((hierholzerMachine n).init edges)).1 ≤
      13 * B_E + 2 * n + 14 := by
    intro t ht
    by_cases h1 : t ≤ edges.length + 1
    · have h0 := hsp0 t h1
      simp only [List.length_nil, Finset.sum_const_zero, mul_zero, zero_add] at h0
      exact le_trans h0 (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show edges.length + 1 ≤ t by omega)
      rw [StepMachine.run_add, hrun0']
      dsimp only
      exact le_trans (hier_wordSize_le edges (hall1 d (by omega))) (by omega)
  have hexec : (hierholzerMachine n).ExecutesWithin G edges
      (5 * B_E + n + 1) (13 * B_E + 2 * n + 14) sf [] :=
    (StepMachine.ExecutesWithin.mk hrunTot hhaltF hspaceTot).mono (by omega) (le_refl _)
  have hstNil : sf.stack = [] := by
    simp only [hierholzerMachine, Bool.and_eq_true, List.isEmpty_iff] at hhaltF
    exact hhaltF.1.2
  have hscEq : sf.scanV = n := by
    simp only [hierholzerMachine, Bool.and_eq_true, decide_eq_true_eq] at hhaltF
    exact le_antisymm hinvF.scanV_le hhaltF.2
  have hccNil : sf.curCircuit = [] := by
    rcases hinvF.stack_inv with ⟨_, hcc⟩ | ⟨_, _, _, hv, _, _⟩
    · exact hcc
    · rw [hstNil] at hv; exact nomatch hv
  have hallEq : allUsedIds sf = sf.circuits.flatMap fun c ↦ idEdgeIds c.2 := by
    simp [allUsedIds, hstNil, stackWalk, hccNil]
  have hperm : (sf.circuits.flatMap fun c ↦ idEdgeIds c.2).Perm (List.range edges.length) := by
    refine (List.perm_ext_iff_of_nodup (hallEq ▸ hinvF.used_nodup) List.nodup_range).mpr ?_
    intro x
    rw [List.mem_range, ← hallEq]
    constructor
    · intro hx
      rw [hallEq, List.mem_flatMap] at hx
      obtain ⟨c, hc, hx'⟩ := hx
      rw [mem_idEdgeIds_iff] at hx'
      obtain ⟨e, he, rfl⟩ := hx'
      exact (hinvF.idEdge_valid e (Or.inr (Or.inr ⟨c, hc, he⟩))).1
    · intro hx
      let v : Fin n := (edges[x]'hx).1
      have hdone : sf.cursor v = (sf.inc v).length :=
        hinvF.scanned_done v (by rw [hscEq]; exact v.isLt)
      have hmemInc : (x, (edges[x]'hx).2.1, (edges[x]'hx).2.2) ∈ sf.inc v := by
        rw [hinvF.inc_eq, buildInc_eq]
        simpa [v] using ((buildIncAux_spec 0 edges (fun _ ↦ [])).2.2 x hx).1
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemInc
      have hidx' : idx < sf.cursor v := by rw [hdone]; exact hidx
      obtain ⟨he, hused⟩ := hinvF.cursor_used v idx hidx'
      simp only [hget] at he hused
      exact (hinvF.used_iff ⟨x, he⟩).mp hused
  refine ⟨sf, hexec, hinvF.circuits_valid, hperm, fun c hc e he ↦
    hinvF.idEdge_valid e (Or.inr (Or.inr ⟨c, hc, he⟩)), hinvF.circuits_disjoint⟩

end HierholzerMachine

end Papers.arxiv_2608_19081
