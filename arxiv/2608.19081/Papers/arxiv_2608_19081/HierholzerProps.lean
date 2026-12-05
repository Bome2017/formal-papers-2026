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

public import Papers.arxiv_2608_19081.SparseHierholzer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Hierholzer Conservation, Connected Single-Circuit Theorem, and First-Visit Splitting

This module derives the graph-theoretic consequences of `hierholzerMachine_executesWithin` and
implements the `O(n)`-time, `O(n)`-space first-visit vertex ordering and skeleton segmentation
machine used in `main.tex` Section 3.1 (and Section 4 for open Eulerian walks):

- `hierholzer_sum_eq`, `hierholzer_weightedEdgeCount_eq`, `hierholzer_edgeCount_eq`: exact
  conservation of undirected edge multiplicities and virtual-edge weights across the component
  circuits returned by `hierholzerMachine n`.
- `hierholzer_connected_single_circuit`: when the input sparse even multigraph is connected with
  `edges ≠ []`, `hierholzerMachine n` produces a single spanning Eulerian tour covering all edges
  and visiting every vertex.
- `openTrailExtractMachine`, `openTrailExtractMachine_executesWithin`: linear-time extraction of a
  spanning open Eulerian walk from `s` to `t` by rotating a closed circuit past a single dummy
  edge `(t, s)` and dropping it (for the Section 4 Eulerian-walk extension).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Multiplicity Conservation and Connected Single-Circuit Theorem -/

section HierholzerConsequences

private theorem sum_ofFn_eq {m : ℕ} (g : Fin m → ℕ) :
    (List.ofFn g).sum = ∑ i : Fin m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Any function of `(s(u, v), weight)` summed over all edges emitted by `hierholzerMachine`
matches the sum over the input edge list `edges`. -/
theorem hierholzer_sum_eq {n : ℕ} (edges : List (WeightedEdge n))
    (cs : List (Fin n × List (IdEdge n)))
    (hperm : (cs.flatMap fun c ↦ idEdgeIds c.2).Perm (List.range edges.length))
    (hmatch : ∀ c ∈ cs, ∀ e ∈ c.2,
      ∃ hk : e.2.2.1 < edges.length,
        s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
        e.2.2.2 = (edges[e.2.2.1]'hk).2.2)
    (f : Sym2 (Fin n) × ℕ → ℕ) :
    ((cs.flatMap fun c ↦ c.2).map fun e ↦ f (s(e.1, e.2.1), e.2.2.2)).sum =
      (edges.map fun e ↦ f (s(e.1, e.2.1), e.2.2)).sum := by
  let idList : List (IdEdge n) := cs.flatMap fun c ↦ c.2
  have hidsEq : idEdgeIds idList = cs.flatMap fun c ↦ idEdgeIds c.2 := by
    have haux : ∀ l : List (Fin n × List (IdEdge n)),
        idEdgeIds (l.flatMap fun c ↦ c.2) = l.flatMap fun c ↦ idEdgeIds c.2 := by
      intro l
      induction l with
      | nil => simp [idEdgeIds_nil]
      | cons c rest ih => rw [List.flatMap_cons, List.flatMap_cons, idEdgeIds_append, ih]
    exact haux cs
  have hnd : (idEdgeIds idList).Nodup := hidsEq ▸ hperm.nodup_iff.mpr List.nodup_range
  have hmemAll : ∀ k : Fin edges.length, k.val ∈ idEdgeIds idList := fun k ↦
    hidsEq ▸ hperm.mem_iff.mpr (List.mem_range.mpr k.isLt)
  have hval : ∀ e ∈ idList,
      ∃ hk : e.2.2.1 < edges.length,
        f (s(e.1, e.2.1), e.2.2.2) =
          f (s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1), (edges[e.2.2.1]'hk).2.2) := by
    intro e he
    rw [List.mem_flatMap] at he
    obtain ⟨c, hc, hec⟩ := he
    obtain ⟨hk, hsym, hwt⟩ := hmatch c hc e hec
    exact ⟨hk, by rw [hsym, hwt]⟩
  have hsumId : (idList.map fun e ↦ f (s(e.1, e.2.1), e.2.2.2)).sum =
      ∑ k ∈ (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds idList),
        f (s((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1), (edges[k.val]'k.isLt).2.2) := by
    have haux : ∀ (l : List (IdEdge n)), (idEdgeIds l).Nodup →
        (∀ e ∈ l, ∃ hk : e.2.2.1 < edges.length,
          f (s(e.1, e.2.1), e.2.2.2) =
            f (s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1), (edges[e.2.2.1]'hk).2.2)) →
        (l.map fun e ↦ f (s(e.1, e.2.1), e.2.2.2)).sum =
          ∑ k ∈ (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds l),
            f (s((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1),
              (edges[k.val]'k.isLt).2.2) := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons e rest ih =>
        intro hndL hvalL
        rw [idEdgeIds_cons, List.nodup_cons] at hndL
        obtain ⟨hk, hfe⟩ := hvalL e List.mem_cons_self
        let k₀ : Fin edges.length := ⟨e.2.2.1, hk⟩
        have hnotMem : k₀ ∉ Finset.univ.filter fun k : Fin edges.length ↦
            k.val ∈ idEdgeIds rest := by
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
        rw [List.map_cons, List.sum_cons, hfiltEq, Finset.sum_insert hnotMem,
          ← ih hndL.2 (fun x hx ↦ hvalL x (List.mem_cons_of_mem e hx)), hfe]
    exact haux idList hnd hval
  have hfiltUniv : (Finset.univ.filter fun k : Fin edges.length ↦ k.val ∈ idEdgeIds idList) =
      Finset.univ := by
    ext k; simp [hmemAll k]
  have hsumEdges : (edges.map fun e ↦ f (s(e.1, e.2.1), e.2.2)).sum =
      ∑ k : Fin edges.length,
        f (s((edges[k.val]'k.isLt).1, (edges[k.val]'k.isLt).2.1), (edges[k.val]'k.isLt).2.2) := by
    have hofFn : edges = List.ofFn fun k : Fin edges.length ↦ edges[k.val]'k.isLt :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    conv_lhs => rw [hofFn]
    rw [List.map_ofFn, sum_ofFn_eq]
    rfl
  change (idList.map fun e ↦ f (s(e.1, e.2.1), e.2.2.2)).sum = _
  rw [hsumId, hfiltUniv, hsumEdges]

/-- Exact conservation of `weightedEdgeCount` across `hierholzerMachine` output circuits. -/
theorem hierholzer_weightedEdgeCount_eq {n : ℕ} (edges : List (WeightedEdge n))
    (cs : List (Fin n × List (IdEdge n)))
    (hperm : (cs.flatMap fun c ↦ idEdgeIds c.2).Perm (List.range edges.length))
    (hmatch : ∀ c ∈ cs, ∀ e ∈ c.2,
      ∃ hk : e.2.2.1 < edges.length,
        s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
        e.2.2.2 = (edges[e.2.2.1]'hk).2.2)
    (x y : Fin n) :
    weightedEdgeCount (cs.flatMap fun c ↦ stripIds c.2) x y = weightedEdgeCount edges x y := by
  have hwSum : ∀ l : List (WeightedEdge n),
      weightedEdgeCount l x y =
        (l.map fun e ↦ if s(e.1, e.2.1) = s(x, y) then e.2.2 else 0).sum := by
    intro l
    induction l with
    | nil => simp [weightedEdgeCount_nil]
    | cons e t ih => rw [weightedEdgeCount_cons, List.map_cons, List.sum_cons, ih]
  have hflat : (cs.flatMap fun c ↦ stripIds c.2) = stripIds (cs.flatMap fun c ↦ c.2) := by
    have haux : ∀ l : List (Fin n × List (IdEdge n)),
        (l.flatMap fun c ↦ stripIds c.2) = stripIds (l.flatMap fun c ↦ c.2) := by
      intro l
      induction l with
      | nil => simp [stripIds_nil]
      | cons c rest ih => rw [List.flatMap_cons, List.flatMap_cons, stripIds_append, ih]
    exact haux cs
  have hmapId : ∀ l : List (IdEdge n),
      ((stripIds l).map fun e ↦ if s(e.1, e.2.1) = s(x, y) then e.2.2 else 0) =
        l.map fun e ↦ if s(e.1, e.2.1) = s(x, y) then e.2.2.2 else 0 := by
    intro l
    induction l with
    | nil => simp [stripIds_nil]
    | cons e t ih => simp only [stripIds_cons, List.map_cons, ih]
  rw [hflat, hwSum, hwSum, hmapId]
  exact hierholzer_sum_eq edges cs hperm hmatch fun p ↦ if p.1 = s(x, y) then p.2 else 0

/-- Exact conservation of unweighted `edgeCount` across `hierholzerMachine` output circuits. -/
theorem hierholzer_edgeCount_eq {n : ℕ} (edges : List (WeightedEdge n))
    (cs : List (Fin n × List (IdEdge n)))
    (hperm : (cs.flatMap fun c ↦ idEdgeIds c.2).Perm (List.range edges.length))
    (hmatch : ∀ c ∈ cs, ∀ e ∈ c.2,
      ∃ hk : e.2.2.1 < edges.length,
        s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
        e.2.2.2 = (edges[e.2.2.1]'hk).2.2)
    (x y : Fin n) :
    edgeCount (cs.flatMap fun c ↦ stripIdWeights c.2) x y =
      edgeCount (stripWeights edges) x y := by
  have heSum : ∀ l : List (Fin n × Fin n),
      edgeCount l x y = (l.map fun e ↦ if s(e.1, e.2) = s(x, y) then 1 else 0).sum := by
    intro l
    induction l with
    | nil => simp [edgeCount_nil]
    | cons e t ih => rw [edgeCount_cons, List.map_cons, List.sum_cons, ih]; omega
  have hflat : (cs.flatMap fun c ↦ stripIdWeights c.2) =
      stripIdWeights (cs.flatMap fun c ↦ c.2) := by
    have haux : ∀ l : List (Fin n × List (IdEdge n)),
        (l.flatMap fun c ↦ stripIdWeights c.2) = stripIdWeights (l.flatMap fun c ↦ c.2) := by
      intro l
      induction l with
      | nil => simp [stripIdWeights_nil]
      | cons c rest ih => rw [List.flatMap_cons, List.flatMap_cons, stripIdWeights_append, ih]
    exact haux cs
  have hmap1 : ∀ l : List (IdEdge n),
      ((stripIdWeights l).map fun e ↦ if s(e.1, e.2) = s(x, y) then 1 else 0) =
        l.map fun e ↦ if s(e.1, e.2.1) = s(x, y) then 1 else 0 := by
    intro l
    induction l with
    | nil => simp [stripIdWeights_nil]
    | cons e t ih => simp only [stripIdWeights_cons, List.map_cons, ih]
  have hmap2 : ∀ l : List (WeightedEdge n),
      ((stripWeights l).map fun e ↦ if s(e.1, e.2) = s(x, y) then 1 else 0) =
        l.map fun e ↦ if s(e.1, e.2.1) = s(x, y) then 1 else 0 := by
    intro l
    induction l with
    | nil => simp [stripWeights_nil]
    | cons e t ih => simp only [stripWeights_cons, List.map_cons, ih]
  rw [hflat, heSum, heSum, hmap1, hmap2]
  exact hierholzer_sum_eq edges cs hperm hmatch fun p ↦ if p.1 = s(x, y) then 1 else 0

/-- **Connected Single-Circuit Theorem**: on any non-empty connected sparse even multigraph,
`hierholzerMachine n` outputs a single spanning Eulerian tour covering every edge and every
vertex. -/
theorem hierholzer_connected_single_circuit {n : ℕ} (edges : List (WeightedEdge n))
    (hne : edges ≠ [])
    (hconn : (edgesToAdjArray (stripWeights edges)).toGraph.Connected)
    (cs : List (Fin n × List (IdEdge n)))
    (hvalid : ∀ c ∈ cs, c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1)
    (hperm : (cs.flatMap fun c ↦ idEdgeIds c.2).Perm (List.range edges.length))
    (hmatch : ∀ c ∈ cs, ∀ e ∈ c.2,
      ∃ hk : e.2.2.1 < edges.length,
        s(e.1, e.2.1) = s((edges[e.2.2.1]'hk).1, (edges[e.2.2.1]'hk).2.1) ∧
        e.2.2.2 = (edges[e.2.2.1]'hk).2.2)
    (hdisj : cs.Pairwise fun c₁ c₂ ↦
      ∀ u, u ∈ walkVertices c₁.1 (stripIdWeights c₁.2) →
        u ∉ walkVertices c₂.1 (stripIdWeights c₂.2)) :
    ∃ c : Fin n × List (IdEdge n),
      cs = [c] ∧ c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1 ∧
      (∀ v : Fin n, v ∈ walkVertices c.1 (stripIdWeights c.2)) ∧
      (∀ x y : Fin n, edgeCount (stripIdWeights c.2) x y = edgeCount (stripWeights edges) x y) ∧
      (∀ x y : Fin n, weightedEdgeCount (stripIds c.2) x y = weightedEdgeCount edges x y) := by
  cases cs with
  | nil =>
    have h0 := hperm.length_eq
    simp only [List.flatMap_nil, List.length_nil, List.length_range] at h0
    exact (hne (List.eq_nil_of_length_eq_zero h0.symm)).elim
  | cons c₁ rest =>
    rw [List.pairwise_cons] at hdisj
    have hspan : ∀ v : Fin n, v ∈ walkVertices c₁.1 (stripIdWeights c₁.2) := by
      intro v
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
        (hconn.reachable (x := c₁.1) (y := v) trivial trivial)
      have hwalkMem : ∀ {a b : Fin n} (p : (edgesToAdjArray (stripWeights edges)).toGraph.Walk a b),
          a ∈ walkVertices c₁.1 (stripIdWeights c₁.2) →
          b ∈ walkVertices c₁.1 (stripIdWeights c₁.2) := by
        intro a b p
        induction p with
        | nil => intro ha; exact ha
        | @cons x y z e hlink tail ih =>
          intro hx
          refine ih ?_
          rw [AdjArrayGraph.isLink_toGraph] at hlink
          have hpos : 0 < edgeCount (stripWeights edges) x y := by
            have hm := Nat.zero_lt_of_lt hlink.2
            rw [edgesToAdjArray_mult] at hm
            exact hm
          rw [← hierholzer_edgeCount_eq edges (c₁ :: rest) hperm hmatch x y] at hpos
          obtain ⟨ed, hedMem, hsym⟩ := (edgeCount_pos_iff _ x y).mp hpos
          rw [List.mem_flatMap] at hedMem
          obtain ⟨c, hcMem, hedC⟩ := hedMem
          obtain ⟨h1, h2⟩ := endpoints_mem_walkVertices (hvalid c hcMem).2 hedC
          have hxIn : x ∈ walkVertices c.1 (stripIdWeights c.2) := by
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact h1
            · exact h2
          have hyIn : y ∈ walkVertices c.1 (stripIdWeights c.2) := by
            rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact h2
            · exact h1
          rcases List.mem_cons.mp hcMem with rfl | hcRest
          · exact hyIn
          · exact (hdisj.1 c hcRest x hx hxIn).elim
      exact hwalkMem w (mem_walkVertices_self c₁.1 _)
    have hrestNil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c₂ _ =>
        exact (hdisj.1 c₂ List.mem_cons_self c₂.1 (hspan c₂.1) (mem_walkVertices_self c₂.1 _)).elim
    subst hrestNil
    refine ⟨c₁, rfl, (hvalid c₁ List.mem_cons_self).1, (hvalid c₁ List.mem_cons_self).2, hspan,
      fun x y ↦ ?_, fun x y ↦ ?_⟩
    · simpa using hierholzer_edgeCount_eq edges [c₁] hperm hmatch x y
    · simpa using hierholzer_weightedEdgeCount_eq edges [c₁] hperm hmatch x y

end HierholzerConsequences

/-! ### 2. Open-Trail Extraction by Rotating and Dropping a Dummy Edge (Section 4) -/

section OpenTrailExtraction

/-- Working-memory state for rotating a closed circuit past a single dummy edge with endpoints
`s(s, t)`, dropping that edge, and orienting the resulting open walk from `s` to `t`. -/
structure OpenExtractState (n : ℕ) where
  /-- Phase `0` = split around first edge with endpoints `{src, dst}`, `1` = reverse prefix,
  `2` = concatenate `suf ++ pre`, `3` = optionally reverse walk if oriented `dst → src`. -/
  phase : ℕ
  /-- Desired start vertex `s`. -/
  src : Fin n
  /-- Desired end vertex `t`. -/
  dst : Fin n
  /-- Remaining edges to scan in Phase 0. -/
  rem : List (Fin n × Fin n)
  /-- Prefix before the dummy edge (stored reversed in Phase 0, popped in Phase 1). -/
  revPre : List (Fin n × Fin n)
  /-- Forward prefix `pre` built in Phase 1. -/
  pre : List (Fin n × Fin n)
  /-- Suffix `suf` after the dummy edge (stored reversed then reversed in Phase 2). -/
  revSuf : List (Fin n × Fin n)
  /-- Assembled open walk. -/
  walk : List (Fin n × Fin n)
  /-- Whether the walk currently runs `dst → src` and needs reversal in Phase 3. -/
  needRev : Bool

/-- Prefix-free injective word serialization of `OpenExtractState n`. -/
def encodeOpenExtractState {n : ℕ} (st : OpenExtractState n) : List ℕ :=
  [st.phase, st.src.val, st.dst.val, encodeBool st.needRev] ++
    encodeList (encodeEdgeList st.rem) ++
    encodeList (encodeEdgeList st.revPre) ++
    encodeList (encodeEdgeList st.pre) ++
    encodeList (encodeEdgeList st.revSuf) ++
    encodeList (encodeEdgeList st.walk)

/-- `encodeOpenExtractState` is injective. -/
theorem encodeOpenExtractState_injective {n : ℕ} :
    Function.Injective (@encodeOpenExtractState n) := by
  intro s₁ s₂ h
  simp only [encodeOpenExtractState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hp, hs, hd, hnr, hrest⟩ := h
  cases s₁ with | mk p₁ src₁ dst₁ rem₁ rp₁ pre₁ rs₁ w₁ nr₁ =>
  cases s₂ with | mk p₂ src₂ dst₂ rem₂ rp₂ pre₂ rs₂ w₂ nr₂ =>
  simp only at hp hs hd hnr hrest
  have hsrc : src₁ = src₂ := Fin.ext hs
  have hdst : dst₁ = dst₂ := Fin.ext hd
  have hnr' : nr₁ = nr₂ := encodeBool_injective hnr
  subst hp; subst hsrc; subst hdst; subst hnr'
  simp only [List.append_assoc] at hrest
  obtain ⟨hrem, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hrp, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hpre, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hrs, hrest⟩ := encodeList_append_inj hrest
  have hw : encodeEdgeList w₁ = encodeEdgeList w₂ := by
    have h' : encodeList (encodeEdgeList w₁) ++ [] = encodeList (encodeEdgeList w₂) ++ [] := by
      simpa using hrest
    exact (encodeList_append_inj h').1
  rw [encodeEdgeList_injective hrem, encodeEdgeList_injective hrp, encodeEdgeList_injective hpre,
    encodeEdgeList_injective hrs, encodeEdgeList_injective hw]

/-- Exact word length of `encodeOpenExtractState`. -/
theorem length_encodeOpenExtractState {n : ℕ} (st : OpenExtractState n) :
    (encodeOpenExtractState st).length =
      2 * st.rem.length + 2 * st.revPre.length + 2 * st.pre.length +
        2 * st.revSuf.length + 2 * st.walk.length + 9 := by
  simp only [encodeOpenExtractState, List.length_append, List.length_cons, List.length_nil,
    length_encodeList, length_encodeEdgeList]
  omega

/-- Pure in-memory `StepMachine` (`query := .none`) rotating a closed circuit past one dummy edge
with endpoints `s(s, t)`, dropping it, and orienting the resulting spanning walk from `s` to `t`.
-/
@[expose]
def openTrailExtractMachine (n : ℕ) :
    StepMachine n (Fin n × Fin n × List (Fin n × Fin n)) (List (Fin n × Fin n)) where
  State := OpenExtractState n
  encode := encodeOpenExtractState
  encode_injective := encodeOpenExtractState_injective
  init inp :=
    { phase := 0, src := inp.1, dst := inp.2.1, rem := inp.2.2,
      revPre := [], pre := [], revSuf := [], walk := [], needRev := false }
  isHalted st := decide (st.phase = 5)
  query _ := .none
  transition st _ :=
    if st.phase = 0 then
      match st.rem with
      | [] => ({ st with phase := 1 }, none)
      | (a, b) :: rest =>
        if s(a, b) = s(st.src, st.dst) then
          ({ st with phase := 1, rem := rest, needRev := decide (b ≠ st.src) }, none)
        else
          ({ st with rem := rest, revPre := (a, b) :: st.revPre }, none)
    else if st.phase = 1 then
      match st.revPre with
      | [] => ({ st with phase := 2 }, none)
      | e :: rest => ({ st with revPre := rest, pre := e :: st.pre }, none)
    else if st.phase = 2 then
      match st.rem with
      | [] => ({ st with phase := 3, walk := st.pre }, none)
      | e :: rest => ({ st with rem := rest, revSuf := e :: st.revSuf }, none)
    else if st.phase = 3 then
      match st.revSuf with
      | e :: rest => ({ st with revSuf := rest, walk := e :: st.walk }, none)
      | [] =>
        if st.needRev then
          ({ st with phase := 4, rem := st.walk, walk := [] }, none)
        else
          ({ st with phase := 5 }, none)
    else if st.phase = 4 then
      match st.rem with
      | [] => ({ st with phase := 5 }, none)
      | (a, b) :: rest => ({ st with rem := rest, walk := (b, a) :: st.walk }, none)
    else (st, none)
  result st := st.walk

/-- Splitting a valid walk at an edge decomposes it into prefix and suffix walks. -/
theorem isValidWalk_split_edge {n : ℕ} {pre suf : List (Fin n × Fin n)} {s t a b : Fin n}
    (hw : IsValidWalk (pre ++ (a, b) :: suf) s t) :
    IsValidWalk pre s a ∧ IsValidWalk suf b t := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append] at hw
    cases hw with
    | cons hsuf => exact ⟨IsValidWalk.nil a, hsuf⟩
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [List.cons_append] at hw
    cases hw with
    | cons hrest =>
      obtain ⟨hpre, hsuf⟩ := ih hrest
      exact ⟨IsValidWalk.cons hpre, hsuf⟩

private theorem rev_append_run {n : ℕ} (G : AdjArrayGraph n) (src dst : Fin n) (nr : Bool)
    (pre : List (Fin n × Fin n)) :
    ∀ (revSuf acc : List (Fin n × Fin n)),
      let s0 : OpenExtractState n :=
        { phase := 3, src := src, dst := dst, rem := [], revPre := [], pre := pre,
          revSuf := revSuf, walk := acc, needRev := nr }
      (openTrailExtractMachine n).run G revSuf.length s0 =
        ({ s0 with revSuf := [], walk := revSuf.reverse ++ acc }, []) ∧
      ∀ t ≤ revSuf.length,
        let st := ((openTrailExtractMachine n).run G t s0).1
        st.rem = [] ∧ st.revPre = [] ∧ st.pre = pre ∧
          st.revSuf.length + st.walk.length = revSuf.length + acc.length := by
  intro revSuf
  induction revSuf with
  | nil =>
    intro acc
    refine ⟨rfl, fun t ht ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero ht]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro acc
    let s0 : OpenExtractState n :=
      { phase := 3, src := src, dst := dst, rem := [], revPre := [], pre := pre,
        revSuf := e :: rest, walk := acc, needRev := nr }
    have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
      simp [openTrailExtractMachine, s0]
    let s1 : OpenExtractState n := { s0 with revSuf := rest, walk := e :: acc }
    have hstep : (openTrailExtractMachine n).transition s0
        (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
      simp [openTrailExtractMachine, s0, s1]
    obtain ⟨hrun, hsp⟩ := ih (e :: acc)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      dsimp only
      rw [hrun]
      simp [List.reverse_cons, List.append_assoc]
    · cases t with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3, h4⟩ := hsp t' (Nat.le_of_succ_le_succ ht)
        dsimp only [s1, s0] at h1 h2 h3 h4 ⊢
        refine ⟨h1, h2, h3, ?_⟩
        simp only [List.length_cons] at h4 ⊢; omega

private theorem reverseWalk_nil {n : ℕ} : reverseWalk ([] : List (Fin n × Fin n)) = [] := by
  rfl

private theorem reverseWalk_cons {n : ℕ} (a b : Fin n) (rest : List (Fin n × Fin n)) :
    reverseWalk ((a, b) :: rest) = reverseWalk rest ++ [(b, a)] := by
  change (((a, b) :: rest).map fun e ↦ (e.2, e.1)).reverse =
    (rest.map fun e ↦ (e.2, e.1)).reverse ++ [(b, a)]
  simp

private theorem length_reverseWalk {n : ℕ} (l : List (Fin n × Fin n)) :
    (reverseWalk l).length = l.length := by
  change ((l.map fun e ↦ (e.2, e.1)).reverse).length = l.length
  simp

private theorem edgeCount_reverseWalk {n : ℕ} (l : List (Fin n × Fin n)) (x y : Fin n) :
    edgeCount (reverseWalk l) x y = edgeCount l x y := by
  rw [edgeCount_eq_pairEdgeCount, pairEdgeCount_reverseWalk, ← edgeCount_eq_pairEdgeCount]

private theorem phase4_rev_run {n : ℕ} (G : AdjArrayGraph n) (src dst : Fin n)
    (pre : List (Fin n × Fin n)) :
    ∀ (rem acc : List (Fin n × Fin n)),
      let s0 : OpenExtractState n :=
        { phase := 4, src := src, dst := dst, rem := rem, revPre := [], pre := pre,
          revSuf := [], walk := acc, needRev := true }
      (openTrailExtractMachine n).run G (rem.length + 1) s0 =
        ({ s0 with phase := 5, rem := [], walk := reverseWalk rem ++ acc }, []) ∧
      ∀ t ≤ rem.length + 1,
        let st := ((openTrailExtractMachine n).run G t s0).1
        st.revPre = [] ∧ st.pre = pre ∧ st.revSuf = [] ∧
          st.rem.length + st.walk.length = rem.length + acc.length := by
  intro rem
  induction rem with
  | nil =>
    intro acc
    let s0 : OpenExtractState n :=
      { phase := 4, src := src, dst := dst, rem := [], revPre := [], pre := pre,
        revSuf := [], walk := acc, needRev := true }
    have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
      simp [openTrailExtractMachine, s0]
    have hstep : (openTrailExtractMachine n).transition s0
        (G.answer ((openTrailExtractMachine n).query s0)) = ({ s0 with phase := 5 }, none) := by
      simp [openTrailExtractMachine, s0]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with phase := 5 }, []) = _
      simp only [s0, reverseWalk_nil, List.nil_append]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    intro acc
    rcases e with ⟨a, b⟩
    let s0 : OpenExtractState n :=
      { phase := 4, src := src, dst := dst, rem := (a, b) :: rest, revPre := [], pre := pre,
        revSuf := [], walk := acc, needRev := true }
    have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
      simp [openTrailExtractMachine, s0]
    let s1 : OpenExtractState n := { s0 with rem := rest, walk := (b, a) :: acc }
    have hstep : (openTrailExtractMachine n).transition s0
        (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
      simp [openTrailExtractMachine, s0, s1]
    obtain ⟨hrun, hsp⟩ := ih ((b, a) :: acc)
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
        hstep]
      dsimp only
      rw [hrun]
      simp [reverseWalk_cons, List.append_assoc]
    · cases t with
      | zero => exact ⟨rfl, rfl, rfl, rfl⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3, h4⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1, s0] at h1 h2 h3 h4 ⊢
        refine ⟨h1, h2, h3, ?_⟩
        simp only [List.length_cons] at h4 ⊢; omega

/-- **Open-Trail Extraction Execution Theorem (Section 4)**: given a closed spanning circuit `C`
from `r` to `r` containing at least one dummy edge with endpoints `{src, dst}` (`src ≠ dst`),
`openTrailExtractMachine n` runs in `≤ 4 * B + 5` steps and `≤ 4 * B + 9` words (`|C| ≤ B`),
producing a valid open walk `W` from `src` to `dst` visiting all vertices of `C` and matching the
exact edge multiplicities of `C` minus one copy of `{src, dst}`. -/
theorem openTrailExtractMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    {r src dst : Fin n} (hne : src ≠ dst) {C : List (Fin n × Fin n)} {B : ℕ}
    (hB : C.length ≤ B) (hwalk : IsValidWalk C r r) (hhas : 0 < edgeCount C src dst) :
    ∃ sf : OpenExtractState n,
      (openTrailExtractMachine n).ExecutesWithin G (src, dst, C) (4 * B + 5) (4 * B + 9) sf [] ∧
      let W := (openTrailExtractMachine n).result sf
      IsValidWalk W src dst ∧
      W.length + 1 = C.length ∧
      (∀ v : Fin n, v ∈ walkVertices r C → v ∈ walkVertices src W) ∧
      (∀ x y : Fin n,
        edgeCount W x y + (if s(x, y) = s(src, dst) then 1 else 0) = edgeCount C x y) := by
  -- Find the FIRST edge in `C` with endpoints `s(src, dst)`.
  have hsplit : ∃ pre suf : List (Fin n × Fin n), ∃ a b : Fin n,
      C = pre ++ (a, b) :: suf ∧ s(a, b) = s(src, dst) ∧
      ∀ e ∈ pre, s(e.1, e.2) ≠ s(src, dst) := by
    have hmem : ∃ e ∈ C, s(e.1, e.2) = s(src, dst) := (edgeCount_pos_iff C src dst).mp hhas
    clear hwalk hB hhas
    induction C with
    | nil => obtain ⟨_, hm, _⟩ := hmem; exact (List.not_mem_nil hm).elim
    | cons e rest ih =>
      by_cases h : s(e.1, e.2) = s(src, dst)
      · exact ⟨[], rest, e.1, e.2, rfl, h, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
      · have hmem' : ∃ e' ∈ rest, s(e'.1, e'.2) = s(src, dst) := by
          obtain ⟨e', he', hs'⟩ := hmem
          rcases List.mem_cons.mp he' with rfl | h'
          · exact (h hs').elim
          · exact ⟨e', h', hs'⟩
        obtain ⟨pre, suf, a, b, rfl, hab, hpre⟩ := ih hmem'
        refine ⟨e :: pre, suf, a, b, rfl, hab, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hpre x hx'
  obtain ⟨pre, suf, a, b, hCeq, hab, hpreNe⟩ := hsplit
  have hlenC : C.length = pre.length + 1 + suf.length := by
    rw [hCeq, List.length_append, List.length_cons]; omega
  -- Phase 0: runs `pre.length + 1` steps to reach phase 1 with `rem = suf`, `revPre = pre.reverse`.
  have hph0 : ∀ (p : List (Fin n × Fin n)) (rp : List (Fin n × Fin n)),
      (∀ e ∈ p, s(e.1, e.2) ≠ s(src, dst)) →
      let s0 : OpenExtractState n :=
        { phase := 0, src := src, dst := dst, rem := p ++ (a, b) :: suf, revPre := rp,
          pre := [], revSuf := [], walk := [], needRev := false }
      (openTrailExtractMachine n).run G (p.length + 1) s0 =
        ({ s0 with
          phase := 1,
          rem := suf,
          revPre := p.reverse ++ rp,
          needRev := decide (b ≠ src) }, []) ∧
      ∀ t ≤ p.length + 1,
        let st := ((openTrailExtractMachine n).run G t s0).1
        st.pre = [] ∧ st.revSuf = [] ∧ st.walk = [] ∧
          st.rem.length + st.revPre.length ≤ p.length + 1 + suf.length + rp.length := by
    intro p
    induction p with
    | nil =>
      intro rp _
      simp only [List.nil_append]
      let s0 : OpenExtractState n :=
        { phase := 0, src := src, dst := dst, rem := (a, b) :: suf, revPre := rp,
          pre := [], revSuf := [], walk := [], needRev := false }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      let s1 : OpenExtractState n :=
        { s0 with phase := 1, rem := suf, needRev := decide (b ≠ src) }
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
        simp [openTrailExtractMachine, s0, s1, hab]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change (s1, []) = _
        simp only [s1, s0, List.reverse_nil, List.nil_append]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · refine ⟨rfl, rfl, rfl, ?_⟩
          change ((a, b) :: suf).length + rp.length ≤ [].length + 1 + suf.length + rp.length
          simp only [List.length_cons, List.length_nil]
          omega
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          refine ⟨rfl, rfl, rfl, ?_⟩
          change suf.length + rp.length ≤ [].length + 1 + suf.length + rp.length
          simp only [List.length_nil]; omega
    | cons e rest ih =>
      intro rp hneAll
      rcases e with ⟨u, v⟩
      simp only [List.cons_append]
      have hne0 : s(u, v) ≠ s(src, dst) := hneAll (u, v) List.mem_cons_self
      let s0 : OpenExtractState n :=
        { phase := 0, src := src, dst := dst, rem := (u, v) :: (rest ++ (a, b) :: suf),
          revPre := rp, pre := [], revSuf := [], walk := [], needRev := false }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      let s1 : OpenExtractState n :=
        { s0 with rem := rest ++ (a, b) :: suf, revPre := (u, v) :: rp }
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
        simp [openTrailExtractMachine, s0, s1, hne0]
      obtain ⟨hrun, hsp⟩ := ih ((u, v) :: rp) fun x hx ↦ hneAll x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only
        rw [hrun]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero =>
          refine ⟨rfl, rfl, rfl, ?_⟩
          change ((u, v) :: (rest ++ (a, b) :: suf)).length + rp.length ≤
            ((u, v) :: rest).length + 1 + suf.length + rp.length
          simp only [List.length_cons, List.length_append]
          omega
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at h1 h2 h3 h4 ⊢
          refine ⟨h1, h2, h3, ?_⟩
          simp only [List.length_cons] at h4 ⊢; omega
  -- Phase 1: reverse `revPre` into `pre` in `revPre.length + 1` steps.
  have hph1 : ∀ (rp acc : List (Fin n × Fin n)),
      let s0 : OpenExtractState n :=
        { phase := 1, src := src, dst := dst, rem := suf, revPre := rp, pre := acc,
          revSuf := [], walk := [], needRev := decide (b ≠ src) }
      (openTrailExtractMachine n).run G (rp.length + 1) s0 =
        ({ s0 with phase := 2, revPre := [], pre := rp.reverse ++ acc }, []) ∧
      ∀ t ≤ rp.length + 1,
        let st := ((openTrailExtractMachine n).run G t s0).1
        st.rem = suf ∧ st.revSuf = [] ∧ st.walk = [] ∧
          st.revPre.length + st.pre.length = rp.length + acc.length := by
    intro rp
    induction rp with
    | nil =>
      intro acc
      let s0 : OpenExtractState n :=
        { phase := 1, src := src, dst := dst, rem := suf, revPre := [], pre := acc,
          revSuf := [], walk := [], needRev := decide (b ≠ src) }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) = ({ s0 with phase := 2 }, none) := by
        simp [openTrailExtractMachine, s0]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change ({ s0 with phase := 2 }, []) = _
        simp only [s0, List.reverse_nil, List.nil_append]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨rfl, rfl, rfl, rfl⟩
    | cons e rest ih =>
      intro acc
      let s0 : OpenExtractState n :=
        { phase := 1, src := src, dst := dst, rem := suf, revPre := e :: rest, pre := acc,
          revSuf := [], walk := [], needRev := decide (b ≠ src) }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      let s1 : OpenExtractState n := { s0 with revPre := rest, pre := e :: acc }
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
        simp [openTrailExtractMachine, s0, s1]
      obtain ⟨hrun, hsp⟩ := ih (e :: acc)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only
        rw [hrun]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl, rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at h1 h2 h3 h4 ⊢
          refine ⟨h1, h2, h3, ?_⟩
          simp only [List.length_cons] at h4 ⊢; omega
  -- Phase 2: reverse `suf` into `revSuf` in `suf.length + 1` steps, setting `walk := pre`.
  have hph2 : ∀ (rm rs : List (Fin n × Fin n)),
      let s0 : OpenExtractState n :=
        { phase := 2, src := src, dst := dst, rem := rm, revPre := [], pre := pre,
          revSuf := rs, walk := [], needRev := decide (b ≠ src) }
      (openTrailExtractMachine n).run G (rm.length + 1) s0 =
        ({ s0 with phase := 3, rem := [], revSuf := rm.reverse ++ rs, walk := pre }, []) ∧
      ∀ t ≤ rm.length + 1,
        let st := ((openTrailExtractMachine n).run G t s0).1
        st.revPre = [] ∧ st.pre = pre ∧ st.walk.length ≤ pre.length ∧
          st.rem.length + st.revSuf.length = rm.length + rs.length := by
    intro rm
    induction rm with
    | nil =>
      intro rs
      let s0 : OpenExtractState n :=
        { phase := 2, src := src, dst := dst, rem := [], revPre := [], pre := pre,
          revSuf := rs, walk := [], needRev := decide (b ≠ src) }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) =
          ({ s0 with phase := 3, walk := pre }, none) := by
        simp [openTrailExtractMachine, s0]
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        change ({ s0 with phase := 3, walk := pre }, []) = _
        simp only [s0, List.reverse_nil, List.nil_append]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨rfl, rfl, Nat.zero_le _, rfl⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨rfl, rfl, le_refl _, rfl⟩
    | cons e rest ih =>
      intro rs
      let s0 : OpenExtractState n :=
        { phase := 2, src := src, dst := dst, rem := e :: rest, revPre := [], pre := pre,
          revSuf := rs, walk := [], needRev := decide (b ≠ src) }
      have hnot : (openTrailExtractMachine n).isHalted s0 = false := by
        simp [openTrailExtractMachine, s0]
      let s1 : OpenExtractState n := { s0 with rem := rest, revSuf := e :: rs }
      have hstep : (openTrailExtractMachine n).transition s0
          (G.answer ((openTrailExtractMachine n).query s0)) = (s1, none) := by
        simp [openTrailExtractMachine, s0, s1]
      obtain ⟨hrun, hsp⟩ := ih (e :: rs)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only
        rw [hrun]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl, Nat.zero_le _, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3, h4⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at h1 h2 h3 h4 ⊢
          refine ⟨h1, h2, h3, ?_⟩
          simp only [List.length_cons] at h4 ⊢; omega
  -- Compose Phases 0, 1, 2, 3 (and 4 if `b ≠ src`)
  obtain ⟨hrun0, hsp0⟩ := hph0 pre [] hpreNe
  obtain ⟨hrun1, hsp1⟩ := hph1 pre.reverse []
  obtain ⟨hrun2, hsp2⟩ := hph2 suf []
  obtain ⟨hrun3, hsp3⟩ := rev_append_run G src dst (decide (b ≠ src)) pre suf.reverse pre
  let sInit := (openTrailExtractMachine n).init (src, dst, C)
  have hinitEq : sInit =
      { phase := 0, src := src, dst := dst, rem := pre ++ (a, b) :: suf, revPre := [],
        pre := [], revSuf := [], walk := [], needRev := false } := by
    simp [sInit, openTrailExtractMachine, hCeq]
  let sA : OpenExtractState n :=
    { phase := 1, src := src, dst := dst, rem := suf, revPre := pre.reverse, pre := [],
      revSuf := [], walk := [], needRev := decide (b ≠ src) }
  let sB : OpenExtractState n :=
    { phase := 2, src := src, dst := dst, rem := suf, revPre := [], pre := pre,
      revSuf := [], walk := [], needRev := decide (b ≠ src) }
  let sC : OpenExtractState n :=
    { phase := 3, src := src, dst := dst, rem := [], revPre := [], pre := pre,
      revSuf := suf.reverse, walk := pre, needRev := decide (b ≠ src) }
  let sD : OpenExtractState n :=
    { phase := 3, src := src, dst := dst, rem := [], revPre := [], pre := pre,
      revSuf := [], walk := suf ++ pre, needRev := decide (b ≠ src) }
  have hr0 : (openTrailExtractMachine n).run G (pre.length + 1) sInit = (sA, []) := by
    rw [hinitEq]
    rw [List.append_nil] at hrun0
    exact hrun0
  have hr1 : (openTrailExtractMachine n).run G (pre.length + 1) sA = (sB, []) := by
    rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hrun1
    exact hrun1
  have hr2 : (openTrailExtractMachine n).run G (suf.length + 1) sB = (sC, []) := by
    rw [List.append_nil] at hrun2
    exact hrun2
  have hr3 : (openTrailExtractMachine n).run G suf.length sC = (sD, []) := by
    rw [List.length_reverse, List.reverse_reverse] at hrun3
    exact hrun3
  have hpreW : IsValidWalk pre r a ∧ IsValidWalk suf b r :=
    isValidWalk_split_edge (hCeq ▸ hwalk)
  have hrotW : IsValidWalk (suf ++ pre) b a := hpreW.2.append hpreW.1
  have hrotLen : (suf ++ pre).length + 1 = C.length := by
    rw [List.length_append]; omega
  have hrotCnt : ∀ x y : Fin n,
      edgeCount (suf ++ pre) x y + (if s(x, y) = s(src, dst) then 1 else 0) = edgeCount C x y := by
    intro x y
    rw [hCeq, edgeCount_append, edgeCount_append, edgeCount_cons]
    by_cases h : s(x, y) = s(src, dst)
    · rw [ite_eq_left h, ite_eq_left (hab.trans h.symm)]; omega
    · rw [ite_eq_right h, ite_eq_right (fun hEq ↦ h (hab.symm.trans hEq).symm)]; omega
  have hrotVerts : ∀ v : Fin n, v ∈ walkVertices r C → v ∈ walkVertices b (suf ++ pre) := by
    intro v hv
    rw [hCeq, mem_walkVertices_append hpreW.1, walkVertices_cons, List.mem_cons] at hv
    rw [mem_walkVertices_append hpreW.2]
    rcases hv with hvPre | rfl | hvSuf
    · exact Or.inr hvPre
    · exact Or.inr (target_mem_walkVertices hpreW.1)
    · exact Or.inl hvSuf
  -- Space helper for prefix `0..3` up to `sD`:
  let T3 := (pre.length + 1) + (pre.length + 1) + (suf.length + 1) + suf.length
  have hrun01 : (openTrailExtractMachine n).run G ((pre.length + 1) + (pre.length + 1)) sInit =
      (sB, []) := by
    rw [StepMachine.run_add, hr0]; dsimp only; rw [hr1]; rfl
  have hrun012 : (openTrailExtractMachine n).run G
      ((pre.length + 1) + (pre.length + 1) + (suf.length + 1)) sInit = (sC, []) := by
    rw [StepMachine.run_add, hrun01]; dsimp only; rw [hr2]; rfl
  have hrunD : (openTrailExtractMachine n).run G T3 sInit = (sD, []) := by
    dsimp only [T3]
    rw [StepMachine.run_add, hrun012]; dsimp only; rw [hr3]; rfl
  have hspD : ∀ t ≤ T3,
      (openTrailExtractMachine n).wordSize ((openTrailExtractMachine n).run G t sInit).1 ≤
        4 * B + 9 := by
    intro t ht
    by_cases h0 : t ≤ pre.length + 1
    · rw [hinitEq]
      obtain ⟨h1, h2, h3, h4⟩ := hsp0 t h0
      set st : OpenExtractState n := ((openTrailExtractMachine n).run G t
        { phase := 0, src := src, dst := dst, rem := pre ++ (a, b) :: suf, revPre := [],
          pre := [], revSuf := [], walk := [], needRev := false }).1
      change (encodeOpenExtractState st).length ≤ 4 * B + 9
      rw [length_encodeOpenExtractState st]
      simp only [h1, h2, h3, List.length_nil] at h4 ⊢; omega
    · obtain ⟨t1, rfl⟩ := Nat.exists_eq_add_of_le (show pre.length + 1 ≤ t by omega)
      rw [StepMachine.run_add, hr0]
      dsimp only
      by_cases h1 : t1 ≤ pre.length + 1
      · obtain ⟨ha, hb, hc, hd⟩ := hsp1 t1 (by simpa [List.length_reverse] using h1)
        change (encodeOpenExtractState ((openTrailExtractMachine n).run G t1 sA).1).length ≤
          4 * B + 9
        rw [length_encodeOpenExtractState ((openTrailExtractMachine n).run G t1 sA).1]
        dsimp only [sA] at ha hb hc hd ⊢
        simp only [ha, hb, hc, List.length_nil, List.length_reverse] at hd ⊢; omega
      · obtain ⟨t2, rfl⟩ := Nat.exists_eq_add_of_le (show pre.length + 1 ≤ t1 by omega)
        rw [StepMachine.run_add (openTrailExtractMachine n) G (pre.length + 1) t2 sA, hr1]
        dsimp only
        by_cases h2 : t2 ≤ suf.length + 1
        · obtain ⟨ha, hb, hc, hd⟩ := hsp2 t2 h2
          change (encodeOpenExtractState ((openTrailExtractMachine n).run G t2 sB).1).length ≤
            4 * B + 9
          rw [length_encodeOpenExtractState ((openTrailExtractMachine n).run G t2 sB).1]
          dsimp only [sB] at ha hb hc hd ⊢
          simp only [ha, hb, List.length_nil] at hc hd ⊢; omega
        · obtain ⟨t3, rfl⟩ := Nat.exists_eq_add_of_le (show suf.length + 1 ≤ t2 by omega)
          rw [StepMachine.run_add (openTrailExtractMachine n) G (suf.length + 1) t3 sB, hr2]
          dsimp only
          obtain ⟨ha, hb, hc, hd⟩ := hsp3 t3 (by simp only [List.length_reverse]; omega)
          change (encodeOpenExtractState ((openTrailExtractMachine n).run G t3 sC).1).length ≤
            4 * B + 9
          rw [length_encodeOpenExtractState ((openTrailExtractMachine n).run G t3 sC).1]
          dsimp only [sC] at ha hb hc hd ⊢
          simp only [ha, hb, hc, List.length_nil, List.length_reverse] at hd ⊢; omega
  -- Case split on whether `b = src` (so `a = dst`) or `b ≠ src` (so `b = dst`, `a = src`, reverse!)
  by_cases hbs : b = src
  · have had : a = dst := by
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hne (hbs.symm.trans h2)).elim
      · exact h1
    subst hbs; subst had
    let sf : OpenExtractState n := { sD with phase := 5 }
    have hnotD : (openTrailExtractMachine n).isHalted sD = false := by
      simp [openTrailExtractMachine, sD]
    have hstepD : (openTrailExtractMachine n).transition sD
        (G.answer ((openTrailExtractMachine n).query sD)) = (sf, none) := by
      simp [openTrailExtractMachine, sD, sf]
    have hrunD1 : (openTrailExtractMachine n).run G 1 sD = (sf, []) := by
      rw [StepMachine.run_succ_of_not_halted _ _ _ hnotD, hstepD]
      rfl
    have hrunF : (openTrailExtractMachine n).run G (T3 + 1) sInit = (sf, []) := by
      rw [StepMachine.run_add, hrunD]; dsimp only; rw [hrunD1]; rfl
    have hspF : ∀ t ≤ T3 + 1,
        (openTrailExtractMachine n).wordSize ((openTrailExtractMachine n).run G t sInit).1 ≤
          4 * B + 9 := by
      intro t ht
      by_cases hle : t ≤ T3
      · exact hspD t hle
      · have hEq : t = T3 + 1 := by omega
        subst hEq; rw [hrunF]
        change (encodeOpenExtractState sf).length ≤ 4 * B + 9
        rw [length_encodeOpenExtractState]
        simp only [sf, sD, List.length_nil, List.length_append]; omega
    refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunF (by simp [openTrailExtractMachine, sf])
      hspF).mono (by omega) (le_refl _), hrotW, hrotLen, hrotVerts, hrotCnt⟩
  · have hbd : b = dst ∧ a = src := by
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
      · exact (hbs h2).elim
    rcases hbd with ⟨rfl, rfl⟩
    let s4 : OpenExtractState n := { sD with phase := 4, rem := suf ++ pre, walk := [] }
    have hnotD : (openTrailExtractMachine n).isHalted sD = false := by
      simp [openTrailExtractMachine, sD]
    have hstepD : (openTrailExtractMachine n).transition sD
        (G.answer ((openTrailExtractMachine n).query sD)) = (s4, none) := by
      simp [openTrailExtractMachine, sD, s4, hbs]
    have hrunD1 : (openTrailExtractMachine n).run G 1 sD = (s4, []) := by
      rw [StepMachine.run_succ_of_not_halted _ _ _ hnotD, hstepD]
      rfl
    have hrunTo4 : (openTrailExtractMachine n).run G (T3 + 1) sInit = (s4, []) := by
      rw [StepMachine.run_add, hrunD]; dsimp only; rw [hrunD1]; rfl
    obtain ⟨hrun4, hsp4⟩ := phase4_rev_run G a b pre (suf ++ pre) []
    let sf : OpenExtractState n :=
      { s4 with phase := 5, rem := [], walk := reverseWalk (suf ++ pre) }
    have hs4Eq : s4 =
        { phase := 4, src := a, dst := b, rem := suf ++ pre, revPre := [],
          pre := pre, revSuf := [], walk := [], needRev := true } := by
      simp [s4, sD, decide_eq_true hbs]
    have hrun4' : (openTrailExtractMachine n).run G ((suf ++ pre).length + 1) s4 = (sf, []) := by
      rw [hs4Eq]
      rw [List.append_nil] at hrun4
      rw [hrun4]
      dsimp only [sf]
      rw [hs4Eq]
      rfl
    have hrunF : (openTrailExtractMachine n).run G (T3 + 1 + ((suf ++ pre).length + 1)) sInit =
        (sf, []) := by
      rw [StepMachine.run_add, hrunTo4]; dsimp only; rw [hrun4']; rfl
    have hspF : ∀ t ≤ T3 + 1 + ((suf ++ pre).length + 1),
        (openTrailExtractMachine n).wordSize ((openTrailExtractMachine n).run G t sInit).1 ≤
          4 * B + 9 := by
      intro t ht
      by_cases hle : t ≤ T3
      · exact hspD t hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T3 + 1 ≤ t by omega)
        rw [StepMachine.run_add, hrunTo4]
        dsimp only
        obtain ⟨h1, h2, h3, h4⟩ := hsp4 d (by omega)
        change (encodeOpenExtractState ((openTrailExtractMachine n).run G d s4).1).length ≤
          4 * B + 9
        rw [length_encodeOpenExtractState ((openTrailExtractMachine n).run G d s4).1, hs4Eq]
        simp only [h1, h2, h3, List.length_nil] at h4 ⊢
        simp only [List.length_append] at h4; omega
    have hrevWalk : IsValidWalk (reverseWalk (suf ++ pre)) a b := hrotW.reverse
    have hrevLen : (reverseWalk (suf ++ pre)).length + 1 = C.length := by
      rw [length_reverseWalk]; exact hrotLen
    have hrevVerts : ∀ v : Fin n, v ∈ walkVertices r C →
        v ∈ walkVertices a (reverseWalk (suf ++ pre)) := by
      intro v hv
      have hvb := hrotVerts v hv
      have hrevMem : ∀ {w : List (Fin n × Fin n)} {s t : Fin n},
          IsValidWalk w s t → v ∈ walkVertices s w → v ∈ walkVertices t (reverseWalk w) := by
        intro w
        induction w with
        | nil =>
          intro s t hw hmem
          cases hw
          rw [reverseWalk_nil]; exact hmem
        | cons e rest ih =>
          intro s t hw hmem
          rcases e with ⟨u, w'⟩
          cases hw with
          | cons hrest =>
            rw [reverseWalk_cons, mem_walkVertices_append hrest.reverse]
            rw [walkVertices_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hmem'
            · exact Or.inr (by rw [walkVertices_cons, walkVertices_nil]; simp)
            · exact Or.inl (ih hrest hmem')
      exact hrevMem hrotW hvb
    have hrevCnt : ∀ x y : Fin n,
        edgeCount (reverseWalk (suf ++ pre)) x y + (if s(x, y) = s(a, b) then 1 else 0) =
          edgeCount C x y := by
      intro x y; rw [edgeCount_reverseWalk]; exact hrotCnt x y
    refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunF (by simp [openTrailExtractMachine, sf])
      hspF).mono (by simp only [T3, List.length_append]; omega) (le_refl _),
      hrevWalk, hrevLen, hrevVerts, hrevCnt⟩

end OpenTrailExtraction

end Papers.arxiv_2608_19081
