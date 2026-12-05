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

public import Papers.arxiv_2608_19081.SparseForestMachine
public import Papers.arxiv_2608_19081.BatchScan

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.3 Weighted Forest-Splitting Machine (`weightedForestSplitMachine`)

This module implements Sub-step B of each Section 3.3 batch (`main.tex` Section 3.3): given the
carried forest `F_prev` (`|F_prev| < n`) and the compressed virtual batch `batchEdges`
(`|batchEdges| ≤ 4n`), both consisting of positive odd-weight virtual edges:

1. `mergeStripMachine n`: concatenates `F_prev` and `batchEdges` into `allEdges` (`|allEdges| ≤ 5n`)
   while simultaneously constructing `stripWeights allEdges` in `O(|allEdges|)` steps.
2. `sparseForestMachine n` (carried with `allEdges`): runs the Forest Lemma on the unweighted
   multigraph `stripWeights allEdges` to obtain an unweighted forest `F_unw` with
   `(F_unw.map Prod.fst).Nodup` such that `(stripWeights allEdges) - F_unw` is even.
3. `parentSplitMachine n`: loads `F_unw` into an `O(n)` parent lookup table `fParent : Fin n →
   Option (Fin n)` and splits `allEdges` in `O(|allEdges|)` steps into `(F_next, H_even)` where
   `stripWeights F_next` has the exact multiplicities of `F_unw` (hence is a forest of `< n`
   virtual edges) and `stripWeights H_even` has even degree at every vertex.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Merge-and-Strip Machine -/

section MergeStrip

/-- State of `mergeStripMachine n`. -/
structure MergeStripState (n : ℕ) where
  /-- Remaining edges of `F_prev`. -/
  rem1 : List (WeightedEdge n)
  /-- Remaining edges of `batchEdges`. -/
  rem2 : List (WeightedEdge n)
  /-- Combined weighted edge list built so far. -/
  allW : List (WeightedEdge n)
  /-- Corresponding stripped unweighted edge list `stripWeights allW`. -/
  allU : List (Fin n × Fin n)

/-- Prefix-free injective serialization of `MergeStripState n`. -/
def encodeMergeStripState {n : ℕ} (st : MergeStripState n) : List ℕ :=
  encodeList (encodeWeightedEdgeList st.rem1) ++
    encodeList (encodeWeightedEdgeList st.rem2) ++
    encodeList (encodeWeightedEdgeList st.allW) ++
    encodeList (encodeEdgeList st.allU)

/-- `encodeMergeStripState` is injective. -/
theorem encodeMergeStripState_injective {n : ℕ} :
    Function.Injective (@encodeMergeStripState n) := by
  intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  simp only [encodeMergeStripState, List.append_assoc] at h
  obtain ⟨ha, hrest⟩ := encodeList_append_inj h
  obtain ⟨hb, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hc, hd⟩ := encodeList_append_inj hrest
  have hd' : encodeEdgeList d₁ = encodeEdgeList d₂ := by
    have h' : encodeList (encodeEdgeList d₁) ++ [] = encodeList (encodeEdgeList d₂) ++ [] := by
      simpa using hd
    exact (encodeList_append_inj h').1
  rw [encodeWeightedEdgeList_injective ha, encodeWeightedEdgeList_injective hb,
    encodeWeightedEdgeList_injective hc, encodeEdgeList_injective hd']

/-- Exact word length of `encodeMergeStripState`. -/
theorem length_encodeMergeStripState {n : ℕ} (st : MergeStripState n) :
    (encodeMergeStripState st).length =
      3 * st.rem1.length + 3 * st.rem2.length + 3 * st.allW.length + 2 * st.allU.length + 4 := by
  simp only [encodeMergeStripState, List.length_append, length_encodeList,
    length_encodeWeightedEdgeList, length_encodeEdgeList]
  omega

/-- Pure in-memory `StepMachine` merging `(L₁, L₂)` into `(allW, stripWeights allW)` in
`|L₁| + |L₂|` steps. -/
@[expose]
def mergeStripMachine (n : ℕ) :
    StepMachine n (List (WeightedEdge n) × List (WeightedEdge n))
      (List (WeightedEdge n) × List (Fin n × Fin n)) where
  State := MergeStripState n
  encode := encodeMergeStripState
  encode_injective := encodeMergeStripState_injective
  init p := { rem1 := p.1, rem2 := p.2, allW := [], allU := [] }
  isHalted st := st.rem1.isEmpty && st.rem2.isEmpty
  query _ := .none
  transition st _ :=
    match st.rem1 with
    | (a, b, w) :: rest =>
      ({ st with rem1 := rest, allW := (a, b, w) :: st.allW, allU := (a, b) :: st.allU }, none)
    | [] =>
      match st.rem2 with
      | (a, b, w) :: rest =>
        ({ st with rem2 := rest, allW := (a, b, w) :: st.allW, allU := (a, b) :: st.allU }, none)
      | [] => (st, none)
  result st := (st.allW, st.allU)

/-- Execution theorem for `mergeStripMachine n`. -/
theorem mergeStripMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (L₁ L₂ : List (WeightedEdge n)) (B : ℕ) (hB : L₁.length + L₂.length ≤ B) :
    ∃ sf : MergeStripState n,
      (mergeStripMachine n).ExecutesWithin G (L₁, L₂) B (5 * B + 4) sf [] ∧
      let (allW, allU) := (mergeStripMachine n).result sf
      allU = stripWeights allW ∧
      allW.length = L₁.length + L₂.length ∧
      (∀ e ∈ allW, e ∈ L₁ ∨ e ∈ L₂) ∧
      (∀ x y : Fin n,
        weightedEdgeCount allW x y = weightedEdgeCount L₁ x y + weightedEdgeCount L₂ x y) ∧
      (∀ x y : Fin n,
        edgeCount allU x y =
          edgeCount (stripWeights L₁) x y + edgeCount (stripWeights L₂) x y) := by
  have hrun2 : ∀ (r₂ acc : List (WeightedEdge n)),
      let s0 : MergeStripState n :=
        { rem1 := [], rem2 := r₂, allW := acc, allU := stripWeights acc }
      (mergeStripMachine n).run G r₂.length s0 =
        ({ rem1 := [], rem2 := [], allW := r₂.reverse ++ acc,
           allU := stripWeights (r₂.reverse ++ acc) }, []) ∧
      ∀ t ≤ r₂.length,
        let st := ((mergeStripMachine n).run G t s0).1
        st.rem1 = [] ∧ st.allU = stripWeights st.allW ∧
          st.rem2.length + st.allW.length = r₂.length + acc.length := by
    intro r₂
    induction r₂ with
    | nil =>
      intro acc
      refine ⟨by exact StepMachine.run_zero _ _ _, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact ⟨rfl, rfl, rfl⟩
    | cons e rest ih =>
      intro acc
      rcases e with ⟨a, b, w⟩
      let s0 : MergeStripState n :=
        { rem1 := [], rem2 := (a, b, w) :: rest, allW := acc, allU := stripWeights acc }
      have hnot : (mergeStripMachine n).isHalted s0 = false := by simp [mergeStripMachine, s0]
      let s1 : MergeStripState n :=
        { rem1 := [], rem2 := rest, allW := (a, b, w) :: acc,
          allU := stripWeights ((a, b, w) :: acc) }
      have hstep : (mergeStripMachine n).transition s0
          (G.answer ((mergeStripMachine n).query s0)) = (s1, none) := by
        simp [mergeStripMachine, s0, s1, stripWeights_cons]
      obtain ⟨hr, hsp⟩ := ih ((a, b, w) :: acc)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; rw [hr]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3⟩ := hsp t' (Nat.le_of_succ_le_succ ht)
          dsimp only [s1, s0] at h1 h2 h3 ⊢
          exact ⟨h1, h2, by simp only [List.length_cons] at h3 ⊢; omega⟩
  have hrun1 : ∀ (r₁ acc : List (WeightedEdge n)),
      let s0 : MergeStripState n :=
        { rem1 := r₁, rem2 := L₂, allW := acc, allU := stripWeights acc }
      (mergeStripMachine n).run G r₁.length s0 =
        ({ rem1 := [], rem2 := L₂, allW := r₁.reverse ++ acc,
           allU := stripWeights (r₁.reverse ++ acc) }, []) ∧
      ∀ t ≤ r₁.length,
        let st := ((mergeStripMachine n).run G t s0).1
        st.rem2 = L₂ ∧ st.allU = stripWeights st.allW ∧
          st.rem1.length + st.allW.length = r₁.length + acc.length := by
    intro r₁
    induction r₁ with
    | nil =>
      intro acc
      refine ⟨by exact StepMachine.run_zero _ _ _, fun t ht ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero ht]; exact ⟨rfl, rfl, rfl⟩
    | cons e rest ih =>
      intro acc
      rcases e with ⟨a, b, w⟩
      let s0 : MergeStripState n :=
        { rem1 := (a, b, w) :: rest, rem2 := L₂, allW := acc, allU := stripWeights acc }
      have hnot : (mergeStripMachine n).isHalted s0 = false := by simp [mergeStripMachine, s0]
      let s1 : MergeStripState n :=
        { rem1 := rest, rem2 := L₂, allW := (a, b, w) :: acc,
          allU := stripWeights ((a, b, w) :: acc) }
      have hstep : (mergeStripMachine n).transition s0
          (G.answer ((mergeStripMachine n).query s0)) = (s1, none) := by
        simp [mergeStripMachine, s0, s1, stripWeights_cons]
      obtain ⟨hr, hsp⟩ := ih ((a, b, w) :: acc)
      refine ⟨?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; rw [hr]
        simp [List.reverse_cons, List.append_assoc]
      · cases t with
        | zero => exact ⟨rfl, rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨h1, h2, h3⟩ := hsp t' (Nat.le_of_succ_le_succ ht)
          dsimp only [s1, s0] at h1 h2 h3 ⊢
          exact ⟨h1, h2, by simp only [List.length_cons] at h3 ⊢; omega⟩
  obtain ⟨hr1, hsp1⟩ := hrun1 L₁ []
  obtain ⟨hr2, hsp2⟩ := hrun2 L₂ L₁.reverse
  let allW := L₂.reverse ++ L₁.reverse
  let sf : MergeStripState n :=
    { rem1 := [], rem2 := [], allW := allW, allU := stripWeights allW }
  have hinit : (mergeStripMachine n).init (L₁, L₂) =
      { rem1 := L₁, rem2 := L₂, allW := [], allU := stripWeights [] } := by
    simp [mergeStripMachine, stripWeights_nil]
  have hr1' : (mergeStripMachine n).run G L₁.length ((mergeStripMachine n).init (L₁, L₂)) =
      ({ rem1 := [], rem2 := L₂, allW := L₁.reverse, allU := stripWeights L₁.reverse }, []) := by
    rw [hinit]; simpa using hr1
  have hrunTot : (mergeStripMachine n).run G (L₁.length + L₂.length)
      ((mergeStripMachine n).init (L₁, L₂)) = (sf, []) := by
    rw [StepMachine.run_add (mergeStripMachine n) G L₁.length L₂.length _, hr1']
    dsimp only; exact hr2
  have hwcRev : ∀ (l : List (WeightedEdge n)) (x y : Fin n),
      weightedEdgeCount l.reverse x y = weightedEdgeCount l x y := by
    intro l x y
    induction l with
    | nil => simp [weightedEdgeCount_nil]
    | cons e t ih =>
      rw [List.reverse_cons, weightedEdgeCount_append, weightedEdgeCount_cons,
        weightedEdgeCount_cons, weightedEdgeCount_nil, ih]; omega
  have hecRev : ∀ (l : List (WeightedEdge n)) (x y : Fin n),
      edgeCount (stripWeights l.reverse) x y = edgeCount (stripWeights l) x y := by
    intro l x y
    induction l with
    | nil => simp [stripWeights_nil, edgeCount_nil]
    | cons e t ih =>
      simp only [List.reverse_cons, stripWeights_append, stripWeights_cons, stripWeights_nil,
        edgeCount_append, edgeCount_cons, edgeCount_nil, ih]; omega
  have hspTot : ∀ t ≤ L₁.length + L₂.length,
      (mergeStripMachine n).wordSize
        ((mergeStripMachine n).run G t ((mergeStripMachine n).init (L₁, L₂))).1 ≤ 5 * B + 4 := by
    intro t ht
    by_cases hle : t ≤ L₁.length
    · rw [hinit]
      set st : MergeStripState n :=
        ((mergeStripMachine n).run G t
          { rem1 := L₁, rem2 := L₂, allW := [], allU := stripWeights [] }).1
      change (encodeMergeStripState st).length ≤ 5 * B + 4
      rw [length_encodeMergeStripState st]
      obtain ⟨h1, h2, h3⟩ := hsp1 t hle
      dsimp only [st]
      rw [h1, h2, length_stripWeights]
      simp only [List.length_nil, add_zero] at h3; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show L₁.length ≤ t by omega)
      rw [StepMachine.run_add (mergeStripMachine n) G L₁.length d _, hr1']
      dsimp only
      set st : MergeStripState n :=
        ((mergeStripMachine n).run G d
          { rem1 := [], rem2 := L₂, allW := L₁.reverse, allU := stripWeights L₁.reverse }).1
      change (encodeMergeStripState st).length ≤ 5 * B + 4
      rw [length_encodeMergeStripState st]
      obtain ⟨h1, h2, h3⟩ := hsp2 d (by omega)
      dsimp only [st]
      rw [h1, h2, length_stripWeights]
      simp only [List.length_nil, List.length_reverse] at h3 ⊢; omega
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTot (by simp [mergeStripMachine, sf]) hspTot).mono
    hB (le_refl _), rfl, ?_, fun e he ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · change allW.length = L₁.length + L₂.length; simp [allW]; omega
  · change e ∈ allW at he; simp only [allW, List.mem_append, List.mem_reverse] at he
    exact he.symm
  · change weightedEdgeCount allW x y = _
    simp only [allW, weightedEdgeCount_append, hwcRev]; omega
  · change edgeCount (stripWeights allW) x y = _
    simp only [allW, stripWeights_append, edgeCount_append, hecRev]; omega

end MergeStrip

/-! ### 2. `O(1)`-Lookup Parent-Array Weighted Forest Splitter -/

section ParentSplit

/-- State of `parentSplitMachine n`. -/
structure ParentSplitState (n : ℕ) where
  /-- Phase `0` = load `remF` into `fParent`; `1` = partition `remE` into `(fNext, hEven)`;
  `2` = halted. -/
  phase : ℕ
  /-- Remaining unweighted forest edges to load in Phase 0. -/
  remF : List (Fin n × Fin n)
  /-- Remaining weighted edges to partition in Phase 1. -/
  remE : List (WeightedEdge n)
  /-- `O(1)` parent-edge lookup array (`fParent u = some p` means `(u, p)` is still unmatched). -/
  fParent : Fin n → Option (Fin n)
  /-- Matched weighted forest edges `F_next`. -/
  fNext : List (WeightedEdge n)
  /-- Unmatched weighted edges `H_even`. -/
  hEven : List (WeightedEdge n)

/-- Prefix-free injective serialization of `ParentSplitState n`. -/
def encodeParentSplitState {n : ℕ} (st : ParentSplitState n) : List ℕ :=
  st.phase ::
    encodeList (encodeEdgeList st.remF) ++
    encodeList (encodeWeightedEdgeList st.remE) ++
    encodeFinFun (fun v ↦ encodeOptFin (st.fParent v)) ++
    encodeList (encodeWeightedEdgeList st.fNext) ++
    encodeList (encodeWeightedEdgeList st.hEven)

/-- `encodeParentSplitState` is injective. -/
theorem encodeParentSplitState_injective {n : ℕ} :
    Function.Injective (@encodeParentSplitState n) := by
  intro ⟨p₁, rf₁, re₁, fp₁, fn₁, he₁⟩ ⟨p₂, rf₂, re₂, fp₂, fn₂, he₂⟩ h
  simp only [encodeParentSplitState, List.cons_append, List.cons.injEq] at h
  obtain ⟨hp, hrest⟩ := h
  simp only [List.append_assoc] at hrest
  obtain ⟨hrf, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hre, hrest⟩ := encodeList_append_inj hrest
  obtain ⟨hfp, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hfn, hhe⟩ := encodeList_append_inj hrest
  have hhe' : encodeWeightedEdgeList he₁ = encodeWeightedEdgeList he₂ := by
    have h' : encodeList (encodeWeightedEdgeList he₁) ++ [] =
        encodeList (encodeWeightedEdgeList he₂) ++ [] := by simpa using hhe
    exact (encodeList_append_inj h').1
  have hfp' : fp₁ = fp₂ := funext fun v ↦ encodeOptFin_injective (congrFun hfp v)
  rw [hp, encodeEdgeList_injective hrf, encodeWeightedEdgeList_injective hre, hfp',
    encodeWeightedEdgeList_injective hfn, encodeWeightedEdgeList_injective hhe']

/-- Exact word length of `encodeParentSplitState`. -/
theorem length_encodeParentSplitState {n : ℕ} (st : ParentSplitState n) :
    (encodeParentSplitState st).length =
      2 * st.remF.length + 3 * st.remE.length + n +
        3 * st.fNext.length + 3 * st.hEven.length + 5 := by
  simp only [encodeParentSplitState, List.cons_append, List.length_cons, List.length_append,
    length_encodeList, length_encodeEdgeList, length_encodeWeightedEdgeList, length_encodeFinFun]
  omega

/-- Pure in-memory `StepMachine` splitting `allW` into `(F_next, H_even)` in `O(|allW| + |F_unw|)`
steps using `O(1)` parent-array lookups (`fParent`). -/
@[expose]
def parentSplitMachine (n : ℕ) :
    StepMachine n (List (WeightedEdge n) × List (Fin n × Fin n))
      (List (WeightedEdge n) × List (WeightedEdge n)) where
  State := ParentSplitState n
  encode := encodeParentSplitState
  encode_injective := encodeParentSplitState_injective
  init p :=
    { phase := 0, remF := p.2, remE := p.1, fParent := fun _ ↦ none, fNext := [], hEven := [] }
  isHalted st := decide (st.phase = 2)
  query _ := .none
  transition st _ :=
    if st.phase = 0 then
      match st.remF with
      | [] => ({ st with phase := 1 }, none)
      | (u, p) :: rest =>
        ({ st with remF := rest, fParent := Function.update st.fParent u (some p) }, none)
    else if st.phase = 1 then
      match st.remE with
      | [] => ({ st with phase := 2 }, none)
      | (a, b, w) :: rest =>
        if st.fParent a = some b then
          ({ st with
              remE := rest, fParent := Function.update st.fParent a none,
              fNext := (a, b, w) :: st.fNext }, none)
        else if st.fParent b = some a then
          ({ st with
              remE := rest, fParent := Function.update st.fParent b none,
              fNext := (a, b, w) :: st.fNext }, none)
        else
          ({ st with remE := rest, hEven := (a, b, w) :: st.hEven }, none)
    else (st, none)
  result st := (st.fNext, st.hEven)

private def fpEdgeCount {n : ℕ} (fp : Fin n → Option (Fin n)) (x y : Fin n) : ℕ :=
  (if fp x = some y then 1 else 0) + (if fp y = some x then 1 else 0)

/-- Execution theorem for `parentSplitMachine n`. -/
theorem parentSplitMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (allW : List (WeightedEdge n)) (F_unw : List (Fin n × Fin n)) (B_E : ℕ)
    (hBE : allW.length ≤ B_E) (hBF : F_unw.length ≤ n)
    (hFforest : IsForestEdges F_unw) (hFnd : (F_unw.map Prod.fst).Nodup)
    (hFle : ∀ x y : Fin n, edgeCount F_unw x y ≤ edgeCount (stripWeights allW) x y) :
    ∃ sf : ParentSplitState n,
      (parentSplitMachine n).ExecutesWithin G (allW, F_unw)
        (B_E + n + 2) (3 * B_E + 3 * n + 5) sf [] ∧
      let (fNext, hEven) := (parentSplitMachine n).result sf
      (∀ e ∈ fNext, e ∈ allW) ∧
      (∀ e ∈ hEven, e ∈ allW) ∧
      (∀ x y : Fin n, edgeCount (stripWeights fNext) x y = edgeCount F_unw x y) ∧
      (∀ x y : Fin n,
        edgeCount (stripWeights fNext) x y + edgeCount (stripWeights hEven) x y =
          edgeCount (stripWeights allW) x y) ∧
      (∀ x y : Fin n,
        weightedEdgeCount fNext x y + weightedEdgeCount hEven x y = weightedEdgeCount allW x y) ∧
      fNext.length + hEven.length = allW.length := by
  -- Phase 0: load `F_unw` into `fParent` in `F_unw.length + 1` steps.
  have hph0 : ∀ (rem : List (Fin n × Fin n)) (fp : Fin n → Option (Fin n)),
      (rem.map Prod.fst).Nodup →
      (∀ e ∈ rem, fp e.1 = none) →
      let s0 : ParentSplitState n :=
        { phase := 0, remF := rem, remE := allW, fParent := fp, fNext := [], hEven := [] }
      ∃ fp1 : Fin n → Option (Fin n),
        (parentSplitMachine n).run G (rem.length + 1) s0 =
          ({ s0 with phase := 1, remF := [], fParent := fp1 }, []) ∧
        (∀ u p : Fin n, fp1 u = some p ↔ fp u = some p ∨ (u, p) ∈ rem) ∧
        ∀ t ≤ rem.length + 1,
          let st := ((parentSplitMachine n).run G t s0).1
          st.remF.length ≤ rem.length ∧ st.remE = allW ∧ st.fNext = [] ∧ st.hEven = [] := by
    intro rem
    induction rem with
    | nil =>
      intro fp _ _
      let s0 : ParentSplitState n :=
        { phase := 0, remF := [], remE := allW, fParent := fp, fNext := [], hEven := [] }
      have hnot : (parentSplitMachine n).isHalted s0 = false := by simp [parentSplitMachine, s0]
      have hstep : (parentSplitMachine n).transition s0
          (G.answer ((parentSplitMachine n).query s0)) = ({ s0 with phase := 1 }, none) := by
        simp [parentSplitMachine, s0]
      refine ⟨fp, ?_, fun u p ↦ by simp, fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨le_refl _, rfl, rfl, rfl⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨le_refl _, rfl, rfl, rfl⟩
    | cons e rest ih =>
      intro fp hnd hnone
      rcases e with ⟨u, p⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      let s0 : ParentSplitState n :=
        { phase := 0, remF := (u, p) :: rest, remE := allW, fParent := fp,
          fNext := [], hEven := [] }
      have hnot : (parentSplitMachine n).isHalted s0 = false := by simp [parentSplitMachine, s0]
      let fp' := Function.update fp u (some p)
      let s1 : ParentSplitState n := { s0 with remF := rest, fParent := fp' }
      have hstep : (parentSplitMachine n).transition s0
          (G.answer ((parentSplitMachine n).query s0)) = (s1, none) := by
        simp [parentSplitMachine, s0, s1, fp']
      have hnone' : ∀ e' ∈ rest, fp' e'.1 = none := by
        intro e' he'
        have hne : e'.1 ≠ u := fun hEq ↦ hnd.1 (List.mem_map.mpr ⟨e', he', hEq⟩)
        dsimp only [fp']; rw [Function.update_of_ne hne]
        exact hnone e' (List.mem_cons_of_mem _ he')
      obtain ⟨fp1, hr, hiff, hsp⟩ := ih fp' hnd.2 hnone'
      refine ⟨fp1, ?_, fun x y ↦ ?_, fun t ht ↦ ?_⟩
      · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
          hstep]
        dsimp only; exact hr
      · rw [hiff x y, List.mem_cons]
        by_cases hxu : x = u
        · subst hxu
          have hfpU : fp x = none := hnone (x, p) List.mem_cons_self
          have hnotR : (x, y) ∉ rest := fun hm ↦ hnd.1 (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
          simp [fp', Function.update_self, hfpU, hnotR, eq_comm]
        · simp [fp', hxu]
      · cases t with
        | zero => exact ⟨le_refl _, rfl, rfl, rfl⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          obtain ⟨a, b, c, d⟩ := hsp t' (by simp only [List.length_cons] at ht; omega)
          dsimp only [s1, s0] at a ⊢
          exact ⟨by simp only [List.length_cons]; omega, b, c, d⟩
  obtain ⟨fp1, hrun0, hfp1Iff, hsp0⟩ := hph0 F_unw (fun _ ↦ none) hFnd (fun _ _ ↦ rfl)
  obtain ⟨hFloop, hFsimp, _⟩ := isForestEdges_iff.mp hFforest
  have hfp1Char : ∀ u p : Fin n, fp1 u = some p ↔ (u, p) ∈ F_unw := fun u p ↦ by
    simpa using hfp1Iff u p
  have hfp1Loopless : ∀ x : Fin n, fp1 x ≠ some x := fun x h ↦
    hFloop (x, x) ((hfp1Char x x).mp h) rfl
  have hfp1Asym : ∀ x y : Fin n, ¬ (fp1 x = some y ∧ fp1 y = some x) := by
    intro x y ⟨h1, h2⟩
    have hm1 : (x, y) ∈ F_unw := (hfp1Char x y).mp h1
    have hm2 : (y, x) ∈ F_unw := (hfp1Char y x).mp h2
    have hxy : x ≠ y := hFloop (x, y) hm1
    have hge2 : 2 ≤ edgeCount F_unw x y := by
      have hcnt2 : ∀ l : List (Fin n × Fin n), (l.map Prod.fst).Nodup →
          (x, y) ∈ l → (y, x) ∈ l → 2 ≤ edgeCount l x y := by
        intro l
        induction l with
        | nil => intro _ hm _; exact (List.not_mem_nil hm).elim
        | cons e t ih =>
          intro hnd hm1' hm2'
          rw [List.map_cons, List.nodup_cons] at hnd
          rw [edgeCount_cons]
          rcases List.mem_cons.mp hm1' with rfl | h1'
          · rcases List.mem_cons.mp hm2' with hEq | h2'
            · exact (hxy (Prod.mk.inj hEq).1.symm).elim
            · have hpos : 0 < edgeCount t x y :=
                (edgeCount_pos_iff t x y).mpr ⟨(y, x), h2', Sym2.eq_swap⟩
              rw [ite_eq_left rfl]; omega
          · rcases List.mem_cons.mp hm2' with rfl | h2'
            · have hpos : 0 < edgeCount t x y :=
                (edgeCount_pos_iff t x y).mpr ⟨(x, y), h1', rfl⟩
              rw [ite_eq_left Sym2.eq_swap]; omega
            · have := ih hnd.2 h1' h2'; omega
      exact hcnt2 F_unw hFnd hm1 hm2
    have hle1 := hFsimp x y
    omega
  have hfp1Cnt : ∀ x y : Fin n, fpEdgeCount fp1 x y = edgeCount F_unw x y := by
    intro x y
    have hle1 := hFsimp x y
    by_cases h1 : fp1 x = some y
    · have h2 : fp1 y ≠ some x := fun hy ↦ hfp1Asym x y ⟨h1, hy⟩
      have hpos : 0 < edgeCount F_unw x y :=
        (edgeCount_pos_iff F_unw x y).mpr ⟨(x, y), (hfp1Char x y).mp h1, rfl⟩
      simp only [fpEdgeCount, ite_eq_left h1, ite_eq_right h2]; omega
    · by_cases h2 : fp1 y = some x
      · have hpos : 0 < edgeCount F_unw x y :=
          (edgeCount_pos_iff F_unw x y).mpr ⟨(y, x), (hfp1Char y x).mp h2, Sym2.eq_swap⟩
        simp only [fpEdgeCount, ite_eq_right h1, ite_eq_left h2]; omega
      · have h0 : edgeCount F_unw x y = 0 := by
          by_contra hnz
          obtain ⟨e, he, hsym⟩ := (edgeCount_pos_iff F_unw x y).mp (Nat.pos_of_ne_zero hnz)
          rcases Sym2.eq_iff.mp hsym with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact h1 ((hfp1Char x y).mpr (by rw [← h1', ← h2']; exact he))
          · exact h2 ((hfp1Char y x).mpr (by rw [← h1', ← h2']; exact he))
        simp only [fpEdgeCount, ite_eq_right h1, ite_eq_right h2, h0]
  -- Phase 1: partition `remE` in `remE.length + 1` steps.
  have hph1 : ∀ (rem : List (WeightedEdge n)) (fp : Fin n → Option (Fin n))
      (fn he : List (WeightedEdge n)),
      (∀ e ∈ rem, e ∈ allW) → (∀ e ∈ fn, e ∈ allW) → (∀ e ∈ he, e ∈ allW) →
      (∀ x : Fin n, fp x ≠ some x) →
      (∀ x y : Fin n, ¬ (fp x = some y ∧ fp y = some x)) →
      (∀ x y : Fin n, fpEdgeCount fp x y ≤ edgeCount (stripWeights rem) x y) →
      (∀ x y : Fin n, edgeCount (stripWeights fn) x y + fpEdgeCount fp x y = edgeCount F_unw x y) →
      (∀ x y : Fin n,
        edgeCount (stripWeights fn) x y + edgeCount (stripWeights he) x y +
          edgeCount (stripWeights rem) x y = edgeCount (stripWeights allW) x y) →
      (∀ x y : Fin n,
        weightedEdgeCount fn x y + weightedEdgeCount he x y + weightedEdgeCount rem x y =
          weightedEdgeCount allW x y) →
      rem.length + fn.length + he.length = allW.length →
      let s0 : ParentSplitState n :=
        { phase := 1, remF := [], remE := rem, fParent := fp, fNext := fn, hEven := he }
      ∃ sf : ParentSplitState n,
        (parentSplitMachine n).run G (rem.length + 1) s0 = (sf, []) ∧
        (parentSplitMachine n).isHalted sf = true ∧
        (∀ e ∈ sf.fNext, e ∈ allW) ∧ (∀ e ∈ sf.hEven, e ∈ allW) ∧
        (∀ x y : Fin n, edgeCount (stripWeights sf.fNext) x y = edgeCount F_unw x y) ∧
        (∀ x y : Fin n,
          edgeCount (stripWeights sf.fNext) x y + edgeCount (stripWeights sf.hEven) x y =
            edgeCount (stripWeights allW) x y) ∧
        (∀ x y : Fin n,
          weightedEdgeCount sf.fNext x y + weightedEdgeCount sf.hEven x y =
            weightedEdgeCount allW x y) ∧
        sf.fNext.length + sf.hEven.length = allW.length ∧
        ∀ t ≤ rem.length + 1,
          let st := ((parentSplitMachine n).run G t s0).1
          st.remF = [] ∧ st.remE.length + st.fNext.length + st.hEven.length = allW.length := by
    intro rem
    induction rem with
    | nil =>
      intro fp fn he _ hfnMem hheMem _ _ hle0 hfnEq hecEq hwcEq hlenEq
      let s0 : ParentSplitState n :=
        { phase := 1, remF := [], remE := [], fParent := fp, fNext := fn, hEven := he }
      let sf : ParentSplitState n := { s0 with phase := 2 }
      have hnot : (parentSplitMachine n).isHalted s0 = false := by simp [parentSplitMachine, s0]
      have hstep : (parentSplitMachine n).transition s0
          (G.answer ((parentSplitMachine n).query s0)) = (sf, none) := by
        simp [parentSplitMachine, s0, sf]
      have hfp0 : ∀ x y : Fin n, fpEdgeCount fp x y = 0 := fun x y ↦ by
        have h := hle0 x y; simp only [stripWeights_nil, edgeCount_nil] at h; omega
      refine ⟨sf, ?_, by simp [parentSplitMachine, sf], hfnMem, hheMem, fun x y ↦ ?_,
        fun x y ↦ ?_, fun x y ↦ ?_,
        by dsimp only [sf, s0]; simp only [List.length_nil] at hlenEq; omega,
        fun t ht ↦ ?_⟩
      · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        rfl
      · have := hfnEq x y; rw [hfp0 x y] at this; omega
      · have := hecEq x y; simp only [stripWeights_nil, edgeCount_nil] at this; omega
      · have := hwcEq x y; simp only [weightedEdgeCount_nil] at this; omega
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
        · exact ⟨rfl, hlenEq⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          exact ⟨rfl, hlenEq⟩
    | cons ed rest ih =>
      intro fp fn he hremMem hfnMem hheMem hloop hasym hleR hfnEq hecEq hwcEq hlenEq
      rcases ed with ⟨a, b, w⟩
      have habMem : (a, b, w) ∈ allW := hremMem (a, b, w) List.mem_cons_self
      have hrestMem : ∀ e ∈ rest, e ∈ allW := fun e he' ↦ hremMem e (List.mem_cons_of_mem _ he')
      let s0 : ParentSplitState n :=
        { phase := 1, remF := [], remE := (a, b, w) :: rest, fParent := fp, fNext := fn,
          hEven := he }
      have hnot : (parentSplitMachine n).isHalted s0 = false := by simp [parentSplitMachine, s0]
      have hupdClear : ∀ (u v : Fin n), fp u = some v →
          let fp' := Function.update fp u none
          (∀ x : Fin n, fp' x ≠ some x) ∧
          (∀ x y : Fin n, ¬ (fp' x = some y ∧ fp' y = some x)) ∧
          (∀ x y : Fin n, fpEdgeCount fp' x y + (if s(u, v) = s(x, y) then 1 else 0) =
            fpEdgeCount fp x y) := by
        intro u v huv
        let fp' := Function.update fp u none
        have huvNe : u ≠ v := fun hEq ↦ hloop u (hEq ▸ huv)
        have hvuNe : fp v ≠ some u := fun h ↦ hasym u v ⟨huv, h⟩
        refine ⟨fun x hx ↦ ?_, fun x y ⟨h1, h2⟩ ↦ ?_, fun x y ↦ ?_⟩
        · by_cases hxu : x = u
          · subst hxu; rw [Function.update_self] at hx; cases hx
          · rw [Function.update_of_ne hxu] at hx; exact hloop x hx
        · by_cases hxu : x = u
          · subst hxu; rw [Function.update_self] at h1; cases h1
          · by_cases hyu : y = u
            · subst hyu; rw [Function.update_self] at h2; cases h2
            · rw [Function.update_of_ne hxu] at h1; rw [Function.update_of_ne hyu] at h2
              exact hasym x y ⟨h1, h2⟩
        · simp only [fpEdgeCount]
          by_cases hsym : s(u, v) = s(x, y)
          · rw [ite_eq_left hsym]
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [Function.update_self, Function.update_of_ne huvNe.symm, huv, hvuNe]
            · simp [Function.update_self, Function.update_of_ne huvNe.symm, huv, hvuNe]
          · rw [ite_eq_right hsym, add_zero]
            have h1 : (fp' x = some y) ↔ (fp x = some y) := by
              dsimp only [fp']
              by_cases hxu : x = u
              · subst hxu; rw [Function.update_self]
                have hyv : y ≠ v := fun h ↦ hsym (by rw [h])
                simp [huv, hyv.symm]
              · rw [Function.update_of_ne hxu]
            have h2 : (fp' y = some x) ↔ (fp y = some x) := by
              dsimp only [fp']
              by_cases hyu : y = u
              · subst hyu; rw [Function.update_self]
                have hxv : x ≠ v := fun h ↦ hsym (by rw [h, Sym2.eq_swap])
                simp [huv, hxv.symm]
              · rw [Function.update_of_ne hyu]
            dsimp only [fp'] at h1 h2
            simp only [h1, h2]
      by_cases hfa : fp a = some b
      · let fp' := Function.update fp a none
        let s1 : ParentSplitState n :=
          { s0 with remE := rest, fParent := fp', fNext := (a, b, w) :: fn }
        have hstep : (parentSplitMachine n).transition s0
            (G.answer ((parentSplitMachine n).query s0)) = (s1, none) := by
          simp [parentSplitMachine, s0, s1, fp', hfa]
        obtain ⟨hlp', hasym', hcnt'⟩ := hupdClear a b hfa
        obtain ⟨sf, hr, hh, hm1, hm2, hfeq, hec, hwc, hlenF, hsp⟩ :=
          ih fp' ((a, b, w) :: fn) he hrestMem
            (fun e he' ↦ (List.mem_cons.mp he').elim (· ▸ habMem) (hfnMem e)) hheMem
            hlp' hasym'
            (fun x y ↦ by
              have h1 := hleR x y; rw [stripWeights_cons, edgeCount_cons] at h1
              have h2 := hcnt' x y; dsimp only [fp'] at h1 h2 ⊢; omega)
            (fun x y ↦ by
              have h1 := hfnEq x y; have h2 := hcnt' x y
              rw [stripWeights_cons, edgeCount_cons]; dsimp only [fp'] at h1 h2 ⊢; omega)
            (fun x y ↦ by
              have h1 := hecEq x y
              simp only [stripWeights_cons, edgeCount_cons] at h1 ⊢; omega)
            (fun x y ↦ by
              have h1 := hwcEq x y
              simp only [weightedEdgeCount_cons] at h1 ⊢; omega)
            (by simp only [List.length_cons] at hlenEq ⊢; omega)
        refine ⟨sf, ?_, hh, hm1, hm2, hfeq, hec, hwc, hlenF, fun t ht ↦ ?_⟩
        · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
            hstep]
          dsimp only; exact hr
        · cases t with
          | zero => exact ⟨rfl, hlenEq⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only; exact hsp t' (by simp only [List.length_cons] at ht; omega)
      · by_cases hfb : fp b = some a
        · let fp' := Function.update fp b none
          let s1 : ParentSplitState n :=
            { s0 with remE := rest, fParent := fp', fNext := (a, b, w) :: fn }
          have hstep : (parentSplitMachine n).transition s0
              (G.answer ((parentSplitMachine n).query s0)) = (s1, none) := by
            simp [parentSplitMachine, s0, s1, fp', hfa, hfb]
          obtain ⟨hlp', hasym', hcnt'⟩ := hupdClear b a hfb
          obtain ⟨sf, hr, hh, hm1, hm2, hfeq, hec, hwc, hlenF, hsp⟩ :=
            ih fp' ((a, b, w) :: fn) he hrestMem
              (fun e he' ↦ (List.mem_cons.mp he').elim (· ▸ habMem) (hfnMem e)) hheMem
              hlp' hasym'
              (fun x y ↦ by
                have h1 := hleR x y; rw [stripWeights_cons, edgeCount_cons] at h1
                have h2 := hcnt' x y; rw [Sym2.eq_swap] at h2; dsimp only [fp'] at h1 h2 ⊢; omega)
              (fun x y ↦ by
                have h1 := hfnEq x y; have h2 := hcnt' x y; rw [Sym2.eq_swap] at h2
                rw [stripWeights_cons, edgeCount_cons]; dsimp only [fp'] at h1 h2 ⊢; omega)
              (fun x y ↦ by
                have h1 := hecEq x y
                simp only [stripWeights_cons, edgeCount_cons] at h1 ⊢; omega)
              (fun x y ↦ by
                have h1 := hwcEq x y
                simp only [weightedEdgeCount_cons] at h1 ⊢; omega)
              (by simp only [List.length_cons] at hlenEq ⊢; omega)
          refine ⟨sf, ?_, hh, hm1, hm2, hfeq, hec, hwc, hlenF, fun t ht ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
              hstep]
            dsimp only; exact hr
          · cases t with
            | zero => exact ⟨rfl, hlenEq⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only; exact hsp t' (by simp only [List.length_cons] at ht; omega)
        · let s1 : ParentSplitState n := { s0 with remE := rest, hEven := (a, b, w) :: he }
          have hstep : (parentSplitMachine n).transition s0
              (G.answer ((parentSplitMachine n).query s0)) = (s1, none) := by
            simp [parentSplitMachine, s0, s1, hfa, hfb]
          obtain ⟨sf, hr, hh, hm1, hm2, hfeq, hec, hwc, hlenF, hsp⟩ :=
            ih fp fn ((a, b, w) :: he) hrestMem hfnMem
              (fun e he' ↦ (List.mem_cons.mp he').elim (· ▸ habMem) (hheMem e))
              hloop hasym
              (fun x y ↦ by
                have h1 := hleR x y; rw [stripWeights_cons, edgeCount_cons] at h1
                by_cases hsym : s(a, b) = s(x, y)
                · have hfp0 : fpEdgeCount fp x y = 0 := by
                    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                      simp [fpEdgeCount, hfa, hfb]
                  omega
                · rw [ite_eq_right hsym] at h1; omega)
              hfnEq
              (fun x y ↦ by
                have h1 := hecEq x y
                simp only [stripWeights_cons, edgeCount_cons] at h1 ⊢; omega)
              (fun x y ↦ by
                have h1 := hwcEq x y
                simp only [weightedEdgeCount_cons] at h1 ⊢; omega)
              (by simp only [List.length_cons] at hlenEq ⊢; omega)
          refine ⟨sf, ?_, hh, hm1, hm2, hfeq, hec, hwc, hlenF, fun t ht ↦ ?_⟩
          · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
              hstep]
            dsimp only; exact hr
          · cases t with
            | zero => exact ⟨rfl, hlenEq⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only; exact hsp t' (by simp only [List.length_cons] at ht; omega)
  obtain ⟨sf, hrun1, hhalt1, hm1, hm2, hfeq, hec, hwc, hlenF, hsp1⟩ :=
    hph1 allW fp1 [] [] (fun _ h ↦ h) (fun _ h ↦ (List.not_mem_nil h).elim)
      (fun _ h ↦ (List.not_mem_nil h).elim) hfp1Loopless hfp1Asym
      (fun x y ↦ by rw [hfp1Cnt x y]; exact hFle x y)
      (fun x y ↦ by simp [stripWeights_nil, edgeCount_nil, hfp1Cnt x y])
      (fun x y ↦ by simp [stripWeights_nil, edgeCount_nil])
      (fun x y ↦ by simp [weightedEdgeCount_nil]) (by simp)
  let sMid : ParentSplitState n :=
    { phase := 1, remF := [], remE := allW, fParent := fp1, fNext := [], hEven := [] }
  have hrun0' : (parentSplitMachine n).run G (F_unw.length + 1)
      ((parentSplitMachine n).init (allW, F_unw)) = (sMid, []) := hrun0
  have hrunTot : (parentSplitMachine n).run G ((F_unw.length + 1) + (allW.length + 1))
      ((parentSplitMachine n).init (allW, F_unw)) = (sf, []) := by
    rw [StepMachine.run_add (parentSplitMachine n) G (F_unw.length + 1) (allW.length + 1) _,
      hrun0']
    dsimp only; exact hrun1
  have hspTot : ∀ t ≤ (F_unw.length + 1) + (allW.length + 1),
      (parentSplitMachine n).wordSize
        ((parentSplitMachine n).run G t ((parentSplitMachine n).init (allW, F_unw))).1 ≤
      3 * B_E + 3 * n + 5 := by
    intro t ht
    by_cases h1 : t ≤ F_unw.length + 1
    · set st : ParentSplitState n :=
        ((parentSplitMachine n).run G t
          { phase := 0, remF := F_unw, remE := allW, fParent := fun _ ↦ none, fNext := [],
            hEven := [] }).1
      change (encodeParentSplitState st).length ≤ 3 * B_E + 3 * n + 5
      rw [length_encodeParentSplitState st]
      obtain ⟨a, b, c, d⟩ := hsp0 t h1
      dsimp only [st]
      rw [b, c, d]; simp only [List.length_nil]; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show F_unw.length + 1 ≤ t by omega)
      rw [StepMachine.run_add (parentSplitMachine n) G (F_unw.length + 1) d _, hrun0']
      dsimp only
      set st : ParentSplitState n := ((parentSplitMachine n).run G d sMid).1
      change (encodeParentSplitState st).length ≤ 3 * B_E + 3 * n + 5
      rw [length_encodeParentSplitState st]
      obtain ⟨a, b⟩ := hsp1 d (by omega)
      dsimp only [st, sMid]
      rw [a]; simp only [List.length_nil]; omega
  refine ⟨sf, (StepMachine.ExecutesWithin.mk hrunTot hhalt1 hspTot).mono (by omega) (le_refl _),
    hm1, hm2, hfeq, hec, hwc, hlenF⟩

/-- Composed Section 3.3 weighted forest-splitting machine (`main.tex` Section 3.3): takes
`(F_prev, batchEdges)` with `|F_prev| + |batchEdges| ≤ 5n` and outputs `(F_next, H_even)` in
`O(n)` steps and `O(n)` words. -/
@[expose]
def weightedForestSplitMachine (n : ℕ) :
    StepMachine n (List (WeightedEdge n) × List (WeightedEdge n))
      (List (WeightedEdge n) × List (WeightedEdge n)) :=
  ((mergeStripMachine n).comp
    ((sparseForestMachine n).carry (List (WeightedEdge n))
      encodeWeightedEdgeList encodeWeightedEdgeList_injective)).comp
    (parentSplitMachine n)

/-- **Section 3.3 Weighted Forest-Splitting Execution Theorem**: for `F_prev.length +
batchEdges.length ≤ B_E`, `weightedForestSplitMachine n` runs in `≤ 5 * B_E + 5 * n + 6` steps
and `≤ 7 * B_E + 9 * n + 10` words (`query := .none`, `out = []`), returning `(F_next, H_even)`
such that `stripWeights F_next` is a forest (`F_next.length < n` when `0 < n`), `stripWeights
H_even` is even at every vertex, every edge of `F_next` and `H_even` comes from `F_prev` or
`batchEdges`, and `(F_next, H_even)` partitions `F_prev ++ batchEdges` in both unweighted and
weighted multiplicities. -/
theorem weightedForestSplitMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (F_prev batchEdges : List (WeightedEdge n)) (B_E : ℕ) (hnPos : 0 < n)
    (hB : F_prev.length + batchEdges.length ≤ B_E) :
    ∃ (sf : (weightedForestSplitMachine n).State) (fNext hEven : List (WeightedEdge n)),
      (weightedForestSplitMachine n).ExecutesWithin G (F_prev, batchEdges)
        (5 * B_E + 5 * n + 6) (7 * B_E + 9 * n + 10) sf [] ∧
      (weightedForestSplitMachine n).result sf = (fNext, hEven) ∧
      IsForestEdges (stripWeights fNext) ∧
      fNext.length < n ∧
      hEven.length ≤ B_E ∧
      (∀ v : Fin n, Even (edgeListDegree (stripWeights hEven) v)) ∧
      (∀ e ∈ fNext, e ∈ F_prev ∨ e ∈ batchEdges) ∧
      (∀ e ∈ hEven, e ∈ F_prev ∨ e ∈ batchEdges) ∧
      (∀ x y : Fin n,
        weightedEdgeCount fNext x y + weightedEdgeCount hEven x y =
          weightedEdgeCount F_prev x y + weightedEdgeCount batchEdges x y) ∧
      (∀ x y : Fin n,
        edgeCount (stripWeights fNext) x y + edgeCount (stripWeights hEven) x y =
          edgeCount (stripWeights F_prev) x y + edgeCount (stripWeights batchEdges) x y) := by
  obtain ⟨sfM, hexecM, hallU, hallLen, hallMem, hallWC, hallEC⟩ :=
    mergeStripMachine_executesWithin G F_prev batchEdges B_E hB
  set allW := sfM.allW
  set allU := sfM.allU
  have hallULen : allU.length ≤ B_E := by rw [hallU, length_stripWeights]; omega
  obtain ⟨sfF, hexecF, hFunwEq, hFunwFor, hFunwLe, hFunwEv⟩ :=
    sparseForestMachine_executesWithin G allU B_E hallULen
  set F_unw := (sparseForestMachine n).result sfF
  have hallWenc : (encodeWeightedEdgeList allW).length ≤ 3 * B_E := by
    rw [length_encodeWeightedEdgeList]; omega
  have hcarryF := hexecF.carry encodeWeightedEdgeList encodeWeightedEdgeList_injective hallWenc
  have hFunwLen : F_unw.length < n := hFunwFor.length_lt hnPos
  have hFunwNd : (F_unw.map Prod.fst).Nodup := by
    rw [hFunwEq]; exact forestLemmaEdges_nodup_fst (edgesToAdjArray allU)
  obtain ⟨sfP, hexecP, hfnMem, hheMem, hfnEC, hsumEC, hsumWC, hsumLen⟩ :=
    parentSplitMachine_executesWithin G allW F_unw B_E (by omega) (le_of_lt hFunwLen)
      hFunwFor hFunwNd (by rw [← hallU]; exact hFunwLe)
  set fNext := sfP.fNext
  set hEven := sfP.hEven
  have h1 := hexecM.comp (by
    change ((sparseForestMachine n).carry (List (WeightedEdge n))
      encodeWeightedEdgeList encodeWeightedEdgeList_injective).ExecutesWithin G
      (allW, allU) _ _ _ _
    exact hcarryF)
  have h2 := h1.comp (by
    change (parentSplitMachine n).ExecutesWithin G (allW, F_unw) _ _ _ _
    exact hexecP)
  have hfNextFor : IsForestEdges (stripWeights fNext) :=
    hFunwFor.of_le fun x y ↦ le_of_eq (hfnEC x y)
  have hfNextLen : fNext.length < n := by
    rw [← length_stripWeights]; exact hfNextFor.length_lt hnPos
  have hhEvenEv : ∀ v : Fin n, Even (edgeListDegree (stripWeights hEven) v) := by
    intro v
    have hdegSum : edgeListDegree (stripWeights fNext) v + edgeListDegree (stripWeights hEven) v =
        edgeListDegree allU v := by
      rw [hallU, edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self]
      have h1' : (∑ u : Fin n, edgeCount (stripWeights fNext) v u) +
          (∑ u : Fin n, edgeCount (stripWeights hEven) v u) =
          ∑ u : Fin n, edgeCount (stripWeights allW) v u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hsumEC v u
      have h2' := hsumEC v v
      omega
    have hdegFn : edgeListDegree (stripWeights fNext) v = edgeListDegree F_unw v := by
      rw [edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self, hfnEC v v]
      rw [Finset.sum_congr rfl fun u _ ↦ hfnEC v u]
    have hEq : edgeListDegree allU v - edgeListDegree F_unw v =
        edgeListDegree (stripWeights hEven) v := by omega
    rw [← hEq]; exact hFunwEv v
  refine ⟨.inr sfP, fNext, hEven, ?_, rfl, hfNextFor, hfNextLen, by omega, hhEvenEv,
    fun e he ↦ hallMem e (hfnMem e he), fun e he ↦ hallMem e (hheMem e he),
    fun x y ↦ (hsumWC x y).trans (hallWC x y),
    fun x y ↦ (hsumEC x y).trans (hallU ▸ hallEC x y)⟩
  · change (((mergeStripMachine n).comp
        ((sparseForestMachine n).carry (List (WeightedEdge n))
          encodeWeightedEdgeList encodeWeightedEdgeList_injective)).comp
        (parentSplitMachine n)).ExecutesWithin G (F_prev, batchEdges)
      (5 * B_E + 5 * n + 6) (7 * B_E + 9 * n + 10) (.inr sfP) []
    simpa only [List.append_nil] using h2.mono (by omega) (by omega)

end ParentSplit

end Papers.arxiv_2608_19081
