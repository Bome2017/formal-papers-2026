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

public import Papers.arxiv_2608_19081.BatchEmit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 3.3 Composed Batched Virtual-Edge Main Phase (`mainPhaseMachine`)

This module composes the four linear-time sub-machines of `main.tex` Section 3.3 into a single
batch iteration `batchStepMachine n` and loops it via `StepMachine.loopUnit` to obtain
`mainPhaseMachine n`:

1. `batchScanMachine n`: streams `N_i, ..., N_{j-1}` from `G - S` (`≤ 4n` odd-weight virtual
   edges, `j < n → n ≤ rowSum`).
2. `weightedForestSplitMachine n`: applies the Forest Lemma to `F_{i-1} + batch` (`≤ 5n` edges)
   producing `(F_j, H_even)`.
3. `hierholzerMachine n`: decomposes `H_even` into non-empty component circuits `cs`.
4. `batchAnchorEmitMachine n`: anchors each circuit in `[i, j)` (via `circuit_touches_batch`),
   streams expanded virtual edges on-the-fly (`O(1)` words), and interleaves `W_k`.

The main theorem `mainPhaseMachine_executesWithin` establishes Eq. (1) across all batches, proves
`F_n = []` by `IsForestEdges.eq_nil_of_even`, and proves total time `≤ 259 * G.numEdges + 127 * n`
and space `≤ 85 * n + 25` words for both closed Eulerian tours (`endV = order 0`) and open
Eulerian walks (`endV = dst`).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Batch Loop Context Encodings and Composed Batch Step Machine -/

section MainPhase

/-- State passed between iterations of `batchStepMachine n`: `(setup, startK, forest)`. -/
abbrev BatchLoopState (n : ℕ) := SetupOutput n × ℕ × List (WeightedEdge n)

/-- Prefix-free encoding of `SetupOutput n = (SetupSplit n, S_sub)`. -/
def encodeSetupOutput {n : ℕ} (so : SetupOutput n) : List ℕ :=
  encodeSetupSplit so.1 ++ encodeFinList so.2

/-- `encodeSetupOutput` is injective. -/
theorem encodeSetupOutput_injective {n : ℕ} : Function.Injective (@encodeSetupOutput n) := by
  intro ⟨sp₁, sub₁⟩ ⟨sp₂, sub₂⟩ h
  obtain ⟨hsp, hsub⟩ := encodeSetupSplit_append_inj h
  have hsub' : sub₁ = sub₂ := by
    have h' : encodeFinList sub₁ ++ [] = encodeFinList sub₂ ++ [] := by simpa using hsub
    exact (encodeFinList_append_inj h').1
  exact Prod.ext hsp hsub'

/-- Exact word length of `encodeSetupOutput`. -/
theorem length_encodeSetupOutput {n : ℕ} (so : SetupOutput n) :
    (encodeSetupOutput so).length =
      2 * (∑ i : Fin n, (so.1.2.2 i).length) + (∑ v : Fin n, (so.2 v).length) + 4 * n := by
  simp only [encodeSetupOutput, List.length_append, length_encodeSetupSplit, length_encodeFinList]
  omega

/-- Prefix-free encoding of `BatchLoopState n`. -/
def encodeBatchLoopState {n : ℕ} (st : BatchLoopState n) : List ℕ :=
  st.2.1 :: encodeList (encodeSetupOutput st.1) ++ encodeList (encodeWeightedEdgeList st.2.2)

/-- `encodeBatchLoopState` is injective. -/
theorem encodeBatchLoopState_injective {n : ℕ} : Function.Injective (@encodeBatchLoopState n) := by
  intro ⟨so₁, k₁, f₁⟩ ⟨so₂, k₂, f₂⟩ h
  simp only [encodeBatchLoopState, List.cons_append, List.cons.injEq] at h
  obtain ⟨hk, hrest⟩ := h
  obtain ⟨hso, hf⟩ := encodeList_append_inj hrest
  have hf' : encodeWeightedEdgeList f₁ = encodeWeightedEdgeList f₂ := by
    have h' : encodeList (encodeWeightedEdgeList f₁) ++ [] =
        encodeList (encodeWeightedEdgeList f₂) ++ [] := by simpa using hf
    exact (encodeList_append_inj h').1
  rw [hk, encodeSetupOutput_injective hso, encodeWeightedEdgeList_injective hf']

/-- Exact word length of `encodeBatchLoopState`. -/
theorem length_encodeBatchLoopState {n : ℕ} (st : BatchLoopState n) :
    (encodeBatchLoopState st).length =
      (encodeSetupOutput st.1).length + 3 * st.2.2.length + 3 := by
  simp only [encodeBatchLoopState, List.cons_append, List.length_cons, List.length_append,
    length_encodeList, length_encodeWeightedEdgeList]
  omega

/-- Prefix-free encoding of `(SetupOutput n, startK, endK)`. -/
def encodeSplitCtx {n : ℕ} (c : SetupOutput n × ℕ × ℕ) : List ℕ :=
  c.2.1 :: c.2.2 :: encodeSetupOutput c.1

/-- `encodeSplitCtx` is injective. -/
theorem encodeSplitCtx_injective {n : ℕ} : Function.Injective (@encodeSplitCtx n) := by
  intro ⟨so₁, a₁, b₁⟩ ⟨so₂, a₂, b₂⟩ h
  simp only [encodeSplitCtx, List.cons.injEq] at h
  rw [h.1, h.2.1, encodeSetupOutput_injective h.2.2]

/-- Exact word length of `encodeSplitCtx`. -/
theorem length_encodeSplitCtx {n : ℕ} (c : SetupOutput n × ℕ × ℕ) :
    (encodeSplitCtx c).length = (encodeSetupOutput c.1).length + 2 := by
  simp only [encodeSplitCtx, List.length_cons]

/-- Prefix-free encoding of `(SetupOutput n, startK, endK, fNext)`. -/
def encodeHierCtx {n : ℕ} (c : SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) : List ℕ :=
  c.2.1 :: c.2.2.1 :: encodeList (encodeSetupOutput c.1) ++
    encodeList (encodeWeightedEdgeList c.2.2.2)

/-- `encodeHierCtx` is injective. -/
theorem encodeHierCtx_injective {n : ℕ} : Function.Injective (@encodeHierCtx n) := by
  intro ⟨so₁, a₁, b₁, f₁⟩ ⟨so₂, a₂, b₂, f₂⟩ h
  simp only [encodeHierCtx, List.cons_append, List.cons.injEq] at h
  obtain ⟨ha, hb, hrest⟩ := h
  obtain ⟨hso, hf⟩ := encodeList_append_inj hrest
  have hf' : encodeWeightedEdgeList f₁ = encodeWeightedEdgeList f₂ := by
    have h' : encodeList (encodeWeightedEdgeList f₁) ++ [] =
        encodeList (encodeWeightedEdgeList f₂) ++ [] := by simpa using hf
    exact (encodeList_append_inj h').1
  rw [ha, hb, encodeSetupOutput_injective hso, encodeWeightedEdgeList_injective hf']

/-- Exact word length of `encodeHierCtx`. -/
theorem length_encodeHierCtx {n : ℕ} (c : SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) :
    (encodeHierCtx c).length = (encodeSetupOutput c.1).length + 3 * c.2.2.2.length + 4 := by
  simp only [encodeHierCtx, List.cons_append, List.length_cons, List.length_append,
    length_encodeList, length_encodeWeightedEdgeList]
  omega

/-- One complete Section 3.3 batch iteration (`main.tex` Section 3.3): scans a batch `N_i..N_{j-1}`,
splits `F_{i-1} + batch` into `(F_j, H_even)`, runs `hierholzerMachine` on `H_even`, anchors and
emits `C_k` expanded on-the-fly interleaved with `W_k`, and returns `some (setup, j, F_j)` if
`j < n` or `none` if `j = n`. -/
@[expose]
def batchStepMachine (n : ℕ) :
    StepMachine n (BatchLoopState n) (Option (BatchLoopState n)) :=
  let sA : StepMachine n (BatchLoopState n) (BatchLoopState n × (ℕ × List (WeightedEdge n))) :=
    ((batchScanMachine n).carry (BatchLoopState n) encodeBatchLoopState
      encodeBatchLoopState_injective).preMap
      fun st ↦ (st, (st.1.1.1, st.1.1.2.1, st.1.2, st.2.1))
  let sB : StepMachine n (BatchLoopState n × (ℕ × List (WeightedEdge n)))
      ((SetupOutput n × ℕ × ℕ) × (List (WeightedEdge n) × List (WeightedEdge n))) :=
    ((weightedForestSplitMachine n).carry (SetupOutput n × ℕ × ℕ) encodeSplitCtx
      encodeSplitCtx_injective).preMap
      fun p ↦ ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2, p.2.2))
  let sC : StepMachine n
      ((SetupOutput n × ℕ × ℕ) × (List (WeightedEdge n) × List (WeightedEdge n)))
      ((SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) × List (Fin n × List (IdEdge n))) :=
    ((hierholzerMachine n).carry (SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) encodeHierCtx
      encodeHierCtx_injective).preMap
      fun p ↦ ((p.1.1, p.1.2.1, p.1.2.2, p.2.1), p.2.2)
  let sD : StepMachine n
      ((SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) × List (Fin n × List (IdEdge n)))
      (Option (BatchLoopState n)) :=
    (((batchAnchorEmitMachine n).carry (BatchLoopState n) encodeBatchLoopState
      encodeBatchLoopState_injective).preMap
      fun p ↦ ((p.1.1, p.1.2.2.1, p.1.2.2.2), (p.1.1.1, p.1.2.1, p.1.2.2.1, p.2))).postMap
      fun r ↦ if r.1.2.1 < n then some r.1 else none
  ((sA.comp sB).comp sC).comp sD

/-- **Main Phase Machine (`main.tex` Section 3.3)**: initializes `(setup, 0, [])` and iterates
`batchStepMachine n` via `StepMachine.loopUnit` until `endK = n`. -/
@[expose]
def mainPhaseMachine (n : ℕ) : StepMachine n (SetupOutput n) Unit :=
  ((batchStepMachine n).loopUnit).preMap fun so ↦ (so, 0, [])

/-! ### 2. Single-Batch Correctness and Complexity -/

/-- Single-batch execution theorem for `batchStepMachine n`. -/
theorem batchStepMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (setup : SetupOutput n) (endV : Fin n) (hsetup : SetupInvariant G setup endV)
    {startK : ℕ} (hstartLt : startK < n) (F_prev : List (WeightedEdge n))
    (hFfor : IsForestEdges (stripWeights F_prev))
    (hFodd : ∀ e ∈ F_prev, Odd e.2.2 ∧ 0 < e.2.2) :
    let H := diffGraph G setup.2 hsetup.sub_sublist hsetup.sub_symm
    let order := setup.1.1
    let rank := setup.1.2.1
    let W := setup.1.2.2
    ∃ (sf : (batchStepMachine n).State) (endK : ℕ) (F_next : List (WeightedEdge n))
      (outB : List (Fin n × Fin n)),
      let rowSum := ∑ i : Fin n,
        if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0
      (batchStepMachine n).ExecutesWithin G (setup, startK, F_prev)
        (outB.length + 2 * rowSum + 126 * n) (85 * n + 25) sf outB ∧
      (batchStepMachine n).result sf =
        (if endK < n then some (setup, endK, F_next) else none) ∧
      startK < endK ∧ endK ≤ n ∧
      (endK < n → n ≤ rowSum) ∧
      IsForestEdges (stripWeights F_next) ∧
      (∀ e ∈ F_next, Odd e.2.2 ∧ 0 < e.2.2) ∧
      (∀ he : endK < n,
        IsValidWalk outB (order ⟨startK, hstartLt⟩) (order ⟨endK, he⟩)) ∧
      (endK = n → IsValidWalk outB (order ⟨startK, hstartLt⟩) endV) ∧
      (∀ x y : Fin n,
        edgeCount outB x y + weightedEdgeCount F_next x y =
          weightedEdgeCount F_prev x y + batchEdgeMult H rank startK endK x y +
          edgeCount (((List.finRange n).filter
            fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap W) x y) ∧
      (∀ v : Fin n,
        Even (edgeListDegree outB v - edgeListDegree (((List.finRange n).filter
          fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap W) v)) ∧
      (∀ v : Fin n,
        edgeListDegree (((List.finRange n).filter
          fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap W) v ≤
        edgeListDegree outB v) := by
  set H := diffGraph G setup.2 hsetup.sub_sublist hsetup.sub_symm
  set order := setup.1.1
  set rank := setup.1.2.1
  set W := setup.1.2.2
  have hnPos : 0 < n := hsetup.n_pos
  have hWsum : ∑ i : Fin n, (W i).length ≤ 2 * n := by
    rw [← length_flatMap_finRange]; exact hsetup.skeleton_len_le
  have hsetupEnc : (encodeSetupOutput setup).length ≤ 12 * n := by
    rw [length_encodeSetupOutput]; dsimp only [W] at hWsum; have := hsetup.sub_len_le; omega
  have hFlen : F_prev.length < n := by
    rw [← length_stripWeights]; exact hFfor.length_lt hnPos
  have hloopEnc : (encodeBatchLoopState (setup, startK, F_prev)).length ≤ 15 * n + 3 := by
    rw [length_encodeBatchLoopState]; dsimp only; omega
  -- Step A: `batchScanMachine`
  obtain ⟨sfA, endK, batchEdges, hexecA, hresA, hsk, hek, hbatchLen, hbatchMem, hbatchWC, hprog⟩ :=
    batchScanMachine_executesWithin G order rank setup.2 hsetup.rank_order hsetup.order_rank
      hsetup.sub_sublist hsetup.sub_symm hsetup.sub_len_le hstartLt
  have hA := (hexecA.carry encodeBatchLoopState encodeBatchLoopState_injective hloopEnc).preMap
    (x := (setup, startK, F_prev))
    (fun st : BatchLoopState n ↦ (st, (st.1.1.1, st.1.1.2.1, st.1.2, st.2.1)))
  -- Step B: `weightedForestSplitMachine` (`B_E = 5 * n`)
  obtain ⟨sfB, F_next, H_even, hexecB, hresB, hFnextFor, hFnextLen, hHevenLen, hHevenEv, hFnMem,
      hHeMem, hsumWC, hsumEC⟩ :=
    weightedForestSplitMachine_executesWithin G F_prev batchEdges (5 * n) hnPos (by omega)
  have hsplitEnc : (encodeSplitCtx (setup, startK, endK)).length ≤ 12 * n + 2 := by
    rw [length_encodeSplitCtx]; dsimp only; omega
  have hB := (hexecB.carry encodeSplitCtx encodeSplitCtx_injective hsplitEnc).preMap
    (x := ((setup, startK, F_prev), (endK, batchEdges)))
    (fun p : BatchLoopState n × (ℕ × List (WeightedEdge n)) ↦
      ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2, p.2.2)))
  -- Step C: `hierholzerMachine` (`B_E = 5 * n`)
  obtain ⟨sfC, hexecC, hCvalid, hCperm, hCmatch, _⟩ :=
    hierholzerMachine_executesWithin G H_even (5 * n) hHevenLen hHevenEv
  let cs := (hierholzerMachine n).result sfC
  have hhierEnc : (encodeHierCtx (setup, startK, endK, F_next)).length ≤ 15 * n + 4 := by
    rw [length_encodeHierCtx]; dsimp only; omega
  have hC := (hexecC.carry encodeHierCtx encodeHierCtx_injective hhierEnc).preMap
    (x := ((setup, startK, endK), (F_next, H_even)))
    (fun p : (SetupOutput n × ℕ × ℕ) × (List (WeightedEdge n) × List (WeightedEdge n)) ↦
      ((p.1.1, p.1.2.1, p.1.2.2, p.2.1), p.2.2))
  -- Verify `batchAnchorEmitMachine` preconditions: length sum, odd weights, and touch lemma.
  have hcsSumLe : (cs.map fun c ↦ c.2.length).sum ≤ 5 * n := by
    have hlenFlat : ∀ l : List (Fin n × List (IdEdge n)),
        (l.flatMap fun c ↦ idEdgeIds c.2).length = (l.map fun c ↦ c.2.length).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons c t ih =>
        simp only [List.flatMap_cons, List.length_append, length_idEdgeIds, List.map_cons,
          List.sum_cons, ih]
    have hp := hCperm.length_eq
    rw [hlenFlat cs, List.length_range] at hp
    omega
  have hFnextOdd : ∀ e ∈ F_next, Odd e.2.2 ∧ 0 < e.2.2 := fun e he ↦ by
    rcases hFnMem e he with h1 | h2
    · exact hFodd e h1
    · exact ⟨(hbatchMem e h2).1, (hbatchMem e h2).2.1⟩
  have hHevenOdd : ∀ e ∈ H_even, Odd e.2.2 := fun e he ↦ by
    rcases hHeMem e he with h1 | h2
    · exact (hFodd e h1).1
    · exact (hbatchMem e h2).1
  have hcsOdd : ∀ c ∈ cs, ∀ e ∈ c.2, Odd e.2.2.2 := by
    intro c hc e he
    obtain ⟨hk, _, hwt⟩ := hCmatch c hc e he
    rw [hwt]
    exact hHevenOdd (H_even[e.2.2.1]'hk) (List.getElem_mem hk)
  have hcsTouch : ∀ c ∈ cs, ∃ e ∈ c.2, startK ≤ (rank e.1).val ∧ (rank e.1).val < endK := by
    intro c hc
    obtain ⟨hCne, hCwalk⟩ := hCvalid c hc
    have hneW : stripIdWeights c.2 ≠ [] := fun h0 ↦ hCne (List.eq_nil_of_length_eq_zero (by
      rw [← length_stripIdWeights, h0]; rfl))
    have hlePrev : ∀ x y : Fin n,
        ¬ (startK ≤ (rank x).val ∧ (rank x).val < endK) →
        ¬ (startK ≤ (rank y).val ∧ (rank y).val < endK) →
        edgeCount (stripIdWeights c.2) x y ≤ edgeCount (stripWeights F_prev) x y := by
      intro x y hx hy
      have hleCs : edgeCount (stripIdWeights c.2) x y ≤
          edgeCount (cs.flatMap fun c' ↦ stripIdWeights c'.2) x y := by
        have haux : ∀ (l : List (Fin n × List (IdEdge n))), c ∈ l →
            edgeCount (stripIdWeights c.2) x y ≤
              edgeCount (l.flatMap fun c' ↦ stripIdWeights c'.2) x y := by
          intro l
          induction l with
          | nil => intro h; exact (List.not_mem_nil h).elim
          | cons c₀ t ih =>
            intro hmem
            rw [List.flatMap_cons, edgeCount_append]
            rcases List.mem_cons.mp hmem with rfl | hc'
            · omega
            · have := ih hc'; omega
        exact haux cs hc
      rw [hierholzer_edgeCount_eq H_even cs hCperm hCmatch x y] at hleCs
      have hbatch0 : edgeCount (stripWeights batchEdges) x y = 0 := by
        by_contra hnz
        obtain ⟨ed, hed, hsym⟩ := (edgeCount_pos_iff _ x y).mp (Nat.pos_of_ne_zero hnz)
        rw [mem_stripWeights_iff] at hed
        obtain ⟨e', he', hEq⟩ := hed
        have hminIn := (hbatchMem e' he').2.2
        have hsym' : s(e'.1, e'.2.1) = s(x, y) := by
          rcases ed with ⟨u, v⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hsym
        have hminEq : min (rank e'.1).val (rank e'.2.1).val = min (rank x).val (rank y).val := by
          rcases Sym2.eq_iff.mp hsym' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact min_comm _ _
        rw [hminEq] at hminIn
        rcases le_total (rank x).val (rank y).val with hxy | hyx
        · rw [min_eq_left hxy] at hminIn; exact hx hminIn
        · rw [min_eq_right hyx] at hminIn; exact hy hminIn
      have hsumXY := hsumEC x y
      omega
    obtain ⟨ed, hed, hge, hlt⟩ := circuit_touches_batch rank startK endK hFfor hneW hCwalk hlePrev
    rw [mem_stripIdWeights_iff] at hed
    obtain ⟨e, he, rfl⟩ := hed
    exact ⟨e, he, hge, hlt⟩
  -- Step D: `batchAnchorEmitMachine` (`B_E = 5 * n`)
  obtain ⟨sfD, outB, hexecD, hwalkLt, hwalkEq, houtCnt⟩ :=
    batchAnchorEmitMachine_executesWithin G setup.1 endV hnPos hsetup.order_rank
      hsetup.seg_walk hsetup.last_walk hWsum hsk hek cs hcsSumLe hCvalid hcsOdd hcsTouch
  have hnextEnc : (encodeBatchLoopState (setup, endK, F_next)).length ≤ 15 * n + 3 := by
    rw [length_encodeBatchLoopState]; dsimp only; omega
  have hD := ((hexecD.carry encodeBatchLoopState encodeBatchLoopState_injective hnextEnc).preMap
    (x := ((setup, startK, endK, F_next), cs))
    (fun p : (SetupOutput n × ℕ × ℕ × List (WeightedEdge n)) × List (Fin n × List (IdEdge n)) ↦
      ((p.1.1, p.1.2.2.1, p.1.2.2.2), (p.1.1.1, p.1.2.1, p.1.2.2.1, p.2)))).postMap
    (fun r : BatchLoopState n × Unit ↦ if r.1.2.1 < n then some r.1 else none)
  -- Compose Steps A, B, C, D!
  have hresA' :
      (((batchScanMachine n).carry (BatchLoopState n) encodeBatchLoopState
        encodeBatchLoopState_injective).preMap
        (fun st : BatchLoopState n ↦ (st, (st.1.1.1, st.1.1.2.1, st.1.2, st.2.1)))).result
        ((setup, startK, F_prev), sfA) = ((setup, startK, F_prev), (endK, batchEdges)) :=
    Prod.ext rfl hresA
  have hAB := hA.comp (hresA' ▸ hB)
  have hresB' :
      (((weightedForestSplitMachine n).carry (SetupOutput n × ℕ × ℕ) encodeSplitCtx
        encodeSplitCtx_injective).preMap
        (fun p : BatchLoopState n × (ℕ × List (WeightedEdge n)) ↦
          ((p.1.1, p.1.2.1, p.2.1), (p.1.2.2, p.2.2)))).result
        ((setup, startK, endK), sfB) = ((setup, startK, endK), (F_next, H_even)) :=
    Prod.ext rfl hresB
  have hABC := hAB.comp (hresB' ▸ hC)
  have hABCD := hABC.comp hD
  have hwcOut : ∀ x y : Fin n,
      weightedEdgeCount (cs.flatMap fun c ↦ stripIds c.2) x y + weightedEdgeCount F_next x y =
        weightedEdgeCount F_prev x y + batchEdgeMult H rank startK endK x y := by
    intro x y
    rw [hierholzer_weightedEdgeCount_eq H_even cs hCperm hCmatch x y, ← hbatchWC x y]
    have := hsumWC x y; omega
  let ks := (List.finRange n).filter fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)
  -- Prove even degree of `outB - ks.flatMap W` (since `cs` is a sum of closed walks!)
  have hdegDiff : ∀ v : Fin n,
      edgeListDegree (ks.flatMap W) v ≤ edgeListDegree outB v ∧
      Even (edgeListDegree outB v - edgeListDegree (ks.flatMap W) v) := by
    intro v
    let expCs := expandWeightedWalk (cs.flatMap fun c ↦ stripIds c.2)
    have hcsFlatOdd : ∀ e ∈ cs.flatMap fun c ↦ stripIds c.2, Odd e.2.2 := by
      intro e he
      rw [List.mem_flatMap] at he
      obtain ⟨c, hc, hec⟩ := he
      rw [mem_stripIds_iff] at hec
      obtain ⟨e', he', rfl⟩ := hec
      exact hcsOdd c hc e' he'
    have hcntEq : ∀ u : Fin n,
        edgeCount outB v u = edgeCount expCs v u + edgeCount (ks.flatMap W) v u := by
      intro u
      rw [houtCnt v u, edgeCount_expandWeightedWalk hcsFlatOdd v u]
    have hdegEq :
        edgeListDegree outB v = edgeListDegree expCs v + edgeListDegree (ks.flatMap W) v := by
      rw [edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self, Finset.sum_congr rfl fun u _ ↦ hcntEq u,
        Finset.sum_add_distrib, hcntEq v]
      omega
    have hexpEven : Even (edgeListDegree expCs v) := by
      rw [even_edgeListDegree_expand_iff hcsFlatOdd v]
      have hstripFlat : stripWeights (cs.flatMap fun c ↦ stripIds c.2) =
          cs.flatMap fun c ↦ stripIdWeights c.2 := by
        have haux : ∀ l : List (Fin n × List (IdEdge n)),
            stripWeights (l.flatMap fun c ↦ stripIds c.2) =
              l.flatMap fun c ↦ stripIdWeights c.2 := by
          intro l
          induction l with
          | nil => simp [stripWeights_nil]
          | cons c t ih =>
            simp only [List.flatMap_cons, stripWeights_append, stripWeights_stripIds, ih]
        exact haux cs
      rw [hstripFlat]
      have haux : ∀ l : List (Fin n × List (IdEdge n)),
          (∀ c ∈ l, IsValidWalk (stripIdWeights c.2) c.1 c.1) →
          Even (edgeListDegree (l.flatMap fun c ↦ stripIdWeights c.2) v) := by
        intro l hl
        induction l with
        | nil => simp [edgeListDegree_nil]
        | cons c t ih =>
          rw [List.flatMap_cons, edgeListDegree_append]
          exact ((hl c List.mem_cons_self).even_edgeListDegree v).add
            (ih fun c' hc' ↦ hl c' (List.mem_cons_of_mem c hc'))
      exact haux cs fun c hc ↦ (hCvalid c hc).2
    refine ⟨by omega, ?_⟩
    have hsub :
        edgeListDegree outB v - edgeListDegree (ks.flatMap W) v = edgeListDegree expCs v := by
      omega
    rwa [hsub]
  refine ⟨.inr ((setup, endK, F_next), sfD), endK, F_next, outB, ?_, rfl, hsk, hek, hprog,
    hFnextFor, hFnextOdd, hwalkLt, hwalkEq, fun x y ↦ ?_,
    fun v ↦ (hdegDiff v).2, fun v ↦ (hdegDiff v).1⟩
  · simp only [List.nil_append, List.append_nil] at hABCD
    exact hABCD.mono (by omega) (by omega)
  · rw [houtCnt x y]
    have h1 := hwcOut x y
    dsimp only [W] at h1 ⊢; omega

/-! ### 3. Full Main-Phase Loop Induction (`mainPhaseMachine_executesWithin`) -/

private theorem filter_finRange_union {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((List.finRange n).filter fun k ↦ decide (a ≤ k.val ∧ k.val < b)) ++
      ((List.finRange n).filter fun k ↦ decide (b ≤ k.val ∧ k.val < c)) =
      (List.finRange n).filter fun k ↦ decide (a ≤ k.val ∧ k.val < c) := by
  have haux : ∀ (m : ℕ) (l : List (Fin n)),
      (∀ j (hj : j < l.length), (l[j]'hj).val = m + j) →
      (l.filter fun k ↦ decide (a ≤ k.val ∧ k.val < b)) ++
        (l.filter fun k ↦ decide (b ≤ k.val ∧ k.val < c)) =
        l.filter fun k ↦ decide (a ≤ k.val ∧ k.val < c) := by
    intro m l
    induction l generalizing m with
    | nil => intro _; rfl
    | cons x t ih =>
      intro hget
      have hx : x.val = m := by simpa using hget 0 (Nat.zero_lt_succ _)
      have hgetT : ∀ j (hj : j < t.length), (t[j]'hj).val = (m + 1) + j := fun j hj ↦ by
        have h1 := hget (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ] at h1; omega
      simp only [List.filter_cons]
      by_cases h1 : a ≤ x.val ∧ x.val < b
      · rw [ite_eq_left (decide_eq_true h1), ite_eq_right (by simp; omega),
          ite_eq_left (decide_eq_true ⟨h1.1, lt_of_lt_of_le h1.2 hbc⟩), List.cons_append,
          ih (m + 1) hgetT]
      · by_cases h2 : b ≤ x.val ∧ x.val < c
        · have hnil1 : (t.filter fun k ↦ decide (a ≤ k.val ∧ k.val < b)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
            have hyV := hgetT j hj
            simp; omega
          rw [ite_eq_right (by simp [h1]), ite_eq_left (decide_eq_true h2),
            ite_eq_left (decide_eq_true ⟨le_trans hab h2.1, h2.2⟩), hnil1, List.nil_append]
          congr 1
          have hnil1' := ih (m + 1) hgetT
          rw [hnil1, List.nil_append] at hnil1'
          exact hnil1'
        · rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h2]),
            ite_eq_right (by simp; omega)]
          exact ih (m + 1) hgetT
  exact haux 0 (List.finRange n) (fun j hj ↦ by simp)

private theorem length_eq_numEdges_of_edgeCount_eq {n : ℕ} (G : AdjArrayGraph n)
    (tour : List (Fin n × Fin n)) (hcnt : ∀ x y : Fin n, edgeCount tour x y = G.mult x y) :
    tour.length = G.numEdges := by
  have h1 : 2 * tour.length = ∑ v : Fin n, edgeListDegree tour v := by
    clear hcnt
    induction tour with
    | nil => simp [edgeListDegree_nil]
    | cons e t ih =>
      rcases e with ⟨a, b⟩
      simp only [List.length_cons, edgeListDegree_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      omega
  have h2 : ∑ v : Fin n, edgeListDegree tour v = ∑ v : Fin n, G.degree v := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [edgeListDegree_eq_sum_add_self, G.degree_eq_sum_mult_add_self, hcnt v v,
      Finset.sum_congr rfl fun u _ ↦ hcnt v u]
  have h3 := G.sum_degree_eq_two_mul_numEdges
  omega

/-- **Main Phase Execution Theorem (`main.tex` Section 3.3)**: given any `SetupOutput n` satisfying
`SetupInvariant G setup endV` (either `endV = order 0` from `setupPhaseMachine` or `endV = dst`
from `openSetupPhaseMachine`), `mainPhaseMachine n` executes in at most
`259 * G.numEdges + 127 * n` steps and `85 * n + 25` words of working memory, emitting on its
append-only output stream a valid walk `out` from `order 0` to `endV` covering every edge of `G`
with exact multiplicity `edgeCount out x y = G.mult x y`. -/
theorem mainPhaseMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (setup : SetupOutput n) (endV : Fin n) (hsetup : SetupInvariant G setup endV) :
    ∃ (sf : (mainPhaseMachine n).State) (out : List (Fin n × Fin n)),
      (mainPhaseMachine n).ExecutesWithin G setup
        (259 * G.numEdges + 127 * n) (85 * n + 25) sf out ∧
      IsValidWalk out (setup.1.1 ⟨0, hsetup.n_pos⟩) endV ∧
      (∀ x y : Fin n, edgeCount out x y = G.mult x y) := by
  set H := diffGraph G setup.2 hsetup.sub_sublist hsetup.sub_symm
  set order := setup.1.1
  set rank := setup.1.2.1
  set W := setup.1.2.2
  have hnPos : 0 < n := hsetup.n_pos
  have hloop : ∀ (rem : ℕ) (startK : ℕ) (F_prev : List (WeightedEdge n)),
      startK + rem = n → ∀ hskLt : startK < n,
      IsForestEdges (stripWeights F_prev) →
      (∀ e ∈ F_prev, Odd e.2.2 ∧ 0 < e.2.2) →
      ∃ (sf : (batchStepMachine n).State) (out : List (Fin n × Fin n))
        (F_end : List (WeightedEdge n)),
        let remRow := ∑ i : Fin n, if startK ≤ i.val then (G.row (order i)).length else 0
        (batchStepMachine n).loopUnit.ExecutesWithin G (setup, startK, F_prev)
          (out.length + 129 * remRow + 127 * n) (85 * n + 25) sf out ∧
        IsValidWalk out (order ⟨startK, hskLt⟩) endV ∧
        IsForestEdges (stripWeights F_end) ∧
        (∀ e ∈ F_end, Odd e.2.2 ∧ 0 < e.2.2) ∧
        (∀ x y : Fin n,
          edgeCount out x y + weightedEdgeCount F_end x y =
            weightedEdgeCount F_prev x y + batchEdgeMult H rank startK n x y +
            edgeCount (((List.finRange n).filter
              fun k ↦ decide (startK ≤ k.val ∧ k.val < n)).flatMap W) x y) ∧
        (∀ v : Fin n,
          edgeListDegree (((List.finRange n).filter
            fun k ↦ decide (startK ≤ k.val ∧ k.val < n)).flatMap W) v ≤
          edgeListDegree out v ∧
          Even (edgeListDegree out v - edgeListDegree (((List.finRange n).filter
            fun k ↦ decide (startK ≤ k.val ∧ k.val < n)).flatMap W) v)) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro startK F_prev hEq hskLt hFfor hFodd
      obtain ⟨sf1, endK, F_next, out1, hexec1, hres1, hsk, hek, hprog, hFnFor, hFnOdd, hwalkLt,
        hwalkEq, hcnt1, hev1, hle1⟩ :=
        batchStepMachine_executesWithin G setup endV hsetup hskLt F_prev hFfor hFodd
      by_cases hendLt : endK < n
      · have hresSome : (batchStepMachine n).result sf1 = some (setup, endK, F_next) := by
          rw [hres1, ite_eq_left hendLt]
        have hremLt : n - endK < rem := by omega
        obtain ⟨sf2, out2, F_end, hexec2, hwalk2, hFeFor, hFeOdd, hcnt2, hdeg2⟩ :=
          ih (n - endK) hremLt endK F_next (by omega) hendLt hFnFor hFnOdd
        have hstepLoop := hexec1.loopUnit_step hresSome hexec2
        have hrowSplit : (∑ i : Fin n, if startK ≤ i.val then (G.row (order i)).length else 0) =
            (∑ i : Fin n,
              if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) +
            (∑ i : Fin n, if endK ≤ i.val then (G.row (order i)).length else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h1 : startK ≤ i.val ∧ i.val < endK
          · rw [ite_eq_left h1.1, ite_eq_left h1, ite_eq_right (by omega), add_zero]
          · by_cases h2 : endK ≤ i.val
            · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2, zero_add]
            · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, add_zero]
        have hnLeRow : n ≤ ∑ i : Fin n,
            if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0 := hprog hendLt
        have hTle : (out1.length + 2 * (∑ i : Fin n,
            if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) + 126 * n) +
            1 + (out2.length + 129 * (∑ i : Fin n,
              if endK ≤ i.val then (G.row (order i)).length else 0) + 127 * n) ≤
            (out1 ++ out2).length + 129 * (∑ i : Fin n,
              if startK ≤ i.val then (G.row (order i)).length else 0) + 127 * n := by
          rw [List.length_append, hrowSplit]; omega
        have hWle : max (85 * n + 25) (85 * n + 25) ≤ 85 * n + 25 := by omega
        have hksUnion : ((List.finRange n).filter
            fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)) ++
            ((List.finRange n).filter fun k ↦ decide (endK ≤ k.val ∧ k.val < n)) =
            (List.finRange n).filter fun k ↦ decide (startK ≤ k.val ∧ k.val < n) :=
          filter_finRange_union (le_of_lt hsk) hek
        refine ⟨sf2, out1 ++ out2, F_end, hstepLoop.mono hTle hWle,
          (hwalkLt hendLt).append hwalk2, hFeFor, hFeOdd, fun x y ↦ ?_, fun v ↦ ?_⟩
        · rw [edgeCount_append, ← hksUnion, List.flatMap_append, edgeCount_append]
          have h1 := hcnt1 x y
          have h2 := hcnt2 x y
          have hadd := batchEdgeMult_add H rank (le_of_lt hsk) hek x y
          dsimp only [H, rank, W] at h2 hadd ⊢
          omega
        · rw [edgeListDegree_append, ← hksUnion, List.flatMap_append, edgeListDegree_append]
          have h1a := hle1 v
          have h1b := hev1 v
          obtain ⟨h2a, h2b⟩ := hdeg2 v
          dsimp only [W] at h2a h2b ⊢
          refine ⟨by omega, ?_⟩
          have hEqSub : edgeListDegree out1 v + edgeListDegree out2 v -
              (edgeListDegree (((List.finRange n).filter
                fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap setup.1.2.2) v +
               edgeListDegree (((List.finRange n).filter
                fun k ↦ decide (endK ≤ k.val ∧ k.val < n)).flatMap setup.1.2.2) v) =
              (edgeListDegree out1 v - edgeListDegree (((List.finRange n).filter
                fun k ↦ decide (startK ≤ k.val ∧ k.val < endK)).flatMap setup.1.2.2) v) +
              (edgeListDegree out2 v - edgeListDegree (((List.finRange n).filter
                fun k ↦ decide (endK ≤ k.val ∧ k.val < n)).flatMap setup.1.2.2) v) := by omega
          rw [hEqSub]
          exact h1b.add h2b
      · have hendEq : endK = n := le_antisymm hek (not_lt.mp hendLt)
        have hresNone : (batchStepMachine n).result sf1 = none := by
          rw [hres1, ite_eq_right hendLt]
        have hdone := hexec1.loopUnit_done hresNone
        have hrowEq : (∑ i : Fin n,
            if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) =
            ∑ i : Fin n, if startK ≤ i.val then (G.row (order i)).length else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hendEq]; simp [i.isLt]
        refine ⟨sf1, out1, F_next, hdone.mono (by rw [hrowEq]; omega) (le_refl _),
          hwalkEq hendEq, hFnFor, hFnOdd,
          fun x y ↦ by have h1 := hcnt1 x y; rw [hendEq] at h1; exact h1,
          fun v ↦ by have h1 := hle1 v; have h2 := hev1 v; rw [hendEq] at h1 h2; exact ⟨h1, h2⟩⟩
  obtain ⟨sf, out, F_end, hexec, hwalk, hFeFor, hFeOdd, hcnt, hdeg⟩ :=
    hloop n 0 [] (by omega) hnPos (by rw [stripWeights_nil]; exact isForestEdges_nil n)
      (fun _ h ↦ (List.not_mem_nil h).elim)
  have hksAll : ((List.finRange n).filter fun k ↦ decide (0 ≤ k.val ∧ k.val < n)) =
      List.finRange n := by
    rw [List.filter_eq_self]
    intro i _; simp [i.isLt]
  -- Prove `F_end = []` because `stripWeights F_end` is an even forest!
  have hFendEven : ∀ v : Fin n, Even (edgeListDegree (stripWeights F_end) v) := by
    intro v
    rw [← even_edgeListDegree_expand_iff (fun e he ↦ (hFeOdd e he).1) v]
    have hdegTotal : edgeListDegree out v + edgeListDegree (expandWeightedWalk F_end) v =
        H.degree v + edgeListDegree ((List.finRange n).flatMap W) v := by
      have hpt : ∀ u : Fin n,
          edgeCount out v u + edgeCount (expandWeightedWalk F_end) v u =
            H.mult v u + edgeCount ((List.finRange n).flatMap W) v u := by
        intro u
        have h1 := hcnt v u
        rw [hksAll, weightedEdgeCount_nil, zero_add, batchEdgeMult_zero_n,
          ← edgeCount_expandWeightedWalk (fun e he ↦ (hFeOdd e he).1) v u] at h1
        exact h1
      have hsumPt : (∑ u : Fin n, edgeCount out v u) +
            (∑ u : Fin n, edgeCount (expandWeightedWalk F_end) v u) =
          (∑ u : Fin n, H.mult v u) +
            (∑ u : Fin n, edgeCount ((List.finRange n).flatMap W) v u) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hpt u
      rw [edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
        H.degree_eq_sum_mult_add_self, edgeListDegree_eq_sum_add_self]
      have hvv := hpt v
      omega
    obtain ⟨hleW, hevW⟩ := hdeg v
    rw [hksAll] at hleW hevW
    obtain ⟨a, ha⟩ := hsetup.diff_even v
    change H.degree v = a + a at ha
    obtain ⟨b, hb⟩ := hevW
    exact ⟨a - b, by omega⟩
  have hFendStripNil : stripWeights F_end = [] := hFeFor.eq_nil_of_even hFendEven
  have hFendNil : F_end = [] :=
    List.eq_nil_of_length_eq_zero (by rw [← length_stripWeights, hFendStripNil]; rfl)
  -- Therefore `edgeCount out x y = G.mult x y` for all `x, y : Fin n`!
  have houtG : ∀ x y : Fin n, edgeCount out x y = G.mult x y := by
    intro x y
    have h1 := hcnt x y
    rw [hFendNil, hksAll, weightedEdgeCount_nil, add_zero, zero_add,
      batchEdgeMult_zero_n] at h1
    have hHmult : H.mult x y = G.mult x y - edgeCount ((List.finRange n).flatMap W) x y := by
      rw [AdjArrayGraph.mult_eq, diffGraph_row, diffRow_count_of_sublist (hsetup.sub_sublist x),
        hsetup.sub_count x y, ← G.mult_eq]
    have hSle : edgeCount ((List.finRange n).flatMap W) x y ≤ G.mult x y := by
      rw [← hsetup.sub_count x y, G.mult_eq]
      exact (hsetup.sub_sublist x).count_le y
    rw [hHmult] at h1
    omega
  have houtLen : out.length = G.numEdges := length_eq_numEdges_of_edgeCount_eq G out houtG
  have hremRow0 : (∑ i : Fin n, if 0 ≤ i.val then (G.row (order i)).length else 0) ≤
      2 * G.numEdges := by
    have hbij : (∑ i : Fin n, (G.row (order i)).length) = ∑ v : Fin n, (G.row v).length := by
      refine Fintype.sum_equiv
        { toFun := order, invFun := rank, left_inv := hsetup.rank_order,
          right_inv := hsetup.order_rank } _ _ (fun _ ↦ rfl)
    simp only [Nat.zero_le, ↓reduceIte, hbij]
    exact G.sum_length_row_le_two_mul_numEdges
  refine ⟨sf, out, (hexec.preMap (x := setup) fun so : SetupOutput n ↦ (so, 0, [])).mono
    (by omega) (le_refl _), hwalk, houtG⟩

end MainPhase

end Papers.arxiv_2608_19081
