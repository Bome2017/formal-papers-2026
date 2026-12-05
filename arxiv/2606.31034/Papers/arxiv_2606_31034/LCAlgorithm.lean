module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31034.PLCAlgorithm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Algorithm 2 (LC-Algorithm): One-Pass Stack-Based Construction

This module formalizes Algorithm 2 (`\label{alg:lc-algo}`, `main.tex:277-321`) of Francisco
Olivares and Gonzalo Navarro, *Practical Linear-Time Computation of Smallest Suffixient Sets*
(`arXiv:2606.31034`), which eliminates the explicit `PSV` and `NSV` arrays by computing the needed
values on the fly in a single pass over `(\mathrm{SA}_r, \mathrm{LCP}_r, \mathrm{BWT}_r)` using
two stacks `psv` and `nsv`.

## Main results

- `Papers.arxiv_2606_31034.lcAlgorithm_eq_plcAlgorithm`: Algorithm 2 (`lcAlgorithm T`) produces
  the exact same output set as Algorithm 1 (`plcAlgorithm T`) on every input `T`.
- `Papers.arxiv_2606_31034.lcAlgorithmGuarded_eq_plcAlgorithmGuarded`: exact equivalence of the
  guarded variants on every input `T`.
- `Papers.arxiv_2606_31034.lcAlgorithm_isSmallestSuffixientSet`: for any sentinel-terminated
  text `T` of length `|T| ≥ 2` over its effective alphabet (`∀ c : α, c ∈ T`), Algorithm 2 computes
  a smallest suffixient set.
- `Papers.arxiv_2606_31034.lcAlgorithmGuarded_isSmallestSuffixientSet`: guarded Algorithm 2
  computes a smallest suffixient set for every sentinel-terminated text over any finite alphabet.
- `Papers.arxiv_2606_31034.lcRun_time_and_space_bounds`: exact amortized linear time and
  streaming stack-space bounds matching Sections 3 and 5 (`main.tex:277,414`):
  - `psvPops ≤ |T|` and `nsvPops ≤ numRunBreaks (bwtR T) < numRuns (bwtR T) ≤ |T|`;
  - `peakNsvSize ≤ numRuns (bwtR T)` (`O(\overline{r})` main memory for the `nsv` stack);
  - `peakPsvSize ≤ |T|` (`O(n)` worst-case main memory for the `psv` stack).
-/

public section

namespace Papers.arxiv_2606_31034

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Algorithm 2 (`LC-Algorithm`) data structures and execution (`main.tex:279-321`) -/

/-- Per-symbol state `R[c]` stored by Algorithm 2 (`alg:lc-algo`, `main.tex:289`), extending
`PLCEntry` with an on-the-fly `nsv` field initialized to `n` (`n + 1` in `1`-based indexing). -/
@[ext] structure LCEntry where
  /-- `0`-based suffix-array position of the last seen `c`-run break (`0` initially). -/
  saPos : ℕ
  /-- `1`-based text position `n - SA_r[i'] + 1` (`0` initially). -/
  textPos : ℕ
  /-- Whether the last seen `c`-run break is a `c`-candidate (`true` initially). -/
  candidate : Bool
  /-- Pending or resolved `0`-based `\mathrm{NSV}` value (`n` initially, representing `n + 1` in
  `1`-based indexing). -/
  nsv : ℕ
  deriving DecidableEq, Repr

/-- Initial entry `(sa_pos := 1, text_pos := 0, candidate := true, nsv := n + 1)` in `0`-based
rank coordinates (`main.tex:289`). -/
@[expose] def LCEntry.init (n : ℕ) : LCEntry :=
  { saPos := 0, textPos := 0, candidate := true, nsv := n }

/-- Forget the `nsv` field to compare an `LCEntry` with a `PLCEntry`. -/
@[expose] def LCEntry.toPLC (e : LCEntry) : PLCEntry :=
  { saPos := e.saPos, textPos := e.textPos, candidate := e.candidate }

/-- Full execution state of Algorithm 2 (`alg:lc-algo`), including stack pop counters and peak
stack sizes for formal time and space verification. -/
@[ext] structure LCState (α : Type*) where
  /-- Accumulated suffixient positions `\mathcal{S}`. -/
  output : Finset ℕ
  /-- Per-symbol table `R`. -/
  table : α → LCEntry
  /-- On-the-fly `psv` stack (`0`-based positions). -/
  psvStack : List ℕ
  /-- On-the-fly `nsv` stack (`0`-based run-break positions plus sentinel `0`). -/
  nsvStack : List ℕ
  /-- Cumulative number of `psv.pop()` operations. -/
  psvPops : ℕ
  /-- Cumulative number of `nsv.pop()` operations. -/
  nsvPops : ℕ
  /-- Maximum length reached by `psvStack`. -/
  peakPsvSize : ℕ
  /-- Maximum length reached by `nsvStack`. -/
  peakNsvSize : ℕ

/-- Initial state after lines 284 and 289–290 of `alg:lc-algo` (`psv.push(1); nsv.push(1)` in
`1`-based coordinates, i.e. `[0]` when `n > 0` and `[]` when `n = 0`). -/
@[expose] def LCState.init (α : Type*) (n : ℕ) : LCState α :=
  let initStk := if 0 < n then [0] else []
  { output := ∅
    table := fun _ => LCEntry.init n
    psvStack := initStk
    nsvStack := initStk
    psvPops := 0
    nsvPops := 0
    peakPsvSize := initStk.length
    peakNsvSize := initStk.length }

/-- Lines 292–295 of Algorithm 2 (`alg:lc-algo`): pop all pending run breaks `top` from `nsvStack`
with `L[i]! < L[top]!`, updating `R[B[top - 1]].nsv := i` and `R[B[top]].nsv := i`. -/
@[expose] def lcPopNsv {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (i : ℕ) :
    List ℕ → (α → LCEntry) → ℕ → List ℕ × (α → LCEntry) × ℕ
  | [], R, pops => ([], R, pops)
  | top :: rest, R, pops =>
    if L[i]! < L[top]! then
      let R1 :=
        if h1 : 1 ≤ top then
          if h2 : top < B.length then
            let c1 := B[top - 1]'(by omega)
            let c2 := B[top]'h2
            let R' := Function.update R c1 { R c1 with nsv := i }
            Function.update R' c2 { R' c2 with nsv := i }
          else R
        else R
      lcPopNsv B L i rest R1 (pops + 1)
    else
      (top :: rest, R, pops)

/-- Lines 302–312 of Algorithm 2 (`alg:lc-algo`): inner update for one `i' ∈ {i - 1, i}` with
symbol `c = B[i']`, `1`-based text position `tp = n - SA_r[i']`, and on-the-fly `psvI`. -/
@[expose] def lcUpdate {α : Type*} [DecidableEq α]
    (n i psvI : ℕ) (c : α) (tp : ℕ)
    (S : Finset ℕ) (R : α → LCEntry) : Finset ℕ × (α → LCEntry) :=
  let e := R c
  let (S', cand1) :=
    if e.nsv ≤ i && e.candidate then
      (insert e.textPos S, false)
    else
      (S, e.candidate)
  let cand2 := if e.saPos ≤ psvI then true else cand1
  (S', Function.update R c { saPos := i, textPos := tp, candidate := cand2, nsv := n })

/-- One iteration of the main loop (`main.tex:291-315`) of Algorithm 2 at `0`-based index `i`. -/
@[expose] def lcStep {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (sa : List ℕ) (i : ℕ) (st : LCState α) : LCState α :=
  if h1 : 1 ≤ i then
    if h2 : i < B.length then
      let (nsv1, R1, nsvPops1) := lcPopNsv B L i st.nsvStack st.table st.nsvPops
      if B[i]'h2 ≠ B[i - 1]'(by omega) then
        let nsv2 := i :: nsv1
        let (psv1, psvDelta) := popGe L i st.psvStack
        let psvI := match psv1 with
          | [] => 0
          | top :: _ => top
        let (S2, R2) := lcUpdate B.length i psvI (B[i - 1]'(by omega))
          (B.length - sa[i - 1]!) st.output R1
        let (S3, R3) := lcUpdate B.length i psvI (B[i]'h2) (B.length - sa[i]!) S2 R2
        let psv2 := i :: psv1
        { output := S3
          table := R3
          psvStack := psv2
          nsvStack := nsv2
          psvPops := st.psvPops + psvDelta
          nsvPops := nsvPops1
          peakPsvSize := max st.peakPsvSize psv2.length
          peakNsvSize := max st.peakNsvSize nsv2.length }
      else
        let psv2 := i :: st.psvStack
        { output := st.output
          table := R1
          psvStack := psv2
          nsvStack := nsv1
          psvPops := st.psvPops
          nsvPops := nsvPops1
          peakPsvSize := max st.peakPsvSize psv2.length
          peakNsvSize := max st.peakNsvSize nsv1.length }
    else st
  else st

/-- Forward scan loop (`main.tex:291-315`) processing `0`-based indices `0, …, k - 1`. -/
@[expose] def lcScanLoop {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (sa : List ℕ) : ℕ → LCState α
  | 0 => LCState.init α B.length
  | k + 1 => lcStep B L sa k (lcScanLoop B L sa k)

/-- Finalization loop of literal Algorithm 2 (`main.tex:316-319`). -/
@[expose] def lcFinalize {α : Type*} [Fintype α]
    (S : Finset ℕ) (R : α → LCEntry) : Finset ℕ :=
  S ∪ (Finset.univ.filter (fun c : α => (R c).candidate)).image (fun c => (R c).textPos)

/-- Guarded finalization loop repairing the unused-symbol and singleton-text edge cases. -/
@[expose] def lcFinalizeGuarded {α : Type*} [Fintype α]
    (n : ℕ) (S : Finset ℕ) (R : α → LCEntry) : Finset ℕ :=
  if n = 1 then {1}
  else
    S ∪ (Finset.univ.filter (fun c : α =>
      (R c).candidate && decide ((R c).textPos ≠ 0))).image (fun c => (R c).textPos)

/-- **Algorithm 2 (`LC-Algorithm`)** (`\label{alg:lc-algo}`, `main.tex:279-321`): literal
executable one-pass stack-based implementation. -/
@[expose] def lcAlgorithm {α : Type*} [LinearOrder α] [Fintype α] (T : List α) : Finset ℕ :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let st := lcScanLoop B L sa B.length
  lcFinalize st.output st.table

/-- Guarded repair of Algorithm 2 (`LC-Algorithm`) working for every sentinel-terminated text over
any finite alphabet. -/
@[expose] def lcAlgorithmGuarded {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    Finset ℕ :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let st := lcScanLoop B L sa B.length
  lcFinalizeGuarded T.length st.output st.table

/-- Execution trace of Algorithm 2 (`LC-Algorithm`) recording output, exact stack pop counts,
scan/finalization steps, and peak stack sizes (`main.tex:277,414`). -/
@[ext] structure LCTrace where
  /-- Output set `\mathcal{S}`. -/
  output : Finset ℕ
  /-- Total `psv.pop()` operations executed. -/
  psvPops : ℕ
  /-- Total `nsv.pop()` operations executed. -/
  nsvPops : ℕ
  /-- Outer loop iterations (`|T|`). -/
  scanSteps : ℕ
  /-- Finalization loop iterations (`|Σ|`). -/
  finalSteps : ℕ
  /-- Peak number of cells held in the `psv` stack (`≤ |T|`). -/
  peakPsvSize : ℕ
  /-- Peak number of cells held in the `nsv` stack (`≤ \overline{r}`). -/
  peakNsvSize : ℕ
  /-- Number of entries in table `R` (`|Σ|`). -/
  tableEntries : ℕ
  deriving DecidableEq

/-- Total elementary operations counted by `LCTrace`. -/
@[expose] def LCTrace.totalOps (tr : LCTrace) : ℕ :=
  tr.psvPops + tr.nsvPops + tr.scanSteps + tr.finalSteps

/-- Peak working memory (two stacks + table `R` + output set `\mathcal{S}`, excluding streamed
input arrays) counted by `LCTrace`. -/
@[expose] def LCTrace.workingSpace (tr : LCTrace) : ℕ :=
  tr.peakPsvSize + tr.peakNsvSize + tr.tableEntries + tr.output.card

/-- Instrumented execution of Algorithm 2 (`alg:lc-algo`) returning output together with exact
amortized pop counts and peak stack depths. -/
@[expose] def lcRun {α : Type*} [LinearOrder α] [Fintype α] (T : List α) : LCTrace :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let st := lcScanLoop B L sa B.length
  let out := lcFinalize st.output st.table
  { output := out
    psvPops := st.psvPops
    nsvPops := st.nsvPops
    scanSteps := B.length
    finalSteps := Fintype.card α
    peakPsvSize := st.peakPsvSize
    peakNsvSize := st.peakNsvSize
    tableEntries := Fintype.card α }

/-! ## Helper lemmas for `lcPopNsv`, `popGe`, and run-break counts -/

private def numRunBreaksBefore {α : Type*} [DecidableEq α] (B : List α) (k : ℕ) : ℕ :=
  ((List.range k).filter (fun i => decide (IsRunBreak B i))).length

private theorem numRunBreaksBefore_one {α : Type*} [DecidableEq α] (B : List α) :
    numRunBreaksBefore B 1 = 0 := by
  unfold numRunBreaksBefore
  have hnot : ¬IsRunBreak B 0 := fun ⟨h1, _, _⟩ => Nat.not_succ_le_zero 0 h1
  simp [List.range_succ, hnot]

private theorem numRunBreaksBefore_length {α : Type*} [DecidableEq α] (B : List α) :
    numRunBreaksBefore B B.length = numRunBreaks B := rfl

private theorem numRunBreaksBefore_succ {α : Type*} [DecidableEq α] (B : List α) (k : ℕ) :
    numRunBreaksBefore B (k + 1) =
      numRunBreaksBefore B k + if IsRunBreak B k then 1 else 0 := by
  unfold numRunBreaksBefore
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases h : IsRunBreak B k <;> simp [h]

private theorem lcPopNsv_spec {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (i : ℕ) (stk : List ℕ) (R : α → LCEntry) (pops : ℕ)
    (hstk_rb : ∀ x ∈ stk, x = 0 ∨ IsRunBreak B x) :
    let res := lcPopNsv B L i stk R pops
    res.1.length + res.2.2 = stk.length + pops ∧
      ∃ pref, stk = pref ++ res.1 ∧
        (∀ x ∈ pref, L[i]! < L[x]!) ∧
        (match res.1 with | [] => True | top :: _ => L[top]! ≤ L[i]!) ∧
        (∀ c : α, (res.2.1 c).toPLC = (R c).toPLC) ∧
        (∀ c : α, (res.2.1 c).nsv =
          if ∃ top ∈ pref, IsCRunBreak B c top then i else (R c).nsv) := by
  induction stk generalizing R pops with
  | nil =>
    dsimp only [lcPopNsv]
    exact ⟨rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim, trivial, fun _ => rfl,
      fun _ => by simp⟩
  | cons top rest ih =>
    intro res
    dsimp only [res, lcPopNsv]
    by_cases hlt : L[i]! < L[top]!
    · simp only [hlt, ↓reduceIte]
      set R1 :=
        if h1 : 1 ≤ top then
          if h2 : top < B.length then
            let c1 := B[top - 1]'(by omega)
            let c2 := B[top]'h2
            let R' := Function.update R c1 { R c1 with nsv := i }
            Function.update R' c2 { R' c2 with nsv := i }
          else R
        else R
      have htop_rb := hstk_rb top List.mem_cons_self
      have hR1_toPLC : ∀ c : α, (R1 c).toPLC = (R c).toPLC := by
        intro c
        dsimp only [R1]
        by_cases h1 : 1 ≤ top
        · by_cases h2 : top < B.length
          · simp only [h1, h2, ↓reduceDIte]
            by_cases hc2 : c = B[top]'h2
            · subst hc2
              simp only [Function.update_self, LCEntry.toPLC]
              by_cases hc1 : B[top]'h2 = B[top - 1]'(by omega)
              · simp [hc1]
              · simp [Function.update_of_ne hc1]
            · rw [Function.update_of_ne hc2]
              by_cases hc1 : c = B[top - 1]'(by omega)
              · subst hc1; simp [LCEntry.toPLC]
              · rw [Function.update_of_ne hc1]
          · simp only [h1, h2, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
      have hR1_nsv : ∀ c : α, (R1 c).nsv = if IsCRunBreak B c top then i else (R c).nsv := by
        intro c
        rcases htop_rb with rfl | ⟨h1, h2, hne⟩
        · have hnot : ¬IsCRunBreak B c 0 := fun ⟨h1, _, _⟩ => Nat.not_succ_le_zero 0 h1
          simp [R1, hnot]
        · dsimp only [R1]
          simp only [h1, h2, ↓reduceDIte]
          by_cases hc2 : c = B[top]'h2
          · subst hc2
            have hcb : IsCRunBreak B (B[top]'h2) top := ⟨h1, h2, hne, Or.inr rfl⟩
            simp [Function.update_self, hcb]
          · rw [Function.update_of_ne hc2]
            by_cases hc1 : c = B[top - 1]'(by omega)
            · subst hc1
              have hcb : IsCRunBreak B (B[top - 1]'(by omega)) top := ⟨h1, h2, hne, Or.inl rfl⟩
              simp [Function.update_self, hcb]
            · rw [Function.update_of_ne hc1]
              have hnot : ¬IsCRunBreak B c top := by
                rintro ⟨_, _, _, heq | heq⟩
                · exact hc1 heq.symm
                · exact hc2 heq.symm
              simp [hnot]
      have hrest_rb : ∀ x ∈ rest, x = 0 ∨ IsRunBreak B x := fun x hx =>
        hstk_rb x (List.mem_cons_of_mem top hx)
      obtain ⟨hlen, pref, hpref, hpref_gt, htop_le, htoPLC, hnsv⟩ := ih R1 (pops + 1) hrest_rb
      refine ⟨by simp only [List.length_cons]; omega, top :: pref,
        by rw [List.cons_append, ← hpref], fun x hx => ?_, htop_le,
        fun c => (htoPLC c).trans (hR1_toPLC c), fun c => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hpref_gt x hx'
      · rw [hnsv c, hR1_nsv c]
        by_cases hrest_c : ∃ t ∈ pref, IsCRunBreak B c t
        · simp [hrest_c]
        · by_cases htop_c : IsCRunBreak B c top
          · simp [hrest_c, htop_c]
          · simp [hrest_c, htop_c]
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, [], rfl, fun _ h => (List.not_mem_nil h).elim, Nat.le_of_not_lt hlt,
        fun _ => trivial, fun _ => by simp⟩

/-! ## Coupled lockstep & stack invariant for `lcScanLoop` -/

private structure LCScanInv {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (sa : List ℕ) (nsvArr psv1Arr : Array ℕ)
    (k : ℕ) (st : LCState α) : Prop where
  output_eq : st.output = (plcScanLoop B sa nsvArr psv1Arr k ∅ (fun _ => PLCEntry.init)).1
  table_toPLC : ∀ c : α,
    (st.table c).toPLC = (plcScanLoop B sa nsvArr psv1Arr k ∅ (fun _ => PLCEntry.init)).2 c
  -- `saPos` tracking for every symbol `c`: either `0` (no `c`-run break `< k`) or the largest
  -- `c`-run break `< k`.
  saPos_zero : ∀ c : α, (st.table c).saPos = 0 →
    (∀ t < k, ¬IsCRunBreak B c t) ∧ (st.table c).nsv = B.length ∧ (st.table c).candidate = true
  saPos_pos : ∀ c : α, 1 ≤ (st.table c).saPos →
    (st.table c).saPos < k ∧
      IsCRunBreak B c (st.table c).saPos ∧
      (∀ t < k, IsCRunBreak B c t → t ≤ (st.table c).saPos) ∧
      ((st.table c).nsv < k ↔ nsv L (st.table c).saPos < k) ∧
      ((st.table c).nsv < k ∨ (st.table c).nsv = B.length)
  -- `nsvStack` invariant.
  nsv_mem : ∀ x, x ∈ st.nsvStack ↔ x = 0 ∨ (x < k ∧ IsRunBreak B x ∧ k ≤ nsv L x)
  nsv_sorted : st.nsvStack.Pairwise (· > ·)
  nsv_mono : st.nsvStack.Pairwise (fun a b => L[b]! ≤ L[a]!)
  -- `psvStack` invariant (same dominance invariant as `BoxLeftLoopInv`, even without popping on
  -- non-run-breaks).
  psv_lt : ∀ x ∈ st.psvStack, x < k
  psv_sorted : st.psvStack.Pairwise (· > ·)
  psv_dom : ∀ x < k, x ∉ st.psvStack → ∃ j, x < j ∧ j < k ∧ L[j]! ≤ L[x]!
  -- Exact amortized pop-count equations and peak stack bounds.
  psv_pops_eq : st.psvStack.length + st.psvPops = k
  nsv_pops_eq : st.nsvStack.length + st.nsvPops = 1 + numRunBreaksBefore B k
  peak_psv_le : st.peakPsvSize ≤ k
  peak_nsv_le : st.peakNsvSize ≤ 1 + numRunBreaksBefore B k

private theorem lcUpdate_eq_plcUpdate {α : Type*} [DecidableEq α]
    {n i psvI : ℕ} {nsvArr psv1Arr : Array ℕ} {c : α} {tp : ℕ}
    {S : Finset ℕ} {R : α → LCEntry} {R_plc : α → PLCEntry}
    (hR : ∀ d, (R d).toPLC = R_plc d)
    (hnsv_iff : ((R c).nsv ≤ i) ↔ (nsvArr[(R c).saPos]! ≤ i))
    (hpsv_eq : (R c).saPos = 0 ∧ ¬(nsvArr[0]! ≤ i) ∧ (R c).candidate = true ∨
      (((R c).saPos ≤ psvI) ↔ ((R c).saPos < psv1Arr[i]!))) :
    let resLC := lcUpdate n i psvI c tp S R
    let resPLC := plcUpdate nsvArr psv1Arr i c tp S R_plc
    resLC.1 = resPLC.1 ∧ (∀ d, (resLC.2 d).toPLC = resPLC.2 d) := by
  intro resLC resPLC
  have hRc : (R c).toPLC = R_plc c := hR c
  have hsa : (R c).saPos = (R_plc c).saPos := congrArg PLCEntry.saPos hRc
  have htp : (R c).textPos = (R_plc c).textPos := congrArg PLCEntry.textPos hRc
  have hcand : (R c).candidate = (R_plc c).candidate := congrArg PLCEntry.candidate hRc
  have hcond_eq : (decide ((R c).nsv ≤ i) && (R c).candidate) =
      (decide (nsvArr[(R_plc c).saPos]! ≤ i) && (R_plc c).candidate) := by
    rw [← hsa, ← hcand]
    congr 1
    by_cases h : (R c).nsv ≤ i
    · simp [h, hnsv_iff.mp h]
    · simp [h, mt hnsv_iff.mpr h]
  constructor
  · dsimp only [resLC, resPLC, lcUpdate]
    rw [plcUpdate_fst, hcond_eq, htp]
    split_ifs <;> rfl
  · intro d
    dsimp only [resLC, resPLC]
    by_cases hdc : d = c
    · subst hdc
      rw [plcUpdate_snd_self]
      dsimp only [lcUpdate]
      simp only [Function.update_self, LCEntry.toPLC]
      congr 1
      rcases hpsv_eq with ⟨hsa0, hnsv0, hcandT⟩ | hpsv_iff
      · have hcondF : (decide ((R d).nsv ≤ i) && (R d).candidate) = false := by
          rw [hcond_eq, ← hsa, hsa0]
          simp [hnsv0]
        rw [← hcond_eq, hcondF, ← hcand, hcandT]
        simp
      · rw [← hcond_eq, ← hsa, ← hcand]
        by_cases h1 : (R d).saPos ≤ psvI
        · have h2 : (R d).saPos < psv1Arr[i]! := hpsv_iff.mp h1
          simp [h1, h2]
        · have h2 : ¬((R d).saPos < psv1Arr[i]!) := fun h => h1 (hpsv_iff.mpr h)
          by_cases hcond : (decide ((R d).nsv ≤ i) && (R d).candidate) = true
          · simp [h1, h2, hcond]
          · simp [h1, h2, hcond]
    · rw [plcUpdate_snd_ne _ _ _ hdc]
      dsimp only [lcUpdate]
      simp only [Function.update_of_ne hdc, hR d]

private theorem lcScanLoop_inv {α : Type*} [DecidableEq α]
    {B : List α} {L : List ℕ} {sa : List ℕ} {nsvArr psv1Arr : Array ℕ}
    (hB_pos : 0 < B.length)
    (hL_len : L.length = B.length)
    (hL0 : ∀ h : 0 < L.length, L[0]'h = 0)
    (hnsv : ∀ j < B.length, nsvArr[j]! = nsv L j)
    (hpsv1 : ∀ j < B.length, psv1Arr[j]! = boxLeft L j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ B.length) :
    LCScanInv B L sa nsvArr psv1Arr k (lcScanLoop B L sa k) := by
  induction k with
  | zero => exact (Nat.not_succ_le_zero 0 hk1).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · -- Base case `k + 1 = 1`.
      have hst : lcScanLoop B L sa 1 = LCState.init α B.length := by
        simp [lcScanLoop, lcStep]
      have hplc : plcScanLoop B sa nsvArr psv1Arr 1 ∅ (fun _ => PLCEntry.init) =
          (∅, fun _ => PLCEntry.init) :=
        plcScanLoop_one B sa nsvArr psv1Arr ∅ (fun _ => PLCEntry.init)
      rw [hst]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [LCState.init, hplc]
      · intro c
        rw [hplc]
        ext <;> simp [LCState.init, LCEntry.init, LCEntry.toPLC, plcEntry_init_saPos,
          plcEntry_init_textPos, plcEntry_init_candidate]
      · intro c _
        refine ⟨fun t ht hcb => ?_, by simp [LCState.init, LCEntry.init],
          by simp [LCState.init, LCEntry.init]⟩
        have := hcb.1
        omega
      · intro c hpos
        simp [LCState.init, LCEntry.init] at hpos
      · intro x
        simp only [LCState.init, hB_pos, ↓reduceIte, List.mem_singleton]
        constructor
        · intro h; exact Or.inl h
        · rintro (rfl | ⟨hx1, hrb, _⟩)
          · rfl
          · have := hrb.1; omega
      · simp [LCState.init, hB_pos]
      · simp [LCState.init, hB_pos]
      · intro x hx
        simp only [LCState.init, hB_pos, ↓reduceIte, List.mem_singleton] at hx
        omega
      · simp [LCState.init, hB_pos]
      · intro x hx1 hx_not
        simp only [LCState.init, hB_pos, ↓reduceIte, List.mem_singleton] at hx_not
        omega
      · simp [LCState.init, hB_pos]
      · simp [LCState.init, hB_pos, numRunBreaksBefore_one]
      · simp [LCState.init, hB_pos]
      · simp [LCState.init, hB_pos, numRunBreaksBefore_one]
    · -- Inductive step `k → k + 1` with `1 ≤ k < B.length`.
      have ih' := ih hk_pos (by omega)
      have hk_lt_B : k < B.length := by omega
      have hk_lt_L : k < L.length := hL_len.symm ▸ hk_lt_B
      set st := lcScanLoop B L sa k
      set plcPrev := plcScanLoop B sa nsvArr psv1Arr k ∅ (fun _ => PLCEntry.init)
      have hstk_rb : ∀ x ∈ st.nsvStack, x = 0 ∨ IsRunBreak B x := fun x hx => by
        rcases (ih'.nsv_mem x).mp hx with rfl | ⟨_, hrb, _⟩
        · exact Or.inl rfl
        · exact Or.inr hrb
      set popRes := lcPopNsv B L k st.nsvStack st.table st.nsvPops
      have hpop := lcPopNsv_spec B L k st.nsvStack st.table st.nsvPops hstk_rb
      change popRes.1.length + popRes.2.2 = st.nsvStack.length + st.nsvPops ∧ _ at hpop
      obtain ⟨hpop_len, pref, hpref_eq, hpref_gt, htop_le, hR1_toPLC, hR1_nsv⟩ := hpop
      -- `0` is never popped because `L[0]! = 0 ≤ L[k]!`.
      have hL0' : L[0]! = 0 := by
        rw [getElem!_pos L 0 (by omega), hL0 (by omega)]
      have h0_not_pref : 0 ∉ pref := fun h0 => by
        have := hpref_gt 0 h0
        omega
      -- Every `x ∈ pref` is a run break `< k` with `nsv L x = k`.
      have hpref_spec : ∀ x ∈ pref, x < k ∧ IsRunBreak B x ∧ nsv L x = k := by
        intro x hx
        have hx_st : x ∈ st.nsvStack := hpref_eq ▸ List.mem_append_left popRes.1 hx
        have hx_ne0 : x ≠ 0 := fun h => h0_not_pref (h ▸ hx)
        obtain ⟨hxk, hrb, hnsv_ge⟩ := ((ih'.nsv_mem x).mp hx_st).resolve_left hx_ne0
        have hnsv_le : nsv L x ≤ k :=
          (nsv_le_iff L (by omega) (by omega)).mpr
            (Or.inr ⟨k, hxk, le_rfl, hk_lt_L, hpref_gt x hx⟩)
        exact ⟨hxk, hrb, by omega⟩
      -- Every `x ∈ popRes.1` has `L[x]! ≤ L[k]!`, hence `k + 1 ≤ nsv L x` (when `x ≠ 0`).
      have hpop1_le : ∀ x ∈ popRes.1, L[x]! ≤ L[k]! := by
        cases hres : popRes.1 with
        | nil => intro _ h; exact (List.not_mem_nil h).elim
        | cons top tl =>
          rw [hres] at htop_le
          have hmono := ih'.nsv_mono
          rw [hpref_eq, hres, List.pairwise_append] at hmono
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact htop_le
          · exact le_trans ((List.pairwise_cons.mp hmono.2.1).1 x hx_tl) htop_le
      have hpop1_nsv : ∀ x ∈ popRes.1, x = 0 ∨ (x < k ∧ IsRunBreak B x ∧ k + 1 ≤ nsv L x) := by
        intro x hx
        have hx_st : x ∈ st.nsvStack := hpref_eq ▸ List.mem_append_right pref hx
        rcases (ih'.nsv_mem x).mp hx_st with rfl | ⟨hxk, hrb, hnsv_ge⟩
        · exact Or.inl rfl
        · right
          have hne : nsv L x ≠ k := by
            intro heq
            have hlt := getElem!_nsv_lt L (i := x) (by omega)
            rw [heq] at hlt
            have := hpop1_le x hx
            omega
          exact ⟨hxk, hrb, by omega⟩
      have hpref_iff : ∀ x, x ∈ pref ↔ x < k ∧ IsRunBreak B x ∧ nsv L x = k := by
        intro x
        constructor
        · exact hpref_spec x
        · rintro ⟨hxk, hrb, hnsv_eq⟩
          have hx_st : x ∈ st.nsvStack := (ih'.nsv_mem x).mpr (Or.inr ⟨hxk, hrb, by omega⟩)
          rw [hpref_eq, List.mem_append] at hx_st
          refine hx_st.resolve_right fun hx_res => ?_
          rcases hpop1_nsv x hx_res with rfl | ⟨_, _, hge⟩
          · have := hrb.1; omega
          · omega
      -- Crucial `R1` `nsv` invariant after `lcPopNsv` (before processing run break `k`):
      -- For every symbol `c`:
      -- (1) if `(R1 c).saPos = 0`, then `(R1 c).nsv = B.length`
      -- (2) if `1 ≤ (R1 c).saPos`, then `(R1 c).nsv < k + 1 ↔ nsv L (R1 c).saPos < k + 1`
      --     and `(R1 c).nsv < k + 1 ∨ (R1 c).nsv = B.length`.
      have hR1_saPos : ∀ c, (popRes.2.1 c).saPos = (st.table c).saPos := fun c =>
        congrArg PLCEntry.saPos (hR1_toPLC c)
      have hR1_zero : ∀ c, (popRes.2.1 c).saPos = 0 →
          (∀ t < k, ¬IsCRunBreak B c t) ∧ (popRes.2.1 c).nsv = B.length ∧
            (popRes.2.1 c).candidate = true := by
        intro c h0
        rw [hR1_saPos] at h0
        obtain ⟨hno_cb, hnsv_len, hcandT⟩ := ih'.saPos_zero c h0
        refine ⟨hno_cb, ?_, (congrArg PLCEntry.candidate (hR1_toPLC c)).trans hcandT⟩
        rw [hR1_nsv c]
        have hnot_ex : ¬∃ top ∈ pref, IsCRunBreak B c top := by
          rintro ⟨top, htop_pref, hcb⟩
          exact hno_cb top (hpref_spec top htop_pref).1 hcb
        simp [hnot_ex, hnsv_len]
      have hR1_pos : ∀ c, 1 ≤ (popRes.2.1 c).saPos →
          (popRes.2.1 c).saPos < k ∧
            IsCRunBreak B c (popRes.2.1 c).saPos ∧
            (∀ t < k, IsCRunBreak B c t → t ≤ (popRes.2.1 c).saPos) ∧
            ((popRes.2.1 c).nsv < k + 1 ↔ nsv L (popRes.2.1 c).saPos < k + 1) ∧
            ((popRes.2.1 c).nsv < k + 1 ∨ (popRes.2.1 c).nsv = B.length) := by
        intro c hpos
        rw [hR1_saPos] at hpos ⊢
        obtain ⟨hsa_lt, hsa_cb, hsa_max, hnsv_iff_k, hnsv_or⟩ := ih'.saPos_pos c hpos
        refine ⟨hsa_lt, hsa_cb, hsa_max, ?_, ?_⟩
        · rw [hR1_nsv c]
          by_cases hex : ∃ top ∈ pref, IsCRunBreak B c top
          · simp only [hex, ↓reduceIte, Nat.lt_succ_self, true_iff]
            -- Key overwrite proof: `top ≤ saPos < k = nsv L top` implies `L[top] ≤ L[saPos]` and
            -- `L[k] < L[top]`, so `L[k] < L[saPos]`, hence `nsv L saPos ≤ k < k + 1`!
            obtain ⟨top, htop_pref, htop_cb⟩ := hex
            obtain ⟨htop_lt_k, _, htop_nsv⟩ := hpref_spec top htop_pref
            have htop_le_sa : top ≤ (st.table c).saPos := hsa_max top htop_lt_k htop_cb
            have hL_le : L[top]! ≤ L[(st.table c).saPos]! :=
              getElem!_le_of_lt_nsv L htop_le_sa (by omega)
            have hL_gt : L[k]! < L[top]! := hpref_gt top htop_pref
            have hnsv_le : nsv L (st.table c).saPos ≤ k :=
              (nsv_le_iff L (by omega) (by omega)).mpr
                (Or.inr ⟨k, hsa_lt, le_rfl, hk_lt_L, lt_of_lt_of_le hL_gt hL_le⟩)
            omega
          · simp only [hex, ↓reduceIte]
            have hnsv_ne_k : nsv L (st.table c).saPos ≠ k := by
              intro heq
              have hrb : IsRunBreak B (st.table c).saPos :=
                ⟨hsa_cb.1, hsa_cb.2.1, hsa_cb.2.2.1⟩
              have hin_pref : (st.table c).saPos ∈ pref :=
                (hpref_iff _).mpr ⟨hsa_lt, hrb, heq⟩
              exact hex ⟨(st.table c).saPos, hin_pref, hsa_cb⟩
            constructor
            · intro hlt
              rcases hnsv_or with hlt_k | hlen_eq
              · exact Nat.lt_succ_of_lt (hnsv_iff_k.mp hlt_k)
              · omega
            · intro hlt
              have hlt_k : nsv L (st.table c).saPos < k := by omega
              exact Nat.lt_succ_of_lt (hnsv_iff_k.mpr hlt_k)
        · rw [hR1_nsv c]
          by_cases hex : ∃ top ∈ pref, IsCRunBreak B c top
          · simp [hex]
          · simp only [hex, ↓reduceIte]
            rcases hnsv_or with hlt_k | hlen_eq
            · exact Or.inl (Nat.lt_succ_of_lt hlt_k)
            · exact Or.inr hlen_eq
      have hpop1_sorted : popRes.1.Pairwise (· > ·) := by
        have hp := ih'.nsv_sorted
        rw [hpref_eq, List.pairwise_append] at hp
        exact hp.2.1
      have hpop1_mono : popRes.1.Pairwise (fun a b => L[b]! ≤ L[a]!) := by
        have hp := ih'.nsv_mono
        rw [hpref_eq, List.pairwise_append] at hp
        exact hp.2.1
      have hpop1_mem : ∀ x, x ∈ popRes.1 ↔ x = 0 ∨ (x < k ∧ IsRunBreak B x ∧ k + 1 ≤ nsv L x) := by
        intro x
        constructor
        · exact hpop1_nsv x
        · rintro (rfl | ⟨hxk, hrb, hnsv_ge⟩)
          · have h0_st : 0 ∈ st.nsvStack := (ih'.nsv_mem 0).mpr (Or.inl rfl)
            rw [hpref_eq, List.mem_append] at h0_st
            exact h0_st.resolve_left h0_not_pref
          · have hx_st : x ∈ st.nsvStack := (ih'.nsv_mem x).mpr (Or.inr ⟨hxk, hrb, by omega⟩)
            rw [hpref_eq, List.mem_append] at hx_st
            refine hx_st.resolve_left fun hx_pref => ?_
            have := (hpref_spec x hx_pref).2.2
            omega
      -- Unfold one step of both `lcScanLoop` and `plcScanLoop`.
      have hk_ge1 : 1 ≤ k := hk_pos
      have hlc_step : lcScanLoop B L sa (k + 1) = lcStep B L sa k st := rfl
      have hplc_step : plcScanLoop B sa nsvArr psv1Arr (k + 1) ∅ (fun _ => PLCEntry.init) =
          if B[k]'hk_lt_B ≠ B[k - 1]'(by omega) then
            let (S2, R2) := plcUpdate nsvArr psv1Arr k (B[k - 1]'(by omega))
              (B.length - sa[k - 1]!) plcPrev.1 plcPrev.2
            plcUpdate nsvArr psv1Arr k (B[k]'hk_lt_B) (B.length - sa[k]!) S2 R2
          else plcPrev := by
        change (if h1 : 1 ≤ k then if h2 : k < B.length then
            if B[k]'h2 ≠ B[k - 1]'(by omega) then
              let (S2, R2) := plcUpdate nsvArr psv1Arr k (B[k - 1]'(by omega))
                (B.length - sa[k - 1]!) plcPrev.1 plcPrev.2
              plcUpdate nsvArr psv1Arr k (B[k]'h2) (B.length - sa[k]!) S2 R2
            else plcPrev else plcPrev else plcPrev) = _
        simp only [hk_ge1, hk_lt_B, ↓reduceDIte]
      rw [hlc_step]
      dsimp only [lcStep]
      simp only [hk_ge1, hk_lt_B, ↓reduceDIte]
      by_cases hbrk : B[k]'hk_lt_B ≠ B[k - 1]'(by omega)
      · -- Branch 1: `k` IS a run break (`B[k] ≠ B[k - 1]`).
        have hrb_k : IsRunBreak B k := ⟨hk_pos, hk_lt_B, Ne.symm hbrk⟩
        simp only [ne_eq, hbrk, not_false_eq_true, ↓reduceIte]
        set psvRes := popGe L k st.psvStack
        have hpsv_pop := popGe_spec L k st.psvStack
        change psvRes.1.length + psvRes.2 = st.psvStack.length ∧ _ at hpsv_pop
        obtain ⟨hpsv_len, ppref, hppref_eq, hppref_ge, hptop_lt⟩ := hpsv_pop
        set psvI := match psvRes.1 with | [] => 0 | top :: _ => top
        have hpsv1_sub : ∀ x ∈ psvRes.1, x ∈ st.psvStack := fun x hx =>
          hppref_eq ▸ List.mem_append_right ppref hx
        have hpsv1_sorted : psvRes.1.Pairwise (· > ·) := by
          have hp := ih'.psv_sorted
          rw [hppref_eq, List.pairwise_append] at hp
          exact hp.2.1
        -- Prove `psvI` matches `boxLeft L k`:
        -- if `psvRes.1 = []`, then `boxLeft L k = 0` and `psvI = 0`;
        -- if `psvRes.1 = top :: _`, then `boxLeft L k = top + 1` and `psvI = top`.
        have hbox_psvI : (psvRes.1 = [] ∧ boxLeft L k = 0 ∧ psvI = 0) ∨
            (0 < boxLeft L k ∧ psvI + 1 = boxLeft L k) := by
          cases hpsv_eq : psvRes.1 with
          | nil =>
            left
            refine ⟨rfl, ?_, by simp [psvI, hpsv_eq]⟩
            rw [boxLeft_eq_zero_iff]
            have hdom_all : ∀ d x, x < k → k - x = d → L[k]! ≤ L[x]! := by
              intro d
              induction d using Nat.strong_induction_on with
              | ind d ihd =>
                intro x hxk hdx
                by_cases hx_stk : x ∈ st.psvStack
                · rw [hppref_eq, hpsv_eq, List.append_nil] at hx_stk
                  exact hppref_ge x hx_stk
                · obtain ⟨j, hxj, hjk, hLjx⟩ := ih'.psv_dom x hxk hx_stk
                  exact le_trans (ihd (k - j) (by omega) j hjk rfl) hLjx
            intro x hxk
            exact hdom_all (k - x) x hxk rfl
          | cons top tl =>
            right
            rw [hpsv_eq] at hptop_lt
            have htop_lt_k : top < k :=
              ih'.psv_lt top (hpsv1_sub top (hpsv_eq ▸ List.mem_cons_self))
            have hbl_eq : boxLeft L k = top + 1 := by
              refine (boxLeft_eq_iff L k (top + 1)).mpr ⟨by omega, ?_, by simpa using hptop_lt⟩
              have hdom_mid : ∀ d j, top < j → j < k → k - j = d → L[k]! ≤ L[j]! := by
                intro d
                induction d using Nat.strong_induction_on with
                | ind d ihd =>
                  intro j htj hjk hdj
                  by_cases hj_stk : j ∈ st.psvStack
                  · rw [hppref_eq, hpsv_eq, List.mem_append] at hj_stk
                    rcases hj_stk with hj_pref | hj_tail
                    · exact hppref_ge j hj_pref
                    · rcases List.mem_cons.mp hj_tail with rfl | hj_tl
                      · omega
                      · rw [hpsv_eq, List.pairwise_cons] at hpsv1_sorted
                        have := hpsv1_sorted.1 j hj_tl
                        omega
                  · obtain ⟨j', hjj', hj'k, hLj'⟩ := ih'.psv_dom j hjk hj_stk
                    exact le_trans (ihd (k - j') (by omega) j' (by omega) hj'k rfl) hLj'
              intro j htj hjk
              rcases eq_or_lt_of_le hjk with rfl | hlt_k
              · exact le_rfl
              · exact hdom_mid (k - j) j (by omega) hlt_k rfl
            exact ⟨by omega, by simp [psvI, hpsv_eq, hbl_eq]⟩
        -- Helper: for any symbol `c`, `R1 c` satisfies both hypotheses of `lcUpdate_eq_plcUpdate`.
        have hnsv_iff_R1 : ∀ c, ((popRes.2.1 c).nsv ≤ k) ↔ (nsvArr[(popRes.2.1 c).saPos]! ≤ k) := by
          intro c
          rcases Nat.eq_zero_or_pos (popRes.2.1 c).saPos with h0 | hpos
          · have hlen_nsv := (hR1_zero c h0).2.1
            have hnsv0 : nsvArr[0]! = B.length := by
              rw [hnsv 0 (by omega), ← hL_len]
              exact (nsv_eq_length_iff L 0).mpr fun j _ _ => by rw [hL0']; exact Nat.zero_le _
            rw [h0, hlen_nsv, hnsv0]
          · obtain ⟨hsa_lt, _, _, hiff, _⟩ := hR1_pos c hpos
            have hnsv_sa : nsvArr[(popRes.2.1 c).saPos]! = nsv L (popRes.2.1 c).saPos :=
              hnsv _ (by omega)
            rw [hnsv_sa]
            constructor
            · intro hle
              have := hiff.mp (Nat.lt_succ_of_le hle)
              omega
            · intro hle
              have := hiff.mpr (Nat.lt_succ_of_le hle)
              omega
        have hpsv_cond_R1 : ∀ c,
            ((popRes.2.1 c).saPos = 0 ∧ ¬(nsvArr[0]! ≤ k) ∧ (popRes.2.1 c).candidate = true) ∨
              (((popRes.2.1 c).saPos ≤ psvI) ↔ ((popRes.2.1 c).saPos < psv1Arr[k]!)) := by
          intro c
          rcases Nat.eq_zero_or_pos (popRes.2.1 c).saPos with h0 | hpos
          · left
            have hnsv0 : nsvArr[0]! = B.length := by
              rw [hnsv 0 (by omega), ← hL_len]
              exact (nsv_eq_length_iff L 0).mpr fun j _ _ => by rw [hL0']; exact Nat.zero_le _
            exact ⟨h0, by omega, (hR1_zero c h0).2.2⟩
          · right
            rw [hpsv1 k hk_lt_B]
            rcases hbox_psvI with ⟨_, hbl0, hpsv0⟩ | ⟨hbl_pos, hpsv_eq⟩
            · rw [hbl0, hpsv0]; omega
            · omega
        -- Apply `lcUpdate_eq_plcUpdate` twice (for `c1 = B[k - 1]` and `c2 = B[k]`).
        set c1 := B[k - 1]'(by omega)
        set c2 := B[k]'hk_lt_B
        have hc12 : c1 ≠ c2 := Ne.symm hbrk
        have hcb1 : IsCRunBreak B c1 k := ⟨hk_pos, hk_lt_B, Ne.symm hbrk, Or.inl rfl⟩
        have hcb2 : IsCRunBreak B c2 k := ⟨hk_pos, hk_lt_B, Ne.symm hbrk, Or.inr rfl⟩
        set lc2 := lcUpdate B.length k psvI c1 (B.length - sa[k - 1]!) st.output popRes.2.1
        set plc2 := plcUpdate nsvArr psv1Arr k c1 (B.length - sa[k - 1]!) plcPrev.1 plcPrev.2
        have hupd1 := lcUpdate_eq_plcUpdate (n := B.length) (i := k) (psvI := psvI)
          (nsvArr := nsvArr) (psv1Arr := psv1Arr) (c := c1) (tp := B.length - sa[k - 1]!)
          (S := plcPrev.1) (R := popRes.2.1) (R_plc := plcPrev.2)
          (fun d => (hR1_toPLC d).trans (ih'.table_toPLC d))
          (hnsv_iff_R1 c1) (hpsv_cond_R1 c1)
        have hlc2_eq_S : lc2.1 = plc2.1 := by
          simpa [lc2, plc2, ih'.output_eq] using hupd1.1
        have hlc2_eq_R : ∀ d, (lc2.2 d).toPLC = plc2.2 d := fun d => by
          simpa [lc2, plc2, ih'.output_eq] using hupd1.2 d
        have hlc2_c2 : lc2.2 c2 = popRes.2.1 c2 := by
          simp [lc2, lcUpdate, Function.update_of_ne hc12.symm]
        set lc3 := lcUpdate B.length k psvI c2 (B.length - sa[k]!) lc2.1 lc2.2
        set plc3 := plcUpdate nsvArr psv1Arr k c2 (B.length - sa[k]!) plc2.1 plc2.2
        have hupd2 := lcUpdate_eq_plcUpdate (n := B.length) (i := k) (psvI := psvI)
          (nsvArr := nsvArr) (psv1Arr := psv1Arr) (c := c2) (tp := B.length - sa[k]!)
          (S := plc2.1) (R := lc2.2) (R_plc := plc2.2)
          hlc2_eq_R
          (by rw [hlc2_c2]; exact hnsv_iff_R1 c2)
          (by rw [hlc2_c2]; exact hpsv_cond_R1 c2)
        have hlc3_eq_S : lc3.1 = plc3.1 := by
          simpa [lc3, plc3, hlc2_eq_S] using hupd2.1
        have hlc3_eq_R : ∀ d, (lc3.2 d).toPLC = plc3.2 d := fun d => by
          simpa [lc3, plc3, hlc2_eq_S] using hupd2.2 d
        have hlc3_c2_sa : (lc3.2 c2).saPos = k ∧ (lc3.2 c2).nsv = B.length := by
          simp [lc3, lcUpdate, Function.update_self]
        have hlc3_c1_sa : (lc3.2 c1).saPos = k ∧ (lc3.2 c1).nsv = B.length := by
          simp [lc3, lc2, lcUpdate, Function.update_of_ne hc12, Function.update_self]
        have hlc3_other : ∀ c, c ≠ c1 → c ≠ c2 → lc3.2 c = popRes.2.1 c := fun c h1 h2 => by
          simp [lc3, lc2, lcUpdate, Function.update_of_ne h2, Function.update_of_ne h1]
        have hnum_succ : numRunBreaksBefore B (k + 1) = numRunBreaksBefore B k + 1 := by
          rw [numRunBreaksBefore_succ]
          simp only [hrb_k, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hplc_step]; simp only [ne_eq, hbrk, not_false_eq_true, ↓reduceIte]; exact hlc3_eq_S
        · intro c
          rw [hplc_step]
          simp only [ne_eq, hbrk, not_false_eq_true, ↓reduceIte]
          exact hlc3_eq_R c
        · intro c h0
          dsimp only at h0 ⊢
          have hc1 : c ≠ c1 := by intro h; subst h; rw [hlc3_c1_sa.1] at h0; omega
          have hc2 : c ≠ c2 := by intro h; subst h; rw [hlc3_c2_sa.1] at h0; omega
          rw [hlc3_other c hc1 hc2] at h0 ⊢
          obtain ⟨hno, hlen, hcandT⟩ := hR1_zero c h0
          refine ⟨fun t ht hcb => ?_, hlen, hcandT⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htk
          · rcases hcb.2.2.2 with heq | heq
            · exact hc1 heq.symm
            · exact hc2 heq.symm
          · exact hno t htk hcb
        · intro c hpos
          dsimp only at hpos ⊢
          by_cases hc2 : c = c2
          · subst hc2
            rw [hlc3_c2_sa.1, hlc3_c2_sa.2]
            refine ⟨Nat.lt_succ_self k, hcb2, fun t ht _ => Nat.le_of_lt_succ ht, ?_, Or.inr rfl⟩
            have hlt_nsv : k < nsv L k := lt_nsv L hk_lt_L
            omega
          · by_cases hc1 : c = c1
            · subst hc1
              rw [hlc3_c1_sa.1, hlc3_c1_sa.2]
              refine ⟨Nat.lt_succ_self k, hcb1, fun t ht _ => Nat.le_of_lt_succ ht, ?_, Or.inr rfl⟩
              have hlt_nsv : k < nsv L k := lt_nsv L hk_lt_L
              omega
            · rw [hlc3_other c hc1 hc2] at hpos ⊢
              obtain ⟨hsa_lt, hsa_cb, hsa_max, hiff, hor⟩ := hR1_pos c hpos
              refine ⟨Nat.lt_succ_of_lt hsa_lt, hsa_cb, fun t ht hcb => ?_, hiff, hor⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htk
              · rcases hcb.2.2.2 with heq | heq
                · exact (hc1 heq.symm).elim
                · exact (hc2 heq.symm).elim
              · exact hsa_max t htk hcb
        · intro x
          change x ∈ k :: popRes.1 ↔ _
          rw [List.mem_cons, hpop1_mem x]
          constructor
          · rintro (rfl | rfl | ⟨hxk, hrb, hge⟩)
            · exact Or.inr ⟨Nat.lt_succ_self x, hrb_k, lt_nsv L hk_lt_L⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨Nat.lt_succ_of_lt hxk, hrb, hge⟩
          · rintro (rfl | ⟨hxk1, hrb, hge⟩)
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxk1) with rfl | hxk
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨hxk, hrb, hge⟩)
        · change (k :: popRes.1).Pairwise (· > ·)
          rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hpop1_sorted⟩
          rcases hpop1_nsv x hx with rfl | ⟨hxk, _, _⟩
          · exact hk_pos
          · exact hxk
        · change (k :: popRes.1).Pairwise (fun a b => L[b]! ≤ L[a]!)
          rw [List.pairwise_cons]
          exact ⟨hpop1_le, hpop1_mono⟩
        · intro x hx
          change x ∈ k :: psvRes.1 at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.lt_succ_self x
          · exact Nat.lt_succ_of_lt (ih'.psv_lt x (hpsv1_sub x hx'))
        · change (k :: psvRes.1).Pairwise (· > ·)
          rw [List.pairwise_cons]
          exact ⟨fun x hx => ih'.psv_lt x (hpsv1_sub x hx), hpsv1_sorted⟩
        · intro x hxk1 hx_not
          change x ∉ k :: psvRes.1 at hx_not
          have hx_ne : x ≠ k := fun h => hx_not (h ▸ List.mem_cons_self)
          have hx_lt_k : x < k := by omega
          have hx_not_res : x ∉ psvRes.1 := fun h => hx_not (List.mem_cons_of_mem k h)
          by_cases hx_st : x ∈ st.psvStack
          · rw [hppref_eq, List.mem_append] at hx_st
            exact ⟨k, hx_lt_k, Nat.lt_succ_self k, hppref_ge x (hx_st.resolve_right hx_not_res)⟩
          · obtain ⟨j, hxj, hjk, hLj⟩ := ih'.psv_dom x hx_lt_k hx_st
            exact ⟨j, hxj, Nat.lt_succ_of_lt hjk, hLj⟩
        · change (k :: psvRes.1).length + (st.psvPops + psvRes.2) = k + 1
          have h1 := ih'.psv_pops_eq
          simp only [List.length_cons]
          omega
        · change (k :: popRes.1).length + popRes.2.2 = 1 + numRunBreaksBefore B (k + 1)
          have h1 := ih'.nsv_pops_eq
          simp only [List.length_cons, hnum_succ]
          omega
        · change max st.peakPsvSize (k :: psvRes.1).length ≤ k + 1
          have h1 := ih'.peak_psv_le
          have h2 := ih'.psv_pops_eq
          simp only [List.length_cons]
          omega
        · change max st.peakNsvSize (k :: popRes.1).length ≤ 1 + numRunBreaksBefore B (k + 1)
          have h1 := ih'.peak_nsv_le
          have h2 := ih'.nsv_pops_eq
          simp only [List.length_cons, hnum_succ]
          omega
      · -- Branch 2: `k` is NOT a run break (`B[k] = B[k - 1]`).
        have hnot_rb : ¬IsRunBreak B k := fun ⟨_, _, hne⟩ => hbrk (Ne.symm hne)
        have hnot_cb : ∀ c, ¬IsCRunBreak B c k := fun c ⟨_, _, hne, _⟩ => hbrk (Ne.symm hne)
        have hnum_succ : numRunBreaksBefore B (k + 1) = numRunBreaksBefore B k := by
          rw [numRunBreaksBefore_succ]
          simp only [hnot_rb, ↓reduceIte, Nat.add_zero]
        simp only [hbrk, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hplc_step]; simp only [hbrk, ↓reduceIte]; exact ih'.output_eq
        · intro c
          rw [hplc_step]
          simp only [hbrk, ↓reduceIte]
          exact (hR1_toPLC c).trans (ih'.table_toPLC c)
        · intro c h0
          obtain ⟨hno, hlen, hcandT⟩ := hR1_zero c h0
          refine ⟨fun t ht hcb => ?_, hlen, hcandT⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htk
          · exact hnot_cb c hcb
          · exact hno t htk hcb
        · intro c hpos
          obtain ⟨hsa_lt, hsa_cb, hsa_max, hiff, hor⟩ := hR1_pos c hpos
          refine ⟨Nat.lt_succ_of_lt hsa_lt, hsa_cb, fun t ht hcb => ?_, hiff, hor⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htk
          · exact (hnot_cb c hcb).elim
          · exact hsa_max t htk hcb
        · intro x
          rw [hpop1_mem x]
          constructor
          · rintro (rfl | ⟨hxk, hrb, hge⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨Nat.lt_succ_of_lt hxk, hrb, hge⟩
          · rintro (rfl | ⟨hxk1, hrb, hge⟩)
            · exact Or.inl rfl
            · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxk1) with rfl | hxk
              · exact (hnot_rb hrb).elim
              · exact Or.inr ⟨hxk, hrb, hge⟩
        · exact hpop1_sorted
        · exact hpop1_mono
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Nat.lt_succ_self x
          · exact Nat.lt_succ_of_lt (ih'.psv_lt x hx')
        · rw [List.pairwise_cons]
          exact ⟨fun x hx => ih'.psv_lt x hx, ih'.psv_sorted⟩
        · intro x hxk1 hx_not
          have hx_ne : x ≠ k := fun h => hx_not (h ▸ List.mem_cons_self)
          have hx_lt_k : x < k := by omega
          have hx_not_st : x ∉ st.psvStack := fun h => hx_not (List.mem_cons_of_mem k h)
          obtain ⟨j, hxj, hjk, hLj⟩ := ih'.psv_dom x hx_lt_k hx_not_st
          exact ⟨j, hxj, Nat.lt_succ_of_lt hjk, hLj⟩
        · change (k :: st.psvStack).length + st.psvPops = k + 1
          have h1 := ih'.psv_pops_eq
          simp only [List.length_cons]
          omega
        · change popRes.1.length + popRes.2.2 = 1 + numRunBreaksBefore B (k + 1)
          have h1 := ih'.nsv_pops_eq
          rw [hnum_succ]
          omega
        · change max st.peakPsvSize (k :: st.psvStack).length ≤ k + 1
          have h1 := ih'.peak_psv_le
          have h2 := ih'.psv_pops_eq
          simp only [List.length_cons]
          omega
        · change max st.peakNsvSize popRes.1.length ≤ 1 + numRunBreaksBefore B (k + 1)
          have h1 := ih'.peak_nsv_le
          have h2 := ih'.nsv_pops_eq
          rw [hnum_succ]
          omega

/-! ## Main Theorems for Algorithm 2 (`LC-Algorithm`) -/

/-- **Algorithm 2 = Algorithm 1**: on EVERY input string `T`, Algorithm 2 (`lcAlgorithm T`)
produces the exact same output set as Algorithm 1 (`plcAlgorithm T`). -/
theorem lcAlgorithm_eq_plcAlgorithm {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    lcAlgorithm T = plcAlgorithm T := by
  rcases T.eq_nil_or_concat with rfl | ⟨u, s, rfl⟩
  · rw [plcAlgorithm_eq_union]
    unfold lcAlgorithm lcFinalize
    have hlen : (bwtR ([] : List α)).length = 0 := by simp
    dsimp only
    rw [hlen, plcScanLoop_zero]
    simp [lcScanLoop, LCState.init, LCEntry.init, plcEntry_init_candidate, plcEntry_init_textPos]
  · set T' := u.concat s
    have hB_pos : 0 < (bwtR T').length := by simp [T']
    have hL_len : (lcpR T').length = (bwtR T').length := by simp
    have hL0 : ∀ h : 0 < (lcpR T').length, (lcpR T')[0]'h = 0 := fun h =>
      getElem_lcpArray_zero (revText T') (saR T') h
    have hpsv_spec := computeBoxLeftArray_spec (lcpR T')
    have hnsv_spec := computeNSVArray_spec (lcpR T')
    have hinv := lcScanLoop_inv (sa := saR T') hB_pos hL_len hL0
      (fun j hj => hnsv_spec.2.1 j (hL_len.symm ▸ hj))
      (fun j hj => hpsv_spec.2.1 j (hL_len.symm ▸ hj))
      (k := (bwtR T').length) hB_pos le_rfl
    rw [plcAlgorithm_eq_union]
    unfold lcAlgorithm lcFinalize
    dsimp only
    rw [hinv.output_eq]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, ?_, ?_⟩
      · exact (congrArg PLCEntry.candidate (hinv.table_toPLC c)).symm.trans hc
      · exact (congrArg PLCEntry.textPos (hinv.table_toPLC c)).symm
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, ?_, ?_⟩
      · exact (congrArg PLCEntry.candidate (hinv.table_toPLC c)).trans hc
      · exact congrArg PLCEntry.textPos (hinv.table_toPLC c)

/-- Guarded Algorithm 2 equals Guarded Algorithm 1 on every input string `T`. -/
theorem lcAlgorithmGuarded_eq_plcAlgorithmGuarded {α : Type*} [LinearOrder α] [Fintype α]
    (T : List α) : lcAlgorithmGuarded T = plcAlgorithmGuarded T := by
  rcases T.eq_nil_or_concat with rfl | ⟨u, s, rfl⟩
  · rw [plcAlgorithmGuarded_eq_ite]
    unfold lcAlgorithmGuarded lcFinalizeGuarded
    have hlen : (bwtR ([] : List α)).length = 0 := by simp
    dsimp only
    rw [hlen, plcScanLoop_zero]
    simp [lcScanLoop, LCState.init, LCEntry.init, plcEntry_init_candidate, plcEntry_init_textPos]
  · set T' := u.concat s
    have hB_pos : 0 < (bwtR T').length := by simp [T']
    have hL_len : (lcpR T').length = (bwtR T').length := by simp
    have hL0 : ∀ h : 0 < (lcpR T').length, (lcpR T')[0]'h = 0 := fun h =>
      getElem_lcpArray_zero (revText T') (saR T') h
    have hpsv_spec := computeBoxLeftArray_spec (lcpR T')
    have hnsv_spec := computeNSVArray_spec (lcpR T')
    have hinv := lcScanLoop_inv (sa := saR T') hB_pos hL_len hL0
      (fun j hj => hnsv_spec.2.1 j (hL_len.symm ▸ hj))
      (fun j hj => hpsv_spec.2.1 j (hL_len.symm ▸ hj))
      (k := (bwtR T').length) hB_pos le_rfl
    rw [plcAlgorithmGuarded_eq_ite]
    unfold lcAlgorithmGuarded lcFinalizeGuarded
    dsimp only
    split_ifs with h1
    · rfl
    · rw [hinv.output_eq]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨c, ⟨hc, htp⟩, rfl⟩
        set stLC := lcScanLoop (bwtR T') (lcpR T') (saR T') (bwtR T').length
        set stPLC := plcScanLoop (bwtR T') (saR T') (computeNSVArray (lcpR T')).1
          (computeBoxLeftArray (lcpR T')).1 (bwtR T').length ∅ (fun _ => PLCEntry.init)
        have hcand_eq : (stLC.table c).candidate = (stPLC.2 c).candidate :=
          congrArg PLCEntry.candidate (hinv.table_toPLC c)
        have htp_eq : (stLC.table c).textPos = (stPLC.2 c).textPos :=
          congrArg PLCEntry.textPos (hinv.table_toPLC c)
        exact ⟨c, ⟨hcand_eq.symm.trans hc, htp_eq ▸ htp⟩, htp_eq.symm⟩
      · rintro ⟨c, ⟨hc, htp⟩, rfl⟩
        set stLC := lcScanLoop (bwtR T') (lcpR T') (saR T') (bwtR T').length
        set stPLC := plcScanLoop (bwtR T') (saR T') (computeNSVArray (lcpR T')).1
          (computeBoxLeftArray (lcpR T')).1 (bwtR T').length ∅ (fun _ => PLCEntry.init)
        have hcand_eq : (stLC.table c).candidate = (stPLC.2 c).candidate :=
          congrArg PLCEntry.candidate (hinv.table_toPLC c)
        have htp_eq : (stLC.table c).textPos = (stPLC.2 c).textPos :=
          congrArg PLCEntry.textPos (hinv.table_toPLC c)
        exact ⟨c, ⟨hcand_eq.trans hc, htp_eq.symm ▸ htp⟩, htp_eq⟩

/-- **Algorithm 2 (Correctness)** (`\label{alg:lc-algo}`, `main.tex:277-321`): for every
sentinel-terminated text `T` of length `|T| ≥ 2` over its effective alphabet (`∀ c : α, c ∈ T`),
Algorithm 2 (`lcAlgorithm T`) computes a suffixient set of smallest cardinality. -/
theorem lcAlgorithm_isSmallestSuffixientSet {α : Type*} [LinearOrder α] [Fintype α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) (heff : ∀ c : α, c ∈ T) :
    IsSmallestSuffixientSet T (lcAlgorithm T) := by
  rw [lcAlgorithm_eq_plcAlgorithm]
  exact plcAlgorithm_isSmallestSuffixientSet hT hlen heff

/-- Guarded Algorithm 2 computes a smallest suffixient set for EVERY sentinel-terminated text `T`
over ANY finite alphabet `α`. -/
theorem lcAlgorithmGuarded_isSmallestSuffixientSet {α : Type*} [LinearOrder α] [Fintype α]
    {T : List α} (hT : SentinelTerminated T) :
    IsSmallestSuffixientSet T (lcAlgorithmGuarded T) := by
  rw [lcAlgorithmGuarded_eq_plcAlgorithmGuarded]
  exact plcAlgorithmGuarded_isSmallestSuffixientSet hT

/-- `lcRun` computes the exact same output as `lcAlgorithm`. -/
theorem lcRun_output_eq {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    (lcRun T).output = lcAlgorithm T := rfl

theorem lcRun_psvPops {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    (lcRun T).psvPops = (lcScanLoop (bwtR T) (lcpR T) (saR T) (bwtR T).length).psvPops := rfl

theorem lcRun_nsvPops {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    (lcRun T).nsvPops = (lcScanLoop (bwtR T) (lcpR T) (saR T) (bwtR T).length).nsvPops := rfl

/-- **Algorithm 2 (Amortized Linear Time & Streaming Stack-Space Bounds)** (`main.tex:277,414`):
for every sentinel-terminated text `T` of length `|T| ≥ 2` over its effective alphabet:
- total `psv` pops `≤ |T|`;
- total `nsv` pops `≤ numRuns (bwtR T) ≤ |T|`;
- total elementary operations `≤ 3 * |T| + |Σ| ≤ 4 * |T|`;
- peak `nsv` stack size `≤ numRuns (bwtR T)` (`O(\overline{r})`, matching Section 5);
- peak `psv` stack size `≤ |T|` (`O(n)`, matching Section 5);
- total working memory `≤ 4 * |T|`. -/
theorem lcRun_time_and_space_bounds {α : Type*} [LinearOrder α] [Fintype α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) (heff : ∀ c : α, c ∈ T) :
    (lcRun T).psvPops ≤ T.length ∧
      (lcRun T).nsvPops ≤ numRuns (bwtR T) ∧
      (lcRun T).peakNsvSize ≤ numRuns (bwtR T) ∧
      (lcRun T).peakPsvSize ≤ T.length ∧
      (lcRun T).totalOps ≤ 4 * T.length ∧
      (lcRun T).workingSpace ≤ 4 * T.length := by
  have hB_pos : 0 < (bwtR T).length := by rw [length_bwtR]; omega
  have hL_len : (lcpR T).length = (bwtR T).length := by simp
  have hL0 : ∀ h : 0 < (lcpR T).length, (lcpR T)[0]'h = 0 := fun h =>
    getElem_lcpArray_zero (revText T) (saR T) h
  have hpsv_spec := computeBoxLeftArray_spec (lcpR T)
  have hnsv_spec := computeNSVArray_spec (lcpR T)
  have hinv := lcScanLoop_inv (sa := saR T) hB_pos hL_len hL0
    (fun j hj => hnsv_spec.2.1 j (hL_len.symm ▸ hj))
    (fun j hj => hpsv_spec.2.1 j (hL_len.symm ▸ hj))
    (k := (bwtR T).length) hB_pos le_rfl
  have hnum_runs_eq : 1 + numRunBreaksBefore (bwtR T) (bwtR T).length = numRuns (bwtR T) := by
    rw [numRunBreaksBefore_length, numRuns_of_ne_nil (List.ne_nil_of_length_pos hB_pos)]
    omega
  have hruns_le : numRuns (bwtR T) ≤ T.length := by
    simpa only [length_bwtR] using numRuns_le_length (bwtR T)
  have hcard_le : Fintype.card α ≤ T.length := by
    have hsub : (Finset.univ : Finset α) ⊆ T.toFinset := fun c _ => List.mem_toFinset.mpr (heff c)
    exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le T)
  have hout_card : (lcRun T).output.card ≤ T.length := by
    have hsub : (lcRun T).output ⊆ Finset.Icc 1 T.length := fun x hx => by
      rw [lcRun_output_eq] at hx
      exact Finset.mem_Icc.mpr ((lcAlgorithm_isSmallestSuffixientSet hT hlen heff).1.1 x hx)
    have := Finset.card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using this
  have hlen_B : (bwtR T).length = T.length := length_bwtR T
  have hpsv_pops : (lcRun T).psvPops ≤ T.length := by
    have h1 := hinv.psv_pops_eq
    change (lcScanLoop (bwtR T) (lcpR T) (saR T) (bwtR T).length).psvPops ≤ T.length
    omega
  have hnsv_pops : (lcRun T).nsvPops ≤ numRuns (bwtR T) := by
    have h1 := hinv.nsv_pops_eq
    rw [hnum_runs_eq] at h1
    change (lcScanLoop (bwtR T) (lcpR T) (saR T) (bwtR T).length).nsvPops ≤ numRuns (bwtR T)
    omega
  have hpeak_nsv : (lcRun T).peakNsvSize ≤ numRuns (bwtR T) := by
    have h1 := hinv.peak_nsv_le
    rw [hnum_runs_eq] at h1
    exact h1
  have hpeak_psv : (lcRun T).peakPsvSize ≤ T.length :=
    le_trans hinv.peak_psv_le (le_of_eq hlen_B)
  have hscan : (lcRun T).scanSteps = T.length := hlen_B
  have hfin : (lcRun T).finalSteps = Fintype.card α := rfl
  have htab : (lcRun T).tableEntries = Fintype.card α := rfl
  refine ⟨hpsv_pops, hnsv_pops, hpeak_nsv, hpeak_psv, ?_, ?_⟩
  · simp only [LCTrace.totalOps]; omega
  · simp only [LCTrace.workingSpace]; omega

/-- Counterexample showing literal Algorithm 2 (`alg:lc-algo`) likewise requires an effective
alphabet (`∀ c : α, c ∈ T`) and `|T| ≥ 2`. -/
theorem lcAlgorithm_counterexamples :
    (SentinelTerminated ([1, 1, 0] : List (Fin 3)) ∧
      2 ≤ ([1, 1, 0] : List (Fin 3)).length ∧
      0 ∈ lcAlgorithm ([1, 1, 0] : List (Fin 3)) ∧
      ¬IsSuffixientSet ([1, 1, 0] : List (Fin 3)) (lcAlgorithm ([1, 1, 0] : List (Fin 3)))) ∧
    (SentinelTerminated ([0] : List (Fin 1)) ∧
      (∀ c : Fin 1, c ∈ ([0] : List (Fin 1))) ∧
      lcAlgorithm ([0] : List (Fin 1)) = {0} ∧
      ¬IsSuffixientSet ([0] : List (Fin 1)) (lcAlgorithm ([0] : List (Fin 1)))) := by
  constructor
  · simpa only [lcAlgorithm_eq_plcAlgorithm] using plcAlgorithm_counterexample_unused_symbol
  · simpa only [lcAlgorithm_eq_plcAlgorithm] using plcAlgorithm_counterexample_singleton

end Papers.arxiv_2606_31034
