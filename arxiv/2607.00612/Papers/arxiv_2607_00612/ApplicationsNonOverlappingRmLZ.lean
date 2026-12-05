module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Haruki Umezaki, Takuya
   Mieno, Yuto Nakashima, Shunsuke Inenaga, "Online computation of maximal closed substrings",
   arXiv:2607.00612, https://arxiv.org/abs/2607.00612. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00612.ApplicationsRmLZ

import Mathlib.Data.List.Infix

/-!
# Online Non-Overlapping Rightmost LZ77 Factorization (Section 5.3 & Appendix A.3)

This module formalizes Section 5.3 and Appendix A.3 of Shibata, Umezaki, Mieno, Nakashima,
and Inenaga, *Online computation of maximal closed substrings* (`arXiv:2607.00612`):

* **Theorem 4 (`thm:online_nonoverlapping_rmlz`, `main.tex:560-572`, Appendix A.3
  `main.tex:663-717`)**: online computation of the non-overlapping rightmost LZ77 factorization
  of any string `T : List α` in `O(n log n)` total time and `O(n)` working space using `LCST`
  with the superimposed DAWG transitions (`OnlineSTree.trans`) and upward solid-path traversal
  (`findLastPosUpward`).

## Main definitions

* `Papers.arxiv_2607_00612.IsNonOverlappingRmLZPhrase`, `IsNonOverlappingRmLZ`: exact
  specification of the non-overlapping rightmost LZ77 factorization (`main.tex:561-564`).
* `Papers.arxiv_2607_00612.findLastPosUpward`: upward solid-path traversal in `LCST` returning
  `lastPos` in `O(|w|)` time (`main.tex:693-698`).
* `Papers.arxiv_2607_00612.OnlineNonOverlappingRmLZState`,
  `OnlineNonOverlappingRmLZState.step`, `OnlineNonOverlappingRmLZState.factorizeOnline`:
  executable `TimeM`-instrumented online non-overlapping rightmost LZ77 algorithm.

## Main results

* `Papers.arxiv_2607_00612.online_nonoverlapping_rmlz_complexity`: Theorem 4
  (`thm:online_nonoverlapping_rmlz`).

## References

* Hiroki Shibata, Haruki Umezaki, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga,
  *Online computation of maximal closed substrings*, `arXiv:2607.00612`, 2026.
* Anselm Blumer, Janet Blumer, David Haussler, Andrzej Ehrenfeucht, M. T. Chen, Joel Seiferas,
  *The smallest automaton recognizing the subwords of a text*, TCS 40, pp. 31–55, 1985.
-/

public section

namespace Papers.arxiv_2607_00612

open Cslib.Algorithms.Lean

section NonOverlappingSpec

variable {α : Type*}

/-- Exact validity of a single non-overlapping rightmost LZ77 phrase `ph = (p, l, ref)` in text
`T` (`main.tex:561-564`): comparison string is `T[r..p-1]` (so `r + l ≤ p`), `l` is maximal,
and `ref` is the rightmost valid reference position. -/
@[expose] def IsNonOverlappingRmLZPhrase (T : List α) (ph : RmLZPhrase) : Prop :=
  0 < ph.len ∧ ph.startPos + ph.len ≤ T.length ∧
  match ph.ref with
  | none => ph.len = 1 ∧ ∀ r < ph.startPos, T[r]? ≠ T[ph.startPos]?
  | some r =>
    r + ph.len ≤ ph.startPos ∧
    slice T r (r + ph.len - 1) = slice T ph.startPos (ph.startPos + ph.len - 1) ∧
    (ph.startPos + ph.len = T.length ∨
      ∀ r', r' + (ph.len + 1) ≤ ph.startPos →
        slice T r' (r' + ph.len) ≠ slice T ph.startPos (ph.startPos + ph.len)) ∧
    ∀ r', r' + ph.len ≤ ph.startPos →
      slice T r' (r' + ph.len - 1) = slice T ph.startPos (ph.startPos + ph.len - 1) → r' ≤ r

/-- Exact non-overlapping rightmost LZ77 factorization specification (`main.tex:561-564`). -/
@[expose] def IsNonOverlappingRmLZ (T : List α) (phrases : List RmLZPhrase) : Prop :=
  IsPhrasePartition T.length phrases ∧ ∀ ph ∈ phrases, IsNonOverlappingRmLZPhrase T ph

/-- Helper: non-overlapping occurrences `r + l ≤ p` of `w = slice T p (p + l - 1)` in `T.take p`
correspond 1-to-1 with `lastPos (T.take p) w`. -/
private theorem nonOverlapping_lastPos_iff [DecidableEq α] {T : List α} {p l : ℕ}
    (hl : 0 < l) (hpl : p + l ≤ T.length) :
    let w := slice T p (p + l - 1)
    let prev := T.take p
    (lastPos prev w = none ↔
      ∀ r, r + l ≤ p → slice T r (r + l - 1) ≠ w) ∧
    (∀ j, lastPos prev w = some j ↔
      l ≤ j + 1 ∧ j < p ∧
      slice T (j + 1 - l) j = w ∧
      ∀ r', r' + l ≤ p → slice T r' (r' + l - 1) = w → r' ≤ j + 1 - l) := by
  have hprev_len : (T.take p).length = p := List.length_take_of_le (by omega)
  have hwlen : (slice T p (p + l - 1)).length = l := by
    rw [length_slice (by omega) (by omega)]; omega
  have hsl_prev : ∀ a b, b < p → slice (T.take p) a b = slice T a b := by
    intro a b hb
    by_cases hab : a ≤ b
    · simp only [slice_eq_take_drop, List.drop_take, List.take_take]
      congr 1; omega
    · rw [slice_of_gt (by omega), slice_of_gt (by omega)]
  have hsome_iff : ∀ j, lastPos (T.take p) (slice T p (p + l - 1)) = some j ↔
      l ≤ j + 1 ∧ j < p ∧
      slice T (j + 1 - l) j = slice T p (p + l - 1) ∧
      ∀ r', r' + l ≤ p → slice T r' (r' + l - 1) = slice T p (p + l - 1) → r' ≤ j + 1 - l := by
    intro j
    rw [lastPos_eq_some_iff_slice, hprev_len, hwlen]
    constructor
    · rintro ⟨hj, hlj, hsl, hmax⟩
      rw [hsl_prev _ _ hj] at hsl
      refine ⟨hlj, hj, hsl, fun r' hr' heq => ?_⟩
      have hj' : r' + l - 1 < p := by omega
      have h1 := hmax (r' + l - 1) hj' (by omega)
        (by rw [hsl_prev _ _ hj', show r' + l - 1 + 1 - l = r' by omega]; exact heq)
      omega
    · rintro ⟨hlj, hj, hsl, hmax⟩
      refine ⟨hj, hlj, by rw [hsl_prev _ _ hj]; exact hsl, fun j' hj' hlj' hsl' => ?_⟩
      rw [hsl_prev _ _ hj'] at hsl'
      have h1 := hmax (j' + 1 - l) (by omega)
        (by rw [show j' + 1 - l + l - 1 = j' by omega]; exact hsl')
      omega
  refine ⟨?_, hsome_iff⟩
  constructor
  · intro hnone r hr heq
    have hmem : r + l - 1 ∈ occEndPositions (T.take p) (slice T p (p + l - 1)) := by
      rw [mem_occEndPositions_iff, hprev_len]
      refine ⟨by omega, (isSuffix_prefixOf_iff (by rw [hprev_len]; omega)).mpr ⟨by omega, ?_⟩⟩
      rw [hwlen, hsl_prev _ _ (by omega), show r + l - 1 + 1 - l = r by omega]
      exact heq
    rw [lastPos_eq_none_iff.mp hnone] at hmem
    simp at hmem
  · intro hall
    cases hlp : lastPos (T.take p) (slice T p (p + l - 1)) with
    | none => rfl
    | some j =>
      obtain ⟨hlj, hj, hsl, _⟩ := (hsome_iff j).mp hlp
      exact absurd (by rwa [show j + 1 - l + l - 1 = j by omega]) (hall (j + 1 - l) (by omega))

end NonOverlappingSpec

section OnlineNonOverlappingRmLZ

variable {α : Type*} [LinearOrder α]

/-- Upward traversal in `STree(⊥ :: T[0..p_k-1])` from DAWG state `q'` (lower endpoint of `f_k^R`)
to the first dashed edge (returning its `O(1)` dashed-edge label `j`) or root `0` (returning
`|text| - 1`), formalizing `main.tex:693-698`. -/
@[expose] def findLastPosUpward (lcst : LCSTState (WithBot α)) : ℕ → ℕ → TimeM ℕ ℕ
  | 0, _ => pure (lcst.st.text.size - 1)
  | fuel + 1, v => do
    TimeM.tick 1
    match lcst.lct.dashedLabel.getD v none with
    | some j => pure j
    | none =>
      match (OnlineSTree.getNode lcst.st.nodes v).parent with
      | none => pure (lcst.st.text.size - 1)
      | some u => findLastPosUpward lcst fuel u

/-- Correctness and `O(len(v) + 1)` time bound of `findLastPosUpward` starting from any node `v`
with `(getNode nodes v).len < fuel`. -/
private theorem findLastPosUpward_spec_len {lcst : LCSTState (WithBot α)} {W : List (WithBot α)}
    (hInv : LCSTInv lcst W) (hS : HasLeadingSentinel W) :
    ∀ (fuel v : ℕ), v < lcst.st.nodes.size →
      (OnlineSTree.getNode lcst.st.nodes v).len < fuel →
      let res := findLastPosUpward lcst fuel v
      nodeLastPos W (OnlineSTree.nodeStr lcst.st v) = some res.ret ∧
      res.time ≤ (OnlineSTree.getNode lcst.st.nodes v).len + 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro v hv hlt
    unfold findLastPosUpward
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    cases hpar : (OnlineSTree.getNode lcst.st.nodes v).parent with
    | none =>
      have hv0 : v = 0 := (hInv.st_inv.parent_wf v hv).1.mpr hpar
      subst hv0
      have hdl0 : lcst.lct.dashedLabel.getD 0 none = none := by
        have hLCT : LCTInv (streeLCSTCfg lcst.st W) lcst.lct := by
          rw [← lcstCfg_of_ne_nil hS.ne_nil]; exact hInv.lct_inv
        have hspec0 := hLCT.dashed_spec 0 (by rw [streeLCSTCfg_N]; exact hInv.st_inv.root_pos)
        simp only [streeLCSTCfg_parent, hInv.st_inv.root_parent, or_true, ↓reduceIte] at hspec0
        exact hspec0
      rw [hdl0]
      simp only [TimeM.ret_pure, TimeM.time_pure]
      have hroot_str : OnlineSTree.nodeStr lcst.st 0 = [] :=
        List.eq_nil_of_length_eq_zero (by
          rw [OnlineSTree.length_nodeStr, hInv.st_inv.length_longestWord hInv.st_inv.root_pos,
            hInv.st_inv.root_len])
      have htxt : lcst.st.text.size = W.length := by rw [← hInv.st_inv.text_eq]; rfl
      refine ⟨?_, by omega⟩
      rw [hroot_str, nodeLastPos_nil hS.length_pos, htxt]
    | some u =>
      have hu_lt := ((hInv.st_inv.parent_wf v hv).2 u hpar).1
      have hu_len := ((hInv.st_inv.parent_wf v hv).2 u hpar).2
      have hdl := hInv.dashedLabel_spec hS hv hpar
      cases hget : lcst.lct.dashedLabel.getD v none with
      | some j =>
        simp only [TimeM.ret_pure, TimeM.time_pure]
        exact ⟨((hdl.1 j).mp hget).2, by omega⟩
      | none =>
        have hsol : lcstIsSolid W (W.length - 1)
            (OnlineSTree.nodeStr lcst.st u) (OnlineSTree.nodeStr lcst.st v) := hdl.2.mp hget
        have hpreW : prefixOf W (W.length - 1) = W := by
          simp only [prefixOf]
          rw [show W.length - 1 + 1 = W.length by have := hS.length_pos; omega, List.take_length]
        have hedge : IsSTreeEdge (prefixOf W (W.length - 1))
            (OnlineSTree.nodeStr lcst.st u) (OnlineSTree.nodeStr lcst.st v) := by
          rw [hpreW]; exact (hInv.st_inv.parent_iff_isSTreeEdge hS hu_lt hv).mp hpar
        have heq := (lcst_edge_lastpos hS (i := W.length - 1)
          (by have := hS.length_pos; omega) hedge).mp hsol
        rw [hpreW] at heq
        have hrec := ih u hu_lt (by omega)
        dsimp only
        exact ⟨heq.symm.trans hrec.1, by omega⟩

/-- Sharp `O(|w|)` upward traversal lemma (`main.tex:693-698, 714`): for any nonempty substring `w`
whose DAWG state is `q`, `findLastPosUpward lcst (w.length + 1) q` returns exact `lastPos W w`
in at most `w.length + 1` steps (since `(parent q).len < w.length`). -/
private theorem findLastPosUpward_of_dawgWalk {lcst : LCSTState (WithBot α)}
    {W w : List (WithBot α)} (hInv : LCSTInv lcst W) (hS : HasLeadingSentinel W)
    (hw : w ≠ []) {q : ℕ} (hq_walk : OnlineSTree.dawgWalk lcst.st.nodes 0 w = some q) :
    let res := findLastPosUpward lcst (w.length + 1) q
    lastPos W w = some res.ret ∧ res.time ≤ w.length + 1 := by
  have hq_lt : q < lcst.st.nodes.size := by
    have haux : ∀ s u, u < lcst.st.nodes.size →
        OnlineSTree.dawgWalk lcst.st.nodes u s = some q → q < lcst.st.nodes.size := by
      intro s
      induction s with
      | nil =>
        intro u hu heq
        simp only [OnlineSTree.dawgWalk_nil, Option.some.injEq] at heq
        exact heq ▸ hu
      | cons a as ih =>
        intro u hu heq
        simp only [OnlineSTree.dawgWalk_cons] at heq
        cases hl : AVLMap.lookup a (OnlineSTree.getNode lcst.st.nodes u).trans with
        | none => simp [hl] at heq
        | some u' => simp only [hl] at heq; exact ih u' (hInv.st_inv.trans_lt u hu a u' hl) heq
    exact haux w 0 hInv.st_inv.root_pos hq_walk
  have hsc := (hInv.st_inv.state_class q hq_lt w).mp hq_walk
  have hlp_eq : lastPos W w = nodeLastPos W (OnlineSTree.nodeStr lcst.st q) := by
    have hlmax := hInv.st_inv.longest_mem q hq_lt
    have hw_ep : (endPos W w).Nonempty := (hInv.st_inv.lang w).mp (by simp [hq_walk])
    have hep : endPos W w = endPos W (OnlineSTree.longestWord lcst.st q) :=
      (hInv.st_inv.endPos_iff w _ hw_ep hlmax.2.nonempty).mp (hq_walk.trans hlmax.1.symm)
    have hlw_ne : OnlineSTree.longestWord lcst.st q ≠ [] := by
      intro hnil; have h1 := hsc.1.length_le; rw [hnil, List.length_nil] at h1
      exact hw (List.eq_nil_of_length_eq_zero (by omega))
    have hocc_eq : occEndPositions W w = occEndPositions W (OnlineSTree.longestWord lcst.st q) := by
      ext j
      simp only [mem_occEndPositions_iff]
      have h1 : j < W.length ∧ w <:+ prefixOf W j ↔ j + 1 ∈ endPos W w := by
        rw [mem_endPos_iff]; simp only [prefixOf]
        constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, hb⟩
      have h2 : j < W.length ∧ OnlineSTree.longestWord lcst.st q <:+ prefixOf W j ↔
          j + 1 ∈ endPos W (OnlineSTree.longestWord lcst.st q) := by
        rw [mem_endPos_iff]; simp only [prefixOf]
        constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by omega, hb⟩
      rw [h1, h2, hep]
    rw [nodeLastPos_eq_lastPos_reverse, OnlineSTree.reverse_nodeStr]
    cases h : lastPos W w with
    | none =>
      symm; rw [lastPos_eq_none_iff, ← hocc_eq]; exact lastPos_eq_none_iff.mp h
    | some j =>
      symm
      have hj := lastPos_eq_some_iff.mp h
      rw [lastPos_eq_some_iff]
      have hmem : j ∈ occEndPositions W (OnlineSTree.longestWord lcst.st q) :=
        hocc_eq ▸ mem_occEndPositions_iff.mpr ⟨hj.1, hj.2.1⟩
      obtain ⟨hj_lt, hsuf⟩ := mem_occEndPositions_iff.mp hmem
      refine ⟨hj_lt, hsuf, fun j' hj' hsuf' => ?_⟩
      have hm' : j' ∈ occEndPositions W w :=
        hocc_eq.symm ▸ mem_occEndPositions_iff.mpr ⟨hj', hsuf'⟩
      exact hj.2.2 j' hj' (mem_occEndPositions_iff.mp hm').2
  rw [hlp_eq]
  unfold findLastPosUpward
  simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
  cases hpar : (OnlineSTree.getNode lcst.st.nodes q).parent with
  | none =>
    rw [hpar] at hsc; exact absurd hsc.2 hw
  | some u =>
    rw [hpar] at hsc
    have hu_lt := ((hInv.st_inv.parent_wf q hq_lt).2 u hpar).1
    have hu_len_lt : (OnlineSTree.getNode lcst.st.nodes u).len < w.length := hsc.2
    have hdl := hInv.dashedLabel_spec hS hq_lt hpar
    cases hget : lcst.lct.dashedLabel.getD q none with
    | some j =>
      simp only [TimeM.ret_pure, TimeM.time_pure]
      exact ⟨((hdl.1 j).mp hget).2, by omega⟩
    | none =>
      have hsol : lcstIsSolid W (W.length - 1)
          (OnlineSTree.nodeStr lcst.st u) (OnlineSTree.nodeStr lcst.st q) := hdl.2.mp hget
      have hpreW : prefixOf W (W.length - 1) = W := by
        simp only [prefixOf]
        rw [show W.length - 1 + 1 = W.length by have := hS.length_pos; omega, List.take_length]
      have hedge : IsSTreeEdge (prefixOf W (W.length - 1))
          (OnlineSTree.nodeStr lcst.st u) (OnlineSTree.nodeStr lcst.st q) := by
        rw [hpreW]; exact (hInv.st_inv.parent_iff_isSTreeEdge hS hu_lt hq_lt).mp hpar
      have heq := (lcst_edge_lastpos hS (i := W.length - 1)
        (by have := hS.length_pos; omega) hedge).mp hsol
      rw [hpreW] at heq
      have hrec := findLastPosUpward_spec_len hInv hS w.length u hu_lt hu_len_lt
      dsimp only
      exact ⟨heq.symm.trans hrec.1, by omega⟩

/-- Executable online non-overlapping rightmost LZ77 state (`thm:online_nonoverlapping_rmlz`,
`main.tex:668-717`), combining `LCST(⊥ :: T[0..p_k-1])` with its superimposed DAWG transitions. -/
structure OnlineNonOverlappingRmLZState (α : Type*) where
  /-- `LCST(⊥ :: T[0..p_k-1])` with superimposed DAWG (`OnlineSTree.trans`). -/
  lcst : LCSTState (WithBot α)
  /-- Finalized phrases `f_1, ..., f_{k-1}` covering `T[0..p_k-1]`. -/
  phrases : Array RmLZPhrase
  /-- Starting position `p_k` of the current open phrase `f_k`. -/
  curStart : ℕ
  /-- Characters of the current open phrase `f_k`, buffered in reverse order for `O(1)` push. -/
  curRev : List α
  /-- Current DAWG state `q` of `f_k` in `lcst.st`, or `none` if `f_k` does not occur in
  `T[0..p_k-1]` (or `curRev = []`). -/
  curState : Option ℕ

namespace OnlineNonOverlappingRmLZState

/-- Initial empty-text state. -/
@[expose] def init : OnlineNonOverlappingRmLZState α :=
  { lcst := (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1
    phrases := #[]
    curStart := 0
    curRev := []
    curState := none }

/-- Working space of `OnlineNonOverlappingRmLZState`. -/
@[expose] def spaceSize (s : OnlineNonOverlappingRmLZState α) : ℕ :=
  s.lcst.spaceSize + s.phrases.size + s.curRev.length

/-- Single online append step (`main.tex:683-704`): follows the superimposed DAWG transition from
`curState` by `c`, or else finalizes `f_k` via `findLastPosUpward`, feeds `f_k` into `LCST`
(updating both `LCST` and DAWG transitions), and starts `f_{k+1} = [c]`. -/
@[expose] def step (s : OnlineNonOverlappingRmLZState α) (c : α) :
    TimeM ℕ (OnlineNonOverlappingRmLZState α) :=
  if s.curRev.isEmpty then do
    TimeM.tick 1
    pure { s with curRev := [c], curState := none }
  else
    match s.curState with
    | some q => do
      let qnd := OnlineSTree.getNode s.lcst.st.nodes q
      TimeM.tick (AVLMap.lookupCost (WithBot.some c) qnd.trans + 1)
      match AVLMap.lookup (WithBot.some c) qnd.trans with
      | some q' =>
        pure { s with curRev := c :: s.curRev, curState := some q' }
      | none =>
        let upRes := findLastPosUpward s.lcst (s.curRev.length + 1) q
        TimeM.tick (upRes.time + s.curRev.length)
        let ref := some (upRes.ret - s.curRev.length)
        let ph : RmLZPhrase := ⟨s.curStart, s.curRev.length, ref⟩
        let lcst' ← LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)
        let nd0 := OnlineSTree.getNode lcst'.st.nodes 0
        TimeM.tick (AVLMap.lookupCost (WithBot.some c) nd0.trans + 1)
        let q1 := AVLMap.lookup (WithBot.some c) nd0.trans
        pure
          { lcst := lcst'
            phrases := s.phrases.push ph
            curStart := s.curStart + s.curRev.length
            curRev := [c]
            curState := q1 }
    | none => do
      TimeM.tick (s.curRev.length + 1)
      let ph : RmLZPhrase := ⟨s.curStart, s.curRev.length, none⟩
      let lcst' ← LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)
      let nd0 := OnlineSTree.getNode lcst'.st.nodes 0
      TimeM.tick (AVLMap.lookupCost (WithBot.some c) nd0.trans + 1)
      let q1 := AVLMap.lookup (WithBot.some c) nd0.trans
      pure
        { lcst := lcst'
          phrases := s.phrases.push ph
          curStart := s.curStart + s.curRev.length
          curRev := [c]
          curState := q1 }

/-- Stream characters of `S` online from state `s`. -/
@[expose] def buildFrom (s : OnlineNonOverlappingRmLZState α) :
    List α → TimeM ℕ (OnlineNonOverlappingRmLZState α)
  | [] => pure s
  | c :: cs => do
    let s' ← step s c
    buildFrom s' cs

/-- Finalize the last open phrase `f_k` at end of input (`main.tex:705`), returning the complete
non-overlapping rightmost LZ77 factorization. -/
@[expose] def finish (s : OnlineNonOverlappingRmLZState α) : TimeM ℕ (List RmLZPhrase) :=
  if s.curRev.isEmpty then
    pure s.phrases.toList
  else
    match s.curState with
    | none => do
      TimeM.tick 1
      pure (s.phrases.toList ++ [⟨s.curStart, s.curRev.length, none⟩])
    | some q => do
      let upRes := findLastPosUpward s.lcst (s.curRev.length + 1) q
      TimeM.tick upRes.time
      pure (s.phrases.toList ++ [⟨s.curStart, s.curRev.length, some (upRes.ret - s.curRev.length)⟩])

/-- Run the complete online non-overlapping rightmost LZ77 algorithm on `T : List α`. -/
@[expose] def factorizeOnline (T : List α) : TimeM ℕ (List RmLZPhrase) := do
  let bRes := buildFrom init T
  TimeM.tick bRes.time
  finish bRes.ret

/-- Structural and semantic invariant of `OnlineNonOverlappingRmLZState` after reading `T`. -/
structure Inv (s : OnlineNonOverlappingRmLZState α) (T : List α) : Prop where
  start_add_len : s.curStart + s.curRev.length = T.length
  curRev_eq : s.curRev.reverse = T.drop s.curStart
  lcst_inv : LCSTInv s.lcst (withSentinel (T.take s.curStart))
  settled_part : IsPhrasePartition s.curStart s.phrases.toList
  settled_valid : ∀ ph ∈ s.phrases.toList, IsNonOverlappingRmLZPhrase T ph
  empty_iff : s.curRev = [] ↔ T = []
  state_eq : s.curRev ≠ [] →
    s.curState = OnlineSTree.dawgWalk s.lcst.st.nodes 0 (s.curRev.reverse.map WithBot.some)
  none_len : s.curRev ≠ [] → s.curState = none → s.curRev.length = 1

theorem inv_init : Inv (init : OnlineNonOverlappingRmLZState α) [] where
  start_add_len := rfl
  curRev_eq := rfl
  lcst_inv := by
    have h0 := (lcstInv_empty (α := WithBot α)).1
    have h1 := lcst_step_spec_base h0 (⊥ : WithBot α)
    simpa [init, withSentinel_nil] using h1.1
  settled_part := isPhrasePartition_nil
  settled_valid := fun _ h => by simp [init] at h
  empty_iff := by simp [init]
  state_eq := fun h => absurd rfl h
  none_len := fun h => absurd rfl h

theorem Inv.spaceSize_le {s : OnlineNonOverlappingRmLZState α} {T : List α} (h : Inv s T) :
    s.spaceSize ≤ 15 * T.length + 17 := by
  have hlcst := LCSTInv.spaceSize_le h.lcst_inv
  have htake_len : (T.take s.curStart).length = s.curStart :=
    List.length_take_of_le (by have := h.start_add_len; omega)
  rw [withSentinel_length, htake_len] at hlcst
  have hph_le : s.phrases.size ≤ s.curStart := by
    have hsum := h.settled_part.2.2
    have hpos := h.settled_part.1
    have haux : ∀ (l : List RmLZPhrase), (∀ x ∈ l, 0 < x.len) →
        l.length ≤ (l.map RmLZPhrase.len).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro hxp
        have hx := hxp x (by simp)
        have hxs := ih (fun y hy => hxp y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have h1 := haux s.phrases.toList hpos
    simp only [Array.length_toList] at h1
    omega
  have := h.start_add_len
  unfold spaceSize; omega

omit [LinearOrder α] in
/-- Helper: settled non-overlapping phrases (`startPos + len < T.length`) remain valid
`IsNonOverlappingRmLZPhrase` after appending `c`. -/
private theorem isNonOverlappingRmLZPhrase_append_of_lt {T : List α} {c : α} {ph : RmLZPhrase}
    (hph : IsNonOverlappingRmLZPhrase T ph) (hlt : ph.startPos + ph.len < T.length) :
    IsNonOverlappingRmLZPhrase (T ++ [c]) ph := by
  obtain ⟨hpos, hle, hmatch⟩ := hph
  refine ⟨hpos, by simp; omega, ?_⟩
  cases href : ph.ref with
  | none =>
    rw [href] at hmatch
    obtain ⟨hl1, hfresh⟩ := hmatch
    refine ⟨hl1, fun r hr => ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hfresh r hr
  | some r =>
    rw [href] at hmatch
    obtain ⟨hrp, heq, hmax, hright⟩ := hmatch
    refine ⟨hrp, ?_, ?_, ?_⟩
    · rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)]
      exact heq
    · right
      rcases hmax with hend | hno
      · omega
      · intro r' hr'
        rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)]
        exact hno r' hr'
    · intro r' hr' heq'
      rw [slice_append_singleton_of_lt (by omega), slice_append_singleton_of_lt (by omega)] at heq'
      exact hright r' hr' heq'

/-- Helper: under `OnlineSTree.Inv st (withSentinel P)`, `dawgWalk st.nodes 0 (w.map some)` is
`some` iff `w <:+: P` (for `w ≠ []`). -/
private theorem dawgWalk_withSentinel_isSome_iff {st : OnlineSTree (WithBot α)} {P w : List α}
    (hST : st.Inv (withSentinel P)) (hw : w ≠ []) :
    (OnlineSTree.dawgWalk st.nodes 0 (w.map WithBot.some)).isSome ↔ (lastPos P w).isSome := by
  rw [hST.lang, endPos_nonempty_iff_isInfix]
  rw [← lastPos_isSome_iff_isInfix (by rw [withSentinel_length]; omega),
    lastPos_withSentinel_map hw]
  cases lastPos P w <;> simp

/-- Helper: `AVLMap.lookupCost` on any `trans` table of `OnlineSTree` over `withSentinel P` is
bounded by `2 * Nat.log 2 (B + 2) + 1` when `P.length + 1 ≤ B`. -/
private theorem trans_lookupCost_le {st : OnlineSTree (WithBot α)} {P : List α}
    (hST : st.Inv (withSentinel P)) {v : ℕ} (hv : v < st.nodes.size) (a : WithBot α)
    {B : ℕ} (hB : P.length + 1 ≤ B) :
    AVLMap.lookupCost a (OnlineSTree.getNode st.nodes v).trans ≤ 2 * Nat.log 2 (B + 2) + 1 := by
  have hval := (hST.valid_maps v hv).1
  have h1 := AVLMap.lookupCost_le hval a
  have hsub : (OnlineSTree.getNode st.nodes v).trans.keys ⊆ (withSentinel P).toFinset := by
    intro x hx; exact List.mem_toFinset.mpr (hST.trans_keys_mem v hv x hx)
  have hsz := (AVLMap.size_le_card_of_keys_subset hval hsub).trans (List.toFinset_card_le _)
  rw [withSentinel_length] at hsz
  have hlog := Nat.log_mono_right (b := 2) (by omega :
    (OnlineSTree.getNode st.nodes v).trans.size + 1 ≤ B + 2)
  omega

/-- Helper: `dawgWalk` output state is always `< nodes.size`. -/
private theorem dawgWalk_lt {st : OnlineSTree (WithBot α)} {W : List (WithBot α)} (hST : st.Inv W)
    {w : List (WithBot α)} {q : ℕ} (hq : OnlineSTree.dawgWalk st.nodes 0 w = some q) :
    q < st.nodes.size := by
  have haux : ∀ s u, u < st.nodes.size →
      OnlineSTree.dawgWalk st.nodes u s = some q → q < st.nodes.size := by
    intro s
    induction s with
    | nil =>
      intro u hu heq
      simp only [OnlineSTree.dawgWalk_nil, Option.some.injEq] at heq
      exact heq ▸ hu
    | cons a as ih =>
      intro u hu heq
      simp only [OnlineSTree.dawgWalk_cons] at heq
      cases hl : AVLMap.lookup a (OnlineSTree.getNode st.nodes u).trans with
      | none => simp [hl] at heq
      | some u' => simp only [hl] at heq; exact ih u' (hST.trans_lt u hu a u' hl) heq
  exact haux w 0 hST.root_pos hq

/-- Single-step preservation and amortized `O(log B)` time bound of
`OnlineNonOverlappingRmLZState.step`. -/
theorem step_spec {s : OnlineNonOverlappingRmLZState α} {T : List α} (h : Inv s T) (c : α)
    {B : ℕ} (hB : T.length + 2 ≤ B) :
    let res := step s c
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ [c]) ∧
    s'.spaceSize ≤ 15 * (T.length + 1) + 17 ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel ((T ++ [c]).take s'.curStart)) +
      (s'.curRev.length : ℝ) * (78 * Nat.log 2 (B + 2) + 177 : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel (T.take s.curStart)) +
      (s.curRev.length : ℝ) * (78 * Nat.log 2 (B + 2) + 177 : ℝ) +
      (82 * Nat.log 2 (B + 2) + 182 : ℝ) := by
  have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (B + 2) : ℝ) := Nat.cast_nonneg _
  by_cases hcur_empty : s.curRev = []
  · have hTnil : T = [] := h.empty_iff.mp hcur_empty
    subst hTnil
    have hst0 : s.curStart = 0 := by have := h.start_add_len; simp [hcur_empty] at this; omega
    have hph_nil : s.phrases.toList = [] := by
      have hlen0 := h.settled_part.2.2
      rw [hst0] at hlen0
      cases hp : s.phrases.toList with
      | nil => rfl
      | cons ph ps =>
        have hpos := h.settled_part.1 ph (by rw [hp]; simp)
        rw [hp] at hlen0; simp at hlen0; omega
    have hret_eq : (step s c).ret = { s with curRev := [c], curState := none } := by
      unfold step
      simp [hcur_empty]
    have htime_eq : (step s c).time = 1 := by
      unfold step
      simp [hcur_empty]
    have hInv' : Inv { s with curRev := [c], curState := none } [c] := by
      refine
        { start_add_len := by simp [hst0]
          curRev_eq := by simp [hst0]
          lcst_inv := by simpa [hst0] using h.lcst_inv
          settled_part := h.settled_part
          settled_valid := fun ph hm => by rw [hph_nil] at hm; simp at hm
          empty_iff := by simp
          state_eq := fun _ => ?_
          none_len := fun _ _ => rfl }
      symm
      have hnone : (OnlineSTree.dawgWalk s.lcst.st.nodes 0 [WithBot.some c]).isSome = false := by
        have hiff := dawgWalk_withSentinel_isSome_iff (P := ([] : List α)) (w := [c])
          (by simpa [hst0] using h.lcst_inv.st_inv) (List.cons_ne_nil c [])
        have hlp_nil : lastPos ([] : List α) [c] = none := by
          rw [lastPos_eq_none_iff]; ext j; simp [mem_occEndPositions_iff]
        rw [hlp_nil] at hiff
        simpa using hiff
      cases hw : OnlineSTree.dawgWalk s.lcst.st.nodes 0 [WithBot.some c] with
      | none => simpa using hw
      | some _ => rw [hw] at hnone; simp at hnone
    dsimp only
    rw [hret_eq, htime_eq]
    refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
    simp only [hcur_empty, List.length_nil, List.length_singleton, Nat.cast_zero, Nat.cast_one,
      zero_mul, one_mul, List.nil_append, hst0, List.take_zero]
    linarith
  · have hTne : T ≠ [] := fun h0 => hcur_empty (h.empty_iff.mpr h0)
    have hcur_pos : 0 < s.curRev.length := List.length_pos_of_ne_nil hcur_empty
    have hcur_isEmpty : s.curRev.isEmpty = false := List.isEmpty_eq_false_iff.mpr hcur_empty
    have hstart_lt : s.curStart < T.length := by have := h.start_add_len; omega
    have htake_Tc : (T ++ [c]).take s.curStart = T.take s.curStart :=
      List.take_append_of_le_length (by omega)
    have hsettled_valid' : ∀ ph ∈ s.phrases.toList, IsNonOverlappingRmLZPhrase (T ++ [c]) ph := by
      intro ph hph
      have hlt : ph.startPos + ph.len < T.length := by
        have := h.settled_part.end_le hph; omega
      exact isNonOverlappingRmLZPhrase_append_of_lt (h.settled_valid ph hph) hlt
    have hfk_eq : s.curRev.reverse = slice T s.curStart (T.length - 1) := by
      rw [h.curRev_eq]; simp only [slice_eq_take_drop]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    have hfkc_eq : s.curRev.reverse ++ [c] = slice (T ++ [c]) s.curStart T.length := by
      rw [hfk_eq, ← slice_append_singleton_of_lt (c := c) (by omega : T.length - 1 < T.length)]
      have h1 := slice_extend_right (T := T ++ [c]) (l := s.curStart) (r := T.length - 1)
        (by omega) (by simp; omega)
      have hidx : T.length - 1 + 1 = T.length := by omega
      simp only [hidx] at h1
      simpa using h1.symm
    have hstate_eq := h.state_eq hcur_empty
    have hS_prev : HasLeadingSentinel (withSentinel (T.take s.curStart)) :=
      hasLeadingSentinel_cons_fresh (f := WithBot.some) (s := (⊥ : WithBot α))
        (fun _ => WithBot.coe_ne_bot) (T.take s.curStart)
    -- Helper lemma for the finalize-and-advance path shared by `none` and failed DAWG lookup.
    have hfinalize : ∀ (ph : RmLZPhrase) (hph_valid : IsNonOverlappingRmLZPhrase (T ++ [c]) ph)
        (hph_start : ph.startPos = s.curStart) (hph_len : ph.len = s.curRev.length),
        let lcstRes := LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)
        let lcst' := lcstRes.ret
        let q1 := AVLMap.lookup (WithBot.some c) (OnlineSTree.getNode lcst'.st.nodes 0).trans
        let s' : OnlineNonOverlappingRmLZState α :=
          { lcst := lcst', phrases := s.phrases.push ph,
            curStart := s.curStart + s.curRev.length, curRev := [c], curState := q1 }
        Inv s' (T ++ [c]) ∧
        (lcstRes.time : ℝ) +
          ((OnlineSTree.weinerPotential lcst'.st * (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) +
          lcstPotential lcst' (withSentinel ((T ++ [c]).take s'.curStart)) ≤
          ((OnlineSTree.weinerPotential s.lcst.st * (4 * Nat.log 2 (B + 2) + 5) : ℕ) : ℝ) +
          lcstPotential s.lcst (withSentinel (T.take s.curStart)) +
          (s.curRev.length : ℝ) * (78 * Nat.log 2 (B + 2) + 174 : ℝ) ∧
        AVLMap.lookupCost (WithBot.some c) (OnlineSTree.getNode lcst'.st.nodes 0).trans ≤
          2 * Nat.log 2 (B + 2) + 1 := by
      intro ph hph_valid hph_start hph_len
      have hws_concat : withSentinel (T.take s.curStart) ++ s.curRev.reverse.map WithBot.some =
          withSentinel T := by
        rw [← withSentinel_append, h.curRev_eq, List.take_append_drop]
      have hS_T : HasLeadingSentinel (withSentinel (T.take s.curStart) ++
          s.curRev.reverse.map WithBot.some) := by
        rw [hws_concat]; exact hasLeadingSentinel_cons_fresh (fun _ => WithBot.coe_ne_bot) T
      have hbf := LCSTState.buildFrom_spec h.lcst_inv hS_T (B := B)
        (by rw [hws_concat, withSentinel_length]; omega)
      rw [hws_concat] at hbf
      set lcstRes := LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)
      set lcst' := lcstRes.ret
      have htake_T' : (T ++ [c]).take (s.curStart + s.curRev.length) = T := by
        rw [h.start_add_len, List.take_left]
      have hdrop_c : (T ++ [c]).drop (s.curStart + s.curRev.length) = [c] := by
        rw [h.start_add_len, List.drop_left]
      have hInv_new : Inv
          { lcst := lcst', phrases := s.phrases.push ph,
            curStart := s.curStart + s.curRev.length, curRev := [c],
            curState := AVLMap.lookup (WithBot.some c)
              (OnlineSTree.getNode lcst'.st.nodes 0).trans }
          (T ++ [c]) := by
        refine
          { start_add_len := by simp [h.start_add_len]
            curRev_eq := by simp [hdrop_c]
            lcst_inv := by rw [htake_T']; exact hbf.1
            settled_part := by
              rw [Array.toList_push, ← hph_len]
              exact isPhrasePartition_append_singleton h.settled_part (by omega) hph_start
            settled_valid := fun x hx => by
              rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
              rcases hx with hs | rfl
              · exact hsettled_valid' x hs
              · exact hph_valid
            empty_iff := by simp
            state_eq := fun _ => by simp [OnlineSTree.dawgWalk_singleton]
            none_len := fun _ _ => rfl }
      have hcost0 := trans_lookupCost_le hbf.1.st_inv hbf.1.st_inv.root_pos (WithBot.some c)
        (B := B) (by omega)
      refine ⟨hInv_new, ?_, hcost0⟩
      have hbf_t := hbf.2.2
      simp only [List.length_map, List.length_reverse] at hbf_t
      rw [htake_T']
      exact hbf_t
    cases hq : s.curState with
    | none =>
      have hlen1 : s.curRev.length = 1 := h.none_len hcur_empty hq
      have hno_occ : lastPos (T.take s.curStart) s.curRev.reverse = none := by
        have hiff := dawgWalk_withSentinel_isSome_iff h.lcst_inv.st_inv
          (List.reverse_ne_nil_iff.mpr hcur_empty)
        rw [← hstate_eq, hq] at hiff
        cases hlp : lastPos (T.take s.curStart) s.curRev.reverse with
        | none => rfl
        | some _ => rw [hlp] at hiff; simp at hiff
      have hph_valid :
          IsNonOverlappingRmLZPhrase (T ++ [c]) ⟨s.curStart, s.curRev.length, none⟩ := by
        have hslen := h.start_add_len
        refine ⟨hcur_pos, by dsimp only; simp; omega, hlen1, fun r hr => ?_⟩
        dsimp only at hr ⊢
        have hrm := (nonOverlapping_lastPos_iff (T := T ++ [c]) (p := s.curStart) (l := 1)
          (by decide) (by simp; omega)).1
        have htake_eq : (T ++ [c]).take s.curStart = T.take s.curStart := htake_Tc
        have hsl_eq : slice (T ++ [c]) s.curStart s.curStart = s.curRev.reverse := by
          rw [hfk_eq, slice_append_singleton_of_lt (by omega)]
          congr 1; omega
        rw [htake_eq, Nat.add_sub_cancel, hsl_eq] at hrm
        have hno := hrm.mp hno_occ r (by omega)
        rw [Nat.add_sub_cancel, slice_singleton (by simp; omega),
          List.getElem_append_left (by omega)] at hno
        rw [← hsl_eq, slice_singleton (by simp; omega), List.getElem_append_left hstart_lt] at hno
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left hstart_lt,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hstart_lt]
        simpa using hno
      obtain ⟨hInv', hbf_t, hcost0⟩ :=
        hfinalize ⟨s.curStart, s.curRev.length, none⟩ hph_valid rfl rfl
      have hret_eq : (step s c).ret =
          { lcst := (LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)).ret
            phrases := s.phrases.push ⟨s.curStart, s.curRev.length, none⟩
            curStart := s.curStart + s.curRev.length
            curRev := [c]
            curState := AVLMap.lookup (WithBot.some c)
              (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
                (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans } := by
        unfold step
        simp [hcur_isEmpty, hq]
      have htime_eq : (step s c).time =
          (s.curRev.length + 1) +
          (LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)).time +
          (AVLMap.lookupCost (WithBot.some c)
            (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
              (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans + 1) := by
        unfold step
        simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte, hq, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure]
        omega
      dsimp only
      rw [hret_eq, htime_eq]
      refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
      have hcost0_r : (AVLMap.lookupCost (WithBot.some c)
          (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
            (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans : ℝ) ≤
          2 * (Nat.log 2 (B + 2) : ℝ) + 1 := by exact_mod_cast hcost0
      have hd1 : (1 : ℝ) ≤ (s.curRev.length : ℝ) := by exact_mod_cast hcur_pos
      simp only [List.length_singleton, Nat.cast_add, Nat.cast_one, one_mul]
      nlinarith [hbf_t, hcost0_r]
    | some q =>
      have hq_walk : OnlineSTree.dawgWalk s.lcst.st.nodes 0
          (s.curRev.reverse.map WithBot.some) = some q := hstate_eq.symm.trans hq
      have hq_lt : q < s.lcst.st.nodes.size := dawgWalk_lt h.lcst_inv.st_inv hq_walk
      have hcostq := trans_lookupCost_le h.lcst_inv.st_inv hq_lt (WithBot.some c) (B := B)
        (by rw [List.length_take_of_le (by omega)]; omega)
      cases hlu : AVLMap.lookup (WithBot.some c) (OnlineSTree.getNode s.lcst.st.nodes q).trans with
      | some q' =>
        have hret_eq :
            (step s c).ret = { s with curRev := c :: s.curRev, curState := some q' } := by
          unfold step; simp [hcur_isEmpty, hq, hlu]
        have htime_eq : (step s c).time =
            AVLMap.lookupCost (WithBot.some c) (OnlineSTree.getNode s.lcst.st.nodes q).trans + 1
            := by
          unfold step; simp [hcur_isEmpty, hq, hlu]
        have hInv' : Inv { s with curRev := c :: s.curRev, curState := some q' } (T ++ [c]) := by
          refine
            { start_add_len := by have := h.start_add_len; simp; omega
              curRev_eq := by
                simp only [List.reverse_cons, h.curRev_eq,
                  List.drop_append_of_le_length (by omega : s.curStart ≤ T.length)]
              lcst_inv := by rw [htake_Tc]; exact h.lcst_inv
              settled_part := h.settled_part
              settled_valid := hsettled_valid'
              empty_iff := by simp
              state_eq := fun _ => ?_
              none_len := fun _ hnone => by simp at hnone }
          simp only [List.reverse_cons, List.map_append, List.map_singleton,
            OnlineSTree.dawgWalk_append, hq_walk, OnlineSTree.dawgWalk_singleton, hlu]
        dsimp only
        rw [hret_eq, htime_eq]
        refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
        rw [htake_Tc]
        have hcostq_r : (AVLMap.lookupCost (WithBot.some c)
            (OnlineSTree.getNode s.lcst.st.nodes q).trans : ℝ) ≤
            2 * (Nat.log 2 (B + 2) : ℝ) + 1 := by exact_mod_cast hcostq
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
      | none =>
        have hup := findLastPosUpward_of_dawgWalk h.lcst_inv hS_prev
          (by simp [hcur_empty]) hq_walk
        simp only [List.length_map, List.length_reverse] at hup
        set upRes := findLastPosUpward s.lcst (s.curRev.length + 1) q
        have hlp_fk : lastPos (T.take s.curStart) s.curRev.reverse = some (upRes.ret - 1) ∧
            0 < upRes.ret := by
          have h1 := hup.1
          rw [lastPos_withSentinel_map (List.reverse_ne_nil_iff.mpr hcur_empty)] at h1
          cases hlp : lastPos (T.take s.curStart) s.curRev.reverse with
          | none => rw [hlp] at h1; simp at h1
          | some j =>
            rw [hlp, Option.map_some] at h1
            have hj_eq : j + 1 = upRes.ret := Option.some.inj h1
            exact ⟨by rw [← hj_eq, Nat.add_sub_cancel], by omega⟩
        have hno_ext : lastPos (T.take s.curStart) (s.curRev.reverse ++ [c]) = none := by
          have hiff := dawgWalk_withSentinel_isSome_iff (w := s.curRev.reverse ++ [c])
            h.lcst_inv.st_inv (by simp)
          have hwalk_none : OnlineSTree.dawgWalk s.lcst.st.nodes 0
              ((s.curRev.reverse ++ [c]).map WithBot.some) = none := by
            simp only [List.map_append, List.map_singleton, OnlineSTree.dawgWalk_append, hq_walk,
              OnlineSTree.dawgWalk_singleton, hlu]
          rw [hwalk_none] at hiff
          cases hlp : lastPos (T.take s.curStart) (s.curRev.reverse ++ [c]) with
          | none => rfl
          | some _ => rw [hlp] at hiff; simp at hiff
        have hph_valid : IsNonOverlappingRmLZPhrase (T ++ [c])
            ⟨s.curStart, s.curRev.length, some (upRes.ret - s.curRev.length)⟩ := by
          have hslen := h.start_add_len
          have hrm1 := (nonOverlapping_lastPos_iff (T := T ++ [c]) (p := s.curStart)
            (l := s.curRev.length) hcur_pos (by simp; omega)).2 (upRes.ret - 1)
          have hsl1 : slice (T ++ [c]) s.curStart (s.curStart + s.curRev.length - 1) =
              s.curRev.reverse := by
            rw [slice_append_singleton_of_lt (by omega), hfk_eq]; congr 1; omega
          rw [htake_Tc, hsl1] at hrm1
          obtain ⟨hlj, hj_lt, hsl_j, hmax_j⟩ := hrm1.mp hlp_fk.1
          have hr_eq : upRes.ret - s.curRev.length = upRes.ret - 1 + 1 - s.curRev.length := by
            omega
          have hrm2 := (nonOverlapping_lastPos_iff (T := T ++ [c]) (p := s.curStart)
            (l := s.curRev.length + 1) (by omega) (by simp; omega)).1
          have hsl2 : slice (T ++ [c]) s.curStart (s.curStart + s.curRev.length) =
              s.curRev.reverse ++ [c] := by
            rw [hfkc_eq, hslen]
          rw [htake_Tc, show s.curStart + (s.curRev.length + 1) - 1 =
            s.curStart + s.curRev.length by omega, hsl2] at hrm2
          have hno2 := hrm2.mp hno_ext
          refine ⟨hcur_pos, by dsimp only; simp; omega, ?_⟩
          dsimp only
          rw [hr_eq]
          refine ⟨by omega, ?_, Or.inr (fun r' hr' => ?_), ?_⟩
          · rw [show upRes.ret - 1 + 1 - s.curRev.length + s.curRev.length - 1 = upRes.ret - 1 by
              omega]
            rwa [hsl1]
          · have h1 := hno2 r' hr'
            rw [show r' + (s.curRev.length + 1) - 1 = r' + s.curRev.length by omega] at h1
            rwa [hsl2]
          · intro r' hr' heq'
            exact hmax_j r' hr' (by rwa [hsl1] at heq')
        obtain ⟨hInv', hbf_t, hcost0⟩ :=
          hfinalize ⟨s.curStart, s.curRev.length, some (upRes.ret - s.curRev.length)⟩ hph_valid rfl
            rfl
        have hret_eq : (step s c).ret =
            { lcst := (LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)).ret
              phrases := s.phrases.push ⟨s.curStart, s.curRev.length,
                some (upRes.ret - s.curRev.length)⟩
              curStart := s.curStart + s.curRev.length
              curRev := [c]
              curState := AVLMap.lookup (WithBot.some c)
                (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
                  (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans } := by
          unfold step
          simp [hcur_isEmpty, hq, hlu, upRes]
        have htime_eq : (step s c).time =
            (AVLMap.lookupCost (WithBot.some c) (OnlineSTree.getNode s.lcst.st.nodes q).trans + 1) +
            (upRes.time + s.curRev.length) +
            (LCSTState.buildFrom s.lcst (s.curRev.reverse.map WithBot.some)).time +
            (AVLMap.lookupCost (WithBot.some c)
              (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
                (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans + 1) := by
          unfold step
          simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte, hq, hlu, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, upRes]
          omega
        dsimp only
        rw [hret_eq, htime_eq]
        refine ⟨hInv', by simpa using hInv'.spaceSize_le, ?_⟩
        have hup_t : (upRes.time : ℝ) ≤ (s.curRev.length : ℝ) + 1 := by
          exact_mod_cast hup.2
        have hcostq_r : (AVLMap.lookupCost (WithBot.some c)
            (OnlineSTree.getNode s.lcst.st.nodes q).trans : ℝ) ≤
            2 * (Nat.log 2 (B + 2) : ℝ) + 1 := by exact_mod_cast hcostq
        have hcost0_r : (AVLMap.lookupCost (WithBot.some c)
            (OnlineSTree.getNode (LCSTState.buildFrom s.lcst
              (s.curRev.reverse.map WithBot.some)).ret.st.nodes 0).trans : ℝ) ≤
            2 * (Nat.log 2 (B + 2) : ℝ) + 1 := by exact_mod_cast hcost0
        have hd1 : (1 : ℝ) ≤ (s.curRev.length : ℝ) := by exact_mod_cast hcur_pos
        simp only [List.length_singleton, Nat.cast_add, Nat.cast_one, one_mul]
        nlinarith [hbf_t, hup_t, hcostq_r, hcost0_r]

/-- Telescoping specification of `OnlineNonOverlappingRmLZState.buildFrom`. -/
theorem buildFrom_spec {s : OnlineNonOverlappingRmLZState α} {T S : List α} (h : Inv s T)
    {B : ℕ} (hB : (T ++ S).length + 1 ≤ B) :
    let res := buildFrom s S
    let s' := res.ret
    let L := 4 * Nat.log 2 (B + 2) + 5
    Inv s' (T ++ S) ∧
    s'.spaceSize ≤ 15 * (T ++ S).length + 17 ∧
    (res.time : ℝ) +
      ((OnlineSTree.weinerPotential s'.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s'.lcst (withSentinel ((T ++ S).take s'.curStart)) +
      (s'.curRev.length : ℝ) * (78 * Nat.log 2 (B + 2) + 177 : ℝ) ≤
      ((OnlineSTree.weinerPotential s.lcst.st * L : ℕ) : ℝ) +
      lcstPotential s.lcst (withSentinel (T.take s.curStart)) +
      (s.curRev.length : ℝ) * (78 * Nat.log 2 (B + 2) + 177 : ℝ) +
      (S.length : ℝ) * (82 * Nat.log 2 (B + 2) + 182 : ℝ) := by
  induction S generalizing s T with
  | nil =>
    simp [buildFrom, h, h.spaceSize_le]
  | cons c cs ih =>
    have hB_step : T.length + 2 ≤ B := by simp at hB; omega
    have hstep := step_spec h c hB_step
    have hB_rest : ((T ++ [c]) ++ cs).length + 1 ≤ B := by simpa [List.append_assoc] using hB
    have hrec := ih hstep.1 hB_rest
    simp only [buildFrom, TimeM.ret_bind, TimeM.time_bind]
    refine ⟨by simpa [List.append_assoc] using hrec.1,
      by simpa [List.append_assoc] using hrec.2.1, ?_⟩
    have hrec_t := hrec.2.2
    have hstep_t := hstep.2.2
    simp only [List.append_assoc, List.singleton_append, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hrec_t ⊢
    linarith

/-- Exact correctness and `O(|f_k|)` time bound of `finish`. -/
theorem finish_spec {s : OnlineNonOverlappingRmLZState α} {T : List α} (h : Inv s T) :
    IsNonOverlappingRmLZ T (finish s).ret ∧
    (finish s).time ≤ s.curRev.length + 1 := by
  by_cases hcur_empty : s.curRev = []
  · have hTnil : T = [] := h.empty_iff.mp hcur_empty
    subst hTnil
    have hst0 : s.curStart = 0 := by have := h.start_add_len; simp [hcur_empty] at this; omega
    have hpart : IsPhrasePartition 0 s.phrases.toList := hst0 ▸ h.settled_part
    unfold finish
    simp only [hcur_empty, List.isEmpty_nil, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨⟨hpart, h.settled_valid⟩, by omega⟩
  · have hcur_pos : 0 < s.curRev.length := List.length_pos_of_ne_nil hcur_empty
    have hcur_isEmpty : s.curRev.isEmpty = false := List.isEmpty_eq_false_iff.mpr hcur_empty
    have hfk_eq : s.curRev.reverse = slice T s.curStart (T.length - 1) := by
      rw [h.curRev_eq]; simp only [slice_eq_take_drop]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
    have hstate_eq := h.state_eq hcur_empty
    cases hq : s.curState with
    | none =>
      have hlen1 : s.curRev.length = 1 := h.none_len hcur_empty hq
      have hno_occ : lastPos (T.take s.curStart) s.curRev.reverse = none := by
        have hiff := dawgWalk_withSentinel_isSome_iff h.lcst_inv.st_inv
          (List.reverse_ne_nil_iff.mpr hcur_empty)
        rw [← hstate_eq, hq] at hiff
        cases hlp : lastPos (T.take s.curStart) s.curRev.reverse with
        | none => rfl
        | some _ => rw [hlp] at hiff; simp at hiff
      unfold finish
      simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte, hq, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hpart' : IsPhrasePartition T.length
          (s.phrases.toList ++ [⟨s.curStart, s.curRev.length, none⟩]) := by
        simpa [h.start_add_len] using isPhrasePartition_append_singleton h.settled_part
          (ph := ⟨s.curStart, s.curRev.length, none⟩) hcur_pos rfl
      refine ⟨⟨hpart', fun ph hph => ?_⟩, by omega⟩
      rcases List.mem_append.mp hph with hs | hl
      · exact h.settled_valid ph hs
      · simp only [List.mem_singleton] at hl; subst hl
        have hslen := h.start_add_len
        refine ⟨hcur_pos, by dsimp only; omega, hlen1, fun r hr => ?_⟩
        dsimp only at hr ⊢
        have hrm := (nonOverlapping_lastPos_iff (T := T) (p := s.curStart) (l := 1)
          (by decide) (by omega)).1
        have hsl1 : slice T s.curStart s.curStart = s.curRev.reverse := by
          rw [hfk_eq]; congr 1; omega
        rw [Nat.add_sub_cancel, hsl1] at hrm
        have hno := hrm.mp hno_occ r (by omega)
        rw [Nat.add_sub_cancel, slice_singleton (by omega), ← hsl1,
          slice_singleton (by omega)] at hno
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simpa using hno
    | some q =>
      have hS_prev : HasLeadingSentinel (withSentinel (T.take s.curStart)) :=
        hasLeadingSentinel_cons_fresh (f := WithBot.some) (s := (⊥ : WithBot α))
          (fun _ => WithBot.coe_ne_bot) (T.take s.curStart)
      have hq_walk : OnlineSTree.dawgWalk s.lcst.st.nodes 0
          (s.curRev.reverse.map WithBot.some) = some q := hstate_eq.symm.trans hq
      have hup := findLastPosUpward_of_dawgWalk h.lcst_inv hS_prev (by simp [hcur_empty]) hq_walk
      simp only [List.length_map, List.length_reverse] at hup
      set upRes := findLastPosUpward s.lcst (s.curRev.length + 1) q
      have hlp_fk : lastPos (T.take s.curStart) s.curRev.reverse = some (upRes.ret - 1) ∧
          0 < upRes.ret := by
        have h1 := hup.1
        rw [lastPos_withSentinel_map (List.reverse_ne_nil_iff.mpr hcur_empty)] at h1
        cases hlp : lastPos (T.take s.curStart) s.curRev.reverse with
        | none => rw [hlp] at h1; simp at h1
        | some j =>
          rw [hlp, Option.map_some] at h1
          have hj_eq : j + 1 = upRes.ret := Option.some.inj h1
          exact ⟨by rw [← hj_eq, Nat.add_sub_cancel], by omega⟩
      unfold finish
      simp only [hcur_isEmpty, Bool.false_eq_true, ↓reduceIte, hq, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      have hpart' : IsPhrasePartition T.length
          (s.phrases.toList ++
            [⟨s.curStart, s.curRev.length, some (upRes.ret - s.curRev.length)⟩]) := by
        simpa [h.start_add_len] using isPhrasePartition_append_singleton h.settled_part
          (ph := ⟨s.curStart, s.curRev.length, some (upRes.ret - s.curRev.length)⟩) hcur_pos rfl
      refine ⟨⟨hpart', fun ph hph => ?_⟩, by simpa using hup.2⟩
      rcases List.mem_append.mp hph with hs | hl
      · exact h.settled_valid ph hs
      · simp only [List.mem_singleton] at hl; subst hl
        have hslen := h.start_add_len
        have hrm := (nonOverlapping_lastPos_iff (T := T) (p := s.curStart) (l := s.curRev.length)
          hcur_pos (by omega)).2 (upRes.ret - 1)
        have hsl1 : slice T s.curStart (s.curStart + s.curRev.length - 1) = s.curRev.reverse := by
          rw [hfk_eq]; congr 1; omega
        rw [hsl1] at hrm
        obtain ⟨hlj, hj_lt, hsl_j, hmax_j⟩ := hrm.mp hlp_fk.1
        have hr_eq : upRes.ret - s.curRev.length = upRes.ret - 1 + 1 - s.curRev.length := by omega
        refine ⟨hcur_pos, by dsimp only; omega, ?_⟩
        dsimp only
        rw [hr_eq]
        refine ⟨by omega, ?_, Or.inl h.start_add_len, ?_⟩
        · rw [show upRes.ret - 1 + 1 - s.curRev.length + s.curRev.length - 1 = upRes.ret - 1 by
            omega]
          rwa [hsl1]
        · intro r' hr' heq'
          exact hmax_j r' hr' (by rwa [hsl1] at heq')

end OnlineNonOverlappingRmLZState

/-- **Theorem 4 (`thm:online_nonoverlapping_rmlz`, `main.tex:569-572`, Appendix A.3)**:
For any string `T : List α` of length `n`, `OnlineNonOverlappingRmLZState.factorizeOnline T`
computes the exact non-overlapping rightmost LZ77 factorization of `T` online in total
`O(n log n)` time (`time ≤ n * (122 * Nat.log 2 (n + 3) + 254)`) and `O(n)` working space
(`spaceSize ≤ 15 * n + 17` across all prefix states `T.take k`). -/
theorem online_nonoverlapping_rmlz_complexity (T : List α) :
    let res := OnlineNonOverlappingRmLZState.factorizeOnline T
    IsNonOverlappingRmLZ T res.ret ∧
    res.time ≤ T.length * (122 * Nat.log 2 (T.length + 3) + 254) ∧
    (∀ k ≤ T.length,
      let sk := (OnlineNonOverlappingRmLZState.buildFrom
        OnlineNonOverlappingRmLZState.init (T.take k)).ret
      OnlineNonOverlappingRmLZState.Inv sk (T.take k) ∧
      IsNonOverlappingRmLZ (T.take k) (sk.finish).ret ∧
      sk.spaceSize ≤ 15 * k + 17) := by
  have hprefix : ∀ k ≤ T.length,
      let sk := (OnlineNonOverlappingRmLZState.buildFrom
        OnlineNonOverlappingRmLZState.init (T.take k)).ret
      OnlineNonOverlappingRmLZState.Inv sk (T.take k) ∧
      IsNonOverlappingRmLZ (T.take k) (sk.finish).ret ∧
      sk.spaceSize ≤ 15 * k + 17 := by
    intro k hk
    have hb := OnlineNonOverlappingRmLZState.buildFrom_spec
      (OnlineNonOverlappingRmLZState.inv_init (α := α)) (S := T.take k) (B := T.length + 1)
      (by simp)
    simp only [List.nil_append, List.length_take, Nat.min_eq_left hk] at hb
    exact ⟨hb.1, (OnlineNonOverlappingRmLZState.finish_spec hb.1).1, hb.2.1⟩
  by_cases hT : T = []
  · subst hT
    have h0 := OnlineNonOverlappingRmLZState.inv_init (α := α)
    refine ⟨?_, ?_, hprefix⟩
    · simpa [OnlineNonOverlappingRmLZState.factorizeOnline,
        OnlineNonOverlappingRmLZState.buildFrom, TimeM.ret_bind] using
        (OnlineNonOverlappingRmLZState.finish_spec h0).1
    · simp [OnlineNonOverlappingRmLZState.factorizeOnline,
        OnlineNonOverlappingRmLZState.buildFrom, OnlineNonOverlappingRmLZState.finish,
        OnlineNonOverlappingRmLZState.init]
  · have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
    have hbuild := OnlineNonOverlappingRmLZState.buildFrom_spec
      (OnlineNonOverlappingRmLZState.inv_init (α := α)) (S := T) (B := T.length + 1) (by simp)
    simp only [List.nil_append] at hbuild
    have hfin := OnlineNonOverlappingRmLZState.finish_spec hbuild.1
    have hinit_pot := init_lcst_potential_le (α := α) (B := T.length + 1) (by omega)
    have htime_nat : (OnlineNonOverlappingRmLZState.factorizeOnline T).time ≤
        T.length * (122 * Nat.log 2 (T.length + 3) + 254) := by
      set sFin := (OnlineNonOverlappingRmLZState.buildFrom
        (OnlineNonOverlappingRmLZState.init : OnlineNonOverlappingRmLZState α) T).ret
      have hcur_pos : 0 < sFin.curRev.length :=
        List.length_pos_of_ne_nil (fun h0 => hT (hbuild.1.empty_iff.mp h0))
      have hfin_t : ((sFin.finish).time : ℝ) ≤ (sFin.curRev.length : ℝ) + 1 := by
        exact_mod_cast hfin.2
      have hcur1 : (1 : ℝ) ≤ (sFin.curRev.length : ℝ) := by exact_mod_cast hcur_pos
      have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 (T.length + 3) : ℝ) := Nat.cast_nonneg _
      have hbuf_cover : ((sFin.finish).time : ℝ) ≤
          (sFin.curRev.length : ℝ) * (78 * (Nat.log 2 (T.length + 3) : ℝ) + 177) := by
        nlinarith
      have hnn1 : (0 : ℝ) ≤
          ((OnlineSTree.weinerPotential sFin.lcst.st *
            (4 * Nat.log 2 (T.length + 1 + 2) + 5) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ lcstPotential sFin.lcst (withSentinel (T.take sFin.curStart)) :=
        lcstPotential_nonneg _ _
      have hnn_hl : (0 : ℝ) ≤
          (heavyDashedCount (lcstCfg
            (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1.st
            (withSentinel ([] : List α))) : ℝ) := Nat.cast_nonneg _
      have hT1 : (1 : ℝ) ≤ (T.length : ℝ) := by exact_mod_cast hTpos
      have hmul_le : (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) ≤
          (T.length : ℝ) * (40 * (Nat.log 2 (T.length + 3) : ℝ) + 72) := by nlinarith
      have hle_r : ((OnlineNonOverlappingRmLZState.factorizeOnline T).time : ℝ) ≤
          ((T.length * (122 * Nat.log 2 (T.length + 3) + 254) : ℕ) : ℝ) := by
        unfold OnlineNonOverlappingRmLZState.factorizeOnline
        simp only [TimeM.time_bind, TimeM.time_tick, Nat.cast_add]
        have hr := hbuild.2.2
        have hadd : T.length + 1 + 2 = T.length + 3 := by omega
        rw [hadd] at hr hnn1 hinit_pot
        have hinit0 : (OnlineNonOverlappingRmLZState.init : OnlineNonOverlappingRmLZState α).curRev
            = [] := rfl
        have hinit_lc : (OnlineNonOverlappingRmLZState.init : OnlineNonOverlappingRmLZState α).lcst
            = (LCSTState.step (LCSTState.empty : LCSTState (WithBot α)) ⊥).ret.1 := rfl
        rw [hinit0, hinit_lc] at hr
        simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.take_nil] at hr
        push_cast
        linarith
      exact_mod_cast hle_r
    exact ⟨by simpa [OnlineNonOverlappingRmLZState.factorizeOnline, TimeM.ret_bind] using hfin.1,
      htime_nat, hprefix⟩

end OnlineNonOverlappingRmLZ

end Papers.arxiv_2607_00612
