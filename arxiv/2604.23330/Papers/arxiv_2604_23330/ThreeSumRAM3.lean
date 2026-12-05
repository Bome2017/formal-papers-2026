module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.GenericRAM.Algebraic
public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.RealRAMCore
public import Papers.arxiv_2604_23330.ThreeSumGeom
public import Papers.arxiv_2604_23330.ThreeSumRAM2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Row Deduplication and Horizontal Segment Emission (`ThreeSumRAM3`)

Implements and verifies the remaining two modular `RCode 24` gadgets used in the `O(n log n)`
Real-RAM reductions from `GeomBase` to `StabbingAvoidingSegments` (Theorem 5.4) and
`DoubleWedgeIntersection[Mixed]` (Corollary 5.5):

1. `rDedupRow`: deduplicates a sorted row array in place to a strictly increasing list.
2. `rEmitRowSegs`: emits `rowAvoidSegs ε ... X y R` sequentially into the output segment buffer.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Part 1: Gadget 3 — `rDedupRow` (`O(n)` in-place deduplication) -/

private abbrev ddBase : Fin 24 := 0
private abbrev ddW : Fin 24 := 1
private abbrev ddI : Fin 24 := 2
private abbrev ddAddr : Fin 24 := 3
private abbrev ddV : Fin 24 := 4
private abbrev ddPrev : Fin 24 := 5
private abbrev ddZeroW : Fin 24 := 6
private abbrev ddOneW : Fin 24 := 7
private abbrev ddK : Fin 24 := 8
private abbrev ddTmp : Fin 24 := 9

private def rDedupInit (rowMul : ℕ) : RCode 24 :=
  rSeqList [
    rConstW ddZeroW 0, rConstW ddOneW 1,
    rConstW ddK rowMul, rWordMul ddBase ddK gbN, rWordAdd ddBase ddBase ddOneW,
    rConstW ddW 0, rConstW ddI 0]

private def rDedupAppend : RCode 24 :=
  rSeqList [rWordAdd ddAddr ddBase ddW, rStore ddAddr ddV, rWordAdd ddW ddW ddOneW]

private def rDedupBody : RCode 24 :=
  rSeqList [
    rWordAdd ddAddr ddBase ddI, rLoad ddV ddAddr,
    .branch (cWordLt ddZeroW ddW)
      (rSeqList [
        rWordSub ddTmp ddW ddOneW, rWordAdd ddAddr ddBase ddTmp, rLoad ddPrev ddAddr,
        .branch (cRealLt ddPrev ddV) rDedupAppend .skip])
      rDedupAppend,
    rWordAdd ddI ddI ddOneW]

private def rDedupLoop (rLen : Fin 24) : RCode 24 := .whileLoop (cWordLt ddI rLen) rDedupBody

/-- Deduplicate sorted row `rowMul ∈ {2, 3, 4}` in place and update `rLen` to the new length. -/
def rDedupRow (rowMul : ℕ) (rLen : Fin 24) : RCode 24 :=
  rSeqList [rDedupInit rowMul, rDedupLoop rLen, rCopy rLen ddW]

private theorem rDedupInit_size (rowMul : ℕ) : (rDedupInit rowMul).size = 7 := by rfl
private theorem rDedupBody_size : rDedupBody.size = 16 := by rfl
private theorem rDedupLoop_size (rLen : Fin 24) : (rDedupLoop rLen).size = 19 := by rfl
theorem rDedupRow_size (rowMul : ℕ) (rLen : Fin 24) : (rDedupRow rowMul rLen).size = 27 := by rfl

theorem rDedupRow_spec {w basePC : ℕ} {p : Program realRAM 24} {rowMul : ℕ} {rLen : Fin 24}
    (hRow : rowMul = 2 ∨ rowMul = 3 ∨ rowMul = 4) (hrLen : 16 ≤ rLen.val)
    (hAt : CodeAt p basePC (rDedupRow rowMul rLen))
    {n : ℕ} {S : List ℕ} {x : Data realRAM 24}
    (hSle : S.length ≤ n) (hW : basePC + 6 * n + 100 < 2 ^ w)
    (hN : x.regs gbN = .inl n) (hLen : x.regs rLen = .inl S.length)
    (hMem : ∀ (t : ℕ) (ht : t < S.length), x.mem (rowMul * n + 1 + t) = .inr (S[t]'ht : ℝ)) :
    let R := dedupSorted S
    ∃ (y : Data realRAM 24) (st : ℕ),
      RRuns w p basePC (rDedupRow rowMul rLen) x y st ∧
      st ≤ 15 * S.length + 10 ∧
      y.regs rLen = .inl R.length ∧
      (∀ (t : ℕ) (ht : t < R.length), y.mem (rowMul * n + 1 + t) = .inr (R[t]'ht : ℝ)) ∧
      (∀ a, (a < rowMul * n + 1 ∨ rowMul * n + 1 + S.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ reg : Fin 24, 16 ≤ reg.val → reg ≠ rLen → y.regs reg = x.regs reg) := by
  intro R
  have hrm4 : rowMul ≤ 4 := by rcases hRow with rfl | rfl | rfl <;> omega
  have hrmn : rowMul * n ≤ 4 * n := Nat.mul_le_mul_right n hrm4
  have hInitAt : CodeAt p basePC (rDedupInit rowMul) := codeAt_seq_left hAt
  have hRest1 := codeAt_seq_right hAt
  have hLoopAt : CodeAt p (basePC + 7) (rDedupLoop rLen) := by
    simpa only [rDedupInit_size] using codeAt_seq_left hRest1
  have hFinAt : CodeAt p (basePC + 26) (rCopy rLen ddW) := by
    have h := codeAt_seq_right hRest1
    simpa only [rDedupInit_size, rDedupLoop_size, rSeqList_singleton,
      show basePC + 7 + 19 = basePC + 26 by omega] using h
  have hLoopPC : basePC + 7 + (rDedupLoop rLen).size < 2 ^ w := by rw [rDedupLoop_size]; omega
  -- Init (7 instructions).
  have h1 := RRuns.op (w := w) (codeAt_seq_left hInitAt) (by omega)
    (eval_constW (x := x) (d := ddZeroW) (k := 0) (by omega))
  set s1 := x.set ddZeroW (.inl 0)
  have hI2 := codeAt_seq_right hInitAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hI2) (by simp; omega)
    (eval_constW (x := s1) (d := ddOneW) (k := 1) (by omega))
  set s2 := s1.set ddOneW (.inl 1)
  have hI3 := codeAt_seq_right hI2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hI3) (by simp; omega)
    (eval_constW (x := s2) (d := ddK) (k := rowMul) (by omega))
  set s3 := s2.set ddK (.inl rowMul)
  have hI4 := codeAt_seq_right hI3
  have h4 := RRuns.op (w := w) (codeAt_seq_left hI4) (by simp; omega)
    (eval_wordMul (x := s3) (d := ddBase) (a := ddK) (b := gbN)
      (by simp +decide [s3, Data.set, Function.update]; rfl)
      (by simp +decide [s3, s2, s1, Data.set, Function.update, hN]; rfl)
      (by omega) (by omega) (by omega))
  set s4 := s3.set ddBase (.inl (rowMul * n))
  have hI5 := codeAt_seq_right hI4
  have h5 := RRuns.op (w := w) (codeAt_seq_left hI5)
    (by simp; omega)
    (eval_wordAdd (x := s4) (d := ddBase) (a := ddBase) (b := ddOneW)
      (by simp +decide [s4, Data.set, Function.update]; rfl)
      (by simp +decide [s4, s3, s2, s1, Data.set, Function.update]; rfl) (by omega))
  set s5 := s4.set ddBase (.inl (rowMul * n + 1))
  have hI6 := codeAt_seq_right hI5
  have h6 := RRuns.op (w := w) (codeAt_seq_left hI6)
    (by simp; omega)
    (eval_constW (x := s5) (d := ddW) (k := 0) (by omega))
  set s6 := s5.set ddW (.inl 0)
  have hI7 := codeAt_seq_right hI6
  have h7 := RRuns.op (w := w) hI7
    (by simp; omega)
    (eval_constW (x := s6) (d := ddI) (k := 0) (by omega))
  set x1 := s6.set ddI (.inl 0)
  have hRInit : RRuns w p basePC (rDedupInit rowMul) x x1 7 :=
    h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))
  have hx1Regs : ∀ reg : Fin 24, 16 ≤ reg.val → x1.regs reg = x.regs reg := by
    intro reg hreg
    have c1 : reg ≠ ddI := fun h ↦ by rw [h] at hreg; simp at hreg
    have c2 : reg ≠ ddW := fun h ↦ by rw [h] at hreg; simp at hreg
    have c3 : reg ≠ ddBase := fun h ↦ by rw [h] at hreg; simp at hreg
    have c4 : reg ≠ ddK := fun h ↦ by rw [h] at hreg; simp at hreg
    have c5 : reg ≠ ddOneW := fun h ↦ by rw [h] at hreg; simp at hreg
    have c6 : reg ≠ ddZeroW := fun h ↦ by rw [h] at hreg; simp at hreg
    simp [x1, s6, s5, s4, s3, s2, s1, Data.set, Function.update, c1, c2, c3, c4, c5, c6]
  have hlen_acc : ∀ k, (dedupSorted (S.take k)).length ≤ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < S.length
      · rw [dedupSorted_take_succ S hk]
        cases h : (dedupSorted (S.take k)).getLast? with
        | none => rw [dedupStep_of_getLast?_none h]; simp
        | some prev =>
          rw [dedupStep_of_getLast?_some h]
          by_cases hlt : prev < S[k] <;> simp [hlt] <;> omega
      · have h1' : S.take (k + 1) = S := List.take_of_length_le (by omega)
        have h2' : S.take k = S := List.take_of_length_le (by omega)
        rw [h1']; rw [h2'] at ih; omega
  have hLoop : ∀ (rem i : ℕ) (z : Data realRAM 24),
      i + rem = S.length →
      let acc := dedupSorted (S.take i)
      z.regs ddBase = .inl (rowMul * n + 1) →
      z.regs ddZeroW = .inl 0 → z.regs ddOneW = .inl 1 →
      z.regs ddI = .inl i → z.regs ddW = .inl acc.length →
      z.regs rLen = .inl S.length →
      (∀ (t : ℕ) (ht : t < acc.length), z.mem (rowMul * n + 1 + t) = .inr (acc[t]'ht : ℝ)) →
      (∀ (t : ℕ), i ≤ t → (ht : t < S.length) → z.mem (rowMul * n + 1 + t) = .inr (S[t]'ht : ℝ)) →
      (∀ a, (a < rowMul * n + 1 ∨ rowMul * n + 1 + S.length ≤ a) → z.mem a = x.mem a) →
      (∀ reg : Fin 24, 16 ≤ reg.val → z.regs reg = x.regs reg) →
      ∃ (y : Data realRAM 24) (st : ℕ),
        RRuns w p (basePC + 7) (rDedupLoop rLen) z y st ∧
        st ≤ 15 * rem + 2 ∧
        y.regs ddW = .inl R.length ∧
        (∀ (t : ℕ) (ht : t < R.length), y.mem (rowMul * n + 1 + t) = .inr (R[t]'ht : ℝ)) ∧
        (∀ a, (a < rowMul * n + 1 ∨ rowMul * n + 1 + S.length ≤ a) → y.mem a = x.mem a) ∧
        (∀ reg : Fin 24, 16 ≤ reg.val → y.regs reg = x.regs reg) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi acc _ _ _ hzI hzW hzLen hzAcc _ hzOut hzRegs
      have hieq : i = S.length := by omega
      subst hieq
      have hc := eval_cWordLt (w := w) hzI hzLen (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      have hAcc : acc = R := by simp [acc, R]
      rw [hAcc] at hzW hzAcc
      exact ⟨z, 2, RRuns.while_false hLoopAt hLoopPC hc, by omega, hzW, hzAcc, hzOut, hzRegs⟩
    | succ rem ih =>
      intro i z hi acc hzB hzZ hzO hzI hzW hzLen hzAcc hzRem hzOut hzRegs
      have hilt : i < S.length := by omega
      have hacc_le : acc.length ≤ i := hlen_acc i
      have hc := eval_cWordLt (w := w) hzI hzLen (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB : CodeAt p (basePC + 9) rDedupBody := codeAt_while_body hLoopAt
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordAdd (x := z) (d := ddAddr) hzB hzI (by omega))
      set z1 := z.set ddAddr (.inl (rowMul * n + 1 + i))
      have hB2 := codeAt_seq_right hB
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
        (eval_load_real (x := z1) (d := ddV)
          (by simp +decide [z1, Data.set, Function.update]; rfl) (by omega)
          (by simpa [z1, Data.set] using hzRem i le_rfl hilt))
      set z2 := z1.set ddV (.inr (S[i]'hilt : ℝ))
      have hB3 := codeAt_seq_right hB2
      set acc' := dedupSorted (S.take (i + 1))
      have hacc'_step : acc' = dedupStep acc (S[i]'hilt) := dedupSorted_take_succ S hilt
      have hBr : ∃ (z3 : Data realRAM 24) (st3 : ℕ), st3 ≤ 10 ∧
          RRuns w p (basePC + 9 + (rWordAdd ddAddr ddBase ddI).size + (rLoad ddV ddAddr).size)
            (.branch (cWordLt ddZeroW ddW)
              (rSeqList [
                rWordSub ddTmp ddW ddOneW, rWordAdd ddAddr ddBase ddTmp, rLoad ddPrev ddAddr,
                .branch (cRealLt ddPrev ddV) rDedupAppend .skip])
              rDedupAppend)
            z2 z3 st3 ∧
          z3.regs ddW = .inl acc'.length ∧
          (∀ reg : Fin 24, reg ∉ [ddTmp, ddAddr, ddPrev, ddW] → z3.regs reg = z2.regs reg) ∧
          (∀ (t : ℕ) (ht : t < acc'.length), z3.mem (rowMul * n + 1 + t) = .inr (acc'[t]'ht : ℝ)) ∧
          (∀ (t : ℕ), i + 1 ≤ t → (ht : t < S.length) →
            z3.mem (rowMul * n + 1 + t) = .inr (S[t]'ht : ℝ)) ∧
          (∀ a, (a < rowMul * n + 1 ∨ rowMul * n + 1 + S.length ≤ a) → z3.mem a = x.mem a) := by
        have hBrAt := codeAt_seq_left hB3
        have hBrPC : basePC + 9 + (rWordAdd ddAddr ddBase ddI).size + (rLoad ddV ddAddr).size +
            (RCode.branch (cWordLt ddZeroW ddW)
              (rSeqList [
                rWordSub ddTmp ddW ddOneW, rWordAdd ddAddr ddBase ddTmp, rLoad ddPrev ddAddr,
                .branch (cRealLt ddPrev ddV) rDedupAppend .skip])
              rDedupAppend).size < 2 ^ w := by
          simp [rDedupAppend]; omega
        have hcw := eval_cWordLt (w := w) (x := z2) (a := ddZeroW) (b := ddW)
          (by simp +decide [z2, z1, Data.set, Function.update, hzZ]; rfl)
          (by simp +decide [z2, z1, Data.set, Function.update, hzW]; rfl)
          (by omega) (by omega)
        by_cases hw0 : 0 < acc.length
        · simp only [hw0, decide_true] at hcw
          have hne : acc ≠ [] := List.ne_nil_of_length_pos hw0
          have hgl : acc.getLast? = some (acc.getLast hne) := List.getLast?_eq_some_getLast hne
          have hprev_eq : acc[acc.length - 1]'(by omega) = acc.getLast hne :=
            (List.getLast_eq_getElem hne).symm
          have hTAt := codeAt_branch_true hBrAt
          have ht1 := RRuns.op (w := w) (codeAt_seq_left hTAt)
            (by simp [rDedupAppend]; omega)
            (eval_wordSub (x := z2) (d := ddTmp) (a := ddW) (b := ddOneW)
              (by simp +decide [z2, z1, Data.set, Function.update, hzW]; rfl)
              (by simp +decide [z2, z1, Data.set, Function.update, hzO]; rfl) (by omega) (by omega))
          set t1 := z2.set ddTmp (.inl (acc.length - 1))
          have hT2 := codeAt_seq_right hTAt
          have ht2 := RRuns.op (w := w) (codeAt_seq_left hT2)
            (by simp [rDedupAppend]; omega)
            (eval_wordAdd (x := t1) (d := ddAddr) (a := ddBase) (b := ddTmp)
              (by simp +decide [t1, z2, z1, Data.set, Function.update, hzB]; rfl)
              (by simp +decide [t1, Data.set, Function.update]; rfl) (by omega))
          set t2 := t1.set ddAddr (.inl (rowMul * n + 1 + (acc.length - 1)))
          have hT3 := codeAt_seq_right hT2
          have ht3 := RRuns.op (w := w) (codeAt_seq_left hT3)
            (by simp [rDedupAppend]; omega)
            (eval_load_real (x := t2) (d := ddPrev)
              (by simp +decide [t2, Data.set, Function.update]; rfl) (by omega)
              (by simpa [t2, t1, z2, z1, Data.set, hprev_eq] using
                hzAcc (acc.length - 1) (by omega)))
          set t3 := t2.set ddPrev (.inr (acc.getLast hne : ℝ))
          have hT4 := codeAt_seq_right hT3
          have hIBPC : basePC + 9 + (rWordAdd ddAddr ddBase ddI).size + (rLoad ddV ddAddr).size +
              2 + rDedupAppend.size + (rWordSub ddTmp ddW ddOneW).size +
              (rWordAdd ddAddr ddBase ddTmp).size + (rLoad ddPrev ddAddr).size +
              (RCode.branch (cRealLt ddPrev ddV) rDedupAppend .skip).size < 2 ^ w := by
            simp [rDedupAppend]; omega
          have hcp := eval_cRealLt (w := w) (x := t3) (a := ddPrev) (b := ddV)
            (by simp +decide [t3, Data.set, Function.update]; rfl)
            (by simp +decide [t3, t2, t1, z2, Data.set, Function.update]; rfl)
          by_cases hltP : acc.getLast hne < S[i]'hilt
          · have hltR : (acc.getLast hne : ℝ) < (S[i]'hilt : ℝ) := Nat.cast_lt.2 hltP
            simp only [hltR, decide_true] at hcp
            have hA := codeAt_branch_true hT4
            have ha1 := RRuns.op (w := w) (codeAt_seq_left hA)
              (by simp [rDedupAppend]
                  omega)
              (eval_wordAdd (x := t3) (d := ddAddr) (a := ddBase) (b := ddW)
                (by simp +decide [t3, t2, t1, z2, z1, Data.set, Function.update, hzB]; rfl)
                (by simp +decide [t3, t2, t1, z2, z1, Data.set, Function.update, hzW]; rfl)
                (by omega))
            set a1 := t3.set ddAddr (.inl (rowMul * n + 1 + acc.length))
            have hA2 := codeAt_seq_right hA
            have ha2 := RRuns.op (w := w) (codeAt_seq_left hA2)
              (by simp [rDedupAppend]
                  omega)
              (eval_store_real (x := a1) (a := ddAddr) (s := ddV)
                (by simp +decide [a1, Data.set, Function.update]; rfl) (by omega)
                (by simp +decide [a1, t3, t2, t1, z2, Data.set, Function.update]; rfl))
            set a2 := a1.write (rowMul * n + 1 + acc.length) (.inr (S[i]'hilt : ℝ))
            have hA3 := codeAt_seq_right hA2
            have ha3 := RRuns.op (w := w) hA3
              (by simp [rDedupAppend]
                  omega)
              (eval_wordAdd (x := a2) (d := ddW) (a := ddW) (b := ddOneW)
                (by simp +decide [a2, a1, t3, t2, t1, z2, z1, Data.write, Data.set,
                  Function.update, hzW]; rfl)
                (by simp +decide [a2, a1, t3, t2, t1, z2, z1, Data.write, Data.set,
                  Function.update, hzO]; rfl) (by omega))
            set a3 := a2.set ddW (.inl (acc.length + 1))
            have hacc'Eq : acc' = acc ++ [S[i]'hilt] := by
              rw [hacc'_step, dedupStep_of_getLast?_some hgl]; simp [hltP]
            refine ⟨a3, 8, by omega,
              RRuns.branch_true hBrAt hBrPC hcw
                (ht1.seq (ht2.seq (ht3.seq (RRuns.branch_true hT4 hIBPC hcp
                  (ha1.seq (ha2.seq ha3)))))),
              by simp +decide [a3, Data.set, Function.update, hacc'Eq],
              fun reg hreg ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
                simp [a3, a2, a1, t3, t2, t1, Data.set, Data.write, Function.update,
                  hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2],
              fun t ht ↦ ?_,
              fun t ht1 ht2 ↦ by
                have hneA : rowMul * n + 1 + t ≠ rowMul * n + 1 + acc.length := by omega
                have hzR := hzRem t (by omega) ht2
                simp only [a3, a2, a1, t3, t2, t1, z2, z1, Data.set, Data.write, Function.update,
                  hneA]
                exact hzR,
              fun a ha ↦ by
                have hneA : a ≠ rowMul * n + 1 + acc.length := by rcases ha with h | h <;> omega
                have hzO' := hzOut a ha
                simp only [a3, a2, a1, t3, t2, t1, z2, z1, Data.set, Data.write, Function.update,
                  hneA]
                exact hzO'⟩
            · by_cases htA : t < acc.length
              · have hneA : rowMul * n + 1 + t ≠ rowMul * n + 1 + acc.length := by omega
                have hget : acc'[t]'ht = acc[t]'htA := by
                  simp only [hacc'Eq, List.getElem_append_left htA]
                rw [hget]
                have hzA := hzAcc t htA
                simp only [a3, a2, a1, t3, t2, t1, z2, z1, Data.set, Data.write, Function.update,
                  hneA]
                exact hzA
              · have hteq : t = acc.length := by simp [hacc'Eq] at ht; omega
                subst hteq
                have hget : acc'[acc.length]'ht = S[i]'hilt := by simp [hacc'Eq]
                rw [hget]
                simp [a3, a2, Data.set, Data.write, Function.update]
          · have hnotR : ¬((acc.getLast hne : ℝ) < (S[i]'hilt : ℝ)) := by
              intro h; exact hltP (Nat.cast_lt.1 h)
            simp only [hnotR, decide_false] at hcp
            have hacc'Eq : acc' = acc := by
              rw [hacc'_step, dedupStep_of_getLast?_some hgl]; simp [hltP]
            refine ⟨t3, 6, by omega,
              RRuns.branch_true hBrAt hBrPC hcw
                (ht1.seq (ht2.seq (ht3.seq (RRuns.branch_false hT4 hIBPC hcp RRuns.skip)))),
              by simp +decide [t3, t2, t1, z2, z1, Data.set, Function.update, hzW, hacc'Eq],
              fun reg hreg ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
                simp [t3, t2, t1, Data.set, Function.update, hreg.1, hreg.2.1, hreg.2.2.1],
              fun t ht ↦ by
                have ht' : t < acc.length := by simpa [hacc'Eq] using ht
                have hget : acc'[t]'ht = acc[t]'ht' := by simp [hacc'Eq]
                rw [hget]; exact hzAcc t ht',
              fun t ht1 ht2 ↦ hzRem t (by omega) ht2,
              fun a ha ↦ hzOut a ha⟩
        · simp only [hw0, decide_false] at hcw
          have hacc0 : acc = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hacc'Eq : acc' = [S[i]'hilt] := by rw [hacc'_step, hacc0]; rfl
          have hFAt := codeAt_branch_false hBrAt
          have ha1 := RRuns.op (w := w) (codeAt_seq_left hFAt)
            (by simp; omega)
            (eval_wordAdd (x := z2) (d := ddAddr) (a := ddBase) (b := ddW)
              (by simp +decide [z2, z1, Data.set, Function.update, hzB]; rfl)
              (by simp +decide [z2, z1, Data.set, Function.update, hzW]; rfl) (by omega))
          set a1 := z2.set ddAddr (.inl (rowMul * n + 1 + acc.length))
          have hF2 := codeAt_seq_right hFAt
          have ha2 := RRuns.op (w := w) (codeAt_seq_left hF2)
            (by simp; omega)
            (eval_store_real (x := a1) (a := ddAddr) (s := ddV)
              (by simp +decide [a1, Data.set, Function.update]; rfl) (by omega)
              (by simp +decide [a1, z2, Data.set, Function.update]; rfl))
          set a2 := a1.write (rowMul * n + 1 + acc.length) (.inr (S[i]'hilt : ℝ))
          have hF3 := codeAt_seq_right hF2
          have ha3 := RRuns.op (w := w) hF3
            (by simp; omega)
            (eval_wordAdd (x := a2) (d := ddW) (a := ddW) (b := ddOneW)
              (by simp +decide [a2, a1, z2, z1, Data.write, Data.set, Function.update, hzW]; rfl)
              (by simp +decide [a2, a1, z2, z1, Data.write, Data.set, Function.update, hzO]; rfl)
              (by omega))
          set a3 := a2.set ddW (.inl (acc.length + 1))
          refine ⟨a3, 5, by omega,
            RRuns.branch_false hBrAt hBrPC hcw (ha1.seq (ha2.seq ha3)),
            by simp +decide [a3, Data.set, Function.update, hacc'Eq, hacc0],
            fun reg hreg ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
              simp [a3, a2, a1, Data.set, Data.write, Function.update, hreg.2.1, hreg.2.2.2],
            fun t ht ↦ by
              have ht0 : t = 0 := by simp [hacc'Eq] at ht; omega
              subst ht0
              have hget : acc'[0]'ht = S[i]'hilt := by simp [hacc'Eq]
              rw [hget]
              simp [a3, a2, Data.set, Data.write, Function.update, hacc0],
            fun t ht1 ht2 ↦ by
              have hneA : rowMul * n + 1 + t ≠ rowMul * n + 1 + acc.length := by
                simp [hacc0]; omega
              have hzR := hzRem t (by omega) ht2
              simp only [a3, a2, a1, z2, z1, Data.set, Data.write, Function.update, hneA]
              exact hzR,
            fun a ha ↦ by
              have hneA : a ≠ rowMul * n + 1 + acc.length := by
                simp only [hacc0, List.length_nil, Nat.add_zero]; rcases ha with h | h <;> omega
              have hzO' := hzOut a ha
              simp only [a3, a2, a1, z2, z1, Data.set, Data.write, Function.update, hneA]
              exact hzO'⟩
      obtain ⟨z3, st3, hst3, hs3, hz3W, hz3Regs, hz3Acc, hz3Rem, hz3Out⟩ := hBr
      have hB4 := codeAt_seq_right hB3
      have hs4 := RRuns.op (w := w) hB4
        (by simp [rDedupAppend]; omega)
        (eval_wordAdd (x := z3) (d := ddI) (a := ddI) (b := ddOneW)
          (by rw [hz3Regs ddI (by decide)]
              simp +decide [z2, z1, Data.set, Function.update, hzI]; rfl)
          (by rw [hz3Regs ddOneW (by decide)]
              simp +decide [z2, z1, Data.set, Function.update, hzO]; rfl) (by omega))
      set z4 := z3.set ddI (.inl (i + 1))
      have hz4Regs : ∀ reg : Fin 24, 16 ≤ reg.val → z4.regs reg = x.regs reg := by
        intro reg hreg
        have c1 : reg ≠ ddI := fun h ↦ by rw [h] at hreg; simp at hreg
        have c2 : reg ∉ [ddTmp, ddAddr, ddPrev, ddW] := by
          intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> simp at hreg
        have c3 : reg ≠ ddV := fun h ↦ by rw [h] at hreg; simp at hreg
        have c4 : reg ≠ ddAddr := fun h ↦ by rw [h] at hreg; simp at hreg
        simp only [z4, Data.set, Function.update, c1]
        rw [hz3Regs reg c2]
        simp only [z2, z1, Data.set, Function.update, c3, c4]
        exact hzRegs reg hreg
      obtain ⟨y, stR, hRR, hstR, hyW, hyAcc, hyOut, hyRegs⟩ :=
        ih (i + 1) z4 (by omega)
          (by simp +decide [z4, Data.set, Function.update, hz3Regs ddBase (by decide),
            z2, z1, hzB])
          (by simp +decide [z4, Data.set, Function.update, hz3Regs ddZeroW (by decide),
            z2, z1, hzZ])
          (by simp +decide [z4, Data.set, Function.update, hz3Regs ddOneW (by decide),
            z2, z1, hzO])
          (by simp +decide [z4, Data.set, Function.update])
          (by simp +decide [z4, Data.set, Function.update, hz3W, acc'])
          ((hz4Regs rLen hrLen).trans hLen)
          hz3Acc hz3Rem hz3Out hz4Regs
      exact ⟨y, _, RRuns.while_step hLoopAt hLoopPC hc (hs1.seq (hs2.seq (hs3.seq hs4))) hRR,
        by omega, hyW, hyAcc, hyOut, hyRegs⟩
  obtain ⟨x2, stL, hRL, hstL, hx2W, hx2Acc, hx2Out, hx2Regs⟩ :=
    hLoop S.length 0 x1 (by omega)
      (by simp +decide [x1, s6, s5, Data.set, Function.update])
      (by simp +decide [x1, s6, s5, s4, s3, s2, s1, Data.set, Function.update])
      (by simp +decide [x1, s6, s5, s4, s3, s2, Data.set, Function.update])
      (by simp +decide [x1, Data.set, Function.update])
      (by simp +decide [x1, s6, Data.set, Function.update])
      ((hx1Regs rLen hrLen).trans hLen)
      (fun _ ht ↦ by simp at ht)
      (fun t _ ht ↦ hMem t ht) (fun _ _ ↦ rfl) hx1Regs
  have hRlen_le : R.length ≤ S.length := by simpa [R] using hlen_acc S.length
  have hFin := RRuns.op (w := w) hFinAt (by omega)
    (eval_copy_word (x := x2) (d := rLen) (s := ddW) hx2W (by omega))
  set y := x2.set rLen (.inl R.length)
  have hRL' : RRuns w p (basePC + (rDedupInit rowMul).size) (rDedupLoop rLen) x1 x2 stL := by
    simpa only [rDedupInit_size] using hRL
  have hFin' : RRuns w p (basePC + (rDedupInit rowMul).size + (rDedupLoop rLen).size)
      (rCopy rLen ddW) x2 y 1 := by
    rw [rDedupInit_size, rDedupLoop_size, show basePC + 7 + 19 = basePC + 26 by omega]
    exact hFin
  refine ⟨y, 7 + (stL + 1), hRInit.seq (hRL'.seq hFin'), by omega,
    by simp [y, Data.set], hx2Acc, hx2Out, fun reg hreg hne ↦ ?_⟩
  simp [y, Data.set, Function.update, hne, hx2Regs reg hreg]

/-! ### Part 2: Gadget 4 — `rEmitRowSegs` (`O(n)` horizontal row avoiding-segment emitter) -/

private abbrev emBase : Fin 24 := 0
private abbrev emI : Fin 24 := 1
private abbrev emAddr : Fin 24 := 2
private abbrev emV : Fin 24 := 3
private abbrev emLeft : Fin 24 := 4
private abbrev emRight : Fin 24 := 5
private abbrev emRightEnd : Fin 24 := 6
private abbrev emEps : Fin 24 := 7
private abbrev emY : Fin 24 := 8
private abbrev emOneW : Fin 24 := 9
private abbrev emK : Fin 24 := 10
private abbrev emTwoR : Fin 24 := 11

private def rEmitInit (ε y : ℚ) (rowMul : ℕ) : RCode 24 :=
  rSeqList [
    rConstW emOneW 1, rConstW emK rowMul,
    rWordMul emBase emK gbN, rWordAdd emBase emBase emOneW,
    rConstQ emLeft (-1), rConstQ emEps ε, rConstQ emY y,
    rConstQ emTwoR 2, rAdd emRightEnd gbX emTwoR, rConstW emI 0]

private def rEmitSeg (rX1 rX2 : Fin 24) : RCode 24 :=
  rSeqList [
    rStore gbOutPtr rX1, rWordAdd gbOutPtr gbOutPtr emOneW,
    rStore gbOutPtr emY, rWordAdd gbOutPtr gbOutPtr emOneW,
    rStore gbOutPtr rX2, rWordAdd gbOutPtr gbOutPtr emOneW,
    rStore gbOutPtr emY, rWordAdd gbOutPtr gbOutPtr emOneW]

private def rEmitLoopBody : RCode 24 :=
  rSeqList [
    rWordAdd emAddr emBase emI, rLoad emV emAddr, rSub emRight emV emEps,
    rEmitSeg emLeft emRight,
    rAdd emLeft emV emEps, rWordAdd emI emI emOneW]

private def rEmitLoop (rLen : Fin 24) : RCode 24 := .whileLoop (cWordLt emI rLen) rEmitLoopBody

/-- Emit `rowAvoidSegs ε ... X y R` sequentially into `[gbOutPtr ..)`, advancing `gbOutPtr` by
`4 * (R.length + 1)`. -/
def rEmitRowSegs (ε y : ℚ) (rowMul : ℕ) (rLen : Fin 24) : RCode 24 :=
  rSeqList [rEmitInit ε y rowMul, rEmitLoop rLen, rEmitSeg emLeft emRightEnd]

private theorem rEmitInit_size (ε y : ℚ) (rowMul : ℕ) : (rEmitInit ε y rowMul).size = 10 := by rfl
private theorem rEmitSeg_size (rX1 rX2 : Fin 24) : (rEmitSeg rX1 rX2).size = 8 := by rfl
private theorem rEmitLoopBody_size : rEmitLoopBody.size = 13 := by rfl
private theorem rEmitLoop_size (rLen : Fin 24) : (rEmitLoop rLen).size = 16 := by rfl
theorem rEmitRowSegs_size (ε y : ℚ) (rowMul : ℕ) (rLen : Fin 24) :
    (rEmitRowSegs ε y rowMul rLen).size = 34 := by rfl

private theorem rEmitSeg_spec {w basePC : ℕ} {p : Program realRAM 24} {rX1 rX2 : Fin 24}
    (h1 : rX1 ≠ gbOutPtr) (h2 : rX2 ≠ gbOutPtr)
    (hAt : CodeAt p basePC (rEmitSeg rX1 rX2))
    {outPtr : ℕ} {v1 v2 vy : ℝ} {x : Data realRAM 24}
    (hPC : basePC + 8 < 2 ^ w) (hPtrW : outPtr + 4 < 2 ^ w)
    (hPtr : x.regs gbOutPtr = .inl outPtr) (hOne : x.regs emOneW = .inl 1)
    (hX1 : x.regs rX1 = .inr v1) (hX2 : x.regs rX2 = .inr v2) (hY : x.regs emY = .inr vy) :
    ∃ y : Data realRAM 24,
      RRuns w p basePC (rEmitSeg rX1 rX2) x y 8 ∧
      y.regs gbOutPtr = .inl (outPtr + 4) ∧
      (∀ reg, reg ≠ gbOutPtr → y.regs reg = x.regs reg) ∧
      y.mem outPtr = .inr v1 ∧ y.mem (outPtr + 1) = .inr vy ∧
      y.mem (outPtr + 2) = .inr v2 ∧ y.mem (outPtr + 3) = .inr vy ∧
      (∀ a, (a < outPtr ∨ outPtr + 4 ≤ a) → y.mem a = x.mem a) := by
  have _ := h1
  have hs1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_store_real (x := x) hPtr (by omega) hX1)
  set s1 := x.write outPtr (.inr v1)
  have hA2 := codeAt_seq_right hAt
  have hs2 := RRuns.op (w := w) (codeAt_seq_left hA2) (by simp; omega)
    (eval_wordAdd (x := s1) (d := gbOutPtr) (a := gbOutPtr) (b := emOneW) hPtr hOne (by omega))
  set s2 := s1.set gbOutPtr (.inl (outPtr + 1))
  have hA3 := codeAt_seq_right hA2
  have hs3 := RRuns.op (w := w) (codeAt_seq_left hA3)
    (by simp; omega)
    (eval_store_real (x := s2) (a := gbOutPtr) (s := emY)
      (by simp +decide [s2, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [s2, s1, Data.set, Data.write, Function.update, hY]; rfl))
  set s3 := s2.write (outPtr + 1) (.inr vy)
  have hA4 := codeAt_seq_right hA3
  have hs4 := RRuns.op (w := w) (codeAt_seq_left hA4)
    (by simp; omega)
    (eval_wordAdd (x := s3) (d := gbOutPtr) (a := gbOutPtr) (b := emOneW)
      (by simp +decide [s3, s2, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s3, s2, s1, Data.write, Data.set, Function.update, hOne]; rfl) (by omega))
  set s4 := s3.set gbOutPtr (.inl (outPtr + 2))
  have hA5 := codeAt_seq_right hA4
  have hs5 := RRuns.op (w := w) (codeAt_seq_left hA5)
    (by simp; omega)
    (eval_store_real (x := s4) (a := gbOutPtr) (s := rX2)
      (by simp +decide [s4, Data.set, Function.update]; rfl) (by omega)
      (by simp only [s4, s3, s2, s1, Data.set, Data.write, Function.update, h2]
          exact hX2))
  set s5 := s4.write (outPtr + 2) (.inr v2)
  have hA6 := codeAt_seq_right hA5
  have hs6 := RRuns.op (w := w) (codeAt_seq_left hA6)
    (by simp; omega)
    (eval_wordAdd (x := s5) (d := gbOutPtr) (a := gbOutPtr) (b := emOneW)
      (by simp +decide [s5, s4, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s5, s4, s3, s2, s1, Data.write, Data.set, Function.update, hOne]; rfl)
      (by omega))
  set s6 := s5.set gbOutPtr (.inl (outPtr + 3))
  have hA7 := codeAt_seq_right hA6
  have hs7 := RRuns.op (w := w) (codeAt_seq_left hA7)
    (by simp; omega)
    (eval_store_real (x := s6) (a := gbOutPtr) (s := emY)
      (by simp +decide [s6, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [s6, s5, s4, s3, s2, s1, Data.set, Data.write, Function.update, hY]; rfl))
  set s7 := s6.write (outPtr + 3) (.inr vy)
  have hA8 := codeAt_seq_right hA7
  have hs8 := RRuns.op (w := w) hA8
    (by simp; omega)
    (eval_wordAdd (x := s7) (d := gbOutPtr) (a := gbOutPtr) (b := emOneW)
      (by simp +decide [s7, s6, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s7, s6, s5, s4, s3, s2, s1, Data.write, Data.set, Function.update, hOne]
          rfl) (by omega))
  set s8 := s7.set gbOutPtr (.inl (outPtr + 4))
  refine ⟨s8, hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq hs8)))))),
    by simp [s8, Data.set],
    fun reg hreg ↦ by simp [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Data.write, hreg],
    by simp [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Data.write, Function.update],
    by simp [s8, s7, s6, s5, s4, s3, Data.set, Data.write, Function.update],
    by simp [s8, s7, s6, s5, Data.set, Data.write, Function.update],
    by simp [s8, s7, Data.set, Data.write, Function.update],
    fun a ha ↦ by
      have hne0 : a ≠ outPtr := by rcases ha with h | h <;> omega
      have hne1 : a ≠ outPtr + 1 := by rcases ha with h | h <;> omega
      have hne2 : a ≠ outPtr + 2 := by rcases ha with h | h <;> omega
      have hne3 : a ≠ outPtr + 3 := by rcases ha with h | h <;> omega
      simp [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Data.write, Function.update,
        hne0, hne1, hne2, hne3]⟩

theorem rEmitRowSegs_spec {w basePC : ℕ} {p : Program realRAM 24}
    {ε yQ : ℚ} (hε0 : 0 < (ε : ℝ)) (hε4 : (ε : ℝ) ≤ 1 / 4)
    {rowMul : ℕ} {rLen : Fin 24}
    (hRow : rowMul = 2 ∨ rowMul = 3 ∨ rowMul = 4) (hrLen : 16 ≤ rLen.val)
    (hrLenOut : rLen ≠ gbOutPtr)
    (hAt : CodeAt p basePC (rEmitRowSegs ε yQ rowMul rLen))
    {n X outStart : ℕ} {R : List ℕ} {x : Data realRAM 24}
    (hpw : R.Pairwise (· < ·)) (hB : ∀ a ∈ R, 1 ≤ a ∧ a ≤ X)
    (hRle : R.length ≤ n) (hDisj : rowMul * n + 1 + R.length ≤ outStart)
    (hW : basePC + outStart + 4 * (R.length + 1) + 100 < 2 ^ w)
    (hN : x.regs gbN = .inl n) (hX : x.regs gbX = .inr (X : ℝ))
    (hLen : x.regs rLen = .inl R.length) (hOut : x.regs gbOutPtr = .inl outStart)
    (hMem : ∀ (t : ℕ) (ht : t < R.length), x.mem (rowMul * n + 1 + t) = .inr (R[t]'ht : ℝ)) :
    let segs := rowAvoidSegs (ε : ℝ) hε0 hε4 X (yQ : ℝ) R hpw hB
    ∃ y : Data realRAM 24,
      RRuns w p basePC (rEmitRowSegs ε yQ rowMul rLen) x y (15 * R.length + 20) ∧
      y.regs gbOutPtr = .inl (outStart + 4 * (R.length + 1)) ∧
      SegsAtMem y.mem outStart segs ∧
      (∀ a, (a < outStart ∨ outStart + 4 * (R.length + 1) ≤ a) → y.mem a = x.mem a) ∧
      (∀ reg : Fin 24, 16 ≤ reg.val → reg ≠ gbOutPtr → y.regs reg = x.regs reg) := by
  intro segs
  have hrm4 : rowMul ≤ 4 := by rcases hRow with rfl | rfl | rfl <;> omega
  have hrm2 : 2 ≤ rowMul := by rcases hRow with rfl | rfl | rfl <;> omega
  have hn_le : n ≤ rowMul * n := by nlinarith
  have hInitAt : CodeAt p basePC (rEmitInit ε yQ rowMul) := codeAt_seq_left hAt
  have hRest1 := codeAt_seq_right hAt
  have hLoopAt : CodeAt p (basePC + 10) (rEmitLoop rLen) := by
    simpa only [rEmitInit_size] using codeAt_seq_left hRest1
  have hTailAt : CodeAt p (basePC + 26) (rEmitSeg emLeft emRightEnd) := by
    have h := codeAt_seq_right hRest1
    simpa only [rEmitInit_size, rEmitLoop_size, rSeqList_singleton,
      show basePC + 10 + 16 = basePC + 26 by omega] using h
  have hLoopPC : basePC + 10 + (rEmitLoop rLen).size < 2 ^ w := by rw [rEmitLoop_size]; omega
  -- Init (10 instructions).
  have h1 := RRuns.op (w := w) (codeAt_seq_left hInitAt) (by omega)
    (eval_constW (x := x) (d := emOneW) (k := 1) (by omega))
  set s1 := x.set emOneW (.inl 1)
  have hI2 := codeAt_seq_right hInitAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hI2) (by simp; omega)
    (eval_constW (x := s1) (d := emK) (k := rowMul) (by omega))
  set s2 := s1.set emK (.inl rowMul)
  have hI3 := codeAt_seq_right hI2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hI3) (by simp; omega)
    (eval_wordMul (x := s2) (d := emBase) (a := emK) (b := gbN)
      (by simp +decide [s2, Data.set, Function.update]; rfl)
      (by simp +decide [s2, s1, Data.set, Function.update, hN]; rfl)
      (by omega) (by omega) (by omega))
  set s3 := s2.set emBase (.inl (rowMul * n))
  have hI4 := codeAt_seq_right hI3
  have h4 := RRuns.op (w := w) (codeAt_seq_left hI4)
    (by simp; omega)
    (eval_wordAdd (x := s3) (d := emBase) (a := emBase) (b := emOneW)
      (by simp +decide [s3, Data.set, Function.update]; rfl)
      (by simp +decide [s3, s2, s1, Data.set, Function.update]; rfl) (by omega))
  set s4 := s3.set emBase (.inl (rowMul * n + 1))
  have hI5 := codeAt_seq_right hI4
  have h5 := RRuns.op (w := w) (codeAt_seq_left hI5)
    (by simp; omega)
    (by simpa using eval_constQ (w := w) (x := s4) (d := emLeft) (q := -1))
  set s5 := s4.set emLeft (.inr (-1))
  have hI6 := codeAt_seq_right hI5
  have h6 := RRuns.op (w := w) (codeAt_seq_left hI6)
    (by simp; omega)
    (eval_constQ (w := w) (x := s5) (d := emEps) (q := ε))
  set s6 := s5.set emEps (.inr (ε : ℝ))
  have hI7 := codeAt_seq_right hI6
  have h7 := RRuns.op (w := w) (codeAt_seq_left hI7)
    (by simp; omega)
    (eval_constQ (w := w) (x := s6) (d := emY) (q := yQ))
  set s7 := s6.set emY (.inr (yQ : ℝ))
  have hI8 := codeAt_seq_right hI7
  have h8 := RRuns.op (w := w) (codeAt_seq_left hI8)
    (by simp; omega)
    (by simpa using eval_constQ (w := w) (x := s7) (d := emTwoR) (q := 2))
  set s8 := s7.set emTwoR (.inr 2)
  have hI9 := codeAt_seq_right hI8
  have h9 := RRuns.op (w := w) (codeAt_seq_left hI9)
    (by simp; omega)
    (eval_add (x := s8) (d := emRightEnd) (a := gbX) (b := emTwoR)
      (by simp +decide [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update, hX]; rfl)
      (by simp +decide [s8, Data.set, Function.update]; rfl))
  set s9 := s8.set emRightEnd (.inr ((X : ℝ) + 2))
  have hI10 := codeAt_seq_right hI9
  have h10 := RRuns.op (w := w) hI10
    (by simp; omega)
    (eval_constW (x := s9) (d := emI) (k := 0) (by omega))
  set x1 := s9.set emI (.inl 0)
  have hRInit : RRuns w p basePC (rEmitInit ε yQ rowMul) x x1 10 :=
    h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq h10))))))))
  have hx1Regs : ∀ reg : Fin 24, 16 ≤ reg.val → x1.regs reg = x.regs reg := by
    intro reg hreg
    have hnot : reg ∉ [emI, emRightEnd, emTwoR, emY, emEps, emLeft, emBase, emK, emOneW] := by
      intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hnot
    simp [x1, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update,
      c1, c2, c3, c4, c5, c6, c7, c8, c9]
  obtain ⟨hSegsI, hSegLast⟩ := rowAvoidSegs_getElem (ε : ℝ) hε0 hε4 X (yQ : ℝ) R hpw hB
  -- Loop emits segments `0 .. R.length - 1`.
  have hLoop : ∀ (rem i : ℕ) (z : Data realRAM 24) (hi : i + rem = R.length),
      let leftX : ℝ := if h0 : i = 0 then -1 else (R[i - 1]'(by omega) : ℝ) + (ε : ℝ)
      z.regs emBase = .inl (rowMul * n + 1) → z.regs emOneW = .inl 1 →
      z.regs emEps = .inr (ε : ℝ) → z.regs emY = .inr (yQ : ℝ) →
      z.regs emRightEnd = .inr ((X : ℝ) + 2) →
      z.regs emLeft = .inr leftX → z.regs emI = .inl i →
      z.regs rLen = .inl R.length → z.regs gbOutPtr = .inl (outStart + 4 * i) →
      (∀ (t : ℕ) (ht : t < R.length), z.mem (rowMul * n + 1 + t) = .inr (R[t]'ht : ℝ)) →
      (∀ a, (a < outStart ∨ outStart + 4 * i ≤ a) → z.mem a = x.mem a) →
      (∀ reg : Fin 24, 16 ≤ reg.val → reg ≠ gbOutPtr → z.regs reg = x.regs reg) →
      ∃ y : Data realRAM 24,
        RRuns w p (basePC + 10) (rEmitLoop rLen) z y (15 * rem + 2) ∧
        y.regs emOneW = .inl 1 ∧ y.regs emY = .inr (yQ : ℝ) ∧
        y.regs emRightEnd = .inr ((X : ℝ) + 2) ∧
        y.regs emLeft = .inr (if h0 : R.length = 0 then -1
          else (R[R.length - 1]'(by omega) : ℝ) + (ε : ℝ)) ∧
        y.regs gbOutPtr = .inl (outStart + 4 * R.length) ∧
        (∀ (k : ℕ), i ≤ k → (hk : k < R.length) →
          y.mem (outStart + 4 * k) = .inr ((segs[k]'(by rw [rowAvoidSegs_length]; omega)).p 0) ∧
          y.mem (outStart + 4 * k + 1) = .inr ((segs[k]'(by rw [rowAvoidSegs_length]; omega)).p 1) ∧
          y.mem (outStart + 4 * k + 2) = .inr ((segs[k]'(by rw [rowAvoidSegs_length]; omega)).q 0) ∧
          y.mem (outStart + 4 * k + 3) =
            .inr ((segs[k]'(by rw [rowAvoidSegs_length]; omega)).q 1)) ∧
        (∀ a, (a < outStart + 4 * i ∨ outStart + 4 * R.length ≤ a) → y.mem a = z.mem a) ∧
        (∀ reg : Fin 24, 16 ≤ reg.val → reg ≠ gbOutPtr → y.regs reg = x.regs reg) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi leftX _ hzO _ hzY hzRE hzL hzI hzLen hzOut _ _ hzRegs
      have hieq : i = R.length := by omega
      subst hieq
      have hc := eval_cWordLt (w := w) hzI hzLen (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, RRuns.while_false hLoopAt hLoopPC hc, hzO, hzY, hzRE, hzL, hzOut,
        fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, hzRegs⟩
    | succ rem ih =>
      intro i z hi leftX hzB hzO hzE hzY hzRE hzL hzI hzLen hzOut hzMem hzOutP hzRegs
      have hilt : i < R.length := by omega
      have hc := eval_cWordLt (w := w) hzI hzLen (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB : CodeAt p (basePC + 12) rEmitLoopBody := codeAt_while_body hLoopAt
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordAdd (x := z) (d := emAddr) hzB hzI (by omega))
      set z1 := z.set emAddr (.inl (rowMul * n + 1 + i))
      have hB2 := codeAt_seq_right hB
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
        (eval_load_real (x := z1) (d := emV)
          (by simp +decide [z1, Data.set, Function.update]; rfl) (by omega)
          (by simpa [z1, Data.set] using hzMem i hilt))
      set z2 := z1.set emV (.inr (R[i]'hilt : ℝ))
      have hB3 := codeAt_seq_right hB2
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp; omega)
        (eval_sub (x := z2) (d := emRight) (a := emV) (b := emEps)
          (by simp +decide [z2, Data.set, Function.update]; rfl)
          (by simp +decide [z2, z1, Data.set, Function.update, hzE]; rfl))
      set z3 := z2.set emRight (.inr ((R[i]'hilt : ℝ) - (ε : ℝ)))
      have hB4 := codeAt_seq_right hB3
      obtain ⟨z4, hs4, hz4Ptr, hz4Regs, hz4m0, hz4m1, hz4m2, hz4m3, hz4mOut⟩ :=
        rEmitSeg_spec (w := w) (x := z3) (outPtr := outStart + 4 * i)
          (v1 := leftX) (v2 := (R[i]'hilt : ℝ) - (ε : ℝ)) (vy := (yQ : ℝ))
          (by decide) (by decide) (codeAt_seq_left hB4)
          (by simp; omega) (by omega)
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzOut])
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzO])
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzL])
          (by simp +decide [z3, Data.set, Function.update])
          (by simp +decide [z3, z2, z1, Data.set, Function.update, hzY])
      have hB5 := codeAt_seq_right hB4
      have hs5 := RRuns.op (w := w) (codeAt_seq_left hB5)
        (by rw [rEmitSeg_size]; simp; omega)
        (eval_add (x := z4) (d := emLeft) (a := emV) (b := emEps)
          (by rw [hz4Regs emV (by decide)]; simp +decide [z3, z2, Data.set, Function.update]; rfl)
          (by rw [hz4Regs emEps (by decide)]
              simp +decide [z3, z2, z1, Data.set, Function.update, hzE]; rfl))
      set z5 := z4.set emLeft (.inr ((R[i]'hilt : ℝ) + (ε : ℝ)))
      have hB6 := codeAt_seq_right hB5
      have hs6 := RRuns.op (w := w) hB6
        (by rw [rEmitSeg_size]; simp; omega)
        (eval_wordAdd (x := z5) (d := emI) (a := emI) (b := emOneW)
          (by simp +decide [z5, Data.set, Function.update, hz4Regs emI (by decide),
            z3, z2, z1, hzI]; rfl)
          (by simp +decide [z5, Data.set, Function.update, hz4Regs emOneW (by decide),
            z3, z2, z1, hzO]; rfl) (by omega))
      set z6 := z5.set emI (.inl (i + 1))
      have hz6Regs : ∀ reg : Fin 24, 16 ≤ reg.val → reg ≠ gbOutPtr → z6.regs reg = x.regs reg := by
        intro reg hreg hneOut
        have c1 : reg ≠ emI := fun h ↦ by rw [h] at hreg; simp at hreg
        have c2 : reg ≠ emLeft := fun h ↦ by rw [h] at hreg; simp at hreg
        have c3 : reg ≠ emRight := fun h ↦ by rw [h] at hreg; simp at hreg
        have c4 : reg ≠ emV := fun h ↦ by rw [h] at hreg; simp at hreg
        have c5 : reg ≠ emAddr := fun h ↦ by rw [h] at hreg; simp at hreg
        simp only [z6, z5, Data.set, Function.update, c1, c2]
        rw [hz4Regs reg hneOut]
        simp only [z3, z2, z1, Data.set, Function.update, c3, c4, c5]
        exact hzRegs reg hreg hneOut
      have hz6Mem : ∀ (t : ℕ) (ht : t < R.length),
          z6.mem (rowMul * n + 1 + t) = .inr (R[t]'ht : ℝ) := by
        intro t ht
        have hlt : rowMul * n + 1 + t < outStart + 4 * i := by omega
        simp only [z6, z5, Data.set]
        rw [hz4mOut _ (Or.inl hlt)]
        exact hzMem t ht
      have hz6OutP : ∀ a, (a < outStart ∨ outStart + 4 * (i + 1) ≤ a) → z6.mem a = x.mem a := by
        intro a ha
        simp only [z6, z5, Data.set]
        rw [hz4mOut a (by rcases ha with h | h <;> [left; right] <;> omega)]
        exact hzOutP a (by rcases ha with h | h <;> [left; right] <;> omega)
      obtain ⟨y, hRR, hyO, hyY, hyRE, hyL, hyOut, hySegs, hyPres, hyRegs⟩ :=
        ih (i + 1) z6 (by omega)
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Regs emBase (by decide),
            z3, z2, z1, hzB])
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Regs emOneW (by decide),
            z3, z2, z1, hzO])
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Regs emEps (by decide),
            z3, z2, z1, hzE])
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Regs emY (by decide),
            z3, z2, z1, hzY])
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Regs emRightEnd (by decide),
            z3, z2, z1, hzRE])
          (by simp +decide [z6, z5, Data.set, Function.update])
          (by simp +decide [z6, Data.set, Function.update])
          ((hz6Regs rLen hrLen hrLenOut).trans hLen)
          (by simp +decide [z6, z5, Data.set, Function.update, hz4Ptr,
            show outStart + 4 * i + 4 = outStart + 4 * (i + 1) by omega])
          hz6Mem hz6OutP hz6Regs
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      refine ⟨y, ?_, hyO, hyY, hyRE, hyL, hyOut, fun k hk1 hk2 ↦ ?_, fun a ha ↦ ?_, hyRegs⟩
      · have hrun := RRuns.while_step hLoopAt hLoopPC hc hbody hRR
        exact (show 1 + (1 + (1 + (8 + (1 + 1)))) + 2 + (15 * rem + 2) =
          15 * (rem + 1) + 2 by omega) ▸ hrun
      · by_cases hki : k = i
        · subst hki
          obtain ⟨hp0, hp1, hq0, hq1⟩ := hSegsI k hk2
          rw [hp0, hp1, hq0, hq1]
          have hP0 := hyPres (outStart + 4 * k) (Or.inl (by omega))
          have hP1 := hyPres (outStart + 4 * k + 1) (Or.inl (by omega))
          have hP2 := hyPres (outStart + 4 * k + 2) (Or.inl (by omega))
          have hP3 := hyPres (outStart + 4 * k + 3) (Or.inl (by omega))
          exact ⟨by rw [hP0]; simp only [z6, z5, Data.set]; exact hz4m0,
            by simpa [z6, z5, Data.set, hz4m1] using hP1,
            by simpa [z6, z5, Data.set, hz4m2] using hP2,
            by simpa [z6, z5, Data.set, hz4m3] using hP3⟩
        · exact hySegs k (by omega) hk2
      · rw [hyPres a (by rcases ha with h | h <;> [left; right] <;> omega)]
        exact hz4mOut a (by rcases ha with h | h <;> [left; right] <;> omega)
  obtain ⟨x2, hRL, hx2O, hx2Y, hx2RE, hx2L, hx2Out, hx2Segs, hx2Pres, hx2Regs⟩ :=
    hLoop R.length 0 x1 (by omega)
      (by simp +decide [x1, s9, s8, s7, s6, s5, s4, Data.set, Function.update])
      (by simp +decide [x1, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update])
      (by simp +decide [x1, s9, s8, s7, s6, Data.set, Function.update])
      (by simp +decide [x1, s9, s8, s7, Data.set, Function.update])
      (by simp +decide [x1, s9, Data.set, Function.update])
      (by simp +decide [x1, s9, s8, s7, s6, s5, Data.set, Function.update])
      (by simp +decide [x1, Data.set, Function.update])
      ((hx1Regs rLen hrLen).trans hLen)
      (by simpa using (hx1Regs gbOutPtr (by decide)).trans hOut)
      hMem (fun _ _ ↦ rfl) (fun reg hreg _ ↦ hx1Regs reg hreg)
  -- Final segment (`rEmitSeg emLeft emRightEnd`).
  obtain ⟨y, hRT, hyOut, hyRegs, hym0, hym1, hym2, hym3, hymOut⟩ :=
    rEmitSeg_spec (w := w) (x := x2) (outPtr := outStart + 4 * R.length)
      (by decide) (by decide) hTailAt (by omega) (by omega)
      hx2Out hx2O hx2L hx2RE hx2Y
  have hRL' : RRuns w p (basePC + (rEmitInit ε yQ rowMul).size) (rEmitLoop rLen) x1 x2
      (15 * R.length + 2) := by
    simpa only [rEmitInit_size] using hRL
  have hRT' : RRuns w p (basePC + (rEmitInit ε yQ rowMul).size + (rEmitLoop rLen).size)
      (rEmitSeg emLeft emRightEnd) x2 y 8 := by
    simpa only [rEmitInit_size, rEmitLoop_size,
      show basePC + 10 + 16 = basePC + 26 by omega] using hRT
  refine ⟨y,
    (show 10 + (15 * R.length + 2 + 8) = 15 * R.length + 20 by omega) ▸
      hRInit.seq (hRL'.seq hRT'),
    by simpa only [show outStart + 4 * R.length + 4 = outStart + 4 * (R.length + 1) by omega]
      using hyOut,
    fun k hk ↦ ?_,
    fun a ha ↦ ?_,
    fun reg hreg hne ↦ (hyRegs reg hne).trans (hx2Regs reg hreg hne)⟩
  · have hlenS : segs.length = R.length + 1 := rowAvoidSegs_length _ _ _ _ _ _ _ _
    by_cases hkR : k < R.length
    · obtain ⟨e0, e1, e2, e3⟩ := hx2Segs k (Nat.zero_le _) hkR
      exact ⟨by rw [hymOut _ (Or.inl (by omega)), e0],
        by rw [hymOut _ (Or.inl (by omega)), e1],
        by rw [hymOut _ (Or.inl (by omega)), e2],
        by rw [hymOut _ (Or.inl (by omega)), e3]⟩
    · have hkeq : k = R.length := by omega
      subst hkeq
      obtain ⟨lp0, lp1, lq0, lq1⟩ := hSegLast
      exact ⟨by rw [lp0, hym0], by rw [lp1, hym1], by rw [lq0, hym2], by rw [lq1, hym3]⟩
  · rw [hymOut a (by rcases ha with h | h <;> [left; right] <;> omega)]
    exact hx2Pres a (by rcases ha with h | h <;> [left; right] <;> omega)

end Papers.arxiv_2604_23330

end
