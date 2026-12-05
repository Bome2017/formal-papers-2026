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
public import Papers.arxiv_2604_23330.RealRAMCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified `O(n log n)` Real-RAM Bottom-Up Mergesort (`RealRAMSort`)

Implements and verifies bottom-up iterative mergesort `rMergeSort` on
`Cslib.GenericRAM.Algebraic.real` using 16 working registers (`0..15` inside a 24-register
machine, preserving caller registers `16..23`) and `O(n)` scratch memory, running in
`≤ (40 * n + 13) * Nat.clog 2 n + 5` instructions.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Verified `O(n log n)` Bottom-Up Real-RAM Mergesort (`rMergeSort`) -/

/-- Mergesort input-array base address register (`0`). -/
abbrev msBase : Fin 24 := 0
/-- Mergesort scratch-buffer base address register (`1`). -/
abbrev msTmp : Fin 24 := 1
/-- Mergesort array length register (`2`). -/
abbrev msN : Fin 24 := 2
/-- Mergesort current run-width register (`3`). -/
abbrev msW : Fin 24 := 3
/-- Mergesort left-run start index register (`4`). -/
abbrev msL : Fin 24 := 4
/-- Mergesort midpoint index register (`5`). -/
abbrev msM : Fin 24 := 5
/-- Mergesort right-run end index register (`6`). -/
abbrev msR : Fin 24 := 6
/-- Mergesort left-cursor register (`7`). -/
abbrev msI : Fin 24 := 7
/-- Mergesort right-cursor register (`8`). -/
abbrev msJ : Fin 24 := 8
/-- Mergesort output-cursor register (`9`). -/
abbrev msK : Fin 24 := 9
/-- Mergesort left-element value register (`10`). -/
abbrev msVi : Fin 24 := 10
/-- Mergesort right-element value register (`11`). -/
abbrev msVj : Fin 24 := 11
/-- Mergesort primary address scratch register (`12`). -/
abbrev msA1 : Fin 24 := 12
/-- Mergesort secondary address scratch register (`13`). -/
abbrev msA2 : Fin 24 := 13
/-- Mergesort constant-`1` register (`14`). -/
abbrev msOne : Fin 24 := 14
/-- Mergesort constant-`2` register (`15`). -/
abbrev msTwo : Fin 24 := 15

/-- Slice `f lo, f (lo + 1), ..., f (hi - 1)` as a `List ℝ`. -/
@[expose] def sliceList (f : ℕ → ℝ) (lo hi : ℕ) : List ℝ :=
  (List.range (hi - lo)).map fun t ↦ f (lo + t)

@[simp] theorem sliceList_length (f : ℕ → ℝ) (lo hi : ℕ) :
    (sliceList f lo hi).length = hi - lo := by simp [sliceList]

theorem sliceList_getElem (f : ℕ → ℝ) {lo hi t : ℕ} (ht : t < (sliceList f lo hi).length) :
    (sliceList f lo hi)[t]'ht = f (lo + t) := by simp [sliceList]

theorem sliceList_eq_map_range (f : ℕ → ℝ) (lo hi : ℕ) :
    sliceList f lo hi = (List.range (hi - lo)).map (fun t ↦ f (lo + t)) := rfl

private theorem sliceList_nil (f : ℕ → ℝ) (a : ℕ) : sliceList f a a = [] := by
  simp [sliceList]

private theorem sliceList_cons (f : ℕ → ℝ) {lo hi : ℕ} (h : lo < hi) :
    sliceList f lo hi = f lo :: sliceList f (lo + 1) hi := by
  have hd : hi - lo = (hi - (lo + 1)) + 1 := by omega
  simp only [sliceList, hd]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp [Nat.add_assoc, Nat.add_comm 1 t]

private theorem sliceList_append (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceList f a b ++ sliceList f b c = sliceList f a c := by
  have haux : ∀ d a, a + d ≤ c →
      sliceList f a (a + d) ++ sliceList f (a + d) c = sliceList f a c := by
    intro d
    induction d with
    | zero => intro a _; simp [sliceList_nil]
    | succ d ihd =>
      intro a hac
      rw [sliceList_cons f (by omega : a < a + (d + 1)), sliceList_cons f (by omega : a < c),
        List.cons_append]
      congr 1
      have h1 := ihd (a + 1) (by omega)
      rwa [show a + 1 + d = a + (d + 1) by omega] at h1
  have := haux (b - a) a (by omega)
  rwa [show a + (b - a) = b by omega] at this

private theorem sliceList_pairwise_iff (f : ℕ → ℝ) {lo hi : ℕ} :
    (sliceList f lo hi).Pairwise (· ≤ ·) ↔
      ∀ i j, lo ≤ i → i < j → j < hi → f i ≤ f j := by
  rw [sliceList, List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h i j h1 h2 h3
    have h' := h (i - lo) (j - lo) (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_range] at h'
    rwa [show lo + (i - lo) = i by omega, show lo + (j - lo) = j by omega] at h'
  · intro h a b ha hb hab
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range]
    exact h (lo + a) (lo + b) (by omega) (by omega) (by omega)

private def rMergeRunInnerBr : RCode 24 :=
  .branch (cRealLt msVj msVi)
    (rSeqList [rWordAdd msA1 msTmp msK, rStore msA1 msVj,
      rWordAdd msJ msJ msOne, rWordAdd msK msK msOne])
    (rSeqList [rWordAdd msA1 msTmp msK, rStore msA1 msVi,
      rWordAdd msI msI msOne, rWordAdd msK msK msOne])

private def rMergeRunBody1 : RCode 24 :=
  .branch (cWordLt msJ msR)
    (rSeqList [
      rWordAdd msA1 msBase msI, rLoad msVi msA1,
      rWordAdd msA2 msBase msJ, rLoad msVj msA2,
      rMergeRunInnerBr])
    (rSeqList [
      rWordAdd msA1 msBase msI, rLoad msVi msA1,
      rWordAdd msA2 msTmp msK, rStore msA2 msVi,
      rWordAdd msI msI msOne, rWordAdd msK msK msOne])

private def rMergeRunLoop1 : RCode 24 := .whileLoop (cWordLt msI msM) rMergeRunBody1

private def rMergeRunLoop2 : RCode 24 :=
  .whileLoop (cWordLt msJ msR)
    (rSeqList [
      rWordAdd msA1 msBase msJ, rLoad msVj msA1,
      rWordAdd msA2 msTmp msK, rStore msA2 msVj,
      rWordAdd msJ msJ msOne, rWordAdd msK msK msOne])

/-- Merge two adjacent sorted runs `[msL, msM)` and `[msM, msR)` from `msBase` into `msTmp`. -/
def rMergeRun : RCode 24 :=
  rSeqList [rCopy msI msL, rCopy msJ msM, rCopy msK msL, rMergeRunLoop1, rMergeRunLoop2]

private def rMergePassBody : RCode 24 :=
  rSeqList [
    rWordAdd msM msL msW,
    .branch (cWordLt msN msM) (rCopy msM msN) .skip,
    rWordAdd msR msM msW,
    .branch (cWordLt msN msR) (rCopy msR msN) .skip,
    rMergeRun,
    rCopy msL msR]

private def rMergePassLoop : RCode 24 := .whileLoop (cWordLt msL msN) rMergePassBody

/-- Single bottom-up merge pass of run-width `msW`, writing merged runs to `msTmp` and copying back
to `msBase`. -/
def rMergePass : RCode 24 :=
  rSeqList [
    rConstW msL 0,
    rMergePassLoop,
    rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne]

private def rMergeSortLoop : RCode 24 :=
  .whileLoop (cWordLt msW msN) (.seq rMergePass (rWordMul msW msW msTwo))

/-- Bottom-up `O(n log n)` real-RAM mergesort on `mem[base .. base + n - 1]` using scratch buffer
`mem[tmp .. tmp + n - 1]`. Expects `msBase = .inl base`, `msTmp = .inl tmp`, `msN = .inl n`. -/
def rMergeSort : RCode 24 :=
  rSeqList [rConstW msOne 1, rConstW msTwo 2, rConstW msW 1, rMergeSortLoop]

private theorem rMergeRunInnerBr_size : rMergeRunInnerBr.size = 10 := rfl
private theorem rMergeRunBody1_size : rMergeRunBody1.size = 22 := rfl
private theorem rMergeRunLoop1_size : rMergeRunLoop1.size = 25 := rfl
private theorem rMergeRunLoop2_size : rMergeRunLoop2.size = 9 := rfl
private theorem rMergeRun_size : rMergeRun.size = 37 := rfl
private theorem rMergePassBody_size : rMergePassBody.size = 46 := rfl
private theorem rMergePassLoop_size : rMergePassLoop.size = 49 := rfl
private theorem rCopyRange_ms_size :
    (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne).size = 9 := rCopyRange_size ..
private theorem rMergePass_size : rMergePass.size = 59 := by
  simp [rMergePass, rMergePassLoop_size, rCopyRange_ms_size]
private theorem rMergeSortLoop_size : rMergeSortLoop.size = 63 := by
  simp [rMergeSortLoop, rMergePass_size]
theorem rMergeSort_size : rMergeSort.size = 66 := by
  simp [rMergeSort, rMergeSortLoop_size]

private theorem rMergeRun_spec {w basePC : ℕ} {p : Program realRAM 24}
    (hAt : CodeAt p basePC rMergeRun) (hPC : basePC + rMergeRun.size < 2 ^ w)
    {baseAddr tmpAddr n l m hi : ℕ} {f : ℕ → ℝ} {x : Data realRAM 24}
    (hlm : l ≤ m) (hmhi : m ≤ hi) (hhin : hi ≤ n)
    (hBaseW : baseAddr + n < 2 ^ w) (hTmpW : tmpAddr + n < 2 ^ w)
    (hDisj : baseAddr + n ≤ tmpAddr ∨ tmpAddr + n ≤ baseAddr)
    (hBase : x.regs msBase = .inl baseAddr) (hTmp : x.regs msTmp = .inl tmpAddr)
    (hL : x.regs msL = .inl l) (hM : x.regs msM = .inl m) (hR : x.regs msR = .inl hi)
    (hOne : x.regs msOne = .inl 1)
    (hMem : ∀ t, l ≤ t → t < hi → x.mem (baseAddr + t) = .inr (f t))
    (hSortL : ∀ i j, l ≤ i → i < j → j < m → f i ≤ f j)
    (hSortR : ∀ i j, m ≤ i → i < j → j < hi → f i ≤ f j) :
    ∃ (y : Data realRAM 24) (out : List ℝ) (steps : ℕ),
      RRuns w p basePC rMergeRun x y steps ∧
      steps ≤ 15 * (hi - l) + 7 ∧
      out.length = hi - l ∧
      out.Pairwise (· ≤ ·) ∧
      out.Perm (sliceList f l hi) ∧
      (∀ t (ht : t < out.length), y.mem (tmpAddr + l + t) = .inr out[t]) ∧
      (∀ a, (a < tmpAddr + l ∨ tmpAddr + hi ≤ a) → y.mem a = x.mem a) ∧
      (∀ reg : Fin 24, reg ∉ [msI, msJ, msK, msVi, msVj, msA1, msA2] →
        y.regs reg = x.regs reg) := by
  have hPC37 : basePC + 37 < 2 ^ w := rMergeRun_size ▸ hPC
  have h1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_copy_word (d := msI) hL (by omega))
  set x1 := x.set msI (.inl l)
  have hAt2 := codeAt_seq_right hAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hAt2) (by simp; omega)
    (eval_copy_word (x := x1) (d :=
      msJ) (by simp +decide [x1, Data.set, Function.update, hM]; rfl) (by omega))
  set x2 := x1.set msJ (.inl m)
  have hAt3 := codeAt_seq_right hAt2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hAt3) (by simp; omega)
    (eval_copy_word (x := x2) (d :=
      msK) (by simp +decide [x2, x1, Data.set, Function.update, hL]; rfl) (by omega))
  set x3 := x2.set msK (.inl l)
  have hAt4 : CodeAt p (basePC + 3) (.seq rMergeRunLoop1 rMergeRunLoop2) := by
    simpa [Nat.add_assoc, rSeqList_cons_cons, rSeqList_singleton] using codeAt_seq_right hAt3
  have hLoop1At : CodeAt p (basePC + 3) rMergeRunLoop1 := codeAt_seq_left hAt4
  have hLoop2At : CodeAt p (basePC + 28) rMergeRunLoop2 := by
    have h := codeAt_seq_right hAt4
    rwa [rMergeRunLoop1_size, show basePC + 3 + 25 = basePC + 28 by omega] at h
  have hL1_pc : basePC + 3 + rMergeRunLoop1.size < 2 ^ w := by rw [rMergeRunLoop1_size]; omega
  have hL2_pc : basePC + 28 + rMergeRunLoop2.size < 2 ^ w := by rw [rMergeRunLoop2_size]; omega
  let MergeInv (z : Data realRAM 24) (i j : ℕ) (out : List ℝ) : Prop :=
    l ≤ i ∧ i ≤ m ∧ m ≤ j ∧ j ≤ hi ∧
    out.length = (i - l) + (j - m) ∧
    out.Pairwise (· ≤ ·) ∧
    (∀ v ∈ out, (∀ t, i ≤ t → t < m → v ≤ f t) ∧ (∀ t, j ≤ t → t < hi → v ≤ f t)) ∧
    (out ++ sliceList f i m ++ sliceList f j hi).Perm (sliceList f l hi) ∧
    z.regs msI = .inl i ∧ z.regs msJ = .inl j ∧ z.regs msK = .inl (l + out.length) ∧
    (∀ t (ht : t < out.length), z.mem (tmpAddr + l + t) = .inr (out[t]'ht)) ∧
    (∀ a, (a < tmpAddr + l ∨ tmpAddr + l + out.length ≤ a) → z.mem a = x.mem a) ∧
    (∀ reg : Fin 24, reg ∉ [msI, msJ, msK, msVi, msVj, msA1, msA2] → z.regs reg = x.regs reg)
  have hreg_keep : ∀ z i j out, MergeInv z i j out →
      z.regs msBase = .inl baseAddr ∧ z.regs msTmp = .inl tmpAddr ∧
      z.regs msM = .inl m ∧ z.regs msR = .inl hi ∧ z.regs msOne = .inl 1 := fun z i j out hInv ↦
    ⟨(hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 msBase (by decide)).trans hBase,
     (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 msTmp (by decide)).trans hTmp,
     (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 msM (by decide)).trans hM,
     (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 msR (by decide)).trans hR,
     (hInv.2.2.2.2.2.2.2.2.2.2.2.2.2 msOne (by decide)).trans hOne⟩
  have hmem_base : ∀ z i j out, MergeInv z i j out →
      ∀ t, l ≤ t → t < hi → z.mem (baseAddr + t) = .inr (f t) := by
    intro z i j out hInv t ht1 ht2
    have hdisjA : baseAddr + t < tmpAddr + l ∨ tmpAddr + l + out.length ≤ baseAddr + t := by
      rcases hDisj with h | h <;> [left; right] <;> omega
    rw [hInv.2.2.2.2.2.2.2.2.2.2.2.2.1 (baseAddr + t) hdisjA]
    exact hMem t ht1 ht2
  have hstep_takeI : ∀ z i j out, MergeInv z i j out → i < m →
      (j = hi ∨ f i ≤ f j) →
      ∀ v1 v2 a1 a2,
        MergeInv (((((z.set msA1 a1).set msVi v1).set msA2 a2).set msVj v2).write
          (tmpAddr + (l + out.length)) (.inr (f i)) |>.set msI (.inl (i + 1))
          |>.set msK (.inl (l + out.length + 1))) (i + 1) j (out ++ [f i]) := by
    intro z i j out hInv him hj_ok v1 v2 a1 a2
    obtain ⟨hli, him', hmj, hjhi, hlen, hpw, hle, hperm, hzI, hzJ, hzK, hzOut, hzPres, hzRegs⟩ :=
      hInv
    refine ⟨by omega, by omega, hmj, hjhi, by simp [hlen]; omega, ?_, ?_, ?_,
      by simp +decide [Data.set, Function.update, Data.write],
      by simp +decide [Data.set, Function.update, Data.write, hzJ],
      by simp +decide [Data.set, Function.update, Data.write, List.length_append, Nat.add_assoc],
      fun t ht ↦ ?_, fun a ha ↦ ?_, fun reg hreg ↦ ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun u hu v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv; exact (hle u hu).1 i le_rfl him⟩
    · intro u hu
      rcases List.mem_append.1 hu with hm' | hs
      · exact ⟨fun t ht1 ht2 ↦ (hle u hm').1 t (by omega) ht2, (hle u hm').2⟩
      · simp only [List.mem_singleton] at hs; subst hs
        refine ⟨fun t ht1 ht2 ↦ hSortL i t hli (by omega) ht2, fun t ht1 ht2 ↦ ?_⟩
        rcases hj_ok with rfl | hle_ij
        · omega
        · by_cases htj : t = j
          · subst htj; exact hle_ij
          · exact hle_ij.trans (hSortR j t hmj (by omega) ht2)
    · have hcons : sliceList f i m = f i :: sliceList f (i + 1) m := sliceList_cons f him
      have heq : out ++ [f i] ++ sliceList f (i + 1) m ++ sliceList f j hi =
          out ++ sliceList f i m ++ sliceList f j hi := by rw [hcons]; simp [List.append_assoc]
      rw [heq]; exact hperm
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases htl : t < out.length
      · have hne : tmpAddr + l + t ≠ tmpAddr + (l + out.length) := by omega
        simp only [Data.set, Data.write, Function.update_of_ne hne]
        rw [hzOut t htl, List.getElem_append_left htl]
      · have hteq : t = out.length := by omega
        subst hteq
        have heqa : tmpAddr + l + out.length = tmpAddr + (l + out.length) := by omega
        simp +decide [Data.set, Function.update, Data.write, heqa]
    · simp only [List.length_append, List.length_singleton] at ha
      have hne : a ≠ tmpAddr + (l + out.length) := by rcases ha with h | h <;> omega
      simp only [Data.set, Data.write, Function.update, hne]
      exact hzPres a (by rcases ha with h | h <;> [left; right] <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      obtain ⟨rI, rJ, rK, rVi, rVj, rA1, rA2⟩ := hreg
      simp only [Data.set, Data.write, Function.update, rK, rI, rVj, rA2, rVi, rA1]
      exact hzRegs reg (by simp [rI, rJ, rK, rVi, rVj, rA1, rA2])
  have hstep_takeJ : ∀ z i j out, MergeInv z i j out → j < hi →
      (i = m ∨ f j ≤ f i) →
      ∀ v1 v2 a1 a2,
        MergeInv (((((z.set msA1 a1).set msVi v1).set msA2 a2).set msVj v2).write
          (tmpAddr + (l + out.length)) (.inr (f j)) |>.set msJ (.inl (j + 1))
          |>.set msK (.inl (l + out.length + 1))) i (j + 1) (out ++ [f j]) := by
    intro z i j out hInv hjhi' hi_ok v1 v2 a1 a2
    obtain ⟨hli, him', hmj, hjhi, hlen, hpw, hle, hperm, hzI, hzJ, hzK, hzOut, hzPres, hzRegs⟩ :=
      hInv
    refine ⟨hli, him', by omega, by omega, by simp [hlen]; omega, ?_, ?_, ?_,
      by simp +decide [Data.set, Function.update, Data.write, hzI],
      by simp +decide [Data.set, Function.update, Data.write],
      by simp +decide [Data.set, Function.update, Data.write, List.length_append, Nat.add_assoc],
      fun t ht ↦ ?_, fun a ha ↦ ?_, fun reg hreg ↦ ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun u hu v hv ↦ by
        simp only [List.mem_singleton] at hv; subst hv; exact (hle u hu).2 j le_rfl hjhi'⟩
    · intro u hu
      rcases List.mem_append.1 hu with hm' | hs
      · exact ⟨(hle u hm').1, fun t ht1 ht2 ↦ (hle u hm').2 t (by omega) ht2⟩
      · simp only [List.mem_singleton] at hs; subst hs
        refine ⟨fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ hSortR j t hmj (by omega) ht2⟩
        rcases hi_ok with rfl | hle_ji
        · omega
        · by_cases hti : t = i
          · subst hti; exact hle_ji
          · exact hle_ji.trans (hSortL i t hli (by omega) ht2)
    · have hcons : sliceList f j hi = f j :: sliceList f (j + 1) hi := sliceList_cons f hjhi'
      have hp1 : (out ++ [f j] ++ sliceList f i m ++ sliceList f (j + 1) hi).Perm
          (out ++ sliceList f i m ++ (f j :: sliceList f (j + 1) hi)) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact List.Perm.append_left out List.perm_middle.symm
      exact hp1.trans (hcons ▸ hperm)
    · simp only [List.length_append, List.length_singleton] at ht
      by_cases htl : t < out.length
      · have hne : tmpAddr + l + t ≠ tmpAddr + (l + out.length) := by omega
        simp only [Data.set, Data.write, Function.update_of_ne hne]
        rw [hzOut t htl, List.getElem_append_left htl]
      · have hteq : t = out.length := by omega
        subst hteq
        have heqa : tmpAddr + l + out.length = tmpAddr + (l + out.length) := by omega
        simp +decide [Data.set, Function.update, Data.write, heqa]
    · simp only [List.length_append, List.length_singleton] at ha
      have hne : a ≠ tmpAddr + (l + out.length) := by rcases ha with h | h <;> omega
      simp only [Data.set, Data.write, Function.update, hne]
      exact hzPres a (by rcases ha with h | h <;> [left; right] <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      obtain ⟨rI, rJ, rK, rVi, rVj, rA1, rA2⟩ := hreg
      simp only [Data.set, Data.write, Function.update, rK, rJ, rVj, rA2, rVi, rA1]
      exact hzRegs reg (by simp [rI, rJ, rK, rVi, rVj, rA1, rA2])
  have hloop1 : ∀ (rem i j : ℕ) (z : Data realRAM 24) (out : List ℝ),
      MergeInv z i j out → (m - i) + (hi - j) = rem →
      ∃ (z' : Data realRAM 24) (j' : ℕ) (out' : List ℝ) (st : ℕ),
        RRuns w p (basePC + 3) rMergeRunLoop1 z z' st ∧
        MergeInv z' m j' out' ∧ j ≤ j' ∧
        st ≤ 15 * (out'.length - out.length) + 2 := by
    intro rem
    induction rem with
    | zero =>
      intro i j z out hInv hrem
      have him : i = m := by omega
      subst him
      have hk := hreg_keep z i j out hInv
      have hc := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.1 hk.2.2.1 (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, j, out, 2, RRuns.while_false hLoop1At hL1_pc hc, hInv, le_rfl, by omega⟩
    | succ rem ih =>
      intro i j z out hInv hrem
      have hk := hreg_keep z i j out hInv
      by_cases him : i < m
      · have hc1 := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.1 hk.2.2.1 (by omega) (by omega)
        simp only [him, decide_true] at hc1
        have hBody1 : CodeAt p (basePC + 3 + 2) rMergeRunBody1 := codeAt_while_body hLoop1At
        have hBody1PC : basePC + 3 + 2 + rMergeRunBody1.size < 2 ^ w := by
          rw [rMergeRunBody1_size]; omega
        by_cases hjr : j < hi
        · have hc2 := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.2.1 hk.2.2.2.1
            (by omega) (by omega)
          simp only [hjr, decide_true] at hc2
          have hT := codeAt_branch_true hBody1
          have hTsz : (rSeqList [rWordAdd msA1 msBase msI, rLoad msVi msA1,
              rWordAdd msA2 msTmp msK, rStore msA2 msVi,
              rWordAdd msI msI msOne, rWordAdd msK msK msOne]).size = 6 := rfl
          have hs1 := RRuns.op (w := w) (codeAt_seq_left hT) (by rw [hTsz]; omega)
            (eval_wordAdd (x := z) (d := msA1) hk.1 hInv.2.2.2.2.2.2.2.2.1 (by omega))
          set z1 := z.set msA1 (.inl (baseAddr + i))
          have hT2 := codeAt_seq_right hT
          have hs2 := RRuns.op (w := w) (codeAt_seq_left hT2)
            (by rw [hTsz]; simp; omega)
            (eval_load_real (x := z1) (d :=
              msVi) (by simp +decide [z1, Data.set, Function.update]) (by omega)
              (hmem_base z i j out hInv i hInv.1 (by omega)))
          set z2 := z1.set msVi (.inr (f i))
          have hT3 := codeAt_seq_right hT2
          have hs3 := RRuns.op (w := w) (codeAt_seq_left hT3)
            (by rw [hTsz]; simp; omega)
            (eval_wordAdd (x := z2) (d := msA2)
              (by simp +decide [z2, z1, Data.set, Function.update, hk.1]; rfl)
              (by simp +decide [z2, z1, Data.set, Function.update,
                hInv.2.2.2.2.2.2.2.2.2.1]; rfl) (by omega))
          set z3 := z2.set msA2 (.inl (baseAddr + j))
          have hT4 := codeAt_seq_right hT3
          have hs4 := RRuns.op (w := w) (codeAt_seq_left hT4)
            (by rw [hTsz]; simp; omega)
            (eval_load_real (x := z3) (d :=
              msVj) (by simp +decide [z3, Data.set, Function.update]) (by omega)
              (hmem_base z i j out hInv j (by omega) hjr))
          set z4 := z3.set msVj (.inr (f j))
          have hT5 := codeAt_seq_right hT4
          have hT5PC : basePC + 3 + 2 + 2 +
              (rSeqList [rWordAdd msA1 msBase msI, rLoad msVi msA1,
                rWordAdd msA2 msTmp msK, rStore msA2 msVi,
                rWordAdd msI msI msOne, rWordAdd msK msK msOne]).size +
              (rWordAdd msA1 msBase msI).size + (rLoad msVi msA1).size +
              (rWordAdd msA2 msBase msJ).size + (rLoad msVj msA2).size +
              rMergeRunInnerBr.size < 2 ^ w := by
            rw [hTsz, rMergeRunInnerBr_size]; simp; omega
          have hc3 := eval_cRealLt (w := w) (x := z4) (a := msVj) (b := msVi)
            (by simp +decide [z4, Data.set, Function.update]; rfl)
            (by simp +decide [z4, z3, z2, Data.set, Function.update]; rfl)
          by_cases hlt_ji : f j < f i
          · simp only [hlt_ji, decide_true] at hc3
            have hTT := codeAt_branch_true hT5
            have hu1 := RRuns.op (w := w) (codeAt_seq_left hTT)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z4) (d := msA1)
                (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hk.2.1]; rfl)
                (by simp +decide [z4, z3, z2, z1, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl) (by omega))
            set z5 := z4.set msA1 (.inl (tmpAddr + (l + out.length)))
            have hTT2 := codeAt_seq_right hTT
            have hu2 := RRuns.op (w := w) (codeAt_seq_left hTT2)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_store_real (x := z5) (a := msA1) (s :=
                msVj) (by simp +decide [z5, Data.set, Function.update]; rfl)
                (by omega) (by simp +decide [z5, z4, Data.set, Function.update]; rfl))
            set z6 := z5.write (tmpAddr + (l + out.length)) (.inr (f j))
            have hTT3 := codeAt_seq_right hTT2
            have hu3 := RRuns.op (w := w) (codeAt_seq_left hTT3)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z6) (d := msJ)
                (by simp +decide [z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.2.1]; rfl)
                (by simp +decide [z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hk.2.2.2.2]; rfl)
                (by omega))
            set z7 := z6.set msJ (.inl (j + 1))
            have hTT4 := codeAt_seq_right hTT3
            have hu4 := RRuns.op (w := w) hTT4
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z7) (d := msK)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hk.2.2.2.2]; rfl)
                (by omega))
            set z8 := z7.set msK (.inl (l + out.length + 1))
            have hbr := RRuns.branch_true hBody1 hBody1PC hc2
              (hs1.seq (hs2.seq (hs3.seq (hs4.seq
                (RRuns.branch_true hT5 hT5PC hc3 (hu1.seq (hu2.seq (hu3.seq hu4))))))))
            have hz8_eq : z8 = (((((z.set msA1 (.inl (tmpAddr + (l + out.length)))).set msVi
                (.inr (f i))).set msA2 (.inl (baseAddr + j))).set msVj (.inr (f j))).write
                (tmpAddr + (l + out.length)) (.inr (f j)) |>.set msJ (.inl (j + 1))
                |>.set msK (.inl (l + out.length + 1))) := by
              ext reg
              · fin_cases reg <;> rfl
              · rfl
            have hInv8 : MergeInv z8 i (j + 1) (out ++ [f j]) :=
              hz8_eq ▸ hstep_takeJ z i j out hInv hjr (Or.inr hlt_ji.le) _ _ _ _
            obtain ⟨z', j', out', stR, hR', hInv', hjle, hstR⟩ := ih i (j + 1) z8 (out ++ [f j])
              hInv8 (by omega)
            have hlen_out : (out ++ [f j]).length = out.length + 1 := by simp
            have hlen_ge : out.length + 1 ≤ out'.length := by
              have := hInv'.2.2.2.2.1; have := hInv.2.2.2.2.1; omega
            exact ⟨z', j', out', _, RRuns.while_step hLoop1At hL1_pc hc1 hbr hR', hInv', by omega,
              by rw [hlen_out] at hstR; omega⟩
          · simp only [hlt_ji, decide_false] at hc3
            have hTF := codeAt_branch_false hT5
            have hu1 := RRuns.op (w := w) (codeAt_seq_left hTF)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z4) (d := msA1)
                (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hk.2.1]; rfl)
                (by simp +decide [z4, z3, z2, z1, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl) (by omega))
            set z5 := z4.set msA1 (.inl (tmpAddr + (l + out.length)))
            have hTF2 := codeAt_seq_right hTF
            have hu2 := RRuns.op (w := w) (codeAt_seq_left hTF2)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_store_real (x := z5) (a := msA1) (s :=
                msVi) (by simp +decide [z5, Data.set, Function.update]; rfl)
                (by omega) (by simp +decide [z5, z4, z3, z2, Data.set, Function.update]; rfl))
            set z6 := z5.write (tmpAddr + (l + out.length)) (.inr (f i))
            have hTF3 := codeAt_seq_right hTF2
            have hu3 := RRuns.op (w := w) (codeAt_seq_left hTF3)
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z6) (d := msI)
                (by simp +decide [z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.1]; rfl)
                (by simp +decide [z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hk.2.2.2.2]; rfl)
                (by omega))
            set z7 := z6.set msI (.inl (i + 1))
            have hTF4 := codeAt_seq_right hTF3
            have hu4 := RRuns.op (w := w) hTF4
              (by rw [rMergeRunInnerBr_size] at hT5PC; simp at hT5PC ⊢; omega)
              (eval_wordAdd (x := z7) (d := msK)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl)
                (by simp +decide [z7, z6, z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                  hk.2.2.2.2]; rfl)
                (by omega))
            set z8 := z7.set msK (.inl (l + out.length + 1))
            have hbr := RRuns.branch_true hBody1 hBody1PC hc2
              (hs1.seq (hs2.seq (hs3.seq (hs4.seq
                (RRuns.branch_false hT5 hT5PC hc3 (hu1.seq (hu2.seq (hu3.seq hu4))))))))
            have hz8_eq : z8 = (((((z.set msA1 (.inl (tmpAddr + (l + out.length)))).set msVi
                (.inr (f i))).set msA2 (.inl (baseAddr + j))).set msVj (.inr (f j))).write
                (tmpAddr + (l + out.length)) (.inr (f i)) |>.set msI (.inl (i + 1))
                |>.set msK (.inl (l + out.length + 1))) := by
              ext reg
              · fin_cases reg <;> rfl
              · rfl
            have hInv8 : MergeInv z8 (i + 1) j (out ++ [f i]) :=
              hz8_eq ▸ hstep_takeI z i j out hInv him (Or.inr (not_lt.1 hlt_ji)) _ _ _ _
            obtain ⟨z', j', out', stR, hR', hInv', hjle, hstR⟩ := ih (i + 1) j z8 (out ++ [f i])
              hInv8 (by omega)
            have hlen_out : (out ++ [f i]).length = out.length + 1 := by simp
            have hlen_ge : out.length + 1 ≤ out'.length := by
              have := hInv'.2.2.2.2.1; have := hInv.2.2.2.2.1; omega
            exact ⟨z', j', out', _, RRuns.while_step hLoop1At hL1_pc hc1 hbr hR', hInv', hjle, by
              rw [hlen_out] at hstR; omega⟩
        · have hjeq : j = hi := by omega
          have hc2 := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.2.1 hk.2.2.2.1
            (by omega) (by omega)
          simp only [hjr, decide_false] at hc2
          have hF := codeAt_branch_false hBody1
          have hs1 := RRuns.op (w := w) (codeAt_seq_left hF) (by omega)
            (eval_wordAdd (x := z) (d := msA1) hk.1 hInv.2.2.2.2.2.2.2.2.1 (by omega))
          set z1 := z.set msA1 (.inl (baseAddr + i))
          have hF2 := codeAt_seq_right hF
          have hs2 := RRuns.op (w := w) (codeAt_seq_left hF2)
            (by simp; omega)
            (eval_load_real (x := z1) (d :=
              msVi) (by simp +decide [z1, Data.set, Function.update]) (by omega)
              (hmem_base z i j out hInv i hInv.1 (by omega)))
          set z2 := z1.set msVi (.inr (f i))
          have hF3 := codeAt_seq_right hF2
          have hs3 := RRuns.op (w := w) (codeAt_seq_left hF3)
            (by simp; omega)
            (eval_wordAdd (x := z2) (d := msA2)
              (by simp +decide [z2, z1, Data.set, Function.update, hk.2.1]; rfl)
              (by simp +decide [z2, z1, Data.set, Function.update,
                hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl) (by omega))
          set z3 := z2.set msA2 (.inl (tmpAddr + (l + out.length)))
          have hF4 := codeAt_seq_right hF3
          have hs4 := RRuns.op (w := w) (codeAt_seq_left hF4)
            (by simp; omega)
            (eval_store_real (x := z3) (a := msA2) (s :=
              msVi) (by simp +decide [z3, Data.set, Function.update]; rfl) (by omega)
              (by simp +decide [z3, z2, Data.set, Function.update]; rfl))
          set z4 := z3.write (tmpAddr + (l + out.length)) (.inr (f i))
          have hF5 := codeAt_seq_right hF4
          have hs5 := RRuns.op (w := w) (codeAt_seq_left hF5)
            (by simp; omega)
            (eval_wordAdd (x := z4) (d := msI)
              (by simp +decide [z4, z3, z2, z1, Data.write, Data.set, Function.update,
                hInv.2.2.2.2.2.2.2.2.1]; rfl)
              (by simp +decide [z4, z3, z2, z1, Data.write, Data.set, Function.update,
                hk.2.2.2.2]; rfl) (by omega))
          set z5 := z4.set msI (.inl (i + 1))
          have hF6 := codeAt_seq_right hF5
          have hs6 := RRuns.op (w := w) hF6
            (by simp; omega)
            (eval_wordAdd (x := z5) (d := msK)
              (by simp +decide [z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl)
              (by simp +decide [z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
                hk.2.2.2.2]; rfl) (by omega))
          set z6 := z5.set msK (.inl (l + out.length + 1))
          have hbr := RRuns.branch_false hBody1 hBody1PC hc2
            (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6)))))
          have hz6_eq : z6 = (((((z.set msA1 (.inl (baseAddr + i))).set msVi (.inr (f i))).set
              msA2 (.inl (tmpAddr + (l + out.length)))).set msVj (z.regs msVj)).write
              (tmpAddr + (l + out.length)) (.inr (f i)) |>.set msI (.inl (i + 1))
              |>.set msK (.inl (l + out.length + 1))) := by
            ext reg
            · fin_cases reg <;> rfl
            · rfl
          have hInv6 : MergeInv z6 (i + 1) j (out ++ [f i]) :=
            hz6_eq ▸ hstep_takeI z i j out hInv him (Or.inl hjeq) _ _ _ _
          obtain ⟨z', j', out', stR, hR', hInv', hjle, hstR⟩ := ih (i + 1) j z6 (out ++ [f i]) hInv6
            (by omega)
          have hlen_out : (out ++ [f i]).length = out.length + 1 := by simp
          have hlen_ge : out.length + 1 ≤ out'.length := by
            have := hInv'.2.2.2.2.1; have := hInv.2.2.2.2.1; omega
          exact ⟨z', j', out', _, RRuns.while_step hLoop1At hL1_pc hc1 hbr hR', hInv', hjle, by
            rw [hlen_out] at hstR; omega⟩
      · have hieq : i = m := by omega
        subst hieq
        have hc1 := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.1 hk.2.2.1 (by omega) (by omega)
        simp only [lt_self_iff_false, decide_false] at hc1
        exact ⟨z, j, out, 2, RRuns.while_false hLoop1At hL1_pc hc1, hInv, le_rfl, by omega⟩
  have hloop2 : ∀ (rem j : ℕ) (z : Data realRAM 24) (out : List ℝ),
      MergeInv z m j out → hi - j = rem →
      ∃ (z' : Data realRAM 24) (out' : List ℝ) (st : ℕ),
        RRuns w p (basePC + 28) rMergeRunLoop2 z z' st ∧
        MergeInv z' m hi out' ∧
        st ≤ 8 * rem + 2 := by
    intro rem
    induction rem with
    | zero =>
      intro j z out hInv hrem
      have hjeq : j = hi := by omega
      subst hjeq
      have hk := hreg_keep z m j out hInv
      have hc := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.2.1 hk.2.2.2.1 (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, out, 2, RRuns.while_false hLoop2At hL2_pc hc, hInv, by omega⟩
    | succ rem ih =>
      intro j z out hInv hrem
      have hjr : j < hi := by omega
      have hk := hreg_keep z m j out hInv
      have hc := eval_cWordLt (w := w) hInv.2.2.2.2.2.2.2.2.2.1 hk.2.2.2.1 (by omega) (by omega)
      simp only [hjr, decide_true] at hc
      have hB := codeAt_while_body hLoop2At
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordAdd (x := z) (d := msA1) hk.1 hInv.2.2.2.2.2.2.2.2.2.1 (by omega))
      set z1 := z.set msA1 (.inl (baseAddr + j))
      have hB2 := codeAt_seq_right hB
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2)
        (by simp; omega)
        (eval_load_real (x := z1) (d :=
          msVj) (by simp +decide [z1, Data.set, Function.update]) (by omega)
          (hmem_base z m j out hInv j (by omega) hjr))
      set z2 := z1.set msVj (.inr (f j))
      have hB3 := codeAt_seq_right hB2
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp; omega)
        (eval_wordAdd (x := z2) (d := msA2)
          (by simp +decide [z2, z1, Data.set, Function.update, hk.2.1]; rfl)
          (by simp +decide [z2, z1, Data.set, Function.update,
            hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl) (by omega))
      set z3 := z2.set msA2 (.inl (tmpAddr + (l + out.length)))
      have hB4 := codeAt_seq_right hB3
      have hs4 := RRuns.op (w := w) (codeAt_seq_left hB4)
        (by simp; omega)
        (eval_store_real (x := z3) (a := msA2) (s :=
          msVj) (by simp +decide [z3, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [z3, z2, Data.set, Function.update]; rfl))
      set z4 := z3.write (tmpAddr + (l + out.length)) (.inr (f j))
      have hB5 := codeAt_seq_right hB4
      have hs5 := RRuns.op (w := w) (codeAt_seq_left hB5)
        (by simp; omega)
        (eval_wordAdd (x := z4) (d := msJ)
          (by simp +decide [z4, z3, z2, z1, Data.write, Data.set, Function.update,
            hInv.2.2.2.2.2.2.2.2.2.1]; rfl)
          (by simp +decide [z4, z3, z2, z1, Data.write, Data.set, Function.update,
            hk.2.2.2.2]; rfl) (by omega))
      set z5 := z4.set msJ (.inl (j + 1))
      have hB6 := codeAt_seq_right hB5
      have hs6 := RRuns.op (w := w) hB6
        (by simp; omega)
        (eval_wordAdd (x := z5) (d := msK)
          (by simp +decide [z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
            hInv.2.2.2.2.2.2.2.2.2.2.1]; rfl)
          (by simp +decide [z5, z4, z3, z2, z1, Data.write, Data.set, Function.update,
            hk.2.2.2.2]; rfl) (by omega))
      set z6 := z5.set msK (.inl (l + out.length + 1))
      have hz6_eq : z6 = (((((z.set msA1 (.inl (baseAddr + j))).set msVi (z.regs msVi)).set
          msA2 (.inl (tmpAddr + (l + out.length)))).set msVj (.inr (f j))).write
          (tmpAddr + (l + out.length)) (.inr (f j)) |>.set msJ (.inl (j + 1))
          |>.set msK (.inl (l + out.length + 1))) := by
        ext reg
        · fin_cases reg <;> rfl
        · rfl
      have hInv6 : MergeInv z6 m (j + 1) (out ++ [f j]) :=
        hz6_eq ▸ hstep_takeJ z m j out hInv hjr (Or.inl rfl) _ _ _ _
      obtain ⟨z', out', stR, hR', hInv', hstR⟩ := ih (j + 1) z6 (out ++ [f j]) hInv6 (by omega)
      have hbodyR := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hs6))))
      exact ⟨z', out', _, RRuns.while_step hLoop2At hL2_pc hc hbodyR hR', hInv', by omega⟩
  have hInv0 : MergeInv x3 l m [] := by
    refine ⟨le_rfl, hlm, le_rfl, hmhi, by simp, List.Pairwise.nil, (fun _ h ↦ by cases h),
      by simp [sliceList_append f hlm hmhi], by simp +decide [x3, x2, x1, Data.set,
        Function.update],
      by simp +decide [x3, x2, Data.set, Function.update], by simp +decide [x3, Data.set,
        Function.update],
        (fun _ h ↦ by cases h),
      fun _ _ ↦ rfl, fun reg hreg ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    simp +decide [x3, x2, x1, Data.set, Function.update, hreg.1, hreg.2.1, hreg.2.2.1]
  obtain ⟨z1, j1, out1, st1, hR1, hInv1, _, hst1⟩ :=
    hloop1 ((m - l) + (hi - m)) l m x3 [] hInv0 rfl
  obtain ⟨y, out, st2, hR2, hInv2, hst2⟩ := hloop2 (hi - j1) j1 z1 out1 hInv1 rfl
  obtain ⟨_, _, _, _, hlen2, hpw2, _, hperm2, _, _, _, hout2, hpres2, hregs2⟩ := hInv2
  have hlen_out : out.length = hi - l := by omega
  have hperm_out : out.Perm (sliceList f l hi) := by simpa [sliceList_nil] using hperm2
  have hlen1 : out1.length = (m - l) + (j1 - m) := hInv1.2.2.2.2.1
  have hR2' : RRuns w p (basePC + 3 + rMergeRunLoop1.size) rMergeRunLoop2 z1 y st2 := by
    rwa [rMergeRunLoop1_size, show basePC + 3 + 25 = basePC + 28 by omega]
  have hR12 : RRuns w p (basePC + (rCopy msI msL).size + (rCopy msJ msM).size +
    (rCopy msK msL).size)
      (rSeqList [rMergeRunLoop1, rMergeRunLoop2]) x3 y (st1 + st2) := by
    simpa [Nat.add_assoc, rSeqList_cons_cons, rSeqList_singleton] using hR1.seq hR2'
  have htot : RRuns w p basePC rMergeRun x y (1 + (1 + (1 + (st1 + st2)))) :=
    h1.seq (h2.seq (h3.seq hR12))
  refine ⟨y, out, _, htot, by omega, hlen_out, hpw2, hperm_out, hout2,
    fun a ha ↦ hpres2 a (by rw [hlen_out]; rcases ha with h | h <;> [left; right] <;> omega),
    hregs2⟩

/-- Predicate stating that every consecutive block of length `width` in `f[0..n)` is sorted. -/
private def RunsSorted (f : ℕ → ℝ) (n width : ℕ) : Prop :=
  ∀ q i j, q * width ≤ i → i < j → j < min ((q + 1) * width) n → f i ≤ f j

private theorem rMergePass_spec {w basePC : ℕ} {p : Program realRAM 24}
    (hAt : CodeAt p basePC rMergePass) (hPC : basePC + rMergePass.size < 2 ^ w)
    {baseAddr tmpAddr n width : ℕ} {f : ℕ → ℝ} {x : Data realRAM 24}
    (hwPos : 1 ≤ width)
    (hBaseW : baseAddr + n < 2 ^ w) (hTmpW : tmpAddr + n < 2 ^ w) (hNW : n + width < 2 ^ w)
    (hDisj : baseAddr + n ≤ tmpAddr ∨ tmpAddr + n ≤ baseAddr)
    (hBase : x.regs msBase = .inl baseAddr) (hTmp : x.regs msTmp = .inl tmpAddr)
    (hN : x.regs msN = .inl n) (hW : x.regs msW = .inl width) (hOne : x.regs msOne = .inl 1)
    (hMem : ∀ t < n, x.mem (baseAddr + t) = .inr (f t))
    (hRuns : RunsSorted f n width) :
    ∃ (y : Data realRAM 24) (g : ℕ → ℝ) (steps : ℕ),
      RRuns w p basePC rMergePass x y steps ∧
      steps ≤ 40 * n + 10 ∧
      (sliceList g 0 n).Perm (sliceList f 0 n) ∧
      RunsSorted g n (2 * width) ∧
      (∀ t < n, y.mem (baseAddr + t) = .inr (g t)) ∧
      (∀ a, (a < baseAddr ∨ baseAddr + n ≤ a) → (a < tmpAddr ∨ tmpAddr + n ≤ a) →
        y.mem a = x.mem a) ∧
      (∀ reg : Fin 24,
        reg ∉ [msL, msM, msR, msI, msJ, msK, msVi, msVj, msA1, msA2] →
          y.regs reg = x.regs reg) := by
  have hPC59 : basePC + 59 < 2 ^ w := rMergePass_size ▸ hPC
  have h1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_constW (x := x) (d := msL) (Nat.two_pow_pos w))
  set x1 := x.set msL (.inl 0)
  have hAt2 : CodeAt p (basePC + 1)
      (.seq rMergePassLoop (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne)) := by
    simpa [rSeqList_cons_cons, rSeqList_singleton] using codeAt_seq_right hAt
  have hLoopAt : CodeAt p (basePC + 1) rMergePassLoop := codeAt_seq_left hAt2
  have hCopyAt : CodeAt p (basePC + 50) (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne) := by
    have h := codeAt_seq_right hAt2
    rwa [rMergePassLoop_size, show basePC + 1 + 49 = basePC + 50 by omega] at h
  have hLoopPC : basePC + 1 + rMergePassLoop.size < 2 ^ w := by rw [rMergePassLoop_size]; omega
  have hCopyPC : basePC + 50 + (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne).size < 2 ^ w
      := by rw [rCopyRange_ms_size]; omega
  have hloop : ∀ (rem q : ℕ) (z : Data realRAM 24) (g : ℕ → ℝ),
      let l := min (2 * q * width) n
      n - l = rem →
      z.regs msL = .inl l →
      (∀ reg : Fin 24,
        reg ∉ [msL, msM, msR, msI, msJ, msK, msVi, msVj, msA1, msA2] → z.regs reg = x.regs reg) →
      (∀ t < l, z.mem (tmpAddr + t) = .inr (g t)) →
      (∀ a, (a < tmpAddr ∨ tmpAddr + l ≤ a) → z.mem a = x.mem a) →
      (sliceList g 0 l).Perm (sliceList f 0 l) →
      (∀ q' < q, ∀ i j, q' * (2 * width) ≤ i → i < j →
        j < min ((q' + 1) * (2 * width)) n → g i ≤ g j) →
      ∃ (z' : Data realRAM 24) (g' : ℕ → ℝ) (st : ℕ),
        RRuns w p (basePC + 1) rMergePassLoop z z' st ∧
        st ≤ 33 * rem + 2 ∧
        (sliceList g' 0 n).Perm (sliceList f 0 n) ∧
        RunsSorted g' n (2 * width) ∧
        (∀ t < n, z'.mem (tmpAddr + t) = .inr (g' t)) ∧
        (∀ a, (a < tmpAddr ∨ tmpAddr + n ≤ a) → z'.mem a = x.mem a) ∧
        (∀ reg : Fin 24,
          reg ∉ [msL, msM, msR, msI, msJ, msK, msVi, msVj, msA1, msA2] →
            z'.regs reg = x.regs reg) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro q z g l hrem hzL hzRegs hzTmp hzPres hperm hsort
      have hzBase : z.regs msBase = .inl baseAddr := (hzRegs msBase (by decide)).trans hBase
      have hzTmpR : z.regs msTmp = .inl tmpAddr := (hzRegs msTmp (by decide)).trans hTmp
      have hzN : z.regs msN = .inl n := (hzRegs msN (by decide)).trans hN
      have hzW : z.regs msW = .inl width := (hzRegs msW (by decide)).trans hW
      have hzOne : z.regs msOne = .inl 1 := (hzRegs msOne (by decide)).trans hOne
      by_cases hln : l < n
      · have hl_eq : l = 2 * q * width := by
          dsimp only [l] at hln ⊢; exact min_eq_left (by omega)
        have hc := eval_cWordLt (w := w) hzL hzN (by omega) (by omega)
        simp only [hln, decide_true] at hc
        have hB : CodeAt p (basePC + 1 + 2) rMergePassBody := codeAt_while_body hLoopAt
        have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
          (eval_wordAdd (x := z) (d := msM) hzL hzW (by omega))
        set z1 := z.set msM (.inl (l + width))
        have hB2 := codeAt_seq_right hB
        set m := min (l + width) n
        have hs2 : ∃ st2, st2 ≤ 3 ∧
            RRuns w p (basePC + 1 + 2 + (rWordAdd msM msL msW).size)
              (.branch (cWordLt msN msM) (rCopy msM msN) .skip)
              z1 (z1.set msM (.inl m)) st2 := by
          have hbrPC : basePC + 1 + 2 + (rWordAdd msM msL msW).size +
              (RCode.branch (cWordLt msN msM) (rCopy msM msN) .skip).size < 2 ^ w := by
            simp; omega
          have hcm := eval_cWordLt (w := w) (x := z1) (a := msN) (b := msM)
            (by simp +decide [z1, Data.set, Function.update, hzN]; rfl)
            (by simp +decide [z1, Data.set, Function.update]; rfl) (by omega) (by omega)
          by_cases hnm : n < l + width
          · simp only [hnm, decide_true] at hcm
            have hm_eq : m = n := min_eq_right (by omega)
            have hcp := RRuns.op (w := w) (codeAt_branch_true (codeAt_seq_left hB2))
              (by simp; omega)
              (eval_copy_word (x := z1) (d := msM) (s := msN)
                (by simp +decide [z1, Data.set, Function.update, hzN]; rfl) (by omega))
            exact ⟨2, by omega, hm_eq ▸ RRuns.branch_true (codeAt_seq_left hB2) hbrPC hcm hcp⟩
          · simp only [hnm, decide_false] at hcm
            have hm_eq : m = l + width := min_eq_left (by omega)
            have hset_eq : z1.set msM (.inl m) = z1 := by
              ext reg
              · by_cases hreg : reg = msM
                · subst hreg; simp +decide [z1, Data.set, Function.update, hm_eq]
                · simp +decide [Data.set, Function.update, hreg]
              · rfl
            exact ⟨2, by omega, by
              rw [hset_eq]; exact RRuns.branch_false (codeAt_seq_left hB2) hbrPC hcm RRuns.skip⟩
        obtain ⟨st2, hst2, hR2⟩ := hs2
        set z2 := z1.set msM (.inl m)
        have hB3 := codeAt_seq_right hB2
        have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
          (by simp; omega)
          (eval_wordAdd (x := z2) (d := msR) (by simp +decide [z2, Data.set, Function.update]; rfl)
            (by simp +decide [z2, z1, Data.set, Function.update, hzW]; rfl) (by omega))
        set z3 := z2.set msR (.inl (m + width))
        have hB4 := codeAt_seq_right hB3
        set hi := min (m + width) n
        have hs4 : ∃ st4, st4 ≤ 3 ∧
            RRuns w p (basePC + 1 + 2 + (rWordAdd msM msL msW).size +
              (RCode.branch (cWordLt msN msM) (rCopy msM msN) .skip).size +
              (rWordAdd msR msM msW).size)
              (.branch (cWordLt msN msR) (rCopy msR msN) .skip)
              z3 (z3.set msR (.inl hi)) st4 := by
          have hbrPC : basePC + 1 + 2 + (rWordAdd msM msL msW).size +
              (RCode.branch (cWordLt msN msM) (rCopy msM msN) .skip).size +
              (rWordAdd msR msM msW).size +
              (RCode.branch (cWordLt msN msR) (rCopy msR msN) .skip).size < 2 ^ w := by
            simp; omega
          have hcr := eval_cWordLt (w := w) (x := z3) (a := msN) (b := msR)
            (by simp +decide [z3, z2, z1, Data.set, Function.update, hzN]; rfl)
            (by simp +decide [z3, Data.set, Function.update]; rfl)
            (by omega) (by omega)
          by_cases hnr : n < m + width
          · simp only [hnr, decide_true] at hcr
            have hhi_eq : hi = n := min_eq_right (by omega)
            have hcp := RRuns.op (w := w) (codeAt_branch_true (codeAt_seq_left hB4))
              (by simp; omega)
              (eval_copy_word (x := z3) (d := msR) (s := msN)
                (by simp +decide [z3, z2, z1, Data.set, Function.update, hzN]; rfl) (by omega))
            exact ⟨2, by omega, hhi_eq ▸ RRuns.branch_true (codeAt_seq_left hB4) hbrPC hcr hcp⟩
          · simp only [hnr, decide_false] at hcr
            have hhi_eq : hi = m + width := min_eq_left (by omega)
            have hset_eq : z3.set msR (.inl hi) = z3 := by
              ext reg
              · by_cases hreg : reg = msR
                · subst hreg; simp +decide [z3, Data.set, Function.update, hhi_eq]
                · simp +decide [Data.set, Function.update, hreg]
              · rfl
            exact ⟨2, by omega, by
              rw [hset_eq]; exact RRuns.branch_false (codeAt_seq_left hB4) hbrPC hcr RRuns.skip⟩
        obtain ⟨st4, hst4, hR4⟩ := hs4
        set z4 := z3.set msR (.inl hi)
        have hB5 := codeAt_seq_right hB4
        have hMergeAt := codeAt_seq_left hB5
        have hB6 := codeAt_seq_right hB5
        have hhi_eq : hi = min (2 * (q + 1) * width) n := by
          have hmul : 2 * (q + 1) * width = 2 * q * width + width + width := by ring
          dsimp only [hi, m]; rw [hl_eq, hmul]; omega
        have hSortL : ∀ i j, l ≤ i → i < j → j < m → f i ≤ f j := fun i j h1 h2 h3 ↦
          hRuns (2 * q) i j (by rw [hl_eq] at h1; linarith) h2 (by
            have hmul : (2 * q + 1) * width = 2 * q * width + width := by ring
            dsimp only [m] at h3; rw [hl_eq] at h3; rw [hmul]; omega)
        have hSortR : ∀ i j, m ≤ i → i < j → j < hi → f i ≤ f j := fun i j h1 h2 h3 ↦ by
          have hm_lt : m < n := by omega
          have hm_eq : m = (2 * q + 1) * width := by
            dsimp only [m] at hm_lt ⊢; rw [min_eq_left (by omega), hl_eq]; ring
          exact hRuns (2 * q + 1) i j (by omega) h2 (by
            dsimp only [hi] at h3; rw [hm_eq] at h3
            have : (2 * q + 1 + 1) * width = (2 * q + 1) * width + width := by ring
            omega)
        have hMem4 : ∀ t, l ≤ t → t < hi → z4.mem (baseAddr + t) = .inr (f t) := by
          intro t ht1 ht2
          have hdisjA : baseAddr + t < tmpAddr ∨ tmpAddr + l ≤ baseAddr + t := by
            rcases hDisj with h | h <;> [left; right] <;> omega
          simpa [z4, z3, z2, z1, Data.set] using (hzPres (baseAddr +
            t) hdisjA).trans (hMem t (by omega))
        obtain ⟨z5, out, stM, hRM, hstM, houtLen, houtPW, houtPerm, hz5Out, hz5Pres, hz5Regs⟩ :=
          rMergeRun_spec hMergeAt
            (by rw [rMergeRun_size]; simp; omega)
            (by omega) (by omega) (by omega) hBaseW hTmpW hDisj
            (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzBase])
            (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzTmpR])
            (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzL])
            (by simp +decide [z4, z3, z2, Data.set, Function.update])
            (by simp +decide [z4, Data.set, Function.update])
            (by simp +decide [z4, z3, z2, z1, Data.set, Function.update, hzOne])
            hMem4 hSortL hSortR
        have hR6 := RRuns.op (w := w) hB6
          (by rw [rMergeRun_size]; simp; omega)
          (eval_copy_word (x := z5) (d := msL) (s := msR)
            (by rw [hz5Regs msR (by decide)]; simp +decide [z4, Data.set, Function.update]; rfl)
            (by omega))
        set z6 := z5.set msL (.inl hi)
        let g1 : ℕ → ℝ := fun t ↦ if hlt : t < l then g t else if h2 : t < hi then
          out[t - l]'(by omega) else 0
        have hg1_slice_l : sliceList g1 0 l = sliceList g 0 l := by
          simp only [sliceList, Nat.sub_zero, Nat.zero_add]
          exact List.map_congr_left fun t ht ↦ by
            have : t < l := List.mem_range.1 ht; simp [g1, this]
        have hg1_slice_r : sliceList g1 l hi = out := by
          refine List.ext_getElem (by simp [sliceList, houtLen]) fun t ht1 ht2 ↦ ?_
          simp only [sliceList, List.getElem_map, List.getElem_range]
          have h1 : ¬(l + t < l) := by omega
          have h2 : l + t < hi := by omega
          simp [g1, h1, h2]
        have hperm1 : (sliceList g1 0 hi).Perm (sliceList f 0 hi) := by
          rw [← sliceList_append g1 (Nat.zero_le l) (by omega),
            ← sliceList_append f (Nat.zero_le l) (by omega), hg1_slice_l, hg1_slice_r]
          exact hperm.append houtPerm
        have hsort1 : ∀ q' < q + 1, ∀ i j, q' * (2 * width) ≤ i → i < j →
            j < min ((q' + 1) * (2 * width)) n → g1 i ≤ g1 j := by
          intro q' hq' i j h1 h2 h3
          by_cases hqq : q' < q
          · have hj_lt : j < l := by
              have : (q' + 1) * (2 * width) ≤ 2 * q * width := by nlinarith
              rw [hl_eq]; omega
            have hi_lt : i < l := h2.trans hj_lt
            simp only [g1, hi_lt, hj_lt, ↓reduceDIte]
            exact hsort q' hqq i j h1 h2 h3
          · have hqeq : q' = q := by omega
            rw [hqeq] at h1 h3
            have hi_ge : l ≤ i := by rw [hl_eq]; linarith
            have hj_lt : j < hi := by
              rw [hhi_eq]
              have hmul : (q + 1) * (2 * width) = 2 * (q + 1) * width := by ring
              omega
            have hi_lt : i < hi := h2.trans hj_lt
            have hni : ¬(i < l) := by omega
            have hnj : ¬(j < l) := by omega
            simp only [g1, hni, hnj, hi_lt, hj_lt, ↓reduceDIte]
            exact List.pairwise_iff_getElem.1 houtPW (i - l) (j - l)
              (by omega) (by omega) (by omega)
        have hz6_tmp : ∀ t < hi, z6.mem (tmpAddr + t) = .inr (g1 t) := by
          intro t ht
          by_cases htl : t < l
          · simp only [g1, htl, ↓reduceDIte]
            have h1 := hz5Pres (tmpAddr + t) (Or.inl (by omega))
            simpa [z6, z4, z3, z2, z1, Data.set] using h1.trans (hzTmp t htl)
          · simp only [g1, htl, ht, ↓reduceDIte]
            have h1 := hz5Out (t - l) (by omega)
            rwa [show tmpAddr + l + (t - l) = tmpAddr + t by omega] at h1
        have hz6_pres : ∀ a, (a < tmpAddr ∨ tmpAddr + hi ≤ a) → z6.mem a = x.mem a := by
          intro a ha
          have h1 := hz5Pres a (by rcases ha with h | h <;> [left; right] <;> omega)
          have h2 := hzPres a (by rcases ha with h | h <;> [left; right] <;> omega)
          simpa [z6, z4, z3, z2, z1, Data.set] using h1.trans h2
        have hz6_regs : ∀ reg : Fin 24,
            reg ∉ [msL, msM, msR, msI, msJ, msK, msVi, msVj, msA1, msA2] →
            z6.regs reg = x.regs reg := by
          intro reg hreg
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
          obtain ⟨rL, rM, rR, rI, rJ, rK, rVi, rVj, rA1, rA2⟩ := hreg
          have h1 : z6.regs reg = z5.regs reg := by simp +decide [z6, Data.set, Function.update, rL]
          rw [h1, hz5Regs reg (by simp [rI, rJ, rK, rVi, rVj, rA1, rA2])]
          simp only [z4, z3, z2, z1, Data.set, Function.update, rR, rM]
          exact hzRegs reg (by simp [rL, rM, rR, rI, rJ, rK, rVi, rVj, rA1, rA2])
        have hprog : l < hi := by omega
        obtain ⟨z', g', stR, hR', hstR, hpermF, hsortF, hzTmpF, hzPresF, hzRegsF⟩ :=
          ih (n - hi) (by omega) (q + 1) z6 g1 (by rw [hhi_eq])
            (by rw [← hhi_eq]; simp +decide [z6, Data.set, Function.update])
            hz6_regs (by rw [← hhi_eq]; exact hz6_tmp) (by rw [← hhi_eq]; exact hz6_pres)
            (by rw [← hhi_eq]; exact hperm1) hsort1
        have hbodyR := hs1.seq (hR2.seq (hs3.seq (hR4.seq (hRM.seq hR6))))
        refine ⟨z', g', _, RRuns.while_step hLoopAt hLoopPC hc hbodyR hR', ?_,
          hpermF, hsortF, hzTmpF, hzPresF, hzRegsF⟩
        have hdiff_pos : 1 ≤ hi - l := by omega
        omega
      · have hle : l = n := by omega
        have hc := eval_cWordLt (w := w) hzL hzN (by omega) (by omega)
        simp only [hln, decide_false] at hc
        refine ⟨z, g, 2, RRuns.while_false hLoopAt hLoopPC hc, by omega,
          hle ▸ hperm, fun q' i j h1 h2 h3 ↦ ?_, hle ▸ hzTmp, hle ▸ hzPres, hzRegs⟩
        have hqlt : q' < q := by
          have : n ≤ 2 * q * width := by dsimp only [l] at hle; omega
          by_contra hge; push Not at hge
          have : n ≤ q' * (2 * width) := by nlinarith
          omega
        exact hsort q' hqlt i j h1 h2 h3
  obtain ⟨zMid, g, stL, hRL, hstL, hperm, hsort, hzTmp, hzPres, hzRegs⟩ :=
    hloop n 0 x1 (fun _ ↦ 0) (by simp) (by simp +decide [x1, Data.set, Function.update])
      (fun reg hreg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        simp +decide [x1, Data.set, Function.update, hreg.1])
      (fun _ h ↦ by simp at h) (fun _ _ ↦ rfl) (by simp [sliceList_nil]) (fun _ h ↦ by omega)
  have hDisjRev : tmpAddr + n ≤ baseAddr ∨ baseAddr + n ≤ tmpAddr := hDisj.symm
  obtain ⟨y, hRC, hyCopy, hyPres, hyRegs⟩ := rCopyRange_spec
    (rSrc := msTmp) (rDst := msBase) (rN := msN) (rI := msI) (rA1 := msA1) (rA2 := msA2)
    (rVal := msVi) (rOne := msOne)
    (by decide) (by decide) hCopyAt hCopyPC
    ((hzRegs msTmp (by decide)).trans hTmp) ((hzRegs msBase (by decide)).trans hBase)
    ((hzRegs msN (by decide)).trans hN) ((hzRegs msOne (by decide)).trans hOne)
    hTmpW hBaseW hDisjRev (fun t ht ↦ by rw [hzTmp t ht]; rfl)
  have hRC' : RRuns w p (basePC + 1 + rMergePassLoop.size)
      (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne) zMid y (7 * n + 3) := by
    rwa [rMergePassLoop_size, show basePC + 1 + 49 = basePC + 50 by omega]
  have hTail : RRuns w p (basePC + (rConstW msL 0).size)
      (.seq rMergePassLoop (rCopyRange msTmp msBase msN msI msA1 msA2 msVi msOne))
      x1 y (stL + (7 * n + 3)) := by
    simpa using hRL.seq hRC'
  refine ⟨y, g, _, h1.seq hTail, by omega, hperm, hsort,
    fun t ht ↦ (hyCopy t ht).trans (hzTmp t ht),
    fun a ha1 ha2 ↦ (hyPres a ha1).trans (hzPres a ha2),
    fun reg hreg ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
  obtain ⟨rL, rM, rR, rI, rJ, rK, rVi, rVj, rA1, rA2⟩ := hreg
  rw [hyRegs reg (by simp [rI, rA1, rA2, rVi])]
  exact hzRegs reg (by simp [rL, rM, rR, rI, rJ, rK, rVi, rVj, rA1, rA2])

/-- **Complete specification of `rMergeSort`**: sorts an array of `n` exact real numbers in
`mem[baseAddr .. baseAddr + n - 1]` using scratch memory `mem[tmpAddr .. tmpAddr + n - 1]` in
`O(n log n)` real-RAM instructions, preserving all memory outside both buffers and all caller
registers `16..23`. -/
theorem rMergeSort_spec {w basePC : ℕ} {p : Program realRAM 24}
    (hAt : CodeAt p basePC rMergeSort) (hPC : basePC + rMergeSort.size < 2 ^ w)
    {baseAddr tmpAddr n : ℕ} {f : ℕ → ℝ} {x : Data realRAM 24}
    (hBaseW : baseAddr + n < 2 ^ w) (hTmpW : tmpAddr + n < 2 ^ w) (h2N : 2 * n + 2 < 2 ^ w)
    (hDisj : baseAddr + n ≤ tmpAddr ∨ tmpAddr + n ≤ baseAddr)
    (hBase : x.regs msBase = .inl baseAddr) (hTmp : x.regs msTmp = .inl tmpAddr)
    (hN : x.regs msN = .inl n)
    (hMem : ∀ t < n, x.mem (baseAddr + t) = .inr (f t)) :
    ∃ (y : Data realRAM 24) (g : ℕ → ℝ) (steps : ℕ),
      RRuns w p basePC rMergeSort x y steps ∧
      steps ≤ (40 * n + 13) * Nat.clog 2 n + 5 ∧
      (sliceList g 0 n).Perm (sliceList f 0 n) ∧
      (sliceList g 0 n).Pairwise (· ≤ ·) ∧
      (∀ t < n, y.mem (baseAddr + t) = .inr (g t)) ∧
      (∀ a, (a < baseAddr ∨ baseAddr + n ≤ a) → (a < tmpAddr ∨ tmpAddr + n ≤ a) →
        y.mem a = x.mem a) ∧
      (∀ reg : Fin 24, 16 ≤ reg.val → y.regs reg = x.regs reg) := by
  have hPC66 : basePC + 66 < 2 ^ w := rMergeSort_size ▸ hPC
  have h1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_constW (x := x) (d := msOne) (by omega))
  set x1 := x.set msOne (.inl 1)
  have hAt2 := codeAt_seq_right hAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hAt2) (by simp; omega)
    (eval_constW (x := x1) (d := msTwo) (by omega))
  set x2 := x1.set msTwo (.inl 2)
  have hAt3 := codeAt_seq_right hAt2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hAt3) (by simp; omega)
    (eval_constW (x := x2) (d := msW) (by omega))
  set x3 := x2.set msW (.inl 1)
  have hLoopAt : CodeAt p (basePC + 3) rMergeSortLoop := by
    simpa [Nat.add_assoc, rSeqList_singleton] using codeAt_seq_right hAt3
  have hLoopPC : basePC + 3 + rMergeSortLoop.size < 2 ^ w := by rw [rMergeSortLoop_size]; omega
  have hloop : ∀ (rem stepIdx : ℕ) (z : Data realRAM 24) (h : ℕ → ℝ),
      stepIdx + rem = Nat.clog 2 n →
      let width := 2 ^ stepIdx
      z.regs msW = .inl width →
      z.regs msBase = .inl baseAddr → z.regs msTmp = .inl tmpAddr →
      z.regs msN = .inl n → z.regs msOne = .inl 1 → z.regs msTwo = .inl 2 →
      (∀ t < n, z.mem (baseAddr + t) = .inr (h t)) →
      (sliceList h 0 n).Perm (sliceList f 0 n) →
      RunsSorted h n width →
      ∃ (y : Data realRAM 24) (g : ℕ → ℝ) (st : ℕ),
        RRuns w p (basePC + 3) rMergeSortLoop z y st ∧
        st ≤ (40 * n + 13) * rem + 2 ∧
        (sliceList g 0 n).Perm (sliceList f 0 n) ∧
        (sliceList g 0 n).Pairwise (· ≤ ·) ∧
        (∀ t < n, y.mem (baseAddr + t) = .inr (g t)) ∧
        (∀ a, (a < baseAddr ∨ baseAddr + n ≤ a) → (a < tmpAddr ∨ tmpAddr + n ≤ a) →
          y.mem a = z.mem a) ∧
        (∀ reg : Fin 24, 16 ≤ reg.val → y.regs reg = z.regs reg) := by
    intro rem
    induction rem with
    | zero =>
      intro stepIdx z h hsum width hzW hzB hzT hzN hzO hzTwo hzMem hperm hRS
      have hge : n ≤ width := by
        have : stepIdx = Nat.clog 2 n := by omega
        subst this; exact Nat.le_pow_clog (by decide) n
      have hwidW : width < 2 ^ w := by
        dsimp only [width]
        cases h0 : stepIdx with
        | zero => omega
        | succ k =>
          have hlt : 2 ^ k < n := by
            by_contra h1; push Not at h1
            have : Nat.clog 2 n ≤ k := Nat.clog_le_of_le_pow h1
            omega
          rw [pow_succ]; omega
      have hc := eval_cWordLt (w := w) hzW hzN hwidW (by omega)
      have hnot : ¬(width < n) := by omega
      simp only [hnot, decide_false] at hc
      have hpw : (sliceList h 0 n).Pairwise (· ≤ ·) := by
        rw [sliceList_pairwise_iff]
        intro i j _ hij hjn
        exact hRS 0 i j (by omega) hij (by simp; omega)
      exact ⟨z, h, 2, RRuns.while_false hLoopAt hLoopPC hc, by simp, hperm, hpw, hzMem,
        fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | succ rem ih =>
      intro stepIdx z h hsum width hzW hzB hzT hzN hzO hzTwo hzMem hperm hRS
      by_cases hlt : width < n
      · have hc := eval_cWordLt (w := w) hzW hzN (by omega) (by omega)
        simp only [hlt, decide_true] at hc
        have hBody := codeAt_while_body hLoopAt
        have hPassAt := codeAt_seq_left hBody
        have hMulAt := codeAt_seq_right hBody
        obtain ⟨z1, h1, stP, hRP, hstP, hperm1, hRS1, hz1Mem, hz1Pres, hz1Regs⟩ :=
          rMergePass_spec hPassAt (by rw [rMergePass_size]; omega)
            Nat.one_le_two_pow hBaseW hTmpW (by omega) hDisj hzB hzT hzN hzW hzO hzMem hRS
        have hmul := RRuns.op (w := w) hMulAt (by rw [rMergePass_size]; omega)
          (eval_wordMul (x := z1) (d := msW) (a := msW) (b := msTwo)
            ((hz1Regs msW (by decide)).trans hzW)
            ((hz1Regs msTwo (by decide)).trans hzTwo) (by omega) (by omega) (by omega))
        set z2 := z1.set msW (.inl (width * 2))
        have hpow_eq : width * 2 = 2 ^ (stepIdx + 1) := by dsimp only [width]; rw [pow_succ]
        have hRS1' : RunsSorted h1 n (2 ^ (stepIdx + 1)) := by
          rwa [show 2 * width = 2 ^ (stepIdx + 1) by rw [mul_comm]; exact hpow_eq] at hRS1
        obtain ⟨y, g, stR, hRR, hstR, hpermF, hpwF, hyMem, hyPres, hyRegs⟩ :=
          ih (stepIdx + 1) z2 h1 (by omega)
            (by rw [← hpow_eq]; simp +decide [z2, Data.set, Function.update])
            (by simp +decide [z2, Data.set, Function.update,
              (hz1Regs msBase (by decide)).trans hzB])
            (by simp +decide [z2, Data.set, Function.update, (hz1Regs msTmp (by decide)).trans hzT])
            (by simp +decide [z2, Data.set, Function.update, (hz1Regs msN (by decide)).trans hzN])
            (by simp +decide [z2, Data.set, Function.update, (hz1Regs msOne (by decide)).trans hzO])
            (by simp +decide [z2, Data.set, Function.update,
              (hz1Regs msTwo (by decide)).trans hzTwo])
            hz1Mem (hperm1.trans hperm) hRS1'
        refine ⟨y, g, _, RRuns.while_step hLoopAt hLoopPC hc (hRP.seq hmul) hRR, ?_,
          hpermF, hpwF, hyMem, fun a ha1 ha2 ↦ (hyPres a ha1 ha2).trans (hz1Pres a ha1 ha2),
          fun reg hreg ↦ ?_⟩
        · have hmul_step : (40 * n + 13) * (rem + 1) + 2 =
              (40 * n + 13) * rem + 2 + (40 * n + 13) := by
            ring
          omega
        · rw [hyRegs reg hreg]
          have hneW : reg ≠ msW := fun heq ↦ by rw [heq] at hreg; simp at hreg
          have hnotIn : reg ∉ [msL, msM, msR, msI, msJ, msK, msVi, msVj, msA1, msA2] := by
            intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp at hreg
          simp only [z2, Data.set, Function.update, hneW]
          exact hz1Regs reg hnotIn
      · have hwidW : width < 2 ^ w := by
          have hle1 : width ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by decide) (by omega)
          have h2c : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
            cases hc0 : Nat.clog 2 n with
            | zero => simp
            | succ k =>
              have hlt' : 2 ^ k < n := by
                by_contra h1; push Not at h1
                have : Nat.clog 2 n ≤ k := Nat.clog_le_of_le_pow h1
                omega
              rw [pow_succ]; omega
          omega
        have hc := eval_cWordLt (w := w) hzW hzN hwidW (by omega)
        simp only [hlt, decide_false] at hc
        have hpw : (sliceList h 0 n).Pairwise (· ≤ ·) := by
          rw [sliceList_pairwise_iff]
          intro i j _ hij hjn
          exact hRS 0 i j (by omega) hij (by simp; omega)
        exact ⟨z, h, 2, RRuns.while_false hLoopAt hLoopPC hc, by omega, hperm, hpw, hzMem,
          fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨y, g, st, hRL, hst, hperm, hpw, hyMem, hyPres, hyRegs⟩ :=
    hloop (Nat.clog 2 n) 0 x3 f (by omega)
      (by simp +decide [x3, Data.set, Function.update]) (by simp +decide [x3, x2, x1, Data.set,
        Function.update,
        hBase])
      (by simp +decide [x3, x2, x1, Data.set, Function.update, hTmp]) (by simp +decide [x3, x2, x1,
        Data.set,
        Function.update, hN])
      (by simp +decide [x3, x2, x1, Data.set, Function.update]) (by simp +decide [x3, x2, Data.set,
        Function.update])
      hMem (List.Perm.refl _) (fun q i j h1 h2 h3 ↦ by simp at h1 h3; omega)
  have hRL' : RRuns w p
      (basePC + (rConstW msOne 1).size + (rConstW msTwo 2).size + (rConstW msW 1).size)
      rMergeSortLoop x3 y st := by
    simpa [Nat.add_assoc] using hRL
  refine ⟨y, g, _, h1.seq (h2.seq (h3.seq hRL')), by omega, hperm, hpw, hyMem, hyPres,
    fun reg hreg ↦ ?_⟩
  rw [hyRegs reg hreg]
  have h1' : reg ≠ msW := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h2' : reg ≠ msTwo := fun heq ↦ by rw [heq] at hreg; simp at hreg
  have h3' : reg ≠ msOne := fun heq ↦ by rw [heq] at hreg; simp at hreg
  simp +decide [x3, x2, x1, Data.set, Function.update, h1', h2', h3']

end Papers.arxiv_2604_23330

end
