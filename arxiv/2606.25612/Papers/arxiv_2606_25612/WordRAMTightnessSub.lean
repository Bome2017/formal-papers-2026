module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.WordRAMGeneralMSR
import Mathlib.Tactic.Ring

/-!
# Submatrix Copy, Submatrix Extract, and Identity-Fill Word-RAM Subroutines

Reusable deterministic, width-blind Word-RAM building blocks supporting the three-layered Boolean
matrix multiplication tightness reduction in `WordRAMTightness.lean` (`main.tex:376`).

## Main definitions

* `Papers.arxiv_2606_25612.copySubMatCode`: copy a `rows × cols` matrix into a subblock of a
  larger matrix.
* `Papers.arxiv_2606_25612.extractSubMatCode`: extract a column slice of a matrix.
* `Papers.arxiv_2606_25612.writeIdCode`: write the identity array `0, 1, ..., len - 1`.

## Main results

* `Papers.arxiv_2606_25612.copySubMatCode_spec`, `extractSubMatCode_spec`, `writeIdCode_spec`:
  exact functional correctness, memory framing, and instruction bounds.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM

section TightnessHelpers

private abbrev sRows : Fin 14 := 0
private abbrev sCols : Fin 14 := 1
private abbrev sSrc : Fin 14 := 2
private abbrev sDst : Fin 14 := 3
private abbrev sDCols : Fin 14 := 4
private abbrev sROff : Fin 14 := 5
private abbrev sCOff : Fin 14 := 6
private abbrev s1 : Fin 14 := 7
private abbrev sI : Fin 14 := 8
private abbrev sJ : Fin 14 := 9
private abbrev sRSrc : Fin 14 := 10
private abbrev sRDst : Fin 14 := 11
private abbrev sAddr : Fin 14 := 12
private abbrev sVal : Fin 14 := 13

private def copySubMatInner : Code .standard 14 :=
  ram[
    sAddr ← sRSrc + sJ;
    sVal ← *sAddr;
    sAddr ← sRDst + sJ;
    *sAddr ← sVal;
    sJ ← sJ + s1
  ]

private def copySubMatOuter : Code .standard 14 :=
  .seq (ram[
    sRSrc ← sI * sCols;
    sRSrc ← sSrc + sRSrc;
    sRDst ← sROff + sI;
    sRDst ← sRDst * sDCols;
    sRDst ← sDst + sRDst;
    sRDst ← sRDst + sCOff;
    sJ ← #0
  ]) (.seq (.loop (.lt sJ sCols) copySubMatInner) (ram[ sI ← sI + s1 ]))

/-- Copy a `rows × cols` matrix from `srcBase` into block `[rowOff, rowOff + rows) ×
[colOff, colOff + cols)` of a `dstRows × dstCols` matrix at `dstBase`. -/
def copySubMatCode : Code .standard 14 :=
  .seq (ram[ s1 ← #1; sI ← #0 ]) (.loop (.lt sI sRows) copySubMatOuter)

theorem isRandFree_copySubMatCode : copySubMatCode.IsRandFree := by
  simp [copySubMatCode, copySubMatOuter, copySubMatInner, Code.IsRandFree]

theorem not_readsWidth_copySubMatCode : ¬ copySubMatCode.ReadsWidth := by
  simp [copySubMatCode, copySubMatOuter, copySubMatInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `copySubMatCode` in `rows * (cols * 7 + 12) + 4` instructions. -/
theorem copySubMatCode_spec {rows cols dstRows dstCols rowOff colOff srcBase dstBase w : ℕ}
    (hR : rowOff + rows ≤ dstRows) (hC : colOff + cols ≤ dstCols)
    (hd : DisjointRange dstBase (dstRows * dstCols) srcBase (rows * cols))
    (hfit : Fits w (max (srcBase + rows * cols) (dstBase + dstRows * dstCols) +
      rows + cols + dstRows + dstCols + 4))
    {x : Data 14}
    (h0 : x.regs 0 = rows) (h1 : x.regs 1 = cols) (h2 : x.regs 2 = srcBase)
    (h3 : x.regs 3 = dstBase) (h4 : x.regs 4 = dstCols)
    (h5 : x.regs 5 = rowOff) (h6 : x.regs 6 = colOff) :
    ∃ y : Data 14,
      ExecWithin w copySubMatCode x y (rows * (cols * 7 + 12) + 4) ∧
      (∀ (i : Fin rows) (j : Fin cols),
        y.mem (dstBase + (rowOff + i.val) * dstCols + (colOff + j.val)) =
          x.mem (srcBase + i.val * cols + j.val)) ∧
      (∀ addr,
        (∀ (i : Fin rows) (j : Fin cols),
          addr ≠ dstBase + (rowOff + i.val) * dstCols + (colOff + j.val)) →
        y.mem addr = x.mem addr) := by
  have hfSrc : Fits w (srcBase + rows * cols) :=
    hfit.of_le (by have := le_max_left (srcBase + rows * cols) (dstBase + dstRows * dstCols); omega)
  have hfDst : Fits w (dstBase + dstRows * dstCols) :=
    hfit.of_le (by have := le_max_right (srcBase + rows * cols) (dstBase + dstRows * dstCols)
                   omega)
  let p1 := x.set s1 1; let p2 := p1.set sI 0
  have ep1 : ExecWithin (B := .standard) w (.op (.const s1 1)) x p1 1 :=
    execConst (hfit.of_le (by omega))
  have ep2 : ExecWithin (B := .standard) w (.op (.const sI 0)) p1 p2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let OInv : ℕ → Data 14 → Prop := fun i s ↦
    s.regs sRows = rows ∧ s.regs sCols = cols ∧ s.regs sSrc = srcBase ∧ s.regs sDst = dstBase ∧
    s.regs sDCols = dstCols ∧ s.regs sROff = rowOff ∧ s.regs sCOff = colOff ∧ s.regs s1 = 1 ∧
    (∀ (i' : Fin rows), i'.val < i → ∀ j' : Fin cols,
      s.mem (dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val)) =
        x.mem (srcBase + i'.val * cols + j'.val)) ∧
    (∀ addr, (∀ (i' : Fin rows) (j' : Fin cols),
      addr ≠ dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val)) →
      s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := rows) (T := cols * 7 + 10)
    (index := sI) (limit := sRows) (body := copySubMatOuter) (x := p2) OInv
    (fun s hs ↦ hs.1)
    (fun s hs hi_lt ↦ by
      set i := s.regs sI with hi_eq
      let iFin : Fin rows := ⟨i, hi_lt⟩
      have hiC : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols (by omega)
      have hiC2 : i * cols + cols = (i + 1) * cols := by ring
      have hriDC : (rowOff + i + 1) * dstCols ≤ dstRows * dstCols :=
        Nat.mul_le_mul_right dstCols (by omega)
      have hriDC2 : (rowOff + i) * dstCols + dstCols = (rowOff + i + 1) * dstCols := by ring
      let a1 := s.set sRSrc (i * cols)
      let a2 := a1.set sRSrc (srcBase + i * cols)
      let a3 := a2.set sRDst (rowOff + i)
      let a4 := a3.set sRDst ((rowOff + i) * dstCols)
      let a5 := a4.set sRDst (dstBase + (rowOff + i) * dstCols)
      let a6 := a5.set sRDst (dstBase + (rowOff + i) * dstCols + colOff)
      let a7 := a6.set sJ 0
      have ea1 : ExecWithin (B := .standard) w (.op (.bin .mul sRSrc sI sCols)) s a1 1 :=
        execBin (by simp [BinOp.eval, hi_eq.symm, hs.2.1]) (hfSrc.of_le (by omega))
      have ea2 : ExecWithin (B := .standard) w (.op (.bin .add sRSrc sSrc sRSrc)) a1 a2 1 :=
        execBin (by simp [BinOp.eval, a1, sSrc, sRSrc, hs.2.2.1]) (hfSrc.of_le (by omega))
      have ea3 : ExecWithin (B := .standard) w (.op (.bin .add sRDst sROff sI)) a2 a3 1 :=
        execBin (by simp [BinOp.eval, a2, a1, sROff, sI, sRSrc, hs.2.2.2.2.2.1, hi_eq.symm])
          (hfit.of_le (by omega))
      have ea4 : ExecWithin (B := .standard) w (.op (.bin .mul sRDst sRDst sDCols)) a3 a4 1 :=
        execBin (by simp [BinOp.eval, a3, a2, a1, sRDst, sDCols, sRSrc, hs.2.2.2.2.1])
          (hfDst.of_le (by omega))
      have ea5 : ExecWithin (B := .standard) w (.op (.bin .add sRDst sDst sRDst)) a4 a5 1 :=
        execBin (by simp [BinOp.eval, a4, a3, a2, a1, sDst, sRDst, sRSrc, hs.2.2.2.1])
          (hfDst.of_le (by omega))
      have ea6 : ExecWithin (B := .standard) w (.op (.bin .add sRDst sRDst sCOff)) a5 a6 1 :=
        execBin (by simp [BinOp.eval, a5, a4, a3, a2, a1, sRDst, sCOff, sRSrc, hs.2.2.2.2.2.2.1])
          (hfDst.of_le (by omega))
      have ea7 : ExecWithin (B := .standard) w (.op (.const sJ 0)) a6 a7 1 :=
        execConst (hfit.of_le (Nat.zero_le _))
      let IInv : ℕ → Data 14 → Prop := fun j t ↦
        t.regs sRows = rows ∧ t.regs sCols = cols ∧ t.regs sSrc = srcBase ∧ t.regs sDst = dstBase ∧
        t.regs sDCols = dstCols ∧ t.regs sROff = rowOff ∧ t.regs sCOff = colOff ∧ t.regs s1 = 1 ∧
        t.regs sI = i ∧ t.regs sRSrc = srcBase + i * cols ∧
        t.regs sRDst = dstBase + (rowOff + i) * dstCols + colOff ∧
        (∀ (i' : Fin rows), i'.val < i → ∀ j' : Fin cols,
          t.mem (dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val)) =
            x.mem (srcBase + i'.val * cols + j'.val)) ∧
        (∀ j' : Fin cols, j'.val < j →
          t.mem (dstBase + (rowOff + i) * dstCols + (colOff + j'.val)) =
            x.mem (srcBase + i * cols + j'.val)) ∧
        (∀ addr, (∀ (i' : Fin rows) (j' : Fin cols),
          addr ≠ dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val)) →
          t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := cols) (T := 5)
        (index := sJ) (limit := sCols) (body := copySubMatInner) (x := a7) IInv
        (fun t ht ↦ ht.2.1)
        (fun t ht hj_lt ↦ by
          set j := t.regs sJ with hj_eq
          let jFin : Fin cols := ⟨j, hj_lt⟩
          have hsrc_mem : t.mem (srcBase + i * cols + j) = x.mem (srcBase + i * cols + j) := by
            apply ht.2.2.2.2.2.2.2.2.2.2.2.2.2
            intro i' j' hEq
            have hin_dst : dstBase ≤ dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val) ∧
                dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val) <
                  dstBase + dstRows * dstCols := by
              have hi' := i'.isLt
              have h1 := Nat.mul_le_mul_right dstCols (by omega : rowOff + i'.val + 1 ≤ dstRows)
              have h2 : (rowOff + i'.val) * dstCols + dstCols =
                (rowOff + i'.val + 1) * dstCols := by ring
              have := j'.isLt; omega
            have hnot := hd.symm.not_mem_of_mem (x := srcBase + i * cols + j) ⟨by omega, by omega⟩
            exact hnot (hEq ▸ hin_dst)
          let t1 := t.set sAddr (srcBase + i * cols + j)
          let t2 := t1.set sVal (x.mem (srcBase + i * cols + j))
          let t3 := t2.set sAddr (dstBase + (rowOff + i) * dstCols + (colOff + j))
          let t4 := t3.write (dstBase + (rowOff + i) * dstCols + (colOff + j))
            (x.mem (srcBase + i * cols + j))
          let t5 := t4.set sJ (j + 1)
          have et1 : ExecWithin (B := .standard) w (.op (.bin .add sAddr sRSrc sJ)) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.2.2.2.2.2.2.2.1, hj_eq.symm])
              (hfSrc.of_le (by omega))
          have et2 : ExecWithin (B := .standard) w (.op (.load sVal sAddr)) t1 t2 1 :=
            execLoad (addr := srcBase + i * cols + j) (by simp [t1]) (by simpa [t1] using hsrc_mem)
          have et3 : ExecWithin (B := .standard) w (.op (.bin .add sAddr sRDst sJ)) t2 t3 1 :=
            execBin (by
              simp [BinOp.eval, t2, t1, sRDst, sJ, sVal, sAddr, ht.2.2.2.2.2.2.2.2.2.2.1,
                hj_eq.symm]; omega) (hfDst.of_le (by omega))
          have et4 : ExecWithin (B := .standard) w (.op (.store sAddr sVal)) t3 t4 1 :=
            execStore (by simp [t3]) (by simp [t3, t2, sAddr, sVal])
          have et5 : ExecWithin (B := .standard) w (.op (.bin .add sJ sJ s1)) t4 t5 1 :=
            execBin (by simp [BinOp.eval, t4, t3, t2, t1, sJ, s1, sVal, sAddr, hj_eq.symm,
              ht.2.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
          refine ⟨t5, (et1.seq (et2.seq (et3.seq (et4.seq et5)))).mono (by decide),
            ⟨by simp [t5, t4, t3, t2, t1, sRows, sJ, sAddr, sVal, ht.1],
             by simp [t5, t4, t3, t2, t1, sCols, sJ, sAddr, sVal, ht.2.1],
             by simp [t5, t4, t3, t2, t1, sSrc, sJ, sAddr, sVal, ht.2.2.1],
             by simp [t5, t4, t3, t2, t1, sDst, sJ, sAddr, sVal, ht.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sDCols, sJ, sAddr, sVal, ht.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sROff, sJ, sAddr, sVal, ht.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sCOff, sJ, sAddr, sVal, ht.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, s1, sJ, sAddr, sVal, ht.2.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sI, sJ, sAddr, sVal, ht.2.2.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sRSrc, sJ, sAddr, sVal, ht.2.2.2.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, sRDst, sJ, sAddr, sVal, ht.2.2.2.2.2.2.2.2.2.2.1],
             fun i' hi' j' ↦ by
               have hne : dstBase + (rowOff + i'.val) * dstCols + (colOff + j'.val) ≠
                   dstBase + (rowOff + i) * dstCols + (colOff + j) := by
                 have h1 := Nat.mul_le_mul_right dstCols (by omega : rowOff + i'.val + 1 ≤
                   rowOff + i)
                 have h2 : (rowOff + i'.val) * dstCols + dstCols =
                   (rowOff + i'.val + 1) * dstCols := by ring
                 have := j'.isLt; omega
               simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                 Function.update_of_ne hne]
               exact ht.2.2.2.2.2.2.2.2.2.2.2.1 i' hi' j',
             fun j' hj' ↦ by
               by_cases hjeq : j'.val = j
               · rw [hjeq]; simp [t5, t4]
               · have hne : dstBase + (rowOff + i) * dstCols + (colOff + j'.val) ≠
                     dstBase + (rowOff + i) * dstCols + (colOff + j) := by omega
                 simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                   Function.update_of_ne hne]
                 exact ht.2.2.2.2.2.2.2.2.2.2.2.2.1 j' (by omega),
             fun addr hnot ↦ by
               have hne : addr ≠ dstBase + (rowOff + i) * dstCols + (colOff + j) := hnot iFin jFin
               simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                 Function.update_of_ne hne]
               exact ht.2.2.2.2.2.2.2.2.2.2.2.2.2 addr hnot⟩, by simp [t5]⟩)
        (by simp [a7])
        ⟨by simp [a7, a6, a5, a4, a3, a2, a1, sRows, sJ, sRDst, sRSrc, hs.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sCols, sJ, sRDst, sRSrc, hs.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sSrc, sJ, sRDst, sRSrc, hs.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sDst, sJ, sRDst, sRSrc, hs.2.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sDCols, sJ, sRDst, sRSrc, hs.2.2.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sROff, sJ, sRDst, sRSrc, hs.2.2.2.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sCOff, sJ, sRDst, sRSrc, hs.2.2.2.2.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, s1, sJ, sRDst, sRSrc, hs.2.2.2.2.2.2.2.1],
         by simp [a7, a6, a5, a4, a3, a2, a1, sI, sJ, sRDst, sRSrc, hi_eq.symm],
         by simp [a7, a6, a5, a4, a3, a2, sRSrc, sJ, sRDst],
         by simp [a7, a6, sRDst, sJ],
         hs.2.2.2.2.2.2.2.2.1, fun _ h ↦ by simp [a7] at h, hs.2.2.2.2.2.2.2.2.2⟩
      let q1 := q.set sI (i + 1)
      have eq1 : ExecWithin (B := .standard) w (.op (.bin .add sI sI s1)) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.2.2.2.2.2.2.2.1, hqP.2.2.2.2.2.2.2.1])
          (hfit.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt sJ sCols) copySubMatInner) a7 q (cols * 7 + 2) :=
        hq_ex.mono (by simp [a7])
      refine ⟨q1, ((ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq ea7)))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨by simp [q1, sRows, sI, hqP.1], by simp [q1, sCols, sI, hqP.2.1],
         by simp [q1, sSrc, sI, hqP.2.2.1], by simp [q1, sDst, sI, hqP.2.2.2.1],
         by simp [q1, sDCols, sI, hqP.2.2.2.2.1], by simp [q1, sROff, sI, hqP.2.2.2.2.2.1],
         by simp [q1, sCOff, sI, hqP.2.2.2.2.2.2.1], by simp [q1, s1, sI, hqP.2.2.2.2.2.2.2.1],
         fun i' hi' j' ↦ by
           by_cases hieq : i'.val = i
           · rw [hieq]; exact hqP.2.2.2.2.2.2.2.2.2.2.2.2.1 j' j'.isLt
           · exact hqP.2.2.2.2.2.2.2.2.2.2.2.1 i' (by omega) j',
         hqP.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [p2])
    ⟨by simp [p2, p1, sRows, sI, s1, h0], by simp [p2, p1, sCols, sI, s1, h1],
     by simp [p2, p1, sSrc, sI, s1, h2], by simp [p2, p1, sDst, sI, s1, h3],
     by simp [p2, p1, sDCols, sI, s1, h4], by simp [p2, p1, sROff, sI, s1, h5],
     by simp [p2, p1, sCOff, sI, s1, h6], by simp [p2, p1, s1, sI],
     fun _ h _ ↦ by simp [p2] at h, fun _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w (.loop (.lt sI sRows) copySubMatOuter) p2 z
      (rows * (cols * 7 + 12) + 2) := hz_ex.mono (by simp [p2])
  exact ⟨z, ((ep1.seq ep2).seq hz_ex').mono (by omega),
    fun i j ↦ hzP.2.2.2.2.2.2.2.2.1 i i.isLt j, hzP.2.2.2.2.2.2.2.2.2⟩

private abbrev xRows : Fin 13 := 0
private abbrev xCols : Fin 13 := 1
private abbrev xSrc : Fin 13 := 2
private abbrev xSCols : Fin 13 := 3
private abbrev xCOff : Fin 13 := 4
private abbrev xDst : Fin 13 := 5
private abbrev x1 : Fin 13 := 6
private abbrev xI : Fin 13 := 7
private abbrev xJ : Fin 13 := 8
private abbrev xRSrc : Fin 13 := 9
private abbrev xRDst : Fin 13 := 10
private abbrev xAddr : Fin 13 := 11
private abbrev xVal : Fin 13 := 12

private def extractMatInner : Code .standard 13 :=
  ram[
    xAddr ← xRSrc + xJ;
    xVal ← *xAddr;
    xAddr ← xRDst + xJ;
    *xAddr ← xVal;
    xJ ← xJ + x1
  ]

private def extractMatOuter : Code .standard 13 :=
  .seq (ram[
    xRSrc ← xI * xSCols;
    xRSrc ← xSrc + xRSrc;
    xRSrc ← xRSrc + xCOff;
    xRDst ← xI * xCols;
    xRDst ← xDst + xRDst;
    xJ ← #0
  ]) (.seq (.loop (.lt xJ xCols) extractMatInner) (ram[ xI ← xI + x1 ]))

/-- Extract a `rows × cols` column slice starting at `colOff` from a `rows × srcCols` matrix at
`srcBase` into `dstBase` in `rows * (cols * 7 + 11) + 4` instructions. -/
def extractSubMatCode : Code .standard 13 :=
  .seq (ram[ x1 ← #1; xI ← #0 ]) (.loop (.lt xI xRows) extractMatOuter)

theorem isRandFree_extractSubMatCode : extractSubMatCode.IsRandFree := by
  simp [extractSubMatCode, extractMatOuter, extractMatInner, Code.IsRandFree]

theorem not_readsWidth_extractSubMatCode : ¬ extractSubMatCode.ReadsWidth := by
  simp [extractSubMatCode, extractMatOuter, extractMatInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `extractSubMatCode`. -/
theorem extractSubMatCode_spec {rows cols srcCols colOff srcBase dstBase w : ℕ}
    (hC : colOff + cols ≤ srcCols)
    (hd : DisjointRange dstBase (rows * cols) srcBase (rows * srcCols))
    (hfit : Fits w (max (srcBase + rows * srcCols) (dstBase + rows * cols) + rows + cols + 4))
    {x : Data 13}
    (h0 : x.regs 0 = rows) (h1 : x.regs 1 = cols) (h2 : x.regs 2 = srcBase)
    (h3 : x.regs 3 = srcCols) (h4 : x.regs 4 = colOff) (h5 : x.regs 5 = dstBase) :
    ∃ y : Data 13,
      ExecWithin w extractSubMatCode x y (rows * (cols * 7 + 11) + 4) ∧
      (∀ (i : Fin rows) (j : Fin cols),
        y.mem (dstBase + i.val * cols + j.val) =
          x.mem (srcBase + i.val * srcCols + (colOff + j.val))) ∧
      (∀ addr, ¬ (dstBase ≤ addr ∧ addr < dstBase + rows * cols) → y.mem addr = x.mem addr) := by
  have hfSrc : Fits w (srcBase + rows * srcCols) :=
    hfit.of_le (by have := le_max_left (srcBase + rows * srcCols) (dstBase + rows * cols); omega)
  have hfDst : Fits w (dstBase + rows * cols) :=
    hfit.of_le (by have := le_max_right (srcBase + rows * srcCols) (dstBase + rows * cols); omega)
  let p1 := x.set x1 1; let p2 := p1.set xI 0
  have ep1 : ExecWithin (B := .standard) w (.op (.const x1 1)) x p1 1 :=
    execConst (hfit.of_le (by omega))
  have ep2 : ExecWithin (B := .standard) w (.op (.const xI 0)) p1 p2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let OInv : ℕ → Data 13 → Prop := fun i s ↦
    s.regs xRows = rows ∧ s.regs xCols = cols ∧ s.regs xSrc = srcBase ∧ s.regs xSCols = srcCols ∧
    s.regs xCOff = colOff ∧ s.regs xDst = dstBase ∧ s.regs x1 = 1 ∧
    (∀ (i' : Fin rows), i'.val < i → ∀ j' : Fin cols,
      s.mem (dstBase + i'.val * cols + j'.val) =
        x.mem (srcBase + i'.val * srcCols + (colOff + j'.val))) ∧
    (∀ addr, ¬ (dstBase ≤ addr ∧ addr < dstBase + rows * cols) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := rows) (T := cols * 7 + 9)
    (index := xI) (limit := xRows) (body := extractMatOuter) (x := p2) OInv
    (fun s hs ↦ hs.1)
    (fun s hs hi_lt ↦ by
      set i := s.regs xI with hi_eq
      have hiSC : (i + 1) * srcCols ≤ rows * srcCols := Nat.mul_le_mul_right srcCols (by omega)
      have hiSC2 : i * srcCols + srcCols = (i + 1) * srcCols := by ring
      have hiC : (i + 1) * cols ≤ rows * cols := Nat.mul_le_mul_right cols (by omega)
      have hiC2 : i * cols + cols = (i + 1) * cols := by ring
      let a1 := s.set xRSrc (i * srcCols)
      let a2 := a1.set xRSrc (srcBase + i * srcCols)
      let a3 := a2.set xRSrc (srcBase + i * srcCols + colOff)
      let a4 := a3.set xRDst (i * cols)
      let a5 := a4.set xRDst (dstBase + i * cols)
      let a6 := a5.set xJ 0
      have ea1 : ExecWithin (B := .standard) w (.op (.bin .mul xRSrc xI xSCols)) s a1 1 :=
        execBin (by simp [BinOp.eval, hi_eq.symm, hs.2.2.2.1]) (hfSrc.of_le (by omega))
      have ea2 : ExecWithin (B := .standard) w (.op (.bin .add xRSrc xSrc xRSrc)) a1 a2 1 :=
        execBin (by simp [BinOp.eval, a1, xSrc, xRSrc, hs.2.2.1]) (hfSrc.of_le (by omega))
      have ea3 : ExecWithin (B := .standard) w (.op (.bin .add xRSrc xRSrc xCOff)) a2 a3 1 :=
        execBin (by simp [BinOp.eval, a2, a1, xRSrc, xCOff, hs.2.2.2.2.1]) (hfSrc.of_le (by omega))
      have ea4 : ExecWithin (B := .standard) w (.op (.bin .mul xRDst xI xCols)) a3 a4 1 :=
        execBin (by simp [BinOp.eval, a3, a2, a1, xI, xCols, xRSrc, hi_eq.symm, hs.2.1])
          (hfDst.of_le (by omega))
      have ea5 : ExecWithin (B := .standard) w (.op (.bin .add xRDst xDst xRDst)) a4 a5 1 :=
        execBin (by simp [BinOp.eval, a4, a3, a2, a1, xDst, xRDst, xRSrc, hs.2.2.2.2.2.1])
          (hfDst.of_le (by omega))
      have ea6 : ExecWithin (B := .standard) w (.op (.const xJ 0)) a5 a6 1 :=
        execConst (hfit.of_le (Nat.zero_le _))
      let IInv : ℕ → Data 13 → Prop := fun j t ↦
        t.regs xRows = rows ∧ t.regs xCols = cols ∧ t.regs xSrc = srcBase ∧
        t.regs xSCols = srcCols ∧ t.regs xCOff = colOff ∧ t.regs xDst = dstBase ∧
        t.regs x1 = 1 ∧ t.regs xI = i ∧ t.regs xRSrc = srcBase + i * srcCols + colOff ∧
        t.regs xRDst = dstBase + i * cols ∧
        (∀ (i' : Fin rows), i'.val < i → ∀ j' : Fin cols,
          t.mem (dstBase + i'.val * cols + j'.val) =
            x.mem (srcBase + i'.val * srcCols + (colOff + j'.val))) ∧
        (∀ j' : Fin cols, j'.val < j →
          t.mem (dstBase + i * cols + j'.val) =
            x.mem (srcBase + i * srcCols + (colOff + j'.val))) ∧
        (∀ addr, ¬ (dstBase ≤ addr ∧ addr < dstBase + rows * cols) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := cols) (T := 5)
        (index := xJ) (limit := xCols) (body := extractMatInner) (x := a6) IInv
        (fun t ht ↦ ht.2.1)
        (fun t ht hj_lt ↦ by
          set j := t.regs xJ with hj_eq
          have hsrc_mem : t.mem (srcBase + i * srcCols + (colOff + j)) =
              x.mem (srcBase + i * srcCols + (colOff + j)) :=
            ht.2.2.2.2.2.2.2.2.2.2.2.2 _
              (hd.symm.not_mem_of_mem (x := srcBase + i * srcCols + (colOff + j))
                ⟨by omega, by omega⟩)
          let t1 := t.set xAddr (srcBase + i * srcCols + (colOff + j))
          let t2 := t1.set xVal (x.mem (srcBase + i * srcCols + (colOff + j)))
          let t3 := t2.set xAddr (dstBase + i * cols + j)
          let t4 := t3.write (dstBase + i * cols + j)
            (x.mem (srcBase + i * srcCols + (colOff + j)))
          let t5 := t4.set xJ (j + 1)
          have et1 : ExecWithin (B := .standard) w (.op (.bin .add xAddr xRSrc xJ)) t t1 1 :=
            execBin (by simp [BinOp.eval, ht.2.2.2.2.2.2.2.2.1, hj_eq.symm]; omega)
              (hfSrc.of_le (by omega))
          have et2 : ExecWithin (B := .standard) w (.op (.load xVal xAddr)) t1 t2 1 :=
            execLoad (addr := srcBase + i * srcCols + (colOff + j)) (by simp [t1])
              (by simpa [t1] using hsrc_mem)
          have et3 : ExecWithin (B := .standard) w (.op (.bin .add xAddr xRDst xJ)) t2 t3 1 :=
            execBin (by simp [BinOp.eval, t2, t1, xRDst, xJ, xVal, xAddr,
              ht.2.2.2.2.2.2.2.2.2.1, hj_eq.symm]) (hfDst.of_le (by omega))
          have et4 : ExecWithin (B := .standard) w (.op (.store xAddr xVal)) t3 t4 1 :=
            execStore (by simp [t3]) (by simp [t3, t2, xAddr, xVal])
          have et5 : ExecWithin (B := .standard) w (.op (.bin .add xJ xJ x1)) t4 t5 1 :=
            execBin (by simp [BinOp.eval, t4, t3, t2, t1, xJ, x1, xVal, xAddr, hj_eq.symm,
              ht.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
          refine ⟨t5, (et1.seq (et2.seq (et3.seq (et4.seq et5)))).mono (by decide),
            ⟨by simp [t5, t4, t3, t2, t1, xRows, xJ, xAddr, xVal, ht.1],
             by simp [t5, t4, t3, t2, t1, xCols, xJ, xAddr, xVal, ht.2.1],
             by simp [t5, t4, t3, t2, t1, xSrc, xJ, xAddr, xVal, ht.2.2.1],
             by simp [t5, t4, t3, t2, t1, xSCols, xJ, xAddr, xVal, ht.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, xCOff, xJ, xAddr, xVal, ht.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, xDst, xJ, xAddr, xVal, ht.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, x1, xJ, xAddr, xVal, ht.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, xI, xJ, xAddr, xVal, ht.2.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, xRSrc, xJ, xAddr, xVal, ht.2.2.2.2.2.2.2.2.1],
             by simp [t5, t4, t3, t2, t1, xRDst, xJ, xAddr, xVal, ht.2.2.2.2.2.2.2.2.2.1],
             fun i' hi' j' ↦ by
               have hne : dstBase + i'.val * cols + j'.val ≠ dstBase + i * cols + j := by
                 have h1 := Nat.mul_le_mul_right cols (by omega : i'.val + 1 ≤ i)
                 have h2 : i'.val * cols + cols = (i'.val + 1) * cols := by ring
                 have := j'.isLt; omega
               simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                 Function.update_of_ne hne]
               exact ht.2.2.2.2.2.2.2.2.2.2.1 i' hi' j',
             fun j' hj' ↦ by
               by_cases hjeq : j'.val = j
               · rw [hjeq]; simp [t5, t4]
               · have hne : dstBase + i * cols + j'.val ≠ dstBase + i * cols + j := by omega
                 simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                   Function.update_of_ne hne]
                 exact ht.2.2.2.2.2.2.2.2.2.2.2.1 j' (by omega),
             fun addr hout ↦ by
               have hne : addr ≠ dstBase + i * cols + j := by omega
               simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                 Function.update_of_ne hne]
               exact ht.2.2.2.2.2.2.2.2.2.2.2.2 addr hout⟩, by simp [t5]⟩)
        (by simp [a6])
        ⟨by simp [a6, a5, a4, a3, a2, a1, xRows, xJ, xRDst, xRSrc, hs.1],
         by simp [a6, a5, a4, a3, a2, a1, xCols, xJ, xRDst, xRSrc, hs.2.1],
         by simp [a6, a5, a4, a3, a2, a1, xSrc, xJ, xRDst, xRSrc, hs.2.2.1],
         by simp [a6, a5, a4, a3, a2, a1, xSCols, xJ, xRDst, xRSrc, hs.2.2.2.1],
         by simp [a6, a5, a4, a3, a2, a1, xCOff, xJ, xRDst, xRSrc, hs.2.2.2.2.1],
         by simp [a6, a5, a4, a3, a2, a1, xDst, xJ, xRDst, xRSrc, hs.2.2.2.2.2.1],
         by simp [a6, a5, a4, a3, a2, a1, x1, xJ, xRDst, xRSrc, hs.2.2.2.2.2.2.1],
         by simp [a6, a5, a4, a3, a2, a1, xI, xJ, xRDst, xRSrc, hi_eq.symm],
         by simp [a6, a5, a4, a3, xRSrc, xJ, xRDst], by simp [a6, a5, xRDst, xJ],
         hs.2.2.2.2.2.2.2.1, fun _ h ↦ by simp [a6] at h, hs.2.2.2.2.2.2.2.2⟩
      let q1 := q.set xI (i + 1)
      have eq1 : ExecWithin (B := .standard) w (.op (.bin .add xI xI x1)) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.2.2.2.2.2.2.1, hqP.2.2.2.2.2.2.1])
          (hfit.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt xJ xCols) extractMatInner) a6 q (cols * 7 + 2) :=
        hq_ex.mono (by simp [a6])
      refine ⟨q1, ((ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq ea6))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨by simp [q1, xRows, xI, hqP.1], by simp [q1, xCols, xI, hqP.2.1],
         by simp [q1, xSrc, xI, hqP.2.2.1], by simp [q1, xSCols, xI, hqP.2.2.2.1],
         by simp [q1, xCOff, xI, hqP.2.2.2.2.1], by simp [q1, xDst, xI, hqP.2.2.2.2.2.1],
         by simp [q1, x1, xI, hqP.2.2.2.2.2.2.1],
         fun i' hi' j' ↦ by
           by_cases hieq : i'.val = i
           · rw [hieq]; exact hqP.2.2.2.2.2.2.2.2.2.2.2.1 j' j'.isLt
           · exact hqP.2.2.2.2.2.2.2.2.2.2.1 i' (by omega) j',
         hqP.2.2.2.2.2.2.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [p2])
    ⟨by simp [p2, p1, xRows, xI, x1, h0], by simp [p2, p1, xCols, xI, x1, h1],
     by simp [p2, p1, xSrc, xI, x1, h2], by simp [p2, p1, xSCols, xI, x1, h3],
     by simp [p2, p1, xCOff, xI, x1, h4], by simp [p2, p1, xDst, xI, x1, h5],
     by simp [p2, p1, x1, xI], fun _ h _ ↦ by simp [p2] at h, fun _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w (.loop (.lt xI xRows) extractMatOuter) p2 z
      (rows * (cols * 7 + 11) + 2) := hz_ex.mono (by simp [p2])
  exact ⟨z, ((ep1.seq ep2).seq hz_ex').mono (by omega),
    fun i j ↦ hzP.2.2.2.2.2.2.2.1 i i.isLt j, hzP.2.2.2.2.2.2.2.2⟩

private abbrev idLen : Fin 6 := 0
private abbrev idDst : Fin 6 := 1
private abbrev id1 : Fin 6 := 2
private abbrev idI : Fin 6 := 3
private abbrev idAddr : Fin 6 := 4

/-- Write `0, 1, ..., len - 1` into `[dst, dst + len)` in `len * 5 + 4` instructions. -/
def writeIdCode : Code .standard 6 :=
  .seq (ram[ id1 ← #1; idI ← #0 ])
    (.loop (.lt idI idLen) (ram[ idAddr ← idDst + idI; *idAddr ← idI; idI ← idI + id1 ]))

theorem isRandFree_writeIdCode : writeIdCode.IsRandFree := by
  simp [writeIdCode, Code.IsRandFree]

theorem not_readsWidth_writeIdCode : ¬ writeIdCode.ReadsWidth := by
  simp [writeIdCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Exact specification of `writeIdCode`. -/
theorem writeIdCode_spec {len dst w : ℕ} (hfit : Fits w (dst + len + 2)) {x : Data 6}
    (h0 : x.regs 0 = len) (h1 : x.regs 1 = dst) :
    ∃ y : Data 6,
      ExecWithin w writeIdCode x y (len * 5 + 4) ∧
      (∀ i < len, y.mem (dst + i) = i) ∧
      (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → y.mem addr = x.mem addr) := by
  let p1 := x.set id1 1; let p2 := p1.set idI 0
  have ep1 : ExecWithin (B := .standard) w (.op (.const id1 1)) x p1 1 :=
    execConst (hfit.of_le (by omega))
  have ep2 : ExecWithin (B := .standard) w (.op (.const idI 0)) p1 p2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let Inv : ℕ → Data 6 → Prop := fun i s ↦
    s.regs idLen = len ∧ s.regs idDst = dst ∧ s.regs id1 = 1 ∧
    (∀ i' < i, s.mem (dst + i') = i') ∧
    (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → s.mem addr = x.mem addr)
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := len) (T := 3)
    (index := idI) (limit := idLen)
    (body := ram[ idAddr ← idDst + idI; *idAddr ← idI; idI ← idI + id1 ]) (x := p2) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hi_lt ↦ by
      set i := s.regs idI with hi_eq
      let t1 := s.set idAddr (dst + i)
      let t2 := t1.write (dst + i) i
      let t3 := t2.set idI (i + 1)
      have e1 : ExecWithin (B := .standard) w (.op (.bin .add idAddr idDst idI)) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.2.1, hi_eq.symm]) (hfit.of_le (by omega))
      have e2 : ExecWithin (B := .standard) w (.op (.store idAddr idI)) t1 t2 1 :=
        execStore (by simp [t1]) (by simp [t1, idAddr, idI, hi_eq.symm])
      have e3 : ExecWithin (B := .standard) w (.op (.bin .add idI idI id1)) t2 t3 1 :=
        execBin (by simp [BinOp.eval, t2, t1, idI, id1, idAddr, hi_eq.symm, hs.2.2.1])
          (hfit.of_le (by omega))
      refine ⟨t3, (e1.seq (e2.seq e3)).mono (by decide),
        ⟨by simp [t3, t2, t1, idLen, idI, idAddr, hs.1],
         by simp [t3, t2, t1, idDst, idI, idAddr, hs.2.1],
         by simp [t3, t2, t1, id1, idI, idAddr, hs.2.2.1],
         fun i' hi' ↦ by
           by_cases heq : i' = i
           · subst heq; simp [t3, t2]
           · have hne : dst + i' ≠ dst + i := by omega
             simp only [t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
             exact hs.2.2.2.1 i' (by omega),
         fun addr hout ↦ by
           have hne : addr ≠ dst + i := by omega
           simp only [t3, t2, t1, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
           exact hs.2.2.2.2 addr hout⟩, by simp [t3]⟩)
    (by simp [p2])
    ⟨by simp [p2, p1, idLen, idI, id1, h0], by simp [p2, p1, idDst, idI, id1, h1],
     by simp [p2, p1, id1, idI], fun _ h ↦ by simp [p2] at h, fun _ _ ↦ rfl⟩
  have hz_ex' : ExecWithin w
      (.loop (.lt idI idLen) (ram[ idAddr ← idDst + idI; *idAddr ← idI; idI ← idI + id1 ]))
      p2 z (len * 5 + 2) := hz_ex.mono (by simp [p2])
  exact ⟨z, ((ep1.seq ep2).seq hz_ex').mono (by omega), hzP.2.2.2.1, hzP.2.2.2.2⟩

end TightnessHelpers

end Papers.arxiv_2606_25612
