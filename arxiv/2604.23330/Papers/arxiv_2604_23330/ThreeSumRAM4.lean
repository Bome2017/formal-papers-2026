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
public import Papers.arxiv_2604_23330.RealRAMSort
public import Papers.arxiv_2604_23330.ThreeSumGeom
public import Papers.arxiv_2604_23330.ThreeSumRAM1
public import Papers.arxiv_2604_23330.ThreeSumRAM2
public import Papers.arxiv_2604_23330.ThreeSumRAM3

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real-RAM Segment-Buffer Assembly for Section 5 Reductions (`ThreeSumRAM4`)

Implements and verifies `rWriteFixedSegs` (header plus `s*`, left wall, and right wall) and
`rBuildGeomBaseOutBuf` (the unified `O(n log n)` Real-RAM prefix shared by Theorem 5.4 and
Corollary 5.5).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Part 1: Fixed Header & Rectangle-Wall Emitter (`rWriteFixedSegs`) -/

private abbrev fx0 : Fin 24 := 0
private abbrev fx1 : Fin 24 := 1
private abbrev fx2 : Fin 24 := 2
private abbrev fx3 : Fin 24 := 3
private abbrev fx4 : Fin 24 := 4
private abbrev fxOneW : Fin 24 := 6

private def rEmitSeg4 (rA rB rC rD : Fin 24) : RCode 24 :=
  rSeqList [
    rStore gbOutPtr rA, rWordAdd gbOutPtr gbOutPtr fxOneW,
    rStore gbOutPtr rB, rWordAdd gbOutPtr gbOutPtr fxOneW,
    rStore gbOutPtr rC, rWordAdd gbOutPtr gbOutPtr fxOneW,
    rStore gbOutPtr rD, rWordAdd gbOutPtr gbOutPtr fxOneW]

private def rWriteFixedHeader : RCode 24 :=
  rSeqList [
    rConstW fxOneW 1,
    rConstW fx0 6, rWordMul gbOutBase fx0 gbN,
    rConstW fx0 40, rWordAdd gbOutBase gbOutBase fx0,
    rWordAdd fx1 gbL0 gbL1, rWordAdd fx1 fx1 gbL2,
    rConstW fx0 5, rWordAdd fx1 fx1 fx0,
    rWordAdd gbTotal fx1 fxOneW,
    rCopy gbOutPtr gbOutBase,
    rStore gbOutPtr fxOneW, rWordAdd gbOutPtr gbOutPtr fxOneW,
    rStore gbOutPtr fx1, rWordAdd gbOutPtr gbOutPtr fxOneW]

private def rWriteStabSeg : RCode 24 :=
  rSeqList [
    rConstQ fx2 (1 / 4), rConstQ fx3 (1 / 2), rConstQ fx4 (3 / 4), rAdd fx4 gbX fx4,
    rEmitSeg4 fx2 fx3 fx4 fx3]

private def rWriteWalls : RCode 24 :=
  rSeqList [
    rConstQ fx2 0, rConstQ fx3 2, rEmitSeg4 fx2 fx2 fx2 fx3,
    rConstQ fx4 1, rAdd fx4 gbX fx4, rEmitSeg4 fx4 fx2 fx4 fx3]

/-- Write the segment-list header `(1, d₀+d₁+d₂+5)` plus `[s*, leftWall, rightWall]` into
`[6*n + 40 .. 6*n + 54)` and initialize `gbOutBase`, `gbTotal`, and `gbOutPtr`. -/
def rWriteFixedSegs : RCode 24 :=
  rSeqList [rWriteFixedHeader, rWriteStabSeg, rWriteWalls]

private theorem rEmitSeg4_size (rA rB rC rD : Fin 24) : (rEmitSeg4 rA rB rC rD).size = 8 := by rfl
private theorem rWriteFixedHeader_size : rWriteFixedHeader.size = 15 := by rfl
private theorem rWriteStabSeg_size : rWriteStabSeg.size = 12 := by rfl
private theorem rWriteWalls_size : rWriteWalls.size = 20 := by rfl
theorem rWriteFixedSegs_size : rWriteFixedSegs.size = 47 := by rfl

private theorem rEmitSeg4_spec {w basePC : ℕ} {p : Program realRAM 24} {rA rB rC rD : Fin 24}
    (hB : rB ≠ gbOutPtr) (hC : rC ≠ gbOutPtr) (hD : rD ≠ gbOutPtr)
    (hAt : CodeAt p basePC (rEmitSeg4 rA rB rC rD))
    {outPtr : ℕ} {vA vB vC vD : ℝ} {x : Data realRAM 24}
    (hPC : basePC + 8 < 2 ^ w) (hPtrW : outPtr + 4 < 2 ^ w)
    (hPtr : x.regs gbOutPtr = .inl outPtr) (hOne : x.regs fxOneW = .inl 1)
    (hRA : x.regs rA = .inr vA) (hRB : x.regs rB = .inr vB)
    (hRC : x.regs rC = .inr vC) (hRD : x.regs rD = .inr vD) :
    ∃ y : Data realRAM 24,
      RRuns w p basePC (rEmitSeg4 rA rB rC rD) x y 8 ∧
      y.regs gbOutPtr = .inl (outPtr + 4) ∧
      (∀ reg, reg ≠ gbOutPtr → y.regs reg = x.regs reg) ∧
      y.mem outPtr = .inr vA ∧ y.mem (outPtr + 1) = .inr vB ∧
      y.mem (outPtr + 2) = .inr vC ∧ y.mem (outPtr + 3) = .inr vD ∧
      (∀ a, (a < outPtr ∨ outPtr + 4 ≤ a) → y.mem a = x.mem a) := by
  have hs1 := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_store_real (x := x) hPtr (by omega) hRA)
  set s1 := x.write outPtr (.inr vA)
  have hA2 := codeAt_seq_right hAt
  have hs2 := RRuns.op (w := w) (codeAt_seq_left hA2) (by simp; omega)
    (eval_wordAdd (x := s1) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW) hPtr hOne (by omega))
  set s2 := s1.set gbOutPtr (.inl (outPtr + 1))
  have hA3 := codeAt_seq_right hA2
  have hs3 := RRuns.op (w := w) (codeAt_seq_left hA3)
    (by simp; omega)
    (eval_store_real (x := s2) (a := gbOutPtr) (s := rB)
      (by simp +decide [s2, Data.set, Function.update]; rfl) (by omega)
      (by simp only [s2, s1, Data.set, Data.write, Function.update, hB]; exact hRB))
  set s3 := s2.write (outPtr + 1) (.inr vB)
  have hA4 := codeAt_seq_right hA3
  have hs4 := RRuns.op (w := w) (codeAt_seq_left hA4)
    (by simp; omega)
    (eval_wordAdd (x := s3) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW)
      (by simp +decide [s3, s2, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s3, s2, s1, Data.write, Data.set, Function.update, hOne]; rfl) (by omega))
  set s4 := s3.set gbOutPtr (.inl (outPtr + 2))
  have hA5 := codeAt_seq_right hA4
  have hs5 := RRuns.op (w := w) (codeAt_seq_left hA5)
    (by simp; omega)
    (eval_store_real (x := s4) (a := gbOutPtr) (s := rC)
      (by simp +decide [s4, Data.set, Function.update]; rfl) (by omega)
      (by simp only [s4, s3, s2, s1, Data.set, Data.write, Function.update, hC]
          exact hRC))
  set s5 := s4.write (outPtr + 2) (.inr vC)
  have hA6 := codeAt_seq_right hA5
  have hs6 := RRuns.op (w := w) (codeAt_seq_left hA6)
    (by simp; omega)
    (eval_wordAdd (x := s5) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW)
      (by simp +decide [s5, s4, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s5, s4, s3, s2, s1, Data.write, Data.set, Function.update, hOne]; rfl)
      (by omega))
  set s6 := s5.set gbOutPtr (.inl (outPtr + 3))
  have hA7 := codeAt_seq_right hA6
  have hs7 := RRuns.op (w := w) (codeAt_seq_left hA7)
    (by simp; omega)
    (eval_store_real (x := s6) (a := gbOutPtr) (s := rD)
      (by simp +decide [s6, Data.set, Function.update]; rfl) (by omega)
      (by simp only [s6, s5, s4, s3, s2, s1, Data.set, Data.write, Function.update, hD]
          exact hRD))
  set s7 := s6.write (outPtr + 3) (.inr vD)
  have hA8 := codeAt_seq_right hA7
  have hs8 := RRuns.op (w := w) hA8
    (by simp; omega)
    (eval_wordAdd (x := s7) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW)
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

private theorem rWriteFixedSegs_spec {w basePC : ℕ} {p : Program realRAM 24}
    (hAt : CodeAt p basePC rWriteFixedSegs)
    {n d0 d1 d2 X : ℕ} {x : Data realRAM 24}
    (hdle : d0 + d1 + d2 ≤ n) (hW : basePC + 6 * n + 100 < 2 ^ w)
    (hN : x.regs gbN = .inl n) (hL0 : x.regs gbL0 = .inl d0)
    (hL1 : x.regs gbL1 = .inl d1) (hL2 : x.regs gbL2 = .inl d2)
    (hX : x.regs gbX = .inr (X : ℝ)) :
    let outBase := 6 * n + 40
    ∃ y : Data realRAM 24,
      RRuns w p basePC rWriteFixedSegs x y 47 ∧
      y.regs gbN = .inl n ∧ y.regs gbL0 = .inl d0 ∧ y.regs gbL1 = .inl d1 ∧
      y.regs gbL2 = .inl d2 ∧ y.regs gbX = .inr (X : ℝ) ∧
      y.regs gbOutBase = .inl outBase ∧
      y.regs gbTotal = .inl (d0 + d1 + d2 + 6) ∧
      y.regs gbOutPtr = .inl (outBase + 14) ∧
      y.mem outBase = .inl 1 ∧ y.mem (outBase + 1) = .inl (d0 + d1 + d2 + 5) ∧
      SegsAtMem y.mem (outBase + 2) [geomBaseStabSeg X, geomBaseLeftWall, geomBaseRightWall X] ∧
      (∀ a, (a < outBase ∨ outBase + 14 ≤ a) → y.mem a = x.mem a) := by
  intro outBase
  have hHAt : CodeAt p basePC rWriteFixedHeader := codeAt_seq_left hAt
  have hRest1 := codeAt_seq_right hAt
  have hSAt : CodeAt p (basePC + 15) rWriteStabSeg := by
    simpa only [rWriteFixedHeader_size] using codeAt_seq_left hRest1
  have hWAt : CodeAt p (basePC + 27) rWriteWalls := by
    have h := codeAt_seq_right hRest1
    simpa only [rWriteFixedHeader_size, rWriteStabSeg_size, rSeqList_singleton,
      show basePC + 15 + 12 = basePC + 27 by omega] using h
  -- Step 1: `rWriteFixedHeader` (15 instructions).
  have h1 := RRuns.op (w := w) (codeAt_seq_left hHAt) (by omega)
    (eval_constW (x := x) (d := fxOneW) (k := 1) (by omega))
  set s1 := x.set fxOneW (.inl 1)
  have hA2 := codeAt_seq_right hHAt
  have h2 := RRuns.op (w := w) (codeAt_seq_left hA2) (by simp; omega)
    (eval_constW (x := s1) (d := fx0) (k := 6) (by omega))
  set s2 := s1.set fx0 (.inl 6)
  have hA3 := codeAt_seq_right hA2
  have h3 := RRuns.op (w := w) (codeAt_seq_left hA3) (by simp; omega)
    (eval_wordMul (x := s2) (d := gbOutBase) (a := fx0) (b := gbN)
      (by simp +decide [s2, Data.set, Function.update]; rfl)
      (by simp +decide [s2, s1, Data.set, Function.update, hN]; rfl)
      (by omega) (by omega) (by omega))
  set s3 := s2.set gbOutBase (.inl (6 * n))
  have hA4 := codeAt_seq_right hA3
  have h4 := RRuns.op (w := w) (codeAt_seq_left hA4)
    (by simp; omega)
    (eval_constW (x := s3) (d := fx0) (k := 40) (by omega))
  set s4 := s3.set fx0 (.inl 40)
  have hA5 := codeAt_seq_right hA4
  have h5 := RRuns.op (w := w) (codeAt_seq_left hA5)
    (by simp; omega)
    (eval_wordAdd (x := s4) (d := gbOutBase) (a := gbOutBase) (b := fx0)
      (by simp +decide [s4, s3, Data.set, Function.update]; rfl)
      (by simp +decide [s4, Data.set, Function.update]; rfl) (by omega))
  set s5 := s4.set gbOutBase (.inl outBase)
  have hA6 := codeAt_seq_right hA5
  have h6 := RRuns.op (w := w) (codeAt_seq_left hA6)
    (by simp; omega)
    (eval_wordAdd (x := s5) (d := fx1) (a := gbL0) (b := gbL1)
      (by simp +decide [s5, s4, s3, s2, s1, Data.set, Function.update, hL0]; rfl)
      (by simp +decide [s5, s4, s3, s2, s1, Data.set, Function.update, hL1]; rfl) (by omega))
  set s6 := s5.set fx1 (.inl (d0 + d1))
  have hA7 := codeAt_seq_right hA6
  have h7 := RRuns.op (w := w) (codeAt_seq_left hA7)
    (by simp; omega)
    (eval_wordAdd (x := s6) (d := fx1) (a := fx1) (b := gbL2)
      (by simp +decide [s6, Data.set, Function.update]; rfl)
      (by simp +decide [s6, s5, s4, s3, s2, s1, Data.set, Function.update, hL2]; rfl) (by omega))
  set s7 := s6.set fx1 (.inl (d0 + d1 + d2))
  have hA8 := codeAt_seq_right hA7
  have h8 := RRuns.op (w := w) (codeAt_seq_left hA8)
    (by simp; omega)
    (eval_constW (x := s7) (d := fx0) (k := 5) (by omega))
  set s8 := s7.set fx0 (.inl 5)
  have hA9 := codeAt_seq_right hA8
  have h9 := RRuns.op (w := w) (codeAt_seq_left hA9)
    (by simp; omega)
    (eval_wordAdd (x := s8) (d := fx1) (a := fx1) (b := fx0)
      (by simp +decide [s8, s7, Data.set, Function.update]; rfl)
      (by simp +decide [s8, Data.set, Function.update]; rfl) (by omega))
  set s9 := s8.set fx1 (.inl (d0 + d1 + d2 + 5))
  have hA10 := codeAt_seq_right hA9
  have h10 := RRuns.op (w := w) (codeAt_seq_left hA10)
    (by simp; omega)
    (eval_wordAdd (x := s9) (d := gbTotal) (a := fx1) (b := fxOneW)
      (by simp +decide [s9, Data.set, Function.update]; rfl)
      (by simp +decide [s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update]; rfl)
      (by omega))
  set s10 := s9.set gbTotal (.inl (d0 + d1 + d2 + 6))
  have hA11 := codeAt_seq_right hA10
  have h11 := RRuns.op (w := w) (codeAt_seq_left hA11)
    (by simp; omega)
    (eval_copy_word (x := s10) (d := gbOutPtr) (s := gbOutBase)
      (by simp +decide [s10, s9, s8, s7, s6, s5, Data.set, Function.update]; rfl) (by omega))
  set s11 := s10.set gbOutPtr (.inl outBase)
  have hA12 := codeAt_seq_right hA11
  have h12 := RRuns.op (w := w) (codeAt_seq_left hA12)
    (by simp; omega)
    (eval_store_word (x := s11) (a := gbOutPtr) (s := fxOneW)
      (by simp +decide [s11, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Function.update]
          rfl) (by omega))
  set s12 := s11.write outBase (.inl 1)
  have hA13 := codeAt_seq_right hA12
  have h13 := RRuns.op (w := w) (codeAt_seq_left hA13)
    (by simp; omega)
    (eval_wordAdd (x := s12) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW)
      (by simp +decide [s12, s11, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.write, Data.set,
        Function.update]; rfl) (by omega))
  set s13 := s12.set gbOutPtr (.inl (outBase + 1))
  have hA14 := codeAt_seq_right hA13
  have h14 := RRuns.op (w := w) (codeAt_seq_left hA14)
    (by simp; omega)
    (eval_store_word (x := s13) (a := gbOutPtr) (s := fx1)
      (by simp +decide [s13, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [s13, s12, s11, s10, s9, Data.set, Data.write, Function.update]; rfl)
      (by omega))
  set s14 := s13.write (outBase + 1) (.inl (d0 + d1 + d2 + 5))
  have hA15 := codeAt_seq_right hA14
  have h15 := RRuns.op (w := w) hA15
    (by simp; omega)
    (eval_wordAdd (x := s14) (d := gbOutPtr) (a := gbOutPtr) (b := fxOneW)
      (by simp +decide [s14, s13, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.write,
        Data.set, Function.update]; rfl) (by omega))
  set x1 := s14.set gbOutPtr (.inl (outBase + 2))
  have hRH : RRuns w p basePC rWriteFixedHeader x x1 15 :=
    h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq
      (h11.seq (h12.seq (h13.seq (h14.seq h15)))))))))))))
  have hx1One : x1.regs fxOneW = .inl 1 := by
    simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
      Data.write, Function.update]
  have hx1X : x1.regs gbX = .inr (X : ℝ) := by
    simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
      Data.write, Function.update, hX]
  -- Step 2: `rWriteStabSeg` (12 instructions).
  have hb1 := RRuns.op (w := w) (codeAt_seq_left hSAt) (by omega)
    (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
        eval_constQ (w := w) (x := x1) (d := fx2) (q := 1 / 4))
  set b1 := x1.set fx2 (.inr (1 / 4 : ℝ))
  have hS2 := codeAt_seq_right hSAt
  have hb2 := RRuns.op (w := w) (codeAt_seq_left hS2) (by simp; omega)
    (by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
        eval_constQ (w := w) (x := b1) (d := fx3) (q := 1 / 2))
  set b2 := b1.set fx3 (.inr (1 / 2 : ℝ))
  have hS3 := codeAt_seq_right hS2
  have hb3 := RRuns.op (w := w) (codeAt_seq_left hS3) (by simp; omega)
    (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        eval_constQ (w := w) (x := b2) (d := fx4) (q := 3 / 4))
  set b3 := b2.set fx4 (.inr (3 / 4 : ℝ))
  have hS4 := codeAt_seq_right hS3
  have hb4 := RRuns.op (w := w) (codeAt_seq_left hS4) (by simp; omega)
    (eval_add (x := b3) (d := fx4) (a := gbX) (b := fx4)
      (by simp +decide [b3, b2, b1, Data.set, Function.update, hx1X]; rfl)
      (by simp +decide [b3, Data.set, Function.update]; rfl))
  set b4 := b3.set fx4 (.inr ((X : ℝ) + 3 / 4))
  have hS5 := codeAt_seq_right hS4
  obtain ⟨x2, hb5, hx2Ptr, hx2Regs, hx2m0, hx2m1, hx2m2, hx2m3, hx2mOut⟩ :=
    rEmitSeg4_spec (w := w) (x := b4) (outPtr := outBase + 2)
      (vA := (1 / 4 : ℝ)) (vB := (1 / 2 : ℝ))
      (vC := (X : ℝ) + 3 / 4) (vD := (1 / 2 : ℝ))
      (by decide) (by decide) (by decide) hS5 (by simp; omega)
      (by omega) (by simp +decide [b4, b3, b2, b1, x1, Data.set, Function.update])
      (by simp +decide [b4, b3, b2, b1, Data.set, Function.update, hx1One])
      (by simp +decide [b4, b3, b2, b1, Data.set, Function.update])
      (by simp +decide [b4, b3, b2, Data.set, Function.update])
      (by simp +decide [b4, Data.set, Function.update])
      (by simp +decide [b4, b3, b2, Data.set, Function.update])
  have hRS : RRuns w p (basePC + 15) rWriteStabSeg x1 x2 12 :=
    hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5)))
  have hx2One : x2.regs fxOneW = .inl 1 := by
    rw [hx2Regs fxOneW (by decide)]; simp +decide [b4, b3, b2, b1, Data.set, Function.update,
      hx1One]
  have hx2X : x2.regs gbX = .inr (X : ℝ) := by
    rw [hx2Regs gbX (by decide)]; simp +decide [b4, b3, b2, b1, Data.set, Function.update, hx1X]
  -- Step 3: `rWriteWalls` (20 instructions).
  have hw1 := RRuns.op (w := w) (codeAt_seq_left hWAt) (by omega)
    (by simpa using eval_constQ (w := w) (x := x2) (d := fx2) (q := 0))
  set c1 := x2.set fx2 (.inr 0)
  have hW2 := codeAt_seq_right hWAt
  have hw2 := RRuns.op (w := w) (codeAt_seq_left hW2) (by simp; omega)
    (by simpa using eval_constQ (w := w) (x := c1) (d := fx3) (q := 2))
  set c2 := c1.set fx3 (.inr 2)
  have hW3 := codeAt_seq_right hW2
  obtain ⟨c3, hw3, hc3Ptr, hc3Regs, hc3m0, hc3m1, hc3m2, hc3m3, hc3mOut⟩ :=
    rEmitSeg4_spec (w := w) (x := c2) (outPtr := outBase + 6)
      (vA := 0) (vB := 0) (vC := 0) (vD := 2)
      (by decide) (by decide) (by decide) (codeAt_seq_left hW3)
      (by simp; omega) (by omega)
      (by simp +decide [c2, c1, Data.set, Function.update, hx2Ptr])
      (by simp +decide [c2, c1, Data.set, Function.update, hx2One])
      (by simp +decide [c2, c1, Data.set, Function.update])
      (by simp +decide [c2, c1, Data.set, Function.update])
      (by simp +decide [c2, c1, Data.set, Function.update])
      (by simp +decide [c2, Data.set, Function.update])
  have hW4 := codeAt_seq_right hW3
  have hw4 := RRuns.op (w := w) (codeAt_seq_left hW4)
    (by rw [rEmitSeg4_size]; simp; omega)
    (by simpa using eval_constQ (w := w) (x := c3) (d := fx4) (q := 1))
  set c4 := c3.set fx4 (.inr 1)
  have hW5 := codeAt_seq_right hW4
  have hw5 := RRuns.op (w := w) (codeAt_seq_left hW5)
    (by rw [rEmitSeg4_size]; simp; omega)
    (eval_add (x := c4) (d := fx4) (a := gbX) (b := fx4)
      (by simp +decide [c4, Data.set, Function.update, hc3Regs gbX (by decide), c2, c1, hx2X]; rfl)
      (by simp +decide [c4, Data.set, Function.update]; rfl))
  set c5 := c4.set fx4 (.inr ((X : ℝ) + 1))
  have hW6 := codeAt_seq_right hW5
  obtain ⟨y, hw6, hyPtr, hyRegs, hym0, hym1, hym2, hym3, hymOut⟩ :=
    rEmitSeg4_spec (w := w) (x := c5) (outPtr := outBase + 10)
      (vA := (X : ℝ) + 1) (vB := 0) (vC := (X : ℝ) + 1) (vD := 2)
      (by decide) (by decide) (by decide) hW6
      (by rw [rEmitSeg4_size]; simp; omega) (by omega)
      (by simp +decide [c5, c4, Data.set, Function.update, hc3Ptr])
      (by simp +decide [c5, c4, Data.set, Function.update, hc3Regs fxOneW (by decide), c2, c1,
        hx2One])
      (by simp +decide [c5, Data.set, Function.update])
      (by simp +decide [c5, c4, Data.set, Function.update, hc3Regs fx2 (by decide), c2, c1])
      (by simp +decide [c5, Data.set, Function.update])
      (by simp +decide [c5, c4, Data.set, Function.update, hc3Regs fx3 (by decide), c2])
  have hRW : RRuns w p (basePC + 27) rWriteWalls x2 y 20 :=
    hw1.seq (hw2.seq (hw3.seq (hw4.seq (hw5.seq hw6))))
  have hRS' : RRuns w p (basePC + rWriteFixedHeader.size) rWriteStabSeg x1 x2 12 := by
    simpa only [rWriteFixedHeader_size] using hRS
  have hRW' : RRuns w p (basePC + rWriteFixedHeader.size + rWriteStabSeg.size)
      rWriteWalls x2 y 20 := by
    simpa only [rWriteFixedHeader_size, rWriteStabSeg_size,
      show basePC + 15 + 12 = basePC + 27 by omega] using hRW
  have hyKeep : ∀ reg : Fin 24, reg ∈ [gbN, gbL0, gbL1, gbL2, gbX, gbOutBase, gbTotal] →
      y.regs reg = x1.regs reg := by
    intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    have hneOut : reg ≠ gbOutPtr := by
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne2 : reg ≠ fx2 := by
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne3 : reg ≠ fx3 := by
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne4 : reg ≠ fx4 := by
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hyRegs reg hneOut]
    simp only [c5, c4, Data.set, Function.update_of_ne hne4]
    rw [hc3Regs reg hneOut]
    simp only [c2, c1, Data.set, Function.update_of_ne hne3, Function.update_of_ne hne2]
    rw [hx2Regs reg hneOut]
    simp only [b4, b3, b2, b1, Data.set, Function.update_of_ne hne4,
      Function.update_of_ne hne3, Function.update_of_ne hne2]
  refine ⟨y, hRH.seq (hRS'.seq hRW'),
    (hyKeep gbN (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
        Data.write, Function.update, hN]),
    (hyKeep gbL0 (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
        Data.write, Function.update, hL0]),
    (hyKeep gbL1 (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
        Data.write, Function.update, hL1]),
    (hyKeep gbL2 (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Data.set,
        Data.write, Function.update, hL2]),
    (hyKeep gbX (by decide)).trans hx1X,
    (hyKeep gbOutBase (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, Data.set, Data.write,
        Function.update]),
    (hyKeep gbTotal (by decide)).trans
      (by simp +decide [x1, s14, s13, s12, s11, s10, Data.set, Data.write, Function.update]),
    hyPtr,
    by rw [hymOut outBase (Or.inl (by omega))]; simp only [c5, c4, Data.set]
       rw [hc3mOut outBase (Or.inl (by omega))]; simp only [c2, c1, Data.set]
       rw [hx2mOut outBase (Or.inl (by omega))]
       simp [b4, b3, b2, b1, x1, s14, s13, s12, Data.set, Data.write, Function.update],
    by rw [hymOut (outBase + 1) (Or.inl (by omega))]; simp only [c5, c4, Data.set]
       rw [hc3mOut (outBase + 1) (Or.inl (by omega))]; simp only [c2, c1, Data.set]
       rw [hx2mOut (outBase + 1) (Or.inl (by omega))]
       simp [b4, b3, b2, b1, x1, s14, Data.set, Data.write, Function.update],
    fun k hk ↦ ?_,
    fun a ha ↦ by
      rw [hymOut a (by rcases ha with h | h <;> [left; right] <;> omega)]
      simp only [c5, c4, Data.set]
      rw [hc3mOut a (by rcases ha with h | h <;> [left; right] <;> omega)]
      simp only [c2, c1, Data.set]
      rw [hx2mOut a (by rcases ha with h | h <;> [left; right] <;> omega)]
      have hne0 : a ≠ outBase := by rcases ha with h | h <;> omega
      have hne1 : a ≠ outBase + 1 := by rcases ha with h | h <;> omega
      simp [b4, b3, b2, b1, x1, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
        Data.set, Data.write, Function.update, hne0, hne1]⟩
  · have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by simp at hk; omega
    rcases hcases with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hymOut _ (Or.inl (by omega))]; simp only [c5, c4, Data.set]
        rw [hc3mOut _ (Or.inl (by omega))]
        simpa [c2, c1, Data.set] using hx2m0
      · rw [hymOut _ (Or.inl (by omega))]; simp only [c5, c4, Data.set]
        rw [hc3mOut _ (Or.inl (by omega))]
        simpa [c2, c1, Data.set] using hx2m1
      · rw [hymOut _ (Or.inl (by omega))]; simp only [c5, c4, Data.set]
        rw [hc3mOut _ (Or.inl (by omega))]
        simpa [c2, c1, Data.set] using hx2m2
      · rw [hymOut _ (Or.inl (by omega))]; simp only [c5, c4, Data.set]
        rw [hc3mOut _ (Or.inl (by omega))]
        simpa [c2, c1, Data.set] using hx2m3
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hymOut _ (Or.inl (by omega))]
        simpa [c5, c4, Data.set] using hc3m0
      · rw [hymOut _ (Or.inl (by omega))]
        simpa [c5, c4, Data.set] using hc3m1
      · rw [hymOut _ (Or.inl (by omega))]
        simpa [c5, c4, Data.set] using hc3m2
      · rw [hymOut _ (Or.inl (by omega))]
        simpa [c5, c4, Data.set] using hc3m3
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hym0
      · simpa using hym1
      · simpa using hym2
      · simpa using hym3

/-! ### Part 2: Unified `O(n log n)` Segment-Buffer Builder (`rBuildGeomBaseOutBuf`) -/

/-- Shared `O(n log n)` Real-RAM prefix building `[geomBaseStabSeg X] ++ geomBaseAvoidSegs ε ...`
in memory starting at `outBase = 6 * n + 40`. -/
def rBuildGeomBaseOutBuf (ε : ℚ) : RCode 24 :=
  rSeqList [
    rPartitionRows,
    rSortRow 2 gbL0, rSortRow 3 gbL1, rSortRow 4 gbL2,
    rDedupRow 2 gbL0, rDedupRow 3 gbL1, rDedupRow 4 gbL2,
    rWriteFixedSegs,
    rEmitRowSegs ε 0 2 gbL0,
    rEmitRowSegs ε 1 3 gbL1,
    rEmitRowSegs ε 2 4 gbL2]

theorem rBuildGeomBaseOutBuf_size (ε : ℚ) : (rBuildGeomBaseOutBuf ε).size = 497 := by
  simp [rBuildGeomBaseOutBuf, rPartitionRows_size, rSortRow_size, rDedupRow_size,
    rWriteFixedSegs_size, rEmitRowSegs_size]

theorem rBuildGeomBaseOutBuf_spec {w : ℕ} {p : Program realRAM 24}
    {ε : ℚ} (hε0 : 0 < (ε : ℝ)) (hε4 : (ε : ℝ) ≤ 1 / 4)
    (U : List (ℕ × Fin 3))
    (hAt : CodeAt p 0 (rBuildGeomBaseOutBuf ε))
    (hW : 10 * U.length + 700 < 2 ^ w) :
    ∃ (X : ℕ) (R₀ R₁ R₂ : List ℕ) (hR : ValidGeomRows U X R₀ R₁ R₂)
      (y : Data realRAM 24) (st : ℕ),
      RRuns w p 0 (rBuildGeomBaseOutBuf ε) (Data.init (.inl 0) (encodeGeomBase U)) y st ∧
      st ≤ 180 * U.length * Nat.clog 2 (U.length + 2) + 250 ∧
      y.regs gbN = .inl U.length ∧
      y.regs gbX = .inr (X : ℝ) ∧
      y.regs gbOutBase = .inl (6 * U.length + 40) ∧
      y.regs gbTotal = .inl (R₀.length + R₁.length + R₂.length + 6) ∧
      y.mem (6 * U.length + 40) = .inl 1 ∧
      y.mem (6 * U.length + 40 + 1) = .inl (R₀.length + R₁.length + R₂.length + 5) ∧
      SegsAtMem y.mem (6 * U.length + 40 + 2)
        ([geomBaseStabSeg X] ++ geomBaseAvoidSegs (ε : ℝ) hε0 hε4 hR) ∧
      (∀ a, 10 * U.length + 70 ≤ a → y.mem a = .inl 0) := by
  set n := U.length
  set L₀ := rowShiftList U 0
  set L₁ := rowShiftList U 1
  set L₂ := rowShiftList U 2
  set X := prefixMaxShift U n
  have hLsum : L₀.length + L₁.length + L₂.length = n := rowShiftList_length_sum U
  -- Stage 1: Partition rows.
  obtain ⟨x1, st1, hR1, hst1, hx1N, hx1L0, hx1L1, hx1L2, hx1X, hx1M0, hx1M1, hx1M2, hx1Hi⟩ :=
    rPartitionRows_spec (w := w) U (codeAt_seq_left hAt) (by omega)
  -- Stage 2: Sort row 0, 1, 2.
  have hC2 := codeAt_seq_right hAt
  obtain ⟨x2, st2, hR2, hst2, hP0, hS0, hx2M0, hx2P, hx2Regs⟩ :=
    rSortRow_spec (w := w) (L := L₀) (Or.inl rfl) (by decide) (codeAt_seq_left hC2) (by omega)
      (by simp only [rPartitionRows_size]; omega) hx1N hx1L0 hx1M0
  set S₀ := L₀.mergeSort (· ≤ ·)
  have hS0len : S₀.length = L₀.length := hP0.length_eq
  have hC3 := codeAt_seq_right hC2
  obtain ⟨x3, st3, hR3, hst3, hP1, hS1, hx3M1, hx3P, hx3Regs⟩ :=
    rSortRow_spec (w := w) (L := L₁) (Or.inr (Or.inl rfl)) (by decide) (codeAt_seq_left hC3)
      (by omega) (by simp only [rPartitionRows_size, rSortRow_size]; omega)
      ((hx2Regs gbN (by decide)).trans hx1N) ((hx2Regs gbL1 (by decide)).trans hx1L1)
      (fun t ht ↦ by rw [hx2P _ (Or.inr (by omega)) (Or.inl (by omega))]; exact hx1M1 t ht)
  set S₁ := L₁.mergeSort (· ≤ ·)
  have hS1len : S₁.length = L₁.length := hP1.length_eq
  have hC4 := codeAt_seq_right hC3
  obtain ⟨x4, st4, hR4, hst4, hP2, hS2, hx4M2, hx4P, hx4Regs⟩ :=
    rSortRow_spec (w := w) (L := L₂) (Or.inr (Or.inr rfl)) (by decide) (codeAt_seq_left hC4)
      (by omega) (by simp only [rPartitionRows_size, rSortRow_size]; omega)
      ((hx3Regs gbN (by decide)).trans ((hx2Regs gbN (by decide)).trans hx1N))
      ((hx3Regs gbL2 (by decide)).trans ((hx2Regs gbL2 (by decide)).trans hx1L2))
      (fun t ht ↦ by
        rw [hx3P _ (Or.inr (by omega)) (Or.inl (by omega)),
          hx2P _ (Or.inr (by omega)) (Or.inl (by omega))]
        exact hx1M2 t ht)
  set S₂ := L₂.mergeSort (· ≤ ·)
  have hS2len : S₂.length = L₂.length := hP2.length_eq
  have hx4M0 : ∀ (t : ℕ) (ht : t < S₀.length), x4.mem (2 * n + 1 + t) = .inr (S₀[t]'ht : ℝ) := by
    intro t ht
    rw [hx4P _ (Or.inl (by omega)) (Or.inl (by omega)),
      hx3P _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact hx2M0 t ht
  have hx4M1 : ∀ (t : ℕ) (ht : t < S₁.length), x4.mem (3 * n + 1 + t) = .inr (S₁[t]'ht : ℝ) := by
    intro t ht
    rw [hx4P _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact hx3M1 t ht
  have hx4Hi : ∀ a, 6 * n + 1 ≤ a → x4.mem a = .inl 0 := by
    intro a ha
    rw [hx4P a (Or.inr (by omega)) (Or.inr (by omega)),
      hx3P a (Or.inr (by omega)) (Or.inr (by omega)),
      hx2P a (Or.inr (by omega)) (Or.inr (by omega))]
    exact hx1Hi a (by omega)
  have hx4R : ∀ reg : Fin 24, 16 ≤ reg.val → x4.regs reg = x1.regs reg := fun reg hreg ↦
    (hx4Regs reg hreg).trans ((hx3Regs reg hreg).trans (hx2Regs reg hreg))
  -- Stage 3: Deduplicate rows 0, 1, 2.
  have hC5 := codeAt_seq_right hC4
  obtain ⟨x5, st5, hR5, hst5, hx5L0, hx5M0, hx5P, hx5Regs⟩ :=
    rDedupRow_spec (w := w) (S := S₀) (Or.inl rfl) (by decide) (codeAt_seq_left hC5) (by omega)
      (by simp only [rPartitionRows_size, rSortRow_size]; omega)
      ((hx4R gbN (by decide)).trans hx1N)
      (by rw [hS0len]; exact (hx4R gbL0 (by decide)).trans hx1L0) hx4M0
  set R₀ := dedupSorted S₀
  have hC6 := codeAt_seq_right hC5
  obtain ⟨x6, st6, hR6, hst6, hx6L1, hx6M1, hx6P, hx6Regs⟩ :=
    rDedupRow_spec (w := w) (S := S₁) (Or.inr (Or.inl rfl)) (by decide) (codeAt_seq_left hC6)
      (by omega) (by simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size]; omega)
      ((hx5Regs gbN (by decide) (by decide)).trans ((hx4R gbN (by decide)).trans hx1N))
      (by
        rw [hS1len]
        exact (hx5Regs gbL1 (by decide) (by decide)).trans ((hx4R gbL1 (by decide)).trans hx1L1))
      (fun t ht ↦ by rw [hx5P _ (Or.inr (by omega))]; exact hx4M1 t ht)
  set R₁ := dedupSorted S₁
  have hC7 := codeAt_seq_right hC6
  obtain ⟨x7, st7, hR7, hst7, hx7L2, hx7M2, hx7P, hx7Regs⟩ :=
    rDedupRow_spec (w := w) (S := S₂) (Or.inr (Or.inr rfl)) (by decide) (codeAt_seq_left hC7)
      (by omega) (by simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size]; omega)
      ((hx6Regs gbN (by decide) (by decide)).trans ((hx5Regs gbN (by decide) (by decide)).trans
        ((hx4R gbN (by decide)).trans hx1N)))
      (by
        rw [hS2len]
        exact (hx6Regs gbL2 (by decide) (by decide)).trans
          ((hx5Regs gbL2 (by decide) (by decide)).trans ((hx4R gbL2 (by decide)).trans hx1L2)))
      (fun t ht ↦ by
        rw [hx6P _ (Or.inr (by omega)), hx5P _ (Or.inr (by omega))]; exact hx4M2 t ht)
  set R₂ := dedupSorted S₂
  -- Construct `ValidGeomRows U X R₀ R₁ R₂`.
  obtain ⟨hR0pw, hR0le, hR0mem⟩ := dedupSorted_props S₀ hS0
  obtain ⟨hR1pw, hR1le, hR1mem⟩ := dedupSorted_props S₁ hS1
  obtain ⟨hR2pw, hR2le, hR2mem⟩ := dedupSorted_props S₂ hS2
  have hR0le' : R₀.length ≤ S₀.length := hR0le
  have hR1le' : R₁.length ≤ S₁.length := hR1le
  have hR2le' : R₂.length ≤ S₂.length := hR2le
  have hmem0 : ∀ x, x ∈ R₀ ↔ ∃ a, (a, 0) ∈ U ∧ x = a + 1 := fun x ↦
    (hR0mem x).trans ((hP0.mem_iff).trans (mem_rowShiftList_iff U 0 x))
  have hmem1 : ∀ x, x ∈ R₁ ↔ ∃ b, (b, 1) ∈ U ∧ x = b + 1 := fun x ↦
    (hR1mem x).trans ((hP1.mem_iff).trans (mem_rowShiftList_iff U 1 x))
  have hmem2 : ∀ x, x ∈ R₂ ↔ ∃ c, (c, 2) ∈ U ∧ x = c + 1 := fun x ↦
    (hR2mem x).trans ((hP2.mem_iff).trans (mem_rowShiftList_iff U 2 x))
  have hR : ValidGeomRows U X R₀ R₁ R₂ := {
    X_ge_one := one_le_prefixMaxShift U n
    sorted₀ := hR0pw, sorted₁ := hR1pw, sorted₂ := hR2pw
    mem₀ := hmem0, mem₁ := hmem1, mem₂ := hmem2
    bd₀ := fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := (hmem0 x).1 hx
      exact ⟨by omega, mem_le_prefixMaxShift U (a, 0) ha⟩
    bd₁ := fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := (hmem1 x).1 hx
      exact ⟨by omega, mem_le_prefixMaxShift U (b, 1) hb⟩
    bd₂ := fun x hx ↦ by
      obtain ⟨c, hc, rfl⟩ := (hmem2 x).1 hx
      exact ⟨by omega, mem_le_prefixMaxShift U (c, 2) hc⟩
    len_le := by omega }
  have hx7N : x7.regs gbN = .inl n :=
    (hx7Regs gbN (by decide) (by decide)).trans ((hx6Regs gbN (by decide) (by decide)).trans
      ((hx5Regs gbN (by decide) (by decide)).trans ((hx4R gbN (by decide)).trans hx1N)))
  have hx7L0 : x7.regs gbL0 = .inl R₀.length :=
    (hx7Regs gbL0 (by decide)
      (by decide)).trans ((hx6Regs gbL0 (by decide) (by decide)).trans hx5L0)
  have hx7L1 : x7.regs gbL1 = .inl R₁.length :=
    (hx7Regs gbL1 (by decide) (by decide)).trans hx6L1
  have hx7X : x7.regs gbX = .inr (X : ℝ) :=
    (hx7Regs gbX (by decide) (by decide)).trans ((hx6Regs gbX (by decide) (by decide)).trans
      ((hx5Regs gbX (by decide) (by decide)).trans ((hx4R gbX (by decide)).trans hx1X)))
  have hx7M0 : ∀ (t : ℕ) (ht : t < R₀.length), x7.mem (2 * n + 1 + t) = .inr (R₀[t]'ht : ℝ) := by
    intro t ht; rw [hx7P _ (Or.inl (by omega)), hx6P _ (Or.inl (by omega))]; exact hx5M0 t ht
  have hx7M1 : ∀ (t : ℕ) (ht : t < R₁.length), x7.mem (3 * n + 1 + t) = .inr (R₁[t]'ht : ℝ) := by
    intro t ht; rw [hx7P _ (Or.inl (by omega))]; exact hx6M1 t ht
  have hx7Hi : ∀ a, 6 * n + 1 ≤ a → x7.mem a = .inl 0 := by
    intro a ha
    rw [hx7P a (Or.inr (by omega)), hx6P a (Or.inr (by omega)), hx5P a (Or.inr (by omega))]
    exact hx4Hi a ha
  -- Stage 4: Write header + `[s*, leftWall, rightWall]`.
  have hC8 := codeAt_seq_right hC7
  set outBase := 6 * n + 40
  obtain ⟨x8, hR8, hx8N, hx8L0, hx8L1, hx8L2, hx8X, hx8OB, hx8Tot, hx8Ptr,
      hx8m0, hx8m1, hx8Segs, hx8Out⟩ :=
    rWriteFixedSegs_spec (w := w) (codeAt_seq_left hC8) (by omega)
      (by simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size]; omega)
      hx7N hx7L0 hx7L1 hx7L2 hx7X
  -- Stage 5: Emit rows 0, 1, 2.
  have hC9 := codeAt_seq_right hC8
  obtain ⟨x9, hR9, hx9Ptr, hx9Segs, hx9Out, hx9Regs⟩ :=
    rEmitRowSegs_spec (w := w) (R := R₀) hε0 hε4 (Or.inl rfl) (by decide) (by decide)
      (codeAt_seq_left hC9) hR.sorted₀ hR.bd₀ (by omega) (by omega)
      (by
        simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size, rWriteFixedSegs_size]
        omega)
      hx8N hx8X hx8L0 hx8Ptr
      (fun t ht ↦ by rw [hx8Out _ (Or.inl (by omega))]; exact hx7M0 t ht)
  have hC10 := codeAt_seq_right hC9
  obtain ⟨x10, hR10, hx10Ptr, hx10Segs, hx10Out, hx10Regs⟩ :=
    rEmitRowSegs_spec (w := w) (R := R₁) hε0 hε4 (Or.inr (Or.inl rfl)) (by decide) (by decide)
      (codeAt_seq_left hC10) hR.sorted₁ hR.bd₁ (by omega) (by omega)
      (by
        simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size, rWriteFixedSegs_size,
          rEmitRowSegs_size]
        omega)
      ((hx9Regs gbN (by decide) (by decide)).trans hx8N)
      ((hx9Regs gbX (by decide) (by decide)).trans hx8X)
      ((hx9Regs gbL1 (by decide) (by decide)).trans hx8L1) hx9Ptr
      (fun t ht ↦ by
        rw [hx9Out _ (Or.inl (by omega)), hx8Out _ (Or.inl (by omega))]; exact hx7M1 t ht)
  have hC11 := codeAt_seq_right hC10
  obtain ⟨y, hR11, _, hySegs2, hyOut, hyRegs⟩ :=
    rEmitRowSegs_spec (w := w) (R := R₂) hε0 hε4 (Or.inr (Or.inr rfl)) (by decide) (by decide)
      hC11 hR.sorted₂ hR.bd₂ (by omega) (by omega)
      (by
        simp only [rPartitionRows_size, rSortRow_size, rDedupRow_size, rWriteFixedSegs_size,
          rEmitRowSegs_size]
        omega)
      ((hx10Regs gbN (by decide) (by decide)).trans ((hx9Regs gbN (by decide) (by decide)).trans
        hx8N))
      ((hx10Regs gbX (by decide) (by decide)).trans ((hx9Regs gbX (by decide) (by decide)).trans
        hx8X))
      ((hx10Regs gbL2 (by decide) (by decide)).trans ((hx9Regs gbL2 (by decide) (by decide)).trans
        hx8L2))
      hx10Ptr
      (fun t ht ↦ by
        rw [hx10Out _ (Or.inl (by omega)), hx9Out _ (Or.inl (by omega)),
          hx8Out _ (Or.inl (by omega))]
        exact hx7M2 t ht)
  have hAll := hR1.seq (hR2.seq (hR3.seq (hR4.seq (hR5.seq (hR6.seq (hR7.seq (hR8.seq
    (hR9.seq (hR10.seq hR11)))))))))
  have hstTotal : st1 + (st2 + (st3 + (st4 + (st5 + (st6 + (st7 + (47 +
      ((15 * R₀.length + 20) + ((15 * R₁.length + 20) + (15 * R₂.length + 20)))))))))) ≤
      180 * n * Nat.clog 2 (n + 2) + 250 := by
    have hst2' : st2 ≤ (40 * n + 13) * Nat.clog 2 (n + 2) + 13 := hst2
    have hst3' : st3 ≤ (40 * n + 13) * Nat.clog 2 (n + 2) + 13 := hst3
    have hst4' : st4 ≤ (40 * n + 13) * Nat.clog 2 (n + 2) + 13 := hst4
    have hlin : st1 + (st2 + (st3 + (st4 + (st5 + (st6 + (st7 + (47 +
        ((15 * R₀.length + 20) + ((15 * R₁.length + 20) + (15 * R₂.length + 20)))))))))) ≤
        3 * ((40 * n + 13) * Nat.clog 2 (n + 2)) + 49 * n + 197 := by
      omega
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with hn0 | hn1 | hn2
    · rw [hn0] at hlin ⊢
      have hc0 : Nat.clog 2 (0 + 2) = 1 := by decide
      rw [hc0] at hlin ⊢; omega
    · rw [hn1] at hlin ⊢
      have hc1 : Nat.clog 2 (1 + 2) = 2 := by decide
      rw [hc1] at hlin ⊢; omega
    · have hc2 : 2 ≤ Nat.clog 2 (n + 2) := by
        by_contra hlt; push Not at hlt
        have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
        have hpow : 2 ^ Nat.clog 2 (n + 2) ≤ 2 := by
          rcases (show Nat.clog 2 (n + 2) = 0 ∨ Nat.clog 2 (n + 2) = 1 by omega) with h | h <;>
            simp [h]
        omega
      have h1 : 39 * Nat.clog 2 (n + 2) ≤ 20 * (n * Nat.clog 2 (n + 2)) := by
        nlinarith only [hn2]
      have h2 : 49 * n ≤ 25 * (n * Nat.clog 2 (n + 2)) := by
        nlinarith only [hc2]
      have h3 : 3 * ((40 * n + 13) * Nat.clog 2 (n + 2)) =
          120 * (n * Nat.clog 2 (n + 2)) + 39 * Nat.clog 2 (n + 2) := by ring
      have h4 : 180 * n * Nat.clog 2 (n + 2) = 180 * (n * Nat.clog 2 (n + 2)) := by ring
      omega
  have hSegsAll : SegsAtMem y.mem (outBase + 2)
      ([geomBaseStabSeg X] ++ geomBaseAvoidSegs (ε : ℝ) hε0 hε4 hR) := by
    have hListEq : [geomBaseStabSeg X] ++ geomBaseAvoidSegs (ε : ℝ) hε0 hε4 hR =
        (([geomBaseStabSeg X, geomBaseLeftWall, geomBaseRightWall X] ++
          rowAvoidSegs (ε : ℝ) hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀) ++
          rowAvoidSegs (ε : ℝ) hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁) ++
          rowAvoidSegs (ε : ℝ) hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂ := by
      rw [geomBaseAvoidSegs_eq]
      simp [List.append_assoc]
    rw [hListEq]
    have hlen0 : (rowAvoidSegs (ε : ℝ) hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀).length = R₀.length + 1 :=
      rowAvoidSegs_length _ _ _ _ _ _ _ _
    have hlen1 : (rowAvoidSegs (ε : ℝ) hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁).length = R₁.length + 1 :=
      rowAvoidSegs_length _ _ _ _ _ _ _ _
    rw [segsAtMem_append, segsAtMem_append, segsAtMem_append]
    refine ⟨⟨⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩, fun k hk ↦ ?_⟩
    · have hk3 : k < 3 := by simpa using hk
      have h1 := hx8Segs k hk
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rw [hyOut _ (Or.inl (by omega)), hx10Out _ (Or.inl (by omega)),
          hx9Out _ (Or.inl (by omega))]
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
    · have h1 := hx9Segs k (by simpa using hk)
      have hkR : k < R₀.length + 1 := by rw [← hlen0]; exact hk
      simp only [List.length_cons, List.length_nil,
        show outBase + 2 + 4 * 3 = outBase + 14 by omega, Rat.cast_zero] at h1 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rw [hyOut _ (Or.inl (by omega)), hx10Out _ (Or.inl (by omega))]
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
    · have h1 := hx10Segs k (by simpa using hk)
      have hkR : k < R₁.length + 1 := by rw [← hlen1]; exact hk
      simp only [List.length_append, List.length_cons, List.length_nil, hlen0,
        show outBase + 2 + 4 * (3 + (R₀.length + 1)) = outBase + 14 + 4 * (R₀.length + 1) by omega,
        Rat.cast_one] at h1 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hyOut _ (Or.inl (by omega))]
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
    · have h1 := hySegs2 k (by simpa using hk)
      simp only [List.length_append, List.length_cons, List.length_nil, hlen0, hlen1,
        show outBase + 2 + 4 * (3 + (R₀.length + 1) + (R₁.length + 1)) =
          outBase + 14 + 4 * (R₀.length + 1) + 4 * (R₁.length + 1) by omega,
        Rat.cast_ofNat] at h1 ⊢
      exact h1
  refine ⟨X, R₀, R₁, R₂, hR, y, _, hAll, hstTotal,
    (hyRegs gbN (by decide) (by decide)).trans
      ((hx10Regs gbN (by decide) (by decide)).trans
        ((hx9Regs gbN (by decide) (by decide)).trans hx8N)),
    (hyRegs gbX (by decide) (by decide)).trans
      ((hx10Regs gbX (by decide) (by decide)).trans
        ((hx9Regs gbX (by decide) (by decide)).trans hx8X)),
    (hyRegs gbOutBase (by decide) (by decide)).trans
      ((hx10Regs gbOutBase (by decide) (by decide)).trans
        ((hx9Regs gbOutBase (by decide) (by decide)).trans hx8OB)),
    (hyRegs gbTotal (by decide) (by decide)).trans
      ((hx10Regs gbTotal (by decide) (by decide)).trans
        ((hx9Regs gbTotal (by decide) (by decide)).trans hx8Tot)),
    by rw [hyOut outBase (Or.inl (by omega)), hx10Out outBase (Or.inl (by omega)),
         hx9Out outBase (Or.inl (by omega))]; exact hx8m0,
    by rw [hyOut (outBase + 1) (Or.inl (by omega)), hx10Out (outBase + 1) (Or.inl (by omega)),
         hx9Out (outBase + 1) (Or.inl (by omega))]; exact hx8m1,
    hSegsAll,
    fun a ha ↦ by
      rw [hyOut a (Or.inr (by omega)), hx10Out a (Or.inr (by omega)),
        hx9Out a (Or.inr (by omega)), hx8Out a (Or.inr (by omega))]
      exact hx7Hi a (by omega)⟩

end Papers.arxiv_2604_23330

end
