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
public import Papers.arxiv_2604_23330.ThreeSumRAM4

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3SUM-Hardness of Stabbing/Avoiding Segments and Double-Wedge Intersection (`ThreeSumHardness`)

Assembles the verified `O(n log n)` Real-RAM reductions from `GeomBase` to
`StabbingAvoidingSegments` and `DoubleWedgeIntersection` / `DoubleWedgeIntersectionMixed` on
`Cslib.GenericRAM.Algebraic.real`, proving:

* **Theorem 5.4 (`thm_3sum`, `thm_3sum_single_stabbing`)** (`thm:3sum`, `main.tex:513-516`):
  `Stabbing and Avoiding Segments` cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for
  any `ε > 0` unless Conjecture 5.2 (`ThreeSumIntConjecture`) fails, even with only one stabbing
  segment.
* **Corollary 5.5 (`cor_3sum`, `cor_3sum_single_bowtie`, `cor_3sum_mixed`,
  `cor_3sum_mixed_single_bowtie`)** (`col:3sum`, `main.tex:578-583`): `Double-Wedge Intersection`
  (in both the closed and mixed formulations) cannot be solved in `O(n ^ (2 - ε))` time on the
  Real-RAM for any `ε > 0` unless Conjecture 5.2 fails, even with a single bowtie and `n - 1`
  hourglasses.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-! ### Part 3: Theorem 5.4 — 3SUM-Hardness of `StabbingAvoidingSegments` -/

private def rStabAvoidFinish : RCode 24 :=
  rSeqList [
    rConstW 0 0,
    rConstW 1 4, rWordMul 2 1 gbTotal, rConstW 1 2, rWordAdd 2 2 1,
    rConstW 7 1,
    rCopyRange gbOutBase 0 2 3 4 5 6 7,
    rConstW 1 10, rWordMul 3 1 gbN, rConstW 1 70, rWordAdd 3 3 1,
    rConstW 4 0,
    rZeroRange 2 3 4 7,
    rZeroRegs 24]

/-- Compiled `O(n log n)` Real-RAM reduction `GeomBase → StabbingAvoidingSegments` with a single
stabbing segment (`Theorem 5.4`). -/
def rGeomBaseToStabAvoid : RCode 24 :=
  .seq (rBuildGeomBaseOutBuf (1 / 4)) rStabAvoidFinish

private theorem rStabAvoidFinish_size : rStabAvoidFinish.size = 49 := by
  simp [rStabAvoidFinish, rCopyRange_size, rZeroRange_size, rZeroRegs_size]

theorem rGeomBaseToStabAvoid_size : rGeomBaseToStabAvoid.size = 546 := by
  simp [rGeomBaseToStabAvoid, rBuildGeomBaseOutBuf_size, rStabAvoidFinish_size]

theorem rGeomBaseToStabAvoid_spec (U : List (ℕ × Fin 3)) {w : ℕ}
    (hw : 4 * Nat.clog 2 (U.length + 2) + 12 ≤ w) :
    let p := rGeomBaseToStabAvoid.assemble 0
    ∃ (S A : List Segment2D) (t : ℕ),
      Runs w p ⟨0, Data.init (.inl 0) (encodeGeomBase U)⟩
        ⟨p.length, Data.init (.inl 0) (encodeStabAvoid S A)⟩ t ∧
      t ≤ 260 * U.length * Nat.clog 2 (U.length + 2) + 800 ∧
      S.length = 1 ∧
      S.length + A.length ≤ U.length + 6 ∧
      (GeomBase U ↔ StabbingAvoidingSegments S A) := by
  intro p
  set n := U.length
  have h2w : 10 * n + 800 < 2 ^ w := by
    have hcl : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) _
    have hpow : 2 ^ (Nat.clog 2 (n + 2) + 12) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    have : 2 ^ 12 = 4096 := by norm_num
    nlinarith
  have hAt : CodeAt p 0 rGeomBaseToStabAvoid := codeAt_self rGeomBaseToStabAvoid
  have hε0 : (0 : ℝ) < ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hε4 : ((1 / 4 : ℚ) : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨X, R₀, R₁, R₂, hR, x1, st1, hR1, hst1, hx1N, _, hx1OB, hx1Tot, hx1m0, hx1m1,
      hx1Segs, hx1Hi⟩ :=
    rBuildGeomBaseOutBuf_spec (w := w) hε0 hε4 U (codeAt_seq_left hAt) (by omega)
  set S : List Segment2D := [geomBaseStabSeg X]
  set A : List Segment2D := geomBaseAvoidSegs ((1 / 4 : ℚ) : ℝ) hε0 hε4 hR
  set total : ℕ := R₀.length + R₁.length + R₂.length + 6
  set outLen : ℕ := 4 * total + 2
  set outBase : ℕ := 6 * n + 40
  have hAlen : A.length = R₀.length + R₁.length + R₂.length + 5 :=
    geomBaseAvoidSegs_length _ _ _ hR
  have hSAlen : (S ++ A).length = total := by simp [S, total, hAlen]
  have htot_eq : total = R₀.length + R₁.length + R₂.length + 6 := rfl
  have houtLen_eq : outLen = 4 * total + 2 := rfl
  have htot_le : total ≤ n + 6 := by have := hR.len_le; omega
  -- Verify `rStabAvoidFinish` starting at `basePC = 497`.
  have hFAt : CodeAt p 497 rStabAvoidFinish := by
    simpa only [Nat.zero_add, rBuildGeomBaseOutBuf_size] using codeAt_seq_right hAt
  have hf1 := RRuns.op (w := w) (codeAt_seq_left hFAt) (by omega)
    (eval_constW (x := x1) (d := 0) (k := 0) (by omega))
  set s1 := x1.set 0 (.inl 0)
  have hF2 := codeAt_seq_right hFAt
  have hf2 := RRuns.op (w := w) (codeAt_seq_left hF2) (by simp; omega)
    (eval_constW (x := s1) (d := 1) (k := 4) (by omega))
  set s2 := s1.set 1 (.inl 4)
  have hF3 := codeAt_seq_right hF2
  have hf3 := RRuns.op (w := w) (codeAt_seq_left hF3) (by simp; omega)
    (eval_wordMul (x := s2) (d := 2) (a := 1) (b := gbTotal)
      (by simp +decide [s2, Data.set, Function.update]; rfl)
      (by simp +decide [s2, s1, Data.set, Function.update, hx1Tot]; rfl)
      (by omega) (by omega) (by omega))
  set s3 := s2.set 2 (.inl (4 * total))
  have hF4 := codeAt_seq_right hF3
  have hf4 := RRuns.op (w := w) (codeAt_seq_left hF4)
    (by simp; omega)
    (eval_constW (x := s3) (d := 1) (k := 2) (by omega))
  set s4 := s3.set 1 (.inl 2)
  have hF5 := codeAt_seq_right hF4
  have hf5 := RRuns.op (w := w) (codeAt_seq_left hF5)
    (by simp; omega)
    (eval_wordAdd (x := s4) (d := 2) (a := 2) (b := 1)
      (by simp +decide [s4, s3, Data.set, Function.update]; rfl)
      (by simp +decide [s4, Data.set, Function.update]; rfl) (by omega))
  set s5 := s4.set 2 (.inl outLen)
  have hF6 := codeAt_seq_right hF5
  have hf6 := RRuns.op (w := w) (codeAt_seq_left hF6)
    (by simp; omega)
    (eval_constW (x := s5) (d := 7) (k := 1) (by omega))
  set s6 := s5.set 7 (.inl 1)
  have hF7 := codeAt_seq_right hF6
  have hx1_enc : ∀ t < outLen, x1.mem (outBase + t) = encodeStabAvoid S A t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simpa [S] using hx1m0
    · by_cases ht1 : t = 1
      · subst ht1; simpa [hAlen] using hx1m1
      · set k := (t - 2) / 4
        have hk : (t - 2) / 4 < (S ++ A).length := by omega
        obtain ⟨hm0, hm1, hm2, hm3⟩ := hx1Segs k hk
        obtain ⟨he0, he1, he2, he3⟩ := encodeStabAvoid_seg S A hk
        have hrem : (t - 2) % 4 = 0 ∨ (t - 2) % 4 = 1 ∨ (t - 2) % 4 = 2 ∨ (t - 2) % 4 = 3 := by
          omega
        rcases hrem with hr | hr | hr | hr
        · have htEq : t = 2 + 4 * k := by omega
          rw [htEq, he0, show outBase + (2 + 4 * k) = outBase + 2 + 4 * k by omega]; exact hm0
        · have htEq : t = 2 + 4 * k + 1 := by omega
          rw [htEq, he1, show outBase + (2 + 4 * k + 1) = outBase + 2 + 4 * k + 1 by omega]
          exact hm1
        · have htEq : t = 2 + 4 * k + 2 := by omega
          rw [htEq, he2, show outBase + (2 + 4 * k + 2) = outBase + 2 + 4 * k + 2 by omega]
          exact hm2
        · have htEq : t = 2 + 4 * k + 3 := by omega
          rw [htEq, he3, show outBase + (2 + 4 * k + 3) = outBase + 2 + 4 * k + 3 by omega]
          exact hm3
  have hAdm : ∀ t < outLen, realRAM.admissible w (s6.mem (outBase + t)) = true := by
    intro t ht
    have hmem : s6.mem (outBase + t) = encodeStabAvoid S A t := hx1_enc t ht
    rw [hmem]
    by_cases ht0 : t = 0
    · subst ht0; simp [Algebraic.admissible, S]; omega
    · by_cases ht1 : t = 1
      · subst ht1; simp [Algebraic.admissible, hAlen]; omega
      · set k := (t - 2) / 4
        have hk : k < (S ++ A).length := by omega
        obtain ⟨he0, he1, he2, he3⟩ := encodeStabAvoid_seg S A hk
        have hrem : (t - 2) % 4 = 0 ∨ (t - 2) % 4 = 1 ∨ (t - 2) % 4 = 2 ∨ (t - 2) % 4 = 3 := by
          omega
        rcases hrem with hr | hr | hr | hr
        · rw [show t = 2 + 4 * k by omega, he0]; simp [Algebraic.admissible]
        · rw [show t = 2 + 4 * k + 1 by omega, he1]; simp [Algebraic.admissible]
        · rw [show t = 2 + 4 * k + 2 by omega, he2]; simp [Algebraic.admissible]
        · rw [show t = 2 + 4 * k + 3 by omega, he3]; simp [Algebraic.admissible]
  obtain ⟨s7, hf7, hs7Copy, hs7Pres, hs7Regs⟩ :=
    rCopyRange_spec (w := w) (x := s6) (src := outBase) (dst := 0) (n := outLen)
      (by decide) (by decide) (codeAt_seq_left hF7)
      (by rw [rCopyRange_size]; simp; omega)
      (by simp +decide [s6, s5, s4, s3, s2, s1, Data.set, Function.update, hx1OB])
      (by simp +decide [s6, s5, s4, s3, s2, s1, Data.set, Function.update])
      (by simp +decide [s6, s5, Data.set, Function.update])
      (by simp +decide [s6, Data.set, Function.update])
      (by omega) (by omega) (Or.inr (by omega)) hAdm
  have hF8 := codeAt_seq_right hF7
  have hf8 := RRuns.op (w := w) (codeAt_seq_left hF8)
    (by rw [rCopyRange_size]; simp; omega)
    (eval_constW (x := s7) (d := 1) (k := 10) (by omega))
  set s8 := s7.set 1 (.inl 10)
  have hF9 := codeAt_seq_right hF8
  have hf9 := RRuns.op (w := w) (codeAt_seq_left hF9)
    (by rw [rCopyRange_size]; simp; omega)
    (eval_wordMul (x := s8) (d := 3) (a := 1) (b := gbN)
      (by simp +decide [s8, Data.set, Function.update]; rfl)
      (by simp +decide [s8, Data.set, Function.update, hs7Regs gbN (by decide),
        s6, s5, s4, s3, s2, s1, hx1N]; rfl)
      (by omega) (by omega) (by omega))
  set s9 := s8.set 3 (.inl (10 * n))
  have hF10 := codeAt_seq_right hF9
  have hf10 := RRuns.op (w := w) (codeAt_seq_left hF10)
    (by rw [rCopyRange_size]; simp; omega)
    (eval_constW (x := s9) (d := 1) (k := 70) (by omega))
  set s10 := s9.set 1 (.inl 70)
  have hF11 := codeAt_seq_right hF10
  have hf11 := RRuns.op (w := w) (codeAt_seq_left hF11)
    (by rw [rCopyRange_size]; simp; omega)
    (eval_wordAdd (x := s10) (d := 3) (a := 3) (b := 1)
      (by simp +decide [s10, s9, Data.set, Function.update]; rfl)
      (by simp +decide [s10, Data.set, Function.update]; rfl) (by omega))
  set s11 := s10.set 3 (.inl (10 * n + 70))
  have hF12 := codeAt_seq_right hF11
  have hf12 := RRuns.op (w := w) (codeAt_seq_left hF12)
    (by rw [rCopyRange_size]; simp; omega)
    (eval_constW (x := s11) (d := 4) (k := 0) (by omega))
  set s12 := s11.set 4 (.inl 0)
  have hF13 := codeAt_seq_right hF12
  obtain ⟨s13, hf13, hs13Zero, hs13Pres, _, _⟩ :=
    rZeroRange_spec (w := w) (by decide) (by decide) (by decide) (codeAt_seq_left hF13)
      (by rw [rCopyRange_size, rZeroRange_size]; simp
          omega)
      (10 * n + 70 - outLen) outLen (10 * n + 70) s12 (by omega) rfl (by omega)
      (by simp +decide [s12, s11, s10, s9, s8, Data.set, Function.update, hs7Regs 2 (by decide),
        s6, s5])
      (by simp +decide [s12, s11, Data.set, Function.update])
      (by simp +decide [s12, Data.set, Function.update])
      (by simp +decide [s12, s11, s10, s9, s8, Data.set, Function.update, hs7Regs 7 (by decide),
        s6])
  have hF14 := codeAt_seq_right hF13
  have hf14 := rZeroRegs_spec (w := w) hF14
    (by rw [rCopyRange_size, rZeroRange_size, rZeroRegs_size]
        simp; omega) s13
  have hs13_mem : s13.mem = encodeStabAvoid S A := by
    funext (a : ℕ)
    by_cases ha1 : a < outLen
    · rw [hs13Pres a (Or.inl ha1)]
      simp only [s12, s11, s10, s9, s8, Data.set]
      have hcp := hs7Copy a ha1
      simpa only [Nat.zero_add, s6, s5, s4, s3, s2, s1, Data.set, hx1_enc a ha1] using hcp
    · have henc0 : encodeStabAvoid S A a = .inl 0 := encodeStabAvoid_beyond S A (by omega)
      rw [henc0]
      by_cases ha2 : a < 10 * n + 70
      · exact hs13Zero a (by omega) ha2
      · rw [hs13Pres a (Or.inr (by omega))]
        simp only [s12, s11, s10, s9, s8, Data.set]
        rw [hs7Pres a (Or.inr (by omega))]
        exact hx1Hi a (by omega)
  rw [hs13_mem] at hf14
  have hRF0 : RRuns w p 497 rStabAvoidFinish x1
      (Data.init (.inl 0) (encodeStabAvoid S A))
      (1 + (1 + (1 + (1 + (1 + (1 + ((7 * outLen + 3) +
        (1 + (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - outLen) + 2) + 24))))))))))))) := by
    dsimp only [rStabAvoidFinish]
    simp only [rSeqList_cons_cons, rSeqList_singleton]
    exact hf1.seq (hf2.seq (hf3.seq (hf4.seq (hf5.seq (hf6.seq (hf7.seq (hf8.seq (hf9.seq
      (hf10.seq (hf11.seq (hf12.seq (hf13.seq hf14))))))))))))
  have hRF : RRuns w p (0 + (rBuildGeomBaseOutBuf (1 / 4)).size) rStabAvoidFinish x1
      (Data.init (.inl 0) (encodeStabAvoid S A))
      (1 + (1 + (1 + (1 + (1 + (1 + ((7 * outLen + 3) +
        (1 + (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - outLen) + 2) + 24))))))))))))) := by
    simpa only [Nat.zero_add, rBuildGeomBaseOutBuf_size] using hRF0
  have hcl1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h0; push Not at h0
    have h0' : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h0'] at hle; omega
  have hst1' : st1 ≤ 180 * n * Nat.clog 2 (n + 2) + 250 := hst1
  have h52 : 52 * n ≤ 80 * n * Nat.clog 2 (n + 2) := by nlinarith only [hcl1]
  have h260 : 180 * n * Nat.clog 2 (n + 2) + 80 * n * Nat.clog 2 (n + 2) =
      260 * n * Nat.clog 2 (n + 2) := by ring
  have hAll := hR1.seq hRF
  refine ⟨S, A, _, hAll.toRuns_assemble,
    by omega, rfl, by rw [← List.length_append, hSAlen]; omega,
    (by
      have heq := stabAvoid_iff_geomBase hR
      simpa [S, A, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using heq.symm)⟩

/-- **Theorem 5.4 (single-stabbing-segment form)** (`thm:3sum`, `main.tex:513-517`):
**Stabbing and Avoiding Segments** cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for
any `ε > 0`, even with only one stabbing segment (`|S| = 1`), unless Conjecture 5.2 fails. -/
theorem thm_3sum_single_stabbing (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        (fun p : { p : List Segment2D × List Segment2D // p.1.length = 1 } ↦
          StabbingAvoidingSegments p.1.1 p.1.2)
        (fun p ↦ p.1.1.length + p.1.2.length)
        (fun p ↦ encodeStabAvoid p.1.1 p.1.2)
        (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  obtain ⟨δ, hδ, hDecGB⟩ := realRAM_reduce_subquad
    (P := GeomBase) (sizeA := List.length) (encA := encodeGeomBase)
    (Q := fun p : { p : List Segment2D × List Segment2D // p.1.length = 1 } ↦
      StabbingAvoidingSegments p.1.1 p.1.2)
    (sizeB := fun p ↦ p.1.1.length + p.1.2.length)
    (encB := fun p ↦ encodeStabAvoid p.1.1 p.1.2)
    (rGeomBaseToStabAvoid.assemble 0) 800 1 6 12 (by decide)
    (fun U w hw ↦ by
      obtain ⟨S, A, t, hRun, ht, hS1, hsz, hIff⟩ := rGeomBaseToStabAvoid_spec U (w := w) (by omega)
      exact ⟨⟨(S, A), hS1⟩, t, hRun, by nlinarith, by simpa using hsz, hIff⟩)
    hε hDec
  exact thm_geomBase_3sum hConj δ hδ hDecGB

/-- **Theorem 5.4** (`thm:3sum`, `main.tex:513-516`):
**Stabbing and Avoiding Segments** cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for
any `ε > 0` unless **Conjecture 5.2** (`ThreeSumIntConjecture`) fails. -/
theorem thm_3sum (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        (fun p : List Segment2D × List Segment2D ↦ StabbingAvoidingSegments p.1 p.2)
        (fun p ↦ p.1.length + p.2.length)
        (fun p ↦ encodeStabAvoid p.1 p.2)
        (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  apply thm_3sum_single_stabbing hConj ε hε
  obtain ⟨r, prog, C, cW, hcW, hSpec⟩ := hDec
  exact ⟨r, prog, C, cW, hcW, fun p w hw ↦ hSpec p.1 w hw⟩

/-! ### Part 4: Corollary 5.5 — 3SUM-Hardness of `DoubleWedgeIntersection` (Mixed & Closed) -/

private abbrev dwI : Fin 24 := 0
private abbrev dwSrc : Fin 24 := 1
private abbrev dwDst : Fin 24 := 2
private abbrev dwOneW : Fin 24 := 3
private abbrev dwZeroW : Fin 24 := 4
private abbrev dwPx : Fin 24 := 5
private abbrev dwPy : Fin 24 := 6
private abbrev dwQx : Fin 24 := 7
private abbrev dwQy : Fin 24 := 8
private abbrev dwLam : Fin 24 := 9
private abbrev dwTmp : Fin 24 := 10
private abbrev dwEnd : Fin 24 := 11

private def rDWInit : RCode 24 :=
  rSeqList [
    rConstW dwZeroW 0, rConstW dwOneW 1, rConstW dwI 0,
    rConstW dwTmp 2, rWordAdd dwSrc gbOutBase dwTmp,
    rConstW dwDst 1,
    rConstQ dwTmp 3, rAdd dwLam gbX dwTmp,
    rStore dwZeroW gbTotal]

private def rDWLoadShear : RCode 24 :=
  rSeqList [
    rLoad dwPx dwSrc, rWordAdd dwSrc dwSrc dwOneW,
    rLoad dwPy dwSrc, rWordAdd dwSrc dwSrc dwOneW,
    rLoad dwQx dwSrc, rWordAdd dwSrc dwSrc dwOneW,
    rLoad dwQy dwSrc, rWordAdd dwSrc dwSrc dwOneW,
    rMul dwTmp dwLam dwPy, rAdd dwPx dwPx dwTmp, rNeg dwPy dwPy,
    rMul dwTmp dwLam dwQy, rAdd dwQx dwQx dwTmp, rNeg dwQy dwQy]

private def rDWStoreStep : RCode 24 :=
  rSeqList [
    rStore dwDst dwPx, rWordAdd dwDst dwDst dwOneW,
    rStore dwDst dwPy, rWordAdd dwDst dwDst dwOneW,
    rStore dwDst dwQx, rWordAdd dwDst dwDst dwOneW,
    rStore dwDst dwQy, rWordAdd dwDst dwDst dwOneW,
    .branch (cWordEq dwI dwZeroW) (rStore dwDst dwZeroW) (rStore dwDst dwOneW),
    rWordAdd dwDst dwDst dwOneW,
    rWordAdd dwI dwI dwOneW]

private def rDWLoopBody : RCode 24 := .seq rDWLoadShear rDWStoreStep

private def rDWLoop : RCode 24 := .whileLoop (cWordLt dwI gbTotal) rDWLoopBody

private def rDWCleanup : RCode 24 :=
  rSeqList [
    rConstW dwTmp 10, rWordMul dwEnd dwTmp gbN,
    rConstW dwTmp 70, rWordAdd dwEnd dwEnd dwTmp,
    rZeroRange dwDst dwEnd dwZeroW dwOneW,
    rZeroRegs 24]

private def rDWFinish : RCode 24 :=
  rSeqList [rDWInit, rDWLoop, rDWCleanup]

/-- Compiled `O(n log n)` Real-RAM reduction `GeomBase → DoubleWedgeIntersection[Mixed]` with gap
radius `ε` and exactly 1 bowtie (`Corollary 5.5`). -/
def rGeomBaseToDoubleWedges (ε : ℚ) : RCode 24 :=
  .seq (rBuildGeomBaseOutBuf ε) rDWFinish

private theorem rDWInit_size : rDWInit.size = 9 := by rfl
private theorem rDWLoadShear_size : rDWLoadShear.size = 14 := by rfl
private theorem rDWStoreStep_size : rDWStoreStep.size = 14 := by rfl
private theorem rDWLoopBody_size : rDWLoopBody.size = 28 := by rfl
private theorem rDWLoop_size : rDWLoop.size = 31 := by rfl
private theorem rDWCleanup_size : rDWCleanup.size = 33 := by
  simp [rDWCleanup, rZeroRange_size, rZeroRegs_size]
private theorem rDWFinish_size : rDWFinish.size = 73 := by
  simp [rDWFinish, rDWInit_size, rDWLoop_size, rDWCleanup_size]
theorem rGeomBaseToDoubleWedges_size (ε : ℚ) : (rGeomBaseToDoubleWedges ε).size = 570 := by
  simp [rGeomBaseToDoubleWedges, rBuildGeomBaseOutBuf_size, rDWFinish_size]

private theorem rDWLoadShear_spec {w : ℕ} {p : Program realRAM 24}
    {outBase i total n : ℕ} {lam : ℝ} {s : Segment2D} {z : Data realRAM 24}
    (hB : CodeAt p 508 rDWLoadShear)
    (hi : i < total) (htot : total ≤ n + 6) (hout : outBase = 6 * n + 40)
    (h2w : 10 * n + 800 < 2 ^ w)
    (hzI : z.regs dwI = .inl i) (hzSrc : z.regs dwSrc = .inl (outBase + 2 + 4 * i))
    (hzDst : z.regs dwDst = .inl (5 * i + 1)) (hzO : z.regs dwOneW = .inl 1)
    (hzZ : z.regs dwZeroW = .inl 0) (hzLam : z.regs dwLam = .inr lam)
    (hzTot : z.regs gbTotal = .inl total) (hzN : z.regs gbN = .inl n)
    (hsp0 : z.mem (outBase + 2 + 4 * i) = .inr (s.p 0))
    (hsp1 : z.mem (outBase + 2 + 4 * i + 1) = .inr (s.p 1))
    (hsq0 : z.mem (outBase + 2 + 4 * i + 2) = .inr (s.q 0))
    (hsq1 : z.mem (outBase + 2 + 4 * i + 3) = .inr (s.q 1)) :
    ∃ y : Data realRAM 24,
      RRuns w p 508 rDWLoadShear z y 14 ∧
      y.mem = z.mem ∧
      y.regs dwI = .inl i ∧
      y.regs dwSrc = .inl (outBase + 2 + 4 * (i + 1)) ∧
      y.regs dwDst = .inl (5 * i + 1) ∧
      y.regs dwOneW = .inl 1 ∧ y.regs dwZeroW = .inl 0 ∧
      y.regs dwLam = .inr lam ∧ y.regs gbTotal = .inl total ∧ y.regs gbN = .inl n ∧
      y.regs dwPx = .inr (s.p 0 + lam * s.p 1) ∧
      y.regs dwPy = .inr (-(s.p 1)) ∧
      y.regs dwQx = .inr (s.q 0 + lam * s.q 1) ∧
      y.regs dwQy = .inr (-(s.q 1)) := by
  have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
    (eval_load_real (x := z) (d := dwPx) hzSrc (by omega) hsp0)
  set v1 := z.set dwPx (.inr (s.p 0))
  have hB2 := codeAt_seq_right hB
  have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
    (eval_wordAdd (x := v1) (d := dwSrc) (a := dwSrc) (b := dwOneW)
      (by simp +decide [v1, Data.set, Function.update, hzSrc]; rfl)
      (by simp +decide [v1, Data.set, Function.update, hzO]; rfl) (by omega))
  set v2 := v1.set dwSrc (.inl (outBase + 2 + 4 * i + 1))
  have hB3 := codeAt_seq_right hB2
  have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
    (by simp; omega)
    (eval_load_real (x := v2) (d := dwPy)
      (by simp +decide [v2, Data.set, Function.update]) (by omega) hsp1)
  set v3 := v2.set dwPy (.inr (s.p 1))
  have hB4 := codeAt_seq_right hB3
  have hs4 := RRuns.op (w := w) (codeAt_seq_left hB4)
    (by simp; omega)
    (eval_wordAdd (x := v3) (d := dwSrc) (a := dwSrc) (b := dwOneW)
      (by simp +decide [v3, v2, Data.set, Function.update]; rfl)
      (by simp +decide [v3, v2, v1, Data.set, Function.update, hzO]; rfl) (by omega))
  set v4 := v3.set dwSrc (.inl (outBase + 2 + 4 * i + 2))
  have hB5 := codeAt_seq_right hB4
  have hs5 := RRuns.op (w := w) (codeAt_seq_left hB5)
    (by simp; omega)
    (eval_load_real (x := v4) (d := dwQx)
      (by simp +decide [v4, Data.set, Function.update]) (by omega) hsq0)
  set v5 := v4.set dwQx (.inr (s.q 0))
  have hB6 := codeAt_seq_right hB5
  have hs6 := RRuns.op (w := w) (codeAt_seq_left hB6)
    (by simp; omega)
    (eval_wordAdd (x := v5) (d := dwSrc) (a := dwSrc) (b := dwOneW)
      (by simp +decide [v5, v4, Data.set, Function.update]; rfl)
      (by simp +decide [v5, v4, v3, v2, v1, Data.set, Function.update, hzO]; rfl) (by omega))
  set v6 := v5.set dwSrc (.inl (outBase + 2 + 4 * i + 3))
  have hB7 := codeAt_seq_right hB6
  have hs7 := RRuns.op (w := w) (codeAt_seq_left hB7)
    (by simp; omega)
    (eval_load_real (x := v6) (d := dwQy)
      (by simp +decide [v6, Data.set, Function.update]) (by omega) hsq1)
  set v7 := v6.set dwQy (.inr (s.q 1))
  have hB8 := codeAt_seq_right hB7
  have hs8 := RRuns.op (w := w) (codeAt_seq_left hB8)
    (by simp; omega)
    (eval_wordAdd (x := v7) (d := dwSrc) (a := dwSrc) (b := dwOneW)
      (by simp +decide [v7, v6, Data.set, Function.update]; rfl)
      (by simp +decide [v7, v6, v5, v4, v3, v2, v1, Data.set, Function.update, hzO]; rfl)
      (by omega))
  set v8 := v7.set dwSrc (.inl (outBase + 2 + 4 * (i + 1)))
  have hB9 := codeAt_seq_right hB8
  have hs9 := RRuns.op (w := w) (codeAt_seq_left hB9)
    (by simp; omega)
    (eval_mul (x := v8) (d := dwTmp) (a := dwLam) (b := dwPy)
      (by simp +decide [v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Function.update, hzLam]; rfl)
      (by simp +decide [v8, v7, v6, v5, v4, v3, Data.set, Function.update]; rfl))
  set v9 := v8.set dwTmp (.inr (lam * s.p 1))
  have hB10 := codeAt_seq_right hB9
  have hs10 := RRuns.op (w := w) (codeAt_seq_left hB10)
    (by simp; omega)
    (eval_add (x := v9) (d := dwPx) (a := dwPx) (b := dwTmp)
      (by simp +decide [v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Function.update]; rfl)
      (by simp +decide [v9, Data.set, Function.update]; rfl))
  set v10 := v9.set dwPx (.inr (s.p 0 + lam * s.p 1))
  have hB11 := codeAt_seq_right hB10
  have hs11 := RRuns.op (w := w) (codeAt_seq_left hB11)
    (by simp; omega)
    (eval_neg (x := v10) (d := dwPy) (a := dwPy)
      (by simp +decide [v10, v9, v8, v7, v6, v5, v4, v3, Data.set, Function.update]; rfl))
  set v11 := v10.set dwPy (.inr (-(s.p 1)))
  have hB12 := codeAt_seq_right hB11
  have hs12 := RRuns.op (w := w) (codeAt_seq_left hB12)
    (by simp; omega)
    (eval_mul (x := v11) (d := dwTmp) (a := dwLam) (b := dwQy)
      (by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
        Function.update, hzLam]; rfl)
      (by simp +decide [v11, v10, v9, v8, v7, Data.set, Function.update]; rfl))
  set v12 := v11.set dwTmp (.inr (lam * s.q 1))
  have hB13 := codeAt_seq_right hB12
  have hs13 := RRuns.op (w := w) (codeAt_seq_left hB13)
    (by simp; omega)
    (eval_add (x := v12) (d := dwQx) (a := dwQx) (b := dwTmp)
      (by simp +decide [v12, v11, v10, v9, v8, v7, v6, v5, Data.set, Function.update]; rfl)
      (by simp +decide [v12, Data.set, Function.update]; rfl))
  set v13 := v12.set dwQx (.inr (s.q 0 + lam * s.q 1))
  have hB14 := codeAt_seq_right hB13
  have hs14 := RRuns.op (w := w) hB14
    (by simp; omega)
    (eval_neg (x := v13) (d := dwQy) (a := dwQy)
      (by simp +decide [v13, v12, v11, v10, v9, v8, v7, Data.set, Function.update]; rfl))
  set v14 := v13.set dwQy (.inr (-(s.q 1)))
  exact ⟨v14,
    hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq
      (hs9.seq (hs10.seq (hs11.seq (hs12.seq (hs13.seq hs14)))))))))))),
    rfl,
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzI],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, Data.set, Function.update],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzDst],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzO],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzZ],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzLam],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzTot],
    by simp +decide [v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set,
      Function.update, hzN],
    by simp +decide [v14, v13, v12, v11, v10, Data.set, Function.update],
    by simp +decide [v14, v13, v12, v11, Data.set, Function.update],
    by simp +decide [v14, v13, Data.set, Function.update],
    by simp +decide [v14, Data.set, Function.update]⟩

private theorem rDWStoreStep_spec {w : ℕ} {p : Program realRAM 24}
    {outBase i total n : ℕ} {lam px py qx qy : ℝ} {z : Data realRAM 24}
    (hB : CodeAt p 522 rDWStoreStep)
    (hi : i < total) (htot : total ≤ n + 6) (h2w : 10 * n + 800 < 2 ^ w)
    (hzI : z.regs dwI = .inl i) (hzSrc : z.regs dwSrc = .inl (outBase + 2 + 4 * (i + 1)))
    (hzDst : z.regs dwDst = .inl (5 * i + 1)) (hzO : z.regs dwOneW = .inl 1)
    (hzZ : z.regs dwZeroW = .inl 0) (hzLam : z.regs dwLam = .inr lam)
    (hzTot : z.regs gbTotal = .inl total) (hzN : z.regs gbN = .inl n)
    (hpx : z.regs dwPx = .inr px) (hpy : z.regs dwPy = .inr py)
    (hqx : z.regs dwQx = .inr qx) (hqy : z.regs dwQy = .inr qy) :
    ∃ (y : Data realRAM 24) (st : ℕ),
      RRuns w p 522 rDWStoreStep z y st ∧ st ≤ 13 ∧
      y.regs dwI = .inl (i + 1) ∧
      y.regs dwSrc = .inl (outBase + 2 + 4 * (i + 1)) ∧
      y.regs dwDst = .inl (5 * (i + 1) + 1) ∧
      y.regs dwOneW = .inl 1 ∧ y.regs dwZeroW = .inl 0 ∧
      y.regs dwLam = .inr lam ∧ y.regs gbTotal = .inl total ∧ y.regs gbN = .inl n ∧
      y.mem (5 * i + 1) = .inr px ∧ y.mem (5 * i + 2) = .inr py ∧
      y.mem (5 * i + 3) = .inr qx ∧ y.mem (5 * i + 4) = .inr qy ∧
      y.mem (5 * i + 5) = .inl (if i = 0 then 0 else 1) ∧
      (∀ a, (a < 5 * i + 1 ∨ 5 * i + 6 ≤ a) → y.mem a = z.mem a) := by
  have hs15 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
    (eval_store_real (x := z) (a := dwDst) (s := dwPx) hzDst (by omega) hpx)
  set v1 := z.write (5 * i + 1) (.inr px)
  have hB2 := codeAt_seq_right hB
  have hs16 := RRuns.op (w := w) (codeAt_seq_left hB2) (by simp; omega)
    (eval_wordAdd (x := v1) (d := dwDst) (a := dwDst) (b := dwOneW)
      (by simp +decide [v1, Data.write, hzDst]; rfl)
      (by simp +decide [v1, Data.write, hzO]; rfl) (by omega))
  set v2 := v1.set dwDst (.inl (5 * i + 2))
  have hB3 := codeAt_seq_right hB2
  have hs17 := RRuns.op (w := w) (codeAt_seq_left hB3)
    (by simp; omega)
    (eval_store_real (x := v2) (a := dwDst) (s := dwPy)
      (by simp +decide [v2, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [v2, v1, Data.write, Data.set, Function.update, hpy]; rfl))
  set v3 := v2.write (5 * i + 2) (.inr py)
  have hB4 := codeAt_seq_right hB3
  have hs18 := RRuns.op (w := w) (codeAt_seq_left hB4)
    (by simp; omega)
    (eval_wordAdd (x := v3) (d := dwDst) (a := dwDst) (b := dwOneW)
      (by simp +decide [v3, v2, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [v3, v2, v1, Data.write, Data.set, Function.update, hzO]; rfl) (by omega))
  set v4 := v3.set dwDst (.inl (5 * i + 3))
  have hB5 := codeAt_seq_right hB4
  have hs19 := RRuns.op (w := w) (codeAt_seq_left hB5)
    (by simp; omega)
    (eval_store_real (x := v4) (a := dwDst) (s := dwQx)
      (by simp +decide [v4, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [v4, v3, v2, v1, Data.write, Data.set, Function.update, hqx]; rfl))
  set v5 := v4.write (5 * i + 3) (.inr qx)
  have hB6 := codeAt_seq_right hB5
  have hs20 := RRuns.op (w := w) (codeAt_seq_left hB6)
    (by simp; omega)
    (eval_wordAdd (x := v5) (d := dwDst) (a := dwDst) (b := dwOneW)
      (by simp +decide [v5, v4, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [v5, v4, v3, v2, v1, Data.write, Data.set, Function.update, hzO]; rfl)
      (by omega))
  set v6 := v5.set dwDst (.inl (5 * i + 4))
  have hB7 := codeAt_seq_right hB6
  have hs21 := RRuns.op (w := w) (codeAt_seq_left hB7)
    (by simp; omega)
    (eval_store_real (x := v6) (a := dwDst) (s := dwQy)
      (by simp +decide [v6, Data.set, Function.update]; rfl) (by omega)
      (by simp +decide [v6, v5, v4, v3, v2, v1, Data.write, Data.set, Function.update, hqy]; rfl))
  set v7 := v6.write (5 * i + 4) (.inr qy)
  have hB8 := codeAt_seq_right hB7
  have hs22 := RRuns.op (w := w) (codeAt_seq_left hB8)
    (by simp; omega)
    (eval_wordAdd (x := v7) (d := dwDst) (a := dwDst) (b := dwOneW)
      (by simp +decide [v7, v6, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [v7, v6, v5, v4, v3, v2, v1, Data.write, Data.set, Function.update, hzO]
          rfl) (by omega))
  set v8 := v7.set dwDst (.inl (5 * i + 5))
  have hB9 := codeAt_seq_right hB8
  set kw : ℕ := if i = 0 then 0 else 1
  have hBrK : ∀ {pc : ℕ}, CodeAt p pc
        (.branch (cWordEq dwI dwZeroW) (rStore dwDst dwZeroW) (rStore dwDst dwOneW)) →
      pc + (RCode.branch (cWordEq dwI dwZeroW) (rStore dwDst dwZeroW)
        (rStore dwDst dwOneW)).size < 2 ^ w →
      ∃ stK, stK ≤ 3 ∧
        RRuns w p pc
          (.branch (cWordEq dwI dwZeroW) (rStore dwDst dwZeroW) (rStore dwDst dwOneW))
          v8 (v8.write (5 * i + 5) (.inl kw)) stK := by
    intro pc hKAt hKPC
    have hck := eval_cWordEq (w := w) (x := v8) (a := dwI) (b := dwZeroW)
      (by simp +decide [v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update,
        hzI]; rfl)
      (by simp +decide [v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update,
        hzZ]; rfl)
      (by omega) (by omega)
    by_cases hi0 : i = 0
    · simp only [hi0, decide_true] at hck
      have hst0 := RRuns.op (w := w) (codeAt_branch_true hKAt)
        (by simp at hKPC ⊢; omega)
        (eval_store_word (x := v8) (a := dwDst) (s := dwZeroW)
          (by simp +decide [v8, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update,
            hzZ]; rfl) (by omega))
      have hkw : kw = 0 := by simp [kw, hi0]
      exact ⟨2, by omega, hkw ▸ RRuns.branch_true hKAt hKPC hck hst0⟩
    · simp only [hi0, decide_false] at hck
      have hst1 := RRuns.op (w := w) (codeAt_branch_false hKAt)
        (by simp at hKPC ⊢; omega)
        (eval_store_word (x := v8) (a := dwDst) (s := dwOneW)
          (by simp +decide [v8, Data.set, Function.update]; rfl) (by omega)
          (by simp +decide [v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update,
            hzO]; rfl) (by omega))
      have hkw : kw = 1 := by simp [kw, hi0]
      exact ⟨3, by omega, hkw ▸ RRuns.branch_false hKAt hKPC hck hst1⟩
  obtain ⟨stK, hstK, hs23⟩ := hBrK (codeAt_seq_left hB9)
    (by simp; omega)
  set v9 := v8.write (5 * i + 5) (.inl kw)
  have hB10 := codeAt_seq_right hB9
  have hs24 := RRuns.op (w := w) (codeAt_seq_left hB10)
    (by simp; omega)
    (eval_wordAdd (x := v9) (d := dwDst) (a := dwDst) (b := dwOneW)
      (by simp +decide [v9, v8, Data.write, Data.set, Function.update]; rfl)
      (by simp +decide [v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.write, Data.set, Function.update,
        hzO]; rfl) (by omega))
  set v10 := v9.set dwDst (.inl (5 * (i + 1) + 1))
  have hB11 := codeAt_seq_right hB10
  have hs25 := RRuns.op (w := w) hB11
    (by simp; omega)
    (eval_wordAdd (x := v10) (d := dwI) (a := dwI) (b := dwOneW)
      (by simp +decide [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.write, Data.set,
        Function.update, hzI]; rfl)
      (by simp +decide [v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.write, Data.set,
        Function.update, hzO]; rfl) (by omega))
  set v11 := v10.set dwI (.inl (i + 1))
  refine ⟨v11, _,
    hs15.seq (hs16.seq (hs17.seq (hs18.seq (hs19.seq (hs20.seq (hs21.seq (hs22.seq
      (hs23.seq (hs24.seq hs25))))))))),
    by omega,
    by simp +decide [v11, Data.set, Function.update],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzSrc],
    by simp +decide [v11, v10, Data.set, Function.update],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzO],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzZ],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzLam],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzTot],
    by simp +decide [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write,
      Function.update, hzN],
    by simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update],
    by simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, Data.set, Data.write, Function.update],
    by simp [v11, v10, v9, v8, v7, v6, v5, Data.set, Data.write, Function.update],
    by simp [v11, v10, v9, v8, v7, Data.set, Data.write, Function.update],
    by simp [v11, v10, v9, Data.set, Data.write, Function.update, kw],
    fun a ha ↦ by
      have h1 : a ≠ 5 * i + 1 := by rcases ha with h | h <;> omega
      have h2 : a ≠ 5 * i + 2 := by rcases ha with h | h <;> omega
      have h3 : a ≠ 5 * i + 3 := by rcases ha with h | h <;> omega
      have h4 : a ≠ 5 * i + 4 := by rcases ha with h | h <;> omega
      have h5 : a ≠ 5 * i + 5 := by rcases ha with h | h <;> omega
      simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set, Data.write, Function.update,
        h1, h2, h3, h4, h5]⟩

theorem rGeomBaseToDoubleWedges_spec {ε : ℚ} (hε0 : 0 < (ε : ℝ)) (hε4 : (ε : ℝ) ≤ 1 / 4)
    (U : List (ℕ × Fin 3)) {w : ℕ} (hw : 4 * Nat.clog 2 (U.length + 2) + 12 ≤ w) :
    let p := (rGeomBaseToDoubleWedges ε).assemble 0
    ∃ (X : ℕ) (R₀ R₁ R₂ : List ℕ) (hR : ValidGeomRows U X R₀ R₁ R₂) (t : ℕ),
      let D := geomBaseDoubleWedges (ε : ℝ) hε0 hε4 hR
      Runs w p ⟨0, Data.init (.inl 0) (encodeGeomBase U)⟩
        ⟨p.length, Data.init (.inl 0) (encodeDoubleWedges D)⟩ t ∧
      t ≤ 260 * U.length * Nat.clog 2 (U.length + 2) + 800 ∧
      D.length ≤ U.length + 6 ∧
      countBowties D = 1 := by
  intro p
  set n := U.length
  have h2w : 10 * n + 800 < 2 ^ w := by
    have hcl : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide) _
    have hpow : 2 ^ (Nat.clog 2 (n + 2) + 12) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    have : 2 ^ 12 = 4096 := by norm_num
    nlinarith
  have hAt : CodeAt p 0 (rGeomBaseToDoubleWedges ε) := codeAt_self (rGeomBaseToDoubleWedges ε)
  obtain ⟨X, R₀, R₁, R₂, hR, x1, st1, hR1, hst1, hx1N, hx1X, hx1OB, hx1Tot, _, _,
      hx1Segs, hx1Hi⟩ :=
    rBuildGeomBaseOutBuf_spec (w := w) hε0 hε4 U (codeAt_seq_left hAt) (by omega)
  set S : List Segment2D := [geomBaseStabSeg X]
  set A : List Segment2D := geomBaseAvoidSegs (ε : ℝ) hε0 hε4 hR
  set D : List DoubleWedge := geomBaseDoubleWedges (ε : ℝ) hε0 hε4 hR
  set total : ℕ := R₀.length + R₁.length + R₂.length + 6
  set outBase : ℕ := 6 * n + 40
  set lam : ℝ := (X : ℝ) + 3
  have hAlen : A.length = R₀.length + R₁.length + R₂.length + 5 :=
    geomBaseAvoidSegs_length _ _ _ hR
  have hSAlen : (S ++ A).length = total := by simp [S, total, hAlen]
  have hDlen : D.length = total := geomBaseDoubleWedges_length _ _ _ hR
  have htot_eq : total = R₀.length + R₁.length + R₂.length + 6 := rfl
  have htot_le : total ≤ n + 6 := by have := hR.len_le; omega
  -- Helper linking `D[k]` fields to `(S ++ A)[k]`.
  have hD_get : ∀ (k : ℕ) (hk : k < total),
      let s := (S ++ A)[k]'(by omega)
      let d := D[k]'(by omega)
      d.line₁.slope = s.p 0 + lam * s.p 1 ∧
      d.line₁.intercept = -(s.p 1) ∧
      d.line₂.slope = s.q 0 + lam * s.q 1 ∧
      d.line₂.intercept = -(s.q 1) ∧
      (match d.kind with | .bowtie => 0 | .hourglass => 1) = (if k = 0 then 0 else 1) := by
    intro k hk
    cases k with
    | zero =>
      dsimp only
      rw [geomBaseDoubleWedges_getElem_zero]
      simp [S, lam]
    | succ k =>
      have hkA : k < A.length := by omega
      have hSA : (S ++ A)[k + 1]'(by omega) = A[k]'hkA := by
        simp [S]
      have hDk : D[k + 1]'(by omega) =
          (horizShearSeg lam (A[k]'hkA)).dualHourglass
            (horizShearSeg_nonvert_of_avoid hε0 hε4 hR (List.getElem_mem hkA)) :=
        geomBaseDoubleWedges_getElem_succ _ hε0 hε4 hR hkA _
      dsimp only
      rw [hSA, hDk]
      simp
  have hFAt : CodeAt p 497 rDWFinish := by
    simpa only [Nat.zero_add, rBuildGeomBaseOutBuf_size] using codeAt_seq_right hAt
  have hIAt : CodeAt p 497 rDWInit := codeAt_seq_left hFAt
  have hRest1 := codeAt_seq_right hFAt
  have hLAt : CodeAt p 506 rDWLoop := by
    simpa only [rDWInit_size] using codeAt_seq_left hRest1
  have hCAt : CodeAt p 537 rDWCleanup := by
    have h := codeAt_seq_right hRest1
    simpa only [rDWInit_size, rDWLoop_size, rSeqList_singleton] using h
  have hLPC : 506 + rDWLoop.size < 2 ^ w := by rw [rDWLoop_size]; omega
  -- Step 1: `rDWInit` (9 instructions).
  have hi1 := RRuns.op (w := w) (codeAt_seq_left hIAt) (by omega)
    (eval_constW (x := x1) (d := dwZeroW) (k := 0) (by omega))
  set u1 := x1.set dwZeroW (.inl 0)
  have hI2 := codeAt_seq_right hIAt
  have hi2 := RRuns.op (w := w) (codeAt_seq_left hI2) (by simp; omega)
    (eval_constW (x := u1) (d := dwOneW) (k := 1) (by omega))
  set u2 := u1.set dwOneW (.inl 1)
  have hI3 := codeAt_seq_right hI2
  have hi3 := RRuns.op (w := w) (codeAt_seq_left hI3) (by simp; omega)
    (eval_constW (x := u2) (d := dwI) (k := 0) (by omega))
  set u3 := u2.set dwI (.inl 0)
  have hI4 := codeAt_seq_right hI3
  have hi4 := RRuns.op (w := w) (codeAt_seq_left hI4) (by simp; omega)
    (eval_constW (x := u3) (d := dwTmp) (k := 2) (by omega))
  set u4 := u3.set dwTmp (.inl 2)
  have hI5 := codeAt_seq_right hI4
  have hi5 := RRuns.op (w := w) (codeAt_seq_left hI5) (by simp; omega)
    (eval_wordAdd (x := u4) (d := dwSrc) (a := gbOutBase) (b := dwTmp)
      (by simp +decide [u4, u3, u2, u1, Data.set, Function.update, hx1OB]; rfl)
      (by simp +decide [u4, Data.set, Function.update]; rfl) (by omega))
  set u5 := u4.set dwSrc (.inl (outBase + 2))
  have hI6 := codeAt_seq_right hI5
  have hi6 := RRuns.op (w := w) (codeAt_seq_left hI6)
    (by simp; omega)
    (eval_constW (x := u5) (d := dwDst) (k := 1) (by omega))
  set u6 := u5.set dwDst (.inl 1)
  have hI7 := codeAt_seq_right hI6
  have hi7 := RRuns.op (w := w) (codeAt_seq_left hI7)
    (by simp; omega)
    (by simpa using eval_constQ (w := w) (x := u6) (d := dwTmp) (q := 3))
  set u7 := u6.set dwTmp (.inr 3)
  have hI8 := codeAt_seq_right hI7
  have hi8 := RRuns.op (w := w) (codeAt_seq_left hI8)
    (by simp; omega)
    (eval_add (x := u7) (d := dwLam) (a := gbX) (b := dwTmp)
      (by simp +decide [u7, u6, u5, u4, u3, u2, u1, Data.set, Function.update, hx1X]; rfl)
      (by simp +decide [u7, Data.set, Function.update]; rfl))
  set u8 := u7.set dwLam (.inr lam)
  have hI9 := codeAt_seq_right hI8
  have hi9 := RRuns.op (w := w) hI9
    (by simp; omega)
    (eval_store_word (x := u8) (a := dwZeroW) (s := gbTotal)
      (by simp +decide [u8, u7, u6, u5, u4, u3, u2, u1, Data.set, Function.update]; rfl)
      (by omega)
      (by simp +decide [u8, u7, u6, u5, u4, u3, u2, u1, Data.set, Function.update, hx1Tot]; rfl)
      (by omega))
  set x2 := u8.write 0 (.inl total)
  have hRI : RRuns w p 497 rDWInit x1 x2 9 :=
    hi1.seq (hi2.seq (hi3.seq (hi4.seq (hi5.seq (hi6.seq (hi7.seq (hi8.seq hi9)))))))
  -- Step 2: `rDWLoop` transforms `total` segments into `encodeDoubleWedges D` at `mem[1..5*total]`.
  have hLoop : ∀ (rem i : ℕ) (z : Data realRAM 24),
      i + rem = total →
      z.regs dwI = .inl i → z.regs dwSrc = .inl (outBase + 2 + 4 * i) →
      z.regs dwDst = .inl (5 * i + 1) → z.regs dwOneW = .inl 1 →
      z.regs dwZeroW = .inl 0 → z.regs dwLam = .inr lam →
      z.regs gbTotal = .inl total → z.regs gbN = .inl n →
      SegsAtMem z.mem (outBase + 2) (S ++ A) →
      (∀ a, 10 * n + 70 ≤ a → z.mem a = .inl 0) →
      z.mem 0 = .inl total →
      ∃ (y : Data realRAM 24) (st : ℕ),
        RRuns w p 506 rDWLoop z y st ∧ st ≤ 31 * rem + 2 ∧
        y.regs dwDst = .inl (5 * total + 1) ∧ y.regs dwZeroW = .inl 0 ∧
        y.regs dwOneW = .inl 1 ∧ y.regs gbN = .inl n ∧
        y.mem 0 = .inl total ∧
        (∀ a, 5 * i + 1 ≤ a → a < 5 * total + 1 → y.mem a = encodeDoubleWedges D a) ∧
        (∀ a, (a < 5 * i + 1 ∨ 5 * total + 1 ≤ a) → y.mem a = z.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi hzI _ hzDst hzO hzZ _ hzTot hzN _ _ hz0
      have hieq : i = total := by omega
      subst hieq
      have hc := eval_cWordLt (w := w) hzI hzTot (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, 2, RRuns.while_false hLAt hLPC hc, by omega, hzDst, hzZ, hzO, hzN, hz0,
        fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩
    | succ rem ih =>
      intro i z hi hzI hzSrc hzDst hzO hzZ hzLam hzTot hzN hzSegs hzHi hz0
      have hilt : i < total := by omega
      have hc := eval_cWordLt (w := w) hzI hzTot (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB : CodeAt p 508 rDWLoopBody := codeAt_while_body hLAt
      have hSAi : i < (S ++ A).length := by omega
      set s := (S ++ A)[i]'hSAi
      obtain ⟨hsp0, hsp1, hsq0, hsq1⟩ := hzSegs i hSAi
      obtain ⟨vMid, hLS, hvMidMem, hvMidI, hvMidSrc, hvMidDst, hvMidO, hvMidZ, hvMidLam,
          hvMidTot, hvMidN, hvMidPx, hvMidPy, hvMidQx, hvMidQy⟩ :=
        rDWLoadShear_spec (codeAt_seq_left hB) hilt htot_le rfl h2w hzI hzSrc hzDst hzO hzZ hzLam
          hzTot hzN hsp0 hsp1 hsq0 hsq1
      have hB2 : CodeAt p 522 rDWStoreStep := by
        simpa only [rDWLoadShear_size] using codeAt_seq_right hB
      obtain ⟨vEnd, stS, hSt, hstS, hvEndI, hvEndSrc, hvEndDst, hvEndO, hvEndZ, hvEndLam,
          hvEndTot, hvEndN, hm1, hm2, hm3, hm4, hm5, hvEndOut⟩ :=
        rDWStoreStep_spec hB2 hilt htot_le h2w hvMidI hvMidSrc hvMidDst hvMidO hvMidZ hvMidLam
          hvMidTot hvMidN hvMidPx hvMidPy hvMidQx hvMidQy
      have hSt' : RRuns w p (508 + rDWLoadShear.size) rDWStoreStep vMid vEnd stS := by
        simpa only [rDWLoadShear_size] using hSt
      have hbody : RRuns w p 508 rDWLoopBody z vEnd (14 + stS) := hLS.seq hSt'
      have hvEndOutZ : ∀ a, (a < 5 * i + 1 ∨ 5 * i + 6 ≤ a) → vEnd.mem a = z.mem a :=
        fun a ha ↦ (hvEndOut a ha).trans (congrFun hvMidMem a)
      have hvEndSegs : SegsAtMem vEnd.mem (outBase + 2) (S ++ A) := by
        intro k hk
        have hlt : 5 * i + 6 ≤ outBase + 2 + 4 * k := by omega
        obtain ⟨m0, m1, m2, m3⟩ := hzSegs k hk
        exact ⟨by rw [hvEndOutZ _ (Or.inr (by omega)), m0],
          by rw [hvEndOutZ _ (Or.inr (by omega)), m1],
          by rw [hvEndOutZ _ (Or.inr (by omega)), m2],
          by rw [hvEndOutZ _ (Or.inr (by omega)), m3]⟩
      obtain ⟨y, stR, hRR, hstR, hyDst, hyZ, hyO, hyN, hy0, hyEnc, hyPres⟩ :=
        ih (i + 1) vEnd (by omega) hvEndI hvEndSrc hvEndDst hvEndO hvEndZ hvEndLam hvEndTot hvEndN
          hvEndSegs (fun a ha ↦ by rw [hvEndOutZ a (Or.inr (by omega))]; exact hzHi a ha)
          (by rw [hvEndOutZ 0 (Or.inl (by omega))]; exact hz0)
      refine ⟨y, _, RRuns.while_step hLAt hLPC hc hbody hRR, by omega, hyDst, hyZ, hyO, hyN, hy0,
        fun a ha1 ha2 ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases ha5 : 5 * (i + 1) + 1 ≤ a
        · exact hyEnc a ha5 ha2
        · rw [hyPres a (Or.inl (by omega))]
          obtain ⟨hs1e, hb1e, hs2e, hb2e, hke⟩ := hD_get i hilt
          have hcases : a = 5 * i + 1 ∨ a = 5 * i + 2 ∨ a = 5 * i + 3 ∨
              a = 5 * i + 4 ∨ a = 5 * i + 5 := by omega
          have hltD : i < D.length := by omega
          obtain ⟨he1, he2, he3, he4, he5⟩ := encodeDoubleWedges_entry D hltD
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · rw [he1, hs1e]; exact hm1
          · rw [he2, hb1e]; exact hm2
          · rw [he3, hs2e]; exact hm3
          · rw [he4, hb2e]; exact hm4
          · rw [he5, hm5]; congr 1; exact hke.symm
      · rw [hyPres a (by rcases ha with h | h <;> [left; right] <;> omega),
          hvEndOutZ a (by rcases ha with h | h <;> [left; right] <;> omega)]
  obtain ⟨x3, stL, hRL, hstL, hx3Dst, hx3Z, hx3O, hx3N, hx30, hx3Enc, hx3Pres⟩ :=
    hLoop total 0 x2 (by omega)
      (by simp +decide [x2, u8, u7, u6, u5, u4, u3, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, u7, u6, u5, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, u7, u6, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, u7, u6, u5, u4, u3, u2, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, Data.write, Data.set, Function.update])
      (by simp +decide [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update,
        hx1Tot])
      (by simp +decide [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update,
        hx1N]; rfl)
      (fun k hk ↦ by
        obtain ⟨m0, m1, m2, m3⟩ := hx1Segs k hk
        exact ⟨by
            simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update, m0],
          by simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update, m1],
          by simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update, m2],
          by simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update, m3]⟩)
      (fun a ha ↦ by
        simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update,
          show a ≠ 0 by omega, hx1Hi a ha])
      (by simp [x2, Data.write, Function.update])
  -- Step 3: `rDWCleanup` zeros `[5 * total + 1 .. 10 * n + 70)` and all 24 registers.
  have hc1 := RRuns.op (w := w) (codeAt_seq_left hCAt) (by omega)
    (eval_constW (x := x3) (d := dwTmp) (k := 10) (by omega))
  set w1 := x3.set dwTmp (.inl 10)
  have hC2 := codeAt_seq_right hCAt
  have hc2 := RRuns.op (w := w) (codeAt_seq_left hC2) (by simp; omega)
    (eval_wordMul (x := w1) (d := dwEnd) (a := dwTmp) (b := gbN)
      (by simp +decide [w1, Data.set, Function.update]; rfl)
      (by simp +decide [w1, Data.set, Function.update, hx3N]; rfl)
      (by omega) (by omega) (by omega))
  set w2 := w1.set dwEnd (.inl (10 * n))
  have hC3 := codeAt_seq_right hC2
  have hc3 := RRuns.op (w := w) (codeAt_seq_left hC3)
    (by simp; omega)
    (eval_constW (x := w2) (d := dwTmp) (k := 70) (by omega))
  set w3 := w2.set dwTmp (.inl 70)
  have hC4 := codeAt_seq_right hC3
  have hc4 := RRuns.op (w := w) (codeAt_seq_left hC4)
    (by simp; omega)
    (eval_wordAdd (x := w3) (d := dwEnd) (a := dwEnd) (b := dwTmp)
      (by simp +decide [w3, w2, Data.set, Function.update]; rfl)
      (by simp +decide [w3, Data.set, Function.update]; rfl) (by omega))
  set w4 := w3.set dwEnd (.inl (10 * n + 70))
  have hC5 := codeAt_seq_right hC4
  obtain ⟨w5, hc5, hw5Zero, hw5Pres, _, _⟩ :=
    rZeroRange_spec (w := w) (by decide) (by decide) (by decide) (codeAt_seq_left hC5)
      (by rw [rZeroRange_size]; simp; omega)
      (10 * n + 70 - (5 * total + 1)) (5 * total + 1) (10 * n + 70) w4 (by omega) rfl (by omega)
      (by simp +decide [w4, w3, w2, w1, Data.set, Function.update, hx3Dst])
      (by simp +decide [w4, Data.set, Function.update])
      (by simp +decide [w4, w3, w2, w1, Data.set, Function.update, hx3Z])
      (by simp +decide [w4, w3, w2, w1, Data.set, Function.update, hx3O])
  have hC6 := codeAt_seq_right hC5
  have hc6 := rZeroRegs_spec (w := w) hC6
    (by rw [rZeroRange_size, rZeroRegs_size]; simp; omega)
    w5
  have hw5_mem : w5.mem = encodeDoubleWedges D := by
    funext (a : ℕ)
    by_cases ha0 : a = 0
    · subst ha0
      rw [hw5Pres 0 (Or.inl (by omega))]
      simp only [w4, w3, w2, w1, Data.set]
      simpa [hDlen] using hx30
    · by_cases ha1 : a < 5 * total + 1
      · rw [hw5Pres a (Or.inl ha1)]
        simp only [w4, w3, w2, w1, Data.set]
        exact hx3Enc a (Nat.pos_of_ne_zero ha0) ha1
      · have henc0 : encodeDoubleWedges D a = .inl 0 := encodeDoubleWedges_beyond D (by omega)
        rw [henc0]
        by_cases ha2 : a < 10 * n + 70
        · exact hw5Zero a (by omega) ha2
        · rw [hw5Pres a (Or.inr (by omega))]
          simp only [w4, w3, w2, w1, Data.set]
          rw [hx3Pres a (Or.inr (by omega))]
          simp [x2, u8, u7, u6, u5, u4, u3, u2, u1, Data.write, Data.set, Function.update, ha0,
            hx1Hi a (by omega)]
  rw [hw5_mem] at hc6
  have hRC : RRuns w p 537 rDWCleanup x3 (Data.init (.inl 0) (encodeDoubleWedges D))
      (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - (5 * total + 1)) + 2) + 24))))) := by
    dsimp only [rDWCleanup]
    simp only [rSeqList_cons_cons, rSeqList_singleton]
    exact hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq hc6))))
  have hRL' : RRuns w p (497 + rDWInit.size) rDWLoop x2 x3 stL := by
    simpa only [rDWInit_size] using hRL
  have hRC' : RRuns w p (497 + rDWInit.size + rDWLoop.size) rDWCleanup x3
      (Data.init (.inl 0) (encodeDoubleWedges D))
      (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - (5 * total + 1)) + 2) + 24))))) := by
    simpa only [rDWInit_size, rDWLoop_size] using hRC
  have hRF0 : RRuns w p 497 rDWFinish x1 (Data.init (.inl 0) (encodeDoubleWedges D))
      (9 + (stL + (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - (5 * total + 1)) + 2) + 24))))))) :=
    hRI.seq (hRL'.seq hRC')
  have hRF : RRuns w p (0 + (rBuildGeomBaseOutBuf ε).size) rDWFinish x1
      (Data.init (.inl 0) (encodeDoubleWedges D))
      (9 + (stL + (1 + (1 + (1 + (1 + ((4 * (10 * n + 70 - (5 * total + 1)) + 2) + 24))))))) := by
    simpa only [Nat.zero_add, rBuildGeomBaseOutBuf_size] using hRF0
  have hcl1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h0; push Not at h0
    have h0' : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [h0'] at hle; omega
  have hst1' : st1 ≤ 180 * n * Nat.clog 2 (n + 2) + 250 := hst1
  have h51 : 51 * n ≤ 80 * n * Nat.clog 2 (n + 2) := by nlinarith only [hcl1]
  have h260 : 180 * n * Nat.clog 2 (n + 2) + 80 * n * Nat.clog 2 (n + 2) =
      260 * n * Nat.clog 2 (n + 2) := by ring
  have hAll := hR1.seq hRF
  refine ⟨X, R₀, R₁, R₂, hR, _, hAll.toRuns_assemble,
    by omega, by change D.length ≤ n + 6; omega,
    geomBaseDoubleWedges_countBowties _ hε0 hε4 hR⟩

/-- **Corollary 5.5 (mixed formulation, single bowtie)** (`col:3sum`, `main.tex:578-583`):
`DoubleWedgeIntersectionMixed` cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for any
`ε > 0`, even with exactly 1 bowtie and `n - 1` hourglasses, unless Conjecture 5.2 fails. -/
theorem cor_3sum_mixed_single_bowtie (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        (fun D : { D : List DoubleWedge // countBowties D = 1 } ↦ DoubleWedgeIntersectionMixed D.1)
        (fun D ↦ D.1.length)
        (fun D ↦ encodeDoubleWedges D.1)
        (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  have hε0 : (0 : ℝ) < ((1 / 4 : ℚ) : ℝ) := by norm_num
  have hε4 : ((1 / 4 : ℚ) : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨δ, hδ, hDecGB⟩ := realRAM_reduce_subquad
    (P := GeomBase) (sizeA := List.length) (encA := encodeGeomBase)
    (Q := fun D : { D : List DoubleWedge // countBowties D = 1 } ↦ DoubleWedgeIntersectionMixed D.1)
    (sizeB := fun D ↦ D.1.length)
    (encB := fun D ↦ encodeDoubleWedges D.1)
    ((rGeomBaseToDoubleWedges (1 / 4)).assemble 0) 800 1 6 12 (by decide)
    (fun U w hw ↦ by
      obtain ⟨X, R₀, R₁, R₂, hR, t, hRun, ht, hlen, hcnt⟩ :=
        rGeomBaseToDoubleWedges_spec (ε := 1 / 4) hε0 hε4 U (w := w) (by omega)
      refine ⟨⟨geomBaseDoubleWedges ((1 / 4 : ℚ) : ℝ) hε0 hε4 hR, hcnt⟩, t, hRun,
        by nlinarith, by simpa using hlen, ?_⟩
      have heq := doubleWedgeMixed_iff_geomBase hR
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using heq.symm)
    hε hDec
  exact thm_geomBase_3sum hConj δ hδ hDecGB

/-- **Corollary 5.5 (mixed formulation)** (`col:3sum`, `main.tex:578-580`):
`DoubleWedgeIntersectionMixed` cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for any
`ε > 0` unless Conjecture 5.2 fails. -/
theorem cor_3sum_mixed (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        DoubleWedgeIntersectionMixed List.length encodeDoubleWedges (fun n ↦ (n : ℝ) ^ (2 -
          ε)) := by
  intro ε hε hDec
  apply cor_3sum_mixed_single_bowtie hConj ε hε
  obtain ⟨r, prog, C, cW, hcW, hSpec⟩ := hDec
  exact ⟨r, prog, C, cW, hcW, fun D w hw ↦ hSpec D.1 w hw⟩

/-- **Corollary 5.5 (closed formulation, single bowtie)** (`col:3sum`, `main.tex:578-583`):
`DoubleWedgeIntersection` cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for any
`ε > 0`, even with exactly 1 bowtie and `n - 1` hourglasses, unless Conjecture 5.2 fails. -/
theorem cor_3sum_single_bowtie (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        (fun D : { D : List DoubleWedge // countBowties D = 1 } ↦ DoubleWedgeIntersection D.1)
        (fun D ↦ D.1.length)
        (fun D ↦ encodeDoubleWedges D.1)
        (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  have hε0 : (0 : ℝ) < ((1 / 8 : ℚ) : ℝ) := by norm_num
  have hε4 : ((1 / 8 : ℚ) : ℝ) ≤ 1 / 4 := by norm_num
  obtain ⟨δ, hδ, hDecGB⟩ := realRAM_reduce_subquad
    (P := GeomBase) (sizeA := List.length) (encA := encodeGeomBase)
    (Q := fun D : { D : List DoubleWedge // countBowties D = 1 } ↦ DoubleWedgeIntersection D.1)
    (sizeB := fun D ↦ D.1.length)
    (encB := fun D ↦ encodeDoubleWedges D.1)
    ((rGeomBaseToDoubleWedges (1 / 8)).assemble 0) 800 1 6 12 (by decide)
    (fun U w hw ↦ by
      obtain ⟨X, R₀, R₁, R₂, hR, t, hRun, ht, hlen, hcnt⟩ :=
        rGeomBaseToDoubleWedges_spec (ε := 1 / 8) hε0 hε4 U (w := w) (by omega)
      refine ⟨⟨geomBaseDoubleWedges ((1 / 8 : ℚ) : ℝ) hε0 hε4 hR, hcnt⟩, t, hRun,
        by nlinarith, by simpa using hlen, ?_⟩
      have heq := doubleWedgeClosed_iff_geomBase hR
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using heq.symm)
    hε hDec
  exact thm_geomBase_3sum hConj δ hδ hDecGB

/-- **Corollary 5.5** (`col:3sum`, `main.tex:578-580`):
**Double-Wedge Intersection** cannot be solved in `O(n ^ (2 - ε))` time on the Real-RAM for any
`ε > 0` unless **Conjecture 5.2** (`ThreeSumIntConjecture`) fails. -/
theorem cor_3sum (hConj : ThreeSumIntConjecture) :
    ∀ ε : ℝ, 0 < ε →
      ¬RealRAMDecidableInTime
        DoubleWedgeIntersection List.length encodeDoubleWedges (fun n ↦ (n : ℝ) ^ (2 - ε)) := by
  intro ε hε hDec
  apply cor_3sum_single_bowtie hConj ε hε
  obtain ⟨r, prog, C, cW, hcW, hSpec⟩ := hDec
  exact ⟨r, prog, C, cW, hcW, fun D w hw ↦ hSpec D.1 w hw⟩

end Papers.arxiv_2604_23330

end
