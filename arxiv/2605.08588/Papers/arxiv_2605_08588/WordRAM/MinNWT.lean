module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import Papers.arxiv_2605_08588.WordRAM.ExactNWT

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Corollary (`Min-NWT`, `main.tex:350-353`): Minimum Node-Weighted Triangles

Formalizes the executable standard Word-RAM algorithm for the **Corollary** of **Theorem 1**
(`main.tex:348-353`, [VW2013, Theorem 3.3]): given any square Boolean matrix-multiplication
subroutine `mm : SquareMMCallee r` satisfying Assumption 2 (`IsMMMonotone mm.time`), computes
the exact minimum weight of a triangle in an `n`-vertex graph (`1 ≤ n`) with integer vertex
weights `|wt v| ≤ W` (or reports `none` if `G` is triangle-free) in
`≤ 3000 * mm.time n * (Nat.log 2 (2 * W) + 2)` charged Word-RAM instructions (`O(MM(n) · log W)`).

## Main definitions

* `decodeMinNWT`: lossless `Option ℤ` decoder for halting output words (`0 ↦ none`,
  `v + 1 ↦ some (Signed.decode v)`).
* `MinNWT.code`, `MinNWT.program`: full compiled deterministic standard Word-RAM program
  implementing the bit-by-bit floor-scaling reduction to `UnsignedNWT.code mm`.

## Main results

* `corollary_minNWT_wordRAM`: full end-to-end Word-RAM correctness and `O(MM(n) · log W)` runtime
  bound.
* `corollary_minNWT_naive_witness`: concrete non-vacuity witness instantiating
  `corollary_minNWT_wordRAM` with `naiveSquareMMCallee` on both a weighted triangle-containing
  graph (recovering the exact minimum triangle weight) and a triangle-free graph (returning `none`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-- Lossless `Option ℤ` decoder for the halting output word of `MinNWT.program`:
`0 ↦ none` (graph is triangle-free) and `v + 1 ↦ some (Signed.decode v)` (exact minimum triangle
weight). -/
@[expose] def decodeMinNWT (v : ℕ) : Option ℤ :=
  if v = 0 then none else some (Signed.decode (v - 1))

theorem decodeMinNWT_zero : decodeMinNWT 0 = none := rfl

theorem decodeMinNWT_encode_succ (z : ℤ) :
    decodeMinNWT (Signed.encode z + 1) = some z := by
  simp [decodeMinNWT]

namespace MinNWT

/-- Number of caller registers for the top-level `Min-NWT` program. -/
abbrev callerRegs : ℕ := 18
/-- Total register count `callerRegs + UnsignedNWT.totalRegs (r + 16)`. -/
abbrev totalRegs (r : ℕ) : ℕ := callerRegs + UnsignedNWT.totalRegs (r + 16)

private abbrev rN {r : ℕ} : Fin (totalRegs r) := ⟨0, by unfold totalRegs callerRegs; omega⟩
private abbrev rEnc {r : ℕ} : Fin (totalRegs r) := ⟨1, by unfold totalRegs callerRegs; omega⟩
private abbrev rAdj {r : ℕ} : Fin (totalRegs r) := ⟨2, by unfold totalRegs callerRegs; omega⟩
private abbrev rBaseWt {r : ℕ} : Fin (totalRegs r) := ⟨3, by unfold totalRegs callerRegs; omega⟩
private abbrev rTruncWt {r : ℕ} : Fin (totalRegs r) := ⟨4, by unfold totalRegs callerRegs; omega⟩
private abbrev rWork {r : ℕ} : Fin (totalRegs r) := ⟨5, by unfold totalRegs callerRegs; omega⟩
private abbrev rB {r : ℕ} : Fin (totalRegs r) := ⟨6, by unfold totalRegs callerRegs; omega⟩
private abbrev rThreeB {r : ℕ} : Fin (totalRegs r) := ⟨7, by unfold totalRegs callerRegs; omega⟩
private abbrev rZero {r : ℕ} : Fin (totalRegs r) := ⟨8, by unfold totalRegs callerRegs; omega⟩
private abbrev rOne {r : ℕ} : Fin (totalRegs r) := ⟨9, by unfold totalRegs callerRegs; omega⟩
private abbrev rTwo {r : ℕ} : Fin (totalRegs r) := ⟨10, by unfold totalRegs callerRegs; omega⟩
private abbrev rK {r : ℕ} : Fin (totalRegs r) := ⟨11, by unfold totalRegs callerRegs; omega⟩
private abbrev rM {r : ℕ} : Fin (totalRegs r) := ⟨12, by unfold totalRegs callerRegs; omega⟩
/-- Output register `13`: `0` for `none`, or `Signed.encode z + 1` for minimum weight `some z`. -/
abbrev rOut {r : ℕ} : Fin (totalRegs r) := ⟨13, by unfold totalRegs callerRegs; omega⟩
private abbrev rI {r : ℕ} : Fin (totalRegs r) := ⟨14, by unfold totalRegs callerRegs; omega⟩
private abbrev rAddr {r : ℕ} : Fin (totalRegs r) := ⟨15, by unfold totalRegs callerRegs; omega⟩
private abbrev rVal {r : ℕ} : Fin (totalRegs r) := ⟨16, by unfold totalRegs callerRegs; omega⟩
private abbrev rFlag {r : ℕ} : Fin (totalRegs r) := ⟨17, by unfold totalRegs callerRegs; omega⟩

/-- Disjoint register bank for `ShiftWeights.code`. -/
abbrev swBank {r : ℕ} (k : Fin 10) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by
    unfold totalRegs callerRegs
    rw [UnsignedNWT.totalRegs_eq, UnsignedNWT.callerRegs_eq]
    have := k.isLt; omega⟩

/-- Disjoint register bank for `UnsignedNWT.code mm`. -/
abbrev unwtBank {r : ℕ} (k : Fin (UnsignedNWT.totalRegs (r + 16))) : Fin (totalRegs r) :=
  ⟨callerRegs + k.val, by unfold totalRegs callerRegs; have := k.isLt; omega⟩

theorem swBank_injective {r : ℕ} : Function.Injective (swBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; exact Fin.ext (by omega)

theorem unwtBank_injective {r : ℕ} : Function.Injective (unwtBank (r := r)) := by
  intro a b h; have hv := congrArg Fin.val h; dsimp only [unwtBank] at hv; exact Fin.ext (by omega)

theorem caller_ne_swBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs) (k : Fin 10) :
    swBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [swBank] at hv; omega

theorem caller_ne_unwtBank {r : ℕ} (i : Fin (totalRegs r)) (hi : i.val < callerRegs)
    (k : Fin (UnsignedNWT.totalRegs (r + 16))) : unwtBank k ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [unwtBank] at hv; omega

private def parseAndPrepSW {r : ℕ} : Code .standard (totalRegs r) := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rN ← *rOne;
  rEnc ← #2;
  rAdj ← rEnc + rN;
  rVal ← rN * rN;
  rBaseWt ← rAdj + rVal;
  rTruncWt ← rBaseWt + rN;
  rWork ← rTruncWt + rN;
  ⟪.op (.copy (swBank ShiftWeights.rN) rN)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rEnc) rEnc)⟫;
  ⟪.op (.copy (swBank ShiftWeights.rWt) rBaseWt)⟫ ]

private def afterSW {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy rB (swBank ShiftWeights.rB))⟫;
  rThreeB ← rB + rB;
  rThreeB ← rThreeB + rB;
  rI ← #0 ]

private def zeroTruncBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rTruncWt + rI;
  *rAddr ← rZero;
  rI ← rI + rOne ]

private def prepUNWT {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (unwtBank UnsignedNWT.rN) rN)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rAdj) rAdj)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWt) rTruncWt)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rTarget) rVal)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWork) rWork)⟫ ]

private def callUNWT {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪prepUNWT⟫;
  ⟪(UnsignedNWT.code mm).rename unwtBank⟫;
  ⟪.op (.copy rFlag (unwtBank UnsignedNWT.rOut))⟫ ]

private def computeKInit {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← #0;
  rVal ← rB + rB ]

private def computeKBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rVal ← rVal >>> rOne;
  rK ← rK + rOne ]

private def fillTruncBody {r : ℕ} : Code .standard (totalRegs r) := ram[
  rAddr ← rBaseWt + rI;
  rVal ← *rAddr;
  rVal ← rVal >>> rK;
  rAddr ← rTruncWt + rI;
  *rAddr ← rVal;
  rI ← rI + rOne ]

private def testThree {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  rVal ← rM;
  ⟪callUNWT mm⟫;
  if rFlag = rZero then [
    rVal ← rM + rOne;
    ⟪callUNWT mm⟫;
    if rFlag = rZero then [
      rVal ← rM + rTwo;
      ⟪callUNWT mm⟫;
      if rFlag = rZero then [
        rM ← rM + rTwo;
        rM ← rM + rOne
      ] else [
        rM ← rM + rTwo
      ]
    ] else [
      rM ← rM + rOne
    ]
  ] else [
    rAddr ← rAddr
  ] ]

private def scalePre {r : ℕ} : Code .standard (totalRegs r) := ram[
  rK ← rK - rOne;
  rI ← #0 ]

private def scaleBody {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪scalePre⟫;
  while rI < rN do [ ⟪fillTruncBody⟫ ];
  rM ← rM + rM;
  ⟪testThree mm⟫ ]

private def encodeOut {r : ℕ} : Code .standard (totalRegs r) := ram[
  if rM < rThreeB then [
    rVal ← rThreeB - rM;
    rOut ← rVal + rVal;
    rOut ← rOut + rTwo
  ] else [
    rVal ← rM - rThreeB;
    rOut ← rVal + rVal;
    rOut ← rOut + rOne
  ] ]

private def preBranch {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪parseAndPrepSW⟫;
  ⟪ShiftWeights.code.rename swBank⟫;
  ⟪afterSW⟫;
  while rI < rN do [ ⟪zeroTruncBody⟫ ];
  rVal ← #0;
  ⟪callUNWT mm⟫ ]

private def triBranch {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪computeKInit⟫;
  while rZero < rVal do [ ⟪computeKBody⟫ ];
  rM ← #0;
  while rZero < rK do [ ⟪scaleBody mm⟫ ];
  ⟪encodeOut⟫ ]

/-- Structured standard Word-RAM algorithm for the **Corollary** (`Min-NWT`, `main.tex:350-353`). -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪preBranch mm⟫;
  if rFlag = rZero then [
    rOut ← #0
  ] else [
    ⟪triBranch mm⟫
  ] ]

/-- Compiled flat Word-RAM program for the **Corollary** (`Min-NWT`). -/
def program {r : ℕ} (mm : SquareMMCallee r) : Program .standard (totalRegs r) :=
  (code mm).program rOut

private structure FixedRegs {r : ℕ} (n B : ℕ) (u : Data (totalRegs r)) : Prop where
  hrN : u.regs rN = n
  hrAdj : u.regs rAdj = 2 + n
  hrBWt : u.regs rBaseWt = 2 + n + n * n
  hrTWt : u.regs rTruncWt = 2 + 2 * n + n * n
  hrWork : u.regs rWork = 2 + 3 * n + n * n
  hrB : u.regs rB = B
  hr3B : u.regs rThreeB = 3 * B
  hr0 : u.regs rZero = 0
  hr1 : u.regs rOne = 1
  hr2 : u.regs rTwo = 2

private theorem FixedRegs.of_agree {r n B : ℕ} {u v : Data (totalRegs r)}
    (h : FixedRegs n B u) (hag : ∀ k : Fin (totalRegs r), k.val ≤ 10 → v.regs k = u.regs k) :
    FixedRegs n B v where
  hrN := by rw [hag _ (by simp)]; exact h.hrN
  hrAdj := by rw [hag _ (by simp)]; exact h.hrAdj
  hrBWt := by rw [hag _ (by simp)]; exact h.hrBWt
  hrTWt := by rw [hag _ (by simp)]; exact h.hrTWt
  hrWork := by rw [hag _ (by simp)]; exact h.hrWork
  hrB := by rw [hag _ (by simp)]; exact h.hrB
  hr3B := by rw [hag _ (by simp)]; exact h.hr3B
  hr0 := by rw [hag _ (by simp)]; exact h.hr0
  hr1 := by rw [hag _ (by simp)]; exact h.hr1
  hr2 := by rw [hag _ (by simp)]; exact h.hr2

private theorem FixedRegs.set_scratch_iff {r n B : ℕ} {u : Data (totalRegs r)}
    {k : Fin (totalRegs r)} (hk : 11 ≤ k.val) (val : ℕ) :
    FixedRegs n B (u.set k val) ↔ FixedRegs n B u := by
  have hne : ∀ j : Fin (totalRegs r), j.val ≤ 10 → j ≠ k := fun j hj heq => by subst heq; omega
  exact ⟨fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj],
    fun h => h.of_agree fun j hj => by simp [Data.set_regs, hne j hj]⟩

private theorem FixedRegs.write_iff {r n B : ℕ} {u : Data (totalRegs r)} (addr val : ℕ) :
    FixedRegs n B (u.write addr val) ↔ FixedRegs n B u :=
  ⟨fun h => h.of_agree fun _ _ => rfl, fun h => h.of_agree fun _ _ => rfl⟩

private theorem width_fits_min {r w n W : ℕ} (mm : SquareMMCallee r)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w) :
    Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ∧
    Fits w (6 * W + 6) ∧
    mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w := by
  have hw2 : 2 * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_left 2 mm.widthCoeff)).trans hw
  have hfit_big : Fits w (4 * (n * n) + 12 * n + 6 * W + 12) :=
    fits_of_two_mul_clog_le hw2 (by nlinarith)
  refine ⟨hfit_big.of_le (by omega), hfit_big.of_le (by omega), ?_⟩
  have h1 : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤
      mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))
  exact h1.trans ((Nat.mul_le_mul_right _ (le_max_right 2 mm.widthCoeff)).trans hw)

private theorem exec_parseAndPrepSW {r w n : ℕ} (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hfit : Fits w (2 + 3 * n + n * n)) :
    let x : Data (totalRegs r) := Data.init (encodeNWT n G wt)
    ∃ x1, ExecWithin w parseAndPrepSW x x1 13 ∧
      x1.regs rZero = 0 ∧ x1.regs rOne = 1 ∧ x1.regs rTwo = 2 ∧
      x1.regs rN = n ∧ x1.regs rEnc = 2 ∧ x1.regs rAdj = 2 + n ∧
      x1.regs rBaseWt = 2 + n + n * n ∧ x1.regs rTruncWt = 2 + 2 * n + n * n ∧
      x1.regs rWork = 2 + 3 * n + n * n ∧
      x1.regs (swBank ShiftWeights.rN) = n ∧
      x1.regs (swBank ShiftWeights.rEnc) = 2 ∧
      x1.regs (swBank ShiftWeights.rWt) = 2 + n + n * n ∧
      x1.mem = x.mem := by
  intro x
  have hinit := init_encodeNWT (r := totalRegs r) n G wt
  have hx1 : x.mem 1 = n := hinit.2.1
  refine WP.exists_execWithin ?_
  unfold parseAndPrepSW
  wram_exec [hx1,
    hfit.of_le (by omega : 1 ≤ _), hfit.of_le (by omega : 2 ≤ _),
    hfit.of_le (by omega : 2 + n ≤ _), hfit.of_le (by omega : n * n ≤ _),
    hfit.of_le (by omega : 2 + n + n * n ≤ _),
    hfit.of_le (by omega : 2 + n + n * n + n ≤ _),
    hfit.of_le (by omega : 2 + n + n * n + n + n ≤ _)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]
  · simp [callerRegs]; omega
  · simp [callerRegs]; omega
  · simp [callerRegs]
  · simp [callerRegs]
  · simp

private theorem exec_afterSW {r w n B : ℕ} (u : Data (totalRegs r))
    (hrN : u.regs rN = n) (hrAdj : u.regs rAdj = 2 + n)
    (hrBWt : u.regs rBaseWt = 2 + n + n * n) (hrTWt : u.regs rTruncWt = 2 + 2 * n + n * n)
    (hrWork : u.regs rWork = 2 + 3 * n + n * n)
    (hr0 : u.regs rZero = 0) (hr1 : u.regs rOne = 1) (hr2 : u.regs rTwo = 2)
    (hrSWB : u.regs (swBank ShiftWeights.rB) = B) (hfit3B : Fits w (3 * B)) :
    ∃ u1 : Data (totalRegs r),
      ExecWithin w afterSW u u1 4 ∧ FixedRegs n B u1 ∧ u1.regs rI = 0 ∧ u1.mem = u.mem := by
  refine WP.exists_execWithin ?_
  unfold afterSW
  wram_exec [hrSWB, hfit3B.of_le (by omega : B + B ≤ _),
    hfit3B.of_le (by omega : B + B + B ≤ _)]
  exact ⟨⟨by wram_simp [hrN], by wram_simp [hrAdj], by wram_simp [hrBWt], by wram_simp [hrTWt],
    by wram_simp [hrWork], by wram_simp, (by wram_simp; omega), by wram_simp [hr0],
    by wram_simp [hr1], by wram_simp [hr2]⟩, by wram_simp, rfl⟩

private theorem exec_zeroTrunc {r w n B : ℕ} (u0 : Data (totalRegs r))
    (hReg : FixedRegs n B u0) (huI : u0.regs rI = 0)
    (hfit : Fits w (2 + 3 * n + n * n)) :
    ∃ u : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rN) zeroTruncBody) u0 u (n * 5 + 2) ∧
      FixedRegs n B u ∧
      (∀ v : Fin n, u.mem (2 + 2 * n + n * n + v.val) = 0) ∧
      (∀ a, a < 2 + 2 * n + n * n → u.mem a = u0.mem a) := by
  let Inv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n B p ∧
    (∀ v : Fin n, v.val < i → p.mem (2 + 2 * n + n * n + v.val) = 0) ∧
    (∀ a, a < 2 + 2 * n + n * n → p.mem a = u0.mem a)
  have hstep : ∀ i < n, ∀ p, Inv i p → p.regs rI = i →
      ∃ q, ExecWithin w zeroTruncBody p q 3 ∧ Inv (i + 1) q ∧ q.regs rI = i + 1 := by
    intro i hi p ⟨hpReg, hpDone, hpPres⟩ hpI
    refine WP.exists_execWithin ?_
    unfold zeroTruncBody
    wram_exec [hpReg.hrTWt, hpI, hpReg.hr0, hpReg.hr1,
      hfit.of_le (by omega : 2 + 2 * n + n * n + i ≤ _),
      hfit.of_le (by omega : i + 1 ≤ _)]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpReg, ?_, ?_⟩,
      by wram_simp⟩
    · intro v hv
      by_cases hvi : v.val = i
      · rw [hvi]; wram_simp [Data.write_mem, Function.update_self]
      · wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : 2 + 2 * n + n * n + v.val ≠ 2 + 2 * n + n * n + i)]
        exact hpDone v (by omega)
    · intro a ha
      wram_simp [Data.write_mem,
        Function.update_of_ne (by omega : a ≠ 2 + 2 * n + n * n + i)]
      exact hpPres a ha
  have h0 : Inv 0 u0 := ⟨hReg, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨u, eu, hu, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.1.hrN)
      (fun p hp hlt => hstep (p.regs rI) hlt p hp rfl) (by omega) (huI ▸ h0)
  exact ⟨u, eu.mono (by rw [huI]; simp only [Nat.sub_zero]; exact le_rfl),
    hu.1, fun v => hu.2.1 v v.isLt, hu.2.2⟩

private theorem exec_prepUNWT {r w n B target : ℕ} (u : Data (totalRegs r))
    (hReg : FixedRegs n B u) (huVal : u.regs rVal = target) :
    ∃ p : Data (totalRegs r),
      ExecWithin w prepUNWT u p 5 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → p.regs k = u.regs k) ∧
      p.regs (unwtBank UnsignedNWT.rN) = n ∧
      p.regs (unwtBank UnsignedNWT.rAdj) = 2 + n ∧
      p.regs (unwtBank UnsignedNWT.rWt) = 2 + 2 * n + n * n ∧
      p.regs (unwtBank UnsignedNWT.rTarget) = target ∧
      p.regs (unwtBank UnsignedNWT.rWork) = 2 + 3 * n + n * n ∧
      p.mem = u.mem := by
  have hne : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ k : Fin (UnsignedNWT.totalRegs (r + 16)), a ≠ unwtBank k :=
    fun a ha k h => caller_ne_unwtBank a ha k h.symm
  have hne1 : ∀ (a : Fin (totalRegs r)), a.val < callerRegs →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ), Function.update f (unwtBank 1) v a = f a :=
    fun a ha v f => Function.update_of_ne (hne a ha 1) v f
  have h1_ne : ∀ k : Fin (UnsignedNWT.totalRegs (r + 16)), 2 ≤ k.val →
      ∀ (v : ℕ) (f : Fin (totalRegs r) → ℕ),
        Function.update f (unwtBank k) v (unwtBank 1) = f (unwtBank 1) := fun k hk v f =>
    Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val (unwtBank_injective h)
      have hlt : 1 < UnsignedNWT.totalRegs (r + 16) := by
        rw [UnsignedNWT.totalRegs_eq, UnsignedNWT.callerRegs_eq]; omega
      simp only [Fin.val_one', Nat.mod_eq_of_lt hlt] at hv; omega) v f
  have h01 : unwtBank (r := r) 0 ≠ unwtBank 1 := fun h => by
    have hv := congrArg Fin.val (unwtBank_injective h)
    have hlt : 1 < UnsignedNWT.totalRegs (r + 16) := by
      rw [UnsignedNWT.totalRegs_eq, UnsignedNWT.callerRegs_eq]; omega
    simp only [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hlt] at hv
    omega
  have hr0 : u.regs 0 = n := hReg.hrN
  refine WP.exists_execWithin ?_
  unfold prepUNWT
  wram_exec []
  refine ⟨fun k hk => by simp only [Data.set_regs, Function.update_of_ne (hne k hk _)],
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    simp [callerRegs, hne1, h1_ne, h01, hr0, hReg.hrAdj, hReg.hrTWt, huVal, hReg.hrWork]

private theorem exec_callUNWT {r w n B W target : ℕ}
    (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wtCur : Fin n → ℕ)
    (hn : 1 ≤ n) (hReg : FixedRegs n B u) (huVal : u.regs rVal = target)
    (hwt_le : ∀ v, wtCur v ≤ 2 * W)
    (hfit_mem : Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (6 * W + 1))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmWt : ∀ v : Fin n, u.mem (2 + 2 * n + n * n + v.val) = wtCur v) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (callUNWT mm) u y (854 * mm.time n + 6) ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → k ≠ rFlag → y.regs k = u.regs k) ∧
      y.regs rFlag ≤ 1 ∧
      (y.regs rFlag = 1 ↔ HasTargetTriangle G wtCur target) ∧
      ∀ a < 2 + 3 * n + n * n, y.mem a = u.mem a := by
  obtain ⟨p, ep, hpFrame, hpN, hpAdj, hpWt, hpT, hpW, hpMem⟩ := exec_prepUNWT u hReg huVal
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q, eq, ⟨_, _, _, _, _, hqOutLe, hqOutIff, hqMem⟩, hqFrame⟩ :=
    ExecWithin.rename_post unwtBank_injective
      (UnsignedNWT.exec mm hMM (p.comap unwtBank) G wtCur
        (by omega) (by omega) hwt_le hfit_mem
        (by simpa only [show 3 * (2 * W) = 6 * W by omega] using hfit_wt) hw_mm
        hpN hpAdj hpWt hpT hpW
        (fun a b => by change p.mem _ = _; rw [hpMem]; exact hmAdj a b)
        (fun v => by change p.mem _ = _; rw [hpMem]; exact hmWt v))
  have hcopy : ∃ y, ExecWithin w
      (.op (.copy rFlag (unwtBank UnsignedNWT.rOut)) : Code .standard (totalRegs r)) q y 1 ∧
      y.regs rFlag = q.regs (unwtBank UnsignedNWT.rOut) ∧
      (∀ k : Fin (totalRegs r), k ≠ rFlag → y.regs k = q.regs k) ∧
      y.mem = q.mem := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨by simp [Data.set_regs], fun k hk => by simp [Data.set_regs, hk], rfl⟩
  obtain ⟨y, ey, hyFlag, hyReg, hyMem⟩ := hcopy
  have htime : 5 + ((if n = 0 then 8 else 854 * mm.time n) + 1) ≤ 854 * mm.time n + 6 := by
    simp only [hn0, ↓reduceIte]; omega
  unfold callUNWT
  refine ⟨y, (ep.seq (eq.seq ey)).mono htime, ?_, ?_, ?_, ?_⟩
  · intro k hk hne
    rw [hyReg k hne, hqFrame k (caller_ne_unwtBank k hk), hpFrame k hk]
  · rw [hyFlag]; exact hqOutLe
  · rw [hyFlag]; exact hqOutIff
  · intro a ha
    have hqM : q.mem a = p.mem a := hqMem a ha
    rw [hyMem, hqM, hpMem]

private theorem exec_computeK_aux {r w : ℕ} :
    ∀ (v k : ℕ) (u : Data (totalRegs r)),
      u.regs rZero = 0 → u.regs rOne = 1 → u.regs rVal = v → u.regs rK = k →
      Fits w v → Fits w (k + (if v = 0 then 0 else Nat.log 2 v + 1)) →
      ∃ y : Data (totalRegs r),
        ExecWithin w (.loop (.lt rZero rVal) computeKBody) u y
          ((if v = 0 then 0 else Nat.log 2 v + 1) * 4 + 2) ∧
        y.regs rK = k + (if v = 0 then 0 else Nat.log 2 v + 1) ∧
        y.regs rVal = 0 ∧
        (∀ j : Fin (totalRegs r), j ≠ rVal → j ≠ rK → y.regs j = u.regs j) ∧
        y.mem = u.mem := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro k u hr0 hr1 hrV hrK hfitV hfitK
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceIte, Nat.add_zero, zero_mul]
      have hcond : ¬(Cond.lt rZero rVal).Holds u := by simp [Cond.holds_lt, hr0, hrV]
      exact ⟨u, ExecWithin.loop_exit hcond, hrK, hrV, fun _ _ _ => rfl, rfl⟩
    · simp only [hv0, ↓reduceIte] at hfitK ⊢
      have hcond : (Cond.lt rZero rVal).Holds u := by simp [Cond.holds_lt, hr0, hrV]; omega
      have hshr : v >>> 1 = v / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hstep : ∃ p, ExecWithin w computeKBody u p 2 ∧
          p.regs rZero = 0 ∧ p.regs rOne = 1 ∧ p.regs rVal = v / 2 ∧ p.regs rK = k + 1 ∧
          (∀ j : Fin (totalRegs r), j ≠ rVal → j ≠ rK → p.regs j = u.regs j) ∧
          p.mem = u.mem := by
        refine WP.exists_execWithin ?_
        unfold computeKBody
        wram_exec [hrV, hr1, hrK, hshr, hfitV.of_le (Nat.div_le_self v 2),
          hfitK.of_le (by omega : k + 1 ≤ _)]
        exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp, by wram_simp,
          fun j hj1 hj2 => by simp [Data.set_regs, hj1, hj2], rfl⟩
      obtain ⟨p, ep, hp0, hp1, hpV, hpK, hpFrame, hpMem⟩ := hstep
      have hlt : v / 2 < v := Nat.div_lt_self (by omega) (by decide)
      have hlog : (if v / 2 = 0 then 0 else Nat.log 2 (v / 2) + 1) = Nat.log 2 v := by
        by_cases h1 : v = 1
        · subst h1; simp
        · have hv2 : 2 ≤ v := by omega
          have hdiv_pos : v / 2 ≠ 0 := by omega
          simp only [hdiv_pos, ↓reduceIte]
          rw [Nat.log_div_base]
          have hlog_pos : 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by decide) (by omega)
          omega
      have hfitK' : Fits w (k + 1 + (if v / 2 = 0 then 0 else Nat.log 2 (v / 2) + 1)) := by
        rw [hlog]; exact hfitK.of_le (by omega)
      obtain ⟨y, ey, hyK, hyV, hyFrame, hyMem⟩ :=
        ih (v / 2) hlt (k + 1) p hp0 hp1 hpV hpK (hfitV.of_le (Nat.div_le_self v 2)) hfitK'
      refine ⟨y, (ExecWithin.loop_iter hcond ep ey).mono (by rw [hlog]; omega),
        by rw [hyK, hlog]; omega, hyV,
        fun j hj1 hj2 => by rw [hyFrame j hj1 hj2, hpFrame j hj1 hj2], hyMem.trans hpMem⟩

private theorem exec_fillTrunc {r w n B kVal : ℕ} (u0 : Data (totalRegs r))
    (wt' : Fin n → ℕ) (hReg : FixedRegs n B u0)
    (huK : u0.regs rK = kVal) (huM : u0.regs rM = u0.regs rM) (huI : u0.regs rI = 0)
    (hfit_mem : Fits w (2 + 3 * n + n * n)) (hfit_wt : ∀ v, Fits w (wt' v))
    (hmBWt : ∀ v : Fin n, u0.mem (2 + n + n * n + v.val) = wt' v) :
    ∃ u : Data (totalRegs r),
      ExecWithin w (.loop (.lt rI rN) fillTruncBody) u0 u (n * 8 + 2) ∧
      FixedRegs n B u ∧ u.regs rK = kVal ∧ u.regs rM = u0.regs rM ∧
      (∀ v : Fin n, u.mem (2 + 2 * n + n * n + v.val) = truncWeight wt' kVal v) ∧
      (∀ a, a < 2 + 2 * n + n * n → u.mem a = u0.mem a) := by
  let Inv (i : ℕ) (p : Data (totalRegs r)) : Prop :=
    FixedRegs n B p ∧ p.regs rK = kVal ∧ p.regs rM = u0.regs rM ∧
    (∀ v : Fin n, v.val < i → p.mem (2 + 2 * n + n * n + v.val) = truncWeight wt' kVal v) ∧
    (∀ a, a < 2 + 2 * n + n * n → p.mem a = u0.mem a)
  have hstep : ∀ i < n, ∀ p, Inv i p → p.regs rI = i →
      ∃ q, ExecWithin w fillTruncBody p q 6 ∧ Inv (i + 1) q ∧ q.regs rI = i + 1 := by
    intro i hi p ⟨hpReg, hpK, hpM, hpDone, hpPres⟩ hpI
    let iFin : Fin n := ⟨i, hi⟩
    have hread : p.mem (2 + n + n * n + i) = wt' iFin := by
      rw [hpPres _ (by omega)]; exact hmBWt iFin
    have hshr : wt' iFin >>> kVal = truncWeight wt' kVal iFin := by
      rw [truncWeight_eq_div]; exact Nat.shiftRight_eq_div_pow _ _
    have hfit_tr : Fits w (truncWeight wt' kVal iFin) :=
      (hfit_wt iFin).of_le (Nat.div_le_self _ _)
    refine WP.exists_execWithin ?_
    unfold fillTruncBody
    wram_exec [hpReg.hrBWt, hpReg.hrTWt, hpI, hpK, hpReg.hr1, hread, hshr, hfit_tr,
      hfit_mem.of_le (by omega : 2 + n + n * n + i ≤ _),
      hfit_mem.of_le (by omega : 2 + 2 * n + n * n + i ≤ _),
      hfit_mem.of_le (by omega : i + 1 ≤ _)]
    refine ⟨⟨by simpa [FixedRegs.set_scratch_iff, FixedRegs.write_iff] using hpReg,
      by wram_simp [hpK], by wram_simp [hpM], ?_, ?_⟩, by wram_simp⟩
    · intro v hv
      by_cases hvi : v.val = i
      · have hvf : v = iFin := Fin.ext hvi; subst hvf
        wram_simp [Data.write_mem, iFin, Function.update_self]
      · wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : 2 + 2 * n + n * n + v.val ≠ 2 + 2 * n + n * n + i)]
        exact hpDone v (by omega)
    · intro a ha
      wram_simp [Data.write_mem,
        Function.update_of_ne (by omega : a ≠ 2 + 2 * n + n * n + i)]
      exact hpPres a ha
  have h0 : Inv 0 u0 := ⟨hReg, huK, huM, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨u, eu, hu, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.1.hrN)
      (fun p hp hlt => hstep (p.regs rI) hlt p hp rfl) (by omega) (huI ▸ h0)
  exact ⟨u, eu.mono (by rw [huI]; simp only [Nat.sub_zero]; exact le_rfl),
    hu.1, hu.2.1, hu.2.2.1, fun v => hu.2.2.2.1 v v.isLt, hu.2.2.2.2⟩

private theorem exec_testThree {r w n B W k m : ℕ}
    (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n) (hReg : FixedRegs n B u) (huK : u.regs rK = k) (huM : u.regs rM = 2 * m)
    (hwt_le : ∀ v, wt' v ≤ 2 * W)
    (hm_min : IsMinTriangleWeight G (truncWeight wt' (k + 1)) m)
    (h2m_le : 2 * m ≤ 6 * W)
    (hfit_mem : Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (6 * W + 6))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmTWt : ∀ v : Fin n, u.mem (2 + 2 * n + n * n + v.val) = truncWeight wt' k v) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (testThree mm) u y (3 * (854 * mm.time n + 6) + 12) ∧
      FixedRegs n B y ∧ y.regs rK = k ∧
      IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) ∧
      ∀ a < 2 + 3 * n + n * n, y.mem a = u.mem a := by
  classical
  have htr_le : ∀ v, truncWeight wt' k v ≤ 2 * W := fun v => (Nat.div_le_self _ _).trans (hwt_le v)
  have hmin_eq := isMinTriangleWeight_of_three_tests G wt' k m hm_min
  dsimp only at hmin_eq
  -- Test 1: target = 2 * m
  have hs0 : ∃ p0, ExecWithin w (.op (.copy rVal rM) : Code .standard (totalRegs r)) u p0 1 ∧
      FixedRegs n B p0 ∧ p0.regs rK = k ∧ p0.regs rM = 2 * m ∧ p0.regs rVal = 2 * m ∧
      p0.mem = u.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [huM]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hReg, by wram_simp [huK],
      by wram_simp [huM], by wram_simp, rfl⟩
  obtain ⟨p0, ep0, hp0Reg, hp0K, hp0M, hp0Val, hp0Mem⟩ := hs0
  obtain ⟨q0, eq0, hq0Frame, hq0FL, hq0Iff, hq0Mem⟩ :=
    exec_callUNWT mm hMM p0 G (truncWeight wt' k) hn hp0Reg hp0Val htr_le hfit_mem
      (hfit_wt.of_le (by omega)) hw_mm
      (fun a b => by rw [hp0Mem]; exact hmAdj a b)
      (fun v => by rw [hp0Mem]; exact hmTWt v)
  have hq0Reg : FixedRegs n B q0 := hp0Reg.of_agree fun j hj =>
    hq0Frame j (by unfold callerRegs; omega) (by intro h; subst h; simp at hj)
  have hq0K : q0.regs rK = k := by
    rw [hq0Frame rK (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp0K]
  have hq0M : q0.regs rM = 2 * m := by
    rw [hq0Frame rM (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp0M]
  have hq0Mem' : ∀ a < 2 + 3 * n + n * n, q0.mem a = u.mem a := fun a ha => by
    rw [hq0Mem a ha, hp0Mem]
  by_cases h0 : HasTargetTriangle G (truncWeight wt' k) (2 * m)
  · have hflag1 : q0.regs rFlag = 1 := hq0Iff.mpr h0
    have hcond0 : ¬(Cond.eq rFlag rZero).Holds q0 := by simp [Cond.holds_eq, hflag1, hq0Reg.hr0]
    have hnoop : ∃ y, ExecWithin w
        (.op (.copy rAddr rAddr) : Code .standard (totalRegs r)) q0 y 1 ∧
        FixedRegs n B y ∧ y.regs rK = k ∧ y.regs rM = 2 * m ∧ y.mem = q0.mem := by
      refine WP.exists_execWithin ?_
      wram_exec []
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq0Reg, by wram_simp [hq0K],
        by wram_simp [hq0M], rfl⟩
    obtain ⟨y, ey, hyReg, hyK, hyM, hyMem⟩ := hnoop
    have hmin0 : IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) := by
      rw [hyM]; simpa only [h0, ↓reduceIte] using hmin_eq
    unfold testThree
    exact ⟨y, (ep0.seq (eq0.seq (ExecWithin.branch_neg hcond0 ey))).mono (by omega),
      hyReg, hyK, hmin0, fun a ha => by rw [hyMem, hq0Mem' a ha]⟩
  · have hflag0 : q0.regs rFlag = 0 := by
      have hne : q0.regs rFlag ≠ 1 := fun h => h0 (hq0Iff.mp h)
      omega
    have hcond0 : (Cond.eq rFlag rZero).Holds q0 := by simp [Cond.holds_eq, hflag0, hq0Reg.hr0]
    -- Test 2: target = 2 * m + 1
    have hs1 : ∃ p1, ExecWithin w (ram[ rVal ← rM + rOne ] : Code .standard (totalRegs r)) q0 p1 1 ∧
        FixedRegs n B p1 ∧ p1.regs rK = k ∧ p1.regs rM = 2 * m ∧ p1.regs rVal = 2 * m + 1 ∧
        p1.mem = q0.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hq0M, hq0Reg.hr1, hfit_wt.of_le (by omega : 2 * m + 1 ≤ _)]
      exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq0Reg, by wram_simp [hq0K],
        by wram_simp [hq0M], by wram_simp, rfl⟩
    obtain ⟨p1, ep1, hp1Reg, hp1K, hp1M, hp1Val, hp1Mem⟩ := hs1
    obtain ⟨q1, eq1, hq1Frame, hq1FL, hq1Iff, hq1Mem⟩ :=
      exec_callUNWT mm hMM p1 G (truncWeight wt' k) hn hp1Reg hp1Val htr_le hfit_mem
        (hfit_wt.of_le (by omega)) hw_mm
        (fun a b => by
          have h1 : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [hp1Mem, hq0Mem' _ (by have := b.isLt; omega)]; exact hmAdj a b)
        (fun v => by rw [hp1Mem, hq0Mem' _ (by have := v.isLt; omega)]; exact hmTWt v)
    have hq1Reg : FixedRegs n B q1 := hp1Reg.of_agree fun j hj =>
      hq1Frame j (by unfold callerRegs; omega) (by intro h; subst h; simp at hj)
    have hq1K : q1.regs rK = k := by
      rw [hq1Frame rK (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp1K]
    have hq1M : q1.regs rM = 2 * m := by
      rw [hq1Frame rM (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp1M]
    have hq1Mem' : ∀ a < 2 + 3 * n + n * n, q1.mem a = u.mem a := fun a ha => by
      rw [hq1Mem a ha, hp1Mem, hq0Mem' a ha]
    by_cases h1 : HasTargetTriangle G (truncWeight wt' k) (2 * m + 1)
    · have hfl1 : q1.regs rFlag = 1 := hq1Iff.mpr h1
      have hcond1 : ¬(Cond.eq rFlag rZero).Holds q1 := by simp [Cond.holds_eq, hfl1, hq1Reg.hr0]
      have hset1 : ∃ y, ExecWithin w (ram[ rM ← rM + rOne ] : Code .standard (totalRegs r)) q1 y 1 ∧
          FixedRegs n B y ∧ y.regs rK = k ∧ y.regs rM = 2 * m + 1 ∧ y.mem = q1.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hq1M, hq1Reg.hr1, hfit_wt.of_le (by omega : 2 * m + 1 ≤ _)]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq1Reg, by wram_simp [hq1K],
          by wram_simp, rfl⟩
      obtain ⟨y, ey, hyReg, hyK, hyM, hyMem⟩ := hset1
      have hmin1 : IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) := by
        rw [hyM]; simpa only [h0, h1, ↓reduceIte] using hmin_eq
      unfold testThree
      exact ⟨y, (ep0.seq (eq0.seq (ExecWithin.branch_pos hcond0
        (ep1.seq (eq1.seq (ExecWithin.branch_neg hcond1 ey)))))).mono (by omega),
        hyReg, hyK, hmin1, fun a ha => by rw [hyMem, hq1Mem' a ha]⟩
    · have hfl0 : q1.regs rFlag = 0 := by
        have hne : q1.regs rFlag ≠ 1 := fun h => h1 (hq1Iff.mp h)
        omega
      have hcond1 : (Cond.eq rFlag rZero).Holds q1 := by simp [Cond.holds_eq, hfl0, hq1Reg.hr0]
      -- Test 3: target = 2 * m + 2
      have hs2 : ∃ p2,
          ExecWithin w (ram[ rVal ← rM + rTwo ] : Code .standard (totalRegs r)) q1 p2 1 ∧
          FixedRegs n B p2 ∧ p2.regs rK = k ∧ p2.regs rM = 2 * m ∧ p2.regs rVal = 2 * m + 2 ∧
          p2.mem = q1.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hq1M, hq1Reg.hr2, hfit_wt.of_le (by omega : 2 * m + 2 ≤ _)]
        exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq1Reg, by wram_simp [hq1K],
          by wram_simp [hq1M], by wram_simp, rfl⟩
      obtain ⟨p2, ep2, hp2Reg, hp2K, hp2M, hp2Val, hp2Mem⟩ := hs2
      obtain ⟨q2, eq2, hq2Frame, hq2FL, hq2Iff, hq2Mem⟩ :=
        exec_callUNWT mm hMM p2 G (truncWeight wt' k) hn hp2Reg hp2Val htr_le hfit_mem
          (hfit_wt.of_le (by omega)) hw_mm
          (fun a b => by
            have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1'
            rw [hp2Mem, hq1Mem' _ (by have := b.isLt; omega)]; exact hmAdj a b)
          (fun v => by rw [hp2Mem, hq1Mem' _ (by have := v.isLt; omega)]; exact hmTWt v)
      have hq2Reg : FixedRegs n B q2 := hp2Reg.of_agree fun j hj =>
        hq2Frame j (by unfold callerRegs; omega) (by intro h; subst h; simp at hj)
      have hq2K : q2.regs rK = k := by
        rw [hq2Frame rK (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp2K]
      have hq2M : q2.regs rM = 2 * m := by
        rw [hq2Frame rM (by simp [callerRegs]) (by simp [Fin.ext_iff]), hp2M]
      have hq2Mem' : ∀ a < 2 + 3 * n + n * n, q2.mem a = u.mem a := fun a ha => by
        rw [hq2Mem a ha, hp2Mem, hq1Mem' a ha]
      by_cases h2 : HasTargetTriangle G (truncWeight wt' k) (2 * m + 2)
      · have hfl2 : q2.regs rFlag = 1 := hq2Iff.mpr h2
        have hcond2 : ¬(Cond.eq rFlag rZero).Holds q2 := by simp [Cond.holds_eq, hfl2, hq2Reg.hr0]
        have hset2 : ∃ y,
            ExecWithin w (ram[ rM ← rM + rTwo ] : Code .standard (totalRegs r)) q2 y 1 ∧
            FixedRegs n B y ∧ y.regs rK = k ∧ y.regs rM = 2 * m + 2 ∧ y.mem = q2.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [hq2M, hq2Reg.hr2, hfit_wt.of_le (by omega : 2 * m + 2 ≤ _)]
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq2Reg, by wram_simp [hq2K],
            by wram_simp, rfl⟩
        obtain ⟨y, ey, hyReg, hyK, hyM, hyMem⟩ := hset2
        have hmin2 : IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) := by
          rw [hyM]; simpa only [h0, h1, h2, ↓reduceIte] using hmin_eq
        unfold testThree
        exact ⟨y, (ep0.seq (eq0.seq (ExecWithin.branch_pos hcond0
          (ep1.seq (eq1.seq (ExecWithin.branch_pos hcond1
            (ep2.seq (eq2.seq (ExecWithin.branch_neg hcond2 ey))))))))).mono (by omega),
          hyReg, hyK, hmin2, fun a ha => by rw [hyMem, hq2Mem' a ha]⟩
      · have hfl20 : q2.regs rFlag = 0 := by
          have hne : q2.regs rFlag ≠ 1 := fun h => h2 (hq2Iff.mp h)
          omega
        have hcond2 : (Cond.eq rFlag rZero).Holds q2 := by simp [Cond.holds_eq, hfl20, hq2Reg.hr0]
        have hset3 : ∃ y,
            ExecWithin w (ram[ rM ← rM + rTwo; rM ← rM + rOne ] : Code .standard (totalRegs r))
              q2 y 2 ∧
            FixedRegs n B y ∧ y.regs rK = k ∧ y.regs rM = 2 * m + 3 ∧ y.mem = q2.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [hq2M, hq2Reg.hr2, hq2Reg.hr1,
            hfit_wt.of_le (by omega : 2 * m + 2 ≤ _),
            hfit_wt.of_le (by omega : 2 * m + 2 + 1 ≤ _)]
          exact ⟨by simpa [FixedRegs.set_scratch_iff] using hq2Reg, by wram_simp [hq2K],
            by wram_simp, rfl⟩
        obtain ⟨y, ey, hyReg, hyK, hyM, hyMem⟩ := hset3
        have hmin3 : IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) := by
          rw [hyM]; simpa only [h0, h1, h2, ↓reduceIte] using hmin_eq
        unfold testThree
        exact ⟨y, (ep0.seq (eq0.seq (ExecWithin.branch_pos hcond0
          (ep1.seq (eq1.seq (ExecWithin.branch_pos hcond1
            (ep2.seq (eq2.seq (ExecWithin.branch_pos hcond2 ey))))))))).mono (by omega),
          hyReg, hyK, hmin3, fun a ha => by rw [hyMem, hq2Mem' a ha]⟩

private theorem exec_scaleBody {r w n B W k m : ℕ}
    (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (u : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n) (hReg : FixedRegs n B u) (huK : u.regs rK = k + 1) (huM : u.regs rM = m)
    (hwt_le : ∀ v, wt' v ≤ 2 * W)
    (hm_min : IsMinTriangleWeight G (truncWeight wt' (k + 1)) m)
    (hfitK : Fits w (k + 1))
    (hfit_mem : Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (6 * W + 6))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (hmAdj : ∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (hmBWt : ∀ v : Fin n, u.mem (2 + n + n * n + v.val) = wt' v) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (scaleBody mm) u y (2610 * mm.time n) ∧
      FixedRegs n B y ∧ y.regs rK = k ∧
      IsMinTriangleWeight G (truncWeight wt' k) (y.regs rM) ∧
      ∀ a < 2 + 2 * n + n * n, y.mem a = u.mem a := by
  have h2m_le : 2 * m ≤ 6 * W := by
    obtain ⟨⟨x, y, z, _, _, _, hsum⟩, _⟩ := hm_min
    have hx := (truncWeight_succ_bounds wt' k x).1
    have hy := (truncWeight_succ_bounds wt' k y).1
    have hz := (truncWeight_succ_bounds wt' k z).1
    have hx' : truncWeight wt' k x ≤ 2 * W := (Nat.div_le_self _ _).trans (hwt_le x)
    have hy' : truncWeight wt' k y ≤ 2 * W := (Nat.div_le_self _ _).trans (hwt_le y)
    have hz' : truncWeight wt' k z ≤ 2 * W := (Nat.div_le_self _ _).trans (hwt_le z)
    omega
  have hprep : ∃ u0, ExecWithin w scalePre u u0 2 ∧
      FixedRegs n B u0 ∧ u0.regs rK = k ∧ u0.regs rM = m ∧ u0.regs rI = 0 ∧
      u0.mem = u.mem := by
    refine WP.exists_execWithin ?_
    unfold scalePre
    wram_exec [huK, hReg.hr1, hfitK.of_le (by omega : k ≤ k + 1)]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hReg, by wram_simp,
      by wram_simp [huM], by wram_simp, rfl⟩
  obtain ⟨u0, eu0, h0Reg, h0K, h0M, h0I, h0Mem⟩ := hprep
  obtain ⟨u1, eu1, h1Reg, h1K, h1M, h1TWt, h1Pres⟩ :=
    exec_fillTrunc u0 wt' h0Reg h0K rfl h0I (hfit_mem.of_le (by omega))
      (fun v => hfit_wt.of_le (by have := hwt_le v; omega))
      (fun v => by rw [h0Mem]; exact hmBWt v)
  have hdbl : ∃ u2, ExecWithin w (ram[ rM ← rM + rM ] : Code .standard (totalRegs r)) u1 u2 1 ∧
      FixedRegs n B u2 ∧ u2.regs rK = k ∧ u2.regs rM = 2 * m ∧ u2.mem = u1.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h1M, h0M, hfit_wt.of_le (by omega : m + m ≤ _)]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using h1Reg, by wram_simp [h1K],
      by wram_simp; omega, rfl⟩
  obtain ⟨u2, eu2, h2Reg, h2K, h2M, h2Mem⟩ := hdbl
  obtain ⟨y, ey, hyReg, hyK, hyMin, hyMem⟩ :=
    exec_testThree mm hMM u2 G wt' hn h2Reg h2K h2M hwt_le hm_min h2m_le hfit_mem hfit_wt hw_mm
      (fun a b => by
        have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1'
        rw [h2Mem, h1Pres _ (by have := b.isLt; omega), h0Mem]; exact hmAdj a b)
      (fun v => by rw [h2Mem]; exact h1TWt v)
  have hsq : n * n ≤ mm.time n := by simpa only [sq] using mm.sq_le_time hMM hn
  have h1le : 1 ≤ mm.time n := mm.one_le_time hn
  have hn_le : n ≤ mm.time n := (Nat.le_mul_self n).trans hsq
  have htime : 2 + ((n * 8 + 2) + (1 + (3 * (854 * mm.time n + 6) + 12))) ≤
      2610 * mm.time n := by omega
  unfold scaleBody
  refine ⟨y, (eu0.seq (eu1.seq (eu2.seq ey))).mono htime, hyReg, hyK, hyMin, fun a ha => ?_⟩
  rw [hyMem a (by omega), h2Mem, h1Pres a ha, h0Mem]

private theorem exec_scaleLoop {r w n B W : ℕ}
    (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (hn : 1 ≤ n) (hwt_le : ∀ v, wt' v ≤ 2 * W)
    (hfit_mem : Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_wt : Fits w (6 * W + 6))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w) :
    ∀ (k m : ℕ) (u : Data (totalRegs r)),
      FixedRegs n B u → u.regs rK = k → u.regs rM = m → Fits w k →
      IsMinTriangleWeight G (truncWeight wt' k) m →
      (∀ a b : Fin n, u.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0) →
      (∀ v : Fin n, u.mem (2 + n + n * n + v.val) = wt' v) →
      ∃ y : Data (totalRegs r),
        ExecWithin w (.loop (.lt rZero rK) (scaleBody mm)) u y
          (k * (2610 * mm.time n + 2) + 2) ∧
        FixedRegs n B y ∧ y.regs rK = 0 ∧
        IsMinTriangleWeight G wt' (y.regs rM) := by
  intro k
  induction k with
  | zero =>
    intro m u hReg huK huM _ hmMin _ _
    have hcond : ¬(Cond.lt rZero rK).Holds u := by simp [Cond.holds_lt, hReg.hr0, huK]
    refine ⟨u, (ExecWithin.loop_exit hcond).mono (by omega), hReg, huK, ?_⟩
    rw [huM]
    simpa only [truncWeight_zero] using hmMin
  | succ k' ih =>
    intro m u hReg huK huM hfitK hmMin hmAdj hmBWt
    have hcond : (Cond.lt rZero rK).Holds u := by simp [Cond.holds_lt, hReg.hr0, huK]
    obtain ⟨u1, eu1, h1Reg, h1K, h1Min, h1Mem⟩ :=
      exec_scaleBody mm hMM u G wt' hn hReg huK huM hwt_le hmMin hfitK hfit_mem hfit_wt hw_mm
        hmAdj hmBWt
    obtain ⟨y, ey, hyReg, hyK, hyMin⟩ :=
      ih (u1.regs rM) u1 h1Reg h1K rfl (hfitK.of_le (by omega)) h1Min
        (fun a b => by
          have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1'
          rw [h1Mem _ (by have := b.isLt; omega)]; exact hmAdj a b)
        (fun v => by rw [h1Mem _ (by have := v.isLt; omega)]; exact hmBWt v)
    have htime : 2610 * mm.time n + (k' * (2610 * mm.time n + 2) + 2) + 2 ≤
        (k' + 1) * (2610 * mm.time n + 2) + 2 := by
      have h1 : (k' + 1) * (2610 * mm.time n + 2) =
          k' * (2610 * mm.time n + 2) + (2610 * mm.time n + 2) := by ring
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond eu1 ey).mono htime, hyReg, hyK, hyMin⟩

private theorem exec_encodeOut {r w n B m : ℕ} (u : Data (totalRegs r))
    (hReg : FixedRegs n B u) (huM : u.regs rM = m) (hm_le : m ≤ 6 * B)
    (hfit : Fits w (6 * B + 2)) :
    ∃ y : Data (totalRegs r),
      ExecWithin w encodeOut u y 5 ∧
      y.regs rOut = Signed.encode ((m : ℤ) - 3 * B) + 1 := by
  by_cases hlt : m < 3 * B
  · have hcond : (Cond.lt rM rThreeB).Holds u := by simp [Cond.holds_lt, huM, hReg.hr3B, hlt]
    have henc : 2 * (3 * B - m) + 2 = Signed.encode ((m : ℤ) - 3 * B) + 1 := by
      unfold Signed.encode
      have hneg : (m : ℤ) - 3 * B < 0 := by omega
      have habs : ((m : ℤ) - 3 * B).natAbs = 3 * B - m := by omega
      simp [hneg, habs]
    have hbr : ∃ y, ExecWithin w
        (ram[ rVal ← rThreeB - rM; rOut ← rVal + rVal; rOut ← rOut + rTwo ] :
          Code .standard (totalRegs r)) u y 3 ∧
        y.regs rOut = Signed.encode ((m : ℤ) - 3 * B) + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [huM, hReg.hr3B, hReg.hr2,
        hfit.of_le (by omega : 3 * B - m ≤ _),
        hfit.of_le (by omega : (3 * B - m) + (3 * B - m) ≤ _),
        hfit.of_le (by omega : (3 * B - m) + (3 * B - m) + 2 ≤ _)]
      wram_simp; omega
    obtain ⟨y, ey, hyOut⟩ := hbr
    unfold encodeOut
    exact ⟨y, (ExecWithin.branch_pos hcond ey).mono (by omega), hyOut⟩
  · have hcond : ¬(Cond.lt rM rThreeB).Holds u := by simp [Cond.holds_lt, huM, hReg.hr3B, hlt]
    have henc : 2 * (m - 3 * B) + 1 = Signed.encode ((m : ℤ) - 3 * B) + 1 := by
      unfold Signed.encode
      have hnn : ¬((m : ℤ) - 3 * B < 0) := by omega
      have habs : ((m : ℤ) - 3 * B).natAbs = m - 3 * B := by omega
      simp [hnn, habs]
    have hbr : ∃ y, ExecWithin w
        (ram[ rVal ← rM - rThreeB; rOut ← rVal + rVal; rOut ← rOut + rOne ] :
          Code .standard (totalRegs r)) u y 3 ∧
        y.regs rOut = Signed.encode ((m : ℤ) - 3 * B) + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [huM, hReg.hr3B, hReg.hr1,
        hfit.of_le (by omega : m - 3 * B ≤ _),
        hfit.of_le (by omega : (m - 3 * B) + (m - 3 * B) ≤ _),
        hfit.of_le (by omega : (m - 3 * B) + (m - 3 * B) + 1 ≤ _)]
      wram_simp; omega
    obtain ⟨y, ey, hyOut⟩ := hbr
    unfold encodeOut
    exact ⟨y, (ExecWithin.branch_neg hcond ey).mono (by omega), hyOut⟩

private theorem exec_preBranch {r w n W : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w) :
    ∃ (x6 : Data (totalRegs r)) (B : ℕ),
      ExecWithin w (preBranch mm) (Data.init (encodeNWT n G wt)) x6 (920 * mm.time n) ∧
      FixedRegs n B x6 ∧ B ≤ W ∧ (∀ v, |wt v| ≤ B) ∧
      x6.regs rFlag ≤ 1 ∧ (x6.regs rFlag = 1 ↔ HasTriangle G) ∧
      Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ∧
      Fits w (6 * W + 6) ∧
      mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w ∧
      (∀ a b : Fin n, x6.mem (2 + n + a.val * n + b.val) =
        let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0) ∧
      (∀ v : Fin n, x6.mem (2 + n + n * n + v.val) = shiftedWeight wt B v) := by
  classical
  obtain ⟨hfit_mem, hfit_6W, hw_mm⟩ := width_fits_min mm hw
  have hfit_parse : Fits w (2 + 3 * n + n * n) := hfit_mem.of_le (by omega)
  have hfit_sw_mem : Fits w (2 + n + n * n + n + 1) := hfit_mem.of_le (by omega)
  have hfit_sw_wt : Fits w (2 * W + 1) := hfit_6W.of_le (by omega)
  have hfit_unwt_wt : Fits w (6 * W + 1) := hfit_6W.of_le (by omega)
  have hsw_disj : 2 + n ≤ 2 + n + n * n := Nat.le_add_right _ _
  have hinit := init_encodeNWT (r := totalRegs r) n G wt
  obtain ⟨_, _, hmemW, hmemAdj⟩ := hinit
  obtain ⟨x1, ex1, h10, h11, h12, h1N, _, h1Adj, h1BWt, h1TWt, h1Work,
      h1SWN, h1SWEnc, h1SWWt, h1Mem⟩ := exec_parseAndPrepSW (r := r) G wt hfit_parse
  obtain ⟨ySW, B, eySW, _, _, _, hSWB, hBW, hBall, hSWMem, hSWMod⟩ :=
    ShiftWeights.exec (x1.comap swBank) wt hW hsw_disj hfit_sw_mem hfit_sw_wt
      h1SWN h1SWEnc h1SWWt (fun v => by change x1.mem _ = _; rw [h1Mem]; exact hmemW v)
  have hfit_3B : Fits w (3 * B) := hfit_6W.of_le (by linarith)
  obtain ⟨x2, ex2, hx2_comap, hx2_frame⟩ :=
    ExecWithin.rename_post (Q := fun b => b = ySW) swBank_injective ⟨ySW, eySW, rfl⟩
  have h2Mem_eq : x2.mem = ySW.mem := congrArg Data.mem hx2_comap
  have h2Pres : ∀ a < 2 + n + n * n, x2.mem a = (Data.init (encodeNWT n G wt) :
      Data (totalRegs r)).mem a := fun a ha => by
    rw [h2Mem_eq, Modifies.block_iff.mp hSWMod a (Or.inl ha)]
    change x1.mem a = _; exact congrFun h1Mem a
  have h2SWB : x2.regs (swBank ShiftWeights.rB) = B := by
    have := congrArg (fun b => b.regs ShiftWeights.rB) hx2_comap; simpa [hSWB] using this
  have h2C : ∀ k : Fin (totalRegs r), k.val < callerRegs → x2.regs k = x1.regs k :=
    fun k hk => hx2_frame k (caller_ne_swBank k hk)
  obtain ⟨x3, ex3, h3Reg, h3I, h3Mem⟩ :=
    exec_afterSW x2
      (by rw [h2C _ (by simp [callerRegs]), h1N])
      (by rw [h2C _ (by simp [callerRegs]), h1Adj])
      (by rw [h2C _ (by simp [callerRegs]), h1BWt])
      (by rw [h2C _ (by simp [callerRegs]), h1TWt])
      (by rw [h2C _ (by simp [callerRegs]), h1Work])
      (by rw [h2C _ (by simp [callerRegs]), h10])
      (by rw [h2C _ (by simp [callerRegs]), h11])
      (by rw [h2C _ (by simp [callerRegs]), h12])
      h2SWB hfit_3B
  obtain ⟨x4, ex4, h4Reg, h4Zero, h4Pres⟩ := exec_zeroTrunc x3 h3Reg h3I hfit_parse
  have h4Adj : ∀ a b : Fin n, x4.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0 := by
    intro a b
    have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have hlt1 : 2 + n + a.val * n + b.val < 2 + n + n * n := by have := b.isLt; linarith
    have hlt2 : 2 + n + a.val * n + b.val < 2 + 2 * n + n * n := by linarith
    rw [h4Pres _ hlt2, h3Mem, h2Pres _ hlt1]
    exact hmemAdj a b
  have h4BWt : ∀ v : Fin n, x4.mem (2 + n + n * n + v.val) = shiftedWeight wt B v := fun v => by
    have hlt : 2 + n + n * n + v.val < 2 + 2 * n + n * n := by have := v.isLt; linarith
    rw [h4Pres _ hlt, h3Mem, h2Mem_eq]
    simpa only [shiftedWeight_eq_toNat] using hSWMem v
  have hset0 : ∃ x5, ExecWithin w (ram[ rVal ← #0 ] : Code .standard (totalRegs r))
      x4 x5 1 ∧ FixedRegs n B x5 ∧ x5.regs rVal = 0 ∧ x5.mem = x4.mem := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using h4Reg, by wram_simp, rfl⟩
  obtain ⟨x5, ex5, h5Reg, h5Val, h5Mem⟩ := hset0
  obtain ⟨x6, ex6, h6Frame, h6FL, h6Iff, h6Mem⟩ :=
    exec_callUNWT (W := W) mm hMM x5 G (fun _ => 0) hn h5Reg h5Val (fun _ => Nat.zero_le _)
      hfit_mem hfit_unwt_wt hw_mm
      (fun a b => by rw [h5Mem]; exact h4Adj a b)
      (fun v => by rw [h5Mem]; exact h4Zero v)
  have h6Reg : FixedRegs n B x6 := h5Reg.of_agree fun j hj =>
    h6Frame j (by unfold callerRegs; omega) (by intro h; subst h; simp at hj)
  have hsq : n * n ≤ mm.time n := by simpa only [sq] using mm.sq_le_time hMM hn
  have h1le : 1 ≤ mm.time n := mm.one_le_time hn
  have hn_le : n ≤ mm.time n := (Nat.le_mul_self n).trans hsq
  have htime : 13 + (21 * n + 10 + (4 + (n * 5 + 2 + (1 + (854 * mm.time n + 6))))) ≤
      920 * mm.time n := by linarith
  refine ⟨x6, B,
    by unfold preBranch; exact (ex1.seq (ex2.seq (ex3.seq (ex4.seq (ex5.seq ex6))))).mono htime,
    h6Reg, hBW, hBall, h6FL, h6Iff.trans (hasZeroTriangle_zero_weight_iff G),
    hfit_mem, hfit_6W, hw_mm, ?_, ?_⟩
  · intro a b
    have h1' : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n a.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1'
    have hlt : 2 + n + a.val * n + b.val < 2 + 3 * n + n * n := by have := b.isLt; linarith
    rw [h6Mem _ hlt, h5Mem]; exact h4Adj a b
  · intro v
    have hlt : 2 + n + n * n + v.val < 2 + 3 * n + n * n := by have := v.isLt; linarith
    rw [h6Mem _ hlt, h5Mem]; exact h4BWt v

private theorem exec_triBranch {r w n B W : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (x6 : Data (totalRegs r)) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hn : 1 ≤ n) (h6Reg : FixedRegs n B x6) (hBW : B ≤ W) (hBall : ∀ v, |wt v| ≤ B)
    (hTri : HasTriangle G)
    (hfit_mem : Fits w (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2))
    (hfit_6W : Fits w (6 * W + 6))
    (hw_mm : mm.widthCoeff * Nat.clog 2 (2 + 3 * n + n * n + 7 * n + 3 * (n * n) + n + 2) ≤ w)
    (h6Adj : ∀ a b : Fin n, x6.mem (2 + n + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0)
    (h6BWt : ∀ v : Fin n, x6.mem (2 + n + n * n + v.val) = shiftedWeight wt B v) :
    ∃ y : Data (totalRegs r),
      ExecWithin w (triBranch mm) x6 y (2620 * mm.time n * (Nat.log 2 (2 * W) + 1) + 20) ∧
      ∃ z : ℤ, decodeMinNWT (y.regs rOut) = some z ∧ IsMinTriangleWeight G wt z := by
  have hkInit : ∃ u0, ExecWithin w computeKInit x6 u0 2 ∧
      FixedRegs n B u0 ∧ u0.regs rK = 0 ∧ u0.regs rVal = 2 * B ∧ u0.mem = x6.mem := by
    refine WP.exists_execWithin ?_
    unfold computeKInit
    wram_exec [h6Reg.hrB, hfit_6W.of_le (by linarith : B + B ≤ _)]
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using h6Reg, by wram_simp,
      by wram_simp; omega, rfl⟩
  obtain ⟨u0, eu0, hu0Reg, hu0K, hu0V, hu0Mem⟩ := hkInit
  let K : ℕ := if 2 * B = 0 then 0 else Nat.log 2 (2 * B) + 1
  have hK_le : K ≤ Nat.log 2 (2 * W) + 1 := by
    dsimp only [K]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.add_le_add_right (Nat.log_mono_right (by linarith)) 1
  have hlog_le_self : ∀ m : ℕ, Nat.log 2 m ≤ m := fun m => by
    by_cases hm : m = 0
    · subst hm; simp
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := Nat.log 2 m))
        (Nat.pow_log_le_self 2 hm))
  have hK_fits : Fits w K := hfit_6W.of_le (by have := hlog_le_self (2 * W); linarith)
  obtain ⟨u1, eu1, hu1K, _, hu1Frame, hu1Mem⟩ :=
    exec_computeK_aux (2 * B) 0 u0 hu0Reg.hr0 hu0Reg.hr1 hu0V hu0K
      (hfit_6W.of_le (by linarith)) (by simpa only [Nat.zero_add] using hK_fits)
  have hu1K' : u1.regs rK = K := by simpa only [Nat.zero_add] using hu1K
  have hu1Reg : FixedRegs n B u1 := hu0Reg.of_agree fun j hj =>
    hu1Frame j (by intro h; subst h; simp at hj) (by intro h; subst h; simp at hj)
  have hsetM : ∃ u2, ExecWithin w (ram[ rM ← #0 ] : Code .standard (totalRegs r))
      u1 u2 1 ∧ FixedRegs n B u2 ∧ u2.regs rK = K ∧ u2.regs rM = 0 ∧ u2.mem = u1.mem := by
    refine WP.exists_execWithin ?_
    wram_exec []
    exact ⟨by simpa [FixedRegs.set_scratch_iff] using hu1Reg, by wram_simp [hu1K'],
      by wram_simp, rfl⟩
  obtain ⟨u2, eu2, hu2Reg, hu2K, hu2M, hu2Mem⟩ := hsetM
  have h2B_lt : 2 * B < 2 ^ K := by
    dsimp only [K]
    split_ifs with h0
    · linarith [pow_zero 2]
    · exact Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * B)
  have htop_min : IsMinTriangleWeight G (truncWeight (shiftedWeight wt B) K) 0 := by
    have hzero : truncWeight (shiftedWeight wt B) K = fun _ => 0 :=
      truncWeight_eq_zero_of_lt_pow fun v => (shiftedWeight_le hBall v).trans_lt h2B_lt
    rw [hzero]
    exact ⟨(hasZeroTriangle_zero_weight_iff G).mpr hTri, fun _ _ _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨u3, eu3, hu3Reg, _, hu3Min⟩ :=
    exec_scaleLoop mm hMM G (shiftedWeight wt B) hn
      (fun v => (shiftedWeight_le hBall v).trans (Nat.mul_le_mul_left 2 hBW))
      hfit_mem hfit_6W hw_mm K 0 u2 hu2Reg hu2K hu2M hK_fits htop_min
      (fun a b => by rw [hu2Mem, hu1Mem, hu0Mem]; exact h6Adj a b)
      (fun v => by rw [hu2Mem, hu1Mem, hu0Mem]; exact h6BWt v)
  have hm_le : u3.regs rM ≤ 6 * B := by
    obtain ⟨⟨a, b, c, _, _, _, hsum⟩, _⟩ := hu3Min
    have ha := shiftedWeight_le hBall a
    have hb := shiftedWeight_le hBall b
    have hc := shiftedWeight_le hBall c
    linarith
  obtain ⟨y, ey, hyOut⟩ :=
    exec_encodeOut u3 hu3Reg rfl hm_le (hfit_6W.of_le (by linarith))
  have h1le : 1 ≤ mm.time n := mm.one_le_time hn
  have hK_mul : K * (2610 * mm.time n + 6) ≤
      (Nat.log 2 (2 * W) + 1) * (2620 * mm.time n) :=
    Nat.mul_le_mul hK_le (by linarith)
  have htime : 2 + (K * 4 + 2 + (1 + (K * (2610 * mm.time n + 2) + 2 + 5))) ≤
      2620 * mm.time n * (Nat.log 2 (2 * W) + 1) + 20 := by
    have h1 : K * 4 + K * (2610 * mm.time n + 2) = K * (2610 * mm.time n + 6) := by ring
    have h2 : (Nat.log 2 (2 * W) + 1) * (2620 * mm.time n) =
        2620 * mm.time n * (Nat.log 2 (2 * W) + 1) := by ring
    linarith
  refine ⟨y, by unfold triBranch; exact (eu0.seq (eu1.seq (eu2.seq (eu3.seq ey)))).mono htime,
    (u3.regs rM : ℤ) - 3 * B, ?_, (isMinTriangleWeight_shifted_iff G wt B hBall _).mp hu3Min⟩
  rw [hyOut, decodeMinNWT_encode_succ]

end MinNWT

/-- **Word-RAM Corollary (`Min-NWT`, `main.tex:350-353`, [VW2013, Theorem 3.3])**:
Given any square Boolean matrix-multiplication Word-RAM subroutine `mm : SquareMMCallee r`
satisfying Assumption 2 (`IsMMMonotone mm.time`), the compiled deterministic Word-RAM program
`MinNWT.program mm` solves **Minimum Node-Weighted Triangle** on every `n`-vertex graph (`1 ≤ n`)
with integer vertex weights `|wt v| ≤ W` at logarithmic word width
`w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 12 n + 6 W + 12)⌉` in at most
`3000 * mm.time n * (Nat.log 2 (2 * W) + 2)` charged Word-RAM instructions (`O(MM(n) · log W)`),
halting with an output word `v` such that:
- if `G` has no triangle, `decodeMinNWT v = none`;
- if `G` has a triangle, `∃ z : ℤ, decodeMinNWT v = some z ∧ IsMinTriangleWeight G wt z`. -/
theorem corollary_minNWT_wordRAM {r : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    {n W w : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (wt : Fin n → ℤ)
    (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 12 * n + 6 * W + 12) ≤ w) :
    ∃ (v t : ℕ), t ≤ 3000 * mm.time n * (Nat.log 2 (2 * W) + 2) ∧
      Executes w (MinNWT.program mm) (State.init (encodeNWT n G wt)) v t ∧
      (¬HasTriangle G → decodeMinNWT v = none) ∧
      (HasTriangle G → ∃ z : ℤ, decodeMinNWT v = some z ∧ IsMinTriangleWeight G wt z) := by
  classical
  obtain ⟨x6, B, exPre, h6Reg, hBW, hBall, h6FL, htri_iff, hfit_mem, hfit_6W, hw_mm,
    h6Adj, h6BWt⟩ := MinNWT.exec_preBranch mm hMM hn G wt hW hw
  have h1le : 1 ≤ mm.time n := mm.one_le_time hn
  by_cases hTri : HasTriangle G
  · have hfl1 : x6.regs MinNWT.rFlag = 1 := htri_iff.mpr hTri
    have hcond : ¬(Cond.eq MinNWT.rFlag MinNWT.rZero).Holds x6 := by
      simp [Cond.holds_eq, hfl1, h6Reg.hr0]
    obtain ⟨y, ey, hz⟩ := MinNWT.exec_triBranch mm hMM x6 G wt hn h6Reg hBW hBall hTri
      hfit_mem hfit_6W hw_mm h6Adj h6BWt
    have hbody : ExecWithin w (MinNWT.code mm) (Data.init (encodeNWT n G wt)) y
        (920 * mm.time n + (2620 * mm.time n * (Nat.log 2 (2 * W) + 1) + 20 + 2)) := by
      unfold MinNWT.code
      exact exPre.seq (ExecWithin.branch_neg hcond ey)
    obtain ⟨t, ht_le, hEx⟩ := hbody
    have hexec := hEx.executes MinNWT.rOut
    have htotal :
        920 * mm.time n + (2620 * mm.time n * (Nat.log 2 (2 * W) + 1) + 20 + 2) + 1 ≤
        3000 * mm.time n * (Nat.log 2 (2 * W) + 2) := by
      have hmul : 2620 * mm.time n * (Nat.log 2 (2 * W) + 1) ≤
          3000 * mm.time n * (Nat.log 2 (2 * W) + 1) :=
        Nat.mul_le_mul_right _ (by linarith)
      have h3 : 3000 * mm.time n * (Nat.log 2 (2 * W) + 2) =
          3000 * mm.time n * (Nat.log 2 (2 * W) + 1) + 3000 * mm.time n := by ring
      linarith
    unfold MinNWT.program
    exact ⟨y.regs MinNWT.rOut, t + 1, by linarith, hexec, fun h => absurd hTri h, fun _ => hz⟩
  · have hfl0 : x6.regs MinNWT.rFlag = 0 := by
      have hne : x6.regs MinNWT.rFlag ≠ 1 := fun h => hTri (htri_iff.mp h)
      omega
    have hcond : (Cond.eq MinNWT.rFlag MinNWT.rZero).Holds x6 := by
      simp [Cond.holds_eq, hfl0, h6Reg.hr0]
    have hout0 : ∃ y, ExecWithin w (ram[ MinNWT.rOut ← #0 ] : Code .standard (MinNWT.totalRegs r))
        x6 y 1 ∧ y.regs MinNWT.rOut = 0 := by
      refine WP.exists_execWithin ?_
      wram_exec []
      wram_simp
    obtain ⟨y, ey, hyOut⟩ := hout0
    have hbody : ExecWithin w (MinNWT.code mm) (Data.init (encodeNWT n G wt)) y
        (920 * mm.time n + (1 + 1)) := by
      unfold MinNWT.code
      exact exPre.seq (ExecWithin.branch_pos hcond ey)
    obtain ⟨t, ht_le, hEx⟩ := hbody
    have hexec := hEx.executes MinNWT.rOut
    have htotal : 920 * mm.time n + (1 + 1) + 1 ≤
        3000 * mm.time n * (Nat.log 2 (2 * W) + 2) := by
      have h1 : 3000 * mm.time n * 2 ≤ 3000 * mm.time n * (Nat.log 2 (2 * W) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    unfold MinNWT.program
    exact ⟨y.regs MinNWT.rOut, t + 1, by linarith, hexec, fun _ => by rw [hyOut]; rfl,
      fun h => absurd h hTri⟩

/-- **Concrete Non-Vacuity Witness for `corollary_minNWT_wordRAM`**:
Instantiates `MinNWT.program naiveSquareMMCallee` unconditionally on:
1. the complete graph `K₄` with weights `![10, -3, -2, 1]` (triangles have sums `5, 8, 9, -4`),
   proving execution halts with decoded minimum triangle weight `some (-4)`; and
2. the empty graph `⊥` on `Fin 3` with weights `![1, -2, 1]`, proving execution halts with
   decoded output `none`. -/
theorem corollary_minNWT_naive_witness :
    (∃ v t, t ≤ 3000 * naiveSquareMMCallee.time 4 * (Nat.log 2 20 + 2) ∧
      Executes 32 (MinNWT.program naiveSquareMMCallee)
        (State.init (encodeNWT 4 (⊤ : SimpleGraph (Fin 4)) ![10, -3, -2, 1])) v t ∧
      decodeMinNWT v = some (-4)) ∧
    (∃ v t, t ≤ 3000 * naiveSquareMMCallee.time 3 * (Nat.log 2 4 + 2) ∧
      Executes 32 (MinNWT.program naiveSquareMMCallee)
        (State.init (encodeNWT 3 (⊥ : SimpleGraph (Fin 3)) ![1, -2, 1])) v t ∧
      decodeMinNWT v = none) := by
  constructor
  · let wt : Fin 4 → ℤ := ![10, -3, -2, 1]
    have hW : ∀ v : Fin 4, |wt v| ≤ (10 : ℕ) := by decide
    have hw : max 2 naiveSquareMMCallee.widthCoeff *
        Nat.clog 2 (4 * (4 * 4) + 12 * 4 + 6 * 10 + 12) ≤ 32 := by
      rw [naiveSquareMMCallee_widthCoeff]; decide
    obtain ⟨v, t, ht, hexec, _, hsome⟩ :=
      corollary_minNWT_wordRAM naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
        (show 1 ≤ 4 by decide) (⊤ : SimpleGraph (Fin 4)) wt hW hw
    have htri : HasTriangle (⊤ : SimpleGraph (Fin 4)) :=
      ⟨1, 2, 3, by decide, by decide, by decide⟩
    obtain ⟨z, hdec, hzMin⟩ := hsome htri
    have hmin4 : IsMinTriangleWeight (⊤ : SimpleGraph (Fin 4)) wt (-4) := by
      refine ⟨⟨1, 2, 3, by decide, by decide, by decide, by decide⟩, ?_⟩
      intro a b c hab hbc hac
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [wt]
    have hzeq : z = -4 := isMinTriangleWeight_unique hzMin hmin4
    exact ⟨v, t, ht, hexec, hzeq ▸ hdec⟩
  · let wt : Fin 3 → ℤ := ![1, -2, 1]
    have hW : ∀ v : Fin 3, |wt v| ≤ (2 : ℕ) := by decide
    have hw : max 2 naiveSquareMMCallee.widthCoeff *
        Nat.clog 2 (4 * (3 * 3) + 12 * 3 + 6 * 2 + 12) ≤ 32 := by
      rw [naiveSquareMMCallee_widthCoeff]; decide
    obtain ⟨v, t, ht, hexec, hnone, _⟩ :=
      corollary_minNWT_wordRAM naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
        (show 1 ≤ 3 by decide) (⊥ : SimpleGraph (Fin 3)) wt hW hw
    have hnotri : ¬HasTriangle (⊥ : SimpleGraph (Fin 3)) := by
      rintro ⟨a, b, _, hab, _, _⟩; exact hab
    exact ⟨v, t, ht, hexec, hnone hnotri⟩

end Papers.arxiv_2605_08588
