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

public import Papers.arxiv_2606_25612.WordRAMWitnessCore
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Deterministic Halving Search on the Word RAM

This module compiles the deterministic halving search and `s`-step halving loop of the witness
algorithm on top of `WordRAMWitnessCore.lean` inside the shared `Fin (r + 64)` frame:

* `bestHalvingCode mm`: exhaustive deterministic maximizer computing `bestHalvingIdx`.

The dyadic bucket resolution loop `bucketRoundsCode mm` is compiled in `WordRAMWitnessBuckets.lean`.

## Main definitions

* `Papers.arxiv_2606_25612.bestHalvingCode`, `Papers.arxiv_2606_25612.bestHalvingTime`

## Main results

* `Papers.arxiv_2606_25612.bestHalvingCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Additional argument-copy helpers for halving and block operations -/

section HalvingPrep

/-- Copy `n, p, K, α, a, b, baseU, baseU2` into callee slots `18..25` for `halvingMaskCode`. -/
def prepHalvingMask (r : ℕ) (alReg aReg bReg : Fin 42) : Code .standard (r + 64) :=
  let c18 : Fin (r + 64) := ⟨18, by omega⟩; let c19 : Fin (r + 64) := ⟨19, by omega⟩
  let c20 : Fin (r + 64) := ⟨20, by omega⟩; let c21 : Fin (r + 64) := ⟨21, by omega⟩
  let c22 : Fin (r + 64) := ⟨22, by omega⟩; let c23 : Fin (r + 64) := ⟨23, by omega⟩
  let c24 : Fin (r + 64) := ⟨24, by omega⟩; let c25 : Fin (r + 64) := ⟨25, by omega⟩
  let rN := wReg r 1; let rP := wReg r 20; let rK := wReg r 19
  let rAl := wReg r alReg; let rA := wReg r aReg; let rB := wReg r bReg
  let rBU := wReg r 8; let rBU2 := wReg r 9
  ram[ c18 ← rN; c19 ← rP; c20 ← rK; c21 ← rAl; c22 ← rA; c23 ← rB; c24 ← rBU; c25 ← rBU2 ]

/-- Copy `sz, K, baseAct, baseC, baseC2, writeFlag` into callee slots `0..5` for `bandScanCode`. -/
def prepBandScan (r : ℕ) (writeReg : Fin 42) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let rSz := wReg r 7; let rK := wReg r 19; let rAct := wReg r 15
  let rBC := wReg r 12; let rBC2 := wReg r 13; let rWr := wReg r writeReg
  ram[ c0 ← rSz; c1 ← rK; c2 ← rAct; c3 ← rBC; c4 ← rBC2; c5 ← rWr ]

/-- Copy `src, dst, len` into callee slots `0..2` for `copyBlockCode`. -/
def prepCopyBlock (r : ℕ) (srcReg dstReg lenReg : Fin 42) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩
  let rS := wReg r srcReg; let rD := wReg r dstReg; let rL := wReg r lenReg
  ram[ c0 ← rS; c1 ← rD; c2 ← rL ]

/-- Copy `dst, len, val` into callee slots `0..2` for `fillBlockCode`. -/
def prepFillBlock (r : ℕ) (dstReg lenReg valReg : Fin 42) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩
  let rD := wReg r dstReg; let rL := wReg r lenReg; let rV := wReg r valReg
  ram[ c0 ← rD; c1 ← rL; c2 ← rV ]

/-- Copy `sz, n, lo, hi, baseW, baseC0, baseAct` into callee slots `0..6` for `initActiveCode`. -/
def prepInitActive (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let c6 : Fin (r + 64) := ⟨6, by omega⟩
  let rSz := wReg r 7; let rN := wReg r 1; let rLo := wReg r 25; let rHi := wReg r 26
  let rBW := wReg r 4; let rBC0 := wReg r 11; let rBAct := wReg r 15
  ram[ c0 ← rSz; c1 ← rN; c2 ← rLo; c3 ← rHi; c4 ← rBW; c5 ← rBC0; c6 ← rBAct ]

theorem isRandFree_prepHalvingMask (r : ℕ) (a b c : Fin 42) :
    (prepHalvingMask r a b c).IsRandFree := by simp [prepHalvingMask, Code.IsRandFree]

theorem not_readsWidth_prepHalvingMask (r : ℕ) (a b c : Fin 42) :
    ¬ (prepHalvingMask r a b c).ReadsWidth := by
  simp [prepHalvingMask, Code.ReadsWidth, Op.ReadsWidth]

theorem isRandFree_prepBandScan (r : ℕ) (w : Fin 42) :
    (prepBandScan r w).IsRandFree := by simp [prepBandScan, Code.IsRandFree]

theorem not_readsWidth_prepBandScan (r : ℕ) (w : Fin 42) :
    ¬ (prepBandScan r w).ReadsWidth := by simp [prepBandScan, Code.ReadsWidth, Op.ReadsWidth]

theorem isRandFree_prepCopyBlock (r : ℕ) (a b c : Fin 42) :
    (prepCopyBlock r a b c).IsRandFree := by simp [prepCopyBlock, Code.IsRandFree]

theorem not_readsWidth_prepCopyBlock (r : ℕ) (a b c : Fin 42) :
    ¬ (prepCopyBlock r a b c).ReadsWidth := by simp [prepCopyBlock, Code.ReadsWidth, Op.ReadsWidth]

theorem isRandFree_prepFillBlock (r : ℕ) (a b c : Fin 42) :
    (prepFillBlock r a b c).IsRandFree := by simp [prepFillBlock, Code.IsRandFree]

theorem not_readsWidth_prepFillBlock (r : ℕ) (a b c : Fin 42) :
    ¬ (prepFillBlock r a b c).ReadsWidth := by simp [prepFillBlock, Code.ReadsWidth, Op.ReadsWidth]

theorem isRandFree_prepInitActive (r : ℕ) :
    (prepInitActive r).IsRandFree := by simp [prepInitActive, Code.IsRandFree]

theorem not_readsWidth_prepInitActive (r : ℕ) :
    ¬ (prepInitActive r).ReadsWidth := by simp [prepInitActive, Code.ReadsWidth, Op.ReadsWidth]

theorem exec_prepHalvingMask {r w a n baseA baseB baseW baseScr chunk p K α ha hb : ℕ}
    {alReg aReg bReg : Fin 42} (hr : 6 ≤ r) {s : Data (r + 64)}
    (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hK : s.regs (wReg r 19) = K) (hP : s.regs (wReg r 20) = p)
    (hAl : s.regs (wReg r alReg) = α) (hA' : s.regs (wReg r aReg) = ha)
    (hB' : s.regs (wReg r bReg) = hb) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepHalvingMask r alReg aReg bReg) s t 8 ∧
      t.regs ⟨18, by omega⟩ = n ∧ t.regs ⟨19, by omega⟩ = p ∧ t.regs ⟨20, by omega⟩ = K ∧
      t.regs ⟨21, by omega⟩ = α ∧ t.regs ⟨22, by omega⟩ = ha ∧ t.regs ⟨23, by omega⟩ = hb ∧
      t.regs ⟨24, by omega⟩ = baseScr ∧ t.regs ⟨25, by omega⟩ = baseScr + n ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨18, by omega⟩ n
  let t2 := t1.set ⟨19, by omega⟩ p
  let t3 := t2.set ⟨20, by omega⟩ K
  let t4 := t3.set ⟨21, by omega⟩ α
  let t5 := t4.set ⟨22, by omega⟩ ha
  let t6 := t5.set ⟨23, by omega⟩ hb
  let t7 := t6.set ⟨24, by omega⟩ baseScr
  let t8 := t7.set ⟨25, by omega⟩ (baseScr + n)
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨18, by omega⟩ (wReg r 1))) s t1 1 :=
    execCopy hf.hN
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨19, by omega⟩ (wReg r 20))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 18 (by omega)]; exact hP)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨20, by omega⟩ (wReg r 19))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 19 (by omega), set_low_wReg _ 18 (by omega)]; exact hK)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨21, by omega⟩ (wReg r alReg))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 20 (by omega), set_low_wReg _ 19 (by omega), set_low_wReg _ 18 (by omega)]
      exact hAl)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨22, by omega⟩ (wReg r aReg))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 21 (by omega), set_low_wReg _ 20 (by omega), set_low_wReg _ 19 (by omega),
        set_low_wReg _ 18 (by omega)]
      exact hA')
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨23, by omega⟩ (wReg r bReg))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ 22 (by omega), set_low_wReg _ 21 (by omega), set_low_wReg _ 20 (by omega),
        set_low_wReg _ 19 (by omega), set_low_wReg _ 18 (by omega)]
      exact hB')
  have e7 : ExecWithin (B := .standard) w (.op (.copy ⟨24, by omega⟩ (wReg r 8))) t6 t7 1 :=
    execCopy (by
      rw [set_low_wReg _ 23 (by omega), set_low_wReg _ 22 (by omega), set_low_wReg _ 21 (by omega),
        set_low_wReg _ 20 (by omega), set_low_wReg _ 19 (by omega), set_low_wReg _ 18 (by omega)]
      exact hf.hBaseU)
  have e8 : ExecWithin (B := .standard) w (.op (.copy ⟨25, by omega⟩ (wReg r 9))) t7 t8 1 :=
    execCopy (by
      rw [set_low_wReg _ 24 (by omega), set_low_wReg _ 23 (by omega), set_low_wReg _ 22 (by omega),
        set_low_wReg _ 21 (by omega), set_low_wReg _ 20 (by omega), set_low_wReg _ 19 (by omega),
        set_low_wReg _ 18 (by omega)]
      exact hf.hBaseU2)
  refine ⟨t8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))).mono (by omega),
    by simp [t8, t7, t6, t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t8, t7, t6, t5, t4, t3, t2, Fin.ext_iff],
    by simp [t8, t7, t6, t5, t4, t3, Fin.ext_iff],
    by simp [t8, t7, t6, t5, t4, Fin.ext_iff],
    by simp [t8, t7, t6, t5, Fin.ext_iff],
    by simp [t8, t7, t6, Fin.ext_iff],
    by simp [t8, t7, Fin.ext_iff], by simp [t8],
    by simp [t8, t7, t6, t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t8, t7, t6, t5, t4, t3, t2, t1]
      rw [set_low_wReg _ 25 (by omega), set_low_wReg _ 24 (by omega), set_low_wReg _ 23 (by omega),
        set_low_wReg _ 22 (by omega), set_low_wReg _ 21 (by omega), set_low_wReg _ 20 (by omega),
        set_low_wReg _ 19 (by omega), set_low_wReg _ 18 (by omega)]⟩

theorem exec_prepBandScan {r w a n baseA baseB baseW baseScr chunk K : ℕ}
    {writeReg : Fin 42} {wrVal : ℕ} {s : Data (r + 64)}
    (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hK : s.regs (wReg r 19) = K) (hWr : s.regs (wReg r writeReg) = wrVal) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepBandScan r writeReg) s t 6 ∧
      t.regs ⟨0, by omega⟩ = a * n ∧ t.regs ⟨1, by omega⟩ = K ∧
      t.regs ⟨2, by omega⟩ = baseScr + 2 * n + 5 * (a * n) ∧
      t.regs ⟨3, by omega⟩ = baseScr + 2 * n + 2 * (a * n) ∧
      t.regs ⟨4, by omega⟩ = baseScr + 2 * n + 3 * (a * n) ∧
      t.regs ⟨5, by omega⟩ = wrVal ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨0, by omega⟩ (a * n)
  let t2 := t1.set ⟨1, by omega⟩ K
  let t3 := t2.set ⟨2, by omega⟩ (baseScr + 2 * n + 5 * (a * n))
  let t4 := t3.set ⟨3, by omega⟩ (baseScr + 2 * n + 2 * (a * n))
  let t5 := t4.set ⟨4, by omega⟩ (baseScr + 2 * n + 3 * (a * n))
  let t6 := t5.set ⟨5, by omega⟩ wrVal
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 7))) s t1 1 :=
    execCopy hf.hSz
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨1, by omega⟩ (wReg r 19))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 0 (by omega)]; exact hK)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨2, by omega⟩ (wReg r 15))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]; exact hf.hBaseAct)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨3, by omega⟩ (wReg r 12))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hf.hBaseC)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨4, by omega⟩ (wReg r 13))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega),
        set_low_wReg _ 0 (by omega)]
      exact hf.hBaseC2)
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨5, by omega⟩ (wReg r writeReg))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega),
        set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hWr)
  refine ⟨t6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega),
    by simp [t6, t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t6, t5, t4, t3, t2, Fin.ext_iff],
    by simp [t6, t5, t4, t3, Fin.ext_iff],
    by simp [t6, t5, t4, Fin.ext_iff],
    by simp [t6, t5, Fin.ext_iff], by simp [t6],
    by simp [t6, t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t6, t5, t4, t3, t2, t1]
      rw [set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega),
        set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]⟩

theorem exec_prepCopyBlock {r w : ℕ} {srcReg dstReg lenReg : Fin 42} {v0 v1 v2 : ℕ}
    {s : Data (r + 64)} (h0 : s.regs (wReg r srcReg) = v0) (h1 : s.regs (wReg r dstReg) = v1)
    (h2 : s.regs (wReg r lenReg) = v2) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepCopyBlock r srcReg dstReg lenReg) s t 3 ∧
      t.regs ⟨0, by omega⟩ = v0 ∧ t.regs ⟨1, by omega⟩ = v1 ∧ t.regs ⟨2, by omega⟩ = v2 ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨0, by omega⟩ v0
  let t2 := t1.set ⟨1, by omega⟩ v1
  let t3 := t2.set ⟨2, by omega⟩ v2
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r srcReg))) s t1 1 :=
    execCopy h0
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨1, by omega⟩ (wReg r dstReg))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 0 (by omega)]; exact h1)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨2, by omega⟩ (wReg r lenReg))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]; exact h2)
  refine ⟨t3, (e1.seq (e2.seq e3)).mono (by omega),
    by simp [t3, t2, t1, Fin.ext_iff], by simp [t3, t2, Fin.ext_iff], by simp [t3],
    by simp [t3, t2, t1], fun l ↦ by
      simp only [t3, t2, t1]
      rw [set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]⟩

theorem exec_prepFillBlock {r w : ℕ} {dstReg lenReg valReg : Fin 42} {v0 v1 v2 : ℕ}
    {s : Data (r + 64)} (h0 : s.regs (wReg r dstReg) = v0) (h1 : s.regs (wReg r lenReg) = v1)
    (h2 : s.regs (wReg r valReg) = v2) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepFillBlock r dstReg lenReg valReg) s t 3 ∧
      t.regs ⟨0, by omega⟩ = v0 ∧ t.regs ⟨1, by omega⟩ = v1 ∧ t.regs ⟨2, by omega⟩ = v2 ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) :=
  exec_prepCopyBlock h0 h1 h2

theorem exec_prepInitActive {r w a n baseA baseB baseW baseScr chunk lo hi : ℕ}
    {s : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hLo : s.regs (wReg r 25) = lo) (hHi : s.regs (wReg r 26) = hi) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepInitActive r) s t 7 ∧
      t.regs ⟨0, by omega⟩ = a * n ∧ t.regs ⟨1, by omega⟩ = n ∧
      t.regs ⟨2, by omega⟩ = lo ∧ t.regs ⟨3, by omega⟩ = hi ∧
      t.regs ⟨4, by omega⟩ = baseW ∧ t.regs ⟨5, by omega⟩ = baseScr + 2 * n + a * n ∧
      t.regs ⟨6, by omega⟩ = baseScr + 2 * n + 5 * (a * n) ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨0, by omega⟩ (a * n)
  let t2 := t1.set ⟨1, by omega⟩ n
  let t3 := t2.set ⟨2, by omega⟩ lo
  let t4 := t3.set ⟨3, by omega⟩ hi
  let t5 := t4.set ⟨4, by omega⟩ baseW
  let t6 := t5.set ⟨5, by omega⟩ (baseScr + 2 * n + a * n)
  let t7 := t6.set ⟨6, by omega⟩ (baseScr + 2 * n + 5 * (a * n))
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 7))) s t1 1 :=
    execCopy hf.hSz
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨1, by omega⟩ (wReg r 1))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 0 (by omega)]; exact hf.hN)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨2, by omega⟩ (wReg r 25))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]; exact hLo)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨3, by omega⟩ (wReg r 26))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hHi)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨4, by omega⟩ (wReg r 4))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega),
        set_low_wReg _ 0 (by omega)]
      exact hf.hBaseW)
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨5, by omega⟩ (wReg r 11))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega),
        set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hf.hBaseC0)
  have e7 : ExecWithin (B := .standard) w (.op (.copy ⟨6, by omega⟩ (wReg r 15))) t6 t7 1 :=
    execCopy (by
      rw [set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega),
        set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hf.hBaseAct)
  refine ⟨t7, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by omega),
    by simp [t7, t6, t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, t2, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, Fin.ext_iff],
    by simp [t7, t6, t5, t4, Fin.ext_iff],
    by simp [t7, t6, t5, Fin.ext_iff],
    by simp [t7, t6, Fin.ext_iff], by simp [t7],
    by simp [t7, t6, t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t7, t6, t5, t4, t3, t2, t1]
      rw [set_low_wReg _ 6 (by omega), set_low_wReg _ 5 (by omega), set_low_wReg _ 4 (by omega),
        set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega),
        set_low_wReg _ 0 (by omega)]⟩

end HalvingPrep

/-! ### Subroutine 3: `bestHalvingCode mm` -/

section BestHalving

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def bhUpdateBest (r : ℕ) : Code .standard (r + 64) :=
  let c6 : Fin (r + 64) := ⟨6, by omega⟩
  let rBS := wReg r 33; let rBAl := wReg r 34; let rBA := wReg r 35; let rBB := wReg r 36
  let rAl := wReg r 30; let rHA := wReg r 31; let rHB := wReg r 32
  let rOne := wReg r 17; let rZero := wReg r 18
  ram[
    if rBS < c6 then [
      rBS ← c6;
      rBAl ← rAl;
      rBA ← rHA;
      rBB ← rHB
    ] else [ rZero ← #0 ];
    rHB ← rHB + rOne
  ]

private def bhStepBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  .seq (prepHalvingMask r 30 31 32)
    (.seq (halvingMaskCode.rename (embedCallee r 28 (by have := mm.hr; omega)))
      (.seq (prepMaskMat r 9 18)
        (.seq (buildMaskMatCode.rename (embedCallee r 14 (by omega)))
          (.seq (prepSplitMM r 10 13)
            (.seq ((splitMatMulCode mm).rename (embedCallee r (r + 12) (by omega)))
              (.seq (prepBandScan r 18)
                (.seq (bandScanCode.rename (embedCallee r 18 (by omega)))
                  (bhUpdateBest r))))))))

private def bhMidBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rHA := wReg r 31; let rHB := wReg r 32; let rP := wReg r 20; let rOne := wReg r 17
  ram[
    rHB ← #0;
    while rHB < rP do [ ⟪bhStepBody mm⟫ ];
    rHA ← rHA + rOne
  ]

private def bhOutBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rAl := wReg r 30; let rHA := wReg r 31; let rP := wReg r 20; let rOne := wReg r 17
  ram[
    rHA ← #0;
    while rHA < rP do [ ⟪bhMidBody mm⟫ ];
    rAl ← rAl + rOne
  ]

/-- Exact Word-RAM instruction budget for one triple evaluation inside `bestHalvingCode mm`. -/
@[expose] def bhStepTime (T : ℕ → ℕ) (a n chunk K : ℕ) : ℕ :=
  n * (K * 11 + 33) + 4 + (a * (n * 13 + 8) + 6) +
  (((a + chunk - 1) / chunk) * (T n + 14) + 3) + (a * n * 27 + 10) + 35

/-- Exact Word-RAM instruction budget for `bestHalvingCode mm`. -/
@[expose] def bestHalvingTime (T : ℕ → ℕ) (a n chunk p K : ℕ) : ℕ :=
  p * (p * (p * (bhStepTime T a n chunk K + 2) + 6) + 6) + 8

/-- Exhaustive deterministic maximizer of `halvingScore` over `Fin p × Fin p × Fin p`, writing
`bestHalvingIdx` into `(wReg r 34, wReg r 35, wReg r 36)`. -/
def bestHalvingCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rAl := wReg r 30; let rBS := wReg r 33; let rBAl := wReg r 34
  let rBA := wReg r 35; let rBB := wReg r 36; let rP := wReg r 20
  ram[
    rBS ← #0;
    rBAl ← #0;
    rBA ← #0;
    rBB ← #0;
    rAl ← #0;
    while rAl < rP do [ ⟪bhOutBody mm⟫ ]
  ]

theorem isRandFree_bestHalvingCode (mm : RectMatMulSubroutine σ T r) :
    (bestHalvingCode mm).IsRandFree := by
  simp only [bestHalvingCode, bhOutBody, bhMidBody, bhStepBody, bhUpdateBest,
    isRandFree_prepHalvingMask, isRandFree_prepMaskMat, isRandFree_prepSplitMM,
    isRandFree_prepBandScan, Code.IsRandFree, true_and, and_true]
  exact ⟨isRandFree_rename _ isRandFree_halvingMaskCode,
    isRandFree_rename _ isRandFree_buildMaskMatCode,
    isRandFree_rename _ (isRandFree_splitMatMulCode mm),
    isRandFree_rename _ isRandFree_bandScanCode⟩

theorem not_readsWidth_bestHalvingCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (bestHalvingCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedCallee r 28 (by have := mm.hr; omega))
    not_readsWidth_halvingMaskCode
  have h2 := not_readsWidth_rename (embedCallee r 14 (by omega)) not_readsWidth_buildMaskMatCode
  have h3 := not_readsWidth_rename (embedCallee r (r + 12) (by omega))
    (not_readsWidth_splitMatMulCode mm)
  have h4 := not_readsWidth_rename (embedCallee r 18 (by omega)) not_readsWidth_bandScanCode
  simp [bestHalvingCode, bhOutBody, bhMidBody, bhStepBody, bhUpdateBest,
    not_readsWidth_prepHalvingMask, not_readsWidth_prepMaskMat, not_readsWidth_prepSplitMM,
    not_readsWidth_prepBandScan, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2, h3, h4]

private theorem foldl_argmax_track {α : Type*} (score : α → ℕ) (x₀ : α) (xs : List α) :
    ((x₀ :: xs).foldl (fun (st : α × ℕ) y ↦ if st.2 < score y then (y, score y) else st)
      (x₀, 0)).1 =
      (x₀ :: xs).foldl (fun best y ↦ if score best < score y then y else best) x₀ := by
  have hgen : ∀ (l : List α) (b : α),
      (l.foldl (fun (st : α × ℕ) y ↦ if st.2 < score y then (y, score y) else st)
        (b, score b)).1 =
        l.foldl (fun best y ↦ if score best < score y then y else best) b := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro b
      simp only [List.foldl_cons]
      split_ifs <;> exact ih _
  simp only [List.foldl_cons, lt_self_iff_false, ite_false]
  by_cases hpos : 0 < score x₀
  · simp only [hpos, ite_true]; exact hgen xs x₀
  · have h0 : score x₀ = 0 := by omega
    simp only [← h0, ite_self]; exact hgen xs x₀

/-- Single-iteration specification of `bhStepBody mm`: evaluates `halvingScore` at `(α, ha, hb)`
and updates the running `(bestScore, bestAl, bestA, bestB)` registers, incrementing `hb`. -/
private theorem bhStepBody_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w p K α ha hb : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hp_eq : p = findPrime (2048 * K ^ 4))
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i j, C i j ≤ n) (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    (hα_lt : α < p) (ha_lt : ha < p) (hb_lt : hb < p)
    {v : Data (r + 64)} (hv_f : WitnessFrame a n baseA baseB baseW baseScr chunk v)
    (hv_K : v.regs (wReg r 19) = K) (hv_P : v.regs (wReg r 20) = p)
    (hv_30 : v.regs (wReg r 30) = α) (hv_31 : v.regs (wReg r 31) = ha)
    (hv_32 : v.regs (wReg r 32) = hb)
    (hA : BoolMatAt A baseA v.mem) (hB : BoolMatAt B baseB v.mem)
    (hU : MaskAt U baseScr v.mem)
    (hC : MatAt C (baseScr + 2 * n + 2 * (a * n)) v.mem)
    (hAct : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) v.mem) :
    let scVal := halvingScore A B p K U C active (⟨α, hα_lt⟩, ⟨ha, ha_lt⟩, ⟨hb, hb_lt⟩)
    let upd := v.regs (wReg r 33) < scVal
    ∃ q9 : Data (r + 64),
      ExecWithin w (bhStepBody mm) v q9 (bhStepTime T a n chunk K) ∧
      q9.regs (wReg r 30) = α ∧ q9.regs (wReg r 31) = ha ∧ q9.regs (wReg r 32) = hb + 1 ∧
      q9.regs (wReg r 33) = (if upd then scVal else v.regs (wReg r 33)) ∧
      q9.regs (wReg r 34) = (if upd then α else v.regs (wReg r 34)) ∧
      q9.regs (wReg r 35) = (if upd then ha else v.regs (wReg r 35)) ∧
      q9.regs (wReg r 36) = (if upd then hb else v.regs (wReg r 36)) ∧
      (∀ l : Fin 42, ¬ (30 ≤ l.val ∧ l.val ≤ 36) → q9.regs (wReg r l) = v.regs (wReg r l)) ∧
      (∀ addr, baseScr ≤ addr → addr < baseScr + n → q9.mem addr = v.mem addr) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 3 * (a * n) →
        q9.mem addr = v.mem addr) ∧
      (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
        q9.mem addr = v.mem addr) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        q9.mem addr = v.mem addr) := by
  intro scVal upd
  have hhr := mm.hr
  have hK1 : 1 ≤ K := by omega
  have hK4 : 2048 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  obtain ⟨hp_prime, _, hp_le⟩ := findPrime_spec hK4
  have hp1 : 1 ≤ p := hp_eq ▸ hp_prime.one_le
  have hp_le' : p ≤ 2 * (2048 * (Nat.log 2 n + 1) ^ 4) := by rw [hp_eq, ← hK_eq]; exact hp_le
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  set bU2 := baseScr + n
  set bAM := baseScr + 2 * n
  set bC := baseScr + 2 * n + 2 * (a * n)
  set bC2 := baseScr + 2 * n + 3 * (a * n)
  set bAct := baseScr + 2 * n + 5 * (a * n)
  set bMM := baseScr + 2 * n + 6 * (a * n)
  have hd_u2 : DisjointRange bU2 n baseScr n := Or.inr (by omega)
  have hd_amA : DisjointRange bAM (a * n) baseA (a * n) :=
    disjoint_sub hd.hSA (by omega) (by omega)
  have hd_amU2 : DisjointRange bAM (a * n) bU2 n := Or.inr (by omega)
  have hd_c2AM : DisjointRange bC2 (a * n) bAM (a * n) := Or.inr (by omega)
  have hd_c2B : DisjointRange bC2 (a * n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hd_mmAM : DisjointRange bMM (mm.scratch n) bAM (a * n) := Or.inr (by omega)
  have hd_mmB : DisjointRange bMM (mm.scratch n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hd_mmC2 : DisjointRange bMM (mm.scratch n) bC2 (a * n) := Or.inr (by omega)
  have hd_actC : DisjointRange bAct (a * n) bC (a * n) := Or.inr (by omega)
  have hd_actC2 : DisjointRange bAct (a * n) bC2 (a * n) := Or.inr (by omega)
  have hfit_hm : Fits w (max (baseScr + n) (bU2 + n) + p * p + n + K + 4) := by
    have h0 := fits_witness_halvingMask hfit
    dsimp only at h0
    rw [← hK_eq, ← hp_eq] at h0
    exact h0
  have hfit_mm1 := fits_witness_maskMat hfit (bM := bU2) (by omega)
  have hfit_mm2 := fits_witness_mm hfit (bA := bAM) (bOut := bC2)
    (le_trans (by omega) (le_max_right _ _)) (by omega)
  have hfit_bs : Fits w (max (max (bAct + a * n) (bC + a * n)) (bC2 + a * n) +
      8 * K * n + a * n + 16) := by
    have h0 := fits_witness_bandScan hfit
    dsimp only at h0
    rw [← hK_eq] at h0
    exact h0
  have hfit_hb1 : Fits w (hb + 1) := fits_witness_small hfit (by omega)
  have hnot_u2A : ∀ addr, baseA ≤ addr ∧ addr < baseA + a * n → ¬ (bU2 ≤ addr ∧ addr < bU2 + n) :=
    fun addr hin _ ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hnot_u2B : ∀ addr, baseB ≤ addr ∧ addr < baseB + n * n → ¬ (bU2 ≤ addr ∧ addr < bU2 + n) :=
    fun addr hin _ ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hnot_amB : ∀ addr, baseB ≤ addr ∧ addr < baseB + n * n →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) :=
    fun addr hin _ ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin
  have hkeep_act : ∀ addr, bAct ≤ addr ∧ addr < bAct + a * n →
      ¬ (bU2 ≤ addr ∧ addr < bU2 + n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have hkeep_C : ∀ addr, bC ≤ addr ∧ addr < bC + a * n →
      ¬ (bU2 ≤ addr ∧ addr < bU2 + n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have hkeep_U : ∀ addr, baseScr ≤ addr → addr < baseScr + n →
      ¬ (bU2 ≤ addr ∧ addr < bU2 + n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have hkeep_C0C : ∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 3 * (a * n) →
      ¬ (bU2 ≤ addr ∧ addr < bU2 + n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have hkeep_out : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
      ¬ (bU2 ≤ addr ∧ addr < bU2 + n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun _ _ ↦ ⟨by omega, by omega, by omega, by omega⟩
  have htime : 8 + ((n * (K * 11 + 33) + 4) + (6 + ((a * (n * 13 + 8) + 6) + (7 +
      ((((a + chunk - 1) / chunk) * (T n + 14) + 3) + (6 + ((a * n * 27 + 10) + 7))))))) ≤
      bhStepTime T a n chunk K := by
    unfold bhStepTime; omega
  obtain ⟨q1, hq1_ex, hq1_18, hq1_19, hq1_20, hq1_21, hq1_22, hq1_23, hq1_24, hq1_25,
    hq1_mem, hq1_reg⟩ :=
    exec_prepHalvingMask hhr hv_f hv_K hv_P hv_30 hv_31 hv_32
  let U' : Fin n → Bool := fun k ↦ U k && halvingBit p K α ha hb k.val
  obtain ⟨q2, hq2_ex, ⟨hq2_U2, hq2_fr⟩, hq2_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 28 (by omega))
    (halvingMaskCode_spec (n := n) (p := p) (K := K) (α := α) (a := ha) (b := hb) (w := w)
      hp1 hα_lt ha_lt hb_lt U baseScr bU2 hd_u2 hfit_hm
      (x := q1.comap (embedCallee r 28 (by omega)))
      hq1_18 hq1_19 hq1_20 hq1_21 hq1_22 hq1_23 hq1_24 hq1_25 (hq1_mem ▸ hU))
  dsimp only [Data.comap] at hq2_U2 hq2_fr
  have hq2_w : ∀ l : Fin 42, q2.regs (wReg r l) = v.regs (wReg r l) := fun l ↦
    (hq2_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (hq1_reg l)
  have hq2_f : WitnessFrame a n baseA baseB baseW baseScr chunk q2 :=
    hv_f.of_agree (fun l _ ↦ hq2_w l)
  obtain ⟨q3, hq3_ex, hq3_0, hq3_1, hq3_2, hq3_3, hq3_4, hq3_5, hq3_mem, hq3_reg⟩ :=
    exec_prepMaskMat hq2_f hq2_f.hBaseU2 hq2_f.hZero
  have hq3_A : BoolMatAt A baseA (q3.comap (embedCallee r 14 (by omega))).mem := fun i k ↦ by
    dsimp only [Data.comap]
    rw [hq3_mem, hq2_fr _ (hnot_u2A _ (fin_mat_addr_in i k)), hq1_mem]
    exact hA i k
  obtain ⟨q4, hq4_ex, ⟨hq4_AM, hq4_fr⟩, hq4_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 14 (by omega))
    (buildMaskMatCode_spec (a := a) (n := n) (flag := 0) (w := w) A U' baseA bU2 bAM
      hd_amA hd_amU2 hfit_mm1 (x := q3.comap (embedCallee r 14 (by omega)))
      hq3_0 hq3_1 hq3_2 hq3_3 hq3_4 hq3_5 hq3_A (hq3_mem ▸ hq2_U2))
  dsimp only [Data.comap, ite_false, show (0 : ℕ) ≠ 1 by decide] at hq4_AM hq4_fr
  have hq4_w : ∀ l : Fin 42, q4.regs (wReg r l) = v.regs (wReg r l) := fun l ↦
    (hq4_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hq3_reg l).trans (hq2_w l))
  have hq4_f : WitnessFrame a n baseA baseB baseW baseScr chunk q4 :=
    hv_f.of_agree (fun l _ ↦ hq4_w l)
  obtain ⟨q5, hq5_ex, hq5_0, hq5_1, hq5_2, hq5_3, hq5_4, hq5_5, hq5_6, hq5_mem, hq5_reg⟩ :=
    exec_prepSplitMM hq4_f hq4_f.hBaseAM hq4_f.hBaseC2
  have hq5_B : MatAt (boolMatrixToNat B) baseB
      (q5.comap (embedCallee r (r + 12) (by omega))).mem := fun k j ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseB) k j
    rw [hq5_mem, hq4_fr _ (hnot_amB _ hin), hq3_mem, hq2_fr _ (hnot_u2B _ hin), hq1_mem]
    exact (boolMatAt_iff_matAt B baseB v.mem).mp hB k j
  obtain ⟨q6, hq6_ex, ⟨hq6_C2, _, hq6_fr⟩, hq6_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r (r + 12) (by omega))
    (splitMatMulCode_spec mm hn hchunk1 hchunk_le (maskedNatMat A U') (boolMatrixToNat B)
      (fun i k ↦ by simp only [maskedNatMat_apply]; split_ifs <;> omega)
      (fun k j ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
      bAM baseB bC2 bMM hd_c2AM hd_c2B hd_mmAM hd_mmB hd_mmC2 hfit_mm2
      (x := q5.comap (embedCallee r (r + 12) (by omega)))
      hq5_0 hq5_1 hq5_2 hq5_3 hq5_4 hq5_5 hq5_6 (hq5_mem ▸ hq4_AM) hq5_B)
  dsimp only [Data.comap] at hq6_C2 hq6_fr
  have hq6_w : ∀ l : Fin 42, q6.regs (wReg r l) = v.regs (wReg r l) := fun l ↦
    (hq6_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hq5_reg l).trans (hq4_w l))
  have hq6_f : WitnessFrame a n baseA baseB baseW baseScr chunk q6 :=
    hv_f.of_agree (fun l _ ↦ hq6_w l)
  have hq6_keep : ∀ addr, ¬ (bU2 ≤ addr ∧ addr < bU2 + n) → ¬ (bAM ≤ addr ∧ addr < bAM + a * n) →
      ¬ (bC2 ≤ addr ∧ addr < bC2 + a * n) → ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) →
      q6.mem addr = v.mem addr := fun addr h1 h2 h3 h4 ↦ by
    rw [hq6_fr addr h3 h4, hq5_mem, hq4_fr addr h2, hq3_mem, hq2_fr addr h1, hq1_mem]
  obtain ⟨q7, hq7_ex, hq7_0, hq7_1, hq7_2, hq7_3, hq7_4, hq7_5, hq7_mem, hq7_reg⟩ :=
    exec_prepBandScan hq6_f ((hq6_w 19).trans hv_K) hq6_f.hZero
  have hq7_Act : ActiveAt active bAct (q7.comap (embedCallee r 18 (by omega))).mem := fun i j ↦ by
    dsimp only [Data.comap]
    obtain ⟨h1, h2, h3, h4⟩ := hkeep_act _ (fin_mat_addr_in i j)
    rw [hq7_mem, hq6_keep _ h1 h2 h3 h4]
    exact hAct i j
  have hq7_C : MatAt C bC (q7.comap (embedCallee r 18 (by omega))).mem := fun i j ↦ by
    dsimp only [Data.comap]
    obtain ⟨h1, h2, h3, h4⟩ := hkeep_C _ (fin_mat_addr_in i j)
    rw [hq7_mem, hq6_keep _ h1 h2 h3 h4]
    exact hC i j
  have hC2_bd : ∀ i j, (maskedNatMat A U' * boolMatrixToNat B) i j ≤ n := fun i j ↦ by
    rw [maskedNatMat_mul_eq_card]
    calc (witnessSet A B U' i j).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  obtain ⟨q8, hq8_ex, ⟨hq8_sc, hq8_m0, _⟩, hq8_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 18 (by omega))
    (bandScanCode_spec (a := a) (n := n) (K := K) (writeFlag := 0) (w := w)
      hK1 hn active C (maskedNatMat A U' * boolMatrixToNat B) hC_bd hC2_bd
      bAct bC bC2 hd_actC hd_actC2 hfit_bs
      (x := q7.comap (embedCallee r 18 (by omega)))
      hq7_0 hq7_1 hq7_2 hq7_3 hq7_4 hq7_5 hq7_Act hq7_C (hq7_mem ▸ hq6_C2))
  dsimp only [Data.comap] at hq8_sc hq8_m0
  have hq8_mem : q8.mem = q6.mem := (hq8_m0 (by decide)).trans hq7_mem
  have hq8_w : ∀ l : Fin 42, q8.regs (wReg r l) = v.regs (wReg r l) := fun l ↦
    (hq8_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hq7_reg l).trans (hq6_w l))
  have hq8_c6 : q8.regs ⟨6, by omega⟩ = scVal := hq8_sc
  have hupd : ∃ q9 : Data (r + 64),
      ExecWithin w (bhUpdateBest r) q8 q9 7 ∧ q9.mem = q8.mem ∧
      q9.regs (wReg r 30) = α ∧ q9.regs (wReg r 31) = ha ∧ q9.regs (wReg r 32) = hb + 1 ∧
      q9.regs (wReg r 33) = (if v.regs (wReg r 33) < scVal then scVal else v.regs (wReg r 33)) ∧
      q9.regs (wReg r 34) = (if v.regs (wReg r 33) < scVal then α else v.regs (wReg r 34)) ∧
      q9.regs (wReg r 35) = (if v.regs (wReg r 33) < scVal then ha else v.regs (wReg r 35)) ∧
      q9.regs (wReg r 36) = (if v.regs (wReg r 33) < scVal then hb else v.regs (wReg r 36)) ∧
      ∀ l : Fin 42, ¬ (30 ≤ l.val ∧ l.val ≤ 36) → q9.regs (wReg r l) = v.regs (wReg r l) := by
    dsimp only [bhUpdateBest]
    by_cases hlt_sc : v.regs (wReg r 33) < scVal
    · let u1 := q8.set (wReg r 33) scVal
      let u2 := u1.set (wReg r 34) α
      let u3 := u2.set (wReg r 35) ha
      let u4 := u3.set (wReg r 36) hb
      let q9 := u4.set (wReg r 32) (hb + 1)
      have g1 : ExecWithin (B := .standard) w (.op (.copy (wReg r 33) ⟨6, by omega⟩)) q8 u1 1 :=
        execCopy hq8_c6
      have g2 : ExecWithin (B := .standard) w (.op (.copy (wReg r 34) (wReg r 30))) u1 u2 1 :=
        execCopy (by simp [u1, wReg_eq_iff, hq8_w 30, hv_30])
      have g3 : ExecWithin (B := .standard) w (.op (.copy (wReg r 35) (wReg r 31))) u2 u3 1 :=
        execCopy (by simp [u2, u1, wReg_eq_iff, hq8_w 31, hv_31])
      have g4 : ExecWithin (B := .standard) w (.op (.copy (wReg r 36) (wReg r 32))) u3 u4 1 :=
        execCopy (by simp [u3, u2, u1, wReg_eq_iff, hq8_w 32, hv_32])
      have g5 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 32) (wReg r 32) (wReg r 17))) u4 q9 1 :=
        execBin (by
          simp only [BinOp.eval, u4, u3, u2, u1, Data.set_regs,
            Function.update_of_ne (show wReg r 32 ≠ wReg r 36 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 32 ≠ wReg r 35 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 32 ≠ wReg r 34 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 32 ≠ wReg r 33 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 17 ≠ wReg r 36 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 17 ≠ wReg r 35 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 17 ≠ wReg r 34 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 17 ≠ wReg r 33 by rw [ne_eq, wReg_eq_iff]; decide),
            hq8_w 32, hq8_w 17, hv_32, hv_f.hOne]) hfit_hb1
      refine ⟨q9,
        ((ExecWithin.branch_pos (T := 4)
          (by rw [Cond.holds_lt, hq8_w 33, hq8_c6]; exact hlt_sc)
          ((g1.seq (g2.seq (g3.seq g4))).mono (by decide))).seq g5).mono (by decide), rfl,
        by simp [q9, u4, u3, u2, u1, wReg_eq_iff, hq8_w 30, hv_30],
        by simp [q9, u4, u3, u2, u1, wReg_eq_iff, hq8_w 31, hv_31],
        by simp [q9],
        by simp [q9, u4, u3, u2, u1, wReg_eq_iff, hlt_sc],
        by simp [q9, u4, u3, u2, wReg_eq_iff, hlt_sc],
        by simp [q9, u4, u3, wReg_eq_iff, hlt_sc],
        by simp [q9, u4, wReg_eq_iff, hlt_sc],
        fun l hl ↦ by
          have hn32 : wReg r l ≠ wReg r 32 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          have hn36 : wReg r l ≠ wReg r 36 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          have hn35 : wReg r l ≠ wReg r 35 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          have hn34 : wReg r l ≠ wReg r 34 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          have hn33 : wReg r l ≠ wReg r 33 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          simp only [q9, u4, u3, u2, u1, Data.set_regs, Function.update_of_ne hn32,
            Function.update_of_ne hn36, Function.update_of_ne hn35,
            Function.update_of_ne hn34, Function.update_of_ne hn33, hq8_w l]⟩
    · let u1 := q8.set (wReg r 18) 0
      let q9 := u1.set (wReg r 32) (hb + 1)
      have g5 : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 32) (wReg r 32) (wReg r 17))) u1 q9 1 :=
        execBin (by
          simp only [BinOp.eval, u1, Data.set_regs,
            Function.update_of_ne (show wReg r 32 ≠ wReg r 18 by rw [ne_eq, wReg_eq_iff]; decide),
            Function.update_of_ne (show wReg r 17 ≠ wReg r 18 by rw [ne_eq, wReg_eq_iff]; decide),
            hq8_w 32, hq8_w 17, hv_32, hv_f.hOne]) hfit_hb1
      refine ⟨q9,
        ((ExecWithin.branch_neg (T := 1)
          (by rw [Cond.holds_lt, hq8_w 33, hq8_c6]; exact hlt_sc)
          (execConst (r := r + 64) (d := wReg r 18) (v := 0) (x := q8)
            (hfit.of_le (Nat.zero_le _)))).seq g5).mono (by decide), rfl,
        by simp [q9, u1, wReg_eq_iff, hq8_w 30, hv_30],
        by simp [q9, u1, wReg_eq_iff, hq8_w 31, hv_31],
        by simp [q9],
        by simp [q9, u1, wReg_eq_iff, hlt_sc, hq8_w 33],
        by simp [q9, u1, wReg_eq_iff, hlt_sc, hq8_w 34],
        by simp [q9, u1, wReg_eq_iff, hlt_sc, hq8_w 35],
        by simp [q9, u1, wReg_eq_iff, hlt_sc, hq8_w 36],
        fun l hl ↦ by
          have hn32 : wReg r l ≠ wReg r 32 := fun h ↦ by
            have := congrArg Fin.val (wReg_eq_iff.mp h); omega
          simp only [q9, Data.set_regs, Function.update_of_ne hn32]
          by_cases hl18 : l = 18
          · subst hl18; simp [u1, hv_f.hZero]
          · have hn18 : wReg r l ≠ wReg r 18 := fun h ↦ hl18 (wReg_eq_iff.mp h)
            simp only [u1, Data.set_regs, Function.update_of_ne hn18, hq8_w l]⟩
  obtain ⟨q9, hq9_ex, hq9_mem, hq9_30, hq9_31, hq9_32, hq9_33, hq9_34, hq9_35, hq9_36, hq9_fr⟩ :=
    hupd
  refine ⟨q9,
    (hq1_ex.seq (hq2_ex.seq (hq3_ex.seq (hq4_ex.seq (hq5_ex.seq (hq6_ex.seq
      (hq7_ex.seq (hq8_ex.seq hq9_ex)))))))).mono htime,
    hq9_30, hq9_31, hq9_32, hq9_33, hq9_34, hq9_35, hq9_36, hq9_fr,
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hkeep_U addr hlo hhi
      rw [hq9_mem, hq8_mem, hq6_keep addr h1 h2 h3 h4],
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hkeep_C0C addr hlo hhi
      rw [hq9_mem, hq8_mem, hq6_keep addr h1 h2 h3 h4],
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hkeep_act addr ⟨hlo, by dsimp only [bAct, bMM] at hhi ⊢; omega⟩
      rw [hq9_mem, hq8_mem, hq6_keep addr h1 h2 h3 h4],
    fun addr hsc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hkeep_out addr hsc
      rw [hq9_mem, hq8_mem, hq6_keep addr h1 h2 h3 h4]⟩

/-- Correctness of `bestHalvingCode mm`: computes `bestHalvingIdx A B p K hp U C active` into
`(wReg r 34, wReg r 35, wReg r 36)`, preserving `wReg r l` for `l ∉ 30..36`, `baseU`, `baseC0`,
`baseC`, `baseAct`, and memory outside scratch. -/
theorem bestHalvingCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w p K : ℕ} (hn : 1 ≤ n)
    (hK_eq : K = Nat.log 2 n + 1) (hp_eq : p = findPrime (2048 * K ^ 4)) (hp_pos : 0 < p)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (C : Matrix (Fin a) (Fin n) ℕ)
    (hC_bd : ∀ i j, C i j ≤ n) (active : Finset (Fin a × Fin n))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x)
    (hK_reg : x.regs (wReg r 19) = K) (hP_reg : x.regs (wReg r 20) = p)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem)
    (hU : MaskAt U baseScr x.mem)
    (hC : MatAt C (baseScr + 2 * n + 2 * (a * n)) x.mem)
    (hAct : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) x.mem) :
    let best := bestHalvingIdx A B p K hp_pos U C active
    ∃ y : Data (r + 64),
      ExecWithin w (bestHalvingCode mm) x y (bestHalvingTime T a n chunk p K) ∧
      y.regs (wReg r 34) = best.1.val ∧
      y.regs (wReg r 35) = best.2.1.val ∧
      y.regs (wReg r 36) = best.2.2.val ∧
      (∀ l : Fin 42, ¬ (30 ≤ l.val ∧ l.val ≤ 36) → y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, baseScr ≤ addr → addr < baseScr + n → y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 3 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  intro best
  have hK1 : 1 ≤ K := by omega
  have hK4 : 2048 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  obtain ⟨_, _, hp_le⟩ := findPrime_spec hK4
  have hp_le' : p ≤ 2 * (2048 * (Nat.log 2 n + 1) ^ 4) := by rw [hp_eq, ← hK_eq]; exact hp_le
  let sc (idx : Fin p × Fin p × Fin p) : ℕ := halvingScore A B p K U C active idx
  let zero3 : Fin p × Fin p × Fin p := (⟨0, hp_pos⟩, ⟨0, hp_pos⟩, ⟨0, hp_pos⟩)
  let upd (st : (Fin p × Fin p × Fin p) × ℕ) (idx : Fin p × Fin p × Fin p) :
      (Fin p × Fin p × Fin p) × ℕ :=
    if st.2 < sc idx then (idx, sc idx) else st
  let innSt (st0 : (Fin p × Fin p × Fin p) × ℕ) (α ha : Fin p) (k : ℕ) :
      (Fin p × Fin p × Fin p) × ℕ :=
    ((List.finRange p).take k).foldl (fun st hb ↦ upd st (α, ha, hb)) st0
  let midSt (st0 : (Fin p × Fin p × Fin p) × ℕ) (α : Fin p) (k : ℕ) :
      (Fin p × Fin p × Fin p) × ℕ :=
    ((List.finRange p).take k).foldl (fun st ha ↦ innSt st α ha p) st0
  let outSt (k : ℕ) : (Fin p × Fin p × Fin p) × ℕ :=
    ((List.finRange p).take k).foldl (fun st α ↦ midSt st α p) (zero3, 0)
  let s1 := x.set (wReg r 33) 0
  let s2 := s1.set (wReg r 34) 0
  let s3 := s2.set (wReg r 35) 0
  let s4 := s3.set (wReg r 36) 0
  let s5 := s4.set (wReg r 30) 0
  have e1 : ExecWithin (B := .standard) w (.op (.const (wReg r 33) 0)) x s1 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  have e2 : ExecWithin (B := .standard) w (.op (.const (wReg r 34) 0)) s1 s2 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  have e3 : ExecWithin (B := .standard) w (.op (.const (wReg r 35) 0)) s2 s3 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  have e4 : ExecWithin (B := .standard) w (.op (.const (wReg r 36) 0)) s3 s4 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  have e5 : ExecWithin (B := .standard) w (.op (.const (wReg r 30) 0)) s4 s5 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let MemOK (s : Data (r + 64)) : Prop :=
    (∀ addr, baseScr ≤ addr → addr < baseScr + n → s.mem addr = x.mem addr) ∧
    (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 3 * (a * n) →
      s.mem addr = x.mem addr) ∧
    (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
      s.mem addr = x.mem addr) ∧
    (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → s.mem addr = x.mem addr)
  let StOK (st : (Fin p × Fin p × Fin p) × ℕ) (s : Data (r + 64)) : Prop :=
    (∀ l : Fin 42, ¬ (30 ≤ l.val ∧ l.val ≤ 36) → s.regs (wReg r l) = x.regs (wReg r l)) ∧
    s.regs (wReg r 33) = st.2 ∧ s.regs (wReg r 34) = st.1.1.val ∧
    s.regs (wReg r 35) = st.1.2.1.val ∧ s.regs (wReg r 36) = st.1.2.2.val ∧ MemOK s
  have htake_succ : ∀ (k : ℕ) (hk : k < p),
      (List.finRange p).take (k + 1) = (List.finRange p).take k ++ [⟨k, hk⟩] := fun k hk ↦ by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk])]
    simp
  let tStep := bhStepTime T a n chunk K
  let OuterInv : ℕ → Data (r + 64) → Prop := fun α s ↦ StOK (outSt α) s
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := p)
    (T := p * (p * (tStep + 2) + 6) + 4) (index := wReg r 30) (limit := wReg r 20)
    (body := bhOutBody mm) (x := s5) OuterInv
    (fun s hs ↦ (hs.1 20 (by omega)).trans hP_reg)
    (fun s hs hα_lt ↦ by
      set α := s.regs (wReg r 30) with hα_eq
      let αF : Fin p := ⟨α, hα_lt⟩
      let m0 := s.set (wReg r 31) 0
      have hm0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 31) 0)) s m0 1 :=
        execConst (hfit.of_le (Nat.zero_le _))
      let MidInv : ℕ → Data (r + 64) → Prop := fun ha u ↦
        u.regs (wReg r 30) = α ∧ StOK (midSt (outSt α) αF ha) u
      obtain ⟨m, hm_ex, hmP, _⟩ := ExecWithin.loop_count (w := w) (N := p)
        (T := p * (tStep + 2) + 4) (index := wReg r 31) (limit := wReg r 20)
        (body := bhMidBody mm) (x := m0) MidInv
        (fun u hu ↦ (hu.2.1 20 (by omega)).trans hP_reg)
        (fun u hu ha_lt ↦ by
          set ha := u.regs (wReg r 31) with ha_eq
          let haF : Fin p := ⟨ha, ha_lt⟩
          let b0 := u.set (wReg r 32) 0
          have hb0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 32) 0)) u b0 1 :=
            execConst (hfit.of_le (Nat.zero_le _))
          let InnInv : ℕ → Data (r + 64) → Prop := fun hb v ↦
            v.regs (wReg r 30) = α ∧ v.regs (wReg r 31) = ha ∧
            StOK (innSt (midSt (outSt α) αF ha) αF haF hb) v
          obtain ⟨v, hv_ex, hvP, _⟩ := ExecWithin.loop_count (w := w) (N := p) (T := tStep)
            (index := wReg r 32) (limit := wReg r 20) (body := bhStepBody mm) (x := b0) InnInv
            (fun v hv ↦ (hv.2.2.1 20 (by omega)).trans hP_reg)
            (fun v hv hb_lt ↦ by
              set hb := v.regs (wReg r 32) with hb_eq
              let hbF : Fin p := ⟨hb, hb_lt⟩
              have hv_f : WitnessFrame a n baseA baseB baseW baseScr chunk v :=
                hf.of_agree (fun l hl ↦ hv.2.2.1 l (by omega))
              have hv_A : BoolMatAt A baseA v.mem := fun i k ↦ by
                have hnot := fun h ↦ hd.hSA.not_mem_of_mem h (fin_mat_addr_in i k)
                rw [hv.2.2.2.2.2.2.2.2.2.2 _ hnot]; exact hA i k
              have hv_B : BoolMatAt B baseB v.mem := fun k j ↦ by
                have hnot := fun h ↦ hd.hSB.not_mem_of_mem h (fin_mat_addr_in k j)
                rw [hv.2.2.2.2.2.2.2.2.2.2 _ hnot]; exact hB k j
              have hv_U : MaskAt U baseScr v.mem := fun k ↦ by
                rw [hv.2.2.2.2.2.2.2.1 _ (by omega) (by have := k.isLt; omega)]; exact hU k
              have hv_C : MatAt C (baseScr + 2 * n + 2 * (a * n)) v.mem := fun i j ↦ by
                have hin := fin_mat_addr_in (base := baseScr + 2 * n + 2 * (a * n)) i j
                rw [hv.2.2.2.2.2.2.2.2.1 _ (by omega) (by omega)]; exact hC i j
              have hv_Act : ActiveAt active (baseScr + 2 * n + 5 * (a * n)) v.mem := fun i j ↦ by
                have hin := fin_mat_addr_in (base := baseScr + 2 * n + 5 * (a * n)) i j
                rw [hv.2.2.2.2.2.2.2.2.2.1 _ (by omega) (by omega)]; exact hAct i j
              obtain ⟨q9, hq9_ex, hq9_30, hq9_31, hq9_32, hq9_33, hq9_34, hq9_35, hq9_36,
                hq9_fr, hq9_U, hq9_C, hq9_Act, hq9_out⟩ :=
                bhStepBody_spec mm hn hK_eq hp_eq hchunk1 hchunk_le A B U C hC_bd active
                  baseA baseB baseW baseScr hd hfit hα_lt ha_lt hb_lt hv_f
                  ((hv.2.2.1 19 (by omega)).trans hK_reg) ((hv.2.2.1 20 (by omega)).trans hP_reg)
                  hv.1 hv.2.1 hb_eq.symm hv_A hv_B hv_U hv_C hv_Act
              set stCur := innSt (midSt (outSt α) αF ha) αF haF hb
              set stNext := upd stCur (αF, haF, hbF)
              have hst_succ : innSt (midSt (outSt α) αF ha) αF haF (hb + 1) = stNext := by
                simp only [innSt, htake_succ hb hb_lt, List.foldl_append, List.foldl_cons,
                  List.foldl_nil, stCur, stNext, hbF]
              refine ⟨q9, hq9_ex,
                ⟨hq9_30, hq9_31, fun l hl ↦ (hq9_fr l hl).trans (hv.2.2.1 l hl), ?_, ?_, ?_, ?_,
                  ⟨fun addr hlo hhi ↦ (hq9_U addr hlo hhi).trans
                      (hv.2.2.2.2.2.2.2.1 addr hlo hhi),
                    fun addr hlo hhi ↦ (hq9_C addr hlo hhi).trans
                      (hv.2.2.2.2.2.2.2.2.1 addr hlo hhi),
                    fun addr hlo hhi ↦ (hq9_Act addr hlo hhi).trans
                      (hv.2.2.2.2.2.2.2.2.2.1 addr hlo hhi),
                    fun addr hsc ↦ (hq9_out addr hsc).trans
                      (hv.2.2.2.2.2.2.2.2.2.2 addr hsc)⟩⟩, hq9_32⟩
              · rw [hst_succ, hq9_33, hv.2.2.2.1]; dsimp only [stNext, upd, sc, αF, haF, hbF]
                split_ifs <;> rfl
              · rw [hst_succ, hq9_34, hv.2.2.2.1, hv.2.2.2.2.1]
                dsimp only [stNext, upd, sc, αF, haF, hbF]; split_ifs <;> rfl
              · rw [hst_succ, hq9_35, hv.2.2.2.1, hv.2.2.2.2.2.1]
                dsimp only [stNext, upd, sc, αF, haF, hbF]; split_ifs <;> rfl
              · rw [hst_succ, hq9_36, hv.2.2.2.1, hv.2.2.2.2.2.2.1]
                dsimp only [stNext, upd, sc, αF, haF, hbF]; split_ifs <;> rfl)
            (by simp [b0])
            ⟨by simp [b0, wReg_eq_iff, hu.1], by simp [b0, wReg_eq_iff, ha_eq.symm],
              fun l hl ↦ by
                have hn32 : wReg r l ≠ wReg r 32 := fun h ↦ by
                  have := congrArg Fin.val (wReg_eq_iff.mp h); omega
                simp only [b0, Data.set_regs, Function.update_of_ne hn32]; exact hu.2.1 l hl,
              by simpa [innSt, b0, wReg_eq_iff] using hu.2.2.1,
              by simpa [innSt, b0, wReg_eq_iff] using hu.2.2.2.1,
              by simpa [innSt, b0, wReg_eq_iff] using hu.2.2.2.2.1,
              by simpa [innSt, b0, wReg_eq_iff] using hu.2.2.2.2.2.1,
              hu.2.2.2.2.2.2⟩
          let v1 := v.set (wReg r 31) (ha + 1)
          have hv1_ex : ExecWithin (B := .standard) w
              (.op (.bin .add (wReg r 31) (wReg r 31) (wReg r 17))) v v1 1 :=
            execBin (by
              rw [BinOp.eval, hvP.2.1, (hvP.2.2.1 17 (by omega)).trans hf.hOne])
              (fits_witness_small hfit (by omega))
          have hv_ex' : ExecWithin w (.loop (.lt (wReg r 32) (wReg r 20)) (bhStepBody mm))
              b0 v (p * (tStep + 2) + 2) := by
            have h0 : b0.regs (wReg r 32) = 0 := by simp [b0]
            exact hv_ex.mono (by rw [h0, Nat.sub_zero])
          have hmid_succ : midSt (outSt α) αF (ha + 1) =
              innSt (midSt (outSt α) αF ha) αF haF p := by
            simp only [midSt, htake_succ ha ha_lt, List.foldl_append, List.foldl_cons,
              List.foldl_nil, haF]
          refine ⟨v1, (hb0_ex.seq (hv_ex'.seq hv1_ex)).mono (by omega),
            ⟨by simp [v1, wReg_eq_iff, hvP.1],
              fun l hl ↦ by
                have hn31 : wReg r l ≠ wReg r 31 := fun h ↦ by
                  have := congrArg Fin.val (wReg_eq_iff.mp h); omega
                simp only [v1, Data.set_regs, Function.update_of_ne hn31]; exact hvP.2.2.1 l hl,
              by simpa [v1, wReg_eq_iff, hmid_succ] using hvP.2.2.2.1,
              by simpa [v1, wReg_eq_iff, hmid_succ] using hvP.2.2.2.2.1,
              by simpa [v1, wReg_eq_iff, hmid_succ] using hvP.2.2.2.2.2.1,
              by simpa [v1, wReg_eq_iff, hmid_succ] using hvP.2.2.2.2.2.2.1,
              hvP.2.2.2.2.2.2.2⟩, by simp [v1]⟩)
        (by simp [m0])
        ⟨by simp [m0, wReg_eq_iff, hα_eq.symm],
          fun l hl ↦ by
            have hn31 : wReg r l ≠ wReg r 31 := fun h ↦ by
              have := congrArg Fin.val (wReg_eq_iff.mp h); omega
            simp only [m0, Data.set_regs, Function.update_of_ne hn31]; exact hs.1 l hl,
          by simpa [midSt, m0, wReg_eq_iff] using hs.2.1,
          by simpa [midSt, m0, wReg_eq_iff] using hs.2.2.1,
          by simpa [midSt, m0, wReg_eq_iff] using hs.2.2.2.1,
          by simpa [midSt, m0, wReg_eq_iff] using hs.2.2.2.2.1,
          hs.2.2.2.2.2⟩
      let m1 := m.set (wReg r 30) (α + 1)
      have hm1_ex : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 30) (wReg r 30) (wReg r 17))) m m1 1 :=
        execBin (by
          rw [BinOp.eval, hmP.1, (hmP.2.1 17 (by omega)).trans hf.hOne])
          (fits_witness_small hfit (by omega))
      have hm_ex' : ExecWithin w (.loop (.lt (wReg r 31) (wReg r 20)) (bhMidBody mm))
          m0 m (p * (p * (tStep + 2) + 6) + 2) := by
        have h0 : m0.regs (wReg r 31) = 0 := by simp [m0]
        have h42 : p * (tStep + 2) + 4 + 2 = p * (tStep + 2) + 6 := by omega
        exact hm_ex.mono (by rw [h0, Nat.sub_zero, h42])
      have hout_succ : outSt (α + 1) = midSt (outSt α) αF p := by
        simp only [outSt, htake_succ α hα_lt, List.foldl_append, List.foldl_cons,
          List.foldl_nil, αF]
      refine ⟨m1, (hm0_ex.seq (hm_ex'.seq hm1_ex)).mono (by omega),
        ⟨fun l hl ↦ by
            have hn30 : wReg r l ≠ wReg r 30 := fun h ↦ by
              have := congrArg Fin.val (wReg_eq_iff.mp h); omega
            simp only [m1, Data.set_regs, Function.update_of_ne hn30]; exact hmP.2.1 l hl,
          by simpa [m1, wReg_eq_iff, hout_succ] using hmP.2.2.1,
          by simpa [m1, wReg_eq_iff, hout_succ] using hmP.2.2.2.1,
          by simpa [m1, wReg_eq_iff, hout_succ] using hmP.2.2.2.2.1,
          by simpa [m1, wReg_eq_iff, hout_succ] using hmP.2.2.2.2.2.1,
          hmP.2.2.2.2.2.2⟩, by simp [m1]⟩)
    (by simp [s5])
    ⟨fun l hl ↦ by
        have hn30 : wReg r l ≠ wReg r 30 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h); omega
        have hn36 : wReg r l ≠ wReg r 36 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h); omega
        have hn35 : wReg r l ≠ wReg r 35 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h); omega
        have hn34 : wReg r l ≠ wReg r 34 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h); omega
        have hn33 : wReg r l ≠ wReg r 33 := fun h ↦ by
          have := congrArg Fin.val (wReg_eq_iff.mp h); omega
        simp only [s5, s4, s3, s2, s1, Data.set_regs, Function.update_of_ne hn30,
          Function.update_of_ne hn36, Function.update_of_ne hn35, Function.update_of_ne hn34,
          Function.update_of_ne hn33],
      by simp [outSt, s5, s4, s3, s2, s1, wReg_eq_iff],
      by simp [outSt, zero3, s5, s4, s3, s2, wReg_eq_iff],
      by simp [outSt, zero3, s5, s4, s3, wReg_eq_iff],
      by simp [outSt, zero3, s5, s4, wReg_eq_iff],
      ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  have hout_eq : (outSt p).1 = bestHalvingIdx A B p K hp_pos U C active := by
    have htake_all : (List.finRange p).take p = List.finRange p :=
      List.take_of_length_le (by simp)
    have hflat : outSt p = (halvingTriples p).foldl upd (zero3, 0) := by
      simp only [outSt, midSt, innSt, htake_all, halvingTriples_eq_flatMap, List.foldl_flatMap,
        List.foldl_map]
    rw [hflat]
    have hhead : ∃ tl, halvingTriples p = zero3 :: tl := by
      have hfr : ∃ rest, List.finRange p = ⟨0, hp_pos⟩ :: rest := by
        cases h : List.finRange p with
        | nil => have := congrArg List.length h; simp at this; omega
        | cons hd tl =>
          refine ⟨tl, ?_⟩
          have h0 : (List.finRange p)[0]'(by simp [hp_pos]) = ⟨0, hp_pos⟩ := by simp
          simp only [h, List.getElem_cons_zero] at h0
          rw [h0]
      obtain ⟨rest, hrest⟩ := hfr
      have htri : halvingTriples p = zero3 ::
          (rest.map fun b ↦ (⟨0, hp_pos⟩, ⟨0, hp_pos⟩, b)) ++
          (rest.flatMap fun a' ↦ (List.finRange p).map fun b ↦ (⟨0, hp_pos⟩, a', b)) ++
          (rest.flatMap fun α' ↦ (List.finRange p).flatMap fun a' ↦
            (List.finRange p).map fun b ↦ (α', a', b)) := by
        simp only [halvingTriples_eq_flatMap, hrest, List.flatMap_cons, List.map_cons,
          List.cons_append, List.append_assoc, zero3]
      exact ⟨_, by simpa [List.cons_append] using htri⟩
    obtain ⟨tl, htl⟩ := hhead
    rw [htl]
    have hfold := foldl_argmax_track sc zero3 tl
    simp only [upd] at hfold ⊢
    rw [hfold, ← htl]
    rfl
  refine ⟨z, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hz_ex))))).mono ?_,
    hzP.2.2.1.trans (congrArg (fun b ↦ b.1.val) hout_eq),
    hzP.2.2.2.1.trans (congrArg (fun b ↦ b.2.1.val) hout_eq),
    hzP.2.2.2.2.1.trans (congrArg (fun b ↦ b.2.2.val) hout_eq),
    hzP.1, hzP.2.2.2.2.2.1, hzP.2.2.2.2.2.2.1, hzP.2.2.2.2.2.2.2.1, hzP.2.2.2.2.2.2.2.2⟩
  have h0 : s5.regs (wReg r 30) = 0 := by simp [s5]
  have h42 : p * (p * (tStep + 2) + 6) + 4 + 2 = p * (p * (tStep + 2) + 6) + 6 := by omega
  rw [h0, Nat.sub_zero, h42]
  unfold bestHalvingTime; dsimp only [tStep]; omega

/-- Polylogarithmic bound on `bestHalvingTime` in terms of `M * K ^ 13`. -/
theorem bestHalvingTime_le_polylog {T : ℕ → ℕ} {a n chunk p K M : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (hp1 : 1 ≤ p) (han : a * n ≤ M) (ha : a ≤ M) (hn_le : n ≤ M)
    (hchT : (a + chunk - 1) / chunk * (T n + 14) ≤ 15 * M) (hp_le : p ≤ 2 ^ 12 * K ^ 4) :
    bestHalvingTime T a n chunk p K ≤ 2 ^ 45 * (M * K ^ 13) := by
  have hM_le_MK : M ≤ M * K := Nat.le_mul_of_pos_right M hK1
  have hnK_le : n * K ≤ M * K := Nat.mul_le_mul_right K hn_le
  have hMK1 : 1 ≤ M * K := Nat.mul_pos hM1 hK1
  have ha13 : a * (n * 13 + 8) ≤ 21 * M := by
    have : a * (n * 13 + 8) = 13 * (a * n) + 8 * a := by ring
    omega
  have hbhStep : bhStepTime T a n chunk K + 2 ≤ 200 * (M * K) := by
    unfold bhStepTime
    have h1 : n * (K * 11 + 33) ≤ 44 * (M * K) := by
      have : n * (K * 11 + 33) = 11 * (n * K) + 33 * n := by ring
      omega
    omega
  unfold bestHalvingTime
  have hp3 : p * p * p ≤ 2 ^ 36 * K ^ 12 := by
    calc p * p * p ≤ (2 ^ 12 * K ^ 4) * (2 ^ 12 * K ^ 4) * (2 ^ 12 * K ^ 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp_le hp_le) hp_le
      _ = 2 ^ 36 * K ^ 12 := by ring
  have h1 : p * (bhStepTime T a n chunk K + 2) + 6 ≤ 206 * (M * (p * K)) := by
    have hm := Nat.mul_le_mul_left p hbhStep
    have hpos : 1 ≤ M * (p * K) := Nat.mul_pos hM1 (Nat.mul_pos hp1 hK1)
    have heq : p * (200 * (M * K)) = 200 * (M * (p * K)) := by ring
    omega
  have h2 : p * (p * (bhStepTime T a n chunk K + 2) + 6) + 6 ≤ 212 * (M * (p * p * K)) := by
    have hm := Nat.mul_le_mul_left p h1
    have hpos : 1 ≤ M * (p * p * K) := Nat.mul_pos hM1 (Nat.mul_pos (Nat.mul_pos hp1 hp1) hK1)
    have heq : p * (206 * (M * (p * K))) = 206 * (M * (p * p * K)) := by ring
    omega
  have h3 : p * (p * (p * (bhStepTime T a n chunk K + 2) + 6) + 6) + 8 ≤
      220 * (M * (p * p * p * K)) := by
    have hm := Nat.mul_le_mul_left p h2
    have hpos : 1 ≤ M * (p * p * p * K) :=
      Nat.mul_pos hM1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1 hp1) hp1) hK1)
    have heq : p * (212 * (M * (p * p * K))) = 212 * (M * (p * p * p * K)) := by ring
    omega
  calc p * (p * (p * (bhStepTime T a n chunk K + 2) + 6) + 6) + 8
      ≤ 220 * (M * ((2 ^ 36 * K ^ 12) * K)) :=
        le_trans h3 (Nat.mul_le_mul_left 220 (Nat.mul_le_mul_left M (Nat.mul_le_mul_right K hp3)))
    _ = (220 * 2 ^ 36) * (M * K ^ 13) := by ring
    _ ≤ 2 ^ 45 * (M * K ^ 13) := Nat.mul_le_mul_right _ (by norm_num)

end BestHalving


end Papers.arxiv_2606_25612
