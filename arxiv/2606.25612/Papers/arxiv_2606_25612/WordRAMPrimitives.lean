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

public import Papers.arxiv_2606_25612.WordRAMModel
public import Papers.arxiv_2606_25612.WitnessPrimitives
public import CslibFrontier.Computability.WordRAM.Call
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Word-RAM Step Helpers, Row-Splitting Wrapper, and Arithmetic Primitives

This file collects reusable `Cslib.WordRAM.Code .standard` subroutines and single-step execution
lemmas shared by the deterministic Word-RAM witness algorithm (**Theorem 1.2**) and the Word-RAM
`Direachability` and general-graph multi-source reachability algorithms (**Lemma 2.2** and
**Theorem 1.1**):

* single-step `ExecWithin` wrappers (`execConst`, `execCopy`, `execLoad`, `execStore`, `execBin`)
  and `Code.rename` preservation of `IsRandFree` and `¬ ReadsWidth`;
* `splitMatMulCode`: row-splitting wrapper around any `RectMatMulSubroutine σ T r`;
* `log2Code`: integer binary logarithm `Nat.log 2 m` in `O(log m)` instructions;
* `isPrimeCode` and `findPrimeCode`: deterministic Bertrand-range prime finder computing
  `findPrime m` in `O(m²)` instructions with zero memory accesses;
* `polyEvalModCode` and `halvingBitCode`: register-only `O(r)` forward evaluation of `polyEvalMod`
  and `halvingBit` with zero memory accesses.

## Main definitions

* `Papers.arxiv_2606_25612.splitMatMulCode`
* `Papers.arxiv_2606_25612.log2Code`
* `Papers.arxiv_2606_25612.isPrimeCode`, `Papers.arxiv_2606_25612.findPrimeCode`
* `Papers.arxiv_2606_25612.polyEvalModCode`, `Papers.arxiv_2606_25612.halvingBitCode`

## Main results

* `Papers.arxiv_2606_25612.splitMatMulCode_spec`
* `Papers.arxiv_2606_25612.log2Code_spec`
* `Papers.arxiv_2606_25612.isPrimeCode_spec`, `Papers.arxiv_2606_25612.findPrimeCode_spec`
* `Papers.arxiv_2606_25612.polyEvalModCode_spec`,
  `Papers.arxiv_2606_25612.halvingBitCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### `Code.rename` hygiene and single-step `ExecWithin` helpers -/

theorem isRandFree_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r')
    {c : Code B r} (h : c.IsRandFree) : (c.rename f).IsRandFree := by
  induction c with
  | op _ => trivial
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih => exact ih h
  | rand _ _ => exact h

theorem not_readsWidth_rename {B : Basis} {r r' : ℕ} (f : Fin r → Fin r')
    {c : Code B r} (h : ¬ c.ReadsWidth) : ¬ (c.rename f).ReadsWidth := by
  induction c with
  | op o =>
    cases o with
    | alu g d args => simpa [Code.ReadsWidth, Code.rename, Op.rename, Op.ReadsWidth] using h
    | const _ _ | copy _ _ | load _ _ | store _ _ => exact h
  | seq _ _ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact ih₁ (fun h' ↦ h (Or.inl h')) h1
    · exact ih₂ (fun h' ↦ h (Or.inr h')) h2
  | branch _ _ _ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact ih₁ (fun h' ↦ h (Or.inl h')) h1
    · exact ih₂ (fun h' ↦ h (Or.inr h')) h2
  | loop _ _ ih => exact ih h
  | rand _ _ => exact h

theorem execConst {r w : ℕ} {d : Fin r} {v : ℕ} {x : Data r} (hf : Fits w v) :
    ExecWithin (B := .standard) w (.op (.const d v)) x (x.set d v) 1 :=
  (Exec.const hf).within

theorem execCopy {r w : ℕ} {d s : Fin r} {v : ℕ} {x : Data r} (hv : x.regs s = v) :
    ExecWithin (B := .standard) w (.op (.copy d s)) x (x.set d v) 1 := by
  have h := (Exec.copy (B := .standard) (w := w) (d := d) (s := s) (x := x)).within
  rwa [hv] at h

theorem execLoad {r w : ℕ} {d a : Fin r} {addr v : ℕ} {x : Data r}
    (ha : x.regs a = addr) (hv : x.mem addr = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  have h := (Exec.load (B := .standard) (w := w) (d := d) (a := a) (x := x)).within
  rwa [ha, hv] at h

theorem execStore {r w : ℕ} {a s : Fin r} {addr v : ℕ} {x : Data r}
    (ha : x.regs a = addr) (hv : x.regs s = v) :
    ExecWithin (B := .standard) w (.op (.store a s)) x (x.write addr v) 1 := by
  have h := (Exec.store (B := .standard) (w := w) (a := a) (s := s) (x := x)).within
  rwa [ha, hv] at h

theorem execBin {r w : ℕ} {f : BinOp} {d i j : Fin r} {v : ℕ} {x : Data r}
    (hv : f.eval (x.regs i) (x.regs j) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin f d i j)) x (x.set d v) 1 := by
  have h := (Exec.bin (w := w) (f := f) (d := d) (i := i) (j := j) (x := x) (by rwa [hv])).within
  rwa [hv] at h

/-! ### Row-splitting Word-RAM wrapper (`splitMatMulCode`) -/

section SplitWrapper

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

/-- Caller registers of `splitMatMulCode mm`, strictly above `0 .. r - 1`. -/
@[expose] def sReg (r : ℕ) (k : Fin 12) : Fin (r + 12) := ⟨r + k.val, by omega⟩

private theorem sReg_eq_iff {i j : Fin 12} : sReg r i = sReg r j ↔ i = j := by
  constructor
  · intro heq; ext; have := congrArg Fin.val heq; simp only [sReg] at this; omega
  · rintro rfl; rfl

private theorem sReg_ne {i j : Fin 12} (h : i ≠ j) : sReg r i ≠ sReg r j :=
  fun heq ↦ h (sReg_eq_iff.mp heq)

private def splitMatMulPrep (r : ℕ) (hr : 6 ≤ r) : Code .standard (r + 12) :=
  let sA := sReg r 0
  let sN := sReg r 1
  let sBaseA := sReg r 2
  let sBaseB := sReg r 3
  let sBaseC := sReg r 4
  let sBaseScr := sReg r 5
  let sChunk := sReg r 6
  let sRow := sReg r 7
  let sRem := sReg r 8
  let sCur := sReg r 9
  let sOff := sReg r 10
  let c0 : Fin (r + 12) := ⟨0, by omega⟩
  let c1 : Fin (r + 12) := ⟨1, by omega⟩
  let c2 : Fin (r + 12) := ⟨2, by omega⟩
  let c3 : Fin (r + 12) := ⟨3, by omega⟩
  let c4 : Fin (r + 12) := ⟨4, by omega⟩
  let c5 : Fin (r + 12) := ⟨5, by omega⟩
  ram[
    sRem ← sA - sRow;
    if sRem < sChunk then [ sCur ← sRem ] else [ sCur ← sChunk ];
    sOff ← sRow * sN;
    c0 ← sCur;
    c1 ← sN;
    c2 ← sBaseA + sOff;
    c3 ← sBaseB;
    c4 ← sBaseC + sOff;
    c5 ← sBaseScr
  ]

private def splitMatMulCont (r : ℕ) : Code .standard (r + 12) :=
  let sRow := sReg r 7
  let sCur := sReg r 9
  ram[ sRow ← sRow + sCur ]

/-- One chunk-multiplication step inside `splitMatMulCode mm`. -/
def splitMatMulBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 12) :=
  .seq (splitMatMulPrep r mm.hr)
    (.seq (mm.code.rename (Fin.castAdd 12)) (splitMatMulCont r))

/-- Row-splitting wrapper around any `mm : RectMatMulSubroutine σ T r`: multiplies an arbitrary
`a × n` matrix `A` by an `n × n` matrix `B` in `⌈a / chunk⌉` calls to `mm.code` whenever
`1 ≤ chunk ≤ ⌈n^σ⌉`. -/
def splitMatMulCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 12) :=
  let sA := sReg r 0
  let sRow := sReg r 7
  ram[
    sRow ← #0;
    while sRow < sA do [ ⟪splitMatMulBody mm⟫ ]
  ]

theorem isRandFree_splitMatMulCode (mm : RectMatMulSubroutine σ T r) :
    (splitMatMulCode mm).IsRandFree := by
  simp only [splitMatMulCode, splitMatMulBody, splitMatMulPrep, splitMatMulCont,
    Code.IsRandFree, true_and, and_true]
  exact isRandFree_rename (Fin.castAdd 12) mm.randFree

theorem not_readsWidth_splitMatMulCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (splitMatMulCode mm).ReadsWidth := by
  have hne := not_readsWidth_rename (Fin.castAdd 12) mm.widthBlind
  simp [splitMatMulCode, splitMatMulBody, splitMatMulPrep, splitMatMulCont,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, hne]

/-- Specification of `splitMatMulCode mm`: multiplies any `a × n` matrix `A` by any `n × n` matrix
`B` (entries `≤ n`) in `((a + chunk - 1) / chunk) * (T n + 14) + 3` instructions whenever
`1 ≤ chunk ≤ ⌈n^σ⌉`, preserving caller registers `sReg r 0 .. sReg r 6` and memory outside
`[baseC, baseC + a * n) ∪ [baseScr, baseScr + mm.scratch n)`. -/
theorem splitMatMulCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w : ℕ} (hn : 1 ≤ n)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (hA_bd : ∀ i k, A i k ≤ n) (hB_bd : ∀ k j, B k j ≤ n)
    (baseA baseB baseC baseScr : ℕ)
    (hdCA : DisjointRange baseC (a * n) baseA (a * n))
    (hdCB : DisjointRange baseC (a * n) baseB (n * n))
    (hdSA : DisjointRange baseScr (mm.scratch n) baseA (a * n))
    (hdSB : DisjointRange baseScr (mm.scratch n) baseB (n * n))
    (hdSC : DisjointRange baseScr (mm.scratch n) baseC (a * n))
    (hfit : Fits w (max (max (baseA + a * n) (baseB + n * n))
      (max (baseC + a * n) (baseScr + mm.scratch n)) + n ^ 3 + 16))
    {x : Data (r + 12)}
    (hA_reg : x.regs (sReg r 0) = a) (hN_reg : x.regs (sReg r 1) = n)
    (hbA_reg : x.regs (sReg r 2) = baseA) (hbB_reg : x.regs (sReg r 3) = baseB)
    (hbC_reg : x.regs (sReg r 4) = baseC) (hbS_reg : x.regs (sReg r 5) = baseScr)
    (hch_reg : x.regs (sReg r 6) = chunk)
    (hMatA : MatAt A baseA x.mem) (hMatB : MatAt B baseB x.mem) :
    ∃ y : Data (r + 12),
      ExecWithin w (splitMatMulCode mm) x y
        (((a + chunk - 1) / chunk) * (T n + 14) + 3) ∧
      MatAt (A * B) baseC y.mem ∧
      (∀ k : Fin 7, y.regs (sReg r ⟨k.val, by omega⟩) = x.regs (sReg r ⟨k.val, by omega⟩)) ∧
      ∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + mm.scratch n) →
        y.mem addr = x.mem addr := by
  have hfit0 : Fits w 0 := hfit.of_le (Nat.zero_le _)
  let sA := sReg r 0
  let sN := sReg r 1
  let sBaseA := sReg r 2
  let sBaseB := sReg r 3
  let sBaseC := sReg r 4
  let sBaseScr := sReg r 5
  let sChunk := sReg r 6
  let sRow := sReg r 7
  let sRem := sReg r 8
  let sCur := sReg r 9
  let sOff := sReg r 10
  let s0 := x.set sRow 0
  have hs0_ex : ExecWithin (B := .standard) w (ram[ sRow ← #0 ]) x s0 1 := execConst hfit0
  let Inv : Data (r + 12) → Prop := fun s ↦
    s.regs sA = a ∧ s.regs sN = n ∧
    s.regs sBaseA = baseA ∧ s.regs sBaseB = baseB ∧
    s.regs sBaseC = baseC ∧ s.regs sBaseScr = baseScr ∧
    s.regs sChunk = chunk ∧ s.regs sRow ≤ a ∧
    (∀ i : Fin a, i.val < s.regs sRow → ∀ j : Fin n,
      s.mem (baseC + i.val * n + j.val) = (A * B) i j) ∧
    (∀ addr, ¬ (baseC ≤ addr ∧ addr < baseC + a * n) →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + mm.scratch n) →
      s.mem addr = x.mem addr)
  let meas : Data (r + 12) → ℕ := fun s ↦ (a - s.regs sRow + chunk - 1) / chunk
  have hstep : ∀ s : Data (r + 12), Inv s → Cond.Holds (.lt sRow sA) s →
      ∃ t : Data (r + 12),
        ExecWithin w (splitMatMulBody mm) s t (T n + 12) ∧ Inv t ∧ meas t < meas s := by
    intro s hs hcond
    have hrow_lt : s.regs sRow < a := by simpa [Cond.holds_lt, hs.1] using hcond
    set row := s.regs sRow with hrow_eq
    set rem := a - row
    set cur := min rem chunk
    have hcur1 : 1 ≤ cur := by omega
    have hcur_le_chunk : cur ≤ chunk := min_le_right _ _
    have hcur_le_ceil : cur ≤ Nat.ceil ((n : ℝ) ^ σ) := le_trans hcur_le_chunk hchunk_le
    have hrow_cur_le : row + cur ≤ a := by omega
    have hmaxA : baseA + a * n ≤ max (max (baseA + a * n) (baseB + n * n))
        (max (baseC + a * n) (baseScr + mm.scratch n)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hmaxC : baseC + a * n ≤ max (max (baseA + a * n) (baseB + n * n))
        (max (baseC + a * n) (baseScr + mm.scratch n)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have ha_le_an : a ≤ a * n := Nat.le_mul_of_pos_right a hn
    have hrow_n : row * n ≤ a * n := Nat.mul_le_mul_right n (le_of_lt hrow_lt)
    have hfit_rem : Fits w rem := hfit.of_le (by omega)
    have hfit_off : Fits w (row * n) := hfit.of_le (by omega)
    have hfit_bA' : Fits w (baseA + row * n) := hfit.of_le (by omega)
    have hfit_bC' : Fits w (baseC + row * n) := hfit.of_le (by omega)
    have hfit_row' : Fits w (row + cur) := hfit.of_le (by omega)
    let cReg (j : Fin 6) : Fin (r + 12) := ⟨j.val, by have := mm.hr; omega⟩
    let c0 := cReg 0
    let c1 := cReg 1
    let c2 := cReg 2
    let c3 := cReg 3
    let c4 := cReg 4
    let c5 := cReg 5
    let s1a := s.set sRem rem
    let s1b := s1a.set sCur cur
    let s1c := s1b.set sOff (row * n)
    let s1d := s1c.set c0 cur
    let s1e := s1d.set c1 n
    let s1f := s1e.set c2 (baseA + row * n)
    let s1g := s1f.set c3 baseB
    let s1h := s1g.set c4 (baseC + row * n)
    let s1 := s1h.set c5 baseScr
    have hne_cs : ∀ (j : Fin 6) (k : Fin 12), cReg j ≠ sReg r k := by
      intro j k heq
      have := congrArg Fin.val heq
      simp only [cReg, sReg] at this
      have := mm.hr; omega
    have hprep_ex : ExecWithin w (splitMatMulPrep r mm.hr) s s1 11 := by
      dsimp only [splitMatMulPrep]
      have hp1 : ExecWithin (B := .standard) w (ram[ sRem ← sA - sRow ]) s s1a 1 :=
        execBin (by simp [BinOp.eval, hs.1, hrow_eq.symm, rem]) hfit_rem
      have hp2 : ExecWithin (B := .standard) w
          (ram[ if sRem < sChunk then [ sCur ← sRem ] else [ sCur ← sChunk ] ]) s1a s1b 3 := by
        have hch1a : s1a.regs sChunk = chunk := by
          simp [s1a, sChunk, sRem, sReg_eq_iff, hs.2.2.2.2.2.2.1]
        by_cases hrc : rem < chunk
        · have hcur_eq : cur = rem := Nat.min_eq_left (le_of_lt hrc)
          refine (ExecWithin.branch_pos (T := 1) ?_ ?_).mono (by omega)
          · simp [Cond.holds_lt, hch1a, s1a, hrc]
          · exact execCopy (by simp [s1a, hcur_eq])
        · have hcur_eq : cur = chunk := Nat.min_eq_right (by omega)
          refine (ExecWithin.branch_neg (T := 1) ?_ ?_).mono (by omega)
          · simp [Cond.holds_lt, hch1a, s1a, hrc]
          · exact execCopy (by rw [hch1a, hcur_eq])
      have hp3 : ExecWithin (B := .standard) w (ram[ sOff ← sRow * sN ]) s1b s1c 1 := by
        have hr1 : s1b.regs sRow = row := by
          simp [s1b, s1a, sRow, sCur, sRem, sReg_eq_iff, hrow_eq.symm]
        have hr2 : s1b.regs sN = n := by
          simp [s1b, s1a, sN, sCur, sRem, sReg_eq_iff, hs.2.1]
        exact execBin (by simp [BinOp.eval, hr1, hr2]) hfit_off
      have hp4 : ExecWithin (B := .standard) w (ram[ c0 ← sCur ]) s1c s1d 1 :=
        execCopy (by simp [s1c, s1b, sCur, sOff, sReg_eq_iff])
      have hp5 : ExecWithin (B := .standard) w (ram[ c1 ← sN ]) s1d s1e 1 :=
        execCopy (by
          simp only [s1d, c0, sN, Data.set_regs, Function.update_of_ne (hne_cs 0 1).symm]
          have hN' : s.regs (sReg r 1) = n := hs.2.1
          simp [s1c, s1b, s1a, sOff, sCur, sRem, sReg_eq_iff, hN'])
      have hp6 : ExecWithin (B := .standard) w (ram[ c2 ← sBaseA + sOff ]) s1e s1f 1 := by
        have hr1 : s1e.regs sBaseA = baseA := by
          simp only [s1e, s1d, c1, c0, sBaseA, Data.set_regs,
            Function.update_of_ne (hne_cs 1 2).symm, Function.update_of_ne (hne_cs 0 2).symm]
          have hA' : s.regs (sReg r 2) = baseA := hs.2.2.1
          simp [s1c, s1b, s1a, sOff, sCur, sRem, sReg_eq_iff, hA']
        have hr2 : s1e.regs sOff = row * n := by
          simp only [s1e, s1d, s1c, c1, c0, sOff, Data.set_regs,
            Function.update_of_ne (hne_cs 1 10).symm, Function.update_of_ne (hne_cs 0 10).symm,
            Function.update_self]
        exact execBin (by simp [BinOp.eval, hr1, hr2]) hfit_bA'
      have hp7 : ExecWithin (B := .standard) w (ram[ c3 ← sBaseB ]) s1f s1g 1 :=
        execCopy (by
          simp only [s1f, s1e, s1d, c2, c1, c0, sBaseB, Data.set_regs,
            Function.update_of_ne (hne_cs 2 3).symm, Function.update_of_ne (hne_cs 1 3).symm,
            Function.update_of_ne (hne_cs 0 3).symm]
          have hB' : s.regs (sReg r 3) = baseB := hs.2.2.2.1
          simp [s1c, s1b, s1a, sOff, sCur, sRem, sReg_eq_iff, hB'])
      have hp8 : ExecWithin (B := .standard) w (ram[ c4 ← sBaseC + sOff ]) s1g s1h 1 := by
        have hr1 : s1g.regs sBaseC = baseC := by
          simp only [s1g, s1f, s1e, s1d, c3, c2, c1, c0, sBaseC, Data.set_regs,
            Function.update_of_ne (hne_cs 3 4).symm, Function.update_of_ne (hne_cs 2 4).symm,
            Function.update_of_ne (hne_cs 1 4).symm, Function.update_of_ne (hne_cs 0 4).symm]
          have hC' : s.regs (sReg r 4) = baseC := hs.2.2.2.2.1
          simp [s1c, s1b, s1a, sOff, sCur, sRem, sReg_eq_iff, hC']
        have hr2 : s1g.regs sOff = row * n := by
          simp only [s1g, s1f, s1e, s1d, s1c, c3, c2, c1, c0, sOff, Data.set_regs,
            Function.update_of_ne (hne_cs 3 10).symm, Function.update_of_ne (hne_cs 2 10).symm,
            Function.update_of_ne (hne_cs 1 10).symm, Function.update_of_ne (hne_cs 0 10).symm,
            Function.update_self]
        exact execBin (by simp [BinOp.eval, hr1, hr2]) hfit_bC'
      have hp9 : ExecWithin (B := .standard) w (ram[ c5 ← sBaseScr ]) s1h s1 1 :=
        execCopy (by
          simp only [s1h, s1g, s1f, s1e, s1d, c4, c3, c2, c1, c0, sBaseScr, Data.set_regs,
            Function.update_of_ne (hne_cs 4 5).symm, Function.update_of_ne (hne_cs 3 5).symm,
            Function.update_of_ne (hne_cs 2 5).symm, Function.update_of_ne (hne_cs 1 5).symm,
            Function.update_of_ne (hne_cs 0 5).symm]
          have hS' : s.regs (sReg r 5) = baseScr := hs.2.2.2.2.2.1
          simp [s1c, s1b, s1a, sOff, sCur, sRem, sReg_eq_iff, hS'])
      exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq
        (hp7.seq (hp8.seq hp9)))))))).mono (by omega)
    let Achunk : Matrix (Fin cur) (Fin n) ℕ := Matrix.of fun i k ↦ A ⟨row + i.val, by omega⟩ k
    have hMatA_s : MatAt Achunk (baseA + row * n) s1.mem := by
      intro i k
      simp only [s1, s1h, s1g, s1f, s1e, s1d, s1c, s1b, s1a, Data.set_mem, Achunk, Matrix.of_apply]
      have haddr : baseA + row * n + i.val * n + k.val = baseA + (row + i.val) * n + k.val := by
        ring
      rw [haddr]
      have hmemA : baseA ≤ baseA + (row + i.val) * n + k.val ∧
          baseA + (row + i.val) * n + k.val < baseA + a * n := by
        have hmul : (row + i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n (by omega)
        have hadd : (row + i.val) * n + n = (row + i.val + 1) * n := by ring
        have hk := k.isLt
        omega
      rw [hs.2.2.2.2.2.2.2.2.2 _ (hdCA.symm.not_mem_of_mem hmemA) (hdSA.symm.not_mem_of_mem hmemA)]
      exact hMatA ⟨row + i.val, by omega⟩ k
    have hMatB_s : MatAt B baseB s1.mem := by
      intro k j
      simp only [s1, s1h, s1g, s1f, s1e, s1d, s1c, s1b, s1a, Data.set_mem]
      have hmemB : baseB ≤ baseB + k.val * n + j.val ∧
          baseB + k.val * n + j.val < baseB + n * n := by
        have hmul : (k.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n k.isLt
        have hadd : k.val * n + n = (k.val + 1) * n := by ring
        have hj := j.isLt
        omega
      rw [hs.2.2.2.2.2.2.2.2.2 _ (hdCB.symm.not_mem_of_mem hmemB) (hdSB.symm.not_mem_of_mem hmemB)]
      exact hMatB k j
    have hsub_len : row * n + cur * n ≤ a * n := by
      have hmul : (row + cur) * n ≤ a * n := Nat.mul_le_mul_right n hrow_cur_le
      have hadd : row * n + cur * n = (row + cur) * n := by ring
      omega
    have hdCA' : DisjointRange (baseC + row * n) (cur * n) (baseA + row * n) (cur * n) := by
      rcases hdCA with h | h <;> [left; right] <;> omega
    have hdCB' : DisjointRange (baseC + row * n) (cur * n) baseB (n * n) := by
      rcases hdCB with h | h <;> [left; right] <;> omega
    have hdSA' : DisjointRange baseScr (mm.scratch n) (baseA + row * n) (cur * n) := by
      rcases hdSA with h | h <;> [left; right] <;> omega
    have hdSC' : DisjointRange baseScr (mm.scratch n) (baseC + row * n) (cur * n) := by
      rcases hdSC with h | h <;> [left; right] <;> omega
    have hfit' : Fits w (max (max (baseA + row * n + cur * n) (baseB + n * n))
        (max (baseC + row * n + cur * n) (baseScr + mm.scratch n)) + n ^ 3 + 16) :=
      hfit.of_le (by
        have h1 : baseA + row * n + cur * n ≤ baseA + a * n := by omega
        have h2 : baseC + row * n + cur * n ≤ baseC + a * n := by omega
        have h3 := max_le_max_right (baseB + n * n) h1
        have h4 := max_le_max_right (baseScr + mm.scratch n) h2
        have h5 := max_le_max h3 h4
        omega)
    have hcallee := mm.spec hcur1 hn hcur_le_ceil Achunk B
      (fun i k ↦ hA_bd ⟨row + i.val, by omega⟩ k) hB_bd
      (baseA + row * n) baseB (baseC + row * n) baseScr
      hdCA' hdCB' hdSA' hdSB hdSC' hfit'
      (x := s1.comap (Fin.castAdd 12))
      (by simp [s1, s1h, s1g, s1f, s1e, s1d, c0, c1, c2, c3, c4, c5, cReg, Fin.ext_iff])
      (by simp [s1, s1h, s1g, s1f, s1e, c1, c2, c3, c4, c5, cReg, Fin.ext_iff])
      (by simp [s1, s1h, s1g, s1f, c2, c3, c4, c5, cReg, Fin.ext_iff])
      (by simp [s1, s1h, s1g, c3, c4, c5, cReg, Fin.ext_iff])
      (by simp [s1, s1h, c4, c5, cReg, Fin.ext_iff])
      (by simp [s1, c5, cReg])
      hMatA_s hMatB_s
    dsimp only [splitMatMulBody]
    obtain ⟨t, ht_ex, ht_inv, ht_meas⟩ := ExecWithin.call (R := fun t ↦ Inv t ∧ meas t < meas s)
      (tCont := 1) (Fin.castAdd_injective r 12) hprep_ex hcallee
      (fun b ⟨hb_mat, hb_frame⟩ hreg_frame ↦ by
        dsimp only [Data.comap] at hb_mat hb_frame
        have hcaller : ∀ k : Fin 12, b.regs (sReg r k) = s1.regs (sReg r k) := fun k ↦
          hreg_frame (sReg r k) (fun j heq ↦ by
            have := congrArg Fin.val heq
            simp only [Fin.val_castAdd, sReg] at this
            omega)
        have hs1_caller : ∀ k : Fin 12, k.val < 8 → s1.regs (sReg r k) = s.regs (sReg r k) := by
          intro k hk
          have hne10 : sReg r k ≠ sOff := sReg_ne (by intro h; have := congrArg Fin.val h; omega)
          have hne9 : sReg r k ≠ sCur := sReg_ne (by intro h; have := congrArg Fin.val h; omega)
          have hne8 : sReg r k ≠ sRem := sReg_ne (by intro h; have := congrArg Fin.val h; omega)
          simp only [s1, s1h, s1g, s1f, s1e, s1d, s1c, s1b, s1a, c5, c4, c3, c2, c1, c0,
            Data.set_regs,
            Function.update_of_ne (hne_cs 5 k).symm, Function.update_of_ne (hne_cs 4 k).symm,
            Function.update_of_ne (hne_cs 3 k).symm, Function.update_of_ne (hne_cs 2 k).symm,
            Function.update_of_ne (hne_cs 1 k).symm, Function.update_of_ne (hne_cs 0 k).symm,
            Function.update_of_ne hne10, Function.update_of_ne hne9, Function.update_of_ne hne8]
        have hbr7 : b.regs sRow = row := by rw [hcaller 7, hs1_caller 7 (by decide)]
        have hbr9 : b.regs sCur = cur := by
          rw [hcaller 9]
          simp only [s1, s1h, s1g, s1f, s1e, s1d, c5, c4, c3, c2, c1, c0, Data.set_regs,
            Function.update_of_ne (hne_cs 5 9).symm, Function.update_of_ne (hne_cs 4 9).symm,
            Function.update_of_ne (hne_cs 3 9).symm, Function.update_of_ne (hne_cs 2 9).symm,
            Function.update_of_ne (hne_cs 1 9).symm, Function.update_of_ne (hne_cs 0 9).symm]
          simp [s1c, s1b, sCur, sOff, sReg_eq_iff]
        let t := b.set sRow (row + cur)
        have hcont_ex : ExecWithin w (splitMatMulCont r) b t 1 := by
          dsimp only [splitMatMulCont]
          exact execBin (by
            have h7 : b.regs (sReg r 7) = row := hbr7
            have h9 : b.regs (sReg r 9) = cur := hbr9
            simp [BinOp.eval, h7, h9]) hfit_row'
        refine ⟨t, hcont_ex, ?_, ?_⟩
        · have ht_reg : ∀ k : Fin 7, t.regs (sReg r ⟨k.val, by omega⟩) =
              s.regs (sReg r ⟨k.val, by omega⟩) := fun k ↦ by
            have hne7 : sReg r ⟨k.val, by omega⟩ ≠ sRow :=
              sReg_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
            simp only [t, Data.set_regs, Function.update_of_ne hne7,
              hcaller ⟨k.val, by omega⟩, hs1_caller ⟨k.val, by omega⟩ (by dsimp only; omega)]
          refine ⟨(ht_reg 0).trans hs.1, (ht_reg 1).trans hs.2.1,
            (ht_reg 2).trans hs.2.2.1, (ht_reg 3).trans hs.2.2.2.1,
            (ht_reg 4).trans hs.2.2.2.2.1, (ht_reg 5).trans hs.2.2.2.2.2.1,
            (ht_reg 6).trans hs.2.2.2.2.2.2.1,
            by simp [t, hrow_cur_le], fun i hi j ↦ ?_, fun addr hC hS ↦ ?_⟩
          · simp only [t, Data.set_regs, Function.update_self] at hi
            simp only [t, Data.set_mem]
            by_cases hir : i.val < row
            · have hnotC : ¬ (baseC + row * n ≤ baseC + i.val * n + j.val ∧
                  baseC + i.val * n + j.val < baseC + row * n + cur * n) := by
                have hmul : (i.val + 1) * n ≤ row * n := Nat.mul_le_mul_right n hir
                have hadd : i.val * n + n = (i.val + 1) * n := by ring
                have hj := j.isLt
                omega
              have hmemC : baseC ≤ baseC + i.val * n + j.val ∧
                  baseC + i.val * n + j.val < baseC + a * n := by
                have hmul : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
                have hadd : i.val * n + n = (i.val + 1) * n := by ring
                have hj := j.isLt
                omega
              rw [hb_frame _ hnotC (hdSC.symm.not_mem_of_mem hmemC)]
              simp only [s1, s1h, s1g, s1f, s1e, s1d, s1c, s1b, s1a, Data.set_mem]
              exact hs.2.2.2.2.2.2.2.2.1 i hir j
            · let idx : Fin cur := ⟨i.val - row, by omega⟩
              have haddr : baseC + i.val * n + j.val = baseC + row * n + idx.val * n + j.val := by
                have : i.val = row + idx.val := by dsimp only [idx]; omega
                rw [this]; ring
              rw [haddr, hb_mat idx j]
              simp only [Matrix.mul_apply, Achunk, Matrix.of_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hi_eq : (⟨row + idx.val, by omega⟩ : Fin a) = i := by
                ext; dsimp only [idx]; omega
              rw [hi_eq]
          · simp only [t, Data.set_mem]
            rw [hb_frame _ (fun hbad ↦ hC ⟨by omega, by omega⟩) hS]
            simp only [s1, s1h, s1g, s1f, s1e, s1d, s1c, s1b, s1a, Data.set_mem]
            exact hs.2.2.2.2.2.2.2.2.2 addr hC hS
        · dsimp only [meas]
          simp only [t, Data.set_regs, Function.update_self, ← hrow_eq]
          by_cases hrc : rem ≤ chunk
          · have hcur_eq : cur = rem := Nat.min_eq_left hrc
            have hzero : (a - (row + cur) + chunk - 1) / chunk = 0 := by
              have : a - (row + cur) = 0 := by omega
              rw [this]; exact Nat.div_eq_of_lt (by omega)
            have hpos : 1 ≤ (a - row + chunk - 1) / chunk := by
              rw [Nat.le_div_iff_mul_le hchunk1]; omega
            rw [hzero]
            omega
          · have hcur_eq : cur = chunk := Nat.min_eq_right (by omega)
            have hsub : a - row + chunk - 1 = (a - (row + cur) + chunk - 1) + chunk := by omega
            rw [hsub, Nat.add_div_right _ hchunk1]
            omega)
    exact ⟨t, ht_ex.mono (by omega), ht_inv, ht_meas⟩
  have hs0_inv : Inv s0 := by
    refine ⟨by simp [s0, sA, sRow, sReg_eq_iff, hA_reg],
      by simp [s0, sN, sRow, sReg_eq_iff, hN_reg],
      by simp [s0, sBaseA, sRow, sReg_eq_iff, hbA_reg],
      by simp [s0, sBaseB, sRow, sReg_eq_iff, hbB_reg],
      by simp [s0, sBaseC, sRow, sReg_eq_iff, hbC_reg],
      by simp [s0, sBaseScr, sRow, sReg_eq_iff, hbS_reg],
      by simp [s0, sChunk, sRow, sReg_eq_iff, hch_reg],
      by simp [s0], fun _ hi _ ↦ by simp [s0] at hi, fun _ _ _ ↦ rfl⟩
  obtain ⟨y, hy_ex, hy_inv, hy_stop⟩ := ExecWithin.loop_invariant (x := s0) Inv meas hstep hs0_inv
  have hy_row : y.regs sRow = a := by
    simp only [Cond.holds_lt, hy_inv.1] at hy_stop
    have := hy_inv.2.2.2.2.2.2.2.1
    omega
  refine ⟨y, (hs0_ex.seq hy_ex).mono ?_, fun i j ↦ hy_inv.2.2.2.2.2.2.2.2.1 i (by omega) j,
    fun k ↦ ?_, hy_inv.2.2.2.2.2.2.2.2.2⟩
  · have hmeas0 : meas s0 = (a + chunk - 1) / chunk := by dsimp only [meas]; simp [s0]
    rw [hmeas0, show T n + 12 + 2 = T n + 14 by omega]
    omega
  · fin_cases k
    · exact hy_inv.1.trans hA_reg.symm
    · exact hy_inv.2.1.trans hN_reg.symm
    · exact hy_inv.2.2.1.trans hbA_reg.symm
    · exact hy_inv.2.2.2.1.trans hbB_reg.symm
    · exact hy_inv.2.2.2.2.1.trans hbC_reg.symm
    · exact hy_inv.2.2.2.2.2.1.trans hbS_reg.symm
    · exact hy_inv.2.2.2.2.2.2.1.trans hch_reg.symm

end SplitWrapper

/-! ### Integer binary logarithm (`log2Code`) -/

section Log2

private abbrev lM : Fin 6 := 0
private abbrev lOut : Fin 6 := 1
private abbrev lPow : Fin 6 := 2
private abbrev lOne : Fin 6 := 3
private abbrev lLim : Fin 6 := 4

/-- Register-only Word-RAM subroutine computing `Nat.log 2 m` (input `reg 0 = m ≥ 1`, output
`reg 1 = Nat.log 2 m`) in `4 * Nat.log 2 m + 6` instructions. -/
def log2Code : Code .standard 6 :=
  ram[
    lOut ← #0;
    lPow ← #2;
    lOne ← #1;
    lLim ← lM + lOne;
    while lPow < lLim do [
      lPow ← lPow + lPow;
      lOut ← lOut + lOne
    ]
  ]

theorem isRandFree_log2Code : log2Code.IsRandFree := by decide +kernel

theorem not_readsWidth_log2Code : ¬ log2Code.ReadsWidth := by decide +kernel

theorem log2Code_spec {m w : ℕ} (hm : 1 ≤ m) (hfit : Fits w (2 * m + 2)) {x : Data 6}
    (h0 : x.regs 0 = m) :
    ∃ y : Data 6,
      ExecWithin w log2Code x y (Nat.log 2 m * 4 + 6) ∧
      y.regs 1 = Nat.log 2 m ∧ y.mem = x.mem := by
  have hm0 : x.regs lM = m := h0
  let s1 := x.set lOut 0
  let s2 := s1.set lPow 2
  let s3 := s2.set lOne 1
  let s4 := s3.set lLim (m + 1)
  have h1 : ExecWithin (B := .standard) w (ram[ lOut ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have h2 : ExecWithin (B := .standard) w (ram[ lPow ← #2 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have h3 : ExecWithin (B := .standard) w (ram[ lOne ← #1 ]) s2 s3 1 :=
    execConst (hfit.of_le (by omega))
  have h4 : ExecWithin (B := .standard) w (ram[ lLim ← lM + lOne ]) s3 s4 1 :=
    execBin (by wram_simp [BinOp.eval, s3, s2, s1, hm0]) (hfit.of_le (by omega))
  let Inv : Data 6 → Prop := fun s ↦
    s.regs lOne = 1 ∧ s.regs lLim = m + 1 ∧
    s.regs lPow = 2 ^ (s.regs lOut + 1) ∧ s.regs lOut ≤ Nat.log 2 m ∧ s.mem = x.mem
  let meas : Data 6 → ℕ := fun s ↦ Nat.log 2 m - s.regs lOut
  have hstep : ∀ s : Data 6, Inv s → Cond.Holds (.lt lPow lLim) s →
      ∃ t : Data 6,
        ExecWithin w (ram[ lPow ← lPow + lPow; lOut ← lOut + lOne ]) s t 2 ∧
        Inv t ∧ meas t < meas s := by
    intro s hs hc
    have hlt : 2 ^ (s.regs lOut + 1) < m + 1 := by
      simpa [Cond.holds_lt, hs.2.1, hs.2.2.1] using hc
    have hle : 2 ^ (s.regs lOut + 1) ≤ m := by omega
    have hlog_ge : s.regs lOut + 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) hle
    have hpow_eq : 2 ^ (s.regs lOut + 1) + 2 ^ (s.regs lOut + 1) = 2 ^ (s.regs lOut + 2) := by
      rw [pow_succ]; ring
    let t1 := s.set lPow (2 ^ (s.regs lOut + 2))
    let t2 := t1.set lOut (s.regs lOut + 1)
    have ht1 : ExecWithin (B := .standard) w (ram[ lPow ← lPow + lPow ]) s t1 1 :=
      execBin (by simp [BinOp.eval, hs.2.2.1, hpow_eq]) (hfit.of_le (by omega))
    have ht2 : ExecWithin (B := .standard) w (ram[ lOut ← lOut + lOne ]) t1 t2 1 :=
      execBin (by wram_simp [BinOp.eval, t1, hs.1]) (hfit.of_le (by
        have : s.regs lOut + 1 ≤ 2 ^ (s.regs lOut + 1) := le_of_lt Nat.lt_two_pow_self
        omega))
    refine ⟨t2, (ht1.seq ht2).mono (by omega),
      ⟨by wram_simp [t2, t1, hs.1], by wram_simp [t2, t1, hs.2.1],
        by wram_simp [t2, t1], by wram_simp [t2, t1]; exact hlog_ge,
        by simp [t2, t1, hs.2.2.2.2]⟩,
      by dsimp only [meas]; wram_simp [t2, t1]; omega⟩
  have hs4_inv : Inv s4 :=
    ⟨by wram_simp [s4, s3], by wram_simp [s4], by wram_simp [s4, s3, s2, s1]; rfl,
      by wram_simp [s4, s3, s2, s1]; exact Nat.zero_le _, by simp [s4, s3, s2, s1]⟩
  obtain ⟨y, hy_ex, hy_inv, hy_stop⟩ := ExecWithin.loop_invariant (x := s4) Inv meas hstep hs4_inv
  have hge : m < 2 ^ (y.regs lOut + 1) := by
    simp only [Cond.holds_lt, hy_inv.2.1, hy_inv.2.2.1] at hy_stop
    omega
  have hlt_log : Nat.log 2 m < y.regs lOut + 1 := Nat.log_lt_of_lt_pow (by omega) hge
  have hout : y.regs lOut = Nat.log 2 m := by have := hy_inv.2.2.2.1; omega
  refine ⟨y, (h1.seq (h2.seq (h3.seq (h4.seq hy_ex)))).mono ?_, hout, hy_inv.2.2.2.2⟩
  have hmeas4 : meas s4 = Nat.log 2 m := by dsimp only [meas]; wram_simp [s4, s3, s2, s1]
  rw [hmeas4]; omega

end Log2

/-! ### Deterministic primality test and Bertrand prime finder (`isPrimeCode`, `findPrimeCode`) -/

section PrimeFinder

private abbrev pIn : Fin 8 := 0
private abbrev pOut : Fin 8 := 1
private abbrev pD : Fin 8 := 2
private abbrev pRem : Fin 8 := 3
private abbrev pZero : Fin 8 := 4
private abbrev pOne : Fin 8 := 5

private def isPrimeBody : Code .standard 8 :=
  ram[
    pRem ← pIn % pD;
    if pRem = pZero then [ pOut ← #0 ] else [ pZero ← #0 ];
    pD ← pD + pOne
  ]

/-- Register-only trial-division primality test (`reg 0 = p ≥ 2`, output `reg 1 = 1` iff
`isPrimeTest p = true`) in `p * 7 + 6` instructions. -/
def isPrimeCode : Code .standard 8 :=
  ram[
    pOut ← #1;
    pD ← #2;
    pZero ← #0;
    pOne ← #1;
    while pD < pIn do [ ⟪isPrimeBody⟫ ]
  ]

theorem isRandFree_isPrimeCode : isPrimeCode.IsRandFree := by decide +kernel

theorem not_readsWidth_isPrimeCode : ¬ isPrimeCode.ReadsWidth := by decide +kernel

theorem isPrimeCode_spec {p w : ℕ} (hp : 2 ≤ p) (hfit : Fits w (p + 2)) {x : Data 8}
    (h0 : x.regs 0 = p) :
    ∃ y : Data 8,
      ExecWithin w isPrimeCode x y (p * 7 + 6) ∧
      y.regs 1 = (if isPrimeTest p then 1 else 0) ∧ y.mem = x.mem := by
  classical
  have hp0 : x.regs pIn = p := h0
  let s1 := x.set pOut 1
  let s2 := s1.set pD 2
  let s3 := s2.set pZero 0
  let s4 := s3.set pOne 1
  have h1 : ExecWithin (B := .standard) w (ram[ pOut ← #1 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have h2 : ExecWithin (B := .standard) w (ram[ pD ← #2 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have h3 : ExecWithin (B := .standard) w (ram[ pZero ← #0 ]) s2 s3 1 :=
    execConst (hfit.of_le (by omega))
  have h4 : ExecWithin (B := .standard) w (ram[ pOne ← #1 ]) s3 s4 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 8 → Prop := fun d s ↦
    s.regs pIn = p ∧ s.regs pZero = 0 ∧ s.regs pOne = 1 ∧ 2 ≤ d ∧
    s.regs pOut = (if ∀ j, 2 ≤ j → j < d → p % j ≠ 0 then 1 else 0) ∧ s.mem = x.mem
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := p) (T := 5)
    (index := pD) (limit := pIn) (body := isPrimeBody) (x := s4) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set d := s.regs pD with hd_eq
      have hd_ge : 2 ≤ d := hs.2.2.2.1
      let t1 := s.set pRem (p % d)
      have ht1 : ExecWithin (B := .standard) w (ram[ pRem ← pIn % pD ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.1, hd_eq.symm])
          (hfit.of_le (le_trans (Nat.mod_le p d) (by omega)))
      let outNew := if ∀ j, 2 ≤ j → j < d + 1 → p % j ≠ 0 then 1 else 0
      let t2 := if p % d = 0 then t1.set pOut 0 else t1.set pZero 0
      have ht2 : ExecWithin (B := .standard) w
          (ram[ if pRem = pZero then [ pOut ← #0 ] else [ pZero ← #0 ] ]) t1 t2 3 := by
        have hz1 : t1.regs pZero = 0 := by wram_simp [t1, hs.2.1]
        by_cases hmod : p % d = 0
        · simp only [t2, hmod, ite_true]
          refine (ExecWithin.branch_pos (T := 1) ?_ ?_).mono (by omega)
          · rw [Cond.holds_eq, hz1]; wram_simp [t1, hmod]
          · exact execConst (hfit.of_le (by omega))
        · simp only [t2, hmod, ite_false]
          refine (ExecWithin.branch_neg (T := 1) ?_ ?_).mono (by omega)
          · rw [Cond.holds_eq, hz1]; wram_simp [t1, hmod]
          · exact execConst (hfit.of_le (by omega))
      let t3 := t2.set pD (d + 1)
      have ht2_d : t2.regs pD = d := by
        dsimp only [t2]; split_ifs <;> wram_simp [t1, hd_eq.symm]
      have ht2_one : t2.regs pOne = 1 := by
        dsimp only [t2]; split_ifs <;> wram_simp [t1, hs.2.2.1]
      have ht3 : ExecWithin (B := .standard) w (ram[ pD ← pD + pOne ]) t2 t3 1 :=
        execBin (by simp [BinOp.eval, ht2_d, ht2_one]) (hfit.of_le (by omega))
      have ht2_out : t2.regs pOut = outNew := by
        dsimp only [t2, outNew]
        by_cases hmod : p % d = 0
        · simp only [hmod, ite_true]
          have hnot : ¬ ∀ j, 2 ≤ j → j < d + 1 → p % j ≠ 0 := fun h ↦ h d hd_ge (by omega) hmod
          simp only [hnot, ite_false]
          wram_simp
        · simp only [hmod, ite_false]
          have hprev : (t1.set pZero 0).regs pOut = s.regs pOut := by wram_simp [t1]
          rw [hprev, hs.2.2.2.2.1]
          have hiff : (∀ j, 2 ≤ j → j < d → p % j ≠ 0) ↔ (∀ j, 2 ≤ j → j < d + 1 → p % j ≠ 0) :=
            ⟨fun h j hj1 hj2 ↦ by
              by_cases hjd : j = d
              · subst hjd; exact hmod
              · exact h j hj1 (by omega),
             fun h j hj1 hj2 ↦ h j hj1 (by omega)⟩
          split_ifs with ha hb hc
          · rfl
          · exact absurd (hiff.mp ha) hb
          · exact absurd (hiff.mpr hc) ha
          · rfl
      refine ⟨t3, (ht1.seq (ht2.seq ht3)).mono (by omega),
        ⟨?_, ?_, ?_, by omega, by wram_simp [t3, ht2_out]; rfl, ?_⟩, by wram_simp [t3]⟩
      · dsimp only [t3, t2]; split_ifs <;> wram_simp [t1, hs.1]
      · dsimp only [t3, t2]; split_ifs <;> wram_simp [t1, hs.2.1]
      · dsimp only [t3, t2]; split_ifs <;> wram_simp [t1, hs.2.2.1]
      · dsimp only [t3, t2]; split_ifs <;> simp [t1, hs.2.2.2.2.2])
    (by wram_simp [s4, s3, s2]; exact hp)
    ⟨by wram_simp [s4, s3, s2, s1, hp0], by wram_simp [s4, s3], by wram_simp [s4],
      by wram_simp [s4, s3, s2],
      by
        wram_simp [s4, s3, s2, s1]
        split_ifs with h
        · rfl
        · exfalso; exact h (fun j hj1 hj2 ↦ by omega),
      by simp [s4, s3, s2, s1]⟩
  have hiff : isPrimeTest p = true ↔ ∀ j, 2 ≤ j → j < p → p % j ≠ 0 := by
    rw [isPrimeTest_eq_true_iff, Nat.prime_def_lt]
    constructor
    · intro hp' j hj1 hj2 hmod
      rcases hp'.2 j hj2 (Nat.dvd_of_mod_eq_zero hmod) with rfl
      omega
    · intro hall
      refine ⟨by omega, fun j hjl hdvd ↦ ?_⟩
      by_cases hj2 : j < 2
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
        · rfl
      · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) (hall j (by omega) hjl)
  refine ⟨y, (h1.seq (h2.seq (h3.seq (h4.seq hy_ex)))).mono ?_, ?_, hyP.2.2.2.2.2⟩
  · have hd4 : s4.regs pD = 2 := by wram_simp [s4, s3, s2]
    rw [hd4]
    have hmul : (p - 2) * 7 ≤ p * 7 := Nat.mul_le_mul_right 7 (by omega)
    omega
  · rw [hyP.2.2.2.2.1]
    split_ifs with ha hb hc
    · rfl
    · exact absurd (hiff.mpr ha) hb
    · exact absurd (hiff.mp hc) ha
    · rfl

private def fReg (k : Fin 8) : Fin 16 := ⟨8 + k.val, by omega⟩

private theorem fReg_eq_iff {i j : Fin 8} : fReg i = fReg j ↔ i = j := by
  constructor
  · intro heq; ext; have := congrArg Fin.val heq; simp only [fReg] at this; omega
  · rintro rfl; rfl

private theorem fReg_ne {i j : Fin 8} (h : i ≠ j) : fReg i ≠ fReg j :=
  fun heq ↦ h (fReg_eq_iff.mp heq)

private def findPrimePrep : Code .standard 16 :=
  let fM := fReg 0
  let fI := fReg 2
  let fOne := fReg 4
  let fCand := fReg 5
  let c0 : Fin 16 := 0
  ram[
    fCand ← fM + fOne;
    fCand ← fCand + fI;
    c0 ← fCand
  ]

private def findPrimeCont : Code .standard 16 :=
  let fOut := fReg 1
  let fI := fReg 2
  let fFound := fReg 3
  let fOne := fReg 4
  let fCand := fReg 5
  let fZero := fReg 6
  let c1 : Fin 16 := 1
  ram[
    if fFound = fZero then [
      if c1 = fOne then [
        fOut ← fCand;
        fFound ← #1
      ] else [
        fZero ← #0
      ]
    ] else [
      fZero ← #0
    ];
    fI ← fI + fOne
  ]

private def findPrimeBody : Code .standard 16 :=
  .seq findPrimePrep (.seq (isPrimeCode.rename (Fin.castAdd 8)) findPrimeCont)

/-- Register-only Bertrand-range prime finder (`reg 8 = m ≥ 1`, output `reg 9 = findPrime m`)
in `m * (14 * m + 20) + 7` instructions with zero memory accesses. -/
def findPrimeCode : Code .standard 16 :=
  let fM := fReg 0
  let fOut := fReg 1
  let fI := fReg 2
  let fFound := fReg 3
  let fOne := fReg 4
  let fZero := fReg 6
  ram[
    fOut ← #2;
    fI ← #0;
    fFound ← #0;
    fOne ← #1;
    fZero ← #0;
    while fI < fM do [ ⟪findPrimeBody⟫ ]
  ]

theorem isRandFree_findPrimeCode : findPrimeCode.IsRandFree := by
  simp only [findPrimeCode, findPrimeBody, findPrimePrep, findPrimeCont,
    Code.IsRandFree, true_and, and_true]
  exact isRandFree_rename (Fin.castAdd 8) isRandFree_isPrimeCode

theorem not_readsWidth_findPrimeCode : ¬ findPrimeCode.ReadsWidth := by
  have hne := not_readsWidth_rename (Fin.castAdd 8) not_readsWidth_isPrimeCode
  simp [findPrimeCode, findPrimeBody, findPrimePrep, findPrimeCont,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, hne]

theorem findPrimeCode_spec {m w : ℕ} (hm : 1 ≤ m) (hfit : Fits w (2 * m + 4)) {x : Data 16}
    (h8 : x.regs 8 = m) :
    ∃ y : Data 16,
      ExecWithin w findPrimeCode x y (m * (14 * m + 20) + 7) ∧
      y.regs 9 = findPrime m ∧ y.mem = x.mem := by
  let fM := fReg 0
  let fOut := fReg 1
  let fI := fReg 2
  let fFound := fReg 3
  let fOne := fReg 4
  let fCand := fReg 5
  let fZero := fReg 6
  have hm0 : x.regs fM = m := h8
  let s1 := x.set fOut 2
  let s2 := s1.set fI 0
  let s3 := s2.set fFound 0
  let s4 := s3.set fOne 1
  let s5 := s4.set fZero 0
  have h1 : ExecWithin (B := .standard) w (ram[ fOut ← #2 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have h2 : ExecWithin (B := .standard) w (ram[ fI ← #0 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have h3 : ExecWithin (B := .standard) w (ram[ fFound ← #0 ]) s2 s3 1 :=
    execConst (hfit.of_le (by omega))
  have h4 : ExecWithin (B := .standard) w (ram[ fOne ← #1 ]) s3 s4 1 :=
    execConst (hfit.of_le (by omega))
  have h5 : ExecWithin (B := .standard) w (ram[ fZero ← #0 ]) s4 s5 1 :=
    execConst (hfit.of_le (by omega))
  let findPref (k : ℕ) : Option ℕ :=
    ((List.range k).map fun i ↦ m + 1 + i).find? isPrimeTest
  let Inv : ℕ → Data 16 → Prop := fun k s ↦
    s.regs fM = m ∧ s.regs fOne = 1 ∧ s.regs fZero = 0 ∧ s.mem = x.mem ∧
    match findPref k with
    | some p => s.regs fFound = 1 ∧ s.regs fOut = p
    | none => s.regs fFound = 0 ∧ s.regs fOut = 2
  have hne_c0 : ∀ k : Fin 8, (0 : Fin 16) ≠ fReg k := by
    intro k heq
    have := congrArg Fin.val heq
    simp only [fReg] at this; omega
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := m) (T := 14 * m + 18)
    (index := fI) (limit := fM) (body := findPrimeBody) (x := s5) Inv
    (fun s hs ↦ hs.1)
    (fun s hs hlt ↦ by
      set k := s.regs fI with hk_eq
      let cand := m + 1 + k
      have hcand_ge : 2 ≤ cand := by omega
      have hcand_le : cand ≤ 2 * m := by omega
      let c0 : Fin 16 := 0
      let c1 : Fin 16 := 1
      let s1a := s.set fCand (m + 1)
      let s1b := s1a.set fCand cand
      let s1c := s1b.set c0 cand
      have hprep : ExecWithin w findPrimePrep s s1c 3 := by
        dsimp only [findPrimePrep]
        have hp1 : ExecWithin (B := .standard) w (ram[ fCand ← fM + fOne ]) s s1a 1 :=
          execBin (by simp [BinOp.eval, hs.1, hs.2.1]) (hfit.of_le (by omega))
        have hp2 : ExecWithin (B := .standard) w (ram[ fCand ← fCand + fI ]) s1a s1b 1 :=
          execBin (by
            have hi : s1a.regs fI = k := by simp [s1a, fI, fCand, fReg_eq_iff, hk_eq.symm]
            simp [BinOp.eval, s1a, hi, cand]) (hfit.of_le (by omega))
        have hp3 : ExecWithin (B := .standard) w (ram[ c0 ← fCand ]) s1b s1c 1 :=
          execCopy (by simp [s1b])
        exact (hp1.seq (hp2.seq hp3)).mono (by omega)
      have hcallee := isPrimeCode_spec hcand_ge (hfit.of_le (by omega))
        (x := s1c.comap (Fin.castAdd 8)) (by simp [s1c, c0])
      dsimp only [findPrimeBody]
      obtain ⟨t, ht_ex, ht_inv, ht_i⟩ := ExecWithin.call
        (R := fun t ↦ Inv (k + 1) t ∧ t.regs fI = k + 1) (tCont := 6)
        (Fin.castAdd_injective 8 8) hprep hcallee
        (fun b ⟨hb_res, hb_mem⟩ hreg_frame ↦ by
          dsimp only [Data.comap] at hb_res hb_mem
          have hcaller : ∀ j : Fin 8, b.regs (fReg j) = s1c.regs (fReg j) := fun j ↦
            hreg_frame (fReg j) (fun l heq ↦ by
              have := congrArg Fin.val heq
              simp only [Fin.val_castAdd, fReg] at this; omega)
          have hb_f : ∀ j : Fin 8, j ≠ 5 → b.regs (fReg j) = s.regs (fReg j) := fun j hj ↦ by
            rw [hcaller j]
            simp only [s1c, s1b, s1a, c0, fCand, Data.set_regs,
              Function.update_of_ne (hne_c0 j).symm,
              Function.update_of_ne (fReg_ne hj)]
          have hb_cand : b.regs fCand = cand := by
            rw [hcaller 5]
            simp only [s1c, s1b, c0, fCand, Data.set_regs,
              Function.update_of_ne (hne_c0 5).symm, Function.update_self]
          have hb_c1 : b.regs c1 = if isPrimeTest cand then 1 else 0 := hb_res
          have hb_mem' : b.mem = x.mem := by
            rw [hb_mem]; simp [s1c, s1b, s1a, hs.2.2.2.1]
          have hbM : b.regs fM = m := (hb_f 0 (by decide)).trans hs.1
          have hbOut : b.regs fOut = s.regs fOut := hb_f 1 (by decide)
          have hbI : b.regs fI = k := (hb_f 2 (by decide)).trans hk_eq.symm
          have hbFound : b.regs fFound = s.regs fFound := hb_f 3 (by decide)
          have hbOne : b.regs fOne = 1 := (hb_f 4 (by decide)).trans hs.2.1
          have hbZero : b.regs fZero = 0 := (hb_f 6 (by decide)).trans hs.2.2.1
          have hpref_succ : findPref (k + 1) =
              match findPref k with
              | some p => some p
              | none => if isPrimeTest cand then some cand else none := by
            simp only [findPref, List.range_succ, List.map_append, List.map_singleton,
              List.find?_append, List.find?_cons, List.find?_nil]
            cases (((List.range k).map fun i ↦ m + 1 + i).find? isPrimeTest) with
            | some p => rfl
            | none =>
              simp only [Option.none_or]
              cases isPrimeTest cand <;> rfl
          have hcont_exists : ∃ b1 : Data 16,
              ExecWithin (B := .standard) w
                (ram[ if fFound = fZero then [
                  if c1 = fOne then [ fOut ← fCand; fFound ← #1 ] else [ fZero ← #0 ]
                ] else [ fZero ← #0 ] ]) b b1 5 ∧
              b1.regs fM = m ∧ b1.regs fOne = 1 ∧ b1.regs fZero = 0 ∧ b1.regs fI = k ∧
              b1.mem = x.mem ∧
              match findPref (k + 1) with
              | some p => b1.regs fFound = 1 ∧ b1.regs fOut = p
              | none => b1.regs fFound = 0 ∧ b1.regs fOut = 2 := by
            cases hfk : findPref k with
            | some p =>
              have hs_fp := hs.2.2.2.2
              rw [hfk] at hs_fp
              let b1 := b.set fZero 0
              refine ⟨b1,
                (ExecWithin.branch_neg (T := 1) ?_ (execConst (hfit.of_le (by omega)))).mono
                  (by omega),
                by simp [b1, fM, fZero, fReg_eq_iff, hbM],
                by simp [b1, fOne, fZero, fReg_eq_iff, hbOne],
                by simp [b1], by simp [b1, fI, fZero, fReg_eq_iff, hbI],
                by simp [b1, hb_mem'], ?_⟩
              · simp [Cond.holds_eq, hbFound, hbZero, hs_fp.1]
              · rw [hpref_succ, hfk]
                exact ⟨by simp [b1, fFound, fZero, fReg_eq_iff, hbFound, hs_fp.1],
                  by simp [b1, fOut, fZero, fReg_eq_iff, hbOut, hs_fp.2]⟩
            | none =>
              have hs_fp := hs.2.2.2.2
              rw [hfk] at hs_fp
              by_cases hpt : isPrimeTest cand = true
              · let b0 := b.set fOut cand
                let b1 := b0.set fFound 1
                have hi1 : ExecWithin (B := .standard) w (ram[ fOut ← fCand ]) b b0 1 :=
                  execCopy hb_cand
                have hi2 : ExecWithin (B := .standard) w (ram[ fFound ← #1 ]) b0 b1 1 :=
                  execConst (hfit.of_le (by omega))
                refine ⟨b1,
                  (ExecWithin.branch_pos (T := 3)
                    (by simp [Cond.holds_eq, hbFound, hbZero, hs_fp.1])
                    ((ExecWithin.branch_pos (T := 2) (by simp [Cond.holds_eq, hb_c1, hpt, hbOne])
                      (hi1.seq hi2)).mono (by omega))).mono (by omega),
                  by simp [b1, b0, fM, fFound, fOut, fReg_eq_iff, hbM],
                  by simp [b1, b0, fOne, fFound, fOut, fReg_eq_iff, hbOne],
                  by simp [b1, b0, fZero, fFound, fOut, fReg_eq_iff, hbZero],
                  by simp [b1, b0, fI, fFound, fOut, fReg_eq_iff, hbI],
                  by simp [b1, b0, hb_mem'], ?_⟩
                · rw [hpref_succ, hfk, hpt]
                  exact ⟨by simp [b1], by simp [b1, b0, fOut, fFound, fReg_eq_iff]⟩
              · let b1 := b.set fZero 0
                have hptf : isPrimeTest cand = false := Bool.eq_false_iff.mpr hpt
                refine ⟨b1,
                  (ExecWithin.branch_pos (T := 3)
                    (by simp [Cond.holds_eq, hbFound, hbZero, hs_fp.1])
                    (ExecWithin.branch_neg (T := 1) (by simp [Cond.holds_eq, hb_c1, hptf, hbOne])
                      (execConst (hfit.of_le (by omega))))).mono (by omega),
                  by simp [b1, fM, fZero, fReg_eq_iff, hbM],
                  by simp [b1, fOne, fZero, fReg_eq_iff, hbOne],
                  by simp [b1], by simp [b1, fI, fZero, fReg_eq_iff, hbI],
                  by simp [b1, hb_mem'], ?_⟩
                · rw [hpref_succ, hfk, hptf]
                  exact ⟨by simp [b1, fFound, fZero, fReg_eq_iff, hbFound, hs_fp.1],
                    by simp [b1, fOut, fZero, fReg_eq_iff, hbOut, hs_fp.2]⟩
          obtain ⟨b1, hb1_ex, hb1M, hb1One, hb1Zero, hb1I, hb1Mem, hb1Pref⟩ := hcont_exists
          let t := b1.set fI (k + 1)
          have hinc : ExecWithin (B := .standard) w (ram[ fI ← fI + fOne ]) b1 t 1 :=
            execBin (by simp [BinOp.eval, hb1I, hb1One]) (hfit.of_le (by omega))
          refine ⟨t, (hb1_ex.seq hinc).mono (by omega),
            ⟨by simp [t, fM, fI, fReg_eq_iff, hb1M],
              by simp [t, fOne, fI, fReg_eq_iff, hb1One],
              by simp [t, fZero, fI, fReg_eq_iff, hb1Zero],
              by simp [t, hb1Mem], ?_⟩, by simp [t]⟩
          · cases hfp : findPref (k + 1) with
            | some p =>
              rw [hfp] at hb1Pref
              exact ⟨by simp [t, fFound, fI, fReg_eq_iff, hb1Pref.1],
                by simp [t, fOut, fI, fReg_eq_iff, hb1Pref.2]⟩
            | none =>
              rw [hfp] at hb1Pref
              exact ⟨by simp [t, fFound, fI, fReg_eq_iff, hb1Pref.1],
                by simp [t, fOut, fI, fReg_eq_iff, hb1Pref.2]⟩)
      have hcand_budget : cand * 7 ≤ 14 * m := by
        have := Nat.mul_le_mul_right 7 hcand_le; omega
      exact ⟨t, ht_ex.mono (by omega), ht_inv, ht_i⟩)
    (by simp [s5, s4, s3, s2, fI, fZero, fOne, fFound, fReg_eq_iff])
    ⟨by simp [s5, s4, s3, s2, s1, fM, fZero, fOne, fFound, fI, fOut, fReg_eq_iff, hm0],
      by simp [s5, s4, fOne, fZero, fReg_eq_iff],
      by simp [s5], by simp [s5, s4, s3, s2, s1],
      by
        have h0' : findPref (s5.regs fI) = none := by
          have : s5.regs fI = 0 := by
            simp [s5, s4, s3, s2, fI, fZero, fOne, fFound, fReg_eq_iff]
          simp [findPref, this]
        rw [h0']
        exact ⟨by simp [s5, s4, s3, fFound, fZero, fOne, fReg_eq_iff],
          by simp [s5, s4, s3, s2, s1, fOut, fZero, fOne, fFound, fI, fReg_eq_iff]⟩⟩
  refine ⟨y, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq hy_ex))))).mono ?_, ?_, hyP.2.2.2.1⟩
  · have hi5 : s5.regs fI = 0 := by
      simp [s5, s4, s3, s2, fI, fZero, fOne, fFound, fReg_eq_iff]
    rw [hi5, Nat.sub_zero, show 14 * m + 18 + 2 = 14 * m + 20 by omega]
    omega
  · have hy_match := hyP.2.2.2.2
    change y.regs fOut = match findPref m with | some p => p | none => 2
    cases hfm : findPref m with
    | some p => rw [hfm] at hy_match; exact hy_match.2
    | none => rw [hfm] at hy_match; exact hy_match.2

end PrimeFinder

/-! ### Forward polynomial evaluation and halving bit (`polyEvalModCode`, `halvingBitCode`) -/

section PolyEval

private theorem polyEvalMod_eq_sum_mod (p : ℕ) (hp : 0 < p) :
    ∀ (r k α : ℕ),
      polyEvalMod p r k α =
        (∑ j ∈ Finset.range r, ((k / p ^ j) % p) * (α ^ j % p) % p) % p
  | 0, _, _ => by simp [polyEvalMod]
  | r + 1, k, α => by
    rw [polyEvalMod, polyEvalMod_eq_sum_mod p hp r (k / p) α, Finset.sum_range_succ']
    have hfirst : ((k / p ^ 0) % p) * (α ^ 0 % p) % p = k % p := by
      simp only [pow_zero, Nat.div_one]
      rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one]
    rw [hfirst, Nat.add_comm]
    have htail :
        (∑ j ∈ Finset.range r, ((k / p ^ (j + 1)) % p) * (α ^ (j + 1) % p) % p) % p =
        (α * ((∑ j ∈ Finset.range r, (((k / p) / p ^ j) % p) * (α ^ j % p) % p) % p)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Finset.mul_sum]
      clear hfirst
      induction r with
      | zero => simp
      | succ r' ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ih]
        conv_rhs => rw [Nat.add_mod]
        have hdiv : k / p ^ (r' + 1) = (k / p) / p ^ r' := by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        have h1 : (((k / p ^ (r' + 1)) % p) * (α ^ (r' + 1) % p) % p) % p =
            (α * ((((k / p) / p ^ r') % p) * (α ^ r' % p) % p)) % p := by
          rw [hdiv, pow_succ', Nat.mod_mod]
          set x := (k / p) / p ^ r'
          set y := α ^ r'
          have hL : (x % p) * ((α * y) % p) % p = (x * (α * y)) % p :=
            (Nat.mul_mod x (α * y) p).symm
          have hR1 : ((x % p) * (y % p)) % p = (x * y) % p := (Nat.mul_mod x y p).symm
          have hR2 : (α * ((x * y) % p)) % p = (α * (x * y)) % p := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [hL, hR1, hR2]
          congr 1; ring
        rw [h1]
    rw [Nat.add_mod, ← htail, ← Nat.add_mod, Nat.add_comm]

private abbrev eP : Fin 12 := 0
private abbrev eR : Fin 12 := 1
private abbrev eK : Fin 12 := 2
private abbrev eAlpha : Fin 12 := 3
private abbrev eAcc : Fin 12 := 4
private abbrev ePow : Fin 12 := 5
private abbrev eCurK : Fin 12 := 6
private abbrev eI : Fin 12 := 7
private abbrev eD : Fin 12 := 8
private abbrev eTerm : Fin 12 := 9
private abbrev eOne : Fin 12 := 10

private def polyEvalModBody : Code .standard 12 :=
  ram[
    eD ← eCurK % eP;
    eTerm ← eD * ePow;
    eTerm ← eTerm % eP;
    eAcc ← eAcc + eTerm;
    eAcc ← eAcc % eP;
    eCurK ← eCurK / eP;
    ePow ← ePow * eAlpha;
    ePow ← ePow % eP;
    eI ← eI + eOne
  ]

/-- Register-only forward Horner evaluator computing `polyEvalMod p r k α`
(`regs 0..3 = p, r, k, α`, output `reg 4`) in `r * 11 + 7` instructions with zero memory use. -/
def polyEvalModCode : Code .standard 12 :=
  ram[
    eAcc ← #0;
    eOne ← #1;
    ePow ← eOne % eP;
    eCurK ← eK;
    eI ← #0;
    while eI < eR do [ ⟪polyEvalModBody⟫ ]
  ]

theorem isRandFree_polyEvalModCode : polyEvalModCode.IsRandFree := by decide +kernel

theorem not_readsWidth_polyEvalModCode : ¬ polyEvalModCode.ReadsWidth := by decide +kernel

theorem polyEvalModCode_spec {p r k α w : ℕ} (hp : 1 ≤ p) (hα : α < p)
    (hfit : Fits w (p * p + k + r + 4)) {x : Data 12}
    (h0 : x.regs 0 = p) (h1 : x.regs 1 = r) (h2 : x.regs 2 = k) (h3 : x.regs 3 = α) :
    ∃ y : Data 12,
      ExecWithin w polyEvalModCode x y (r * 11 + 7) ∧
      y.regs 4 = polyEvalMod p r k α ∧ y.mem = x.mem := by
  have hp0 : x.regs eP = p := h0
  have hr0 : x.regs eR = r := h1
  have hk0 : x.regs eK = k := h2
  have hα0 : x.regs eAlpha = α := h3
  let s1 := x.set eAcc 0
  let s2 := s1.set eOne 1
  let s3 := s2.set ePow (1 % p)
  let s4 := s3.set eCurK k
  let s5 := s4.set eI 0
  have hs1 : ExecWithin (B := .standard) w (ram[ eAcc ← #0 ]) x s1 1 :=
    execConst (hfit.of_le (by omega))
  have hs2 : ExecWithin (B := .standard) w (ram[ eOne ← #1 ]) s1 s2 1 :=
    execConst (hfit.of_le (by omega))
  have hs3 : ExecWithin (B := .standard) w (ram[ ePow ← eOne % eP ]) s2 s3 1 :=
    execBin (by wram_simp [BinOp.eval, s2, s1, hp0])
      (hfit.of_le (le_trans (Nat.mod_le 1 p) (by omega)))
  have hs4 : ExecWithin (B := .standard) w (ram[ eCurK ← eK ]) s3 s4 1 :=
    execCopy (by wram_simp [s3, s2, s1, hk0])
  have hs5 : ExecWithin (B := .standard) w (ram[ eI ← #0 ]) s4 s5 1 :=
    execConst (hfit.of_le (by omega))
  let Inv : ℕ → Data 12 → Prop := fun i s ↦
    s.regs eP = p ∧ s.regs eR = r ∧ s.regs eAlpha = α ∧ s.regs eOne = 1 ∧
    s.regs eCurK = k / p ^ i ∧ s.regs ePow = α ^ i % p ∧
    s.regs eAcc = (∑ j ∈ Finset.range i, ((k / p ^ j) % p) * (α ^ j % p) % p) % p ∧
    s.mem = x.mem
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := r) (T := 9)
    (index := eI) (limit := eR) (body := polyEvalModBody) (x := s5) Inv
    (fun s hs ↦ hs.2.1)
    (fun s hs hlt ↦ by
      set i := s.regs eI with hi_eq
      have hpp : 1 ≤ p * p := Nat.mul_pos hp hp
      have h2p : 2 * p ≤ p * p + 4 := by
        cases p with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m' =>
            have hle : 2 * (m' + 1 + 1) ≤ (m' + 1 + 1) * (m' + 1 + 1) :=
              Nat.mul_le_mul_right (m' + 1 + 1) (by omega)
            omega
      have hd_lt : (k / p ^ i) % p < p := Nat.mod_lt _ hp
      have hpow_lt : α ^ i % p < p := Nat.mod_lt _ hp
      have hprod_le : ((k / p ^ i) % p) * (α ^ i % p) ≤ p * p :=
        Nat.mul_le_mul (le_of_lt hd_lt) (le_of_lt hpow_lt)
      have hterm_lt : ((k / p ^ i) % p) * (α ^ i % p) % p < p := Nat.mod_lt _ hp
      have hacc_lt : (∑ j ∈ Finset.range i, ((k / p ^ j) % p) * (α ^ j % p) % p) % p < p :=
        Nat.mod_lt _ hp
      have hpow_α : (α ^ i % p) * α ≤ p * p :=
        Nat.mul_le_mul (le_of_lt hpow_lt) (le_of_lt hα)
      let t1 := s.set eD ((k / p ^ i) % p)
      let t2 := t1.set eTerm (((k / p ^ i) % p) * (α ^ i % p))
      let t3 := t2.set eTerm (((k / p ^ i) % p) * (α ^ i % p) % p)
      let accNew := (∑ j ∈ Finset.range (i + 1), ((k / p ^ j) % p) * (α ^ j % p) % p) % p
      have haccNew_lt : accNew < p := Nat.mod_lt _ hp
      let t4 := t3.set eAcc
        ((∑ j ∈ Finset.range i, ((k / p ^ j) % p) * (α ^ j % p) % p) % p +
          ((k / p ^ i) % p) * (α ^ i % p) % p)
      let t5 := t4.set eAcc accNew
      let t6 := t5.set eCurK (k / p ^ (i + 1))
      let t7 := t6.set ePow ((α ^ i % p) * α)
      let t8 := t7.set ePow (α ^ (i + 1) % p)
      let t9 := t8.set eI (i + 1)
      have hpowNew_lt : α ^ (i + 1) % p < p := Nat.mod_lt _ hp
      have ht1 : ExecWithin (B := .standard) w (ram[ eD ← eCurK % eP ]) s t1 1 :=
        execBin (by simp [BinOp.eval, hs.1, hs.2.2.2.2.1]) (hfit.of_le (by omega))
      have ht2 : ExecWithin (B := .standard) w (ram[ eTerm ← eD * ePow ]) t1 t2 1 :=
        execBin (by wram_simp [BinOp.eval, t1, hs.2.2.2.2.2.1]) (hfit.of_le (by omega))
      have ht3 : ExecWithin (B := .standard) w (ram[ eTerm ← eTerm % eP ]) t2 t3 1 :=
        execBin (by wram_simp [BinOp.eval, t2, t1, hs.1]) (hfit.of_le (by omega))
      have ht4 : ExecWithin (B := .standard) w (ram[ eAcc ← eAcc + eTerm ]) t3 t4 1 :=
        execBin (by wram_simp [BinOp.eval, t3, t2, t1, hs.2.2.2.2.2.2.1]) (hfit.of_le (by omega))
      have ht5 : ExecWithin (B := .standard) w (ram[ eAcc ← eAcc % eP ]) t4 t5 1 :=
        execBin (by
          wram_simp [BinOp.eval, t4, t3, t2, t1, hs.1]
          dsimp only [accNew]
          rw [Finset.sum_range_succ, Nat.mod_add_mod]) (hfit.of_le (by omega))
      have ht6 : ExecWithin (B := .standard) w (ram[ eCurK ← eCurK / eP ]) t5 t6 1 :=
        execBin (by
          wram_simp [BinOp.eval, t5, t4, t3, t2, t1, hs.1, hs.2.2.2.2.1]
          rw [Nat.div_div_eq_div_mul, pow_succ])
          (hfit.of_le (le_trans (Nat.div_le_self k _) (by omega)))
      have ht7 : ExecWithin (B := .standard) w (ram[ ePow ← ePow * eAlpha ]) t6 t7 1 :=
        execBin (by wram_simp [BinOp.eval, t6, t5, t4, t3, t2, t1, hs.2.2.1, hs.2.2.2.2.2.1])
          (hfit.of_le (by omega))
      have ht8 : ExecWithin (B := .standard) w (ram[ ePow ← ePow % eP ]) t7 t8 1 :=
        execBin (by
          wram_simp [BinOp.eval, t7, t6, t5, t4, t3, t2, t1, hs.1]
          rw [Nat.mod_mul_mod, ← pow_succ]) (hfit.of_le (by omega))
      have ht9 : ExecWithin (B := .standard) w (ram[ eI ← eI + eOne ]) t8 t9 1 :=
        execBin (by wram_simp [BinOp.eval, t8, t7, t6, t5, t4, t3, t2, t1, hi_eq.symm, hs.2.2.2.1])
          (hfit.of_le (by omega))
      refine ⟨t9, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (ht6.seq (ht7.seq
        (ht8.seq ht9)))))))).mono (by omega),
        ⟨by wram_simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hs.1],
          by wram_simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hs.2.1],
          by wram_simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hs.2.2.1],
          by wram_simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hs.2.2.2.1],
          by wram_simp [t9, t8, t7, t6],
          by wram_simp [t9, t8],
          by wram_simp [t9, t8, t7, t6, t5]; rfl,
          by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hs.2.2.2.2.2.2.2]⟩,
        by wram_simp [t9]⟩)
    (by wram_simp [s5]; exact Nat.zero_le r)
    ⟨by wram_simp [s5, s4, s3, s2, s1, hp0], by wram_simp [s5, s4, s3, s2, s1, hr0],
      by wram_simp [s5, s4, s3, s2, s1, hα0], by wram_simp [s5, s4, s3, s2],
      by wram_simp [s5, s4]; simp, by wram_simp [s5, s4, s3]; simp,
      by wram_simp [s5, s4, s3, s2, s1]; simp, by simp [s5, s4, s3, s2, s1]⟩
  refine ⟨y, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hy_ex))))).mono ?_,
    hyP.2.2.2.2.2.2.1.trans (polyEvalMod_eq_sum_mod p hp r k α).symm, hyP.2.2.2.2.2.2.2⟩
  have hi5 : s5.regs eI = 0 := by wram_simp [s5]
  rw [hi5, Nat.sub_zero]
  omega

private def hReg (k : Fin 6) : Fin 18 := ⟨12 + k.val, by omega⟩

private theorem hReg_ne {i j : Fin 6} (h : i ≠ j) : hReg i ≠ hReg j := by
  intro heq; apply h; ext
  have := congrArg Fin.val heq
  simp only [hReg] at this; omega

private def halvingBitPrep : Code .standard 18 :=
  let c0 : Fin 18 := 0
  let c1 : Fin 18 := 1
  let c2 : Fin 18 := 2
  let c3 : Fin 18 := 3
  let hP := hReg 0
  let hR := hReg 1
  let hK := hReg 2
  let hAlpha := hReg 3
  ram[
    c0 ← hP;
    c1 ← hR;
    c2 ← hK;
    c3 ← hAlpha
  ]

private def halvingBitCont : Code .standard 18 :=
  let hP := hReg 0
  let hA := hReg 4
  let hB := hReg 5
  let c4 : Fin 18 := 4
  let c5 : Fin 18 := 5
  let c6 : Fin 18 := 6
  let c7 : Fin 18 := 7
  ram[
    c5 ← hA * c4;
    c5 ← c5 + hB;
    c5 ← c5 % hP;
    c6 ← #2;
    c6 ← hP / c6;
    if c5 < c6 then [ c7 ← #1 ] else [ c7 ← #0 ]
  ]

/-- Register-only affine halving bit (`regs 12..17 = p, r, k, α, a, b`, output `reg 7 = 1` iff
`halvingBit p r α a b k = true`) in `r * 11 + 19` instructions with zero memory accesses. -/
def halvingBitCode : Code .standard 18 :=
  .seq halvingBitPrep (.seq (polyEvalModCode.rename (Fin.castAdd 6)) halvingBitCont)

theorem isRandFree_halvingBitCode : halvingBitCode.IsRandFree := by
  simp only [halvingBitCode, halvingBitPrep, halvingBitCont, Code.IsRandFree, true_and, and_true]
  exact isRandFree_rename (Fin.castAdd 6) isRandFree_polyEvalModCode

theorem not_readsWidth_halvingBitCode : ¬ halvingBitCode.ReadsWidth := by
  have hne := not_readsWidth_rename (Fin.castAdd 6) not_readsWidth_polyEvalModCode
  simp [halvingBitCode, halvingBitPrep, halvingBitCont, Code.ReadsWidth, Op.ReadsWidth, Op.bin, hne]

theorem halvingBitCode_spec {p r k α a b w : ℕ} (hp : 1 ≤ p) (hα : α < p) (ha : a < p)
    (hb : b < p) (hfit : Fits w (p * p + k + r + 4)) {x : Data 18}
    (h12 : x.regs 12 = p) (h13 : x.regs 13 = r) (h14 : x.regs 14 = k)
    (h15 : x.regs 15 = α) (h16 : x.regs 16 = a) (h17 : x.regs 17 = b) :
    ∃ y : Data 18,
      ExecWithin w halvingBitCode x y (r * 11 + 19) ∧
      y.regs 7 = (if halvingBit p r α a b k then 1 else 0) ∧
      (∀ j : Fin 6, y.regs ⟨12 + j.val, by omega⟩ = x.regs ⟨12 + j.val, by omega⟩) ∧
      y.mem = x.mem := by
  have h12' : x.regs (hReg 0) = p := h12
  have h13' : x.regs (hReg 1) = r := h13
  have h14' : x.regs (hReg 2) = k := h14
  have h15' : x.regs (hReg 3) = α := h15
  have h16' : x.regs (hReg 4) = a := h16
  have h17' : x.regs (hReg 5) = b := h17
  let s1 := x.set 0 p
  let s2 := s1.set 1 r
  let s3 := s2.set 2 k
  let s4 := s3.set 3 α
  have hprep : ExecWithin w halvingBitPrep x s4 4 := by
    dsimp only [halvingBitPrep]
    have p1 : ExecWithin (B := .standard) w (.op (.copy 0 (hReg 0))) x s1 1 := execCopy h12'
    have p2 : ExecWithin (B := .standard) w (.op (.copy 1 (hReg 1))) s1 s2 1 :=
      execCopy (by
        have hne : hReg 1 ≠ 0 := by decide
        simp only [s1, Data.set_regs, Function.update_of_ne hne, h13'])
    have p3 : ExecWithin (B := .standard) w (.op (.copy 2 (hReg 2))) s2 s3 1 :=
      execCopy (by
        have hne1 : hReg 2 ≠ 1 := by decide
        have hne0 : hReg 2 ≠ 0 := by decide
        simp only [s2, s1, Data.set_regs, Function.update_of_ne hne1,
          Function.update_of_ne hne0, h14'])
    have p4 : ExecWithin (B := .standard) w (.op (.copy 3 (hReg 3))) s3 s4 1 :=
      execCopy (by
        have hne2 : hReg 3 ≠ 2 := by decide
        have hne1 : hReg 3 ≠ 1 := by decide
        have hne0 : hReg 3 ≠ 0 := by decide
        simp only [s3, s2, s1, Data.set_regs, Function.update_of_ne hne2,
          Function.update_of_ne hne1, Function.update_of_ne hne0, h15'])
    exact (p1.seq (p2.seq (p3.seq p4))).mono (by omega)
  have hcallee := polyEvalModCode_spec hp hα hfit (x := s4.comap (Fin.castAdd 6))
    (by simp [s4, s3, s2, s1]) (by simp [s4, s3, s2]) (by simp [s4, s3]) (by simp [s4])
  dsimp only [halvingBitCode]
  obtain ⟨y, hy_ex, hy_out, hy_reg, hy_mem⟩ := ExecWithin.call
    (R := fun y ↦ y.regs 7 = (if halvingBit p r α a b k then 1 else 0) ∧
      (∀ j : Fin 6, y.regs ⟨12 + j.val, by omega⟩ = x.regs ⟨12 + j.val, by omega⟩) ∧
      y.mem = x.mem)
    (tCont := 8) (Fin.castAdd_injective 12 6) hprep hcallee
    (fun b0 ⟨hb_ev, hb_mem⟩ hreg_frame ↦ by
      dsimp only [Data.comap] at hb_ev hb_mem
      have hcaller : ∀ j : Fin 6, b0.regs (hReg j) = x.regs (hReg j) := fun j ↦ by
        rw [hreg_frame (hReg j) (fun l heq ↦ by
          have := congrArg Fin.val heq; simp only [Fin.val_castAdd, hReg] at this; omega)]
        have hne0 : (0 : Fin 18) ≠ hReg j := fun h ↦ by
          have := congrArg Fin.val h; simp only [hReg] at this; omega
        have hne1 : (1 : Fin 18) ≠ hReg j := fun h ↦ by
          have := congrArg Fin.val h; simp only [hReg] at this; omega
        have hne2 : (2 : Fin 18) ≠ hReg j := fun h ↦ by
          have := congrArg Fin.val h; simp only [hReg] at this; omega
        have hne3 : (3 : Fin 18) ≠ hReg j := fun h ↦ by
          have := congrArg Fin.val h; simp only [hReg] at this; omega
        simp only [s4, s3, s2, s1, Data.set_regs,
          Function.update_of_ne hne3.symm, Function.update_of_ne hne2.symm,
          Function.update_of_ne hne1.symm, Function.update_of_ne hne0.symm]
      have hb0_p : b0.regs (hReg 0) = p := (hcaller 0).trans h12'
      have hb0_a : b0.regs (hReg 4) = a := (hcaller 4).trans h16'
      have hb0_b : b0.regs (hReg 5) = b := (hcaller 5).trans h17'
      have hval_lt : polyEvalMod p r k α < p := polyEvalMod_lt hp r k α
      have hprod_le : a * polyEvalMod p r k α + b ≤ p * p := by
        have h1 : a * polyEvalMod p r k α ≤ (p - 1) * (p - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : (p - 1) * (p - 1) + (p - 1) = p * (p - 1) := by
          cases p with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; ring
        have h3 : p * (p - 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
        omega
      let ev := polyEvalMod p r k α
      have hprod_ev : a * ev + b ≤ p * p := hprod_le
      have hmod_le : (a * ev + b) % p ≤ p * p :=
        le_trans (Nat.mod_le _ p) hprod_ev
      have hdiv_le : p / 2 ≤ p * p :=
        le_trans (Nat.div_le_self p 2) (by
          have : 1 * p ≤ p * p := Nat.mul_le_mul_right p hp
          omega)
      let b1 := b0.set 5 (a * ev)
      let b2 := b1.set 5 (a * ev + b)
      let b3 := b2.set 5 ((a * ev + b) % p)
      let b4 := b3.set 6 2
      let b5 := b4.set 6 (p / 2)
      let out := if halvingBit p r α a b k then 1 else 0
      let b6 := b5.set 7 out
      have hb4_ev : b0.regs 4 = ev := hb_ev
      have hc1 : ExecWithin (B := .standard) w (.op (.bin .mul 5 (hReg 4) 4)) b0 b1 1 :=
        execBin (by simp [BinOp.eval, hb0_a, hb4_ev]) (hfit.of_le (by omega))
      have hc2 : ExecWithin (B := .standard) w (.op (.bin .add 5 5 (hReg 5))) b1 b2 1 :=
        execBin (by
          have h17b : b1.regs (hReg 5) = b := by
            have hne : hReg 5 ≠ 5 := by decide
            simp only [b1, Data.set_regs, Function.update_of_ne hne, hb0_b]
          simp [BinOp.eval, b1, h17b]) (hfit.of_le (by omega))
      have hc3 : ExecWithin (B := .standard) w (.op (.bin .mod 5 5 (hReg 0))) b2 b3 1 :=
        execBin (by
          have h12b : b2.regs (hReg 0) = p := by
            have hne : hReg 0 ≠ 5 := by decide
            simp only [b2, b1, Data.set_regs, Function.update_of_ne hne, hb0_p]
          simp [BinOp.eval, b2, h12b]) (hfit.of_le (by omega))
      have hc4 : ExecWithin (B := .standard) w (.op (.const 6 2)) b3 b4 1 :=
        execConst (hfit.of_le (by omega))
      have hc5 : ExecWithin (B := .standard) w (.op (.bin .div 6 (hReg 0) 6)) b4 b5 1 :=
        execBin (by
          have h12b : b4.regs (hReg 0) = p := by
            have hne6 : hReg 0 ≠ 6 := by decide
            have hne5 : hReg 0 ≠ 5 := by decide
            simp only [b4, b3, b2, b1, Data.set_regs, Function.update_of_ne hne6,
              Function.update_of_ne hne5, hb0_p]
          simp [BinOp.eval, b4, h12b]) (hfit.of_le (by omega))
      have hc6 : ExecWithin (B := .standard) w
          (.branch (.lt 5 6) (.op (.const 7 1)) (.op (.const 7 0))) b5 b6 3 := by
        have hr5 : b5.regs 5 = (a * ev + b) % p := by wram_simp [b5, b4, b3]
        have hr6 : b5.regs 6 = p / 2 := by wram_simp [b5]
        by_cases hlt : (a * ev + b) % p < p / 2
        · have hhb : halvingBit p r α a b k = true := (halvingBit_eq_true_iff p r α a b k).mpr hlt
          have hout : out = 1 := by simp [out, hhb]
          refine (ExecWithin.branch_pos (T := 1) ?_ ?_).mono (by omega)
          · simp [Cond.holds_lt, hr5, hr6, hlt]
          · simpa [b6, hout] using execConst (r := 18) (d := 7) (v := 1) (x := b5)
              (hfit.of_le (by omega))
        · have hhb : halvingBit p r α a b k = false :=
            Bool.eq_false_iff.mpr fun h ↦ hlt ((halvingBit_eq_true_iff p r α a b k).mp h)
          have hout : out = 0 := by simp [out, hhb]
          refine (ExecWithin.branch_neg (T := 1) ?_ ?_).mono (by omega)
          · simp [Cond.holds_lt, hr5, hr6, hlt]
          · simpa [b6, hout] using execConst (r := 18) (d := 7) (v := 0) (x := b5)
              (hfit.of_le (by omega))
      refine ⟨b6, (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq hc6))))).mono (by omega),
        by simp [b6, out], fun j ↦ ?_, by
          simp [b6, b5, b4, b3, b2, b1, hb_mem, s4, s3, s2, s1]⟩
      have hne7 : hReg j ≠ 7 := fun h ↦ by
        have := congrArg Fin.val h; simp only [hReg] at this; omega
      have hne6 : hReg j ≠ 6 := fun h ↦ by
        have := congrArg Fin.val h; simp only [hReg] at this; omega
      have hne5 : hReg j ≠ 5 := fun h ↦ by
        have := congrArg Fin.val h; simp only [hReg] at this; omega
      change b6.regs (hReg j) = x.regs (hReg j)
      simp only [b6, b5, b4, b3, b2, b1, Data.set_regs,
        Function.update_of_ne hne7, Function.update_of_ne hne6,
        Function.update_of_ne hne5, hcaller j])
  exact ⟨y, hy_ex.mono (by omega), hy_out, hy_reg, hy_mem⟩

end PolyEval

end Papers.arxiv_2606_25612
