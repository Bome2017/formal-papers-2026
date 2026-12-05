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

public import Papers.arxiv_2606_25612.WordRAMWitnessScan
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Shared Frame, Unique-Witness Extraction, and Isolation on the Word RAM

This module defines the shared `Fin (r + 64)` register frame (`wReg`, `embedCallee`,
`WitnessFrame`, `WitnessDisjoint`) and compiles the first two composed deterministic witness
subroutines on top of any `mm : RectMatMulSubroutine σ T r`:

* `uniqueWitnessCode mm`: implements `uniqueWitnessUpdate A B U W` using 2 masked/weighted matrix
  multiplications and `mergeWitnessCode`.
* `isolateCode mm`: implements `isolateAndUpdate A B q K U W` via `q^2` iterations of
  `isoMaskCode` followed by `uniqueWitnessCode mm`.

## Main definitions

* `Papers.arxiv_2606_25612.wReg`, `Papers.arxiv_2606_25612.embedCallee`
* `Papers.arxiv_2606_25612.witnessScratch`, `Papers.arxiv_2606_25612.witnessWordBound`
* `Papers.arxiv_2606_25612.WitnessFrame`, `Papers.arxiv_2606_25612.WitnessDisjoint`
* `Papers.arxiv_2606_25612.uniqueWitnessCode`, `Papers.arxiv_2606_25612.isolateCode`

## Main results

* `Papers.arxiv_2606_25612.uniqueWitnessCode_spec`
* `Papers.arxiv_2606_25612.isolateCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Shared `Fin (r + 64)` frame and memory layout -/

/-- Caller registers of the deterministic witness algorithm, sitting strictly above callee slots
`0 .. r + 21` inside `Fin (r + 64)`. -/
@[expose] def wReg (r : ℕ) (k : Fin 42) : Fin (r + 64) := ⟨r + 22 + k.val, by omega⟩

theorem wReg_eq_iff {r : ℕ} {i j : Fin 42} : wReg r i = wReg r j ↔ i = j := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [wReg] at this; omega
  · rintro rfl; rfl

/-- Embed a `k`-register callee (`k ≤ r + 22`) into the low register bank `0 .. k - 1` of
`Fin (r + 64)`. -/
@[expose] def embedCallee (r k : ℕ) (hk : k ≤ r + 22) (j : Fin k) : Fin (r + 64) :=
  ⟨j.val, by omega⟩

/-- Value projection of `embedCallee`. -/
theorem embedCallee_eq_mk (r k : ℕ) (hk : k ≤ r + 22) (j : Fin k) :
    embedCallee r k hk j = ⟨j.val, by omega⟩ := rfl

theorem embedCallee_injective (r k : ℕ) (hk : k ≤ r + 22) :
    Function.Injective (embedCallee r k hk) := by
  intro i j h; ext; have := congrArg Fin.val h; simpa [embedCallee] using this

theorem wReg_ne_embedCallee {r k : ℕ} (hk : k ≤ r + 22) (l : Fin 42) (j : Fin k) :
    wReg r l ≠ embedCallee r k hk j := by
  intro h; have := congrArg Fin.val h; simp only [wReg, embedCallee] at this; omega

/-- Total scratch words required by `detWitnessCode mm` on `a × n` by `n × n`. -/
@[expose] def witnessScratch {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) (a n : ℕ) : ℕ :=
  2 * n + 6 * (a * n) + mm.scratch n

/-- Additive breakdown of `witnessScratch`. -/
theorem witnessScratch_eq_add {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) (a n : ℕ) :
    witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl

/-- Word-size envelope covering every intermediate value and address in `detWitnessCode mm`. -/
@[expose] def witnessWordBound {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) (a n baseA baseB baseW baseScr : ℕ) : ℕ :=
  max (max (baseA + a * n) (baseB + n * n))
    (max (baseW + a * n) (baseScr + witnessScratch mm a n)) +
    n ^ 3 +
    findPrime (2048 * (Nat.log 2 n + 1) ^ 4) * findPrime (2048 * (Nat.log 2 n + 1) ^ 4) +
    findPrime (49152 * (Nat.log 2 n + 1) ^ 4) * findPrime (49152 * (Nat.log 2 n + 1) ^ 4) +
    8 * (Nat.log 2 n + 1) * n + 4 * (a * n) + 10 * n + 10 * a +
    100000 * (Nat.log 2 n + 1) ^ 4 + 100

/-- Additive decomposition of `witnessWordBound`. -/
theorem witnessWordBound_eq_sum {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}
    (mm : RectMatMulSubroutine σ T r) (a n baseA baseB baseW baseScr : ℕ) :
    witnessWordBound mm a n baseA baseB baseW baseScr =
      max (max (baseA + a * n) (baseB + n * n))
        (max (baseW + a * n) (baseScr + witnessScratch mm a n)) +
        n ^ 3 +
        findPrime (2048 * (Nat.log 2 n + 1) ^ 4) * findPrime (2048 * (Nat.log 2 n + 1) ^ 4) +
        findPrime (49152 * (Nat.log 2 n + 1) ^ 4) * findPrime (49152 * (Nat.log 2 n + 1) ^ 4) +
        8 * (Nat.log 2 n + 1) * n + 4 * (a * n) + 10 * n + 10 * a +
        100000 * (Nat.log 2 n + 1) ^ 4 + 100 := rfl

/-- Read-only register invariants maintained across all witness subroutines in `Fin (r + 64)`. -/
structure WitnessFrame {r : ℕ} (a n baseA baseB baseW baseScr chunk : ℕ)
    (s : Data (r + 64)) : Prop where
  hA : s.regs (wReg r 0) = a
  hN : s.regs (wReg r 1) = n
  hBaseA : s.regs (wReg r 2) = baseA
  hBaseB : s.regs (wReg r 3) = baseB
  hBaseW : s.regs (wReg r 4) = baseW
  hBaseScr : s.regs (wReg r 5) = baseScr
  hChunk : s.regs (wReg r 6) = chunk
  hSz : s.regs (wReg r 7) = a * n
  hBaseU : s.regs (wReg r 8) = baseScr
  hBaseU2 : s.regs (wReg r 9) = baseScr + n
  hBaseAM : s.regs (wReg r 10) = baseScr + 2 * n
  hBaseC0 : s.regs (wReg r 11) = baseScr + 2 * n + a * n
  hBaseC : s.regs (wReg r 12) = baseScr + 2 * n + 2 * (a * n)
  hBaseC2 : s.regs (wReg r 13) = baseScr + 2 * n + 3 * (a * n)
  hBaseSum : s.regs (wReg r 14) = baseScr + 2 * n + 4 * (a * n)
  hBaseAct : s.regs (wReg r 15) = baseScr + 2 * n + 5 * (a * n)
  hBaseMM : s.regs (wReg r 16) = baseScr + 2 * n + 6 * (a * n)
  hOne : s.regs (wReg r 17) = 1
  hZero : s.regs (wReg r 18) = 0

theorem WitnessFrame.of_agree {r a n baseA baseB baseW baseScr chunk : ℕ}
    {s t : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hag : ∀ l : Fin 42, l.val < 19 → t.regs (wReg r l) = s.regs (wReg r l)) :
    WitnessFrame a n baseA baseB baseW baseScr chunk t where
  hA := (hag 0 (by decide)).trans hf.hA
  hN := (hag 1 (by decide)).trans hf.hN
  hBaseA := (hag 2 (by decide)).trans hf.hBaseA
  hBaseB := (hag 3 (by decide)).trans hf.hBaseB
  hBaseW := (hag 4 (by decide)).trans hf.hBaseW
  hBaseScr := (hag 5 (by decide)).trans hf.hBaseScr
  hChunk := (hag 6 (by decide)).trans hf.hChunk
  hSz := (hag 7 (by decide)).trans hf.hSz
  hBaseU := (hag 8 (by decide)).trans hf.hBaseU
  hBaseU2 := (hag 9 (by decide)).trans hf.hBaseU2
  hBaseAM := (hag 10 (by decide)).trans hf.hBaseAM
  hBaseC0 := (hag 11 (by decide)).trans hf.hBaseC0
  hBaseC := (hag 12 (by decide)).trans hf.hBaseC
  hBaseC2 := (hag 13 (by decide)).trans hf.hBaseC2
  hBaseSum := (hag 14 (by decide)).trans hf.hBaseSum
  hBaseAct := (hag 15 (by decide)).trans hf.hBaseAct
  hBaseMM := (hag 16 (by decide)).trans hf.hBaseMM
  hOne := (hag 17 (by decide)).trans hf.hOne
  hZero := (hag 18 (by decide)).trans hf.hZero

/-- Mutual disjointness of the input, output, and scratch memory blocks of `detWitnessCode`. -/
structure WitnessDisjoint (a n baseA baseB baseW baseScr scrTotal : ℕ) : Prop where
  hWA : DisjointRange baseW (a * n) baseA (a * n)
  hWB : DisjointRange baseW (a * n) baseB (n * n)
  hSA : DisjointRange baseScr scrTotal baseA (a * n)
  hSB : DisjointRange baseScr scrTotal baseB (n * n)
  hSW : DisjointRange baseScr scrTotal baseW (a * n)

theorem set_low_wReg {r : ℕ} (s : Data (r + 64)) (d : ℕ) (hd : d < r + 22)
    (v : ℕ) (l : Fin 42) :
    (s.set ⟨d, by omega⟩ v).regs (wReg r l) = s.regs (wReg r l) := by
  have hne : wReg r l ≠ ⟨d, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp only [wReg] at this; omega
  simp [Data.set_regs, Function.update_of_ne hne]

theorem disjoint_sub {b1 l1 b2 l2 b1' l1' : ℕ} (hd : DisjointRange b1 l1 b2 l2)
    (hlo : b1 ≤ b1') (hhi : b1' + l1' ≤ b1 + l1) : DisjointRange b1' l1' b2 l2 := by
  rcases hd with h | h
  · left; omega
  · right; omega

theorem fin_mat_addr_in {a n base : ℕ} (i : Fin a) (j : Fin n) :
    base ≤ base + i.val * n + j.val ∧ base + i.val * n + j.val < base + a * n := by
  have hm : (i.val + 1) * n ≤ a * n := Nat.mul_le_mul_right n i.isLt
  have ha' : i.val * n + n = (i.val + 1) * n := by ring
  have hj := j.isLt
  omega

theorem boolMatAt_iff_matAt {a n : ℕ} (M : Matrix (Fin a) (Fin n) Bool) (base : ℕ)
    (mem : ℕ → ℕ) : BoolMatAt M base mem ↔ MatAt (boolMatrixToNat M) base mem :=
  Iff.rfl

/-! ### `Fits` projection lemmas for `witnessWordBound` -/

section FitsHelpers

variable {σ : ℝ} {T : ℕ → ℕ} {r a n baseA baseB baseW baseScr w : ℕ}
variable {mm : RectMatMulSubroutine σ T r}

private theorem base_le_wb :
    baseA + a * n ≤ max (max (baseA + a * n) (baseB + n * n))
      (max (baseW + a * n) (baseScr + witnessScratch mm a n)) ∧
    baseB + n * n ≤ max (max (baseA + a * n) (baseB + n * n))
      (max (baseW + a * n) (baseScr + witnessScratch mm a n)) ∧
    baseW + a * n ≤ max (max (baseA + a * n) (baseB + n * n))
      (max (baseW + a * n) (baseScr + witnessScratch mm a n)) ∧
    baseScr + witnessScratch mm a n ≤ max (max (baseA + a * n) (baseB + n * n))
      (max (baseW + a * n) (baseScr + witnessScratch mm a n)) :=
  ⟨le_trans (le_max_left _ _) (le_max_left _ _),
   le_trans (le_max_right _ _) (le_max_left _ _),
   le_trans (le_max_left _ _) (le_max_right _ _),
   le_trans (le_max_right _ _) (le_max_right _ _)⟩

theorem fits_witness_maskMat (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {bM : ℕ} (hbM : bM + n ≤ baseScr + 2 * n) :
    Fits w (max (max (baseA + a * n) (bM + n)) (baseScr + 2 * n + a * n) + a + n + 4) := by
  obtain ⟨hbA, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_mm (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {bA bOut : ℕ} (hbA' : bA + a * n ≤ max (baseA + a * n) (baseScr + witnessScratch mm a n))
    (hbO' : bOut + a * n ≤ baseScr + 2 * n + 6 * (a * n)) :
    Fits w (max (max (bA + a * n) (baseB + n * n))
      (max (bOut + a * n) (baseScr + 2 * n + 6 * (a * n) + mm.scratch n)) + n ^ 3 + 16) := by
  obtain ⟨hbA, hbB, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_merge (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr)) :
    Fits w (max (max (baseW + a * n) (baseScr + 2 * n + 2 * (a * n) + a * n))
      (baseScr + 2 * n + 4 * (a * n) + a * n) + 4) := by
  obtain ⟨_, _, hbW, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_isoMask (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr)) :
    let K := Nat.log 2 n + 1
    let q := findPrime (49152 * K ^ 4)
    Fits w (max (baseScr + n) (baseScr + n + n) + q * q + n + K + 4) := by
  obtain ⟨_, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  have hK_le : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 4 := by
    have h1 : 1 ≤ Nat.log 2 n + 1 := by omega
    calc Nat.log 2 n + 1 = (Nat.log 2 n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.log 2 n + 1) ^ 4 := Nat.pow_le_pow_right h1 (by omega)
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_halvingMask
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr)) :
    let K := Nat.log 2 n + 1
    let p := findPrime (2048 * K ^ 4)
    Fits w (max (baseScr + n) (baseScr + n + n) + p * p + n + K + 4) := by
  obtain ⟨_, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  have hK_le : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 4 := by
    have h1 : 1 ≤ Nat.log 2 n + 1 := by omega
    calc Nat.log 2 n + 1 = (Nat.log 2 n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (Nat.log 2 n + 1) ^ 4 := Nat.pow_le_pow_right h1 (by omega)
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_bandScan (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr)) :
    let K := Nat.log 2 n + 1
    Fits w (max (max (baseScr + 2 * n + 5 * (a * n) + a * n)
      (baseScr + 2 * n + 2 * (a * n) + a * n))
      (baseScr + 2 * n + 3 * (a * n) + a * n) + 8 * K * n + a * n + 16) := by
  obtain ⟨_, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_small (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {v : ℕ} (hv : v ≤ 100000 * (Nat.log 2 n + 1) ^ 4 + 100) : Fits w v :=
  hfit.of_le (by dsimp only [witnessWordBound]; omega)

theorem fits_witness_scrBlock (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {b1 l1 b2 l2 : ℕ} (h1 : b1 + l1 ≤ baseScr + witnessScratch mm a n)
    (h2 : b2 + l2 ≤ baseScr + witnessScratch mm a n) :
    Fits w (max (b1 + l1) (b2 + l2) + 2) := by
  obtain ⟨_, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

/-- `baseScr + witnessScratch` fits within `witnessWordBound`. -/
theorem witnessWordBound_ge_baseScr :
    baseScr + witnessScratch mm a n ≤ witnessWordBound mm a n baseA baseB baseW baseScr := by
  obtain ⟨_, _, _, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  dsimp only [witnessWordBound]; omega

/-- `baseW + a * n + 2` fits within `witnessWordBound`. -/
theorem fits_witness_baseW (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr)) :
    Fits w (baseW + a * n + 2) := by
  obtain ⟨_, _, hbW, _⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

/-- Linear terms `4 * (a * n) + 10 * n + 10 * a + 100` fit within `witnessWordBound`. -/
theorem fits_witness_linear (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {v : ℕ} (hv : v ≤ 4 * (a * n) + 10 * n + 10 * a + 100) : Fits w v :=
  hfit.of_le (by dsimp only [witnessWordBound]; omega)

/-- Initialization of active bitmaps fits within `witnessWordBound`. -/
theorem fits_witness_initActive (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    :
    Fits w (max (max (baseW + a * n) (baseScr + 2 * n + a * n + a * n))
      (baseScr + 2 * n + 5 * (a * n) + a * n) + 4) := by
  obtain ⟨_, _, hbW, hbS⟩ := base_le_wb (mm := mm) (a := a) (n := n) (baseA := baseA)
    (baseB := baseB) (baseW := baseW) (baseScr := baseScr)
  have hscr : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  exact hfit.of_le (by dsimp only [witnessWordBound]; omega)

end FitsHelpers

/-! ### Reusable callee argument-copy builders -/

section PrepHelpers

variable {r : ℕ}

/-- Copy `wReg r 0, 1, 2, maskReg, 10, flagReg` into callee registers `0..5` for
`buildMaskMatCode`. -/
def prepMaskMat (r : ℕ) (maskReg flagReg : Fin 42) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let rA := wReg r 0; let rN := wReg r 1; let rBA := wReg r 2
  let rBM := wReg r maskReg; let rBAM := wReg r 10; let rFl := wReg r flagReg
  ram[ c0 ← rA; c1 ← rN; c2 ← rBA; c3 ← rBM; c4 ← rBAM; c5 ← rFl ]

/-- Copy `a, n, baseIn, baseB, baseOut, baseMM, chunk` into callee registers `r..r+6` for
`splitMatMulCode mm`. -/
def prepSplitMM (r : ℕ) (inReg outReg : Fin 42) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨r, by omega⟩; let c1 : Fin (r + 64) := ⟨r + 1, by omega⟩
  let c2 : Fin (r + 64) := ⟨r + 2, by omega⟩; let c3 : Fin (r + 64) := ⟨r + 3, by omega⟩
  let c4 : Fin (r + 64) := ⟨r + 4, by omega⟩; let c5 : Fin (r + 64) := ⟨r + 5, by omega⟩
  let c6 : Fin (r + 64) := ⟨r + 6, by omega⟩
  let rA := wReg r 0; let rN := wReg r 1; let rIn := wReg r inReg
  let rBB := wReg r 3; let rOut := wReg r outReg; let rMM := wReg r 16; let rCh := wReg r 6
  ram[ c0 ← rA; c1 ← rN; c2 ← rIn; c3 ← rBB; c4 ← rOut; c5 ← rMM; c6 ← rCh ]

theorem isRandFree_prepMaskMat (r : ℕ) (m f : Fin 42) : (prepMaskMat r m f).IsRandFree := by
  simp [prepMaskMat, Code.IsRandFree]

theorem not_readsWidth_prepMaskMat (r : ℕ) (m f : Fin 42) : ¬ (prepMaskMat r m f).ReadsWidth := by
  simp [prepMaskMat, Code.ReadsWidth, Op.ReadsWidth]

theorem isRandFree_prepSplitMM (r : ℕ) (i o : Fin 42) : (prepSplitMM r i o).IsRandFree := by
  simp [prepSplitMM, Code.IsRandFree]

theorem not_readsWidth_prepSplitMM (r : ℕ) (i o : Fin 42) : ¬ (prepSplitMM r i o).ReadsWidth := by
  simp [prepSplitMM, Code.ReadsWidth, Op.ReadsWidth]

theorem exec_prepMaskMat {r w a n baseA baseB baseW baseScr chunk : ℕ}
    {maskReg flagReg : Fin 42} {maskVal flagVal : ℕ} {s : Data (r + 64)}
    (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hm : s.regs (wReg r maskReg) = maskVal) (hfl : s.regs (wReg r flagReg) = flagVal) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepMaskMat r maskReg flagReg) s t 6 ∧
      t.regs ⟨0, by omega⟩ = a ∧ t.regs ⟨1, by omega⟩ = n ∧
      t.regs ⟨2, by omega⟩ = baseA ∧ t.regs ⟨3, by omega⟩ = maskVal ∧
      t.regs ⟨4, by omega⟩ = baseScr + 2 * n ∧ t.regs ⟨5, by omega⟩ = flagVal ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨0, by omega⟩ a
  let t2 := t1.set ⟨1, by omega⟩ n
  let t3 := t2.set ⟨2, by omega⟩ baseA
  let t4 := t3.set ⟨3, by omega⟩ maskVal
  let t5 := t4.set ⟨4, by omega⟩ (baseScr + 2 * n)
  let t6 := t5.set ⟨5, by omega⟩ flagVal
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 0))) s t1 1 :=
    execCopy hf.hA
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨1, by omega⟩ (wReg r 1))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 0 (by omega)]; exact hf.hN)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨2, by omega⟩ (wReg r 2))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]; exact hf.hBaseA)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨3, by omega⟩ (wReg r maskReg))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hm)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨4, by omega⟩ (wReg r 10))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega),
        set_low_wReg _ 0 (by omega)]
      exact hf.hBaseAM)
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨5, by omega⟩ (wReg r flagReg))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega),
        set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hfl)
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

theorem exec_prepSplitMM {r w a n baseA baseB baseW baseScr chunk : ℕ}
    {inReg outReg : Fin 42} {inVal outVal : ℕ} {s : Data (r + 64)}
    (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hin : s.regs (wReg r inReg) = inVal) (hout : s.regs (wReg r outReg) = outVal) :
    ∃ t : Data (r + 64),
      ExecWithin w (prepSplitMM r inReg outReg) s t 7 ∧
      t.regs ⟨r, by omega⟩ = a ∧ t.regs ⟨r + 1, by omega⟩ = n ∧
      t.regs ⟨r + 2, by omega⟩ = inVal ∧ t.regs ⟨r + 3, by omega⟩ = baseB ∧
      t.regs ⟨r + 4, by omega⟩ = outVal ∧
      t.regs ⟨r + 5, by omega⟩ = baseScr + 2 * n + 6 * (a * n) ∧
      t.regs ⟨r + 6, by omega⟩ = chunk ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨r, by omega⟩ a
  let t2 := t1.set ⟨r + 1, by omega⟩ n
  let t3 := t2.set ⟨r + 2, by omega⟩ inVal
  let t4 := t3.set ⟨r + 3, by omega⟩ baseB
  let t5 := t4.set ⟨r + 4, by omega⟩ outVal
  let t6 := t5.set ⟨r + 5, by omega⟩ (baseScr + 2 * n + 6 * (a * n))
  let t7 := t6.set ⟨r + 6, by omega⟩ chunk
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨r, by omega⟩ (wReg r 0))) s t1 1 :=
    execCopy hf.hA
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 1, by omega⟩ (wReg r 1))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ r (by omega)]; exact hf.hN)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 2, by omega⟩ (wReg r inReg))) t2 t3 1 :=
    execCopy (by
      rw [set_low_wReg _ (r + 1) (by omega), set_low_wReg _ r (by omega)]; exact hin)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 3, by omega⟩ (wReg r 3))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ (r + 2) (by omega), set_low_wReg _ (r + 1) (by omega),
        set_low_wReg _ r (by omega)]
      exact hf.hBaseB)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 4, by omega⟩ (wReg r outReg))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ (r + 3) (by omega), set_low_wReg _ (r + 2) (by omega),
        set_low_wReg _ (r + 1) (by omega), set_low_wReg _ r (by omega)]
      exact hout)
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 5, by omega⟩ (wReg r 16))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ (r + 4) (by omega), set_low_wReg _ (r + 3) (by omega),
        set_low_wReg _ (r + 2) (by omega), set_low_wReg _ (r + 1) (by omega),
        set_low_wReg _ r (by omega)]
      exact hf.hBaseMM)
  have e7 : ExecWithin (B := .standard) w (.op (.copy ⟨r + 6, by omega⟩ (wReg r 6))) t6 t7 1 :=
    execCopy (by
      rw [set_low_wReg _ (r + 5) (by omega), set_low_wReg _ (r + 4) (by omega),
        set_low_wReg _ (r + 3) (by omega), set_low_wReg _ (r + 2) (by omega),
        set_low_wReg _ (r + 1) (by omega), set_low_wReg _ r (by omega)]
      exact hf.hChunk)
  refine ⟨t7, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by omega),
    by simp [t7, t6, t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, t2, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, Fin.ext_iff],
    by simp [t7, t6, t5, t4, Fin.ext_iff],
    by simp [t7, t6, t5, Fin.ext_iff],
    by simp [t7, t6, Fin.ext_iff], by simp [t7],
    by simp [t7, t6, t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t7, t6, t5, t4, t3, t2, t1]
      rw [set_low_wReg _ (r + 6) (by omega), set_low_wReg _ (r + 5) (by omega),
        set_low_wReg _ (r + 4) (by omega), set_low_wReg _ (r + 3) (by omega),
        set_low_wReg _ (r + 2) (by omega), set_low_wReg _ (r + 1) (by omega),
        set_low_wReg _ r (by omega)]⟩

end PrepHelpers

/-! ### Subroutine 1: `uniqueWitnessCode mm` -/

section UniqueWitness

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def uwPrepMerge (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩
  let rSz := wReg r 7; let rN := wReg r 1; let rBW := wReg r 4
  let rBC := wReg r 12; let rBS := wReg r 14
  ram[ c0 ← rSz; c1 ← rN; c2 ← rBW; c3 ← rBC; c4 ← rBS ]

/-- Exact Word-RAM instruction budget for `uniqueWitnessCode mm`. -/
@[expose] def uwTime (T : ℕ → ℕ) (a n chunk : ℕ) : ℕ :=
  2 * (((a + chunk - 1) / chunk) * (T n + 14) + 3) +
  2 * (a * (n * 13 + 8) + 6) + (a * n * 17 + 4) + 32

/-- Perform one `uniqueWitnessUpdate` using the mask stored at `baseU2`, updating `W` at `baseW`
and using only scratch blocks `baseAM`, `baseC`, `baseSum`, `baseMM`. -/
def uniqueWitnessCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  .seq (prepMaskMat r 9 18)
    (.seq (buildMaskMatCode.rename (embedCallee r 14 (by omega)))
      (.seq (prepSplitMM r 10 12)
        (.seq ((splitMatMulCode mm).rename (embedCallee r (r + 12) (by omega)))
          (.seq (prepMaskMat r 9 17)
            (.seq (buildMaskMatCode.rename (embedCallee r 14 (by omega)))
              (.seq (prepSplitMM r 10 14)
                (.seq ((splitMatMulCode mm).rename (embedCallee r (r + 12) (by omega)))
                  (.seq (uwPrepMerge r)
                    (mergeWitnessCode.rename (embedCallee r 14 (by omega)))))))))))

theorem isRandFree_uniqueWitnessCode (mm : RectMatMulSubroutine σ T r) :
    (uniqueWitnessCode mm).IsRandFree := by
  simp only [uniqueWitnessCode, uwPrepMerge, Code.IsRandFree, true_and, and_true,
    isRandFree_prepMaskMat, isRandFree_prepSplitMM]
  exact ⟨isRandFree_rename _ isRandFree_buildMaskMatCode,
    isRandFree_rename _ (isRandFree_splitMatMulCode mm),
    isRandFree_rename _ isRandFree_buildMaskMatCode,
    isRandFree_rename _ (isRandFree_splitMatMulCode mm),
    isRandFree_rename _ isRandFree_mergeWitnessCode⟩

theorem not_readsWidth_uniqueWitnessCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (uniqueWitnessCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedCallee r 14 (by omega)) not_readsWidth_buildMaskMatCode
  have h2 := not_readsWidth_rename (embedCallee r (r + 12) (by omega))
    (not_readsWidth_splitMatMulCode mm)
  have h3 := not_readsWidth_rename (embedCallee r 14 (by omega)) not_readsWidth_mergeWitnessCode
  simp [uniqueWitnessCode, uwPrepMerge, not_readsWidth_prepMaskMat, not_readsWidth_prepSplitMM,
    Code.ReadsWidth, Op.ReadsWidth, h1, h2, h3]

private theorem exec_uwPrepMerge {r w a n baseA baseB baseW baseScr chunk : ℕ}
    {s : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s) :
    ∃ t : Data (r + 64),
      ExecWithin w (uwPrepMerge r) s t 5 ∧
      t.regs ⟨0, by omega⟩ = a * n ∧ t.regs ⟨1, by omega⟩ = n ∧
      t.regs ⟨2, by omega⟩ = baseW ∧ t.regs ⟨3, by omega⟩ = baseScr + 2 * n + 2 * (a * n) ∧
      t.regs ⟨4, by omega⟩ = baseScr + 2 * n + 4 * (a * n) ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨0, by omega⟩ (a * n)
  let t2 := t1.set ⟨1, by omega⟩ n
  let t3 := t2.set ⟨2, by omega⟩ baseW
  let t4 := t3.set ⟨3, by omega⟩ (baseScr + 2 * n + 2 * (a * n))
  let t5 := t4.set ⟨4, by omega⟩ (baseScr + 2 * n + 4 * (a * n))
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨0, by omega⟩ (wReg r 7))) s t1 1 :=
    execCopy hf.hSz
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨1, by omega⟩ (wReg r 1))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 0 (by omega)]; exact hf.hN)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨2, by omega⟩ (wReg r 4))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]; exact hf.hBaseW)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨3, by omega⟩ (wReg r 12))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]
      exact hf.hBaseC)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨4, by omega⟩ (wReg r 14))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega), set_low_wReg _ 1 (by omega),
        set_low_wReg _ 0 (by omega)]
      exact hf.hBaseSum)
  refine ⟨t5, (e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega),
    by simp [t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t5, t4, t3, t2, Fin.ext_iff],
    by simp [t5, t4, t3, Fin.ext_iff],
    by simp [t5, t4, Fin.ext_iff], by simp [t5],
    by simp [t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t5, t4, t3, t2, t1]
      rw [set_low_wReg _ 4 (by omega), set_low_wReg _ 3 (by omega), set_low_wReg _ 2 (by omega),
        set_low_wReg _ 1 (by omega), set_low_wReg _ 0 (by omega)]⟩

/-- Correctness of `uniqueWitnessCode mm`: updates `W` at `baseW` to `uniqueWitnessUpdate A B U2 W`
using mask `U2` at `baseU2 = baseScr + n`, preserving all caller registers `wReg r l`, `baseU`,
`baseU2`, `baseC0`, `baseAct`, and all memory outside `[baseW, baseW+a*n) ∪ scratch`. -/
theorem uniqueWitnessCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w : ℕ} (hn : 1 ≤ n)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U2 : Fin n → Bool) (W : Matrix (Fin a) (Fin n) (Option (Fin n)))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x)
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem)
    (hU2 : MaskAt U2 (baseScr + n) x.mem) (hW : WitnessMatAt W baseW x.mem) :
    ∃ y : Data (r + 64),
      ExecWithin w (uniqueWitnessCode mm) x y (uwTime T a n chunk) ∧
      WitnessMatAt (uniqueWitnessUpdate A B U2 W) baseW y.mem ∧
      (∀ l : Fin 42, y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, baseScr ≤ addr → addr < baseScr + 2 * n → y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  set bU2 := baseScr + n
  set bAM := baseScr + 2 * n
  set bC := baseScr + 2 * n + 2 * (a * n)
  set bSum := baseScr + 2 * n + 4 * (a * n)
  set bMM := baseScr + 2 * n + 6 * (a * n)
  have hdAM_A : DisjointRange bAM (a * n) baseA (a * n) := disjoint_sub hd.hSA (by omega) (by omega)
  have hdC_A : DisjointRange bC (a * n) baseA (a * n) := disjoint_sub hd.hSA (by omega) (by omega)
  have hdMM_A : DisjointRange bMM (mm.scratch n) baseA (a * n) :=
    disjoint_sub hd.hSA (by omega) (by omega)
  have hdAM_B : DisjointRange bAM (a * n) baseB (n * n) := disjoint_sub hd.hSB (by omega) (by omega)
  have hdC_B : DisjointRange bC (a * n) baseB (n * n) := disjoint_sub hd.hSB (by omega) (by omega)
  have hdSum_B : DisjointRange bSum (a * n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hdMM_B : DisjointRange bMM (mm.scratch n) baseB (n * n) :=
    disjoint_sub hd.hSB (by omega) (by omega)
  have hdAM_W : DisjointRange bAM (a * n) baseW (a * n) := disjoint_sub hd.hSW (by omega) (by omega)
  have hdC_W : DisjointRange bC (a * n) baseW (a * n) := disjoint_sub hd.hSW (by omega) (by omega)
  have hdSum_W : DisjointRange bSum (a * n) baseW (a * n) :=
    disjoint_sub hd.hSW (by omega) (by omega)
  have hdMM_W : DisjointRange bMM (mm.scratch n) baseW (a * n) :=
    disjoint_sub hd.hSW (by omega) (by omega)
  have hdAM_U2 : DisjointRange bAM (a * n) bU2 n := Or.inr (by omega)
  have hdC_AM : DisjointRange bC (a * n) bAM (a * n) := Or.inr (by omega)
  have hdSum_AM : DisjointRange bSum (a * n) bAM (a * n) := Or.inr (by omega)
  have hdMM_AM : DisjointRange bMM (mm.scratch n) bAM (a * n) := Or.inr (by omega)
  have hdMM_C : DisjointRange bMM (mm.scratch n) bC (a * n) := Or.inr (by omega)
  have hdMM_Sum : DisjointRange bMM (mm.scratch n) bSum (a * n) := Or.inr (by omega)
  have hdSum_C : DisjointRange bSum (a * n) bC (a * n) := Or.inr (by omega)
  have hdC_U2 : DisjointRange bC (a * n) bU2 n := Or.inr (by omega)
  have hdMM_U2 : DisjointRange bMM (mm.scratch n) bU2 n := Or.inr (by omega)
  have hfit_mask := fits_witness_maskMat hfit (bM := bU2) (by omega)
  have hfit_mmC := fits_witness_mm hfit (bA := bAM) (bOut := bC)
    (le_trans (by omega) (le_max_right _ _)) (by omega)
  have hfit_mmS := fits_witness_mm hfit (bA := bAM) (bOut := bSum)
    (le_trans (by omega) (le_max_right _ _)) (by omega)
  have hfit_mg := fits_witness_merge hfit
  have htime : 6 + ((a * (n * 13 + 8) + 6) + (7 + ((((a + chunk - 1) / chunk) * (T n + 14) + 3) +
      (6 + ((a * (n * 13 + 8) + 6) + (7 + ((((a + chunk - 1) / chunk) * (T n + 14) + 3) +
      (5 + (a * n * 17 + 4))))))))) ≤ uwTime T a n chunk := by unfold uwTime; omega
  have hreg_u : ∀ addr, baseScr ≤ addr → addr < baseScr + 2 * n →
      ¬ (baseW ≤ addr ∧ addr < baseW + a * n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC ≤ addr ∧ addr < bC + a * n) ∧ ¬ (bSum ≤ addr ∧ addr < bSum + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) := fun addr hlo hhi ↦
    ⟨fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ h, by omega, by omega, by omega, by omega⟩
  have hreg_c0 : ∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
      ¬ (baseW ≤ addr ∧ addr < baseW + a * n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC ≤ addr ∧ addr < bC + a * n) ∧ ¬ (bSum ≤ addr ∧ addr < bSum + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) := fun addr hlo hhi ↦
    ⟨fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ h, by omega, by omega, by omega, by omega⟩
  have hreg_act : ∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr →
      addr < baseScr + 2 * n + 6 * (a * n) →
      ¬ (baseW ≤ addr ∧ addr < baseW + a * n) ∧ ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧
      ¬ (bC ≤ addr ∧ addr < bC + a * n) ∧ ¬ (bSum ≤ addr ∧ addr < bSum + a * n) ∧
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) := fun addr hlo hhi ↦
    ⟨fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ h, by omega, by omega, by omega, by omega⟩
  have hreg_out : ∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) ∧ ¬ (bC ≤ addr ∧ addr < bC + a * n) ∧
      ¬ (bSum ≤ addr ∧ addr < bSum + a * n) ∧ ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) :=
    fun addr hsc ↦ ⟨by omega, by omega, by omega, by omega⟩
  -- Step 1: build maskedNatMat A U2 at bAM
  obtain ⟨s1, hs1_ex, hs1_0, hs1_1, hs1_2, hs1_3, hs1_4, hs1_5, hs1_mem, hs1_reg⟩ :=
    exec_prepMaskMat hf hf.hBaseU2 hf.hZero
  obtain ⟨s2, hs2_ex, ⟨hs2_mat, hs2_fr⟩, hs2_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 14 (by omega))
    (buildMaskMatCode_spec (a := a) (n := n) (flag := 0) (w := w) A U2 baseA bU2 bAM
      hdAM_A hdAM_U2 hfit_mask
      (x := s1.comap (embedCallee r 14 (by omega)))
      hs1_0 hs1_1 hs1_2 hs1_3 hs1_4 hs1_5 (hs1_mem ▸ hA) (hs1_mem ▸ hU2))
  dsimp only [Data.comap, ite_false, show (0 : ℕ) ≠ 1 by omega] at hs2_mat hs2_fr
  have hs2_w : ∀ l : Fin 42, s2.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs2_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (hs1_reg l)
  have hs2_f : WitnessFrame a n baseA baseB baseW baseScr chunk s2 :=
    hf.of_agree (fun l _ ↦ hs2_w l)
  have hs2_out : ∀ addr, ¬ (bAM ≤ addr ∧ addr < bAM + a * n) → s2.mem addr = x.mem addr :=
    fun addr h ↦ (hs2_fr addr h).trans (by rw [hs1_mem])
  -- Step 2: C := maskedNatMat A U2 * B at bC
  obtain ⟨s3, hs3_ex, hs3_0, hs3_1, hs3_2, hs3_3, hs3_4, hs3_5, hs3_6, hs3_mem, hs3_reg⟩ :=
    exec_prepSplitMM hs2_f hs2_f.hBaseAM hs2_f.hBaseC
  have hs3_B : MatAt (boolMatrixToNat B) baseB (s3.comap (embedCallee r (r + 12) (by omega))).mem :=
    fun k j ↦ by
      dsimp only [Data.comap]
      rw [hs3_mem, hs2_out _ (fun h ↦ hdAM_B.not_mem_of_mem h (fin_mat_addr_in k j))]
      exact (boolMatAt_iff_matAt B baseB x.mem).mp hB k j
  obtain ⟨s4, hs4_ex, ⟨hs4_mat, _, hs4_fr⟩, hs4_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r (r + 12) (by omega))
    (splitMatMulCode_spec mm hn hchunk1 hchunk_le (maskedNatMat A U2) (boolMatrixToNat B)
      (fun i k ↦ by simp only [maskedNatMat_apply]; split_ifs <;> omega)
      (fun k j ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
      bAM baseB bC bMM hdC_AM hdC_B hdMM_AM hdMM_B hdMM_C hfit_mmC
      (x := s3.comap (embedCallee r (r + 12) (by omega)))
      hs3_0 hs3_1 hs3_2 hs3_3 hs3_4 hs3_5 hs3_6 (hs3_mem ▸ hs2_mat) hs3_B)
  dsimp only [Data.comap] at hs4_mat hs4_fr
  have hs4_w : ∀ l : Fin 42, s4.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs4_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs3_reg l).trans (hs2_w l))
  have hs4_f : WitnessFrame a n baseA baseB baseW baseScr chunk s4 :=
    hf.of_agree (fun l _ ↦ hs4_w l)
  have hs4_out : ∀ addr, ¬ (bAM ≤ addr ∧ addr < bAM + a * n) →
      ¬ (bC ≤ addr ∧ addr < bC + a * n) → ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) →
      s4.mem addr = x.mem addr := fun addr h1 h2 h3 ↦
    (hs4_fr addr h2 h3).trans (by rw [hs3_mem]; exact hs2_out addr h1)
  -- Step 3: build weightedNatMat A U2 at bAM
  obtain ⟨s5, hs5_ex, hs5_0, hs5_1, hs5_2, hs5_3, hs5_4, hs5_5, hs5_mem, hs5_reg⟩ :=
    exec_prepMaskMat hs4_f hs4_f.hBaseU2 hs4_f.hOne
  have hs5_A : BoolMatAt A baseA (s5.comap (embedCallee r 14 (by omega))).mem := fun i k ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseA) i k
    rw [hs5_mem, hs4_out _ (fun h ↦ hdAM_A.not_mem_of_mem h hin)
      (fun h ↦ hdC_A.not_mem_of_mem h hin) (fun h ↦ hdMM_A.not_mem_of_mem h hin)]
    exact hA i k
  have hs5_U2 : MaskAt U2 bU2 (s5.comap (embedCallee r 14 (by omega))).mem := fun k ↦ by
    dsimp only [Data.comap]
    have hin : bU2 ≤ bU2 + k.val ∧ bU2 + k.val < bU2 + n := ⟨Nat.le_add_right _ _, by
      have := k.isLt; omega⟩
    rw [hs5_mem, hs4_out _ (fun h ↦ hdAM_U2.not_mem_of_mem h hin)
      (fun h ↦ hdC_U2.not_mem_of_mem h hin) (fun h ↦ hdMM_U2.not_mem_of_mem h hin)]
    exact hU2 k
  obtain ⟨s6, hs6_ex, ⟨hs6_mat, hs6_fr⟩, hs6_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 14 (by omega))
    (buildMaskMatCode_spec (a := a) (n := n) (flag := 1) (w := w) A U2 baseA bU2 bAM
      hdAM_A hdAM_U2 hfit_mask
      (x := s5.comap (embedCallee r 14 (by omega)))
      hs5_0 hs5_1 hs5_2 hs5_3 hs5_4 hs5_5 hs5_A hs5_U2)
  dsimp only [Data.comap, ite_true] at hs6_mat hs6_fr
  have hs6_w : ∀ l : Fin 42, s6.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs6_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs5_reg l).trans (hs4_w l))
  have hs6_f : WitnessFrame a n baseA baseB baseW baseScr chunk s6 :=
    hf.of_agree (fun l _ ↦ hs6_w l)
  -- Step 4: Sum := weightedNatMat A U2 * B at bSum
  obtain ⟨s7, hs7_ex, hs7_0, hs7_1, hs7_2, hs7_3, hs7_4, hs7_5, hs7_6, hs7_mem, hs7_reg⟩ :=
    exec_prepSplitMM hs6_f hs6_f.hBaseAM hs6_f.hBaseSum
  have hs7_B : MatAt (boolMatrixToNat B) baseB
      (s7.comap (embedCallee r (r + 12) (by omega))).mem := fun k j ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseB) k j
    rw [hs7_mem, hs6_fr _ (fun h ↦ hdAM_B.not_mem_of_mem h hin), hs5_mem,
      hs4_out _ (fun h ↦ hdAM_B.not_mem_of_mem h hin)
        (fun h ↦ hdC_B.not_mem_of_mem h hin) (fun h ↦ hdMM_B.not_mem_of_mem h hin)]
    exact (boolMatAt_iff_matAt B baseB x.mem).mp hB k j
  obtain ⟨s8, hs8_ex, ⟨hs8_mat, _, hs8_fr⟩, hs8_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r (r + 12) (by omega))
    (splitMatMulCode_spec mm hn hchunk1 hchunk_le (weightedNatMat A U2) (boolMatrixToNat B)
      (fun i k ↦ by
        simp only [weightedNatMat_apply]; split_ifs
        · exact le_of_lt k.isLt
        · exact Nat.zero_le n)
      (fun k j ↦ by simp only [boolMatrixToNat_apply]; split_ifs <;> omega)
      bAM baseB bSum bMM hdSum_AM hdSum_B hdMM_AM hdMM_B hdMM_Sum hfit_mmS
      (x := s7.comap (embedCallee r (r + 12) (by omega)))
      hs7_0 hs7_1 hs7_2 hs7_3 hs7_4 hs7_5 hs7_6 (hs7_mem ▸ hs6_mat) hs7_B)
  dsimp only [Data.comap] at hs8_mat hs8_fr
  have hs8_w : ∀ l : Fin 42, s8.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs8_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs7_reg l).trans (hs6_w l))
  have hs8_f : WitnessFrame a n baseA baseB baseW baseScr chunk s8 :=
    hf.of_agree (fun l _ ↦ hs8_w l)
  have hs8_out : ∀ addr, ¬ (bAM ≤ addr ∧ addr < bAM + a * n) →
      ¬ (bC ≤ addr ∧ addr < bC + a * n) → ¬ (bSum ≤ addr ∧ addr < bSum + a * n) →
      ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) → s8.mem addr = x.mem addr :=
    fun addr h1 h2 h3 h4 ↦
      (hs8_fr addr h3 h4).trans (by
        rw [hs7_mem, hs6_fr addr h1, hs5_mem]; exact hs4_out addr h1 h2 h4)
  -- Step 5: mergeWitnessCode into baseW
  obtain ⟨s9, hs9_ex, hs9_0, hs9_1, hs9_2, hs9_3, hs9_4, hs9_mem, hs9_reg⟩ :=
    exec_uwPrepMerge hs8_f
  have hs9_W : WitnessMatAt W baseW (s9.comap (embedCallee r 14 (by omega))).mem := fun i j ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := baseW) i j
    rw [hs9_mem, hs8_out _ (fun h ↦ hdAM_W.not_mem_of_mem h hin)
      (fun h ↦ hdC_W.not_mem_of_mem h hin) (fun h ↦ hdSum_W.not_mem_of_mem h hin)
      (fun h ↦ hdMM_W.not_mem_of_mem h hin)]
    exact hW i j
  have hs9_C : MatAt (maskedNatMat A U2 * boolMatrixToNat B) bC
      (s9.comap (embedCallee r 14 (by omega))).mem := fun i j ↦ by
    dsimp only [Data.comap]
    have hin := fin_mat_addr_in (base := bC) i j
    rw [hs9_mem, hs8_fr _ (fun h ↦ hdSum_C.not_mem_of_mem h hin)
        (fun h ↦ hdMM_C.not_mem_of_mem h hin),
      hs7_mem, hs6_fr _ (fun h ↦ hdC_AM.symm.not_mem_of_mem h hin), hs5_mem]
    exact hs4_mat i j
  obtain ⟨s10, hs10_ex, ⟨hs10_W, hs10_fr⟩, hs10_reg⟩ := ExecWithin.rename_post
    (embedCallee_injective r 14 (by omega))
    (mergeWitnessCode_spec A B U2 W baseW bC bSum hdC_W.symm hdSum_W.symm hfit_mg
      (x := s9.comap (embedCallee r 14 (by omega)))
      hs9_0 hs9_1 hs9_2 hs9_3 hs9_4 hs9_W hs9_C (hs9_mem ▸ hs8_mat))
  dsimp only [Data.comap] at hs10_W hs10_fr
  have hs10_w : ∀ l : Fin 42, s10.regs (wReg r l) = x.regs (wReg r l) := fun l ↦
    (hs10_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans ((hs9_reg l).trans (hs8_w l))
  have hs10_keep : ∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
      ¬ (bAM ≤ addr ∧ addr < bAM + a * n) → ¬ (bC ≤ addr ∧ addr < bC + a * n) →
      ¬ (bSum ≤ addr ∧ addr < bSum + a * n) → ¬ (bMM ≤ addr ∧ addr < bMM + mm.scratch n) →
      s10.mem addr = x.mem addr := fun addr hw h1 h2 h3 h4 ↦
    (hs10_fr addr hw).trans (by rw [hs9_mem]; exact hs8_out addr h1 h2 h3 h4)
  refine ⟨s10,
    (hs1_ex.seq (hs2_ex.seq (hs3_ex.seq (hs4_ex.seq (hs5_ex.seq (hs6_ex.seq
      (hs7_ex.seq (hs8_ex.seq (hs9_ex.seq hs10_ex))))))))).mono htime,
    hs10_W, hs10_w,
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hreg_u addr hlo hhi; exact hs10_keep addr h1 h2 h3 h4 h5,
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hreg_c0 addr hlo hhi; exact hs10_keep addr h1 h2 h3 h4 h5,
    fun addr hlo hhi ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hreg_act addr hlo hhi; exact hs10_keep addr h1 h2 h3 h4 h5,
    fun addr hw hsc ↦ by
      obtain ⟨h2, h3, h4, h5⟩ := hreg_out addr hsc; exact hs10_keep addr hw h2 h3 h4 h5⟩

end UniqueWitness

/-! ### Subroutine 2: `isolateCode mm` -/

section Isolate

variable {σ : ℝ} {T : ℕ → ℕ} {r : ℕ}

private def isoPrepMask (r : ℕ) : Code .standard (r + 64) :=
  let c12 : Fin (r + 64) := ⟨12, by omega⟩; let c13 : Fin (r + 64) := ⟨13, by omega⟩
  let c14 : Fin (r + 64) := ⟨14, by omega⟩; let c15 : Fin (r + 64) := ⟨15, by omega⟩
  let c16 : Fin (r + 64) := ⟨16, by omega⟩; let c17 : Fin (r + 64) := ⟨17, by omega⟩
  let c18 : Fin (r + 64) := ⟨18, by omega⟩
  let rN := wReg r 1; let rQ := wReg r 21; let rK := wReg r 19
  let rAl := wReg r 37; let rY := wReg r 38; let rBU := wReg r 8; let rBU2 := wReg r 9
  ram[ c12 ← rN; c13 ← rQ; c14 ← rK; c15 ← rAl; c16 ← rY; c17 ← rBU; c18 ← rBU2 ]

private def isoInnerBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rY := wReg r 38; let rOne := wReg r 17
  .seq (isoPrepMask r)
    (.seq (isoMaskCode.rename (embedCallee r 22 (by omega)))
      (.seq (uniqueWitnessCode mm) (ram[ rY ← rY + rOne ])))

private def isoOuterBody (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rAl := wReg r 37; let rY := wReg r 38; let rQ := wReg r 21; let rOne := wReg r 17
  ram[
    rY ← #0;
    while rY < rQ do [ ⟪isoInnerBody mm⟫ ];
    rAl ← rAl + rOne
  ]

/-- Exact Word-RAM instruction budget for `isolateCode mm`. -/
@[expose] def isoTime (T : ℕ → ℕ) (a n chunk q K : ℕ) : ℕ :=
  q * (q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6) + 3

/-- Run `isolateAndUpdate A B q K U W` using mask `U` at `baseU`, updating `W` at `baseW`.
Expects `wReg r 19 = K`, `wReg r 21 = q`, plus `WitnessFrame`. -/
def isolateCode (mm : RectMatMulSubroutine σ T r) : Code .standard (r + 64) :=
  let rAl := wReg r 37; let rQ := wReg r 21
  ram[
    rAl ← #0;
    while rAl < rQ do [ ⟪isoOuterBody mm⟫ ]
  ]

theorem isRandFree_isolateCode (mm : RectMatMulSubroutine σ T r) :
    (isolateCode mm).IsRandFree := by
  simp only [isolateCode, isoOuterBody, isoInnerBody, isoPrepMask,
    Code.IsRandFree, true_and, and_true]
  exact ⟨isRandFree_rename _ isRandFree_isoMaskCode, isRandFree_uniqueWitnessCode mm⟩

theorem not_readsWidth_isolateCode (mm : RectMatMulSubroutine σ T r) :
    ¬ (isolateCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedCallee r 22 (by omega)) not_readsWidth_isoMaskCode
  have h2 := not_readsWidth_uniqueWitnessCode mm
  simp [isolateCode, isoOuterBody, isoInnerBody, isoPrepMask,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2]

private theorem exec_isoPrepMask {r w a n baseA baseB baseW baseScr chunk q K α y : ℕ}
    {s : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk s)
    (hK : s.regs (wReg r 19) = K) (hQ : s.regs (wReg r 21) = q)
    (hAl : s.regs (wReg r 37) = α) (hY : s.regs (wReg r 38) = y) :
    ∃ t : Data (r + 64),
      ExecWithin w (isoPrepMask r) s t 7 ∧
      t.regs ⟨12, by omega⟩ = n ∧ t.regs ⟨13, by omega⟩ = q ∧ t.regs ⟨14, by omega⟩ = K ∧
      t.regs ⟨15, by omega⟩ = α ∧ t.regs ⟨16, by omega⟩ = y ∧
      t.regs ⟨17, by omega⟩ = baseScr ∧ t.regs ⟨18, by omega⟩ = baseScr + n ∧
      t.mem = s.mem ∧ ∀ l : Fin 42, t.regs (wReg r l) = s.regs (wReg r l) := by
  let t1 := s.set ⟨12, by omega⟩ n
  let t2 := t1.set ⟨13, by omega⟩ q
  let t3 := t2.set ⟨14, by omega⟩ K
  let t4 := t3.set ⟨15, by omega⟩ α
  let t5 := t4.set ⟨16, by omega⟩ y
  let t6 := t5.set ⟨17, by omega⟩ baseScr
  let t7 := t6.set ⟨18, by omega⟩ (baseScr + n)
  have e1 : ExecWithin (B := .standard) w (.op (.copy ⟨12, by omega⟩ (wReg r 1))) s t1 1 :=
    execCopy hf.hN
  have e2 : ExecWithin (B := .standard) w (.op (.copy ⟨13, by omega⟩ (wReg r 21))) t1 t2 1 :=
    execCopy (by rw [set_low_wReg _ 12 (by omega)]; exact hQ)
  have e3 : ExecWithin (B := .standard) w (.op (.copy ⟨14, by omega⟩ (wReg r 19))) t2 t3 1 :=
    execCopy (by rw [set_low_wReg _ 13 (by omega), set_low_wReg _ 12 (by omega)]; exact hK)
  have e4 : ExecWithin (B := .standard) w (.op (.copy ⟨15, by omega⟩ (wReg r 37))) t3 t4 1 :=
    execCopy (by
      rw [set_low_wReg _ 14 (by omega), set_low_wReg _ 13 (by omega), set_low_wReg _ 12 (by omega)]
      exact hAl)
  have e5 : ExecWithin (B := .standard) w (.op (.copy ⟨16, by omega⟩ (wReg r 38))) t4 t5 1 :=
    execCopy (by
      rw [set_low_wReg _ 15 (by omega), set_low_wReg _ 14 (by omega), set_low_wReg _ 13 (by omega),
        set_low_wReg _ 12 (by omega)]
      exact hY)
  have e6 : ExecWithin (B := .standard) w (.op (.copy ⟨17, by omega⟩ (wReg r 8))) t5 t6 1 :=
    execCopy (by
      rw [set_low_wReg _ 16 (by omega), set_low_wReg _ 15 (by omega), set_low_wReg _ 14 (by omega),
        set_low_wReg _ 13 (by omega), set_low_wReg _ 12 (by omega)]
      exact hf.hBaseU)
  have e7 : ExecWithin (B := .standard) w (.op (.copy ⟨18, by omega⟩ (wReg r 9))) t6 t7 1 :=
    execCopy (by
      rw [set_low_wReg _ 17 (by omega), set_low_wReg _ 16 (by omega), set_low_wReg _ 15 (by omega),
        set_low_wReg _ 14 (by omega), set_low_wReg _ 13 (by omega), set_low_wReg _ 12 (by omega)]
      exact hf.hBaseU2)
  refine ⟨t7, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono (by omega),
    by simp [t7, t6, t5, t4, t3, t2, t1, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, t2, Fin.ext_iff],
    by simp [t7, t6, t5, t4, t3, Fin.ext_iff],
    by simp [t7, t6, t5, t4, Fin.ext_iff],
    by simp [t7, t6, t5, Fin.ext_iff],
    by simp [t7, t6, Fin.ext_iff], by simp [t7],
    by simp [t7, t6, t5, t4, t3, t2, t1], fun l ↦ by
      simp only [t7, t6, t5, t4, t3, t2, t1]
      rw [set_low_wReg _ 18 (by omega), set_low_wReg _ 17 (by omega), set_low_wReg _ 16 (by omega),
        set_low_wReg _ 15 (by omega), set_low_wReg _ 14 (by omega), set_low_wReg _ 13 (by omega),
        set_low_wReg _ 12 (by omega)]⟩

/-- Correctness of `isolateCode mm`: updates `W` at `baseW` to `isolateAndUpdate A B q K U W`,
preserving `wReg r l` for `l ∉ {37, 38}`, `baseU`, `baseC0`, `baseAct`, and outside memory. -/
theorem isolateCode_spec (mm : RectMatMulSubroutine σ T r)
    {a n chunk w : ℕ} (hn : 1 ≤ n)
    (hchunk1 : 1 ≤ chunk) (hchunk_le : chunk ≤ Nat.ceil ((n : ℝ) ^ σ))
    (A : Matrix (Fin a) (Fin n) Bool) (B : Matrix (Fin n) (Fin n) Bool)
    (U : Fin n → Bool) (W : Matrix (Fin a) (Fin n) (Option (Fin n)))
    (baseA baseB baseW baseScr : ℕ)
    (hd : WitnessDisjoint a n baseA baseB baseW baseScr (witnessScratch mm a n))
    (hfit : Fits w (witnessWordBound mm a n baseA baseB baseW baseScr))
    {x : Data (r + 64)} (hf : WitnessFrame a n baseA baseB baseW baseScr chunk x)
    (hK_reg : x.regs (wReg r 19) = Nat.log 2 n + 1)
    (hQ_reg : x.regs (wReg r 21) = findPrime (49152 * (Nat.log 2 n + 1) ^ 4))
    (hA : BoolMatAt A baseA x.mem) (hB : BoolMatAt B baseB x.mem)
    (hU : MaskAt U baseScr x.mem) (hW : WitnessMatAt W baseW x.mem) :
    let K := Nat.log 2 n + 1
    let q := findPrime (49152 * K ^ 4)
    ∃ y : Data (r + 64),
      ExecWithin w (isolateCode mm) x y (isoTime T a n chunk q K) ∧
      WitnessMatAt (isolateAndUpdate A B q K U W) baseW y.mem ∧
      (∀ l : Fin 42, l ≠ 37 → l ≠ 38 → y.regs (wReg r l) = x.regs (wReg r l)) ∧
      (∀ addr, baseScr ≤ addr → addr < baseScr + n → y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
        y.mem addr = x.mem addr) ∧
      (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
        ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) →
        y.mem addr = x.mem addr) := by
  set K := Nat.log 2 n + 1
  set q := findPrime (49152 * K ^ 4)
  have hK1 : 1 ≤ K := by omega
  have hK4 : 49152 * K ^ 4 ≠ 0 := by have := one_le_pow₀ hK1 (n := 4); omega
  obtain ⟨hq_prime, _, hq_le⟩ := findPrime_spec hK4
  have hq1 : 1 ≤ q := hq_prime.one_le
  have hq_le' : q ≤ 2 * (49152 * (Nat.log 2 n + 1) ^ 4) := hq_le
  have hscr_def : witnessScratch mm a n = 2 * n + 6 * (a * n) + mm.scratch n := rfl
  let stepW (Wcur : Matrix (Fin a) (Fin n) (Option (Fin n))) (α y : ℕ) :
      Matrix (Fin a) (Fin n) (Option (Fin n)) :=
    uniqueWitnessUpdate A B (fun k ↦ U k && isoSubset q K α y k.val) Wcur
  let innerW (Wcur : Matrix (Fin a) (Fin n) (Option (Fin n))) (α k : ℕ) :
      Matrix (Fin a) (Fin n) (Option (Fin n)) :=
    (List.range k).foldl (fun Wc y ↦ stepW Wc α y) Wcur
  let outerW (k : ℕ) : Matrix (Fin a) (Fin n) (Option (Fin n)) :=
    (List.range k).foldl (fun Wc α ↦ innerW Wc α q) W
  let s0 := x.set (wReg r 37) 0
  have hs0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 37) 0)) x s0 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  let OuterInv : ℕ → Data (r + 64) → Prop := fun α s ↦
    (∀ l : Fin 42, l ≠ 37 → l ≠ 38 → s.regs (wReg r l) = x.regs (wReg r l)) ∧
    WitnessMatAt (outerW α) baseW s.mem ∧
    (∀ addr, baseScr ≤ addr → addr < baseScr + n → s.mem addr = x.mem addr) ∧
    (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
      s.mem addr = x.mem addr) ∧
    (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
      s.mem addr = x.mem addr) ∧
    (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
      ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → s.mem addr = x.mem addr)
  let tStep := n * (K * 11 + 21) + 4 + uwTime T a n chunk + 8
  have h37ne38 : wReg r 37 ≠ wReg r 38 := by rw [ne_eq, wReg_eq_iff]; decide
  obtain ⟨z, hz_ex, hzP, _⟩ := ExecWithin.loop_count (w := w) (N := q)
    (T := q * (tStep + 2) + 4) (index := wReg r 37) (limit := wReg r 21)
    (body := isoOuterBody mm) (x := s0) OuterInv
    (fun s hs ↦ (hs.1 21 (by decide) (by decide)).trans hQ_reg)
    (fun s hs hα_lt ↦ by
      set α := s.regs (wReg r 37) with hα_eq
      let u0 := s.set (wReg r 38) 0
      have hu0_ex : ExecWithin (B := .standard) w (.op (.const (wReg r 38) 0)) s u0 1 :=
        execConst (hfit.of_le (Nat.zero_le _))
      let InnerInv : ℕ → Data (r + 64) → Prop := fun y u ↦
        (∀ l : Fin 42, l ≠ 37 → l ≠ 38 → u.regs (wReg r l) = x.regs (wReg r l)) ∧
        u.regs (wReg r 37) = α ∧
        WitnessMatAt (innerW (outerW α) α y) baseW u.mem ∧
        (∀ addr, baseScr ≤ addr → addr < baseScr + n → u.mem addr = x.mem addr) ∧
        (∀ addr, baseScr + 2 * n + a * n ≤ addr → addr < baseScr + 2 * n + 2 * (a * n) →
          u.mem addr = x.mem addr) ∧
        (∀ addr, baseScr + 2 * n + 5 * (a * n) ≤ addr → addr < baseScr + 2 * n + 6 * (a * n) →
          u.mem addr = x.mem addr) ∧
        (∀ addr, ¬ (baseW ≤ addr ∧ addr < baseW + a * n) →
          ¬ (baseScr ≤ addr ∧ addr < baseScr + witnessScratch mm a n) → u.mem addr = x.mem addr)
      obtain ⟨u, hu_ex, huP, _⟩ := ExecWithin.loop_count (w := w) (N := q) (T := tStep)
        (index := wReg r 38) (limit := wReg r 21) (body := isoInnerBody mm) (x := u0) InnerInv
        (fun u hu ↦ (hu.1 21 (by decide) (by decide)).trans hQ_reg)
        (fun u hu hy_lt ↦ by
          set y := u.regs (wReg r 38) with hy_eq
          have hu_f : WitnessFrame a n baseA baseB baseW baseScr chunk u :=
            hf.of_agree (fun l hl ↦
              hu.1 l (by intro h; subst h; omega) (by intro h; subst h; omega))
          have hu_K : u.regs (wReg r 19) = K := (hu.1 19 (by decide) (by decide)).trans hK_reg
          have hu_Q : u.regs (wReg r 21) = q := (hu.1 21 (by decide) (by decide)).trans hQ_reg
          obtain ⟨v1, hv1_ex, hv1_12, hv1_13, hv1_14, hv1_15, hv1_16, hv1_17, hv1_18,
            hv1_mem, hv1_reg⟩ := exec_isoPrepMask hu_f hu_K hu_Q hu.2.1 hy_eq.symm
          have hv1_U : MaskAt U baseScr (v1.comap (embedCallee r 22 (by omega))).mem := fun k ↦ by
            dsimp only [Data.comap]
            rw [hv1_mem, hu.2.2.2.1 _ (by omega) (by have := k.isLt; omega)]; exact hU k
          obtain ⟨v2, hv2_ex, ⟨hv2_U2, hv2_fr⟩, hv2_reg⟩ := ExecWithin.rename_post
            (embedCallee_injective r 22 (by omega))
            (isoMaskCode_spec (n := n) (q := q) (r := K) (α := α) (y := y) (w := w) hq1 hα_lt
              U baseScr (baseScr + n) (Or.inr (by omega)) (fits_witness_isoMask hfit)
              (x := v1.comap (embedCallee r 22 (by omega)))
              hv1_12 hv1_13 hv1_14 hv1_15 hv1_16 hv1_17 hv1_18 hv1_U)
          dsimp only [Data.comap] at hv2_U2 hv2_fr
          have hv2_w : ∀ l : Fin 42, v2.regs (wReg r l) = u.regs (wReg r l) := fun l ↦
            (hv2_reg _ (fun j ↦ (wReg_ne_embedCallee _ l j).symm)).trans (hv1_reg l)
          have hv2_f : WitnessFrame a n baseA baseB baseW baseScr chunk v2 :=
            hu_f.of_agree (fun l _ ↦ hv2_w l)
          have hv2_A : BoolMatAt A baseA v2.mem := fun i k ↦ by
            have hin := fin_mat_addr_in (base := baseA) i k
            rw [hv2_fr _ (fun h ↦ hd.hSA.not_mem_of_mem ⟨by omega, by omega⟩ hin),
              hv1_mem, hu.2.2.2.2.2.2 _ (fun h ↦ hd.hWA.not_mem_of_mem h hin)
              (fun h ↦ hd.hSA.not_mem_of_mem h hin)]
            exact hA i k
          have hv2_B : BoolMatAt B baseB v2.mem := fun k j ↦ by
            have hin := fin_mat_addr_in (base := baseB) k j
            rw [hv2_fr _ (fun h ↦ hd.hSB.not_mem_of_mem ⟨by omega, by omega⟩ hin),
              hv1_mem, hu.2.2.2.2.2.2 _ (fun h ↦ hd.hWB.not_mem_of_mem h hin)
              (fun h ↦ hd.hSB.not_mem_of_mem h hin)]
            exact hB k j
          have hv2_W : WitnessMatAt (innerW (outerW α) α y) baseW v2.mem := fun i j ↦ by
            have hin := fin_mat_addr_in (base := baseW) i j
            rw [hv2_fr _ (fun h ↦ hd.hSW.not_mem_of_mem ⟨by omega, by omega⟩ hin),
              hv1_mem]
            exact hu.2.2.1 i j
          obtain ⟨v3, hv3_ex, hv3_W, hv3_w, hv3_u, hv3_c0, hv3_act, hv3_out⟩ :=
            uniqueWitnessCode_spec mm hn hchunk1 hchunk_le A B
              (fun k ↦ U k && isoSubset q K α y k.val) (innerW (outerW α) α y)
              baseA baseB baseW baseScr hd hfit hv2_f hv2_A hv2_B hv2_U2 hv2_W
          let v4 := v3.set (wReg r 38) (y + 1)
          have hv4_ex : ExecWithin (B := .standard) w
              (.op (.bin .add (wReg r 38) (wReg r 38) (wReg r 17))) v3 v4 1 :=
            execBin (by
              rw [BinOp.eval, hv3_w 38, hv2_w 38, hy_eq.symm, hv3_w 17, hv2_w 17, hu_f.hOne])
              (fits_witness_small hfit (by omega))
          have hW_succ : innerW (outerW α) α (y + 1) =
              uniqueWitnessUpdate A B (fun k ↦ U k && isoSubset q K α y k.val)
                (innerW (outerW α) α y) := by
            simp [innerW, List.range_succ, List.foldl_append, stepW]
          refine ⟨v4,
            (hv1_ex.seq (hv2_ex.seq (hv3_ex.seq hv4_ex))).mono (by dsimp only [tStep]; omega),
            ⟨fun l hl1 hl2 ↦ ?_,
              by simp only [v4, Data.set_regs, Function.update_of_ne h37ne38, hv3_w 37, hv2_w 37,
                hu.2.1],
              hW_succ ▸ hv3_W,
              fun addr hlo hhi ↦ by
                rw [show v4.mem addr = v3.mem addr from rfl, hv3_u addr hlo (by omega),
                  hv2_fr addr (by omega), hv1_mem]
                exact hu.2.2.2.1 addr hlo hhi,
              fun addr hlo hhi ↦ by
                rw [show v4.mem addr = v3.mem addr from rfl, hv3_c0 addr hlo hhi,
                  hv2_fr addr (by omega), hv1_mem]
                exact hu.2.2.2.2.1 addr hlo hhi,
              fun addr hlo hhi ↦ by
                rw [show v4.mem addr = v3.mem addr from rfl, hv3_act addr hlo hhi,
                  hv2_fr addr (by omega), hv1_mem]
                exact hu.2.2.2.2.2.1 addr hlo hhi,
              fun addr hw hsc ↦ by
                rw [show v4.mem addr = v3.mem addr from rfl, hv3_out addr hw hsc,
                  hv2_fr addr (by omega), hv1_mem]
                exact hu.2.2.2.2.2.2 addr hw hsc⟩, by simp [v4]⟩
          have hne : wReg r l ≠ wReg r 38 := fun h ↦ hl2 (wReg_eq_iff.mp h)
          simp only [v4, Data.set_regs, Function.update_of_ne hne, hv3_w l, hv2_w l]
          exact hu.1 l hl1 hl2)
        (by simp [u0])
        ⟨fun l hl1 hl2 ↦ by
            have hne : wReg r l ≠ wReg r 38 := fun h ↦ hl2 (wReg_eq_iff.mp h)
            simp only [u0, Data.set_regs, Function.update_of_ne hne]; exact hs.1 l hl1 hl2,
          by simp only [u0, Data.set_regs, Function.update_of_ne h37ne38, hα_eq.symm],
          by simpa [innerW, u0] using hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      let u1 := u.set (wReg r 37) (α + 1)
      have hu1_ex : ExecWithin (B := .standard) w
          (.op (.bin .add (wReg r 37) (wReg r 37) (wReg r 17))) u u1 1 :=
        execBin (by
          rw [BinOp.eval, huP.2.1, (huP.1 17 (by decide) (by decide)).trans hf.hOne])
          (fits_witness_small hfit (by omega))
      have hu_ex' : ExecWithin w (.loop (.lt (wReg r 38) (wReg r 21)) (isoInnerBody mm))
          u0 u (q * (tStep + 2) + 2) := by
        have hy0 : u0.regs (wReg r 38) = 0 := by simp [u0]
        exact hu_ex.mono (by rw [hy0, Nat.sub_zero])
      have hO_succ : outerW (α + 1) = innerW (outerW α) α q := by
        simp [outerW, List.range_succ, List.foldl_append]
      refine ⟨u1, (hu0_ex.seq (hu_ex'.seq hu1_ex)).mono (by omega),
        ⟨fun l hl1 hl2 ↦ ?_, hO_succ ▸ huP.2.2.1, huP.2.2.2.1, huP.2.2.2.2.1, huP.2.2.2.2.2.1,
          huP.2.2.2.2.2.2⟩, by simp [u1]⟩
      have hne : wReg r l ≠ wReg r 37 := fun h ↦ hl1 (wReg_eq_iff.mp h)
      simp only [u1, Data.set_regs, Function.update_of_ne hne]
      exact huP.1 l hl1 hl2)
    (by simp [s0])
    ⟨fun l hl1 _ ↦ by
        have hne : wReg r l ≠ wReg r 37 := fun h ↦ hl1 (wReg_eq_iff.mp h)
        simp only [s0, Data.set_regs, Function.update_of_ne hne],
      by simpa [outerW, s0] using hW,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hmap_finRange : (List.finRange q).map Fin.val = List.range q :=
    List.ext_getElem (by simp) (fun i hi _ ↦ by simp)
  have houter_eq : outerW q = isolateAndUpdate A B q K U W := by
    have hfold_range : ∀ (W0 : Matrix (Fin a) (Fin n) (Option (Fin n))) (α : Fin q),
        innerW W0 α.val q =
          ((List.finRange q).map fun y ↦ (α, y)).foldl
            (fun Wcur p ↦ stepW Wcur p.1.val p.2.val) W0 := by
      intro W0 α
      simp only [innerW, List.foldl_map]
      rw [← hmap_finRange, List.foldl_map]
    simp only [outerW, isolateAndUpdate_eq_foldl, isoPairs_eq_flatMap, List.foldl_flatMap]
    rw [← hmap_finRange, List.foldl_map]
    refine congrArg (fun f ↦ List.foldl f W (List.finRange q)) ?_
    funext W0 α
    exact hfold_range W0 α
  refine ⟨z, (hs0_ex.seq hz_ex).mono ?_, houter_eq ▸ hzP.2.1, hzP.1,
    hzP.2.2.1, hzP.2.2.2.1, hzP.2.2.2.2.1, hzP.2.2.2.2.2⟩
  change 1 + ((q - s0.regs (wReg r 37)) * (q * (tStep + 2) + 4 + 2) + 2) ≤ isoTime T a n chunk q K
  have h0 : s0.regs (wReg r 37) = 0 := by simp [s0]
  have ht1 : tStep + 2 = n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10 := by
    dsimp only [tStep]
  rw [h0, Nat.sub_zero, ht1]
  have ht2 : q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 4 + 2 =
      q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6 := by omega
  rw [ht2]
  unfold isoTime; omega

/-- Linear bound on `uwTime` in terms of `ch * T n`. -/
theorem uwTime_le_mul {T : ℕ → ℕ} {a n chunk M : ℕ}
    (hM1 : 1 ≤ M) (han : a * n ≤ M) (ha : a ≤ M)
    (hchT : (a + chunk - 1) / chunk * (T n + 14) ≤ 15 * M) :
    uwTime T a n chunk ≤ 150 * M := by
  have ha13 : a * (n * 13 + 8) ≤ 21 * M := by
    have : a * (n * 13 + 8) = 13 * (a * n) + 8 * a := by ring
    omega
  unfold uwTime; omega

/-- Polylogarithmic bound on `isoTime` in terms of `M * K ^ 9`. -/
theorem isoTime_le_polylog {T : ℕ → ℕ} {a n chunk q K M : ℕ}
    (hM1 : 1 ≤ M) (hK1 : 1 ≤ K) (hq1 : 1 ≤ q) (hn_le : n ≤ M)
    (hq_le : q ≤ 2 ^ 17 * K ^ 4) (huw : uwTime T a n chunk ≤ 150 * M) :
    isoTime T a n chunk q K ≤ 2 ^ 43 * (M * K ^ 9) := by
  have hM_le_MK : M ≤ M * K := Nat.le_mul_of_pos_right M hK1
  have hnK_le : n * K ≤ M * K := Nat.mul_le_mul_right K hn_le
  have hMK1 : 1 ≤ M * K := Nat.mul_pos hM1 hK1
  unfold isoTime
  have h1 : n * (K * 11 + 21) ≤ 32 * (M * K) := by
    have : n * (K * 11 + 21) = 11 * (n * K) + 21 * n := by ring
    omega
  have hstep : n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10 ≤ 200 * (M * K) := by omega
  have hq2 : q * q ≤ 2 ^ 34 * K ^ 8 := by
    calc q * q ≤ (2 ^ 17 * K ^ 4) * (2 ^ 17 * K ^ 4) := Nat.mul_le_mul hq_le hq_le
      _ = 2 ^ 34 * K ^ 8 := by ring
  have hinner : q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6 ≤
      206 * (M * (q * K)) := by
    have h1' := Nat.mul_le_mul_left q hstep
    have hpos : 1 ≤ M * (q * K) := Nat.mul_pos hM1 (Nat.mul_pos hq1 hK1)
    have heq : q * (200 * (M * K)) = 200 * (M * (q * K)) := by ring
    omega
  have hmain : q * (q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6) ≤
      206 * (M * (q * q * K)) := by
    calc q * (q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6)
        ≤ q * (206 * (M * (q * K))) := Nat.mul_le_mul_left q hinner
      _ = 206 * (M * (q * q * K)) := by ring
  have hqqK : M * (q * q * K) ≤ 2 ^ 34 * (M * K ^ 9) := by
    calc M * (q * q * K) ≤ M * ((2 ^ 34 * K ^ 8) * K) :=
          Nat.mul_le_mul_left M (Nat.mul_le_mul_right K hq2)
      _ = 2 ^ 34 * (M * K ^ 9) := by ring
  have hK9 : 1 ≤ M * K ^ 9 := Nat.mul_pos hM1 (one_le_pow₀ hK1)
  calc q * (q * (n * (K * 11 + 21) + 4 + uwTime T a n chunk + 10) + 6) + 3
      ≤ 206 * (2 ^ 34 * (M * K ^ 9)) + 3 * (M * K ^ 9) :=
        Nat.add_le_add (le_trans hmain (Nat.mul_le_mul_left 206 hqqK))
          (Nat.le_mul_of_pos_right 3 hK9)
    _ = (206 * 2 ^ 34 + 3) * (M * K ^ 9) := by ring
    _ ≤ 2 ^ 43 * (M * K ^ 9) := Nat.mul_le_mul_right _ (by norm_num)

end Isolate

end Papers.arxiv_2606_25612
