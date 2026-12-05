module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.Ring

/-!
# Word-RAM RMQ Layout, Parameters, and Lookup Table Preprocessing (Phases 1–3)

This module defines the memory layout, arithmetic parameter bounds, `RMQRep` representation
invariant, and Phases 1–3 (`rmqParamsCode`, `rmqLsbTableCode`, `rmqLogTableCode`) of
unconditional `O(n)`-time, `O(n)`-space Word-RAM RMQ preprocessing (both range minimum and
range maximum).

## Main definitions

* `Papers.arxiv_2607_01007.rmqBetter`, `Papers.arxiv_2607_01007.rmqLe`: comparison predicates
  parameterized by `isMax : Bool`.
* `Papers.arxiv_2607_01007.rmqB`, `Papers.arxiv_2607_01007.rmqTwoB`,
  `Papers.arxiv_2607_01007.rmqM`, `Papers.arxiv_2607_01007.rmqL`,
  `Papers.arxiv_2607_01007.rmqSpace`: block size `b = ⌊log₂ n / 2⌋ + 1`, `2^b`, block count
  `m = ⌈n / b⌉`, sparse-table levels `L = ⌊log₂ m⌋ + 1`, and workspace size `8 * n + 7`.
* `Papers.arxiv_2607_01007.RMQRep`: complete memory representation invariant for `O(1)` RMQ.
* `Papers.arxiv_2607_01007.rmqParamsCode`, `Papers.arxiv_2607_01007.rmqLsbTableCode`,
  `Papers.arxiv_2607_01007.rmqLogTableCode`: Phases 1–3 preprocessing subroutines.

## Main results

* `Papers.arxiv_2607_01007.rmqParamsCode_spec`, `Papers.arxiv_2607_01007.rmqLsbTableCode_spec`,
  `Papers.arxiv_2607_01007.rmqLogTableCode_spec`: linear-time correctness and footprint specs.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Comparison predicates and RMQ parameters -/

/-- Strict preference: `x < y` for RMQ-min (`isMax = false`), `y < x` for RMQ-max (`isMax = true`).
-/
@[expose]
def rmqBetter (isMax : Bool) (x y : ℕ) : Prop :=
  if isMax then y < x else x < y

/-- Weak preference: `x ≤ y` for RMQ-min (`isMax = false`), `y ≤ x` for RMQ-max (`isMax = true`). -/
@[expose]
def rmqLe (isMax : Bool) (x y : ℕ) : Prop :=
  if isMax then y ≤ x else x ≤ y

/-- Word-RAM branch condition testing `rmqBetter isMax (regs rA) (regs rB)`. -/
@[expose]
def rmqCondBetter {r : ℕ} (isMax : Bool) (rA rB : Fin r) : Cond r :=
  if isMax then .lt rB rA else .lt rA rB

theorem rmqCondBetter_holds {r : ℕ} (isMax : Bool) (rA rB : Fin r) (x : Data r) :
    (rmqCondBetter isMax rA rB).Holds x ↔ rmqBetter isMax (x.regs rA) (x.regs rB) := by
  cases isMax <;> rfl

theorem rmqLe_refl (isMax : Bool) (x : ℕ) : rmqLe isMax x x := by
  cases isMax <;> exact le_refl x

theorem rmqLe_trans {isMax : Bool} {x y z : ℕ}
    (h1 : rmqLe isMax x y) (h2 : rmqLe isMax y z) : rmqLe isMax x z := by
  cases isMax
  · exact le_trans h1 h2
  · exact le_trans h2 h1

theorem rmqLe_of_better {isMax : Bool} {x y : ℕ} (h : rmqBetter isMax x y) :
    rmqLe isMax x y := by
  cases isMax <;> exact le_of_lt h

theorem rmqLe_of_not_better {isMax : Bool} {x y : ℕ} (h : ¬ rmqBetter isMax y x) :
    rmqLe isMax x y := by
  cases isMax <;> exact not_lt.1 h

/-- Block size `b = ⌊log₂ n / 2⌋ + 1`. -/
@[expose]
def rmqB (n : ℕ) : ℕ :=
  Nat.log 2 n / 2 + 1

/-- Power `2^b` bounding in-block bitmasks. -/
abbrev rmqTwoB (n : ℕ) : ℕ :=
  2 ^ rmqB n

/-- Number of blocks `m = ⌈n / b⌉`. -/
abbrev rmqM (n : ℕ) : ℕ :=
  (n + rmqB n - 1) / rmqB n

/-- Number of sparse-table levels `L = ⌊log₂ m⌋ + 1`. -/
abbrev rmqL (n : ℕ) : ℕ :=
  Nat.log 2 (rmqM n) + 1

/-- Total Word-RAM workspace size in words for RMQ on length `n`: `8 * n + 7`. -/
abbrev rmqSpace (n : ℕ) : ℕ :=
  8 * n + 7

/-- Address of the lowest-set-bit lookup table (`size ≤ n + 2`). -/
abbrev rmqLsbAddr (wb : ℕ) : ℕ := wb + 4

/-- Address of the floor-log2 lookup table (`size ≤ n + 1`). -/
abbrev rmqLogAddr (wb n : ℕ) : ℕ := wb + n + 6

/-- Address of the in-block monotone-stack bitmask array (`size n`). -/
abbrev rmqMaskAddr (wb n : ℕ) : ℕ := wb + 2 * n + 7

/-- Address of the preprocessing scratch stack (`size n`). -/
abbrev rmqStkAddr (wb n : ℕ) : ℕ := wb + 3 * n + 7

/-- Address of the inter-block sparse table (`size ≤ 4 * n`). -/
abbrev rmqStAddr (wb n : ℕ) : ℕ := wb + 4 * n + 7

/-! ### Arithmetic bounds on RMQ parameters -/

theorem rmqB_pos (n : ℕ) : 1 ≤ rmqB n := by
  unfold rmqB; omega

theorem rmqB_le {n : ℕ} (hn : 1 ≤ n) : rmqB n ≤ n := by
  unfold rmqB
  by_cases h1 : n = 1
  · subst h1; decide
  · have hlog : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega

theorem rmqTwoB_sq_gt (n : ℕ) : n < rmqTwoB n * rmqTwoB n := by
  unfold rmqTwoB rmqB
  rw [← Nat.pow_add]
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hexp : Nat.log 2 n + 1 ≤ (Nat.log 2 n / 2 + 1) + (Nat.log 2 n / 2 + 1) := by omega
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hexp)

theorem rmqTwoB_le {n : ℕ} (hn : 1 ≤ n) : rmqTwoB n ≤ n + 1 := by
  unfold rmqTwoB rmqB
  by_cases h0 : Nat.log 2 n / 2 = 0
  · rw [h0]; omega
  · have hhalf : 2 ^ (Nat.log 2 n / 2) ≥ 2 := by
      have : 1 ≤ Nat.log 2 n / 2 := by omega
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Nat.log 2 n / 2) := Nat.pow_le_pow_right (by omega) this
    have hpow : 2 ^ (Nat.log 2 n / 2 + 1) ≤ 2 ^ (Nat.log 2 n / 2) * 2 ^ (Nat.log 2 n / 2) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ hhalf
    rw [← Nat.pow_add] at hpow
    have hle : 2 ^ (Nat.log 2 n / 2 + Nat.log 2 n / 2) ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega

theorem rmqM_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rmqM n := by
  unfold rmqM
  exact Nat.div_pos (by have := rmqB_pos n; omega) (rmqB_pos n)

theorem rmqM_le {n : ℕ} (hn : 1 ≤ n) : rmqM n ≤ n := by
  unfold rmqM
  have hb := rmqB_pos n
  have hdiv : (n + rmqB n - 1) / rmqB n ≤ n := by
    rw [Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm]
    have : n * rmqB n ≥ n := Nat.le_mul_of_pos_right n hb
    omega
  exact hdiv

theorem rmqM_mul_b_ge {n : ℕ} (hn : 1 ≤ n) : n ≤ rmqM n * rmqB n := by
  unfold rmqM
  have hb := rmqB_pos n
  have h := Nat.div_add_mod (n + rmqB n - 1) (rmqB n)
  have hmod := Nat.mod_lt (n + rmqB n - 1) hb
  rw [Nat.mul_comm]
  omega

theorem rmqM_mul_b_lt {n : ℕ} (hn : 1 ≤ n) : rmqM n * rmqB n < 2 * n := by
  unfold rmqM
  have hb := rmqB_pos n
  have hble := rmqB_le hn
  have hle : (n + rmqB n - 1) / rmqB n * rmqB n ≤ n + rmqB n - 1 :=
    Nat.div_mul_le_self _ _
  omega

theorem rmqL_le_two_b {n : ℕ} (hn : 1 ≤ n) : rmqL n ≤ 2 * rmqB n := by
  unfold rmqL
  have hmlt : rmqM n < 2 ^ (2 * rmqB n) := by
    have h1 := rmqM_le hn
    have h2 := rmqTwoB_sq_gt n
    unfold rmqTwoB at h2
    rw [← Nat.pow_add, ← Nat.two_mul] at h2
    exact lt_of_le_of_lt h1 h2
  have hlog : Nat.log 2 (rmqM n) < 2 * rmqB n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by have := rmqM_pos hn; omega)).2 hmlt
  omega

theorem rmqM_mul_L_lt {n : ℕ} (hn : 1 ≤ n) : rmqM n * rmqL n < 4 * n := by
  calc
    rmqM n * rmqL n ≤ rmqM n * (2 * rmqB n) := Nat.mul_le_mul_left _ (rmqL_le_two_b hn)
    _ = 2 * (rmqM n * rmqB n) := by ring
    _ < 2 * (2 * n) := Nat.mul_lt_mul_of_pos_left (rmqM_mul_b_lt hn) (by omega)
    _ = 4 * n := by ring

theorem rmqL_pos (n : ℕ) : 1 ≤ rmqL n := by
  unfold rmqL; omega

/-! ### Complete RMQ Representation Invariant -/

/-- Exact lowest-set-bit specification for `v ≥ 1`. -/
@[expose]
def IsLsb (v k : ℕ) : Prop :=
  v.testBit k = true ∧ ∀ j < k, v.testBit j = false

/-- Exact in-block monotone-stack bitmask invariant at position `r = B * b + offR`:
every query `[offL, offR]` (`offL ≤ offR < b`) has a nonzero shifted mask `mask >>> offL < 2^b`
whose lowest set bit `d` gives the exact `rmqLe isMax` optimum `B * b + offL + d` over
`[B * b + offL, B * b + offR]`. -/
@[expose]
def InBlockMaskValid (isMax : Bool) (A : ℕ → ℕ) (n b : ℕ) (maskAt : ℕ → ℕ) : Prop :=
  ∀ r < n,
    maskAt r < 2 ^ b ∧
    ∀ offL ≤ r % b,
      0 < (maskAt r >>> offL) ∧
      ∀ d, IsLsb (maskAt r >>> offL) d →
        offL + d ≤ r % b ∧
        ∀ t, (r / b) * b + offL ≤ t → t ≤ r →
          rmqLe isMax (A ((r / b) * b + offL + d)) (A t)

/-- Complete memory representation invariant for `O(1)` RMQ (min or max) on array `A[0..n-1]`. -/
structure RMQRep (isMax : Bool) (A : ℕ → ℕ) (n wb : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header stores `(b, twoB, m, L)`. -/
  hdr_b : mem wb = rmqB n
  hdr_twoB : mem (wb + 1) = rmqTwoB n
  hdr_m : mem (wb + 2) = rmqM n
  hdr_L : mem (wb + 3) = rmqL n
  /-- `lsbTable[v]` holds the lowest set bit index of `v` for `1 ≤ v < 2^b`. -/
  lsb_ok : ∀ v, 1 ≤ v → v < rmqTwoB n → IsLsb v (mem (rmqLsbAddr wb + v))
  /-- `logTable[k] = ⌊log₂ k⌋` for `1 ≤ k ≤ m`. -/
  log_ok : ∀ k, 1 ≤ k → k ≤ rmqM n → mem (rmqLogAddr wb n + k) = Nat.log 2 k
  /-- In-block monotone-stack masks satisfy `InBlockMaskValid`. -/
  mask_ok : InBlockMaskValid isMax A n (rmqB n) (fun i ↦ mem (rmqMaskAddr wb n + i))
  /-- Sparse table `st[k * m + j]` holds an optimal index in block range `[j, j + 2^k)`. -/
  st_ok : ∀ k < rmqL n, ∀ j, j + 2 ^ k ≤ rmqM n →
    let idx := mem (rmqStAddr wb n + k * rmqM n + j)
    j * rmqB n ≤ idx ∧ idx < min n ((j + 2 ^ k) * rmqB n) ∧
    ∀ t, j * rmqB n ≤ t → t < min n ((j + 2 ^ k) * rmqB n) → rmqLe isMax (A idx) (A t)

/-! ### Register bank (`Fin 20`) and modular preprocessing subroutines -/

namespace RMQReg

/-- Base address of input array `A`. -/
abbrev rA : Fin 20 := ⟨0, by decide⟩
/-- Length `n ≥ 1`. -/
abbrev rN : Fin 20 := ⟨1, by decide⟩
/-- Base address `wb` of RMQ workspace. -/
abbrev rWb : Fin 20 := ⟨2, by decide⟩
/-- Block size `b`. -/
abbrev rB : Fin 20 := ⟨3, by decide⟩
/-- Power `2^b`. -/
abbrev rTwoB : Fin 20 := ⟨4, by decide⟩
/-- Block count `m`. -/
abbrev rM : Fin 20 := ⟨5, by decide⟩
/-- Sparse table level count `L`. -/
abbrev rL : Fin 20 := ⟨6, by decide⟩
/-- Loop index `i`. -/
abbrev rI : Fin 20 := ⟨7, by decide⟩
/-- Inner loop index `j`. -/
abbrev rJ : Fin 20 := ⟨8, by decide⟩
/-- Auxiliary counter / row / limit `k`. -/
abbrev rK : Fin 20 := ⟨9, by decide⟩
/-- Memory address scratch. -/
abbrev rAddr : Fin 20 := ⟨10, by decide⟩
/-- Value scratch 1. -/
abbrev rVal : Fin 20 := ⟨11, by decide⟩
/-- Value scratch 2. -/
abbrev rTmp : Fin 20 := ⟨12, by decide⟩
/-- Value scratch 3. -/
abbrev rTmp2 : Fin 20 := ⟨13, by decide⟩
/-- Constant `1` / scratch. -/
abbrev rOne : Fin 20 := ⟨14, by decide⟩
/-- Constant `0` / scratch. -/
abbrev rZero : Fin 20 := ⟨15, by decide⟩
/-- Monotone stack height `top` / scratch. -/
abbrev rTop : Fin 20 := ⟨16, by decide⟩
/-- Current bitmask `curMask` / scratch. -/
abbrev rMask : Fin 20 := ⟨17, by decide⟩
/-- Block start index / row offset. -/
abbrev rBlkS : Fin 20 := ⟨18, by decide⟩
/-- Block end index / half span. -/
abbrev rBlkE : Fin 20 := ⟨19, by decide⟩

end RMQReg

open RMQReg

/-! #### Phase 1: Compute `(b, twoB, m, L)` and store in header -/

/-- Phase 1: compute `b = rmqB n`, `twoB = rmqTwoB n`, `m = rmqM n`, `L = rmqL n` and write
them to `wb + 0 .. wb + 3`. -/
@[expose]
def rmqParamsCode : Code .standard 20 :=
  (ram[
    rOne ← #1;
    rB ← #1;
    rTwoB ← #2;
    rTmp ← rN / rTwoB;
    rTmp ← rTmp + rOne
  ]).seq ((Code.loop (.lt rTwoB rTmp)
    (ram[
      rB ← rB + rOne;
      rTwoB ← rTwoB + rTwoB;
      rTmp ← rN / rTwoB;
      rTmp ← rTmp + rOne
    ])).seq ((ram[
      rTmp ← rN + rB;
      rTmp ← rTmp - rOne;
      rM ← rTmp / rB;
      rL ← #1;
      rTmp ← #2;
      rTmp2 ← rM + rOne
    ]).seq ((Code.loop (.lt rTmp rTmp2)
      (ram[
        rL ← rL + rOne;
        rTmp ← rTmp + rTmp
      ])).seq
    (ram[
      *rWb ← rB;
      rAddr ← rWb + rOne;
      *rAddr ← rTwoB;
      rAddr ← rAddr + rOne;
      *rAddr ← rM;
      rAddr ← rAddr + rOne;
      *rAddr ← rL
    ]))))

theorem rmqParamsCode_spec {n w aBase wb : ℕ} (hn : 1 ≤ n)
    (hfit : Fits w (wb + rmqSpace n)) {x : Data 20}
    (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb) :
    ∃ y, ExecWithin w rmqParamsCode x y (14 * n + 24) ∧
      y.regs rA = aBase ∧ y.regs rN = n ∧ y.regs rWb = wb ∧
      y.regs rB = rmqB n ∧ y.regs rTwoB = rmqTwoB n ∧
      y.regs rM = rmqM n ∧ y.regs rL = rmqL n ∧
      y.mem wb = rmqB n ∧ y.mem (wb + 1) = rmqTwoB n ∧
      y.mem (wb + 2) = rmqM n ∧ y.mem (wb + 3) = rmqL n ∧
      Modifies (Block.mk wb 4).footprint x.mem y.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [rmqSpace, Nat.add_assoc] using hfit
  have hfit_n2 : Fits w (2 * n + 2) := hfit8.of_le (by omega)
  -- Prefix before first loop: 5 instructions
  let init1 : Code .standard 20 :=
    ram[ rOne ← #1; rB ← #1; rTwoB ← #2; rTmp ← rN / rTwoB; rTmp ← rTmp + rOne ]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_A, hs₁_N, hs₁_Wb, hs₁_1, hs₁_B, hs₁_TwoB, hs₁_Tmp⟩ :
      ∃ z, ExecWithin w init1 x z 5 ∧
        z.mem = x.mem ∧ z.regs rA = aBase ∧ z.regs rN = n ∧ z.regs rWb = wb ∧
        z.regs rOne = 1 ∧ z.regs rB = 1 ∧ z.regs rTwoB = 2 ∧ z.regs rTmp = n / 2 + 1 := by
    refine WP.exists_execWithin (by
      dsimp only [init1]
      wram_exec [hN]
      exact ⟨rfl, by wram_simp [hA], by wram_simp [hN], by wram_simp [hWb],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩)
  -- First loop: invariant tracks `b ≤ rmqB n`, `twoB = 2^b`, `tmp = n / twoB + 1`
  let I₁ (s : Data 20) : Prop :=
    s.mem = x.mem ∧ s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧ s.regs rOne = 1 ∧
    1 ≤ s.regs rB ∧ s.regs rB ≤ rmqB n ∧ s.regs rTwoB = 2 ^ s.regs rB ∧
    s.regs rTmp = n / s.regs rTwoB + 1
  let body₁ : Code .standard 20 :=
    ram[ rB ← rB + rOne; rTwoB ← rTwoB + rTwoB; rTmp ← rN / rTwoB; rTmp ← rTmp + rOne ]
  have hI₁_init : I₁ s₁ := ⟨hs₁_mem, hs₁_A, hs₁_N, hs₁_Wb, hs₁_1,
    by omega, by rw [hs₁_B]; exact rmqB_pos n, by rw [hs₁_B, hs₁_TwoB]; rfl,
    by rw [hs₁_TwoB, hs₁_Tmp]⟩
  obtain ⟨s₂, hs₂, hI₂, hstop₁⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt rTwoB rTmp)
    (body := body₁) (T := 4) I₁ (fun s ↦ rmqB n - s.regs rB) (by
    intro s hs hc
    obtain ⟨hmem, hrA, hrN, hrWb, hr1, hb1, hble, htwo, htmp⟩ := hs
    change s.regs rTwoB < s.regs rTmp at hc
    rw [htmp] at hc
    have hsq : 2 ^ s.regs rB * 2 ^ s.regs rB ≤ n := by
      rw [← htwo]
      exact (Nat.le_div_iff_mul_le (by rw [htwo]; exact Nat.two_pow_pos _)).1 (by omega)
    have hblt : s.regs rB < rmqB n := by
      by_contra hge
      have hbeq : s.regs rB = rmqB n := by omega
      have hgt := rmqTwoB_sq_gt n
      unfold rmqTwoB at hgt
      rw [← hbeq] at hgt
      omega
    have htwo_next : 2 ^ (s.regs rB + 1) ≤ n + 1 := by
      calc 2 ^ (s.regs rB + 1) ≤ 2 ^ rmqB n := Nat.pow_le_pow_right (by omega) (by omega)
        _ = rmqTwoB n := rfl
        _ ≤ n + 1 := rmqTwoB_le hn
    have hpow2 : s.regs rTwoB + s.regs rTwoB = 2 ^ (s.regs rB + 1) := by
      rw [htwo, Nat.pow_succ]; ring
    have hpow_pos : 0 < s.regs rTwoB + s.regs rTwoB := by rw [hpow2]; exact Nat.two_pow_pos _
    refine WP.exists_execWithin (by
      dsimp only [body₁]
      wram_exec [hrN, hr1]
      refine ⟨⟨hmem, by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
        by wram_simp [hr1], by wram_simp, by wram_simp; omega, ?_, ?_⟩, ?_⟩
      · wram_simp [hpow2]
      · wram_simp
      · wram_simp; omega)) hI₁_init
  have hb_eq : s₂.regs rB = rmqB n := by
    obtain ⟨_, _, _, _, _, _, hble, htwo, htmp⟩ := hI₂
    change ¬ s₂.regs rTwoB < s₂.regs rTmp at hstop₁
    rw [htmp] at hstop₁
    have hgt : n < 2 ^ s₂.regs rB * 2 ^ s₂.regs rB := by
      by_contra hle
      push Not at hle
      have hdiv := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (s₂.regs rB))).2 hle
      rw [← htwo] at hdiv
      omega
    by_contra hne
    have hlt : s₂.regs rB ≤ Nat.log 2 n / 2 := by unfold rmqB at hble hne; omega
    have hpow : 2 ^ s₂.regs rB * 2 ^ s₂.regs rB ≤ n := by
      rw [← Nat.pow_add]
      have h1 : s₂.regs rB + s₂.regs rB ≤ Nat.log 2 n := by omega
      exact (Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_log_le_self 2 (by omega))
    omega
  have htwoB_eq : s₂.regs rTwoB = rmqTwoB n := by
    rw [hI₂.2.2.2.2.2.2.2.1, hb_eq]
  -- Middle straight-line setup for second loop: 6 instructions
  let midCode : Code .standard 20 :=
    ram[ rTmp ← rN + rB; rTmp ← rTmp - rOne; rM ← rTmp / rB;
         rL ← #1; rTmp ← #2; rTmp2 ← rM + rOne ]
  have hb_pos := rmqB_pos n
  have hb_le := rmqB_le hn
  have hm_le := rmqM_le hn
  obtain ⟨s₃, hs₃, hs₃_mem, hs₃_A, hs₃_N, hs₃_Wb, hs₃_B, hs₃_TwoB, hs₃_M, hs₃_L,
      hs₃_Tmp, hs₃_Tmp2, hs₃_1⟩ :
      ∃ z, ExecWithin w midCode s₂ z 6 ∧
        z.mem = x.mem ∧ z.regs rA = aBase ∧ z.regs rN = n ∧ z.regs rWb = wb ∧
        z.regs rB = rmqB n ∧ z.regs rTwoB = rmqTwoB n ∧ z.regs rM = rmqM n ∧
        z.regs rL = 1 ∧ z.regs rTmp = 2 ∧ z.regs rTmp2 = rmqM n + 1 ∧ z.regs rOne = 1 := by
    refine WP.exists_execWithin (by
      dsimp only [midCode]
      wram_exec [hI₂.2.2.1, hI₂.2.2.2.2.1, hb_eq]
      exact ⟨hI₂.1, by wram_simp [hI₂.2.1], by wram_simp [hI₂.2.2.1],
        by wram_simp [hI₂.2.2.2.1], by wram_simp [hb_eq], by wram_simp [htwoB_eq],
        by wram_simp [rmqM], by wram_simp, by wram_simp, by wram_simp [rmqM],
        by wram_simp [hI₂.2.2.2.2.1]⟩)
  -- Second loop: compute `L = Nat.log 2 m + 1`
  let I₂ (s : Data 20) : Prop :=
    s.mem = x.mem ∧ s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧
    s.regs rB = rmqB n ∧ s.regs rTwoB = rmqTwoB n ∧ s.regs rM = rmqM n ∧
    s.regs rOne = 1 ∧ s.regs rTmp2 = rmqM n + 1 ∧
    1 ≤ s.regs rL ∧ s.regs rL ≤ rmqL n ∧ s.regs rTmp = 2 ^ s.regs rL
  let body₂ : Code .standard 20 := ram[ rL ← rL + rOne; rTmp ← rTmp + rTmp ]
  have hI₂_init : I₂ s₃ := ⟨hs₃_mem, hs₃_A, hs₃_N, hs₃_Wb, hs₃_B, hs₃_TwoB, hs₃_M, hs₃_1,
    hs₃_Tmp2, by omega, by rw [hs₃_L]; exact rmqL_pos n, by rw [hs₃_L, hs₃_Tmp]; rfl⟩
  obtain ⟨s₄, hs₄, hI₄, hstop₂⟩ := ExecWithin.loop_invariant (w := w) (cond := .lt rTmp rTmp2)
    (body := body₂) (T := 2) I₂ (fun s ↦ rmqL n - s.regs rL) (by
    intro s hs hc
    obtain ⟨hmem, hrA, hrN, hrWb, hrB, hrTwoB, hrM, hr1, hrT2, hL1, hLle, hpow⟩ := hs
    change s.regs rTmp < s.regs rTmp2 at hc
    rw [hpow, hrT2] at hc
    have hleM : 2 ^ s.regs rL ≤ rmqM n := by omega
    have hLlt : s.regs rL < rmqL n := by
      have hlog := Nat.le_log_of_pow_le (by omega) hleM
      unfold rmqL; omega
    have hpow2 : s.regs rTmp + s.regs rTmp = 2 ^ (s.regs rL + 1) := by
      rw [hpow, Nat.pow_succ]; ring
    have hnext_le : 2 ^ (s.regs rL + 1) ≤ 2 * n := by
      rw [Nat.pow_succ]
      omega
    have hL2b := rmqL_le_two_b hn
    refine WP.exists_execWithin (by
      dsimp only [body₂]
      wram_exec [hr1]
      exact ⟨⟨hmem, by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
        by wram_simp [hrB], by wram_simp [hrTwoB], by wram_simp [hrM], by wram_simp [hr1],
        by wram_simp [hrT2], by wram_simp, by wram_simp; omega,
        by wram_simp [hpow2]⟩, by wram_simp; omega⟩)) hI₂_init
  have hL_eq : s₄.regs rL = rmqL n := by
    obtain ⟨_, _, _, _, _, _, _, _, hrT2, _, hLle, hpow⟩ := hI₄
    change ¬ s₄.regs rTmp < s₄.regs rTmp2 at hstop₂
    rw [hpow, hrT2] at hstop₂
    have hgt : rmqM n < 2 ^ s₄.regs rL := by omega
    have hlog : Nat.log 2 (rmqM n) < s₄.regs rL :=
      (Nat.log_lt_iff_lt_pow (by omega) (by have := rmqM_pos hn; omega)).2 hgt
    unfold rmqL at hLle ⊢
    omega
  -- Final 7 instructions: store header at `wb .. wb + 3`
  let storeHdr : Code .standard 20 :=
    ram[ *rWb ← rB; rAddr ← rWb + rOne; *rAddr ← rTwoB;
         rAddr ← rAddr + rOne; *rAddr ← rM; rAddr ← rAddr + rOne; *rAddr ← rL ]
  obtain ⟨y, hy, hyA, hyN, hyWb, hyB, hyTwoB, hyM, hyL, hm0, hm1, hm2, hm3, hmod⟩ :
      ∃ y, ExecWithin w storeHdr s₄ y 7 ∧
        y.regs rA = aBase ∧ y.regs rN = n ∧ y.regs rWb = wb ∧
        y.regs rB = rmqB n ∧ y.regs rTwoB = rmqTwoB n ∧
        y.regs rM = rmqM n ∧ y.regs rL = rmqL n ∧
        y.mem wb = rmqB n ∧ y.mem (wb + 1) = rmqTwoB n ∧
        y.mem (wb + 2) = rmqM n ∧ y.mem (wb + 3) = rmqL n ∧
        Modifies (Block.mk wb 4).footprint x.mem y.mem := by
    obtain ⟨hmem, hrA, hrN, hrWb, hrB, hrTwoB, hrM, hr1, _, _, _, _⟩ := hI₄
    refine WP.exists_execWithin (by
      dsimp only [storeHdr]
      wram_exec [hrWb, hr1, hrB, hrTwoB, hrM, hL_eq]
      · refine ⟨by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
          by wram_simp [hrB], by wram_simp [hrTwoB], by wram_simp [hrM], by wram_simp [hL_eq],
          by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_⟩
        intro a ha
        have h0 : a ≠ wb := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)
        have h1 : a ≠ wb + 1 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)
        have h2 : a ≠ wb + 2 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)
        have h3 : a ≠ wb + 3 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; omega)
        have h2' : a ≠ wb + 1 + 1 := by omega
        have h3' : a ≠ wb + 1 + 1 + 1 := by omega
        wram_simp [h0, h1, h2', h3', hmem])
  -- Chain all 5 pieces: `5 + (6*(b-1) + 2) + 6 + (4*(L-1) + 2) + 7 ≤ 14*n + 24`
  have hchain : ExecWithin w rmqParamsCode x y
      (5 + (((rmqB n - s₁.regs rB) * (4 + 2) + 2) +
        (6 + (((rmqL n - s₃.regs rL) * (2 + 2) + 2) + 7)))) :=
    hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq hy)))
  have hbound : 5 + (((rmqB n - s₁.regs rB) * (4 + 2) + 2) +
      (6 + (((rmqL n - s₃.regs rL) * (2 + 2) + 2) + 7))) ≤ 14 * n + 24 := by
    have hL := rmqL_le_two_b hn
    omega
  exact ⟨y, hchain.mono hbound, hyA, hyN, hyWb, hyB, hyTwoB, hyM, hyL, hm0, hm1, hm2, hm3, hmod⟩

/-! #### Phase 2: Lowest-set-bit table `lsbTable[0 .. twoB - 1]` -/

/-- Phase 2: fill `lsbTable[0 .. twoB - 1]` at `rmqLsbAddr wb` in `O(twoB) = O(n)` time. -/
@[expose]
def rmqLsbTableCode : Code .standard 20 :=
  (ram[
    rOne ← #1;
    rZero ← #0;
    rTmp ← #4;
    rBlkS ← rWb + rTmp;
    *rBlkS ← rZero;
    rI ← #1
  ]).seq (Code.loop (.lt rI rTwoB)
    (ram[
      rVal ← rI &&& rOne;
      if rVal = rOne then [
        rAddr ← rBlkS + rI;
        *rAddr ← rZero
      ] else [
        rTmp ← rI >>> rOne;
        rAddr ← rBlkS + rTmp;
        rVal ← *rAddr;
        rVal ← rVal + rOne;
        rAddr ← rBlkS + rI;
        *rAddr ← rVal
      ];
      rI ← rI + rOne
    ]))

theorem rmqLsbTableCode_spec {n w aBase wb : ℕ} (hn : 1 ≤ n)
    (hfit : Fits w (wb + rmqSpace n)) {x : Data 20}
    (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (hB : x.regs rB = rmqB n) (hTwoB : x.regs rTwoB = rmqTwoB n)
    (hM : x.regs rM = rmqM n) (hL : x.regs rL = rmqL n) :
    ∃ y, ExecWithin w rmqLsbTableCode x y (14 * n + 24) ∧
      y.regs rA = aBase ∧ y.regs rN = n ∧ y.regs rWb = wb ∧
      y.regs rB = rmqB n ∧ y.regs rTwoB = rmqTwoB n ∧
      y.regs rM = rmqM n ∧ y.regs rL = rmqL n ∧
      (∀ v, 1 ≤ v → v < rmqTwoB n → IsLsb v (y.mem (rmqLsbAddr wb + v))) ∧
      Modifies (Block.mk (rmqLsbAddr wb) (rmqTwoB n)).footprint x.mem y.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [rmqSpace, Nat.add_assoc] using hfit
  have htwoB_le := rmqTwoB_le hn
  have htwoB_ge : 2 ≤ rmqTwoB n := by
    unfold rmqTwoB
    exact show 2 ^ 1 ≤ 2 ^ rmqB n from Nat.pow_le_pow_right (by omega) (rmqB_pos n)
  let initCode : Code .standard 20 :=
    ram[ rOne ← #1; rZero ← #0; rTmp ← #4; rBlkS ← rWb + rTmp; *rBlkS ← rZero; rI ← #1 ]
  obtain ⟨s₁, hs₁, hs₁_regs, hs₁_mod⟩ :
      ∃ z, ExecWithin w initCode x z 6 ∧
        (z.regs rA = aBase ∧ z.regs rN = n ∧ z.regs rWb = wb ∧ z.regs rB = rmqB n ∧
         z.regs rTwoB = rmqTwoB n ∧ z.regs rM = rmqM n ∧ z.regs rL = rmqL n ∧
         z.regs rOne = 1 ∧ z.regs rZero = 0 ∧ z.regs rBlkS = rmqLsbAddr wb ∧ z.regs rI = 1) ∧
        Modifies (Block.mk (rmqLsbAddr wb) (rmqTwoB n)).footprint x.mem z.mem := by
    refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hWb]
      · refine ⟨⟨by wram_simp [hA], by wram_simp [hN], by wram_simp [hWb], by wram_simp [hB],
          by wram_simp [hTwoB], by wram_simp [hM], by wram_simp [hL], by wram_simp, by wram_simp,
          by wram_simp [rmqLsbAddr], by wram_simp⟩, ?_⟩
        intro a ha
        have hne : a ≠ wb + 4 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; unfold rmqLsbAddr; omega)
        wram_simp [hne])
  let P (k : ℕ) (s : Data 20) : Prop :=
    s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧ s.regs rB = rmqB n ∧
    s.regs rTwoB = rmqTwoB n ∧ s.regs rM = rmqM n ∧ s.regs rL = rmqL n ∧
    s.regs rOne = 1 ∧ s.regs rZero = 0 ∧ s.regs rBlkS = rmqLsbAddr wb ∧
    1 ≤ k ∧ k ≤ rmqTwoB n ∧
    (∀ v, 1 ≤ v → v < k → IsLsb v (s.mem (rmqLsbAddr wb + v)) ∧
      s.mem (rmqLsbAddr wb + v) < rmqB n) ∧
    Modifies (Block.mk (rmqLsbAddr wb) (rmqTwoB n)).footprint x.mem s.mem
  let body : Code .standard 20 :=
    ram[
      rVal ← rI &&& rOne;
      if rVal = rOne then [
        rAddr ← rBlkS + rI;
        *rAddr ← rZero
      ] else [
        rTmp ← rI >>> rOne;
        rAddr ← rBlkS + rTmp;
        rVal ← *rAddr;
        rVal ← rVal + rOne;
        rAddr ← rBlkS + rI;
        *rAddr ← rVal
      ];
      rI ← rI + rOne
    ]
  have hP₁ : P (s₁.regs rI) s₁ := by
    rw [hs₁_regs.2.2.2.2.2.2.2.2.2.2]
    exact ⟨hs₁_regs.1, hs₁_regs.2.1, hs₁_regs.2.2.1, hs₁_regs.2.2.2.1, hs₁_regs.2.2.2.2.1,
      hs₁_regs.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.2.1,
      hs₁_regs.2.2.2.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.2.2.2.1,
      le_rfl, by omega, fun v hv1 hv2 ↦ by omega, hs₁_mod⟩
  obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (w := w) (index := rI) (limit := rTwoB)
    (N := rmqTwoB n) (T := 10) (body := body) P (fun s hs ↦ hs.2.2.2.2.1) (by
    intro s hs hlt
    obtain ⟨hrA, hrN, hrWb, hrB, hrTwoB, hrM, hrL, hr1, hr0, hrBlk, hi1, _, hinv, hmod⟩ := hs
    set v := s.regs rI with hv
    have hv_and : v &&& 1 = v % 2 := Nat.and_one_is_mod v
    have hfit_and : Fits w (v &&& 1) := hfit8.of_le (by rw [hv_and]; omega)
    have hfit_addr_v : Fits w (rmqLsbAddr wb + v) := hfit8.of_le (by unfold rmqLsbAddr; omega)
    have hfit_v1 : Fits w (v + 1) := hfit8.of_le (by omega)
    by_cases hodd : v % 2 = 1
    · have hcond : v &&& 1 = 1 := by rw [hv_and, hodd]
      refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hr1, hr0, hrBlk, ← hv, hcond]
        · refine ⟨⟨by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
            by wram_simp [hrB], by wram_simp [hrTwoB], by wram_simp [hrM], by wram_simp [hrL],
            by wram_simp [hr1], by wram_simp [hr0], by wram_simp [hrBlk],
            by omega, by omega, ?_, ?_⟩, by wram_simp [← hv]⟩
          · intro u hu1 hu2
            by_cases huv : u = v
            · subst huv
              wram_simp
              refine ⟨⟨?_, fun j hj ↦ by omega⟩, rmqB_pos n⟩
              rw [Nat.testBit_zero]
              simp [hodd]
            · have hne : rmqLsbAddr wb + u ≠ rmqLsbAddr wb + v := by omega
              wram_simp [hne]
              exact hinv u hu1 (by omega)
          · intro a ha
            have hne : a ≠ rmqLsbAddr wb + v := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h]; omega)
            wram_simp [hne]
            exact hmod a ha)
    · have heven : v % 2 = 0 := by omega
      have hcond : ¬ (v &&& 1 = 1) := by rw [hv_and]; omega
      have hshr : v >>> 1 = v / 2 := by rw [Nat.shiftRight_eq_div_pow]
      have hhalf_pos : 1 ≤ v / 2 := by omega
      have hhalf_lt : v / 2 < v := Nat.div_lt_self (by omega) (by omega)
      have ⟨⟨htb_half, hlo_half⟩, hlt_b⟩ := hinv (v / 2) hhalf_pos hhalf_lt
      have hlsb_succ : IsLsb v (s.mem (rmqLsbAddr wb + v / 2) + 1) := by
        constructor
        · rw [Nat.testBit_succ]; exact htb_half
        · intro j hj
          cases j with
          | zero => rw [Nat.testBit_zero]; simp [heven]
          | succ j' =>
            rw [Nat.testBit_succ]
            exact hlo_half j' (by omega)
      have hsucc_lt_b : s.mem (rmqLsbAddr wb + v / 2) + 1 < rmqB n := by
        by_contra hge
        have heq : s.mem (rmqLsbAddr wb + v / 2) + 1 = rmqB n := by omega
        have htb := hlsb_succ.1
        rw [heq] at htb
        have hlt_pow : v < 2 ^ rmqB n := hlt
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt_pow] at htb
        simp at htb
      have hfit_half : Fits w (v >>> 1) := hfit8.of_le (by rw [hshr]; omega)
      have hfit_addr_h : Fits w (rmqLsbAddr wb + (v >>> 1)) := hfit8.of_le (by
        rw [hshr]; unfold rmqLsbAddr; omega)
      have hfit_val1 : Fits w (s.mem (rmqLsbAddr wb + (v >>> 1)) + 1) := hfit8.of_le (by
        rw [hshr]; have := rmqB_le hn; omega)
      refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hr1, hr0, hrBlk, ← hv, hcond]
        · refine ⟨⟨by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
            by wram_simp [hrB], by wram_simp [hrTwoB], by wram_simp [hrM], by wram_simp [hrL],
            by wram_simp [hr1], by wram_simp [hr0], by wram_simp [hrBlk],
            by omega, by omega, ?_, ?_⟩, by wram_simp [← hv]⟩
          · intro u hu1 hu2
            by_cases huv : u = v
            · subst huv
              wram_simp [hshr]
              exact ⟨hlsb_succ, hsucc_lt_b⟩
            · have hne : rmqLsbAddr wb + u ≠ rmqLsbAddr wb + v := by omega
              wram_simp [hne]
              exact hinv u hu1 (by omega)
          · intro a ha
            have hne : a ≠ rmqLsbAddr wb + v := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h]; omega)
            wram_simp [hne]
            exact hmod a ha))
    (by rw [hs₁_regs.2.2.2.2.2.2.2.2.2.2]; omega) hP₁
  have hchain : ExecWithin w rmqLsbTableCode x y
      (6 + ((rmqTwoB n - s₁.regs rI) * (10 + 2) + 2)) :=
    hs₁.seq hy
  exact ⟨y, hchain.mono (by omega), hPy.1, hPy.2.1, hPy.2.2.1, hPy.2.2.2.1,
    hPy.2.2.2.2.1, hPy.2.2.2.2.2.1, hPy.2.2.2.2.2.2.1,
    fun v hv1 hv2 ↦ (hPy.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv1 hv2).1,
    hPy.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! #### Phase 3: Floor-log2 table `logTable[0 .. m]` -/

/-- Phase 3: fill `logTable[0 .. m]` at `rmqLogAddr wb n` in `O(m) = O(n)` time. -/
@[expose]
def rmqLogTableCode : Code .standard 20 :=
  (ram[
    rOne ← #1;
    rZero ← #0;
    rTmp ← #6;
    rBlkS ← rWb + rN;
    rBlkS ← rBlkS + rTmp;
    *rBlkS ← rZero;
    rAddr ← rBlkS + rOne;
    *rAddr ← rZero;
    rK ← rM + rOne;
    rI ← #2
  ]).seq (Code.loop (.lt rI rK)
    (ram[
      rTmp ← rI >>> rOne;
      rAddr ← rBlkS + rTmp;
      rVal ← *rAddr;
      rVal ← rVal + rOne;
      rAddr ← rBlkS + rI;
      *rAddr ← rVal;
      rI ← rI + rOne
    ]))

theorem rmqLogTableCode_spec {n w aBase wb : ℕ} (hn : 1 ≤ n)
    (hfit : Fits w (wb + rmqSpace n)) {x : Data 20}
    (hA : x.regs rA = aBase) (hN : x.regs rN = n) (hWb : x.regs rWb = wb)
    (hB : x.regs rB = rmqB n) (hTwoB : x.regs rTwoB = rmqTwoB n)
    (hM : x.regs rM = rmqM n) (hL : x.regs rL = rmqL n) :
    ∃ y, ExecWithin w rmqLogTableCode x y (10 * n + 16) ∧
      y.regs rA = aBase ∧ y.regs rN = n ∧ y.regs rWb = wb ∧
      y.regs rB = rmqB n ∧ y.regs rTwoB = rmqTwoB n ∧
      y.regs rM = rmqM n ∧ y.regs rL = rmqL n ∧
      (∀ k, 1 ≤ k → k ≤ rmqM n → y.mem (rmqLogAddr wb n + k) = Nat.log 2 k) ∧
      Modifies (Block.mk (rmqLogAddr wb n) (rmqM n + 1)).footprint x.mem y.mem := by
  have hfit8 : Fits w (wb + 8 * n + 7) := by simpa only [rmqSpace, Nat.add_assoc] using hfit
  have hm_pos := rmqM_pos hn
  have hm_le := rmqM_le hn
  let initCode : Code .standard 20 :=
    ram[ rOne ← #1; rZero ← #0; rTmp ← #6; rBlkS ← rWb + rN; rBlkS ← rBlkS + rTmp;
         *rBlkS ← rZero; rAddr ← rBlkS + rOne; *rAddr ← rZero; rK ← rM + rOne; rI ← #2 ]
  obtain ⟨s₁, hs₁, hs₁_regs, hs₁_mem1, hs₁_mod⟩ :
      ∃ z, ExecWithin w initCode x z 10 ∧
        (z.regs rA = aBase ∧ z.regs rN = n ∧ z.regs rWb = wb ∧ z.regs rB = rmqB n ∧
         z.regs rTwoB = rmqTwoB n ∧ z.regs rM = rmqM n ∧ z.regs rL = rmqL n ∧
         z.regs rOne = 1 ∧ z.regs rBlkS = rmqLogAddr wb n ∧ z.regs rK = rmqM n + 1 ∧
         z.regs rI = 2) ∧
        z.mem (rmqLogAddr wb n + 1) = 0 ∧
        Modifies (Block.mk (rmqLogAddr wb n) (rmqM n + 1)).footprint x.mem z.mem := by
    refine WP.exists_execWithin (by
      dsimp only [initCode]
      wram_exec [hWb, hN, hM]
      · refine ⟨⟨by wram_simp [hA], by wram_simp [hN], by wram_simp [hWb], by wram_simp [hB],
          by wram_simp [hTwoB], by wram_simp [hM], by wram_simp [hL], by wram_simp,
          by wram_simp [rmqLogAddr], by wram_simp, by wram_simp⟩, by wram_simp [rmqLogAddr], ?_⟩
        intro a ha
        have h0 : a ≠ wb + n + 6 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; unfold rmqLogAddr; omega)
        have h1 : a ≠ wb + n + 6 + 1 := fun h ↦ ha (by
          simp only [Block.mem_footprint, Block.Owns, h]; unfold rmqLogAddr; omega)
        wram_simp [h0, h1])
  by_cases hm1 : rmqM n = 1
  · -- Loop does not execute when `m = 1` (`2 < 2` is false)
    let body : Code .standard 20 :=
      ram[ rTmp ← rI >>> rOne; rAddr ← rBlkS + rTmp; rVal ← *rAddr;
           rVal ← rVal + rOne; rAddr ← rBlkS + rI; *rAddr ← rVal; rI ← rI + rOne ]
    have hstop : ¬ (Cond.lt rI rK).Holds s₁ := by
      change ¬ s₁.regs rI < s₁.regs rK
      rw [hs₁_regs.2.2.2.2.2.2.2.2.2.2, hs₁_regs.2.2.2.2.2.2.2.2.2.1, hm1]; omega
    have hloop := ExecWithin.loop_exit (w := w) (body := body) hstop
    have hchain : ExecWithin w rmqLogTableCode x s₁ (10 + 2) := hs₁.seq hloop
    refine ⟨s₁, hchain.mono (by omega), hs₁_regs.1, hs₁_regs.2.1, hs₁_regs.2.2.1,
      hs₁_regs.2.2.2.1, hs₁_regs.2.2.2.2.1, hs₁_regs.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.1, ?_,
      hs₁_mod⟩
    intro k hk1 hk2
    have hkeq : k = 1 := by omega
    subst hkeq; rw [hs₁_mem1]; simp
  · have hm2 : 2 ≤ rmqM n := by omega
    let P (k : ℕ) (s : Data 20) : Prop :=
      s.regs rA = aBase ∧ s.regs rN = n ∧ s.regs rWb = wb ∧ s.regs rB = rmqB n ∧
      s.regs rTwoB = rmqTwoB n ∧ s.regs rM = rmqM n ∧ s.regs rL = rmqL n ∧
      s.regs rOne = 1 ∧ s.regs rBlkS = rmqLogAddr wb n ∧ s.regs rK = rmqM n + 1 ∧
      2 ≤ k ∧ k ≤ rmqM n + 1 ∧
      (∀ j, 1 ≤ j → j < k → s.mem (rmqLogAddr wb n + j) = Nat.log 2 j) ∧
      Modifies (Block.mk (rmqLogAddr wb n) (rmqM n + 1)).footprint x.mem s.mem
    let body : Code .standard 20 :=
      ram[ rTmp ← rI >>> rOne; rAddr ← rBlkS + rTmp; rVal ← *rAddr;
           rVal ← rVal + rOne; rAddr ← rBlkS + rI; *rAddr ← rVal; rI ← rI + rOne ]
    have hP₁ : P (s₁.regs rI) s₁ := by
      rw [hs₁_regs.2.2.2.2.2.2.2.2.2.2]
      refine ⟨hs₁_regs.1, hs₁_regs.2.1, hs₁_regs.2.2.1, hs₁_regs.2.2.2.1, hs₁_regs.2.2.2.2.1,
        hs₁_regs.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.2.1,
        hs₁_regs.2.2.2.2.2.2.2.2.1, hs₁_regs.2.2.2.2.2.2.2.2.2.1, le_rfl, by omega, ?_, hs₁_mod⟩
      intro j hj1 hj2
      have : j = 1 := by omega
      subst this; rw [hs₁_mem1]; simp
    obtain ⟨y, hy, hPy, _⟩ := ExecWithin.loop_count (w := w) (index := rI) (limit := rK)
      (N := rmqM n + 1) (T := 7) (body := body) P (fun s hs ↦ hs.2.2.2.2.2.2.2.2.2.1) (by
      intro s hs hlt
      obtain ⟨hrA, hrN, hrWb, hrB, hrTwoB, hrM, hrL, hr1, hrBlk, hrK, hk2, _, hinv, hmod⟩ := hs
      set k := s.regs rI with hk
      have hshr : k >>> 1 = k / 2 := by rw [Nat.shiftRight_eq_div_pow]
      have hhalf_pos : 1 ≤ k / 2 := by omega
      have hhalf_lt : k / 2 < k := Nat.div_lt_self (by omega) (by omega)
      have hlog_half := hinv (k / 2) hhalf_pos hhalf_lt
      have hlog_eq : Nat.log 2 (k / 2) + 1 = Nat.log 2 k := by
        rw [Nat.log_of_one_lt_of_le (by omega) (by omega : 2 ≤ k), Nat.add_comm]
      have hlog_le : Nat.log 2 k ≤ n := (Nat.log_lt_self 2 (by omega)).le.trans (by omega)
      refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hr1, hrBlk, ← hk]
        · refine ⟨⟨by wram_simp [hrA], by wram_simp [hrN], by wram_simp [hrWb],
            by wram_simp [hrB], by wram_simp [hrTwoB], by wram_simp [hrM], by wram_simp [hrL],
            by wram_simp [hr1], by wram_simp [hrBlk], by wram_simp [hrK],
            by omega, by omega, ?_, ?_⟩, by wram_simp [← hk]⟩
          · intro j hj1 hj2
            by_cases hjk : j = k
            · subst hjk; wram_simp [hshr, hlog_half, hlog_eq]
            · have hne : rmqLogAddr wb n + j ≠ rmqLogAddr wb n + k := by omega
              wram_simp [hne]; exact hinv j hj1 (by omega)
          · intro a ha
            have hne : a ≠ rmqLogAddr wb n + k := fun h ↦ ha (by
              simp only [Block.mem_footprint, Block.Owns, h]; omega)
            wram_simp [hne]; exact hmod a ha
        all_goals exact hfit8.of_le (by
          try rw [hshr]
          try rw [hlog_half, hlog_eq]
          try unfold rmqLogAddr
          omega)))
      (by rw [hs₁_regs.2.2.2.2.2.2.2.2.2.2]; omega) hP₁
    have hchain : ExecWithin w rmqLogTableCode x y
        (10 + ((rmqM n + 1 - s₁.regs rI) * (7 + 2) + 2)) :=
      hs₁.seq hy
    exact ⟨y, hchain.mono (by omega), hPy.1, hPy.2.1, hPy.2.2.1, hPy.2.2.2.1,
      hPy.2.2.2.2.1, hPy.2.2.2.2.2.1, hPy.2.2.2.2.2.2.1,
      fun k hk1 hk2 ↦ hPy.2.2.2.2.2.2.2.2.2.2.2.2.1 k hk1 (by omega),
      hPy.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2607_01007
