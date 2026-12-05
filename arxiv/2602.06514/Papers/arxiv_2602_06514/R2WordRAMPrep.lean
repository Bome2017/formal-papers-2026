module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.R2DynamicProg
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Input Preprocessing and Ratio-Sorting Stage for `R2 || C_max`

This module defines the `R2 || C_max` Word-RAM instance encoding, 36-register layout, and the
first three stages of the unconditional `Cslib.WordRAM` algorithm for Corollary 1
(`main.tex:510-512`):

* `scanInputCode`: scans the input array `encodeR2 inst` in `O(n + 1)` instructions, computing
  `P = pMaxR2`, `∑ p₁`, `∑ p₂`, `zeroWeightVal`, the disjoint memory-block base pointers, and
  the multiplicity table `cnt[a][b]` for `(a, b) ∈ {1..P} × {0..P}`.
* `buildTypesCode`: materializes `rawTypeList p₁ p₂ P` into three parallel arrays `(A, B, C)` of
  length `K = P * (P + 1)` in `O((P + 1)^2)` instructions.
* `sortTypesCode`: exchange-sorts `(A, B, C)` in non-increasing ratio order `b / a` in
  `O((P + 1)^4)` instructions, producing a verified `ValidTypeList p₁ p₂ P ts`.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset Cslib.WordRAM

/-! ## Word-RAM Instance Encoding, Word-Size Bounds, and Register/Memory Layout -/

/-- An instance of two-machine unrelated makespan minimization `R2 || C_max`. -/
structure R2Instance where
  /-- Number of jobs. -/
  n : ℕ
  /-- Processing times on machine 1. -/
  p₁ : Fin n → ℕ
  /-- Processing times on machine 2. -/
  p₂ : Fin n → ℕ

/-- Flat input encoding placing `p₁` followed by `p₂` (`2 * n` words). -/
def encodeR2 (inst : R2Instance) : List ℕ :=
  List.ofFn inst.p₁ ++ List.ofFn inst.p₂

/-- Input size measure `n + p_max + 2` for transdichotomous word-size bounds. -/
def sizeR2 (inst : R2Instance) : ℕ :=
  inst.n + pMaxR2 inst.p₁ inst.p₂ + 2

theorem encodeR2_length (inst : R2Instance) : (encodeR2 inst).length = 2 * inst.n := by
  simp [encodeR2, two_mul]

theorem sizeR2_eq (inst : R2Instance) : sizeR2 inst = inst.n + pMaxR2 inst.p₁ inst.p₂ + 2 := by
  rfl

/-- Uniform upper bound on all addresses and intermediate arithmetic values of the solver. -/
def wordCap (n P : ℕ) : ℕ :=
  80 * (n + P + 3) ^ 4

theorem fits_le {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a :=
  lt_of_le_of_lt h hb

theorem fits_of_le_wordCap {n P w v : ℕ} (hw : logWidth 8 (n + P + 2) ≤ w)
    (hv : v ≤ wordCap n P) : Fits w v := by
  have h3 : 3 ≤ n + P + 3 := by omega
  have h81 : 81 ≤ (n + P + 3) ^ 4 := by
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ (n + P + 3) ^ 4 := Nat.pow_le_pow_left h3 4
  have hpos : 0 < (n + P + 3) ^ 4 := by positivity
  have hlt : v < (n + P + 2 + 1) ^ 8 := by
    have hpow : (n + P + 2 + 1) ^ 8 = (n + P + 3) ^ 4 * (n + P + 3) ^ 4 := by ring
    rw [hpow]
    unfold wordCap at hv
    nlinarith
  exact (fits_of_lt_pow hlt).mono hw

/-- Explicit expanded polynomial bound on all intermediate values in the solver. -/
@[expose] def valBound (n P : ℕ) : ℕ :=
  8 * (n * P) + 8 * (P * (P * P)) + 20 * (P * P) + 20 * n + 20 * P + 100

theorem valBound_le_wordCap (n P : ℕ) : valBound n P ≤ wordCap n P := by
  set S := n + P + 3
  have hn : n ≤ S := by omega
  have hP : P ≤ S := by omega
  have h3 : 3 ≤ S := by omega
  have h1 : n * P ≤ S ^ 4 := by
    calc n * P ≤ S * S := Nat.mul_le_mul hn hP
      _ ≤ S * S * (S * S) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = S ^ 4 := by ring
  have h2 : P * (P * P) ≤ S ^ 4 := by
    calc P * (P * P) ≤ S * (S * S) := Nat.mul_le_mul hP (Nat.mul_le_mul hP hP)
      _ ≤ S * (S * S) * S := Nat.le_mul_of_pos_right _ (by positivity)
      _ = S ^ 4 := by ring
  have h3' : P * P ≤ S ^ 4 := by
    calc P * P ≤ S * S := Nat.mul_le_mul hP hP
      _ ≤ S * S * (S * S) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = S ^ 4 := by ring
  have h4 : n ≤ S ^ 4 := by
    calc n ≤ S := hn
      _ ≤ S * (S * S * S) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = S ^ 4 := by ring
  have h4P : P ≤ S ^ 4 := by
    calc P ≤ S := hP
      _ ≤ S * (S * S * S) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = S ^ 4 := by ring
  have h5 : 100 ≤ 4 * S ^ 4 := by
    have : 81 ≤ S ^ 4 := calc 81 = 3 ^ 4 := by norm_num
      _ ≤ S ^ 4 := Nat.pow_le_pow_left h3 4
    omega
  have hcap : wordCap n P = 80 * S ^ 4 := rfl
  rw [hcap, valBound]
  omega

theorem fits_valBound {n P w : ℕ} (hw : logWidth 8 (n + P + 2) ≤ w) :
    Fits w (8 * (n * P) + 8 * (P * (P * P)) + 20 * (P * P) + 20 * n + 20 * P + 100) :=
  fits_of_le_wordCap hw (valBound_le_wordCap n P)

theorem inputFits_encodeR2 {inst : R2Instance} {w : ℕ}
    (hw : logWidth 8 (sizeR2 inst) ≤ w) : InputFits w (encodeR2 inst) := by
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  refine ⟨?_, ?_⟩
  · rw [encodeR2_length]
    exact fits_le (by omega) hF
  · intro x hx
    simp only [encodeR2, List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hle : inst.p₁ j ≤ pMaxR2 inst.p₁ inst.p₂ := le_pMaxR2_left inst.p₁ inst.p₂ j
      exact fits_le (by omega) hF
    · have hle : inst.p₂ j ≤ pMaxR2 inst.p₁ inst.p₂ := le_pMaxR2_right inst.p₁ inst.p₂ j
      exact fits_le (by omega) hF

theorem init_mem_p1 (inst : R2Instance) (j : Fin inst.n) :
    (Data.init (encodeR2 inst) : Data 36).mem (1 + j.val) = inst.p₁ j := by
  have h := Data.init_mem_succ (r := 36) (encodeR2 inst) j.val
  have heq : j.val + 1 = 1 + j.val := by omega
  rw [← heq, h, List.getD_eq_getElem?_getD, encodeR2,
    List.getElem?_append_left (by simp [j.isLt]), List.getElem?_eq_getElem (by simp [j.isLt])]
  simp

theorem init_mem_p2 (inst : R2Instance) (j : Fin inst.n) :
    (Data.init (encodeR2 inst) : Data 36).mem (1 + inst.n + j.val) = inst.p₂ j := by
  have h := Data.init_mem_append (r := 36) (List.ofFn inst.p₁) (List.ofFn inst.p₂) j.val
  rw [List.length_ofFn] at h
  have heq : inst.n + 1 + j.val = 1 + inst.n + j.val := by omega
  rw [← heq]
  simpa [encodeR2, List.getD_eq_getElem?_getD] using h

/-! ### 36-Register Assignment -/

/-- Constant `1`. -/
abbrev rOne : Fin 36 := 0
/-- Constant `2`. -/
abbrev rTwo : Fin 36 := 1
/-- Job count `n`. -/
abbrev rN : Fin 36 := 2
/-- Maximum processing time `P = pMaxR2`. -/
abbrev rP : Fin 36 := 3
/-- `P + 1`. -/
abbrev rP1 : Fin 36 := 4
/-- Type count `K = P * (P + 1)`. -/
abbrev rK : Fin 36 := 5
/-- Proximity DP weight bound `B = 2 * P * P`. -/
abbrev rB : Fin 36 := 6
/-- Sentinel `INF = 2 * P * P * P + 1`. -/
abbrev rINF : Fin 36 := 7
/-- Total processing time `∑ p₁`. -/
abbrev rSumP1 : Fin 36 := 8
/-- Total processing time `∑ p₂`. -/
abbrev rSumP2 : Fin 36 := 9
/-- Total machine-2 value of zero-`p₁` jobs. -/
abbrev rZeroV : Fin 36 := 10
/-- Base address of `cnt[(P + 1)^2]`. -/
abbrev rCntB : Fin 36 := 11
/-- Base address of `typeA[K]`. -/
abbrev rAB : Fin 36 := 12
/-- Base address of `typeB[K]`. -/
abbrev rBB : Fin 36 := 13
/-- Base address of `typeC[K]`. -/
abbrev rCB : Fin 36 := 14
/-- Base address of `g[K]`. -/
abbrev rGB : Fin 36 := 15
/-- Base address of `usedA[P + 1]`. -/
abbrev rUsedB : Fin 36 := 16
/-- Base address of `dpAdd[B + 1]`. -/
abbrev rAddB : Fin 36 := 17
/-- Base address of `dpRem[B + 1]`. -/
abbrev rRemB : Fin 36 := 18
/-- Binary-search lower bound and final output register. -/
abbrev rLo : Fin 36 := 19
/-- Binary-search upper bound. -/
abbrev rHi : Fin 36 := 20
/-- Candidate makespan `C`. -/
abbrev rC : Fin 36 := 21
/-- Decision flag (`1` iff feasible). -/
abbrev rOk : Fin 36 := 22
/-- Greedy weight `W_g`. -/
abbrev rWg : Fin 36 := 23
/-- Greedy value `V_g`. -/
abbrev rVg : Fin 36 := 24
/-- Greedy stop flag / remaining capacity. -/
abbrev rStop : Fin 36 := 25
/-- Loop counter `i`. -/
abbrev rI : Fin 36 := 26
/-- Loop counter `j`. -/
abbrev rJ : Fin 36 := 27
/-- Weight / DP loop counter `w`. -/
abbrev rW : Fin 36 := 28
/-- Scratch processing time `a`. -/
abbrev rA : Fin 36 := 29
/-- Scratch processing time `b`. -/
abbrev rBv : Fin 36 := 30
/-- Scratch count / comparison value. -/
abbrev rCnt : Fin 36 := 31
/-- Scratch memory address. -/
abbrev rAddr : Fin 36 := 32
/-- General temporary 1. -/
abbrev rT1 : Fin 36 := 33
/-- General temporary 2. -/
abbrev rT2 : Fin 36 := 34
/-- General temporary 3. -/
abbrev rT3 : Fin 36 := 35

/-! ### Disjoint Scratch Memory Layout -/

/-- Base address of multiplicity table `cnt[(P + 1) * (P + 1)]`. -/
@[expose] def cntBase (n : ℕ) : ℕ := 2 * n + 1
/-- Base address of type weight array `A[K]`. -/
@[expose] def aBase (n P : ℕ) : ℕ := cntBase n + (P + 1) * (P + 1)
/-- Base address of type value array `B[K]`. -/
@[expose] def bBase (n P : ℕ) : ℕ := aBase n P + P * (P + 1)
/-- Base address of type multiplicity array `C[K]`. -/
@[expose] def cBase (n P : ℕ) : ℕ := bBase n P + P * (P + 1)
/-- Base address of greedy count array `g[K]`. -/
@[expose] def gBase (n P : ℕ) : ℕ := cBase n P + P * (P + 1)
/-- Base address of per-weight usage counter `used[P + 1]`. -/
@[expose] def usedBase (n P : ℕ) : ℕ := gBase n P + P * (P + 1)
/-- Base address of `dpAdd[2 * P * P + 1]`. -/
@[expose] def addBase (n P : ℕ) : ℕ := usedBase n P + (P + 1)
/-- Base address of `dpRem[2 * P * P + 1]`. -/
@[expose] def remBase (n P : ℕ) : ℕ := addBase n P + (2 * P * P + 1)
/-- End address past all scratch blocks. -/
@[expose] def endBase (n P : ℕ) : ℕ := remBase n P + (2 * P * P + 1)

theorem endBase_le_valBound (n P : ℕ) : endBase n P ≤ valBound n P := by
  unfold endBase remBase addBase usedBase gBase cBase bBase aBase cntBase valBound
  have h1 : (P + 1) * (P + 1) = P * P + 2 * P + 1 := by ring
  have h2 : P * (P + 1) = P * P + P := by ring
  have h3 : 2 * P * P = 2 * (P * P) := by ring
  omega

theorem aBase_add_lt_gBase {n P k : ℕ} (hk : k < P * (P + 1)) : aBase n P + k < gBase n P := by
  unfold gBase cBase bBase; omega

theorem bBase_add_lt_gBase {n P k : ℕ} (hk : k < P * (P + 1)) : bBase n P + k < gBase n P := by
  unfold gBase cBase; omega

theorem cBase_add_lt_gBase {n P k : ℕ} (hk : k < P * (P + 1)) : cBase n P + k < gBase n P := by
  unfold gBase; omega

theorem gBase_add_lt_usedBase {n P k : ℕ} (hk : k < P * (P + 1)) :
    gBase n P + k < usedBase n P := by
  unfold usedBase; omega

theorem gBase_le_usedBase (n P : ℕ) : gBase n P ≤ usedBase n P := by
  unfold usedBase; omega

theorem usedBase_add_lt_addBase {n P a : ℕ} (ha : a ≤ P) : usedBase n P + a < addBase n P := by
  unfold addBase; omega

theorem usedBase_le_addBase (n P : ℕ) : usedBase n P ≤ addBase n P := by
  unfold addBase; omega

theorem addBase_add_lt_remBase {n P w : ℕ} (hw : w ≤ 2 * P * P) :
    addBase n P + w < remBase n P := by
  unfold remBase; omega

theorem addBase_le_remBase (n P : ℕ) : addBase n P ≤ remBase n P := by
  unfold remBase; omega

theorem usedBase_add_lt_remBase {n P a : ℕ} (ha : a ≤ P) : usedBase n P + a < remBase n P :=
  (usedBase_add_lt_addBase ha).trans_le (addBase_le_remBase n P)

theorem usedBase_le_remBase (n P : ℕ) : usedBase n P ≤ remBase n P :=
  (usedBase_le_addBase n P).trans (addBase_le_remBase n P)

theorem fits_endBase {n P w : ℕ} (hw : logWidth 8 (n + P + 2) ≤ w) :
    Fits w (endBase n P) :=
  fits_le (endBase_le_valBound n P) (fits_valBound hw)

theorem fits_blocks {n P w : ℕ} (hw : logWidth 8 (n + P + 2) ≤ w) :
    Fits w (cntBase n + (P + 1) * (P + 1)) ∧
    Fits w (aBase n P + P * (P + 1)) ∧
    Fits w (bBase n P + P * (P + 1)) ∧
    Fits w (cBase n P + P * (P + 1)) ∧
    Fits w (gBase n P + P * (P + 1)) ∧
    Fits w (usedBase n P + (P + 1)) ∧
    Fits w (addBase n P + (2 * P * P + 1)) ∧
    Fits w (remBase n P + (2 * P * P + 1)) := by
  have hE := fits_endBase hw
  refine ⟨fits_le ?_ hE, fits_le ?_ hE, fits_le ?_ hE, fits_le ?_ hE,
    fits_le ?_ hE, fits_le ?_ hE, fits_le ?_ hE, hE⟩ <;>
    (unfold endBase remBase addBase usedBase gBase cBase bBase aBase; omega)

/-- Global register invariant holding all instance parameters and block base pointers. -/
structure HasLayout (inst : R2Instance) (d : Data 36) : Prop where
  one_eq : d.regs rOne = 1
  two_eq : d.regs rTwo = 2
  n_eq : d.regs rN = inst.n
  P_eq : d.regs rP = pMaxR2 inst.p₁ inst.p₂
  P1_eq : d.regs rP1 = pMaxR2 inst.p₁ inst.p₂ + 1
  K_eq : d.regs rK = pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1)
  B_eq : d.regs rB = 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂
  INF_eq : d.regs rINF = 2 * pMaxR2 inst.p₁ inst.p₂ * pMaxR2 inst.p₁ inst.p₂ *
    pMaxR2 inst.p₁ inst.p₂ + 1
  sumP1_eq : d.regs rSumP1 = ∑ j : Fin inst.n, inst.p₁ j
  sumP2_eq : d.regs rSumP2 = ∑ j : Fin inst.n, inst.p₂ j
  zeroV_eq : d.regs rZeroV = zeroWeightVal inst.p₁ inst.p₂
  cntB_eq : d.regs rCntB = cntBase inst.n
  aB_eq : d.regs rAB = aBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  bB_eq : d.regs rBB = bBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  cB_eq : d.regs rCB = cBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  gB_eq : d.regs rGB = gBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  usedB_eq : d.regs rUsedB = usedBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  addB_eq : d.regs rAddB = addBase inst.n (pMaxR2 inst.p₁ inst.p₂)
  remB_eq : d.regs rRemB = remBase inst.n (pMaxR2 inst.p₁ inst.p₂)

theorem HasLayout.of_regs_eq {inst : R2Instance} {d d' : Data 36} (h : HasLayout inst d)
    (heq : ∀ r : Fin 36, r.val ≤ 18 → d'.regs r = d.regs r) : HasLayout inst d' where
  one_eq := (heq rOne (by decide)).trans h.one_eq
  two_eq := (heq rTwo (by decide)).trans h.two_eq
  n_eq := (heq rN (by decide)).trans h.n_eq
  P_eq := (heq rP (by decide)).trans h.P_eq
  P1_eq := (heq rP1 (by decide)).trans h.P1_eq
  K_eq := (heq rK (by decide)).trans h.K_eq
  B_eq := (heq rB (by decide)).trans h.B_eq
  INF_eq := (heq rINF (by decide)).trans h.INF_eq
  sumP1_eq := (heq rSumP1 (by decide)).trans h.sumP1_eq
  sumP2_eq := (heq rSumP2 (by decide)).trans h.sumP2_eq
  zeroV_eq := (heq rZeroV (by decide)).trans h.zeroV_eq
  cntB_eq := (heq rCntB (by decide)).trans h.cntB_eq
  aB_eq := (heq rAB (by decide)).trans h.aB_eq
  bB_eq := (heq rBB (by decide)).trans h.bB_eq
  cB_eq := (heq rCB (by decide)).trans h.cB_eq
  gB_eq := (heq rGB (by decide)).trans h.gB_eq
  usedB_eq := (heq rUsedB (by decide)).trans h.usedB_eq
  addB_eq := (heq rAddB (by decide)).trans h.addB_eq
  remB_eq := (heq rRemB (by decide)).trans h.remB_eq

theorem HasLayout.set_gt {inst : R2Instance} {d : Data 36} (h : HasLayout inst d)
    {r : Fin 36} (hr : 18 < r.val) (v : ℕ) : HasLayout inst (d.set r v) :=
  h.of_regs_eq fun r' hr' => Data.set_regs_of_ne (by intro hEq; subst hEq; omega) v

theorem HasLayout.write_mem {inst : R2Instance} {d : Data 36} (h : HasLayout inst d)
    (a v : ℕ) : HasLayout inst (d.write a v) :=
  h.of_regs_eq fun _ _ => rfl

/-- Predicate stating that arrays `(aBase, bBase, cBase)` hold the list `ts` of job types. -/
structure HoldsTypes (n P : ℕ) (ts : List JobType) (mem : ℕ → ℕ) : Prop where
  len_eq : ts.length = P * (P + 1)
  a_eq : ∀ k (hk : k < ts.length), mem (aBase n P + k) = ts[k].a
  b_eq : ∀ k (hk : k < ts.length), mem (bBase n P + k) = ts[k].b
  c_eq : ∀ k (hk : k < ts.length), mem (cBase n P + k) = ts[k].c

/-- Predicate stating that `cnt` holds exact job multiplicities for `(a, b) ∈ {1..P} × {0..P}`. -/
def HoldsCounts (inst : R2Instance) (mem : ℕ → ℕ) : Prop :=
  let P := pMaxR2 inst.p₁ inst.p₂
  ∀ a b, 1 ≤ a → a ≤ P → b ≤ P →
    mem (cntBase inst.n + a * (P + 1) + b) =
      (univ.filter fun j : Fin inst.n => inst.p₁ j = a ∧ inst.p₂ j = b).card

theorem sum_p1_le (inst : R2Instance) :
    (∑ j : Fin inst.n, inst.p₁ j) ≤ inst.n * pMaxR2 inst.p₁ inst.p₂ := by
  calc ∑ j : Fin inst.n, inst.p₁ j
      ≤ ∑ _j : Fin inst.n, pMaxR2 inst.p₁ inst.p₂ :=
        Finset.sum_le_sum fun j _ => le_pMaxR2_left inst.p₁ inst.p₂ j
    _ = inst.n * pMaxR2 inst.p₁ inst.p₂ := by simp

theorem sum_p2_le (inst : R2Instance) :
    (∑ j : Fin inst.n, inst.p₂ j) ≤ inst.n * pMaxR2 inst.p₁ inst.p₂ := by
  calc ∑ j : Fin inst.n, inst.p₂ j
      ≤ ∑ _j : Fin inst.n, pMaxR2 inst.p₁ inst.p₂ :=
        Finset.sum_le_sum fun j _ => le_pMaxR2_right inst.p₁ inst.p₂ j
    _ = inst.n * pMaxR2 inst.p₁ inst.p₂ := by simp

theorem zeroWeightVal_le_sum_p2 (inst : R2Instance) :
    zeroWeightVal inst.p₁ inst.p₂ ≤ ∑ j : Fin inst.n, inst.p₂ j := by
  rw [zeroWeightVal_eq]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## Stage 1: Input Scanning, Layout Initialization, and Multiplicity Counting -/

/-- Loop body of Stage 1a: accumulate `P`, `∑ p₁`, `∑ p₂`, and `zeroWeightVal`. -/
def scanStatsBody : Code .standard 36 := ram[
  rAddr ← rOne + rI; rA ← *rAddr;
  rAddr ← rAddr + rN; rBv ← *rAddr;
  if rP < rA then [ rP ← rA ] else [ rT1 ← #0 ];
  if rP < rBv then [ rP ← rBv ] else [ rT1 ← #0 ];
  rSumP1 ← rSumP1 + rA;
  rSumP2 ← rSumP2 + rBv;
  rT1 ← #0;
  if rA = rT1 then [ rZeroV ← rZeroV + rBv ] else [ rT1 ← #0 ];
  rI ← rI + rOne
]

/-- Stage 1a: read `n` and compute `P`, `∑ p₁`, `∑ p₂`, and `zeroWeightVal`. -/
def scanStatsCode : Code .standard 36 := ram[
  rOne ← #1; rTwo ← #2;
  rAddr ← #0; rT1 ← *rAddr; rN ← rT1 / rTwo;
  rP ← #0; rSumP1 ← #0; rSumP2 ← #0; rZeroV ← #0; rI ← #0;
  while rI < rN do [ ⟪scanStatsBody⟫ ]
]

/-- Stage 1b: initialize layout registers `rP1, rK, rB, rINF, rCntB, …, rRemB`. -/
def layoutInitCode : Code .standard 36 := ram[
  rP1 ← rP + rOne;
  rK ← rP * rP1;
  rT1 ← rP * rP;
  rB ← rTwo * rT1;
  rT2 ← rB * rP;
  rINF ← rT2 + rOne;
  rT1 ← rTwo * rN;
  rCntB ← rT1 + rOne;
  rT2 ← rP1 * rP1;
  rAB ← rCntB + rT2;
  rBB ← rAB + rK;
  rCB ← rBB + rK;
  rGB ← rCB + rK;
  rUsedB ← rGB + rK;
  rAddB ← rUsedB + rP1;
  rT3 ← rB + rOne;
  rRemB ← rAddB + rT3
]

/-- Loop body of Stage 1c: increment `cnt[p₁ j][p₂ j]` when `0 < p₁ j`. -/
def countJobsBody : Code .standard 36 := ram[
  rAddr ← rOne + rI; rA ← *rAddr;
  rAddr ← rAddr + rN; rBv ← *rAddr;
  rT1 ← #0;
  if rT1 < rA then [
    rT2 ← rA * rP1;
    rT2 ← rT2 + rBv;
    rAddr ← rCntB + rT2;
    rT3 ← *rAddr;
    rT3 ← rT3 + rOne;
    *rAddr ← rT3
  ] else [ rT1 ← #0 ];
  rI ← rI + rOne
]

/-- Stage 1c: populate `cnt[a][b]` over `j = 0..n-1`. -/
def countJobsCode : Code .standard 36 := ram[
  rI ← #0;
  while rI < rN do [ ⟪countJobsBody⟫ ]
]

/-- Full Stage 1: scan input, initialize layout registers, and count multiplicities. -/
def scanInputCode : Code .standard 36 := ram[
  ⟪scanStatsCode⟫;
  ⟪layoutInitCode⟫;
  ⟪countJobsCode⟫
]

private lemma filter_lt_succ_sum {n : ℕ} (k : ℕ) (hk : k < n) (f : Fin n → ℕ) :
    (∑ j : Fin n with j.val < k + 1, f j) =
      (∑ j : Fin n with j.val < k, f j) + f ⟨k, hk⟩ := by
  have hset : (univ.filter fun j : Fin n => j.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun j : Fin n => j.val < k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

private lemma filter_lt_succ_zeroVal {n : ℕ} (k : ℕ) (hk : k < n) (p₁ p₂ : Fin n → ℕ) :
    (∑ j : Fin n with j.val < k + 1 ∧ p₁ j = 0, p₂ j) =
      (∑ j : Fin n with j.val < k ∧ p₁ j = 0, p₂ j) +
        if p₁ ⟨k, hk⟩ = 0 then p₂ ⟨k, hk⟩ else 0 := by
  by_cases h0 : p₁ ⟨k, hk⟩ = 0
  · simp only [h0, ↓reduceIte]
    have hset : (univ.filter fun j : Fin n => j.val < k + 1 ∧ p₁ j = 0) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin n => j.val < k ∧ p₁ j = 0) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases hEq : j.val = k
        · exact Or.inl hEq
        · exact Or.inr ⟨by omega, hp⟩
      · rintro (hEq | ⟨hlt, hp⟩)
        · have hj : j = ⟨k, hk⟩ := Fin.ext hEq
          subst hj
          exact ⟨by omega, h0⟩
        · exact ⟨by omega, hp⟩
    rw [hset, Finset.sum_insert (by simp), add_comm]
  · simp only [h0, ↓reduceIte, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hp⟩
      have hne : j.val ≠ k := fun hEq => h0 ((Fin.ext hEq : j = ⟨k, hk⟩) ▸ hp)
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨by omega, hp⟩

private lemma filter_lt_succ_card {n : ℕ} (k : ℕ) (hk : k < n) (p₁ p₂ : Fin n → ℕ) (a b : ℕ) :
    (univ.filter fun j : Fin n => j.val < k + 1 ∧ p₁ j = a ∧ p₂ j = b).card =
      (univ.filter fun j : Fin n => j.val < k ∧ p₁ j = a ∧ p₂ j = b).card +
        if p₁ ⟨k, hk⟩ = a ∧ p₂ ⟨k, hk⟩ = b then 1 else 0 := by
  by_cases hab : p₁ ⟨k, hk⟩ = a ∧ p₂ ⟨k, hk⟩ = b
  · simp only [hab, and_self, ↓reduceIte]
    have hset : (univ.filter fun j : Fin n => j.val < k + 1 ∧ p₁ j = a ∧ p₂ j = b) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin n => j.val < k ∧ p₁ j = a ∧ p₂ j = b) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hp1, hp2⟩
        by_cases hEq : j.val = k
        · exact Or.inl hEq
        · exact Or.inr ⟨by omega, hp1, hp2⟩
      · rintro (hEq | ⟨hlt, hp1, hp2⟩)
        · have hj : j = ⟨k, hk⟩ := Fin.ext hEq
          subst hj
          exact ⟨by omega, hab.1, hab.2⟩
        · exact ⟨by omega, hp1, hp2⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · simp only [hab, ↓reduceIte, add_zero]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hp1, hp2⟩
      have hne : j.val ≠ k := fun hEq =>
        hab ((Fin.ext hEq : j = ⟨k, hk⟩) ▸ ⟨hp1, hp2⟩)
      exact ⟨by omega, hp1, hp2⟩
    · rintro ⟨hlt, hp1, hp2⟩
      exact ⟨by omega, hp1, hp2⟩

theorem scanStats_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w) :
    let x₀ : Data 36 := .init (encodeR2 inst)
    ∃ y, ExecWithin w scanStatsCode x₀ y (20 * inst.n + 14) ∧
      y.mem = x₀.mem ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rN = inst.n ∧
      y.regs rP = pMaxR2 inst.p₁ inst.p₂ ∧
      y.regs rSumP1 = ∑ j : Fin inst.n, inst.p₁ j ∧
      y.regs rSumP2 = ∑ j : Fin inst.n, inst.p₂ j ∧
      y.regs rZeroV = zeroWeightVal inst.p₁ inst.p₂ := by
  dsimp only
  set x₀ : Data 36 := .init (encodeR2 inst)
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  have h0 : x₀.mem 0 = 2 * inst.n := by
    simp [x₀, Data.init_mem_zero, encodeR2_length]
  have hsum1_le : (∑ j : Fin inst.n, inst.p₁ j) ≤ inst.n * P := sum_p1_le inst
  have hsum2_le : (∑ j : Fin inst.n, inst.p₂ j) ≤ inst.n * P := sum_p2_le inst
  let prefP (k : ℕ) : ℕ :=
    (univ.filter fun j : Fin inst.n => j.val < k).sup fun j => max (inst.p₁ j) (inst.p₂ j)
  have hprefP_step : ∀ k (hk : k < inst.n),
      prefP (k + 1) = max (max (prefP k) (inst.p₁ ⟨k, hk⟩)) (inst.p₂ ⟨k, hk⟩) := by
    intro k hk
    have hset : (univ.filter fun j : Fin inst.n => j.val < k + 1) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin inst.n => j.val < k) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    simp only [prefP, hset, Finset.sup_insert]
    omega
  have hprefP_end : prefP inst.n = P := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => max_le (le_pMaxR2_left _ _ j) (le_pMaxR2_right _ _ j)
    · rw [pMaxR2_le_iff]
      refine ⟨fun j => (le_max_left _ _).trans
        (Finset.le_sup (f := fun j => max (inst.p₁ j) (inst.p₂ j)) (by simp)),
        fun j => (le_max_right _ _).trans
          (Finset.le_sup (f := fun j => max (inst.p₁ j) (inst.p₂ j)) (by simp))⟩
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    d.mem = x₀.mem ∧ d.regs rOne = 1 ∧ d.regs rTwo = 2 ∧ d.regs rN = inst.n ∧
    d.regs rP = prefP k ∧
    d.regs rSumP1 = (∑ j : Fin inst.n with j.val < k, inst.p₁ j) ∧
    d.regs rSumP2 = (∑ j : Fin inst.n with j.val < k, inst.p₂ j) ∧
    d.regs rZeroV = (∑ j : Fin inst.n with j.val < k ∧ inst.p₁ j = 0, inst.p₂ j)
  have hloop : ∀ d, Inv (d.regs rI) d → d.regs rI < inst.n →
      ∃ z, ExecWithin w scanStatsBody d z 18 ∧ Inv (d.regs rI + 1) z ∧
        z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hmem, h1, h2, hN, hPeq, hs1, hs2, hzv⟩ := hInv
    let jf : Fin inst.n := ⟨d.regs rI, hk⟩
    have hp1 : d.mem (1 + d.regs rI) = inst.p₁ jf := by rw [hmem]; exact init_mem_p1 inst jf
    have hp2 : d.mem (1 + d.regs rI + inst.n) = inst.p₂ jf := by
      rw [hmem, show 1 + d.regs rI + inst.n = 1 + inst.n + d.regs rI by omega]
      exact init_mem_p2 inst jf
    have hp1_le : inst.p₁ jf ≤ P := le_pMaxR2_left _ _ jf
    have hp2_le : inst.p₂ jf ≤ P := le_pMaxR2_right _ _ jf
    have hs1_le : (∑ j : Fin inst.n with j.val < d.regs rI, inst.p₁ j) + inst.p₁ jf ≤
        inst.n * P := by
      rw [← filter_lt_succ_sum (d.regs rI) hk]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum1_le
    have hs2_le : (∑ j : Fin inst.n with j.val < d.regs rI, inst.p₂ j) + inst.p₂ jf ≤
        inst.n * P := by
      rw [← filter_lt_succ_sum (d.regs rI) hk]
      exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum2_le
    have hzv_le : (∑ j : Fin inst.n with j.val < d.regs rI ∧ inst.p₁ j = 0, inst.p₂ j) +
        inst.p₂ jf ≤ inst.n * P := by
      have hsub : (∑ j : Fin inst.n with j.val < d.regs rI ∧ inst.p₁ j = 0, inst.p₂ j) ≤
          ∑ j : Fin inst.n with j.val < d.regs rI, inst.p₂ j :=
        Finset.sum_le_sum_of_subset fun j hj =>
          mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.1⟩
      omega
    refine WP.exists_execWithin ?_
    unfold scanStatsBody
    wram_exec * [h1, h2, hN, hPeq, hs1, hs2, hzv, hp1, hp2]
    all_goals
      refine ⟨?_, by wram_simp *⟩
      refine ⟨hmem, by wram_simp *, by wram_simp *, by wram_simp *, ?_, ?_, ?_, ?_⟩
      · wram_simp *; rw [hprefP_step _ hk]; dsimp only [jf] at *; omega
      · wram_simp *; rw [filter_lt_succ_sum _ hk]
      · wram_simp *; rw [filter_lt_succ_sum _ hk]
      · wram_simp *; rw [filter_lt_succ_zeroVal _ hk]; dsimp only [jf] at *; split_ifs <;> omega
  refine WP.exists_execWithin ?_
  unfold scanStatsCode
  wram_exec * [h0]
  have hdiv : 2 * inst.n / 2 = inst.n := by omega
  let d₀ := (((((((((x₀.set rOne 1).set rTwo 2).set rAddr 0).set rT1
    (2 * inst.n)).set rN (2 * inst.n / 2)).set rP 0).set rSumP1 0).set rSumP2 0).set
    rZeroV 0).set rI 0
  have hinit_inv : Inv 0 d₀ := by
    refine ⟨rfl, by wram_simp *, by wram_simp *, by wram_simp *; exact hdiv, ?_, ?_, ?_, ?_⟩
    all_goals (wram_simp *; simp [prefP])
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.2.2.2.1) hloop
      (by simp [d₀] : d₀.regs rI ≤ inst.n)
      (by simpa [d₀, Data.set_regs_self] using hinit_inv)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hmem, h1, h2, hN, hPeq, hs1, hs2, hzv⟩ := hyInv
  have hf_all : (univ.filter fun j : Fin inst.n => j.val < inst.n) = univ := by
    ext j; simp
  have hzv_eq : (∑ j : Fin inst.n with j.val < inst.n ∧ inst.p₁ j = 0, inst.p₂ j) =
      zeroWeightVal inst.p₁ inst.p₂ := by
    rw [zeroWeightVal_eq]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp
  refine ⟨by omega, hmem, h1, h2, hN, hPeq.trans hprefP_end, ?_, ?_, hzv.trans hzv_eq⟩
  · rwa [hf_all] at hs1
  · rwa [hf_all] at hs2

theorem layoutInit_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2) (hN : x.regs rN = inst.n)
    (hP : x.regs rP = pMaxR2 inst.p₁ inst.p₂)
    (hs1 : x.regs rSumP1 = ∑ j : Fin inst.n, inst.p₁ j)
    (hs2 : x.regs rSumP2 = ∑ j : Fin inst.n, inst.p₂ j)
    (hzv : x.regs rZeroV = zeroWeightVal inst.p₁ inst.p₂) :
    ∃ y, ExecWithin w layoutInitCode x y 17 ∧ y.mem = x.mem ∧ HasLayout inst y := by
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  have hK_exp : P * (P + 1) = P * P + P := by ring
  have hP1sq : (P + 1) * (P + 1) = P * P + 2 * P + 1 := by ring
  have h2PP : 2 * (P * P) = 2 * P * P := by ring
  have h2PPP : 2 * (P * P) * P = 2 * (P * (P * P)) := by ring
  refine WP.exists_execWithin ?_
  unfold layoutInitCode
  wram_exec * [h1, h2, hN, hP, hs1, hs2, hzv]
  refine ⟨rfl, ?_⟩
  constructor
  all_goals wram_simp * [h1, h2, hN, hP, hs1, hs2, hzv]
  all_goals simp only [P, cntBase, aBase, bBase, cBase, gBase, usedBase, addBase, remBase]
  all_goals ring

theorem countJobs_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x)
    (hmem_in : ∀ a < cntBase inst.n, x.mem a = (Data.init (encodeR2 inst) : Data 36).mem a)
    (hmem_zero : ∀ a, cntBase inst.n ≤ a → x.mem a = 0) :
    ∃ y, ExecWithin w countJobsCode x y (18 * inst.n + 5) ∧
      HasLayout inst y ∧ HoldsCounts inst y.mem ∧
      (∀ a, a < cntBase inst.n ∨ aBase inst.n (pMaxR2 inst.p₁ inst.p₂) ≤ a →
        y.mem a = x.mem a) := by
  set P := pMaxR2 inst.p₁ inst.p₂
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  have hFcnt := (fits_blocks hw).1
  let Inv (k : ℕ) (d : Data 36) : Prop :=
    HasLayout inst d ∧
    (∀ a, a < cntBase inst.n ∨ aBase inst.n P ≤ a → d.mem a = x.mem a) ∧
    (∀ a b, 1 ≤ a → a ≤ P → b ≤ P →
      d.mem (cntBase inst.n + a * (P + 1) + b) =
        (univ.filter fun j : Fin inst.n => j.val < k ∧ inst.p₁ j = a ∧ inst.p₂ j = b).card)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < inst.n →
      ∃ z, ExecWithin w countJobsBody d z 16 ∧ Inv (d.regs rI + 1) z ∧
        z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hdL, hframe, hcnt⟩ := hInv
    let jf : Fin inst.n := ⟨d.regs rI, hk⟩
    have hp1 : d.mem (1 + d.regs rI) = inst.p₁ jf := by
      rw [hframe _ (Or.inl (by unfold cntBase; omega)),
        hmem_in _ (by unfold cntBase; omega)]
      exact init_mem_p1 inst jf
    have hp2 : d.mem (1 + d.regs rI + inst.n) = inst.p₂ jf := by
      rw [hframe _ (Or.inl (by unfold cntBase; omega)),
        hmem_in _ (by unfold cntBase; omega),
        show 1 + d.regs rI + inst.n = 1 + inst.n + d.regs rI by omega]
      exact init_mem_p2 inst jf
    have hp1_le : inst.p₁ jf ≤ P := le_pMaxR2_left _ _ jf
    have hp2_le : inst.p₂ jf ≤ P := le_pMaxR2_right _ _ jf
    have hmul_le : inst.p₁ jf * (P + 1) + inst.p₂ jf < (P + 1) * (P + 1) := by nlinarith
    have hdP1 : d.regs rP1 = P + 1 := hdL.P1_eq
    have hdCntB : d.regs rCntB = cntBase inst.n := hdL.cntB_eq
    refine WP.exists_execWithin ?_
    unfold countJobsBody
    wram_exec * [hdL.one_eq, hdL.n_eq, hdP1, hdCntB, hp1, hp2]
    · -- Branch 1: `0 < inst.p₁ jf`
      have hpa : 1 ≤ inst.p₁ jf := by omega
      have haddr_lt : cntBase inst.n + (inst.p₁ jf * (P + 1) + inst.p₂ jf) < aBase inst.n P := by
        unfold aBase; omega
      have haddr_ge : cntBase inst.n ≤ cntBase inst.n + (inst.p₁ jf * (P + 1) + inst.p₂ jf) := by
        omega
      refine ⟨⟨?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hdL | apply HasLayout.write_mem |
          apply HasLayout.set_gt _ (by decide))
      · intro a ha
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)]
        exact hframe a ha
      · intro a b ha1 haP hbP
        simp only [Data.set_mem, Data.write_mem]
        rw [filter_lt_succ_card (d.regs rI) hk inst.p₁ inst.p₂ a b]
        by_cases hEq : inst.p₁ jf = a ∧ inst.p₂ jf = b
        · have hidx : cntBase inst.n + a * (P + 1) + b =
              cntBase inst.n + (inst.p₁ jf * (P + 1) + inst.p₂ jf) := by
            rw [hEq.1, hEq.2]; omega
          rw [hidx, Function.update_self, ← hidx, hcnt a b ha1 haP hbP]
          simp [jf, hEq]
        · have hne : cntBase inst.n + a * (P + 1) + b ≠
              cntBase inst.n + (inst.p₁ jf * (P + 1) + inst.p₂ jf) := by
            intro hcol
            have h1 : a * (P + 1) + b = inst.p₁ jf * (P + 1) + inst.p₂ jf := by omega
            have hq := congrArg (· / (P + 1)) h1
            have hr := congrArg (· % (P + 1)) h1
            have hq1 : (a * (P + 1) + b) / (P + 1) = a := by
              rw [mul_comm, Nat.mul_add_div (Nat.succ_pos P), Nat.div_eq_of_lt (by omega),
                add_zero]
            have hq2 : (inst.p₁ jf * (P + 1) + inst.p₂ jf) / (P + 1) = inst.p₁ jf := by
              rw [mul_comm, Nat.mul_add_div (Nat.succ_pos P), Nat.div_eq_of_lt (by omega),
                add_zero]
            have hr1 : (a * (P + 1) + b) % (P + 1) = b := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hr2 : (inst.p₁ jf * (P + 1) + inst.p₂ jf) % (P + 1) = inst.p₂ jf := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            exact hEq ⟨(hq1.symm.trans (hq.trans hq2)).symm,
              (hr1.symm.trans (hr.trans hr2)).symm⟩
          rw [Function.update_of_ne hne, hcnt a b ha1 haP hbP]
          simp [jf, hEq]
    · -- Branch 2: `inst.p₁ jf = 0`
      refine ⟨⟨?_, ?_, ?_⟩, by wram_simp *⟩
      · repeat (first | exact hdL | apply HasLayout.set_gt _ (by decide))
      · intro a ha; exact hframe a ha
      · intro a b ha1 haP hbP
        simp only [Data.set_mem]
        rw [filter_lt_succ_card (d.regs rI) hk inst.p₁ inst.p₂ a b, hcnt a b ha1 haP hbP]
        have hne : ¬(inst.p₁ jf = a ∧ inst.p₂ jf = b) := by omega
        simp [jf, hne]
    · -- Remaining `hfit` for incremented count
      have hpa : 1 ≤ inst.p₁ jf := by omega
      have hcur := hcnt (inst.p₁ jf) (inst.p₂ jf) hpa hp1_le hp2_le
      have hcard_le : (univ.filter fun j : Fin inst.n =>
          j.val < d.regs rI ∧ inst.p₁ j = inst.p₁ jf ∧ inst.p₂ j = inst.p₂ jf).card ≤ inst.n :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hidx_eq : cntBase inst.n + (inst.p₁ jf * (P + 1) + inst.p₂ jf) =
          cntBase inst.n + inst.p₁ jf * (P + 1) + inst.p₂ jf := by omega
      rw [hidx_eq, hcur]
      exact fits_le (by omega) hF
  refine WP.exists_execWithin ?_
  unfold countJobsCode
  wram_exec *
  have hinit_inv : Inv 0 (x.set rI 0) := by
    refine ⟨hL.set_gt (by decide) 0, fun _ _ => rfl, fun a b _ _ _ => ?_⟩
    simp only [Data.set_mem, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty]
    exact hmem_zero _ (by omega)
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.1.n_eq) hbody
      (by wram_simp *; omega : (x.set rI 0).regs rI ≤ inst.n)
      (by simpa [Data.set_regs_self] using hinit_inv)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hyL, hyF, hyC⟩ := hyInv
  refine ⟨by simp only [Data.set_regs_self] at *; omega, hyL, fun a b ha1 haP hbP => ?_, hyF⟩
  rw [hyC a b ha1 haP hbP]
  congr 1
  ext j
  simp

theorem scanInput_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w) :
    ∃ y, ExecWithin w scanInputCode (.init (encodeR2 inst)) y (38 * inst.n + 36) ∧
      HasLayout inst y ∧ HoldsCounts inst y.mem := by
  refine WP.exists_execWithin ?_
  unfold scanInputCode
  wram_call (scanStats_exec inst hw) with u ⟨hmem, h1, h2, hN, hP, hs1, hs2, hzv⟩
  wram_call (layoutInit_exec inst hw u h1 h2 hN hP hs1 hs2 hzv) with v ⟨hvmem, hvL⟩
  have hvin : ∀ a < cntBase inst.n, v.mem a = (Data.init (encodeR2 inst) : Data 36).mem a := by
    intro a _; rw [hvmem, hmem]
  have hvzero : ∀ a, cntBase inst.n ≤ a → v.mem a = 0 := by
    intro a ha
    rw [hvmem, hmem]
    exact Data.init_mem_of_length_lt (by rw [encodeR2_length]; unfold cntBase at ha; omega)
  wram_call (countJobs_exec inst hw v hvL hvin hvzero) with z ⟨hzL, hzC, _⟩
  exact ⟨by omega, hzL, hzC⟩

/-! ## Stage 2: Materializing `rawTypeList` into `(A, B, C)` -/

/-- Ratio ordering `v.b * u.a ≤ u.b * v.a` is transitive on positive-weight job types. -/
theorem ratio_le_trans {u v w : JobType} (hv : 1 ≤ v.a)
    (huv : v.b * u.a ≤ u.b * v.a) (hvw : w.b * v.a ≤ v.b * w.a) :
    w.b * u.a ≤ u.b * w.a := by
  have h1 : (w.b * u.a) * v.a = (w.b * v.a) * u.a := by ring
  have h2 : (v.b * w.a) * u.a = (v.b * u.a) * w.a := by ring
  have h3 : (u.b * v.a) * w.a = (u.b * w.a) * v.a := by ring
  have hmul : (w.b * u.a) * v.a ≤ (u.b * w.a) * v.a := by
    calc (w.b * u.a) * v.a = (w.b * v.a) * u.a := h1
      _ ≤ (v.b * w.a) * u.a := Nat.mul_le_mul_right _ hvw
      _ = (v.b * u.a) * w.a := h2
      _ ≤ (u.b * v.a) * w.a := Nat.mul_le_mul_right _ huv
      _ = (u.b * w.a) * v.a := h3
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Any ratio-sorted permutation of a complete, duplicate-free type table is a `ValidTypeList`. -/
theorem validTypeList_of_perm {n P : ℕ} {p₁ p₂ : Fin n → ℕ} {ts₁ ts₂ : List JobType}
    (hp₁ : ∀ j : Fin n, p₁ j ≤ P) (hp₂ : ∀ j : Fin n, p₂ j ≤ P)
    (htb : ∀ t ∈ ts₁, 1 ≤ t.a ∧ t.a ≤ P ∧ t.b ≤ P)
    (hnd : (ts₁.map fun t => (t.a, t.b)).Nodup)
    (hcomp : ∀ a b, 1 ≤ a → a ≤ P → b ≤ P → ∃ t ∈ ts₁, t.a = a ∧ t.b = b)
    (hcnt : ∀ t ∈ ts₁, t.c = (univ.filter fun j : Fin n => p₁ j = t.a ∧ p₂ j = t.b).card)
    (hperm : ts₂.Perm ts₁)
    (hsorted : ts₂.Pairwise fun u v => v.b * u.a ≤ u.b * v.a) :
    ValidTypeList p₁ p₂ P ts₂ where
  bound_p₁ := hp₁
  bound_p₂ := hp₂
  type_bounds := fun t ht => htb t (hperm.subset ht)
  nodup_ab := (hperm.map _).nodup_iff.mpr hnd
  complete_ab := fun a b ha1 haP hbP => by
    obtain ⟨t, ht, hta, htb'⟩ := hcomp a b ha1 haP hbP
    exact ⟨t, hperm.symm.subset ht, hta, htb'⟩
  count_eq := fun t ht => hcnt t (hperm.subset ht)
  ratio_sorted := hsorted

/-- Raw row-major enumeration of the `P * (P + 1)` positive-weight types
`(a, b) ∈ {1..P} × {0..P}` indexed by `k = (a - 1) * (P + 1) + b`. -/
def rawTypeList {n : ℕ} (p₁ p₂ : Fin n → ℕ) (P : ℕ) : List JobType :=
  List.ofFn fun k : Fin (P * (P + 1)) =>
    let a := k.val / (P + 1) + 1
    let b := k.val % (P + 1)
    ⟨a, b, (univ.filter fun j : Fin n => p₁ j = a ∧ p₂ j = b).card⟩

theorem length_rawTypeList {n : ℕ} (p₁ p₂ : Fin n → ℕ) (P : ℕ) :
    (rawTypeList p₁ p₂ P).length = P * (P + 1) := by
  simp [rawTypeList]

theorem rawTypeList_getElem {n : ℕ} (p₁ p₂ : Fin n → ℕ) (P k : ℕ)
    (hk : k < (rawTypeList p₁ p₂ P).length) :
    (rawTypeList p₁ p₂ P)[k] =
      ⟨k / (P + 1) + 1, k % (P + 1),
        (univ.filter fun j : Fin n => p₁ j = k / (P + 1) + 1 ∧ p₂ j = k % (P + 1)).card⟩ := by
  simp [rawTypeList]

theorem rawTypeList_spec {n : ℕ} (p₁ p₂ : Fin n → ℕ) (P : ℕ) :
    (∀ t ∈ rawTypeList p₁ p₂ P, 1 ≤ t.a ∧ t.a ≤ P ∧ t.b ≤ P) ∧
    ((rawTypeList p₁ p₂ P).map fun t => (t.a, t.b)).Nodup ∧
    (∀ a b, 1 ≤ a → a ≤ P → b ≤ P → ∃ t ∈ rawTypeList p₁ p₂ P, t.a = a ∧ t.b = b) ∧
    (∀ t ∈ rawTypeList p₁ p₂ P,
      t.c = (univ.filter fun j : Fin n => p₁ j = t.a ∧ p₂ j = t.b).card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [rawTypeList, List.mem_ofFn] at ht
    obtain ⟨k, rfl⟩ := ht
    have hk : k.val < (P + 1) * P := by have := k.isLt; nlinarith
    have hq : k.val / (P + 1) < P := Nat.div_lt_of_lt_mul hk
    have hr : k.val % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
    exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt hq, Nat.le_of_lt_succ hr⟩
  · rw [rawTypeList, List.map_ofFn, List.nodup_ofFn]
    intro k₁ k₂ hEq
    simp only [Function.comp_def, Prod.mk.injEq] at hEq
    have hq : k₁.val / (P + 1) = k₂.val / (P + 1) := by omega
    have hr : k₁.val % (P + 1) = k₂.val % (P + 1) := hEq.2
    have hv : k₁.val = k₂.val := by
      rw [← Nat.div_add_mod k₁.val (P + 1), ← Nat.div_add_mod k₂.val (P + 1), hq, hr]
    exact Fin.ext hv
  · intro a b ha1 haP hbP
    have ha_le : a - 1 + 1 ≤ P := by omega
    have hlt : (a - 1) * (P + 1) + b < P * (P + 1) := by
      calc (a - 1) * (P + 1) + b
          < (a - 1) * (P + 1) + (P + 1) := by omega
        _ = (a - 1 + 1) * (P + 1) := by ring
        _ ≤ P * (P + 1) := Nat.mul_le_mul_right _ ha_le
    let k : Fin (P * (P + 1)) := ⟨(a - 1) * (P + 1) + b, hlt⟩
    refine ⟨(rawTypeList p₁ p₂ P)[k.val]'(by simp [rawTypeList]), List.getElem_mem _, ?_, ?_⟩
    · simp only [rawTypeList, List.getElem_ofFn, k]
      have hcomm : (a - 1) * (P + 1) + b = (P + 1) * (a - 1) + b := by ring
      have hdiv : ((a - 1) * (P + 1) + b) / (P + 1) = a - 1 := by
        rw [hcomm, Nat.mul_add_div (Nat.succ_pos P), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    · simp only [rawTypeList, List.getElem_ofFn, k]
      have hcomm : (a - 1) * (P + 1) + b = (P + 1) * (a - 1) + b := by ring
      rw [hcomm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro t ht
    rw [rawTypeList, List.mem_ofFn] at ht
    obtain ⟨k, rfl⟩ := ht
    rfl

/-- Loop body of Stage 2: populate `(A[i], B[i], C[i])` for `i = 0..K-1`. -/
def buildTypesBody : Code .standard 36 := ram[
  rT1 ← rI / rP1;
  rA ← rT1 + rOne;
  rBv ← rI % rP1;
  rT2 ← rA * rP1;
  rT2 ← rT2 + rBv;
  rAddr ← rCntB + rT2;
  rCnt ← *rAddr;
  rAddr ← rAB + rI; *rAddr ← rA;
  rAddr ← rBB + rI; *rAddr ← rBv;
  rAddr ← rCB + rI; *rAddr ← rCnt;
  rI ← rI + rOne
]

/-- Stage 2: build the raw type table `(A, B, C)` of length `K = P * (P + 1)`. -/
def buildTypesCode : Code .standard 36 := ram[
  rI ← #0;
  while rI < rK do [ ⟪buildTypesBody⟫ ]
]

theorem buildTypes_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x) (hC : HoldsCounts inst x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w buildTypesCode x y (16 * (P * (P + 1)) + 4) ∧
      HasLayout inst y ∧ HoldsTypes inst.n P (rawTypeList inst.p₁ inst.p₂ P) y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  set raw := rawTypeList inst.p₁ inst.p₂ P
  have hraw_len : raw.length = K := length_rawTypeList inst.p₁ inst.p₂ P
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨hFcnt, hFa, hFb, hFc, _, _, _, _⟩ := fits_blocks hw
  have hK_exp : K = P * P + P := by dsimp [K]; ring
  let Inv (m : ℕ) (d : Data 36) : Prop :=
    HasLayout inst d ∧
    HoldsCounts inst d.mem ∧
    (∀ k, k < m → (hk : k < raw.length) →
      d.mem (aBase inst.n P + k) = raw[k].a ∧
      d.mem (bBase inst.n P + k) = raw[k].b ∧
      d.mem (cBase inst.n P + k) = raw[k].c)
  have hbody : ∀ d, Inv (d.regs rI) d → d.regs rI < K →
      ∃ z, ExecWithin w buildTypesBody d z 14 ∧ Inv (d.regs rI + 1) z ∧
        z.regs rI = d.regs rI + 1 := by
    intro d hInv hk
    obtain ⟨hdL, hdC, hpref⟩ := hInv
    set i := d.regs rI
    have hi_def : d.regs rI = i := rfl
    have hi_mul : i < (P + 1) * P := by nlinarith
    have hq : i / (P + 1) < P := Nat.div_lt_of_lt_mul hi_mul
    have hr : i % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
    have ha1 : 1 ≤ i / (P + 1) + 1 := Nat.succ_pos _
    have haP : i / (P + 1) + 1 ≤ P := Nat.succ_le_of_lt hq
    have hbP : i % (P + 1) ≤ P := Nat.le_of_lt_succ hr
    have hmul_le : (i / (P + 1) + 1) * (P + 1) + i % (P + 1) < (P + 1) * (P + 1) := by nlinarith
    have hdP1 : d.regs rP1 = P + 1 := hdL.P1_eq
    have hdCntB : d.regs rCntB = cntBase inst.n := hdL.cntB_eq
    have hdAB : d.regs rAB = aBase inst.n P := hdL.aB_eq
    have hdBB : d.regs rBB = bBase inst.n P := hdL.bB_eq
    have hdCB : d.regs rCB = cBase inst.n P := hdL.cB_eq
    have hcnt_i : d.mem (cntBase inst.n + ((i / (P + 1) + 1) * (P + 1) + i % (P + 1))) =
        (univ.filter fun j : Fin inst.n =>
          inst.p₁ j = i / (P + 1) + 1 ∧ inst.p₂ j = i % (P + 1)).card := by
      rw [show cntBase inst.n + ((i / (P + 1) + 1) * (P + 1) + i % (P + 1)) =
        cntBase inst.n + (i / (P + 1) + 1) * (P + 1) + i % (P + 1) by omega]
      exact hdC _ _ ha1 haP hbP
    refine WP.exists_execWithin ?_
    unfold buildTypesBody
    wram_exec * [hdL.one_eq, hdP1, hdCntB, hdAB, hdBB, hdCB, hi_def, hcnt_i]
    refine ⟨⟨?_, ?_, ?_⟩, by wram_simp *⟩
    · repeat (first | exact hdL | apply HasLayout.write_mem | apply HasLayout.set_gt _ (by decide))
    · intro a b ha1' haP' hbP'
      simp only [Data.set_mem, Data.write_mem]
      have hlt_a : cntBase inst.n + a * (P + 1) + b < aBase inst.n P := by
        unfold aBase; nlinarith
      have hge_b : aBase inst.n P ≤ bBase inst.n P := by unfold bBase; omega
      have hge_c : bBase inst.n P ≤ cBase inst.n P := by unfold cBase; omega
      dsimp only [P] at *
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hdC a b ha1' haP' hbP'
    · intro k hkm hkr
      simp only [Data.set_mem, Data.write_mem]
      have hda : aBase inst.n P + K = bBase inst.n P := rfl
      have hdb : bBase inst.n P + K = cBase inst.n P := rfl
      by_cases hki : k = i
      · subst hki
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, Function.update_of_ne (by omega), Function.update_self,
          Function.update_self]
        rw [rawTypeList_getElem]
        exact ⟨rfl, rfl, rfl⟩
      · have hkm' : k < i := by omega
        obtain ⟨ha_old, hb_old, hc_old⟩ := hpref k hkm' hkr
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact ⟨ha_old, hb_old, hc_old⟩
  refine WP.exists_execWithin ?_
  unfold buildTypesCode
  wram_exec *
  have hinit_inv : Inv 0 (x.set rI 0) :=
    ⟨hL.set_gt (by decide) 0, hC, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, hyExec, hyInv, _⟩ :=
    ExecWithin.loop_count Inv (fun _ h => h.1.K_eq) hbody
      (by wram_simp *; omega : (x.set rI 0).regs rI ≤ K)
      (by simpa [Data.set_regs_self] using hinit_inv)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hyL, _, hyT⟩ := hyInv
  dsimp only [K, P] at hraw_len ⊢
  simp only [Data.set_regs_self, Nat.sub_zero] at *
  refine ⟨by omega, hyL,
    ⟨hraw_len, fun k hk => (hyT k (by omega) hk).1,
      fun k hk => (hyT k (by omega) hk).2.1,
      fun k hk => (hyT k (by omega) hk).2.2⟩⟩

/-! ## Stage 3: Exchange Sort by Ratio `b / a` -/

/-- Inner loop body of exchange sort: compare `(i, j)` and swap if `B[i] * A[j] < B[j] * A[i]`. -/
def sortInnerBody : Code .standard 36 := ram[
  rAddr ← rAB + rI; rA ← *rAddr;
  rAddr ← rBB + rI; rBv ← *rAddr;
  rAddr ← rAB + rJ; rT1 ← *rAddr;
  rAddr ← rBB + rJ; rT2 ← *rAddr;
  rCnt ← rBv * rT1;
  rT3 ← rT2 * rA;
  if rCnt < rT3 then [
    rAddr ← rAB + rI; *rAddr ← rT1;
    rAddr ← rAB + rJ; *rAddr ← rA;
    rAddr ← rBB + rI; *rAddr ← rT2;
    rAddr ← rBB + rJ; *rAddr ← rBv;
    rAddr ← rCB + rI; rT1 ← *rAddr;
    rAddr ← rCB + rJ; rT2 ← *rAddr;
    *rAddr ← rT1;
    rAddr ← rCB + rI; *rAddr ← rT2
  ] else [ rT1 ← #0 ];
  rJ ← rJ + rOne
]

/-- Outer loop body of exchange sort: place the maximum-ratio remaining type at index `i`. -/
def sortOuterBody : Code .standard 36 := ram[
  rJ ← rI + rOne;
  while rJ < rK do [ ⟪sortInnerBody⟫ ];
  rI ← rI + rOne
]

/-- Stage 3: sort `(A, B, C)` in non-increasing ratio order `b / a`. -/
def sortTypesCode : Code .standard 36 := ram[
  rI ← #0;
  while rI < rK do [ ⟪sortOuterBody⟫ ]
]

private def listSwap {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : List α :=
  (List.finRange l.length).map fun k =>
    l[(Equiv.swap (⟨i, hi⟩ : Fin l.length) ⟨j, hj⟩ k).val]

private lemma length_listSwap {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    (listSwap l hi hj).length = l.length := by
  simp [listSwap]

private lemma listSwap_perm {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) :
    (listSwap l hi hj).Perm l := by
  let σ : Equiv.Perm (Fin l.length) := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
  have hbij : ((List.finRange l.length).map σ).Perm (List.finRange l.length) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
      (List.nodup_finRange _)).mpr fun k => by
        simpa only [List.mem_map, List.mem_finRange, true_and, iff_true] using
          ⟨σ.symm k, σ.apply_symm_apply k⟩
  have hfin : (List.finRange l.length).map (fun k : Fin l.length => l[k.val]) = l := by
    apply List.ext_getElem <;> simp
  have hmap : listSwap l hi hj =
      ((List.finRange l.length).map σ).map (fun k : Fin l.length => l[k.val]) := by
    simp [listSwap, List.map_map, σ, Function.comp_def]
  rw [hmap]
  simpa only [hfin] using hbij.map (fun k : Fin l.length => l[k.val])

private lemma listSwap_getElem {α : Type*} (l : List α) {i j k : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hk : k < (listSwap l hi hj).length) :
    (listSwap l hi hj)[k] =
      if k = i then l[j]
      else if k = j then l[i]
      else l[k]'(by simpa [listSwap] using hk) := by
  have hk' : k < l.length := by simpa [listSwap] using hk
  simp only [listSwap, List.getElem_map, List.getElem_finRange]
  simp only [Equiv.swap_apply_def, Fin.ext_iff]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

theorem sortTypes_exec {w : ℕ} (inst : R2Instance) (hw : logWidth 8 (sizeR2 inst) ≤ w)
    (x : Data 36) (hL : HasLayout inst x)
    (hT0 : HoldsTypes inst.n (pMaxR2 inst.p₁ inst.p₂)
      (rawTypeList inst.p₁ inst.p₂ (pMaxR2 inst.p₁ inst.p₂)) x.mem) :
    let P := pMaxR2 inst.p₁ inst.p₂
    ∃ y, ExecWithin w sortTypesCode x y (35 * (P * (P + 1)) ^ 2 + 10 * (P * (P + 1)) + 4) ∧
      HasLayout inst y ∧
      ∃ ts, ValidTypeList inst.p₁ inst.p₂ P ts ∧ HoldsTypes inst.n P ts y.mem := by
  dsimp only
  set P := pMaxR2 inst.p₁ inst.p₂
  set K := P * (P + 1)
  set raw := rawTypeList inst.p₁ inst.p₂ P
  obtain ⟨hraw_b, hraw_nd, hraw_comp, hraw_cnt⟩ := rawTypeList_spec inst.p₁ inst.p₂ P
  rw [sizeR2_eq] at hw
  have hF := fits_valBound hw
  obtain ⟨_, hFa, hFb, hFc, _, _, _, _⟩ := fits_blocks hw
  have hK_exp : K = P * P + P := by dsimp [K]; ring
  let OuterInv (i : ℕ) (d : Data 36) : Prop :=
    HasLayout inst d ∧
    ∃ ts : List JobType, ts.Perm raw ∧ HoldsTypes inst.n P ts d.mem ∧
      ∀ p q (hp : p < ts.length) (hq : q < ts.length),
        p < i → p < q → ts[q].b * ts[p].a ≤ ts[p].b * ts[q].a
  have houter : ∀ d, OuterInv (d.regs rI) d → d.regs rI < K →
      ∃ z, ExecWithin w sortOuterBody d z (35 * K + 6) ∧ OuterInv (d.regs rI + 1) z ∧
        z.regs rI = d.regs rI + 1 := by
    intro d hO hi
    obtain ⟨hdL, ts₀, hperm₀, hT₀, hord₀⟩ := hO
    set i := d.regs rI
    have hi_def : d.regs rI = i := rfl
    let InnerInv (j : ℕ) (u : Data 36) : Prop :=
      HasLayout inst u ∧ u.regs rI = i ∧ i < j ∧
      ∃ ts : List JobType, ts.Perm raw ∧ HoldsTypes inst.n P ts u.mem ∧
        (∀ p q (hp : p < ts.length) (hq : q < ts.length),
          p < i → p < q → ts[q].b * ts[p].a ≤ ts[p].b * ts[q].a) ∧
        (∀ q (hq : q < ts.length) (hi' : i < ts.length),
          i < q → q < j → ts[q].b * ts[i].a ≤ ts[i].b * ts[q].a)
    have hinner : ∀ u, InnerInv (u.regs rJ) u → u.regs rJ < K →
        ∃ v, ExecWithin w sortInnerBody u v 32 ∧ InnerInv (u.regs rJ + 1) v ∧
          v.regs rJ = u.regs rJ + 1 := by
      intro u hIn hj
      obtain ⟨huL, hui, hij, ts, hperm, hT, hpref, hdom⟩ := hIn
      set j := u.regs rJ
      have hj_def : u.regs rJ = j := rfl
      have hi_lt : i < ts.length := hT.len_eq.symm ▸ hi
      have hj_lt : j < ts.length := hT.len_eq.symm ▸ hj
      have hbi : 1 ≤ ts[i].a ∧ ts[i].a ≤ P ∧ ts[i].b ≤ P :=
        hraw_b ts[i] (hperm.subset (List.getElem_mem hi_lt))
      have hbj : 1 ≤ ts[j].a ∧ ts[j].a ≤ P ∧ ts[j].b ≤ P :=
        hraw_b ts[j] (hperm.subset (List.getElem_mem hj_lt))
      have hmul1 : ts[i].b * ts[j].a ≤ P * P := Nat.mul_le_mul hbi.2.2 hbj.2.1
      have hmul2 : ts[j].b * ts[i].a ≤ P * P := Nat.mul_le_mul hbj.2.2 hbi.2.1
      have huAB : u.regs rAB = aBase inst.n P := huL.aB_eq
      have huBB : u.regs rBB = bBase inst.n P := huL.bB_eq
      have huCB : u.regs rCB = cBase inst.n P := huL.cB_eq
      have hai_m : u.mem (aBase inst.n P + i) = ts[i].a := hT.a_eq i hi_lt
      have hbi_m : u.mem (bBase inst.n P + i) = ts[i].b := hT.b_eq i hi_lt
      have hci_m : u.mem (cBase inst.n P + i) = ts[i].c := hT.c_eq i hi_lt
      have haj_m : u.mem (aBase inst.n P + j) = ts[j].a := hT.a_eq j hj_lt
      have hbj_m : u.mem (bBase inst.n P + j) = ts[j].b := hT.b_eq j hj_lt
      have hcj_m : u.mem (cBase inst.n P + j) = ts[j].c := hT.c_eq j hj_lt
      refine WP.exists_execWithin ?_
      unfold sortInnerBody
      wram_exec * [huL.one_eq, huAB, huBB, huCB, hui, hj_def, hai_m, hbi_m, haj_m, hbj_m]
      · -- Branch 1: `ts[i].b * ts[j].a < ts[j].b * ts[i].a`: swapped!
        set ts' := listSwap ts hi_lt hj_lt
        have hlen' : ts'.length = K := by simp [ts', length_listSwap, hT.len_eq, K]
        have hperm' : ts'.Perm raw := (listSwap_perm ts hi_lt hj_lt).trans hperm
        have hda : aBase inst.n P + K = bBase inst.n P := rfl
        have hdb : bBase inst.n P + K = cBase inst.n P := rfl
        have hci_m' : Function.update (Function.update (Function.update
            (Function.update u.mem (aBase inst.n P + i) ts[j].a)
            (aBase inst.n P + j) ts[i].a)
            (bBase inst.n P + i) ts[j].b)
            (bBase inst.n P + j) ts[i].b (cBase inst.n P + i) = ts[i].c := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hci_m
        have hcj_m' : Function.update (Function.update (Function.update
            (Function.update u.mem (aBase inst.n P + i) ts[j].a)
            (aBase inst.n P + j) ts[i].a)
            (bBase inst.n P + i) ts[j].b)
            (bBase inst.n P + j) ts[i].b (cBase inst.n P + j) = ts[j].c := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hcj_m
        refine ⟨⟨?_, by wram_simp * [hui], by omega, ts', hperm', ?_, ?_, ?_⟩,
          by wram_simp *⟩
        · repeat (first | exact huL | apply HasLayout.write_mem |
            apply HasLayout.set_gt _ (by decide))
        · refine ⟨hlen', fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
          · rw [listSwap_getElem ts hi_lt hj_lt hk]
            simp only [Data.set_mem, Data.write_mem]
            have hkl : k < K := hlen' ▸ hk
            by_cases hki : k = i
            · subst hki
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
              simp
            · by_cases hkj : k = j
              · subst hkj
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self]
                simp [hki]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                simp [hki, hkj, hT.a_eq k (by rw [hT.len_eq]; exact hkl)]
          · rw [listSwap_getElem ts hi_lt hj_lt hk]
            simp only [Data.set_mem, Data.write_mem]
            have hkl : k < K := hlen' ▸ hk
            by_cases hki : k = i
            · subst hki
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
              simp
            · by_cases hkj : k = j
              · subst hkj
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self]
                simp [hki]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                simp [hki, hkj, hT.b_eq k (by rw [hT.len_eq]; exact hkl)]
          · rw [listSwap_getElem ts hi_lt hj_lt hk]
            simp only [Data.set_mem, Data.write_mem]
            have hkl : k < K := hlen' ▸ hk
            by_cases hki : k = i
            · subst hki
              rw [Function.update_self]
              simp [hcj_m']
            · by_cases hkj : k = j
              · subst hkj
                rw [Function.update_of_ne (by omega), Function.update_self]
                simp [hki, hci_m']
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                simp [hki, hkj, hT.c_eq k (by rw [hT.len_eq]; exact hkl)]
        · intro p q hp hq hpi hpq
          have hts_len : ts'.length = ts.length := length_listSwap ts hi_lt hj_lt
          rw [listSwap_getElem ts hi_lt hj_lt hp, listSwap_getElem ts hi_lt hj_lt hq]
          have hp_ne_i : p ≠ i := by omega
          have hp_ne_j : p ≠ j := by omega
          simp only [hp_ne_i, hp_ne_j, ↓reduceIte]
          split_ifs with hqi hqj
          · exact hpref p j (hts_len ▸ hp) hj_lt hpi (by omega)
          · exact hpref p i (hts_len ▸ hp) hi_lt hpi (by omega)
          · exact hpref p q (hts_len ▸ hp) (hts_len ▸ hq) hpi hpq
        · intro q hq hi_lt' hiq hqj
          have hts_len : ts'.length = ts.length := length_listSwap ts hi_lt hj_lt
          rw [listSwap_getElem ts hi_lt hj_lt hq, listSwap_getElem ts hi_lt hj_lt hi_lt']
          simp only [↓reduceIte]
          have hqi : q ≠ i := by omega
          have hji : j ≠ i := by omega
          by_cases hqj_eq : q = j
          · subst hqj_eq
            simp only [hji, ↓reduceIte]
            omega
          · simp only [hqi, hqj_eq, ↓reduceIte]
            have hq_ts : q < ts.length := hts_len ▸ hq
            have h1 : ts[q].b * ts[i].a ≤ ts[i].b * ts[q].a :=
              hdom q hq_ts hi_lt hiq (by omega)
            exact ratio_le_trans hbi.1 (by omega) h1
      · -- Branch 2: no swap!
        refine ⟨⟨?_, by wram_simp * [hui], by omega, ts, hperm, hT, hpref, ?_⟩,
          by wram_simp *⟩
        · repeat (first | exact huL | apply HasLayout.set_gt _ (by decide))
        · intro q hq hi' hiq hqj
          by_cases hqj_eq : q = j
          · subst hqj_eq; omega
          · exact hdom q hq hi' hiq (by omega)
    refine WP.exists_execWithin ?_
    unfold sortOuterBody
    wram_exec * [hdL.one_eq, hi_def]
    have hinit_in : InnerInv (i + 1) (d.set rJ (i + 1)) :=
      ⟨hdL.set_gt (by decide) _, by wram_simp *, by omega, ts₀, hperm₀, hT₀, hord₀,
        fun _ _ _ h1 h2 => by omega⟩
    obtain ⟨v, hvExec, hvIn, _⟩ :=
      ExecWithin.loop_count InnerInv (fun _ h => h.1.K_eq) hinner
        (by wram_simp *; omega : (d.set rJ (i + 1)).regs rJ ≤ K)
        (by simpa [Data.set_regs_self] using hinit_in)
    refine WP.of_execWithin hvExec ?_
    obtain ⟨hvL, hvi, _, ts, hperm, hT, hpref, hdom⟩ := hvIn
    wram_exec * [hvL.one_eq, hvi]
    refine ⟨?_, ⟨hvL.set_gt (by decide) _, ts, hperm, hT, ?_⟩, by wram_simp *⟩
    · simp only [Data.set_regs_self] at *
      have hKeq : pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) = K := rfl
      rw [hKeq]
      omega
    · intro p q hp hq hpi hpq
      by_cases hpeq : p = i
      · subst hpeq
        exact hdom q hq hp hpq (hT.len_eq ▸ hq)
      · exact hpref p q hp hq (by omega) hpq
  refine WP.exists_execWithin ?_
  unfold sortTypesCode
  wram_exec *
  have hinit_o : OuterInv 0 (x.set rI 0) :=
    ⟨hL.set_gt (by decide) 0, raw, List.Perm.refl _, hT0,
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨y, hyExec, hyO, _⟩ :=
    ExecWithin.loop_count OuterInv (fun _ h => h.1.K_eq) houter
      (by wram_simp *; omega : (x.set rI 0).regs rI ≤ K)
      (by simpa [Data.set_regs_self] using hinit_o)
  refine WP.of_execWithin hyExec ?_
  obtain ⟨hyL, ts, hperm, hT, hord⟩ := hyO
  have hsorted : ts.Pairwise fun u v => v.b * u.a ≤ u.b * v.a := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    exact hord p q hp hq (hT.len_eq ▸ hp) hpq
  have hvalid : ValidTypeList inst.p₁ inst.p₂ P ts :=
    validTypeList_of_perm (le_pMaxR2_left _ _) (le_pMaxR2_right _ _)
      hraw_b hraw_nd hraw_comp hraw_cnt hperm hsorted
  refine ⟨?_, hyL, ts, hvalid, hT⟩
  simp only [Data.set_regs_self, Nat.sub_zero] at *
  have hKeq : pMaxR2 inst.p₁ inst.p₂ * (pMaxR2 inst.p₁ inst.p₂ + 1) = K := rfl
  rw [hKeq]
  nlinarith

end Papers.arxiv_2602_06514
