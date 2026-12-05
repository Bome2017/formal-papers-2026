module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao
   Xie, Hongce Zhang, "CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof
   Library for Hardware Verification", arXiv:2607.27259, https://arxiv.org/abs/2607.27259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.Radix
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable Hardware Proof-Library Arithmetic and Fold Lemmas

This module formalizes the module-independent hardware proof-library lemmas distilled from the
Carry-Skip Adder case study in `arXiv:2607.27259` (`Section: Phase III`, `main.tex:522-530`, and
`Section: Case Study: Proving Carry-Skip Adder`, `main.tex:555-587`), building directly on
`Mathlib.Data.Nat.Digits.Defs` and `CslibFrontier.Foundations.Data.Nat.Radix`.

## Main definitions

- `Papers.arxiv_2607_27259.widenedSum`: `(w + 1)`-bit widened addition of two `w`-bit
  bit-vectors and a carry-in bit.
- `Papers.arxiv_2607_27259.BlockFoldAcc`, `blockFoldStep`, `carryRec`, `blockSumRec`:
  accumulator record and recurrences for low-to-high block processing with `List.foldl`.
- `Papers.arxiv_2607_27259.reverseHornerNat`, `packBlocksFold`: reverse-Horner radix
  evaluation and bit-vector packing fold.

## Main results

- `Papers.arxiv_2607_27259.toNat_add_eq_pow_sub_one_iff_xor_allOnes` and
  `Papers.arxiv_2607_27259.carry_skip_quotient_eq_cin`: carry-skip propagate arithmetic
  (`main.tex:561-562, 580-583`).
- `Papers.arxiv_2607_27259.foldl_range_readback`: fold read-back recovering the carry sequence
  `C_0, ..., C_n` and every block sum `s_k` (`main.tex:564-566, 583-584`).
- `Papers.arxiv_2607_27259.radix_closure_arith`, `radix_closure_mod_div`, and
  `radix_two_pow_closure`: module-independent radix-`D` and radix-`2^b` closure theorems
  (`main.tex:523, 566-569, 584-586`).
- `Papers.arxiv_2607_27259.reverseHornerNat_eq_ofDigits` and `packBlocksFold_toNat`:
  reverse-Horner packing lemmas (`main.tex:573-575`).
-/

public section

namespace Papers.arxiv_2607_27259

universe u v

/-! ### Widened Bit-Vector Addition and Carry-Skip Propagate Arithmetic -/

section BitVecArithmetic

/-- Widened `(w + 1)`-bit sum of two `w`-bit operands `a`, `b` and incoming carry `cin`
(`main.tex:537, 568-569`). -/
def widenedSum {w : ℕ} (a b : BitVec w) (cin : Bool) : BitVec (w + 1) :=
  a.setWidth (w + 1) + b.setWidth (w + 1) + (BitVec.ofBool cin).setWidth (w + 1)

/-- The widened `(w + 1)`-bit sum never overflows and equals `a.toNat + b.toNat + cin.toNat`
(`main.tex:568-569`). -/
theorem widenedSum_toNat {w : ℕ} (a b : BitVec w) (cin : Bool) :
    (widenedSum a b cin).toNat = a.toNat + b.toNat + cin.toNat := by
  have ha : a.toNat < 2 ^ w := a.isLt
  have hb : b.toNat < 2 ^ w := b.isLt
  have hc : cin.toNat ≤ 1 := by cases cin <;> decide
  have hPow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by
    rw [Nat.pow_succ]
    omega
  have hOne : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hModA : a.toNat % 2 ^ (w + 1) = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hModB : b.toNat % 2 ^ (w + 1) = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hModC : cin.toNat % 2 ^ (w + 1) = cin.toNat := Nat.mod_eq_of_lt (by omega)
  have hABLt : a.toNat + b.toNat < 2 ^ (w + 1) := by omega
  have hSumLt : a.toNat + b.toNat + cin.toNat < 2 ^ (w + 1) := by omega
  simp only [widenedSum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool,
    hModA, hModB, hModC, Nat.mod_eq_of_lt hABLt, Nat.mod_eq_of_lt hSumLt]

/-- The low `w` bits of `widenedSum a b cin` represent `(a.toNat + b.toNat + cin.toNat) % 2 ^ w`
(`main.tex:549-550, 559`). -/
theorem widenedSum_setWidth_toNat {w : ℕ} (a b : BitVec w) (cin : Bool) :
    ((widenedSum a b cin).setWidth w).toNat = (a.toNat + b.toNat + cin.toNat) % 2 ^ w := by
  rw [BitVec.toNat_setWidth, widenedSum_toNat]

/-- Bit `w` of `widenedSum a b cin` equals the carry quotient
`(a.toNat + b.toNat + cin.toNat) / 2 ^ w` (`main.tex:549-550, 560`). -/
theorem widenedSum_getLsbD_top_toNat {w : ℕ} (a b : BitVec w) (cin : Bool) :
    ((widenedSum a b cin).getLsbD w).toNat = (a.toNat + b.toNat + cin.toNat) / 2 ^ w := by
  have ha : a.toNat < 2 ^ w := a.isLt
  have hb : b.toNat < 2 ^ w := b.isLt
  have hc : cin.toNat ≤ 1 := by cases cin <;> decide
  have hPos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hDivLt : (a.toNat + b.toNat + cin.toNat) / 2 ^ w < 2 :=
    (Nat.div_lt_iff_lt_mul hPos).mpr (by omega)
  have hTest : (widenedSum a b cin).getLsbD w = (a.toNat + b.toNat + cin.toNat).testBit w := by
    rw [BitVec.getLsbD, widenedSum_toNat]
  rw [hTest, Nat.testBit, Nat.shiftRight_eq_div_pow]
  generalize hq : (a.toNat + b.toNat + cin.toNat) / 2 ^ w = q at hDivLt ⊢
  have hCases : q = 0 ∨ q = 1 := by omega
  rcases hCases with rfl | rfl <;> rfl

/-- Bitwise XOR equals `allOnes` iff every bit position `i < b` satisfies `x[i] ^^ y[i] = true`
(`main.tex:537, 580-581`). -/
theorem xor_eq_allOnes_iff_forall_bit {b : ℕ} (x y : BitVec b) :
    x ^^^ y = BitVec.allOnes b ↔ ∀ i : Fin b, (x[i.val] ^^ y[i.val]) = true := by
  constructor
  · intro h i
    have hi := congrArg (fun v : BitVec b ↦ v[i.val]) h
    simpa only [BitVec.getElem_xor, BitVec.getElem_allOnes] using hi
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [BitVec.getElem_xor, BitVec.getElem_allOnes] using h ⟨i, hi⟩

/-- Bitwise XOR equals `allOnes` iff `y` is the bitwise complement of `x`. -/
theorem xor_eq_allOnes_iff_eq_not {b : ℕ} (x y : BitVec b) :
    x ^^^ y = BitVec.allOnes b ↔ y = ~~~x := by
  rw [xor_eq_allOnes_iff_forall_bit]
  constructor
  · intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hbit := h ⟨i, hi⟩
    rw [BitVec.getElem_not]
    cases hx : x[i] <;> cases hy : y[i] <;> simp_all
  · rintro rfl i
    rw [BitVec.getElem_not]
    cases hx : x[i.val] <;> rfl

/-- Two `b`-bit operands sum to `2 ^ b - 1` iff their bitwise XOR is all ones
(`main.tex:561-562, 580-582`). -/
theorem toNat_add_eq_pow_sub_one_iff_xor_allOnes {b : ℕ} (x y : BitVec b) :
    x.toNat + y.toNat = 2 ^ b - 1 ↔ x ^^^ y = BitVec.allOnes b := by
  rw [xor_eq_allOnes_iff_eq_not]
  have hx : x.toNat < 2 ^ b := x.isLt
  have hNot : (~~~x).toNat = 2 ^ b - 1 - x.toNat := BitVec.toNat_not
  constructor
  · intro hSum
    apply BitVec.eq_of_toNat_eq
    omega
  · rintro rfl
    omega

/-- Propagate-sum lemma (`main.tex:561-562, 580-582`): when `x ^^^ y = BitVec.allOnes b`,
`x.toNat + y.toNat = 2 ^ b - 1`. -/
theorem toNat_add_eq_pow_sub_one_of_xor_allOnes {b : ℕ} {x y : BitVec b}
    (hProp : x ^^^ y = BitVec.allOnes b) :
    x.toNat + y.toNat = 2 ^ b - 1 :=
  (toNat_add_eq_pow_sub_one_iff_xor_allOnes x y).mpr hProp

/-- Carry-skip quotient lemma (`main.tex:561-562, 582-583`): under the all-ones propagate
condition, the outgoing carry quotient `(x.toNat + y.toNat + c.toNat) / 2 ^ b` equals `c.toNat`. -/
theorem carry_skip_quotient_eq_cin {b : ℕ} {x y : BitVec b} (c : Bool)
    (hProp : x ^^^ y = BitVec.allOnes b) :
    (x.toNat + y.toNat + c.toNat) / 2 ^ b = c.toNat := by
  have hSum : x.toNat + y.toNat = 2 ^ b - 1 := toNat_add_eq_pow_sub_one_of_xor_allOnes hProp
  have hPos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [hSum]
  cases c with
  | false =>
    simp only [Bool.toNat_false, add_zero]
    exact Nat.div_eq_of_lt (by omega)
  | true =>
    simp only [Bool.toNat_true]
    have hEq : 2 ^ b - 1 + 1 = 2 ^ b := by omega
    rw [hEq, Nat.div_self (by omega)]

/-- Under the all-ones propagate condition, the widened carry bit equals the incoming carry `c`. -/
theorem widenedSum_getLsbD_top_of_xor_allOnes {b : ℕ} {x y : BitVec b} (c : Bool)
    (hProp : x ^^^ y = BitVec.allOnes b) :
    (widenedSum x y c).getLsbD b = c := by
  have hNat : ((widenedSum x y c).getLsbD b).toNat = c.toNat := by
    rw [widenedSum_getLsbD_top_toNat, carry_skip_quotient_eq_cin c hProp]
  cases hOut : (widenedSum x y c).getLsbD b <;> cases c <;> simp_all

/-- Extracting the `k`-th `b`-bit block of `x : BitVec w` matches `Cslib.Radix.digit (2 ^ b)`. -/
theorem extractLsb'_block_toNat {w : ℕ} (x : BitVec w) (b k : ℕ) :
    (x.extractLsb' (k * b) b).toNat = Cslib.Radix.digit (2 ^ b) x.toNat k := by
  rw [BitVec.extractLsb'_toNat, Cslib.Radix.digit_eq_div_pow_mod, Nat.shiftRight_eq_div_pow,
    ← Nat.pow_mul, Nat.mul_comm b k]

end BitVecArithmetic

/-! ### Reusable Fold Read-Back Lemma -/

section FoldReadback

/-- Accumulator threaded through a low-to-high `List.foldl` over block indices `0, ..., n - 1`
(`main.tex:550-552, 564-566, 583-584`). Stores the running carry, the full carry trace
`C_0, ..., C_k`, and the block outputs `s_0, ..., s_{k-1}`. -/
@[ext]
structure BlockFoldAcc (α : Type u) (β : Type v) where
  /-- Current carry after processing the completed prefix of blocks. -/
  carry : α
  /-- Recorded carry sequence `C_0, ..., C_k`. -/
  carries : List α
  /-- Recorded block outputs `s_0, ..., s_{k-1}`. -/
  sumBlocks : List β

/-- Initial fold accumulator holding incoming carry `c₀` before block `0`. -/
def BlockFoldAcc.init {α : Type u} {β : Type v} (c₀ : α) : BlockFoldAcc α β where
  carry := c₀
  carries := [c₀]
  sumBlocks := []

/-- One `List.foldl` step applying `blockOp` at block index `k` to the current carry. -/
def blockFoldStep {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α)
    (acc : BlockFoldAcc α β) (k : ℕ) : BlockFoldAcc α β :=
  let res := blockOp acc.carry k
  { carry := res.2
    carries := acc.carries ++ [res.2]
    sumBlocks := acc.sumBlocks ++ [res.1] }

/-- Canonical carry recurrence `C_0 = c₀`, `C_{k+1} = (blockOp C_k k).2` (`main.tex:556-560`). -/
def carryRec {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α) (c₀ : α) : ℕ → α
  | 0 => c₀
  | k + 1 => (blockOp (carryRec blockOp c₀ k) k).2

/-- Block output sequence `s_k = (blockOp C_k k).1` determined by `carryRec`. -/
def blockSumRec {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α) (c₀ : α) (k : ℕ) : β :=
  (blockOp (carryRec blockOp c₀ k) k).1

/-- Base case of `carryRec`. -/
@[simp]
theorem carryRec_zero {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α) (c₀ : α) :
    carryRec blockOp c₀ 0 = c₀ := by
  rfl

/-- Recursive step of `carryRec`. -/
@[simp]
theorem carryRec_succ {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α) (c₀ : α) (k : ℕ) :
    carryRec blockOp c₀ (k + 1) = (blockOp (carryRec blockOp c₀ k) k).2 := by
  rfl

/-- Characterization of `blockSumRec` at index `k`. -/
theorem blockSumRec_eq {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α) (c₀ : α) (k : ℕ) :
    blockSumRec blockOp c₀ k = (blockOp (carryRec blockOp c₀ k) k).1 := by
  rfl

/-- Reusable fold read-back lemma (`main.tex:564-566, 583-584`): folding `blockFoldStep blockOp`
over `List.range n` starting from `BlockFoldAcc.init c₀` produces final carry `C_n`, full carry
history `[C_0, ..., C_n]`, and block sum list `[s_0, ..., s_{n-1}]`. -/
theorem foldl_range_readback {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α)
    (c₀ : α) (n : ℕ) :
    (List.range n).foldl (blockFoldStep blockOp) (BlockFoldAcc.init c₀) =
      { carry := carryRec blockOp c₀ n
        carries := List.ofFn (fun k : Fin (n + 1) ↦ carryRec blockOp c₀ k.val)
        sumBlocks := List.ofFn (fun k : Fin n ↦ blockSumRec blockOp c₀ k.val) } := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, blockFoldStep]
    refine BlockFoldAcc.ext ?_ ?_ ?_
    · exact (carryRec_succ blockOp c₀ n).symm
    · have hC :
          List.ofFn (fun k : Fin (n + 1 + 1) ↦ carryRec blockOp c₀ k.val) =
            List.ofFn (fun k : Fin (n + 1) ↦ carryRec blockOp c₀ k.val) ++
              [carryRec blockOp c₀ (n + 1)] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hC, carryRec_succ]
    · have hS :
          List.ofFn (fun k : Fin (n + 1) ↦ blockSumRec blockOp c₀ k.val) =
            List.ofFn (fun k : Fin n ↦ blockSumRec blockOp c₀ k.val) ++
              [blockSumRec blockOp c₀ n] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hS, blockSumRec_eq]

/-- Final carry read-back from `List.foldl` over `List.range n`. -/
theorem foldl_range_carry {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α)
    (c₀ : α) (n : ℕ) :
    ((List.range n).foldl (blockFoldStep blockOp) (BlockFoldAcc.init c₀)).carry =
      carryRec blockOp c₀ n := by
  rw [foldl_range_readback]

/-- Pointwise read-back of every recorded carry `C_k` (`k ≤ n`) from the fold accumulator. -/
theorem foldl_range_carries_getElem {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α)
    (c₀ : α) (n k : ℕ) (hk : k < n + 1) :
    ((List.range n).foldl (blockFoldStep blockOp) (BlockFoldAcc.init c₀)).carries[k]'(by
      rw [foldl_range_readback, List.length_ofFn]; exact hk) =
      carryRec blockOp c₀ k := by
  simp only [foldl_range_readback, List.getElem_ofFn]

/-- Pointwise read-back of every recorded block sum `s_k` (`k < n`) from the fold accumulator. -/
theorem foldl_range_sumBlocks_getElem {α : Type u} {β : Type v} (blockOp : α → ℕ → β × α)
    (c₀ : α) (n k : ℕ) (hk : k < n) :
    ((List.range n).foldl (blockFoldStep blockOp) (BlockFoldAcc.init c₀)).sumBlocks[k]'(by
      rw [foldl_range_readback, List.length_ofFn]; exact hk) =
      blockSumRec blockOp c₀ k := by
  simp only [foldl_range_readback, List.getElem_ofFn]

end FoldReadback

/-! ### Module-Independent Radix Closure Theorem -/

section RadixClosure

private theorem mod_pow_succ_eq {D : ℕ} (hD : 0 < D) (x n : ℕ) :
    x % D ^ (n + 1) = x % D ^ n + Cslib.Radix.digit D x n * D ^ n := by
  rw [Cslib.Radix.digit_eq_div_pow_mod, Nat.pow_succ]
  have hPowPos : 0 < D ^ n := Nat.pow_pos hD
  have hDivMod := (Nat.mod_add_div x (D ^ n)).symm
  have hQDivMod := (Nat.mod_add_div (x / D ^ n) D).symm
  have hDecomp :
      x = (x % D ^ n + x / D ^ n % D * D ^ n) + (D ^ n * D) * (x / D ^ n / D) := by
    calc
      x = x % D ^ n + D ^ n * (x / D ^ n) := hDivMod
      _ = x % D ^ n + D ^ n * (x / D ^ n % D + D * (x / D ^ n / D)) := by rw [← hQDivMod]
      _ = (x % D ^ n + x / D ^ n % D * D ^ n) + (D ^ n * D) * (x / D ^ n / D) := by ring
  have hRemLt : x % D ^ n + x / D ^ n % D * D ^ n < D ^ n * D := by
    have h1 : x % D ^ n < D ^ n := Nat.mod_lt x hPowPos
    have h2 : x / D ^ n % D + 1 ≤ D := Nat.mod_lt _ hD
    have h3 : (x / D ^ n % D + 1) * D ^ n ≤ D * D ^ n := Nat.mul_le_mul_right (D ^ n) h2
    nlinarith
  conv_lhs => rw [hDecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hRemLt]

/-- Module-independent radix-`D` arithmetic closure theorem (`main.tex:523, 566-569, 584-586`):
for `0 < D`, block-local modular sum and carry recurrences compose into the full-width arithmetic
identity `ofDigits D s + C_n * D^n = A % D^n + B % D^n + cin`. -/
theorem radix_closure_arith {D n A B cin : ℕ} (hD : 0 < D) {s C : ℕ → ℕ}
    (hC0 : C 0 = cin)
    (hSum : ∀ k < n, s k = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) % D)
    (hCarry : ∀ k < n,
      C (k + 1) = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) / D) :
    Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) + C n * D ^ n =
      A % D ^ n + B % D ^ n + cin := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Nat.ofDigits_nil, zero_add, pow_zero, mul_one, Nat.mod_one, hC0]
  | succ n ih =>
    have hIH := ih
      (fun k hk ↦ hSum k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hCarry k (Nat.lt_succ_of_lt hk))
    have hOfDigits :
        Nat.ofDigits D (List.ofFn (fun k : Fin (n + 1) ↦ s k.val)) =
          Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) + s n * D ^ n := by
      rw [List.ofFn_succ', List.concat_eq_append, Nat.ofDigits_append, Nat.ofDigits_singleton,
        List.length_ofFn]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
    have hBlock :
        s n + C (n + 1) * D = Cslib.Radix.digit D A n + Cslib.Radix.digit D B n + C n := by
      rw [hSum n (Nat.lt_succ_self n), hCarry n (Nat.lt_succ_self n), mul_comm]
      exact Nat.mod_add_div _ D
    rw [hOfDigits, mod_pow_succ_eq hD A n, mod_pow_succ_eq hD B n]
    calc
      Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) + s n * D ^ n + C (n + 1) * D ^ (n + 1)
          = Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) +
              (s n + C (n + 1) * D) * D ^ n := by
            rw [Nat.pow_succ]
            ring
      _ = Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) +
              (Cslib.Radix.digit D A n + Cslib.Radix.digit D B n + C n) * D ^ n := by
            rw [hBlock]
      _ = (Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) + C n * D ^ n) +
              Cslib.Radix.digit D A n * D ^ n + Cslib.Radix.digit D B n * D ^ n := by
            ring
      _ = A % D ^ n + Cslib.Radix.digit D A n * D ^ n +
              (B % D ^ n + Cslib.Radix.digit D B n * D ^ n) + cin := by
            rw [hIH]
            ring

/-- Weighted-sum form of `radix_closure_arith`, via `Nat.ofDigits_ofFn_eq_sum` from
`CslibFrontier.Foundations.Data.Nat.Radix`. -/
theorem radix_closure_sum {D n A B cin : ℕ} (hD : 0 < D) {s C : ℕ → ℕ}
    (hC0 : C 0 = cin)
    (hSum : ∀ k < n, s k = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) % D)
    (hCarry : ∀ k < n,
      C (k + 1) = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) / D) :
    (∑ k : Fin n, s k.val * D ^ k.val) + C n * D ^ n = A % D ^ n + B % D ^ n + cin := by
  rw [← Nat.ofDigits_ofFn_eq_sum]
  exact radix_closure_arith hD hC0 hSum hCarry

/-- Module-independent radix-`D` quotient and remainder closure (`main.tex:523, 566-569`):
for `A, B < D ^ n` and `0 < D`, the packed low digits equal `(A + B + cin) % D ^ n` and the
final carry `C n` equals `(A + B + cin) / D ^ n`. -/
theorem radix_closure_mod_div {D n A B cin : ℕ} (hD : 0 < D)
    (hA : A < D ^ n) (hB : B < D ^ n) {s C : ℕ → ℕ}
    (hC0 : C 0 = cin)
    (hSum : ∀ k < n, s k = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) % D)
    (hCarry : ∀ k < n,
      C (k + 1) = (Cslib.Radix.digit D A k + Cslib.Radix.digit D B k + C k) / D) :
    Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) = (A + B + cin) % D ^ n ∧
      C n = (A + B + cin) / D ^ n := by
  have hArith :
      Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) + C n * D ^ n = A + B + cin := by
    have h := radix_closure_arith hD hC0 hSum hCarry
    rwa [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h
  have hDigitsLt : ∀ a ∈ List.ofFn (fun k : Fin n ↦ s k.val), a < D := by
    intro a ha
    rw [List.mem_ofFn] at ha
    rcases ha with ⟨k, rfl⟩
    rw [hSum k.val k.isLt]
    exact Nat.mod_lt _ hD
  have hPackLt : Nat.ofDigits D (List.ofFn (fun k : Fin n ↦ s k.val)) < D ^ n := by
    simpa only [List.length_ofFn] using Nat.ofDigits_lt_base_pow_length_of_pos hD _ hDigitsLt
  have hPowPos : 0 < D ^ n := Nat.pow_pos hD
  constructor
  · rw [← hArith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hPackLt]
  · rw [← hArith, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hPackLt, zero_add]

/-- Radix-`2 ^ b` bit-vector closure theorem (`main.tex:566-569, 584-586`): lifts `b`-bit block
sum and carry recurrences across `n` blocks (`n * b = w`) to the full `w`-bit modular sum and
final carry of `A + B + cin`. -/
theorem radix_two_pow_closure {w n b : ℕ} (hMul : n * b = w)
    (A B : BitVec w) (cin : Bool) {s : ℕ → BitVec b} {C : ℕ → Bool}
    (hC0 : C 0 = cin)
    (hSum : ∀ k < n, (s k).toNat =
      ((A.extractLsb' (k * b) b).toNat + (B.extractLsb' (k * b) b).toNat + (C k).toNat) % 2 ^ b)
    (hCarry : ∀ k < n, (C (k + 1)).toNat =
      ((A.extractLsb' (k * b) b).toNat + (B.extractLsb' (k * b) b).toNat + (C k).toNat) / 2 ^ b) :
    Nat.ofDigits (2 ^ b) (List.ofFn (fun k : Fin n ↦ (s k.val).toNat)) =
        (A.toNat + B.toNat + cin.toNat) % 2 ^ w ∧
      (C n).toNat = (A.toNat + B.toNat + cin.toNat) / 2 ^ w := by
  have hPow : (2 ^ b) ^ n = 2 ^ w := by
    rw [← Nat.pow_mul, Nat.mul_comm, hMul]
  have hA : A.toNat < (2 ^ b) ^ n := by rw [hPow]; exact A.isLt
  have hB : B.toNat < (2 ^ b) ^ n := by rw [hPow]; exact B.isLt
  have hClos := radix_closure_mod_div (D := 2 ^ b) (n := n) (A := A.toNat) (B := B.toNat)
    (cin := cin.toNat) (s := fun k ↦ (s k).toNat) (C := fun k ↦ (C k).toNat)
    (Nat.two_pow_pos b) hA hB (congrArg Bool.toNat hC0)
    (fun k hk ↦ by
      simpa only [extractLsb'_block_toNat] using hSum k hk)
    (fun k hk ↦ by
      simpa only [extractLsb'_block_toNat] using hCarry k hk)
  simpa only [hPow] using hClos

end RadixClosure

/-! ### Reverse-Horner Packing Lemmas -/

section ReverseHorner

/-- Reverse-Horner natural-number evaluation of a little-endian digit list `[d_0, ..., d_{n-1}]`
by folding from high digit to low digit (`main.tex:573-575`). -/
def reverseHornerNat (D : ℕ) (digits : List ℕ) : ℕ :=
  digits.reverse.foldl (fun acc d ↦ acc * D + d) 0

/-- Reverse-Horner lemma on `ℕ`: folding `acc * D + d` over `digits.reverse` coincides with
`Nat.ofDigits D digits`. -/
theorem reverseHornerNat_eq_ofDigits (D : ℕ) (digits : List ℕ) :
    reverseHornerNat D digits = Nat.ofDigits D digits := by
  induction digits with
  | nil =>
    rfl
  | cons d ds ih =>
    rw [reverseHornerNat, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← reverseHornerNat, ih, Nat.ofDigits_cons]
    ring

/-- Hardware bit-vector packing fold (`main.tex:573-575`): assembles little-endian `b`-bit blocks
`[s_0, ..., s_{n-1}]` into a `w`-bit word by shifting left by `b` and bitwise-ORing each block
from high index down to low index. -/
def packBlocksFold (w b : ℕ) (blocks : List (BitVec b)) : BitVec w :=
  blocks.reverse.foldl (fun acc blk ↦ (acc <<< b) ||| blk.setWidth w) (0#w)

/-- Packing an empty block list yields `0#w`. -/
@[simp]
theorem packBlocksFold_nil (w b : ℕ) :
    packBlocksFold w b [] = 0#w := by
  rfl

/-- Cons unfolding of `packBlocksFold`: prepending low block `blk` shifts the packed tail left by
`b` bits and inserts `blk` in the low `b` bits. -/
theorem packBlocksFold_cons (w b : ℕ) (blk : BitVec b) (rest : List (BitVec b)) :
    packBlocksFold w b (blk :: rest) =
      ((packBlocksFold w b rest) <<< b) ||| blk.setWidth w := by
  simp only [packBlocksFold, List.reverse_cons, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

private theorem shiftLeft_or_add_of_lt {w b : ℕ} (acc : BitVec w) (blk : BitVec b)
    (hb : b ≤ w) (hAcc : acc.toNat * 2 ^ b < 2 ^ w) :
    (((acc <<< b) ||| blk.setWidth w).toNat) = blk.toNat + 2 ^ b * acc.toNat := by
  have hShiftToNat : (acc <<< b).toNat = acc.toNat * 2 ^ b := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hAcc]
  have hBlkLt : blk.toNat < 2 ^ b := blk.isLt
  have hPowLe : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hb
  have hZextToNat : (blk.setWidth w).toNat = blk.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_of_lt_of_le hBlkLt hPowLe)]
  have hDisjoint : (acc <<< b) &&& blk.setWidth w = 0#w := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_zero]
    by_cases hib : i < b
    · simp only [hib, decide_true, Bool.not_true, Bool.false_and]
    · have hFalse : blk.getLsbD i = false := BitVec.getLsbD_of_ge blk i (Nat.le_of_not_lt hib)
      rw [hFalse, Bool.and_false]
  have hAddEqOr : (acc <<< b) + blk.setWidth w = (acc <<< b) ||| blk.setWidth w :=
    BitVec.add_eq_or_of_and_eq_zero (x := acc <<< b) (y := blk.setWidth w) hDisjoint
  have hSumLt : acc.toNat * 2 ^ b + blk.toNat < 2 ^ w := by
    have hMulDiv : 2 ^ b ∣ 2 ^ w := Nat.pow_dvd_pow 2 hb
    rcases hMulDiv with ⟨q, hq⟩
    have hPos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hAccLtQ : acc.toNat < q := by nlinarith
    have hStep : (acc.toNat + 1) * 2 ^ b ≤ q * 2 ^ b :=
      Nat.mul_le_mul_right (2 ^ b) hAccLtQ
    nlinarith
  rw [← hAddEqOr, BitVec.toNat_add, hShiftToNat, hZextToNat, Nat.mod_eq_of_lt hSumLt]
  ring

/-- Reverse-Horner bit-vector packing lemma (`main.tex:573-575`): whenever `blocks.length * b ≤ w`,
packing `blocks` with `packBlocksFold w b` produces the bit-vector whose natural value is
`Nat.ofDigits (2 ^ b) (blocks.map BitVec.toNat)`. -/
theorem packBlocksFold_toNat {w b : ℕ} (blocks : List (BitVec b))
    (hLen : blocks.length * b ≤ w) :
    (packBlocksFold w b blocks).toNat = Nat.ofDigits (2 ^ b) (blocks.map BitVec.toNat) := by
  induction blocks with
  | nil =>
    simp only [packBlocksFold_nil, BitVec.toNat_ofNat, Nat.zero_mod, List.map_nil,
      Nat.ofDigits_nil]
  | cons blk rest ih =>
    simp only [List.length_cons] at hLen
    have hb : b ≤ w := by
      have h1 : 1 * b ≤ (rest.length + 1) * b := Nat.mul_le_mul_right b (Nat.succ_pos _)
      omega
    have hRestLen : rest.length * b ≤ w := by
      have h1 : rest.length * b ≤ (rest.length + 1) * b :=
        Nat.mul_le_mul_right b (Nat.le_succ _)
      omega
    have hIH := ih hRestLen
    have hRestBound : (packBlocksFold w b rest).toNat < (2 ^ b) ^ rest.length := by
      rw [hIH]
      have hLt : ∀ a ∈ rest.map BitVec.toNat, a < 2 ^ b := by
        intro a ha
        rw [List.mem_map] at ha
        rcases ha with ⟨x, _, rfl⟩
        exact x.isLt
      simpa only [List.length_map] using
        Nat.ofDigits_lt_base_pow_length_of_pos (Nat.two_pow_pos b) _ hLt
    have hAccMulLt : (packBlocksFold w b rest).toNat * 2 ^ b < 2 ^ w := by
      have h1 : (packBlocksFold w b rest).toNat * 2 ^ b < (2 ^ b) ^ rest.length * 2 ^ b :=
        Nat.mul_lt_mul_of_pos_right hRestBound (Nat.two_pow_pos b)
      have hPow : (2 ^ b) ^ rest.length * 2 ^ b = 2 ^ ((rest.length + 1) * b) := by
        rw [← Nat.pow_succ, ← Nat.pow_mul, Nat.mul_comm]
      have hLe : 2 ^ ((rest.length + 1) * b) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hLen
      omega
    rw [packBlocksFold_cons, shiftLeft_or_add_of_lt _ _ hb hAccMulLt, hIH, List.map_cons,
      Nat.ofDigits_cons]

/-- Specialization of `packBlocksFold_toNat` to a block list built via `List.ofFn`. -/
theorem packBlocksFold_ofFn_toNat {w n b : ℕ} (hLen : n * b ≤ w) (s : ℕ → BitVec b) :
    (packBlocksFold w b (List.ofFn (fun k : Fin n ↦ s k.val))).toNat =
      Nat.ofDigits (2 ^ b) (List.ofFn (fun k : Fin n ↦ (s k.val).toNat)) := by
  have hMap :
      (List.ofFn (fun k : Fin n ↦ s k.val)).map BitVec.toNat =
        List.ofFn (fun k : Fin n ↦ (s k.val).toNat) := by
    rw [List.map_ofFn]
    rfl
  rw [packBlocksFold_toNat _ (by rw [List.length_ofFn]; exact hLen), hMap]

end ReverseHorner

end Papers.arxiv_2607_27259
