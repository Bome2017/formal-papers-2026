module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Pair Benefit Functions and Han's XOR Seed Combinatorics

This module formalizes Section 3 of Hutton and Melrod (`arXiv:2608.08296`): Luby's general benefit
functions, bit-pair benefit functions, exact uniform expectation identities, and the bitwise
linearity underlying Han's (1995) linear-work XOR bit-pair solver.

## Main definitions

- `BenefitFn`, `uniformExpectation`, `IsGoodPoint`: general benefit problem over `{0, 1}^n`.
- `XorConstraint`, `xorEval`, `xorTwiceExp`: XOR bit-pair constraints with natural weights.
- `BitPairConstraint`, `bitPairEval`, `BitPairConstraint.toXor`: general bit-pair constraints
  reduced to XOR constraints by averaging `x` with `!x`.
- `natParity`, `hanAssign`: bitwise inner-product parity over `𝔽₂` and linear seed assignment.
- `xorDiff`, `xorBucket`, `hanBucketGain`: MSB-bucketed decomposition for Han's greedy bit-fixing.

## Main results

- `uniformExpectation_xorEval`: `2 * E[xorEval cs] = xorTwiceExp cs`.
- `xorEval_hanAssign_of_bucket_choices`: choosing each seed bit `r` to maximize `hanBucketGain` on
  bucket `r` guarantees `xorTwiceExp cs ≤ 2 * xorEval cs (hanAssign aFinal)` and hence
  `IsGoodPoint`.
- `isGoodPoint_bitPairEval_of_xor`: picking the better of `x` and `!x` yields a good point for any
  general bit-pair benefit function.
- `han_table_work_bound`: `2 ^ ((d + 1) / 2) * ((d + 1) / 2 + 1) ≤ 4 * n + 6`, justifying the
  `O(n)`-work, `O(log n)`-depth parity and MSB lookup tables.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### General benefit functions and uniform expectation -/

/-- A real-valued benefit function on `{0, 1}^n` (`main.tex` L244). -/
public abbrev BenefitFn (n : ℕ) := (Fin n → Bool) → ℝ

/-- The uniform expectation `E_α[B(α)]` over `α ∈ {0, 1}^n` (`main.tex` L244). -/
noncomputable def uniformExpectation {n : ℕ} (B : BenefitFn n) : ℝ :=
  (∑ x : Fin n → Bool, B x) / (2 : ℝ) ^ n

/-- A point `x ∈ {0, 1}^n` is good for `B` if `B(x) ≥ E_α[B(α)]` (`main.tex` L244). -/
def IsGoodPoint {n : ℕ} (B : BenefitFn n) (x : Fin n → Bool) : Prop :=
  uniformExpectation B ≤ B x

/-- Eliminator for `IsGoodPoint`: a good point achieves at least the uniform expectation. -/
theorem IsGoodPoint.le {n : ℕ} {B : BenefitFn n} {x : Fin n → Bool} (h : IsGoodPoint B x) :
    uniformExpectation B ≤ B x := h

/-- Characterization of `IsGoodPoint`. -/
theorem isGoodPoint_iff {n : ℕ} {B : BenefitFn n} {x : Fin n → Bool} :
    IsGoodPoint B x ↔ uniformExpectation B ≤ B x := Iff.rfl

theorem uniformExpectation_const {n : ℕ} (c : ℝ) :
    uniformExpectation (fun _ : Fin n → Bool ↦ c) = c := by
  unfold uniformExpectation
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [hne]

theorem uniformExpectation_add {n : ℕ} (B₁ B₂ : BenefitFn n) :
    uniformExpectation (fun x ↦ B₁ x + B₂ x) =
      uniformExpectation B₁ + uniformExpectation B₂ := by
  unfold uniformExpectation
  rw [Finset.sum_add_distrib, add_div]

theorem uniformExpectation_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BenefitFn n) :
    uniformExpectation (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, uniformExpectation (f i) := by
  unfold uniformExpectation
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  simp only [div_eq_mul_inv]

theorem isGoodPoint_add_const_iff {n : ℕ} (B : BenefitFn n) (c : ℝ) (x : Fin n → Bool) :
    IsGoodPoint (fun y ↦ B y + c) x ↔ IsGoodPoint B x := by
  unfold IsGoodPoint
  rw [uniformExpectation_add, uniformExpectation_const]
  constructor <;> intro h <;> linarith

theorem uniformExpectation_flip {n : ℕ} (B : BenefitFn n) :
    uniformExpectation (fun x ↦ B (fun i ↦ !x i)) = uniformExpectation B := by
  unfold uniformExpectation
  congr 1
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x i ↦ !x i
      invFun := fun x i ↦ !x i
      left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
      right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
  exact Equiv.sum_comp e B

/-! ### XOR bit-pair constraints and general bit-pair constraints -/

/-- A single XOR bit-pair constraint on variables `u, v ∈ Fin n` with weight `wEq` when
`x u = x v` and `wNe` when `x u ≠ x v`. -/
@[ext]
structure XorConstraint (n : ℕ) where
  /-- First variable index. -/
  u : Fin n
  /-- Second variable index. -/
  v : Fin n
  /-- Weight contributed when `x u = x v`. -/
  wEq : ℕ
  /-- Weight contributed when `x u ≠ x v`. -/
  wNe : ℕ
  deriving DecidableEq, Repr

/-- Value of an XOR constraint at assignment `x`. -/
def XorConstraint.eval {n : ℕ} (c : XorConstraint n) (x : Fin n → Bool) : ℕ :=
  if x c.u = x c.v then c.wEq else c.wNe

theorem XorConstraint.eval_eq {n : ℕ} (c : XorConstraint n) (x : Fin n → Bool) :
    c.eval x = if x c.u = x c.v then c.wEq else c.wNe := by rfl

/-- Twice the uniform expectation of an XOR constraint (exact natural number). -/
def XorConstraint.twiceExp {n : ℕ} (c : XorConstraint n) : ℕ :=
  if c.u = c.v then 2 * c.wEq else c.wEq + c.wNe

theorem XorConstraint.twiceExp_eq {n : ℕ} (c : XorConstraint n) :
    c.twiceExp = if c.u = c.v then 2 * c.wEq else c.wEq + c.wNe := by rfl

/-- Total value of a multiset (list) of XOR constraints at assignment `x`. -/
def xorEval {n : ℕ} (cs : List (XorConstraint n)) (x : Fin n → Bool) : ℕ :=
  (cs.map (fun c ↦ c.eval x)).sum

/-- Twice the uniform expectation of a list of XOR constraints. -/
def xorTwiceExp {n : ℕ} (cs : List (XorConstraint n)) : ℕ :=
  (cs.map XorConstraint.twiceExp).sum

theorem xorEval_nil {n : ℕ} (x : Fin n → Bool) :
    xorEval ([] : List (XorConstraint n)) x = 0 := by simp [xorEval]

theorem xorEval_cons {n : ℕ} (c : XorConstraint n) (cs : List (XorConstraint n))
    (x : Fin n → Bool) : xorEval (c :: cs) x = c.eval x + xorEval cs x := by simp [xorEval]

theorem xorEval_append {n : ℕ} (cs₁ cs₂ : List (XorConstraint n)) (x : Fin n → Bool) :
    xorEval (cs₁ ++ cs₂) x = xorEval cs₁ x + xorEval cs₂ x := by
  simp [xorEval]

theorem xorTwiceExp_nil {n : ℕ} : xorTwiceExp ([] : List (XorConstraint n)) = 0 := by
  simp [xorTwiceExp]

theorem xorTwiceExp_cons {n : ℕ} (c : XorConstraint n) (cs : List (XorConstraint n)) :
    xorTwiceExp (c :: cs) = c.twiceExp + xorTwiceExp cs := by simp [xorTwiceExp]

theorem xorEval_eq_sum_fin {n : ℕ} (cs : List (XorConstraint n)) (x : Fin n → Bool) :
    xorEval cs x = ∑ i : Fin cs.length, (cs[i]).eval x := by
  induction cs with
  | nil => simp [xorEval]
  | cons c rest ih =>
    rw [xorEval_cons]
    change c.eval x + xorEval rest x = ∑ i : Fin (rest.length + 1), (c :: rest)[i].eval x
    rw [Fin.sum_univ_succ, ih]
    rfl

theorem xorTwiceExp_eq_sum_fin {n : ℕ} (cs : List (XorConstraint n)) :
    xorTwiceExp cs = ∑ i : Fin cs.length, (cs[i]).twiceExp := by
  induction cs with
  | nil => simp [xorTwiceExp]
  | cons c rest ih =>
    rw [xorTwiceExp_cons]
    change c.twiceExp + xorTwiceExp rest = ∑ i : Fin (rest.length + 1), (c :: rest)[i].twiceExp
    rw [Fin.sum_univ_succ, ih]
    rfl

theorem uniformExpectation_xorConstraint {n : ℕ} (c : XorConstraint n) :
    2 * uniformExpectation (fun x ↦ (c.eval x : ℝ)) = (c.twiceExp : ℝ) := by
  by_cases huv : c.u = c.v
  · have hEval : (fun x : Fin n → Bool ↦ (c.eval x : ℝ)) = fun _ ↦ (c.wEq : ℝ) := by
      funext x; simp [XorConstraint.eval, huv]
    rw [hEval, uniformExpectation_const]
    simp [XorConstraint.twiceExp, huv]
  · let flipU : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x ↦ Function.update x c.u (!x c.u)
        invFun := fun x ↦ Function.update x c.u (!x c.u)
        left_inv := fun x ↦ by
          funext i; by_cases hi : i = c.u
          · subst hi; simp
          · simp [hi]
        right_inv := fun x ↦ by
          funext i; by_cases hi : i = c.u
          · subst hi; simp
          · simp [hi] }
    have hFlipSum : (∑ x : Fin n → Bool, (c.eval (flipU x) : ℝ)) =
        ∑ x : Fin n → Bool, (c.eval x : ℝ) :=
      Equiv.sum_comp flipU (fun x ↦ (c.eval x : ℝ))
    have hPair : ∀ x : Fin n → Bool,
        (c.eval x : ℝ) + (c.eval (flipU x) : ℝ) = (c.wEq : ℝ) + (c.wNe : ℝ) := fun x ↦ by
      simp only [XorConstraint.eval, flipU, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne (Ne.symm huv)]
      cases hxu : x c.u <;> cases hxv : x c.v <;> simp [add_comm]
    have hDouble : 2 * ∑ x : Fin n → Bool, (c.eval x : ℝ) =
        ∑ _x : Fin n → Bool, ((c.wEq : ℝ) + (c.wNe : ℝ)) := by
      calc 2 * ∑ x : Fin n → Bool, (c.eval x : ℝ)
          = (∑ x : Fin n → Bool, (c.eval x : ℝ)) + ∑ x : Fin n → Bool, (c.eval (flipU x) : ℝ) := by
            rw [hFlipSum, two_mul]
        _ = ∑ x : Fin n → Bool, ((c.eval x : ℝ) + (c.eval (flipU x) : ℝ)) := by
            rw [← Finset.sum_add_distrib]
        _ = ∑ _x : Fin n → Bool, ((c.wEq : ℝ) + (c.wNe : ℝ)) :=
            Finset.sum_congr rfl fun x _ ↦ hPair x
    unfold uniformExpectation
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_div_assoc', hDouble]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      XorConstraint.twiceExp, huv, ite_false, Nat.cast_add]
    field_simp [h2n]

theorem uniformExpectation_xorEval {n : ℕ} (cs : List (XorConstraint n)) :
    2 * uniformExpectation (fun x ↦ (xorEval cs x : ℝ)) = (xorTwiceExp cs : ℝ) := by
  induction cs with
  | nil =>
    have h0 : (fun x : Fin n → Bool ↦ (xorEval ([] : List (XorConstraint n)) x : ℝ)) =
        fun _ ↦ 0 := by funext _; simp [xorEval]
    rw [h0, uniformExpectation_const]; simp [xorTwiceExp]
  | cons c rest ih =>
    have hEq : (fun x : Fin n → Bool ↦ (xorEval (c :: rest) x : ℝ)) =
        fun x ↦ (c.eval x : ℝ) + (xorEval rest x : ℝ) := by
      funext x; simp [xorEval_cons]
    rw [hEq, uniformExpectation_add, mul_add, uniformExpectation_xorConstraint, ih,
      xorTwiceExp_cons, Nat.cast_add]

theorem isGoodPoint_xorEval_iff {n : ℕ} (cs : List (XorConstraint n)) (x : Fin n → Bool) :
    IsGoodPoint (fun y ↦ (xorEval cs y : ℝ)) x ↔ xorTwiceExp cs ≤ 2 * xorEval cs x := by
  unfold IsGoodPoint
  have hExp := uniformExpectation_xorEval cs
  constructor
  · intro h
    have hR : (xorTwiceExp cs : ℝ) ≤ (2 * xorEval cs x : ℕ) := by
      push_cast; linarith
    exact Nat.cast_le.mp hR
  · intro h
    have hR : (xorTwiceExp cs : ℝ) ≤ 2 * (xorEval cs x : ℝ) := by
      exact_mod_cast h
    linarith

/-- A general bit-pair constraint on variables `u, v ∈ Fin n` with four natural-number weights
`w00, w01, w10, w11` (`main.tex` L247–251). A unary term `Ψ_u(x_u)` is represented with `u = v`. -/
@[ext]
structure BitPairConstraint (n : ℕ) where
  /-- First variable index. -/
  u : Fin n
  /-- Second variable index. -/
  v : Fin n
  /-- Weight when `(x u, x v) = (false, false)`. -/
  w00 : ℕ
  /-- Weight when `(x u, x v) = (false, true)`. -/
  w01 : ℕ
  /-- Weight when `(x u, x v) = (true, false)`. -/
  w10 : ℕ
  /-- Weight when `(x u, x v) = (true, true)`. -/
  w11 : ℕ
  deriving DecidableEq, Repr

/-- Value of a general bit-pair constraint at assignment `x`. -/
def BitPairConstraint.eval {n : ℕ} (c : BitPairConstraint n) (x : Fin n → Bool) : ℕ :=
  match x c.u, x c.v with
  | false, false => c.w00
  | false, true => c.w01
  | true, false => c.w10
  | true, true => c.w11

theorem BitPairConstraint.eval_cases {n : ℕ} (c : BitPairConstraint n) (x : Fin n → Bool) :
    c.eval x = match x c.u, x c.v with
      | false, false => c.w00
      | false, true => c.w01
      | true, false => c.w10
      | true, true => c.w11 := by rfl

/-- Symmetrize a general bit-pair constraint into an XOR constraint by summing `x` and `!x`. -/
def BitPairConstraint.toXor {n : ℕ} (c : BitPairConstraint n) : XorConstraint n :=
  { u := c.u, v := c.v, wEq := c.w00 + c.w11, wNe := c.w01 + c.w10 }

theorem BitPairConstraint.toXor_u {n : ℕ} (c : BitPairConstraint n) : c.toXor.u = c.u := by rfl
theorem BitPairConstraint.toXor_v {n : ℕ} (c : BitPairConstraint n) : c.toXor.v = c.v := by rfl
theorem BitPairConstraint.toXor_wEq {n : ℕ} (c : BitPairConstraint n) :
    c.toXor.wEq = c.w00 + c.w11 := by rfl
theorem BitPairConstraint.toXor_wNe {n : ℕ} (c : BitPairConstraint n) :
    c.toXor.wNe = c.w01 + c.w10 := by rfl

/-- Total value of a list of general bit-pair constraints at assignment `x`. -/
def bitPairEval {n : ℕ} (cs : List (BitPairConstraint n)) (x : Fin n → Bool) : ℕ :=
  (cs.map (fun c ↦ c.eval x)).sum

theorem bitPairEval_nil {n : ℕ} (x : Fin n → Bool) :
    bitPairEval ([] : List (BitPairConstraint n)) x = 0 := by rfl

theorem bitPairEval_cons {n : ℕ} (c : BitPairConstraint n) (cs : List (BitPairConstraint n))
    (x : Fin n → Bool) :
    bitPairEval (c :: cs) x = c.eval x + bitPairEval cs x := by rfl

theorem BitPairConstraint.eval_add_flip {n : ℕ} (c : BitPairConstraint n) (x : Fin n → Bool) :
    c.eval x + c.eval (fun i ↦ !x i) = c.toXor.eval x := by
  unfold BitPairConstraint.eval BitPairConstraint.toXor XorConstraint.eval
  dsimp only
  rcases Bool.eq_false_or_eq_true (x c.u) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (x c.v) with h2 | h2 <;>
    simp [h1, h2, add_comm]

theorem bitPairEval_add_flip {n : ℕ} (cs : List (BitPairConstraint n)) (x : Fin n → Bool) :
    bitPairEval cs x + bitPairEval cs (fun i ↦ !x i) =
      xorEval (cs.map BitPairConstraint.toXor) x := by
  induction cs with
  | nil => simp [bitPairEval, xorEval]
  | cons c rest ih =>
    simp only [bitPairEval, xorEval, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := c.eval_add_flip x
    omega

theorem uniformExpectation_bitPairEval {n : ℕ} (cs : List (BitPairConstraint n)) :
    2 * uniformExpectation (fun x ↦ (bitPairEval cs x : ℝ)) =
      uniformExpectation (fun x ↦ (xorEval (cs.map BitPairConstraint.toXor) x : ℝ)) := by
  have hSum : (fun x : Fin n → Bool ↦ (xorEval (cs.map BitPairConstraint.toXor) x : ℝ)) =
      fun x ↦ (bitPairEval cs x : ℝ) + (bitPairEval cs (fun i ↦ !x i) : ℝ) := by
    funext x; rw [← bitPairEval_add_flip cs x]; push_cast; rfl
  have hFlip := uniformExpectation_flip (fun x : Fin n → Bool ↦ (bitPairEval cs x : ℝ))
  rw [hSum, uniformExpectation_add, hFlip, two_mul]

/-- Any good point `x` for the symmetrized XOR instance yields a good point among `{x, !x}` for
the original general bit-pair benefit function. -/
theorem isGoodPoint_bitPairEval_of_xor {n : ℕ} (cs : List (BitPairConstraint n))
    (x : Fin n → Bool)
    (hx : IsGoodPoint (fun y ↦ (xorEval (cs.map BitPairConstraint.toXor) y : ℝ)) x) :
    IsGoodPoint (fun y ↦ (bitPairEval cs y : ℝ))
      (if bitPairEval cs x < bitPairEval cs (fun i ↦ !x i) then fun i ↦ !x i else x) := by
  unfold IsGoodPoint at hx ⊢
  have hE := uniformExpectation_bitPairEval cs
  have hAdd : (bitPairEval cs x : ℝ) + (bitPairEval cs (fun i ↦ !x i) : ℝ) =
      (xorEval (cs.map BitPairConstraint.toXor) x : ℝ) := by
    exact_mod_cast bitPairEval_add_flip cs x
  split_ifs with hlt
  · have hltR : (bitPairEval cs x : ℝ) < (bitPairEval cs (fun i ↦ !x i) : ℝ) := by
      exact_mod_cast hlt
    linarith
  · have hleR : (bitPairEval cs (fun i ↦ !x i) : ℝ) ≤ (bitPairEval cs x : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt hlt
    linarith

/-! ### Bitwise parity, `Nat.log 2` lookup identities, and Han's seed algebra -/

/-- Bitwise parity (popcount mod 2) of a natural number `z`. -/
def natParity (z : ℕ) : Bool :=
  if h : z = 0 then false
  else xor (decide (z % 2 = 1)) (natParity (z / 2))
termination_by z
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

@[simp]
theorem natParity_zero : natParity 0 = false := by
  rw [natParity]; simp

theorem natParity_eq_xor_div (z : ℕ) :
    natParity z = xor (decide (z % 2 = 1)) (natParity (z / 2)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [natParity]; simp [hz]

theorem natParity_div_add_mod (z b : ℕ) :
    natParity z = xor (natParity (z % 2 ^ b)) (natParity (z / 2 ^ b)) := by
  induction b generalizing z with
  | zero => rw [pow_zero, Nat.mod_one, Nat.div_one, natParity_zero]; simp
  | succ b ih =>
    rw [natParity_eq_xor_div z, ih (z / 2)]
    have hMod : natParity (z % 2 ^ (b + 1)) =
        xor (decide (z % 2 = 1)) (natParity ((z / 2) % 2 ^ b)) := by
      rw [natParity_eq_xor_div (z % 2 ^ (b + 1))]
      have h1 : z % 2 ^ (b + 1) % 2 = z % 2 := by
        rw [pow_succ, Nat.mod_mul_left_mod]
      have h2 : z % 2 ^ (b + 1) / 2 = (z / 2) % 2 ^ b := by
        rw [pow_succ, mul_comm, Nat.mod_mul_right_div_self]
      rw [h1, h2]
    have hDiv : z / 2 ^ (b + 1) = (z / 2) / 2 ^ b := by
      rw [pow_succ, mul_comm, Nat.div_div_eq_div_mul]
    rw [hMod, hDiv, Bool.xor_assoc]

theorem natParity_xor (x y : ℕ) :
    natParity (x ^^^ y) = xor (natParity x) (natParity y) := by
  induction hS : x + y using Nat.strong_induction_on generalizing x y with
  | ind s ih =>
    by_cases hxy : x = 0 ∧ y = 0
    · rcases hxy with ⟨rfl, rfl⟩; simp
    · rw [natParity_eq_xor_div (x ^^^ y), natParity_eq_xor_div x, natParity_eq_xor_div y]
      have hDivLt : x / 2 + y / 2 < s := by omega
      have hDivXor : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
        have := @Nat.shiftRight_xor_distrib 1 x y
        simpa [Nat.shiftRight_eq_div_pow] using this
      have hModXor : decide ((x ^^^ y) % 2 = 1) =
          xor (decide (x % 2 = 1)) (decide (y % 2 = 1)) := by
        have h0 : (x ^^^ y).testBit 0 = xor (x.testBit 0) (y.testBit 0) := Nat.testBit_xor x y 0
        simpa [Nat.testBit_zero] using h0
      rw [hDivXor, ih (x / 2 + y / 2) hDivLt (x / 2) (y / 2) rfl, hModXor]
      cases decide (x % 2 = 1) <;> cases decide (y % 2 = 1) <;>
        cases natParity (x / 2) <;> cases natParity (y / 2) <;> rfl

theorem natParity_and_xor (x y a : ℕ) :
    natParity ((x ^^^ y) &&& a) = xor (natParity (x &&& a)) (natParity (y &&& a)) := by
  rw [Nat.and_xor_distrib_right, natParity_xor]

theorem natParity_two_pow (r : ℕ) : natParity (2 ^ r) = true := by
  induction r with
  | zero => rw [pow_zero, natParity_eq_xor_div]; simp
  | succ r ih =>
    rw [natParity_eq_xor_div (2 ^ (r + 1))]
    have hMod : 2 ^ (r + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hDiv : 2 ^ (r + 1) / 2 = 2 ^ r := by rw [pow_succ]; omega
    rw [hMod, hDiv, ih]; simp

theorem natParity_and_two_pow (z r : ℕ) :
    natParity (z &&& 2 ^ r) = z.testBit r := by
  by_cases hb : z.testBit r = true
  · have hEq : z &&& 2 ^ r = 2 ^ r := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hkr : r = k
      · subst hkr; simp [hb]
      · simp [hkr]
    rw [hEq, natParity_two_pow, hb]
  · have hfb : z.testBit r = false := Bool.eq_false_iff.mpr hb
    have hEq : z &&& 2 ^ r = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hkr : r = k
      · subst hkr; simp [hfb]
      · simp [hkr]
    rw [hEq, natParity_zero, hfb]

theorem natParity_and_add_pow {z a r : ℕ} (ha : a < 2 ^ r) :
    natParity (z &&& (a + 2 ^ r)) = xor (natParity (z &&& a)) (z.testBit r) := by
  have hAddXor : a + 2 ^ r = a ^^^ 2 ^ r := by
    have hOr : 2 ^ r + a = 2 ^ r ||| a := by
      have := Nat.two_pow_add_eq_or_of_lt (a := 1) ha
      simpa using this
    rw [add_comm, hOr]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hkr : r = k
    · subst hkr
      have h0 : a.testBit r = false := Nat.testBit_lt_two_pow ha
      simp [h0]
    · simp [hkr]
  rw [hAddXor, Nat.and_xor_distrib_left, natParity_xor, natParity_and_two_pow]

theorem and_mod_two_pow_of_lt {z a k : ℕ} (hz : z < 2 ^ k) :
    z &&& (a % 2 ^ k) = z &&& a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hik : i < k
  · simp [hik]
  · have h0 : z.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h0]

theorem natLog2_testBit {z : ℕ} (hz : 0 < z) : z.testBit (Nat.log 2 z) = true := by
  have h1 : 2 ^ Nat.log 2 z ≤ z := Nat.pow_log_le_self 2 (Nat.ne_of_gt hz)
  have h2 : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by omega) z
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hq : z / 2 ^ Nat.log 2 z = 1 := by
    have hPow : 2 ^ (Nat.log 2 z + 1) = 2 * 2 ^ Nat.log 2 z := by rw [pow_succ, mul_comm]
    rw [hPow] at h2
    have hPos : 0 < 2 ^ Nat.log 2 z := Nat.two_pow_pos _
    have hGe : 1 ≤ z / 2 ^ Nat.log 2 z := (Nat.le_div_iff_mul_le hPos).mpr (by omega)
    have hLt : z / 2 ^ Nat.log 2 z < 2 := (Nat.div_lt_iff_lt_mul hPos).mpr (by omega)
    omega
  simp [hq]

theorem natLog2_lt_of_lt_pow {z d : ℕ} (hz : 0 < z) (hlt : z < 2 ^ d) :
    Nat.log 2 z < d := by
  by_contra h
  have hd : d ≤ Nat.log 2 z := by omega
  have h1 : 2 ^ d ≤ 2 ^ Nat.log 2 z := Nat.pow_le_pow_right (by omega) hd
  have h2 : 2 ^ Nat.log 2 z ≤ z := Nat.pow_log_le_self 2 (Nat.ne_of_gt hz)
  omega

/-- Two-chunk lookup identity for `Nat.log 2 z` (used by `O(√n)` MSB table in `Benefit.lean`). -/
theorem natLog2_two_chunk {z b : ℕ} (hz : 0 < z) :
    Nat.log 2 z =
      if z / 2 ^ b ≠ 0 then b + Nat.log 2 (z / 2 ^ b) else Nat.log 2 (z % 2 ^ b) := by
  split_ifs with hq
  · have hPos : 0 < z / 2 ^ b := Nat.pos_of_ne_zero hq
    have h1 : 2 ^ Nat.log 2 (z / 2 ^ b) ≤ z / 2 ^ b := Nat.pow_log_le_self 2 hq
    have h2 : z / 2 ^ b < 2 ^ (Nat.log 2 (z / 2 ^ b) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (z / 2 ^ b)
    have hLo : 2 ^ (b + Nat.log 2 (z / 2 ^ b)) ≤ z := by
      rw [pow_add]
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos b)).mp h1
      linarith
    have hHi : z < 2 ^ (b + Nat.log 2 (z / 2 ^ b) + 1) := by
      rw [add_assoc, pow_add]
      have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mp h2
      linarith
    have hGe : b + Nat.log 2 (z / 2 ^ b) ≤ Nat.log 2 z :=
      (Nat.le_log_iff_pow_le (by omega) (Nat.ne_of_gt hz)).mpr hLo
    have hLt : Nat.log 2 z < b + Nat.log 2 (z / 2 ^ b) + 1 :=
      natLog2_lt_of_lt_pow hz hHi
    omega
  · push Not at hq
    have hlt : z < 2 ^ b := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos b)).mp hq
    rw [Nat.mod_eq_of_lt hlt]

/-- Work bound for the `2 ^ ((d + 1) / 2)`-entry parity and MSB lookup tables:
`2 ^ b * (b + 1) ≤ 4 * n + 6` unconditionally for every `n : ℕ`. -/
theorem han_table_work_bound (n : ℕ) :
    let d := Nat.clog 2 (n + 1)
    let b := (d + 1) / 2
    2 ^ b * (b + 1) ≤ 4 * n + 6 := by
  intro d b
  have hLin : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h1 : 2 ^ b * (b + 1) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ (hLin b)
  have h2 : 2 ^ b * 2 ^ b = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
  have h3 : 2 ^ (2 * b) ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hClog : 2 ^ d < 2 * (n + 1) := by
    by_cases hn0 : n = 0
    · subst hn0; simp [d]
    · have hpos : 1 ≤ d := Nat.clog_pos (by omega) (by omega)
      have hlt : 2 ^ (d - 1) < n + 1 := by
        have hne : ¬ d ≤ d - 1 := by omega
        have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).not.mp hne
        omega
      have hPow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
      omega
  have h4 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  omega

/-! ### Han's (1995) MSB-bucketed bit-fixing seed theorem -/

/-- Linear pairwise-independent assignment `x_i(a) = parity((i + 1) &&& a)`. -/
def hanAssign {n : ℕ} (a : ℕ) : Fin n → Bool :=
  fun i ↦ natParity ((i.1 + 1) &&& a)

theorem hanAssign_apply {n : ℕ} (a : ℕ) (i : Fin n) :
    hanAssign a i = natParity ((i.1 + 1) &&& a) := by rfl

/-- Nonzero XOR difference `(u + 1) ^^^ (v + 1)` of an XOR constraint's endpoints. -/
@[expose] def xorDiff {n : ℕ} (c : XorConstraint n) : ℕ :=
  (c.u.1 + 1) ^^^ (c.v.1 + 1)

theorem xorDiff_eq_zero_iff {n : ℕ} (c : XorConstraint n) :
    xorDiff c = 0 ↔ c.u = c.v := by
  unfold xorDiff
  have hXorZero : ∀ a b : ℕ, (a ^^^ b = 0) ↔ a = b := fun a b ↦ by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun t ↦ t.testBit k) h
      rw [Nat.testBit_xor, Nat.zero_testBit] at hk
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
    · intro h; subst h; exact Nat.xor_self a
  rw [hXorZero]
  constructor
  · intro h; exact Fin.ext (by omega)
  · intro h; rw [h]

theorem xorDiff_lt_two_pow {n : ℕ} (c : XorConstraint n) :
    xorDiff c < 2 ^ Nat.clog 2 (n + 1) := by
  have hu : c.u.1 + 1 ≤ n := c.u.isLt
  have hv : c.v.1 + 1 ≤ n := c.v.isLt
  have hLe : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) (n + 1)
  exact Nat.xor_lt_two_pow (by omega) (by omega)

/-- Bucket of nonconstant constraints whose endpoint difference has MSB equal to `r`. -/
def xorBucket {n : ℕ} (cs : List (XorConstraint n)) (r : ℕ) : List (XorConstraint n) :=
  cs.filter (fun c ↦ decide (c.u ≠ c.v ∧ Nat.log 2 (xorDiff c) = r))

/-- Total weight achieved by a bucket `b` when seed prefix `< r` is `a` and bit `r` is `bit`. -/
def hanBucketGain {n : ℕ} (b : List (XorConstraint n)) (a : ℕ) (bit : Bool) : ℕ :=
  (b.map fun c ↦ if natParity (xorDiff c &&& a) = bit then c.wEq else c.wNe).sum

theorem hanBucketGain_eq_sum {n : ℕ} (b : List (XorConstraint n)) (a : ℕ) (bit : Bool) :
    hanBucketGain b a bit =
      (b.map fun c ↦ if natParity (xorDiff c &&& a) = bit then c.wEq else c.wNe).sum := by rfl

theorem hanBucketGain_add {n : ℕ} (b : List (XorConstraint n)) (a : ℕ) :
    hanBucketGain b a false + hanBucketGain b a true =
      (b.map fun c ↦ c.wEq + c.wNe).sum := by
  induction b with
  | nil => simp [hanBucketGain]
  | cons c rest ih =>
    simp only [hanBucketGain, List.map_cons, List.sum_cons] at ih ⊢
    cases natParity (xorDiff c &&& a)
    · simp only [Bool.false_eq_true, ite_true, ite_false]; omega
    · simp only [Bool.true_eq_false, ite_true, ite_false]; omega

theorem xorConstraint_eval_hanAssign_of_bucket {n r : ℕ} {c : XorConstraint n}
    {a aFinal : ℕ} {bit : Bool}
    (hne : c.u ≠ c.v) (hmsb : Nat.log 2 (xorDiff c) = r)
    (ha : a < 2 ^ r) (hMod : aFinal % 2 ^ (r + 1) = a + bit.toNat * 2 ^ r) :
    c.eval (hanAssign aFinal) =
      if natParity (xorDiff c &&& a) = bit then c.wEq else c.wNe := by
  have hPos : 0 < xorDiff c := Nat.pos_of_ne_zero (mt (xorDiff_eq_zero_iff c).mp hne)
  have hLt : xorDiff c < 2 ^ (r + 1) := by
    rw [← hmsb]; exact Nat.lt_pow_succ_log_self (by omega) (xorDiff c)
  have hTest : (xorDiff c).testBit r = true := by
    rw [← hmsb]; exact natLog2_testBit hPos
  have hParEq : (hanAssign aFinal c.u = hanAssign aFinal c.v) ↔
      (natParity (xorDiff c &&& a) = bit) := by
    unfold hanAssign
    have hXor : xor (natParity ((c.u.1 + 1) &&& aFinal)) (natParity ((c.v.1 + 1) &&& aFinal)) =
        natParity (xorDiff c &&& aFinal) := (natParity_and_xor (c.u.1 + 1) (c.v.1 + 1) aFinal).symm
    have hAnd : xorDiff c &&& aFinal = xorDiff c &&& (a + bit.toNat * 2 ^ r) := by
      rw [← hMod, and_mod_two_pow_of_lt hLt]
    have hVal : natParity (xorDiff c &&& aFinal) = xor (natParity (xorDiff c &&& a)) bit := by
      rw [hAnd]
      cases bit
      · simp
      · simp only [Bool.toNat_true, one_mul]
        rw [natParity_and_add_pow ha, hTest]
    constructor
    · intro heq
      have h0 : natParity (xorDiff c &&& aFinal) = false := by rw [← hXor, heq]; simp
      rw [hVal] at h0
      cases hb : natParity (xorDiff c &&& a) <;> cases bit <;> simp_all
    · intro heq
      have h0 : natParity (xorDiff c &&& aFinal) = false := by rw [hVal, heq]; simp
      rw [← hXor] at h0
      cases h1 : natParity ((c.u.1 + 1) &&& aFinal) <;>
        cases h2 : natParity ((c.v.1 + 1) &&& aFinal) <;> simp_all
  simp only [XorConstraint.eval, hParEq]

theorem hanBucketGain_eq_xorEval {n r : ℕ} {b : List (XorConstraint n)}
    {a aFinal : ℕ} {bit : Bool}
    (hb : ∀ c ∈ b, c.u ≠ c.v ∧ Nat.log 2 (xorDiff c) = r)
    (ha : a < 2 ^ r) (hMod : aFinal % 2 ^ (r + 1) = a + bit.toNat * 2 ^ r) :
    xorEval b (hanAssign aFinal) = hanBucketGain b a bit := by
  induction b with
  | nil => rfl
  | cons c rest ih =>
    have hc := hb c (by simp)
    have hrest := ih fun c' hc' ↦ hb c' (by simp [hc'])
    simp only [xorEval_cons, hanBucketGain, List.map_cons, List.sum_cons] at hrest ⊢
    rw [xorConstraint_eval_hanAssign_of_bucket hc.1 hc.2 ha hMod, hrest]

private theorem sum_filter_partition {α : Type*} (l : List α) (f : α → ℕ) (d : ℕ)
    (tag : α → ℕ) (p : α → Bool) (hTag : ∀ x ∈ l, p x = true → tag x < d) :
    (l.map f).sum =
      ((l.filter (fun x ↦ !(p x))).map f).sum +
        ∑ r ∈ Finset.range d, ((l.filter (fun x ↦ p x && decide (tag x = r))).map f).sum := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    have hRest := ih fun y hy hp ↦ hTag y (by simp [hy]) hp
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : p x = true
    · have ht : tag x < d := hTag x (by simp) hp
      have hSum : ∑ r ∈ Finset.range d,
          ((if (p x && decide (tag x = r)) = true
            then x :: rest.filter (fun y ↦ p y && decide (tag y = r))
            else rest.filter (fun y ↦ p y && decide (tag y = r))).map f).sum =
          f x + ∑ r ∈ Finset.range d,
            ((rest.filter (fun y ↦ p y && decide (tag y = r))).map f).sum := by
        have hTerm : ∀ r ∈ Finset.range d,
            ((if (p x && decide (tag x = r)) = true
              then x :: rest.filter (fun y ↦ p y && decide (tag y = r))
              else rest.filter (fun y ↦ p y && decide (tag y = r))).map f).sum =
            (if r = tag x then f x else 0) +
              ((rest.filter (fun y ↦ p y && decide (tag y = r))).map f).sum := fun r _ ↦ by
          by_cases hr : r = tag x
          · subst hr; simp [hp]
          · have hne : ¬ tag x = r := fun h ↦ hr h.symm
            simp [hp, hr, hne]
        rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib]
        simp [Finset.mem_range.mpr ht]
      rw [hSum]
      simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [hRest]; omega
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.not_false, ite_true, Bool.false_and, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons]
      rw [hRest]; omega

/-- Partial seed constructed from the first `k` chosen bits `bits 0, ..., bits (k - 1)`. -/
def hanPartialSeed (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hanPartialSeed bits k + (bits k).toNat * 2 ^ k

theorem hanPartialSeed_zero (bits : ℕ → Bool) : hanPartialSeed bits 0 = 0 := by rfl

theorem hanPartialSeed_succ (bits : ℕ → Bool) (k : ℕ) :
    hanPartialSeed bits (k + 1) = hanPartialSeed bits k + (bits k).toNat * 2 ^ k := by rfl

theorem hanPartialSeed_lt (bits : ℕ → Bool) (k : ℕ) : hanPartialSeed bits k < 2 ^ k := by
  induction k with
  | zero => simp [hanPartialSeed]
  | succ k ih =>
    simp only [hanPartialSeed, pow_succ]
    cases bits k <;> simp <;> omega

theorem hanPartialSeed_mod {bits : ℕ → Bool} {r d : ℕ} (hr : r < d) :
    hanPartialSeed bits d % 2 ^ (r + 1) = hanPartialSeed bits r + (bits r).toNat * 2 ^ r := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hEq : d = r
    · rw [hEq]
      have hlt : hanPartialSeed bits (r + 1) < 2 ^ (r + 1) := hanPartialSeed_lt bits (r + 1)
      rw [Nat.mod_eq_of_lt hlt]; rfl
    · have hlt : r < d := by omega
      simp only [hanPartialSeed]
      have hDiv : 2 ^ (r + 1) ∣ (bits d).toNat * 2 ^ d :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
      rcases hDiv with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left, ih hlt]

/-- **Han's (1995) Bucket-Greedy Optimality Theorem**: if each seed bit `bits r` (`r < d`) is
chosen so that `hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r)` is at least the
opposite choice's gain, then `hanAssign (hanPartialSeed bits d)` achieves at least the uniform
expectation (`xorTwiceExp cs ≤ 2 * xorEval cs (hanAssign aFinal)`). -/
theorem xorEval_hanAssign_of_bucket_choices {n : ℕ} (cs : List (XorConstraint n))
    (bits : ℕ → Bool)
    (hStep : ∀ r < Nat.clog 2 (n + 1),
      hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (!bits r) ≤
        hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r)) :
    xorTwiceExp cs ≤ 2 * xorEval cs (hanAssign (hanPartialSeed bits (Nat.clog 2 (n + 1)))) := by
  set d := Nat.clog 2 (n + 1)
  set aFinal := hanPartialSeed bits d
  set x := hanAssign aFinal
  have hTag : ∀ c ∈ cs, decide (c.u ≠ c.v) = true → Nat.log 2 (xorDiff c) < d := by
    intro c _ hne
    have hne' : c.u ≠ c.v := decide_eq_true_eq.mp hne
    have hPos : 0 < xorDiff c := Nat.pos_of_ne_zero (mt (xorDiff_eq_zero_iff c).mp hne')
    exact natLog2_lt_of_lt_pow hPos (xorDiff_lt_two_pow c)
  have hPartEval := sum_filter_partition cs (fun c ↦ c.eval x) d
    (fun c ↦ Nat.log 2 (xorDiff c)) (fun c ↦ decide (c.u ≠ c.v)) hTag
  have hPartExp := sum_filter_partition cs XorConstraint.twiceExp d
    (fun c ↦ Nat.log 2 (xorDiff c)) (fun c ↦ decide (c.u ≠ c.v)) hTag
  have hConst : ((cs.filter (fun c ↦ !(decide (c.u ≠ c.v)))).map XorConstraint.twiceExp).sum =
      2 * ((cs.filter (fun c ↦ !(decide (c.u ≠ c.v)))).map (fun c ↦ c.eval x)).sum := by
    have hGen : ∀ l : List (XorConstraint n), (∀ c ∈ l, c.u = c.v) →
        (l.map XorConstraint.twiceExp).sum = 2 * (l.map (fun c ↦ c.eval x)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons c rest ih =>
        have huv := hl c (by simp)
        have hcEq : c.twiceExp = 2 * c.eval x := by
          simp [XorConstraint.twiceExp, XorConstraint.eval, huv]
        simp only [List.map_cons, List.sum_cons]
        rw [hcEq, ih fun c' hc' ↦ hl c' (by simp [hc'])]; omega
    exact hGen _ fun c hc ↦ by
      have h := (List.mem_filter.mp hc).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_ne_iff] at h
      exact h
  have hFiltEq : ∀ r, cs.filter (fun c ↦ decide (c.u ≠ c.v) && decide (Nat.log 2 (xorDiff c) = r)) =
      xorBucket cs r := fun r ↦ by
    unfold xorBucket
    refine List.filter_congr fun c _ ↦ ?_
    by_cases h1 : c.u ≠ c.v <;> by_cases h2 : Nat.log 2 (xorDiff c) = r <;> simp [h1, h2]
  have hBuckets : ∀ r ∈ Finset.range d,
      ((xorBucket cs r).map XorConstraint.twiceExp).sum ≤
        2 * ((xorBucket cs r).map (fun c ↦ c.eval x)).sum := by
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    have hMem : ∀ c ∈ xorBucket cs r, c.u ≠ c.v ∧ Nat.log 2 (xorDiff c) = r := by
      intro c hc
      have h := (List.mem_filter.mp hc).2
      simpa using h
    have hExpEq : ((xorBucket cs r).map XorConstraint.twiceExp).sum =
        ((xorBucket cs r).map (fun c ↦ c.wEq + c.wNe)).sum := by
      congr 1
      exact List.map_congr_left fun c hc ↦ by
        simp [XorConstraint.twiceExp, (hMem c hc).1]
    have hEvalEq : ((xorBucket cs r).map (fun c ↦ c.eval x)).sum =
        hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r) :=
      hanBucketGain_eq_xorEval hMem (hanPartialSeed_lt bits r) (hanPartialSeed_mod hrd)
    have hSumGain := hanBucketGain_add (xorBucket cs r) (hanPartialSeed bits r)
    have hChoice := hStep r hrd
    rw [hExpEq, hEvalEq, ← hSumGain]
    cases hb : bits r <;> simp [hb] at hChoice ⊢ <;> omega
  have hSumBuckets : ∑ r ∈ Finset.range d,
      ((cs.filter (fun c ↦ decide (c.u ≠ c.v) && decide (Nat.log 2 (xorDiff c) = r))).map
        XorConstraint.twiceExp).sum ≤
      2 * ∑ r ∈ Finset.range d,
        ((cs.filter (fun c ↦ decide (c.u ≠ c.v) && decide (Nat.log 2 (xorDiff c) = r))).map
          (fun c ↦ c.eval x)).sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [hFiltEq r]
    exact hBuckets r hr
  change (cs.map XorConstraint.twiceExp).sum ≤ 2 * (cs.map (fun c ↦ c.eval x)).sum
  rw [hPartExp, hPartEval]
  omega

/-- Corollary in `ℝ`: Han's greedy bit-fixing assignment is a good point for `xorEval cs`. -/
theorem isGoodPoint_hanAssign_of_bucket_choices {n : ℕ} (cs : List (XorConstraint n))
    (bits : ℕ → Bool)
    (hStep : ∀ r < Nat.clog 2 (n + 1),
      hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (!bits r) ≤
        hanBucketGain (xorBucket cs r) (hanPartialSeed bits r) (bits r)) :
    IsGoodPoint (fun y ↦ (xorEval cs y : ℝ))
      (hanAssign (hanPartialSeed bits (Nat.clog 2 (n + 1)))) :=
  (isGoodPoint_xorEval_iff cs _).mpr (xorEval_hanAssign_of_bucket_choices cs bits hStep)

/-- Permutation invariance of `hanBucketGain`: summing over any permutation of bucket `r`
(such as the stable-sorted slice produced by `smallRangeSort0Prog`) gives the exact same gain. -/
theorem hanBucketGain_perm {n : ℕ} {b₁ b₂ : List (XorConstraint n)}
    (hp : b₁.Perm b₂) (a : ℕ) (bit : Bool) :
    hanBucketGain b₁ a bit = hanBucketGain b₂ a bit := by
  unfold hanBucketGain
  exact (hp.map _).sum_eq

/-- Summing a function over `xorBucket cs r` equals summing over the indices `e < cs.length`
whose constraint is nonconstant with MSB equal to `r`. -/
theorem sum_map_xorBucket {n : ℕ} (cs : List (XorConstraint n)) (r : ℕ)
    (f : XorConstraint n → ℕ) :
    ((xorBucket cs r).map f).sum =
      ∑ e ∈ (Finset.range cs.length).filter (fun e ↦
        ∃ h : e < cs.length, (cs[e]'h).u ≠ (cs[e]'h).v ∧
          Nat.log 2 (xorDiff (cs[e]'h)) = r),
        if h : e < cs.length then f (cs[e]'h) else 0 := by
  unfold xorBucket
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.filter_cons, List.length_cons]
    have hShift : ∑ e ∈ (Finset.range (rest.length + 1)).filter
          (fun e ↦ ∃ h : e < rest.length + 1,
            ((c :: rest)[e]'h).u ≠ ((c :: rest)[e]'h).v ∧
              Nat.log 2 (xorDiff ((c :: rest)[e]'h)) = r),
          (if h : e < rest.length + 1 then f ((c :: rest)[e]'h) else 0) =
        (if c.u ≠ c.v ∧ Nat.log 2 (xorDiff c) = r then f c else 0) +
        ∑ e ∈ (Finset.range rest.length).filter
          (fun e ↦ ∃ h : e < rest.length,
            (rest[e]'h).u ≠ (rest[e]'h).v ∧ Nat.log 2 (xorDiff (rest[e]'h)) = r),
          (if h : e < rest.length then f (rest[e]'h) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', add_comm]
      simp only [Nat.zero_lt_succ, exists_true_left, List.getElem_cons_zero, dite_true,
        add_lt_add_iff_right, List.getElem_cons_succ]
    rw [hShift, ← ih]
    by_cases h : c.u ≠ c.v ∧ Nat.log 2 (xorDiff c) = r <;> simp [h]

end Papers.arxiv_2608_08296
