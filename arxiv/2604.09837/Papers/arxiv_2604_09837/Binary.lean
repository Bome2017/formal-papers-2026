module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Binary Representations, Boolean Constraint Systems, and Semiprime Factorizations

This module provides the core arithmetic and constraint-system foundations for Itay Hen,
*"Planted-solution SAT and Ising benchmarks from integer factorization"* (`arXiv:2604.09837`):

- Least-significant-bit-first (LSB-first) binary representations (`bitsToNat`, `natToBits`,
  Eq. (1)).
- **Formalization Note 1 (`main.tex:145`, Eq. (2))**: compiling counterexample on the paper's own
  worked example `p = 11`, `q = 13` (`n_p = n_q = 4`) showing that `∑_{k=0}^{n_p + n_q - 2}`
  misses bit `n_p + n_q - 1`, together with the sharp repaired expansion over
  `k ∈ {0, ..., n_p + n_q - 1}`.
- Boolean constraint systems (`AndClause`, `XorClause`, `PinConstraint`, `ConstraintSystem`,
  Sec. 2.1).
- Exact enumeration of ordered factorizations of a semiprime `p * q` in the bit-length box
  `[0, 2 ^ n_p) × [0, 2 ^ n_q)` (Sec. 5.2).

## Main definitions

- `Papers.arxiv_2604_09837.bitsToNat`, `Papers.arxiv_2604_09837.natToBits`.
- `Papers.arxiv_2604_09837.AndClause`, `Papers.arxiv_2604_09837.XorClause`,
  `Papers.arxiv_2604_09837.PinConstraint`, `Papers.arxiv_2604_09837.ConstraintSystem`.

## Main results

- `bitsToNat_natToBits`, `natToBits_bitsToNat`, `bitsToNat_injective`, `mul_bitsToNat`.
- `eq2_upper_bound_counterexample`, `product_binary_expansion_repaired`.
- `prime_factorizations_in_box`: exact classification of ordered factorizations of `p * q` in
  `[0, 2 ^ n_p) × [0, 2 ^ n_q)`.
-/

public section

namespace Papers.arxiv_2604_09837

/-! ### Binary representations and Formalization Note 1 (Eqs. (1)–(2)) -/

/-- Value of an `n`-bit LSB-first Boolean vector `b : Fin n → Bool` (Eq. (1)):
`∑_{i=0}^{n-1} b_i * 2^i`. -/
def bitsToNat {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (b i).toNat * 2 ^ i.val

/-- Extract the `n` least-significant bits of a natural number `x`. -/
def natToBits (n x : ℕ) : Fin n → Bool :=
  fun i ↦ x.testBit i.val

/-- The `i`-th bit extracted by `natToBits n x` is `x.testBit i.val`. -/
@[simp] theorem natToBits_apply (n x : ℕ) (i : Fin n) :
    natToBits n x i = x.testBit i.val := by
  unfold natToBits
  rfl

/-- `bitsToNat` expands as the finite sum `∑ i : Fin n, (b i).toNat * 2 ^ i.val`. -/
theorem bitsToNat_eq_sum {n : ℕ} (b : Fin n → Bool) :
    bitsToNat b = ∑ i : Fin n, (b i).toNat * 2 ^ i.val := by
  unfold bitsToNat
  rfl

/-- Any `n`-bit number is strictly less than `2 ^ n`. -/
theorem bitsToNat_lt {n : ℕ} (b : Fin n → Bool) : bitsToNat b < 2 ^ n := by
  unfold bitsToNat
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlow := ih (b ∘ Fin.castSucc)
    have hbit : (b (Fin.last m)).toNat ≤ 1 := by cases b (Fin.last m) <;> decide
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hlast : (b (Fin.last m)).toNat * 2 ^ (Fin.last m).val ≤ 2 ^ m := by
      simp only [Fin.val_last]
      calc (b (Fin.last m)).toNat * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hbit
        _ = 2 ^ m := one_mul _
    simp only [Fin.val_castSucc, Function.comp_apply] at hlow ⊢
    omega

/-- Helper: extracting the `k`-th bit of `a + b * 2^m` when `a < 2^m`. -/
private theorem testBit_add_mul_two_pow {a m k : ℕ} (ha : a < 2 ^ m) (b : Bool) :
    (a + b.toNat * 2 ^ m).testBit k =
      if k < m then a.testBit k else if k = m then b else false := by
  by_cases hlt : k < m
  · simp only [hlt, ↓reduceIte]
    have hdiv : (a + b.toNat * 2 ^ m) / 2 ^ k = a / 2 ^ k + b.toNat * 2 ^ (m - k) := by
      have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hpow, ← mul_assoc, mul_comm b.toNat (2 ^ k), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    have hpow2 : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
    rcases hpow2 with ⟨t, ht⟩
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, ht]
    have hmul : b.toNat * (2 * t) = 2 * (b.toNat * t) := by ring
    rw [hmul, Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : k = m
    · simp only [heq, ↓reduceIte]
      have hdiv : (a + b.toNat * 2 ^ m) / 2 ^ m = b.toNat := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha, zero_add]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      cases b <;> rfl
    · simp only [heq, ↓reduceIte]
      have hgt : m + 1 ≤ k := by omega
      have hlt2 : a + b.toNat * 2 ^ m < 2 ^ k := by
        have hbit : b.toNat ≤ 1 := by cases b <;> decide
        have hpow1 : a + b.toNat * 2 ^ m < 2 ^ (m + 1) := by
          have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          have : b.toNat * 2 ^ m ≤ 2 ^ m := by
            calc b.toNat * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hbit
              _ = 2 ^ m := one_mul _
          omega
        exact lt_of_lt_of_le hpow1 (Nat.pow_le_pow_right (by decide) hgt)
      exact Nat.testBit_lt_two_pow hlt2

/-- The `k`-th bit of `bitsToNat b` recovers `b ⟨k, hk⟩` for `k < n` and is `false` for `k ≥ n`. -/
theorem testBit_bitsToNat {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    (bitsToNat b).testBit k = if h : k < n then b ⟨k, h⟩ else false := by
  induction n with
  | zero =>
    simp [bitsToNat]
  | succ m ih =>
    have hsplit : bitsToNat b = bitsToNat (b ∘ Fin.castSucc) + (b (Fin.last m)).toNat * 2 ^ m := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit, testBit_add_mul_two_pow (bitsToNat_lt _), ih]
    by_cases hlt : k < m
    · have hlt' : k < m + 1 := by omega
      simp [hlt, hlt']
    · by_cases heq : k = m
      · subst heq
        simp [Fin.last]
      · have hge : ¬ k < m + 1 := by omega
        simp [hlt, heq, hge]

/-- Decoding then encoding recovers `x` whenever `x < 2 ^ n`. -/
theorem bitsToNat_natToBits {n x : ℕ} (hx : x < 2 ^ n) :
    bitsToNat (natToBits n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNat]
  split_ifs with h
  · rfl
  · exact (Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Encoding then decoding recovers the bit vector `b`. -/
theorem natToBits_bitsToNat {n : ℕ} (b : Fin n → Bool) :
    natToBits n (bitsToNat b) = b := by
  funext i
  simp [natToBits, testBit_bitsToNat, i.isLt]

/-- `bitsToNat` is injective on `Fin n → Bool`. -/
theorem bitsToNat_injective {n : ℕ} : Function.Injective (bitsToNat (n := n)) := by
  intro b₁ b₂ h
  have := congrArg (natToBits n) h
  rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this

/-- Shift-and-add expansion of binary multiplication:
`(bitsToNat p) * (bitsToNat q) = ∑_{(i, j)} (p_i ∧ q_j) * 2^{i + j}`. -/
theorem mul_bitsToNat {n_p n_q : ℕ} (p : Fin n_p → Bool) (q : Fin n_q → Bool) :
    bitsToNat p * bitsToNat q =
      ∑ ij : Fin n_p × Fin n_q, (p ij.1 && q ij.2).toNat * 2 ^ (ij.1.val + ij.2.val) := by
  unfold bitsToNat
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hbit : (p ij.1 && q ij.2).toNat = (p ij.1).toNat * (q ij.2).toNat := by
    cases p ij.1 <;> cases q ij.2 <;> rfl
  rw [hbit, pow_add]
  ring

/-- **Formalization Note 1 (Eq. (2), `main.tex:145`)**: the literal upper summation limit
`n_p + n_q - 2` in Eq. (2) is off by one for products `N = pq ≥ 2^{n_p + n_q - 1}`.
Witnessed on the paper's own worked example `p = 11`, `q = 13` (`n_p = n_q = 4`, `N = 143`):
both factors are 4-bit primes, yet no bit assignment over `k ∈ {0, ..., 6}` sums to `143`. -/
theorem eq2_upper_bound_counterexample :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧
      (2 ^ (4 - 1) ≤ 11 ∧ 11 < 2 ^ 4) ∧
      (2 ^ (4 - 1) ≤ 13 ∧ 13 < 2 ^ 4) ∧
      ¬ ∃ Nbits : ℕ → Bool,
        ∑ k ∈ Finset.Icc 0 (4 + 4 - 2), (Nbits k).toNat * 2 ^ k = 11 * 13 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨Nbits, hsum⟩
  have hle : ∑ k ∈ Finset.Icc 0 (4 + 4 - 2), (Nbits k).toNat * 2 ^ k ≤
      ∑ k ∈ Finset.Icc 0 6, 2 ^ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hbit : (Nbits k).toNat ≤ 1 := by cases Nbits k <;> decide
    calc (Nbits k).toNat * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hbit
      _ = 2 ^ k := one_mul _
  have hcap : ∑ k ∈ Finset.Icc 0 6, 2 ^ k = 127 := by decide
  omega

/-- Sharp repair of Eq. (2): for all `n_p, n_q` with `1 ≤ n_p + n_q` and `p < 2 ^ n_p`,
`q < 2 ^ n_q`, the product `N = p * q` admits the exact binary expansion over
`k ∈ {0, ..., n_p + n_q - 1}`. -/
theorem product_binary_expansion_repaired {n_p n_q p q : ℕ}
    (hne : 1 ≤ n_p + n_q) (hp : p < 2 ^ n_p) (hq : q < 2 ^ n_q) :
    ∑ k ∈ Finset.Icc 0 (n_p + n_q - 1), ((p * q).testBit k).toNat * 2 ^ k = p * q := by
  have hmul : p * q < 2 ^ (n_p + n_q) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' hp hq
  have hbits := bitsToNat_natToBits (n := n_p + n_q) hmul
  rw [bitsToNat_eq_sum] at hbits
  have hrange : Finset.Icc 0 (n_p + n_q - 1) = Finset.range (n_p + n_q) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hrange, ← Fin.sum_univ_eq_sum_range]
  exact hbits

/-- Whenever `a < 2 ^ n_p` and `b < 2 ^ n_q`, the product satisfies `a * b < 2 ^ (n_p * n_q)`
(so the `n_p * n_q` active columns always accommodate the full binary expansion of `a * b`). -/
theorem mul_lt_two_pow_mul {n_p n_q a b : ℕ} (ha : a < 2 ^ n_p) (hb : b < 2 ^ n_q) :
    a * b < 2 ^ (n_p * n_q) := by
  by_cases hp : n_p = 0
  · subst hp
    have ha0 : a = 0 := by simp only [pow_zero, Nat.lt_one_iff] at ha; exact ha
    subst ha0
    simp
  · by_cases hq : n_q = 0
    · subst hq
      have hb0 : b = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hb; exact hb
      subst hb0
      simp
    · by_cases hp1 : n_p = 1
      · subst hp1
        have ha1 : a ≤ 1 := by omega
        calc a * b ≤ 1 * b := Nat.mul_le_mul_right b ha1
          _ = b := one_mul b
          _ < 2 ^ n_q := hb
          _ = 2 ^ (1 * n_q) := by rw [one_mul]
      · by_cases hq1 : n_q = 1
        · subst hq1
          have hb1 : b ≤ 1 := by omega
          calc a * b ≤ a * 1 := Nat.mul_le_mul_left a hb1
            _ = a := mul_one a
            _ < 2 ^ n_p := ha
            _ = 2 ^ (n_p * 1) := by rw [mul_one]
        · have hle : n_p + n_q ≤ n_p * n_q := by
            have hp2 : 2 ≤ n_p := by omega
            have hq2 : 2 ≤ n_q := by omega
            nlinarith
          calc a * b < 2 ^ n_p * 2 ^ n_q := Nat.mul_lt_mul'' ha hb
            _ = 2 ^ (n_p + n_q) := (pow_add 2 n_p n_q).symm
            _ ≤ 2 ^ (n_p * n_q) := Nat.pow_le_pow_right (by decide) hle

/-! ### Boolean constraint systems (AND, XOR, pinning constraints) -/

/-- A Boolean AND constraint `c = a ∧ b` over variable type `V`. -/
@[ext] structure AndClause (V : Type*) where
  /-- First input variable `a`. -/
  a : V
  /-- Second input variable `b`. -/
  b : V
  /-- Output variable `c`. -/
  c : V
deriving DecidableEq, Repr

/-- A Boolean XOR constraint `c = a ⊕ b` over variable type `V`. -/
@[ext] structure XorClause (V : Type*) where
  /-- First input variable `a`. -/
  a : V
  /-- Second input variable `b`. -/
  b : V
  /-- Output variable `c`. -/
  c : V
deriving DecidableEq, Repr

/-- A pinning constraint fixing variable `v` to Boolean constant `val`. -/
@[ext] structure PinConstraint (V : Type*) where
  /-- Pinned variable `v`. -/
  v : V
  /-- Constant Boolean value. -/
  val : Bool
deriving DecidableEq, Repr

/-- A system of Boolean AND clauses, XOR clauses, and pinning constraints (Sec. 2.1). -/
@[ext] structure ConstraintSystem (V : Type*) where
  /-- List of AND constraints `c = a ∧ b`. -/
  andClauses : List (AndClause V)
  /-- List of XOR constraints `c = a ⊕ b`. -/
  xorClauses : List (XorClause V)
  /-- List of pinning constraints `v = val`. -/
  pins : List (PinConstraint V)

/-- Satisfaction of an AND clause `c = a ∧ b` under Boolean assignment `σ`. -/
def AndClause.Satisfies {V : Type*} (cl : AndClause V) (σ : V → Bool) : Prop :=
  σ cl.c = (σ cl.a && σ cl.b)

/-- Satisfaction of an XOR clause `c = a ⊕ b` under Boolean assignment `σ`. -/
def XorClause.Satisfies {V : Type*} (cl : XorClause V) (σ : V → Bool) : Prop :=
  σ cl.c = xor (σ cl.a) (σ cl.b)

/-- Satisfaction of a pinning constraint `v = val` under Boolean assignment `σ`. -/
def PinConstraint.Satisfies {V : Type*} (pin : PinConstraint V) (σ : V → Bool) : Prop :=
  σ pin.v = pin.val

/-- Decidability of `AndClause.Satisfies`. -/
instance AndClause.instDecidableSatisfies {V : Type*} (cl : AndClause V) (σ : V → Bool) :
    Decidable (cl.Satisfies σ) :=
  inferInstanceAs (Decidable (σ cl.c = (σ cl.a && σ cl.b)))

/-- Decidability of `XorClause.Satisfies`. -/
instance XorClause.instDecidableSatisfies {V : Type*} (cl : XorClause V) (σ : V → Bool) :
    Decidable (cl.Satisfies σ) :=
  inferInstanceAs (Decidable (σ cl.c = xor (σ cl.a) (σ cl.b)))

/-- Decidability of `PinConstraint.Satisfies`. -/
instance PinConstraint.instDecidableSatisfies {V : Type*} (pin : PinConstraint V) (σ : V → Bool) :
    Decidable (pin.Satisfies σ) :=
  inferInstanceAs (Decidable (σ pin.v = pin.val))

/-- Satisfaction of all AND and XOR clauses in a constraint system (excluding pins). -/
def ConstraintSystem.SatisfiesClauses {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    Prop :=
  (∀ cl ∈ sys.andClauses, cl.Satisfies σ) ∧ (∀ cl ∈ sys.xorClauses, cl.Satisfies σ)

/-- Satisfaction of all pinning constraints in a constraint system. -/
def ConstraintSystem.SatisfiesPins {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) : Prop :=
  ∀ pin ∈ sys.pins, pin.Satisfies σ

/-- Full satisfaction of a constraint system (AND clauses, XOR clauses, and pins). -/
def ConstraintSystem.Satisfies {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) : Prop :=
  sys.SatisfiesClauses σ ∧ sys.SatisfiesPins σ

/-- Every AND and XOR clause of `sys` has three pairwise distinct variables. -/
def ConstraintSystem.NonDegenerate {V : Type*} (sys : ConstraintSystem V) : Prop :=
  (∀ cl ∈ sys.andClauses, cl.a ≠ cl.b ∧ cl.a ≠ cl.c ∧ cl.b ≠ cl.c) ∧
  (∀ cl ∈ sys.xorClauses, cl.a ≠ cl.b ∧ cl.a ≠ cl.c ∧ cl.b ≠ cl.c)

/-- Total number of constraints in `sys` (AND clauses + XOR clauses + pins). -/
def ConstraintSystem.totalConstraints {V : Type*} (sys : ConstraintSystem V) : ℕ :=
  sys.andClauses.length + sys.xorClauses.length + sys.pins.length

/-- Expansion of `ConstraintSystem.totalConstraints`. -/
theorem ConstraintSystem.totalConstraints_eq {V : Type*} (sys : ConstraintSystem V) :
    sys.totalConstraints = sys.andClauses.length + sys.xorClauses.length + sys.pins.length := by
  unfold ConstraintSystem.totalConstraints
  rfl

/-- Characterization of `AndClause.Satisfies`. -/
theorem AndClause.satisfies_iff {V : Type*} (cl : AndClause V) (σ : V → Bool) :
    cl.Satisfies σ ↔ σ cl.c = (σ cl.a && σ cl.b) := by
  unfold AndClause.Satisfies; rfl

/-- Characterization of `XorClause.Satisfies`. -/
theorem XorClause.satisfies_iff {V : Type*} (cl : XorClause V) (σ : V → Bool) :
    cl.Satisfies σ ↔ σ cl.c = xor (σ cl.a) (σ cl.b) := by
  unfold XorClause.Satisfies; rfl

/-- Characterization of `PinConstraint.Satisfies`. -/
theorem PinConstraint.satisfies_iff {V : Type*} (pin : PinConstraint V) (σ : V → Bool) :
    pin.Satisfies σ ↔ σ pin.v = pin.val := by
  unfold PinConstraint.Satisfies; rfl

/-- Characterization of `ConstraintSystem.SatisfiesClauses`. -/
theorem ConstraintSystem.satisfiesClauses_iff {V : Type*} (sys : ConstraintSystem V)
    (σ : V → Bool) :
    sys.SatisfiesClauses σ ↔
      (∀ cl ∈ sys.andClauses, cl.Satisfies σ) ∧ (∀ cl ∈ sys.xorClauses, cl.Satisfies σ) := by
  unfold ConstraintSystem.SatisfiesClauses; rfl

/-- Characterization of `ConstraintSystem.SatisfiesPins`. -/
theorem ConstraintSystem.satisfiesPins_iff {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    sys.SatisfiesPins σ ↔ ∀ pin ∈ sys.pins, pin.Satisfies σ := by
  unfold ConstraintSystem.SatisfiesPins; rfl

/-- Characterization of `ConstraintSystem.Satisfies` as clause + pin satisfaction. -/
theorem ConstraintSystem.satisfies_iff_clauses_and_pins {V : Type*} (sys : ConstraintSystem V)
    (σ : V → Bool) :
    sys.Satisfies σ ↔ sys.SatisfiesClauses σ ∧ sys.SatisfiesPins σ := by
  unfold ConstraintSystem.Satisfies; rfl

/-- Full expanded characterization of `ConstraintSystem.Satisfies`. -/
theorem ConstraintSystem.satisfies_iff {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    sys.Satisfies σ ↔
      (∀ cl ∈ sys.andClauses, cl.Satisfies σ) ∧
      (∀ cl ∈ sys.xorClauses, cl.Satisfies σ) ∧
      (∀ pin ∈ sys.pins, pin.Satisfies σ) := by
  unfold ConstraintSystem.Satisfies ConstraintSystem.SatisfiesClauses
    ConstraintSystem.SatisfiesPins
  exact and_assoc

/-- Characterization of `ConstraintSystem.NonDegenerate`. -/
theorem ConstraintSystem.nonDegenerate_iff {V : Type*} (sys : ConstraintSystem V) :
    sys.NonDegenerate ↔
      (∀ cl ∈ sys.andClauses, cl.a ≠ cl.b ∧ cl.a ≠ cl.c ∧ cl.b ≠ cl.c) ∧
      (∀ cl ∈ sys.xorClauses, cl.a ≠ cl.b ∧ cl.a ≠ cl.c ∧ cl.b ≠ cl.c) := by
  unfold ConstraintSystem.NonDegenerate; rfl

/-- Decidability of `ConstraintSystem.SatisfiesClauses`. -/
instance ConstraintSystem.instDecidableSatisfiesClauses {V : Type*} (sys : ConstraintSystem V)
    (σ : V → Bool) : Decidable (sys.SatisfiesClauses σ) :=
  inferInstanceAs (Decidable ((∀ cl ∈ sys.andClauses, cl.Satisfies σ) ∧
    (∀ cl ∈ sys.xorClauses, cl.Satisfies σ)))

/-- Decidability of `ConstraintSystem.SatisfiesPins`. -/
instance ConstraintSystem.instDecidableSatisfiesPins {V : Type*} (sys : ConstraintSystem V)
    (σ : V → Bool) : Decidable (sys.SatisfiesPins σ) :=
  inferInstanceAs (Decidable (∀ pin ∈ sys.pins, pin.Satisfies σ))

/-- Decidability of `ConstraintSystem.Satisfies`. -/
instance ConstraintSystem.instDecidableSatisfies {V : Type*} (sys : ConstraintSystem V)
    (σ : V → Bool) : Decidable (sys.Satisfies σ) :=
  inferInstanceAs (Decidable (sys.SatisfiesClauses σ ∧ sys.SatisfiesPins σ))

/-! ### Exact factorization counts for products of two primes (Sec. 5.2) -/

/-- Exact factorizations of a semiprime `p * q` in `[0, 2 ^ n_p) × [0, 2 ^ n_q)` when `p` and `q`
are primes of exact bit-lengths `n_p` and `n_q`:
- Symmetric distinct primes (`n_p = n_q = d`, `p ≠ q`): only `(p, q)` and `(q, p)`.
- Asymmetric primes (`n_p ≠ n_q`): `(p, q)` is unique.
- Equal primes (`p = q`): `(p, p)` is unique. -/
theorem prime_factorizations_in_box {n_p n_q p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime)
    (hp_lo : 2 ^ (n_p - 1) ≤ p) (hp_hi : p < 2 ^ n_p)
    (hq_lo : 2 ^ (n_q - 1) ≤ q) (hq_hi : q < 2 ^ n_q)
    (ha : a < 2 ^ n_p) (hb : b < 2 ^ n_q) (hab : a * b = p * q) :
    (a = p ∧ b = q) ∨ (n_p = n_q ∧ a = q ∧ b = p) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hnp : 2 ≤ n_p := by
    by_contra h
    have : n_p ≤ 1 := by omega
    have : 2 ^ n_p ≤ 2 := Nat.pow_le_pow_right (by decide) this
    omega
  have hnq : 2 ≤ n_q := by
    by_contra h
    have : n_q ≤ 1 := by omega
    have : 2 ^ n_q ≤ 2 := Nat.pow_le_pow_right (by decide) this
    omega
  have hdvd_p : p ∣ a * b := ⟨q, hab⟩
  rcases hp.dvd_mul.mp hdvd_p with ⟨k, ha_eq⟩ | ⟨k, hb_eq⟩
  · have hkb : k * b = q := by
      have h1 : p * (k * b) = p * q := by rw [← mul_assoc, ← ha_eq, hab]
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    rcases (Nat.dvd_prime hq).mp ⟨b, hkb.symm⟩ with hk1 | hkq
    · left
      rw [hk1, mul_one] at ha_eq
      rw [hk1, one_mul] at hkb
      exact ⟨ha_eq, hkb⟩
    · exfalso
      rw [hkq] at ha_eq
      have hge : 2 ^ n_p ≤ p * q := by
        have hpow : 2 ^ n_p = 2 ^ (n_p - 1) * 2 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow]
        exact Nat.mul_le_mul hp_lo hq2
      omega
  · have hak : a * k = q := by
      have h1 : p * (a * k) = p * q := by rw [mul_left_comm, ← hb_eq, hab]
      exact Nat.eq_of_mul_eq_mul_left hp.pos h1
    rcases (Nat.dvd_prime hq).mp ⟨a, by rw [mul_comm]; exact hak.symm⟩ with hk1 | hkq
    · rw [hk1, mul_one] at hb_eq hak
      have heq_n : n_p = n_q := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : 2 ^ n_p ≤ 2 ^ (n_q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hpow : 2 ^ n_q ≤ 2 ^ (n_p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      exact Or.inr ⟨heq_n, hak, hb_eq⟩
    · exfalso
      rw [hkq] at hb_eq
      have hge : 2 ^ n_q ≤ p * q := by
        have hpow : 2 ^ n_q = 2 * 2 ^ (n_q - 1) := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [hpow]
        exact Nat.mul_le_mul hp2 hq_lo
      omega

end Papers.arxiv_2604_09837
