module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, Błażej Żmija, "Submultiplicative Polynomials in Combinatorics", arXiv:2607.11568,
   https://arxiv.org/abs/2607.11568. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Iterated Divisor Sums and Commuting Permutation Tuples

This module formalizes the iterated divisor-sum sequence $\lambda_\ell(n)$, its multiplicativity
and polynomial growth bounds $n^\ell \le \lambda_\ell(n) \le n^{\ell+1}$, the set $C_{\ell,n}$ of
pairwise commuting $\ell$-tuples in $S_n$, and the combinatorial recurrence underlying
Bryan--Fulman's theorem for $\#C_{\ell, n} / n!$.

## Main declarations

- **Iterated divisor sums**:
  - `Combinatorics.iteratedDivisorSum`, `Combinatorics.iteratedDivisorSum_def`,
    `Combinatorics.iteratedDivisorSum_zero_left`, `Combinatorics.iteratedDivisorSum_succ`,
    `Combinatorics.iteratedDivisorSum_zero_right`, `Combinatorics.iteratedDivisorSum_one_right`,
    `Combinatorics.iteratedDivisorSum_two_right`, `Combinatorics.iteratedDivisorSum_one_left`,
    `Combinatorics.iteratedDivisorSum_pos`.
- **Multiplicativity and polynomial growth bounds**:
  - `Combinatorics.iteratedDivisorArithFn`, `Combinatorics.iteratedDivisorArithFn_def`,
    `Combinatorics.iteratedDivisorArithFn_apply`,
    `Combinatorics.iteratedDivisorArithFn_succ_apply`,
    `Combinatorics.iteratedDivisorArithFn_isMultiplicative`,
    `Combinatorics.iteratedDivisorSum_mul_of_coprime`,
    `Combinatorics.iteratedDivisorSum_eq_prod_primeFactors`,
    `Combinatorics.pow_le_iteratedDivisorSum`,
    `Combinatorics.iteratedDivisorSum_le_pow_succ`.
- **Commuting permutation tuples and Bryan--Fulman recurrence**:
  - `Combinatorics.commutingPermTuples`, `Combinatorics.mem_commutingPermTuples`,
    `Combinatorics.card_commutingPermTuples_zero_right`,
    `Combinatorics.card_commutingPermTuples_zero_left`,
    `Combinatorics.card_commutingPermTuples_one_left`,
    `Combinatorics.card_commutingPermTuples_one_two`,
    `Combinatorics.card_commutingPermTuples_two_two`.
  - `Combinatorics.natCard_addSubgroup_index_eq`,
    `Combinatorics.card_commutingPermTuples_recurrence`,
    `Combinatorics.card_commutingPermTuples_recurrence_real`,
    `Combinatorics.card_commutingPermTuples_div_factorial_recurrence`.

## Source correspondence

- `GHNZ_09072026.tex` (Section 4.1, lines 624–677):
  - Definition of $\lambda_\ell(n)$ (lines 629–632): `Combinatorics.iteratedDivisorSum`.
  - Relation $\sigma(n) = \lambda_1(n)$ (line 667): `Combinatorics.iteratedDivisorSum_one_left`.
  - Bounds $n^\ell \le \lambda_\ell(n) \le n^{\ell+1}$ (lines 674–676):
    `Combinatorics.pow_le_iteratedDivisorSum`, `Combinatorics.iteratedDivisorSum_le_pow_succ`.
  - Definition of $C_{\ell,n}$ (line 637): `Combinatorics.commutingPermTuples`.
  - Combinatorial recurrence for $\#C_{\ell, n} / n!$ (lines 639–643):
    `Combinatorics.card_commutingPermTuples_recurrence_real`,
    `Combinatorics.card_commutingPermTuples_div_factorial_recurrence`.

-/

@[expose] public section

namespace Papers.«arxiv_2607_11568»

open scoped Finset Nat

/-! ### Iterated divisor sums -/

/-- The iterated divisor-sum sequence $\lambda_\ell(n)$, defined recursively by
$\lambda_0(n) = 1$ and $\lambda_{\ell + 1}(n) = \sum_{j \mid n} j \lambda_\ell(j)$ for $n \ge 1$
(with empty divisor sum $0$ at $n = 0$ for $\ell \ge 1$). -/
def iteratedDivisorSum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | ℓ + 1, n => ∑ j ∈ n.divisors, j * iteratedDivisorSum ℓ j

/-- Unfolding identity for `Combinatorics.iteratedDivisorSum`. -/
theorem iteratedDivisorSum_def (ℓ n : ℕ) :
    iteratedDivisorSum ℓ n =
      if ℓ = 0 then 1 else ∑ j ∈ n.divisors, j * iteratedDivisorSum (ℓ - 1) j := by
  cases ℓ <;> rfl

/-- At order `0`, `iteratedDivisorSum 0 n` equals `1`. -/
@[simp, grind =]
theorem iteratedDivisorSum_zero_left (n : ℕ) : iteratedDivisorSum 0 n = 1 :=
  rfl

/-- Recurrence step for `iteratedDivisorSum` at `ℓ + 1`. -/
theorem iteratedDivisorSum_succ (ℓ n : ℕ) :
    iteratedDivisorSum (ℓ + 1) n = ∑ j ∈ n.divisors, j * iteratedDivisorSum ℓ j :=
  rfl

/-- At `n = 0` and positive order `1 ≤ ℓ`, `iteratedDivisorSum ℓ 0 = 0`. -/
@[simp]
theorem iteratedDivisorSum_zero_right {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : iteratedDivisorSum ℓ 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simp [iteratedDivisorSum_succ]

/-- At `n = 1`, `iteratedDivisorSum ℓ 1 = 1` for every order `ℓ`. -/
@[simp, grind =]
theorem iteratedDivisorSum_one_right (ℓ : ℕ) : iteratedDivisorSum ℓ 1 = 1 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp [iteratedDivisorSum_succ, ih]

/-- At `n = 2`, `iteratedDivisorSum ℓ 2 = 2 ^ (ℓ + 1) - 1` for every order `ℓ`. -/
theorem iteratedDivisorSum_two_right (ℓ : ℕ) : iteratedDivisorSum ℓ 2 = 2 ^ (ℓ + 1) - 1 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [iteratedDivisorSum_succ, Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by decide),
      iteratedDivisorSum_one_right, ih, one_mul]
    have hpow : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ _ (by decide)
    omega

/-- At order `1`, `iteratedDivisorSum 1 n` agrees with the sum-of-divisors function
`ArithmeticFunction.sigma 1 n` for every natural number `n`. -/
theorem iteratedDivisorSum_one_left (n : ℕ) :
    iteratedDivisorSum 1 n = ArithmeticFunction.sigma 1 n := by
  simp [iteratedDivisorSum_succ, ArithmeticFunction.sigma_one_apply]

/-- For every `1 ≤ n` and every `ℓ`, `0 < iteratedDivisorSum ℓ n`. -/
theorem iteratedDivisorSum_pos (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < iteratedDivisorSum ℓ n := by
  cases ℓ with
  | zero => simp
  | succ ℓ =>
    rw [iteratedDivisorSum_succ]
    refine lt_of_lt_of_le (by simp) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by omega)))

/-! ### Arithmetic function, multiplicativity, and polynomial growth bounds -/

/-- The iterated divisor sum packaged as an `ArithmeticFunction ℕ` (agreeing with
`iteratedDivisorSum ℓ n` for `1 ≤ n` and taking value `0` at `0`). -/
def iteratedDivisorArithFn (ℓ : ℕ) : ArithmeticFunction ℕ where
  toFun n := if n = 0 then 0 else iteratedDivisorSum ℓ n
  map_zero' := ite_eq_left rfl

/-- Pointwise evaluation formula for `iteratedDivisorArithFn`. -/
theorem iteratedDivisorArithFn_def (ℓ n : ℕ) :
    iteratedDivisorArithFn ℓ n = if n = 0 then 0 else iteratedDivisorSum ℓ n :=
  rfl

/-- For `1 ≤ n`, `iteratedDivisorArithFn ℓ n` equals `iteratedDivisorSum ℓ n`. -/
@[simp, grind =]
theorem iteratedDivisorArithFn_apply {ℓ n : ℕ} (hn : 1 ≤ n) :
    iteratedDivisorArithFn ℓ n = iteratedDivisorSum ℓ n :=
  ite_eq_right (by omega)

/-- For positive order `ℓ + 1`, `iteratedDivisorArithFn (ℓ + 1)` agrees with
`iteratedDivisorSum (ℓ + 1)` at every natural number `n`, including `0`. -/
theorem iteratedDivisorArithFn_succ_apply (ℓ n : ℕ) :
    iteratedDivisorArithFn (ℓ + 1) n = iteratedDivisorSum (ℓ + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [iteratedDivisorArithFn]
  · exact iteratedDivisorArithFn_apply (Nat.one_le_iff_ne_zero.mpr hn)

/-- The arithmetic function `iteratedDivisorArithFn ℓ` is multiplicative for every `ℓ : ℕ`. -/
theorem iteratedDivisorArithFn_isMultiplicative (ℓ : ℕ) :
    (iteratedDivisorArithFn ℓ).IsMultiplicative := by
  induction ℓ with
  | zero =>
    have h0 : iteratedDivisorArithFn 0 = ArithmeticFunction.zeta := by
      ext n; simp [iteratedDivisorArithFn_def]
    rw [h0]
    exact ArithmeticFunction.isMultiplicative_zeta
  | succ ℓ ih =>
    let g : ArithmeticFunction ℕ := ArithmeticFunction.id.pmul (iteratedDivisorArithFn ℓ)
    have hconv : iteratedDivisorArithFn (ℓ + 1) = ArithmeticFunction.zeta * g := by
      ext n
      rw [iteratedDivisorArithFn_succ_apply, iteratedDivisorSum_succ,
        ArithmeticFunction.zeta_mul_apply]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := Nat.pos_of_mem_divisors hj
      simp [g, hj1]
    rw [hconv]
    exact ArithmeticFunction.isMultiplicative_zeta.mul
      (ArithmeticFunction.isMultiplicative_id.pmul ih)

/-- Multiplicativity of `iteratedDivisorSum ℓ` at coprime arguments. -/
theorem iteratedDivisorSum_mul_of_coprime (ℓ : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    iteratedDivisorSum ℓ (m * n) = iteratedDivisorSum ℓ m * iteratedDivisorSum ℓ n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Nat.coprime_zero_left] at hmn; subst hmn; cases ℓ <;> simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.coprime_zero_right] at hmn; subst hmn; cases ℓ <;> simp
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hmn1 : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hm hn)
  simpa [hm1, hn1, hmn1] using (iteratedDivisorArithFn_isMultiplicative ℓ).map_mul_of_coprime hmn

/-- Prime-power factorization of `iteratedDivisorSum ℓ n` for `1 ≤ n`. -/
theorem iteratedDivisorSum_eq_prod_primeFactors (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDivisorSum ℓ n =
      ∏ p ∈ n.primeFactors, iteratedDivisorSum ℓ (p ^ n.factorization p) := by
  have hmult := (iteratedDivisorArithFn_isMultiplicative ℓ).multiplicative_factorization
    (iteratedDivisorArithFn ℓ) (by omega : n ≠ 0)
  rw [iteratedDivisorArithFn_apply hn, Finsupp.prod, Nat.support_factorization] at hmult
  refine hmult.trans (Finset.prod_congr rfl fun p hp ↦ ?_)
  exact iteratedDivisorArithFn_apply (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)

/-- Lower polynomial growth bound: `n ^ ℓ ≤ iteratedDivisorSum ℓ n` for every `1 ≤ n`. -/
theorem pow_le_iteratedDivisorSum (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    n ^ ℓ ≤ iteratedDivisorSum ℓ n := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [iteratedDivisorSum_succ, pow_succ']
    calc
      n * n ^ ℓ ≤ n * iteratedDivisorSum ℓ n := Nat.mul_le_mul_left n ih
      _ ≤ ∑ j ∈ n.divisors, j * iteratedDivisorSum ℓ j :=
        Finset.single_le_sum (f := fun j ↦ j * iteratedDivisorSum ℓ j)
          (fun _ _ ↦ Nat.zero_le _) (n.mem_divisors_self (by omega))

private lemma prod_one_sub_inv_pow_pos (p ℓ : ℕ) (hp : 2 ≤ p) :
    0 < ∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j) := by
  refine Finset.prod_pos fun j hj ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_inv_lt : (p : ℝ)⁻¹ ^ j < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
      (by have := (Finset.mem_Icc.mp hj).1; omega)
  linarith

private lemma geom_sum_real_le (a : ℕ) {r : ℝ} (hr : 1 < r) :
    ∑ k ∈ Finset.range (a + 1), r ^ k ≤ (1 - r⁻¹)⁻¹ * r ^ a := by
  have hr0 : 0 < r := by linarith
  rw [le_inv_mul_iff₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr))]
  have hmul : (1 - r⁻¹) * ∑ k ∈ Finset.range (a + 1), r ^ k =
      r⁻¹ * ((r - 1) * ∑ k ∈ Finset.range (a + 1), r ^ k) := by
    have hr_ne : r ≠ 0 := hr0.ne'
    field_simp
  rw [hmul, mul_geom_sum r (a + 1)]
  calc
    r⁻¹ * (r ^ (a + 1) - 1) ≤ r⁻¹ * r ^ (a + 1) := by gcongr; linarith
    _ = r ^ a := by rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]

private lemma real_iteratedDivisorSum_prime_pow_le (ℓ p a : ℕ) (hp : p.Prime) :
    (iteratedDivisorSum ℓ (p ^ a) : ℝ) ≤
      (∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * (p : ℝ) ^ (a * ℓ) := by
  induction ℓ generalizing a with
  | zero => simp
  | succ ℓ ih =>
    rw [iteratedDivisorSum_succ, Nat.divisors_prime_pow hp, Finset.sum_map]
    change ((∑ k ∈ Finset.range (a + 1), p ^ k * iteratedDivisorSum ℓ (p ^ k) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sum]
    push_cast
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hprod_pos := prod_one_sub_inv_pow_pos p ℓ hp.two_le
    have hstep :
        ∑ k ∈ Finset.range (a + 1), (p : ℝ) ^ k * (iteratedDivisorSum ℓ (p ^ k) : ℝ) ≤
          (∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ *
            ∑ k ∈ Finset.range (a + 1), ((p : ℝ) ^ (ℓ + 1)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_mul : (p : ℝ) ^ k *
          ((∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * (p : ℝ) ^ (k * ℓ)) =
          (∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * ((p : ℝ) ^ (ℓ + 1)) ^ k := by
        rw [← pow_mul, mul_left_comm, ← pow_add, show k + k * ℓ = (ℓ + 1) * k by ring]
      calc
        (p : ℝ) ^ k * (iteratedDivisorSum ℓ (p ^ k) : ℝ) ≤
            (p : ℝ) ^ k *
              ((∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * (p : ℝ) ^ (k * ℓ)) := by
          have := ih k; gcongr
        _ = _ := hk_mul
    have hgeom := geom_sum_real_le a
      (one_lt_pow₀ (by linarith : 1 < (p : ℝ)) (Nat.succ_ne_zero ℓ))
    refine hstep.trans ?_
    calc
      (∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ *
          ∑ k ∈ Finset.range (a + 1), ((p : ℝ) ^ (ℓ + 1)) ^ k ≤
          (∏ j ∈ Finset.Icc 1 ℓ, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ *
            ((1 - ((p : ℝ) ^ (ℓ + 1))⁻¹)⁻¹ * ((p : ℝ) ^ (ℓ + 1)) ^ a) := by gcongr
      _ = (∏ j ∈ Finset.Icc 1 (ℓ + 1), (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * (p : ℝ) ^ (a * (ℓ + 1)) := by
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos ℓ), mul_inv, ← mul_assoc, inv_pow,
          ← pow_mul, mul_comm (ℓ + 1) a]

private lemma two_inv_prod_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    1 / 2 + (2 : ℝ)⁻¹ ^ ℓ ≤ ∏ j ∈ Finset.Icc 2 ℓ, (1 - (2 : ℝ)⁻¹ ^ j) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ ℓ hℓ ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hfactor : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
      have : (2 : ℝ)⁻¹ ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
    have hpow_le : (2 : ℝ)⁻¹ ^ (ℓ + 1) * (2 : ℝ)⁻¹ ^ ℓ ≤ 1 / 2 * (2 : ℝ)⁻¹ ^ (ℓ + 1) := by
      rw [← pow_add, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ ^ 1 by norm_num, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (2 : ℝ)⁻¹ ^ ℓ = 2 * (2 : ℝ)⁻¹ ^ (ℓ + 1) := by rw [pow_succ']; ring
    calc
      1 / 2 + (2 : ℝ)⁻¹ ^ (ℓ + 1) ≤ (1 / 2 + (2 : ℝ)⁻¹ ^ ℓ) * (1 - (2 : ℝ)⁻¹ ^ (ℓ + 1)) := by
        nlinarith
      _ ≤ (∏ j ∈ Finset.Icc 2 ℓ, (1 - (2 : ℝ)⁻¹ ^ j)) * (1 - (2 : ℝ)⁻¹ ^ (ℓ + 1)) := by gcongr

private lemma three_inv_prod_ge (ℓ : ℕ) :
    1 / 2 + 1 / 2 * (3 : ℝ)⁻¹ ^ ℓ ≤ ∏ j ∈ Finset.Icc 1 ℓ, (1 - (3 : ℝ)⁻¹ ^ j) := by
  induction ℓ with
  | zero => norm_num
  | succ ℓ ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos ℓ)]
    have hfactor : 0 ≤ 1 - (3 : ℝ)⁻¹ ^ (ℓ + 1) := by
      have : (3 : ℝ)⁻¹ ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
    have hpow_le : (3 : ℝ)⁻¹ ^ (ℓ + 1) * (3 : ℝ)⁻¹ ^ ℓ ≤ (3 : ℝ)⁻¹ ^ (ℓ + 1) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (3 : ℝ)⁻¹ ^ ℓ = 3 * (3 : ℝ)⁻¹ ^ (ℓ + 1) := by rw [pow_succ']; ring
    calc
      1 / 2 + 1 / 2 * (3 : ℝ)⁻¹ ^ (ℓ + 1) ≤
          (1 / 2 + 1 / 2 * (3 : ℝ)⁻¹ ^ ℓ) * (1 - (3 : ℝ)⁻¹ ^ (ℓ + 1)) := by nlinarith
      _ ≤ (∏ j ∈ Finset.Icc 1 ℓ, (1 - (3 : ℝ)⁻¹ ^ j)) * (1 - (3 : ℝ)⁻¹ ^ (ℓ + 1)) := by gcongr

private lemma prime_pow_le_of_inv_prod_lt {L p a : ℕ} (hp : p.Prime) (C : ℝ) (hC0 : 0 < C)
    (hC_pa : C ≤ (p ^ a : ℕ)) (hprod : C⁻¹ < ∏ j ∈ Finset.Icc 1 L, (1 - (p : ℝ)⁻¹ ^ j)) :
    iteratedDivisorSum L (p ^ a) ≤ (p ^ a) ^ (L + 1) := by
  have hpos := prod_one_sub_inv_pow_pos p L hp.two_le
  have hinv_lt : (∏ j ∈ Finset.Icc 1 L, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ < C :=
    (inv_lt_iff_one_lt_mul₀ hpos).mpr (mul_comm C _ ▸ (inv_lt_iff_one_lt_mul₀ hC0).mp hprod)
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (a * L) := pow_pos (by exact_mod_cast hp.pos) _
  have hreal : (iteratedDivisorSum L (p ^ a) : ℝ) < ((p ^ a) ^ (L + 1) : ℕ) := calc
    (iteratedDivisorSum L (p ^ a) : ℝ) ≤
        (∏ j ∈ Finset.Icc 1 L, (1 - (p : ℝ)⁻¹ ^ j))⁻¹ * (p : ℝ) ^ (a * L) :=
      real_iteratedDivisorSum_prime_pow_le L p a hp
    _ < C * (p : ℝ) ^ (a * L) := mul_lt_mul_of_pos_right hinv_lt hpow_pos
    _ ≤ ((p ^ a : ℕ) : ℝ) * (p : ℝ) ^ (a * L) := by gcongr
    _ = ((p ^ a) ^ (L + 1) : ℕ) := by push_cast; rw [pow_succ', ← pow_mul]
  exact_mod_cast hreal.le

private lemma iteratedDivisorSum_prime_pow_le_pow_succ (ℓ p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
    iteratedDivisorSum ℓ (p ^ a) ≤ (p ^ a) ^ (ℓ + 1) := by
  cases ℓ with
  | zero => rw [iteratedDivisorSum_zero_left, pow_one]; exact Nat.one_le_pow _ _ hp.pos
  | succ ℓ =>
    set L := ℓ + 1
    by_cases hp2 : p = 2
    · subst hp2
      rcases eq_or_lt_of_le ha with rfl | ha2
      · rw [pow_one, iteratedDivisorSum_two_right]; exact Nat.sub_le _ _
      · refine prime_pow_le_of_inv_prod_lt Nat.prime_two 4 (by norm_num)
          (by exact_mod_cast (show 4 ≤ 2 ^ a from (by norm_num : 4 = 2 ^ 2).symm ▸
            Nat.pow_le_pow_right (by decide) ha2)) ?_
        have hsplit : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.prod_insert (by simp)]
        have htail := two_inv_prod_ge L (Nat.succ_pos ℓ)
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ L := by positivity
        linarith
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      refine prime_pow_le_of_inv_prod_lt hp 2 (by norm_num)
        (by exact_mod_cast hp.two_le.trans (Nat.le_self_pow (by omega) p)) ?_
      have hprod_le : ∏ j ∈ Finset.Icc 1 L, (1 - (3 : ℝ)⁻¹ ^ j) ≤
          ∏ j ∈ Finset.Icc 1 L, (1 - (p : ℝ)⁻¹ ^ j) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have : (3 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
        · have hinv : (p : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
          have := pow_le_pow_left₀ (by positivity) hinv j; linarith
      have h3 := three_inv_prod_ge L
      have hpos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ L := by positivity
      linarith

/-- Upper polynomial growth bound: `iteratedDivisorSum ℓ n ≤ n ^ (ℓ + 1)` for every `1 ≤ n`. -/
theorem iteratedDivisorSum_le_pow_succ (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDivisorSum ℓ n ≤ n ^ (ℓ + 1) := by
  rw [iteratedDivisorSum_eq_prod_primeFactors ℓ hn]
  have hle :
      ∏ p ∈ n.primeFactors, iteratedDivisorSum ℓ (p ^ n.factorization p) ≤
        ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ (ℓ + 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
    have hfac : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    exact iteratedDivisorSum_prime_pow_le_pow_succ ℓ p (n.factorization p)
      (Nat.prime_of_mem_primeFactors hp) hfac
  refine hle.trans_eq ?_
  rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization (n := n) (by omega)]

/-! ### Commuting permutation tuples -/

/-- The finset of pairwise commuting `ℓ`-tuples of permutations in `Equiv.Perm (Fin n)`. -/
def commutingPermTuples (ℓ n : ℕ) : Finset (Fin ℓ → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ ∀ i j, π i * π j = π j * π i

/-- Membership characterization for `commutingPermTuples`. -/
@[simp, grind =]
theorem mem_commutingPermTuples {ℓ n : ℕ} {π : Fin ℓ → Equiv.Perm (Fin n)} :
    π ∈ commutingPermTuples ℓ n ↔ ∀ i j, π i * π j = π j * π i := by
  simp [commutingPermTuples]

/-- There is a unique commuting `ℓ`-tuple of permutations of `Fin 0`. -/
@[simp]
theorem card_commutingPermTuples_zero_right (ℓ : ℕ) : #(commutingPermTuples ℓ 0) = 1 := by
  have huniv : commutingPermTuples ℓ 0 = Finset.univ := by
    ext π
    simp only [mem_commutingPermTuples, Finset.mem_univ, iff_true]
    exact fun i j ↦ Subsingleton.elim _ _
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- There is a unique commuting `0`-tuple of permutations of `Fin n`. -/
@[simp]
theorem card_commutingPermTuples_zero_left (n : ℕ) : #(commutingPermTuples 0 n) = 1 := by
  have huniv : commutingPermTuples 0 n = Finset.univ := by
    ext π
    simp only [mem_commutingPermTuples, Finset.mem_univ, iff_true]
    exact fun i ↦ Fin.elim0 i
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- Every `1`-tuple of permutations commutes with itself, so `#(commutingPermTuples 1 n) = n !`. -/
theorem card_commutingPermTuples_one_left (n : ℕ) : #(commutingPermTuples 1 n) = n ! := by
  have huniv : commutingPermTuples 1 n = Finset.univ := by ext π; simp [Fin.forall_fin_one]
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm,
    Fintype.card_fin, pow_one]

/-- Small check: `#(commutingPermTuples 1 2) = 2`. -/
theorem card_commutingPermTuples_one_two : #(commutingPermTuples 1 2) = 2 := by
  rw [card_commutingPermTuples_one_left]; norm_num

/-- Small check: `#(commutingPermTuples 2 2) = 4`. -/
theorem card_commutingPermTuples_two_two : #(commutingPermTuples 2 2) = 4 := by
  have hcomm : ∀ σ τ : Equiv.Perm (Fin 2), σ * τ = τ * σ := by decide
  have huniv : commutingPermTuples 2 2 = Finset.univ := by ext π; simp [hcomm]
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm,
    Fintype.card_fin]
  norm_num

/-! ### Finite-index subgroups of `Fin ℓ → ℤ` -/

private lemma addSubgroup_finite_index_finite (ℓ d : ℕ) (hd : 1 ≤ d) :
    Finite {H : AddSubgroup (Fin ℓ → ℤ) // H.index = d} := by
  have : NeZero d := ⟨by omega⟩
  let modHom : (Fin ℓ → ℤ) →+ (Fin ℓ → ZMod d) :=
    { toFun := fun v i ↦ (v i : ZMod d)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  have hker_le : ∀ H : AddSubgroup (Fin ℓ → ℤ), H.index = d → modHom.ker ≤ H := by
    intro H hH v hv
    have hdvd : ∀ i, (d : ℤ) ∣ v i := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) d).mp (congrFun hv i)
    let w : Fin ℓ → ℤ := fun i ↦ v i / (d : ℤ)
    have hvw : v = d • w := by
      ext i; simp only [Pi.smul_apply, nsmul_eq_mul, w]; exact (Int.mul_ediv_cancel' (hdvd i)).symm
    rw [hvw, ← hH]
    exact H.nsmul_index_mem w
  have hinj : Function.Injective
      (fun H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = d} ↦ H.1.map modHom) := by
    intro H₁ H₂ hEq
    have hcomap := congrArg (AddSubgroup.comap modHom) hEq
    rw [AddSubgroup.comap_map_eq, AddSubgroup.comap_map_eq,
      sup_of_le_left (hker_le H₁.1 H₁.2), sup_of_le_left (hker_le H₂.1 H₂.2)] at hcomap
    exact Subtype.ext hcomap
  have hfin_sub : Finite (AddSubgroup (Fin ℓ → ZMod d)) :=
    Finite.of_injective (fun K : AddSubgroup (Fin ℓ → ZMod d) ↦ (K : Set (Fin ℓ → ZMod d)))
      SetLike.coe_injective
  exact Finite.of_injective _ hinj

private lemma natCard_addSubgroup_fin_one_index_eq (d : ℕ) :
    Nat.card {H : AddSubgroup (Fin 1 → ℤ) // H.index = d} = 1 := by
  let e : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.funUnique (Fin 1) ℤ
  let H₀ : AddSubgroup (Fin 1 → ℤ) :=
    (AddSubgroup.zmultiples (d : ℤ)).comap e.toAddMonoidHom
  have hH₀_idx : H₀.index = d := by
    rw [AddSubgroup.index_comap_of_surjective _ e.surjective, Int.index_zmultiples,
      Int.natAbs_natCast]
  have huniq : ∀ H : {H : AddSubgroup (Fin 1 → ℤ) // H.index = d}, H = ⟨H₀, hH₀_idx⟩ := by
    intro ⟨H, hH⟩
    apply Subtype.ext
    dsimp only
    let M : AddSubgroup ℤ := H.map e.toAddMonoidHom
    have hM_idx : M.index = d := hH ▸ AddSubgroup.index_map_equiv H e
    obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq M).mp inferInstance
    have ha_abs : a.natAbs = d := by rw [← hM_idx, ← ha, Int.index_zmultiples]
    have hM_eq : M = AddSubgroup.zmultiples (d : ℤ) := by
      rw [← ha, ← Int.zmultiples_natAbs, ha_abs]
    have hcomap : H = M.comap e.toAddMonoidHom := by
      rw [AddSubgroup.comap_map_eq, e.toAddMonoidHom.ker_eq_bot_iff.mpr e.injective, sup_bot_eq]
    rw [hcomap, hM_eq]
  have : Unique {H : AddSubgroup (Fin 1 → ℤ) // H.index = d} := ⟨⟨⟨H₀, hH₀_idx⟩⟩, huniq⟩
  exact Nat.card_unique

private def lastHom (ℓ : ℕ) : (Fin (ℓ + 1) → ℤ) →+ ℤ where
  toFun v := v (Fin.last ℓ)
  map_zero' := rfl
  map_add' _ _ := rfl

private def inlHom (ℓ : ℕ) : (Fin ℓ → ℤ) →+ (Fin (ℓ + 1) → ℤ) where
  toFun u := Fin.snoc u 0
  map_zero' := by ext i; cases i using Fin.lastCases <;> simp
  map_add' u v := by ext i; cases i using Fin.lastCases <;> simp

private lemma inlHom_range_eq_lastHom_ker (ℓ : ℕ) : (inlHom ℓ).range = (lastHom ℓ).ker := by
  ext v
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, inlHom, lastHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact ⟨by rintro ⟨u, rfl⟩; simp, fun hv ↦ ⟨Fin.init v, by rw [← hv, Fin.snoc_init_self]⟩⟩

private lemma lastHom_surjective (ℓ : ℕ) : Function.Surjective (lastHom ℓ) :=
  fun t ↦ ⟨Fin.snoc 0 t, by simp [lastHom]⟩

private lemma index_comap_inl_mul_map_last {ℓ : ℕ} (H : AddSubgroup (Fin (ℓ + 1) → ℤ)) :
    (H.comap (inlHom ℓ)).index * (H.map (lastHom ℓ)).index = H.index := by
  have h1 : (H.comap (inlHom ℓ)).index = H.relIndex (lastHom ℓ).ker := by
    rw [AddSubgroup.index_comap, inlHom_range_eq_lastHom_ker]
  have h2 : H.relIndex (lastHom ℓ).ker = H.relIndex (H ⊔ (lastHom ℓ).ker) := by
    rw [sup_comm]; exact (AddSubgroup.relIndex_sup_right (lastHom ℓ).ker H).symm
  have h3 : (H.map (lastHom ℓ)).index = (H ⊔ (lastHom ℓ).ker).index := by
    rw [AddSubgroup.index_map, (lastHom ℓ).range_eq_top_of_surjective (lastHom_surjective ℓ),
      AddSubgroup.index_top, mul_one]
  rw [h1, h2, h3, AddSubgroup.relIndex_mul_index le_sup_left]

private lemma map_last_eq_zmultiples {ℓ d : ℕ} (hd : 1 ≤ d)
    (H : AddSubgroup (Fin (ℓ + 1) → ℤ)) (hH : H.index = d) :
    H.map (lastHom ℓ) = AddSubgroup.zmultiples ((d / (H.comap (inlHom ℓ)).index : ℕ) : ℤ) := by
  have hmul : (H.comap (inlHom ℓ)).index * (H.map (lastHom ℓ)).index = d := by
    rw [index_comap_inl_mul_map_last, hH]
  have hk_pos : 0 < (H.comap (inlHom ℓ)).index := by
    rcases Nat.eq_zero_or_pos (H.comap (inlHom ℓ)).index with hk0 | hkpos
    · rw [hk0, zero_mul] at hmul; omega
    · exact hkpos
  have hm_eq : (H.map (lastHom ℓ)).index = d / (H.comap (inlHom ℓ)).index :=
    Nat.eq_div_of_mul_eq_right hk_pos.ne' hmul
  obtain ⟨a, ha⟩ :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (H.map (lastHom ℓ))).mp inferInstance
  have ha_abs : a.natAbs = d / (H.comap (inlHom ℓ)).index := by
    rw [← hm_eq, ← ha, Int.index_zmultiples]
  rw [← ha, ← Int.zmultiples_natAbs, ha_abs]

private noncomputable def subgroupFromData {ℓ : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (K : AddSubgroup (Fin ℓ → ℤ)) (q : (Fin ℓ → ℤ) ⧸ K) :
    AddSubgroup (Fin (ℓ + 1) → ℤ) where
  carrier := {v | (m : ℤ) ∣ v (Fin.last ℓ) ∧
    (QuotientAddGroup.mk (Fin.init v) : (Fin ℓ → ℤ) ⧸ K) = (v (Fin.last ℓ) / (m : ℤ)) • q}
  zero_mem' := by simp [show Fin.init (0 : Fin (ℓ + 1) → ℤ) = 0 from rfl]
  add_mem' {a b} ha hb := by
    rcases ha with ⟨⟨ka, hka⟩, hqa⟩; rcases hb with ⟨⟨kb, hkb⟩, hqb⟩
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    refine ⟨⟨ka + kb, by rw [Pi.add_apply, hka, hkb, mul_add]⟩, ?_⟩
    have ha_div : a (Fin.last ℓ) / (m : ℤ) = ka := by rw [hka, Int.mul_ediv_cancel_left _ hm0]
    have hb_div : b (Fin.last ℓ) / (m : ℤ) = kb := by rw [hkb, Int.mul_ediv_cancel_left _ hm0]
    have hab_div : (a + b) (Fin.last ℓ) / (m : ℤ) = ka + kb := by
      rw [Pi.add_apply, hka, hkb, ← mul_add, Int.mul_ediv_cancel_left _ hm0]
    rw [hab_div, add_zsmul, ← ha_div, ← hb_div, ← hqa, ← hqb]
    rfl
  neg_mem' {a} ha := by
    rcases ha with ⟨⟨ka, hka⟩, hqa⟩
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    refine ⟨⟨-ka, by rw [Pi.neg_apply, hka, mul_neg]⟩, ?_⟩
    have ha_div : a (Fin.last ℓ) / (m : ℤ) = ka := by rw [hka, Int.mul_ediv_cancel_left _ hm0]
    have hna_div : (-a) (Fin.last ℓ) / (m : ℤ) = -ka := by
      rw [Pi.neg_apply, hka, ← mul_neg, Int.mul_ediv_cancel_left _ hm0]
    rw [hna_div, neg_zsmul, ← ha_div, ← hqa]
    rfl

private lemma mem_subgroupFromData {ℓ : ℕ} {m : ℕ} {hm : 1 ≤ m}
    {K : AddSubgroup (Fin ℓ → ℤ)} {q : (Fin ℓ → ℤ) ⧸ K} {v : Fin (ℓ + 1) → ℤ} :
    v ∈ subgroupFromData m hm K q ↔
      (m : ℤ) ∣ v (Fin.last ℓ) ∧
        (QuotientAddGroup.mk (Fin.init v) : (Fin ℓ → ℤ) ⧸ K) =
          (v (Fin.last ℓ) / (m : ℤ)) • q :=
  Iff.rfl

private lemma index_subgroupFromData {ℓ : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (K : AddSubgroup (Fin ℓ → ℤ)) (q : (Fin ℓ → ℤ) ⧸ K) :
    (subgroupFromData m hm K q).index = K.index * m := by
  have : NeZero m := ⟨by omega⟩
  let H := subgroupFromData m hm K q
  let ψ : (Fin (ℓ + 1) → ℤ) → ((Fin ℓ → ℤ) ⧸ K) × ZMod m :=
    fun v ↦ (QuotientAddGroup.mk (Fin.init v) - (v (Fin.last ℓ) / (m : ℤ)) • q,
      (v (Fin.last ℓ) : ZMod m))
  have hm0 : (m : ℤ) ≠ 0 := by positivity
  have hrel : ∀ v₁ v₂, QuotientAddGroup.leftRel H v₁ v₂ ↔ ψ v₁ = ψ v₂ := by
    intro v₁ v₂
    rw [QuotientAddGroup.leftRel_apply, mem_subgroupFromData]
    simp only [Prod.mk.injEq, ψ, Pi.add_apply, Pi.neg_apply]
    have hinit : Fin.init (-v₁ + v₂) = Fin.init v₂ - Fin.init v₁ := by
      ext i; simp [Fin.init, sub_eq_neg_add]
    have hstep : ∀ k : ℤ, -v₁ (Fin.last ℓ) + v₂ (Fin.last ℓ) = (m : ℤ) * k →
        (-v₁ (Fin.last ℓ) + v₂ (Fin.last ℓ)) / (m : ℤ) = k ∧
          v₂ (Fin.last ℓ) / (m : ℤ) = v₁ (Fin.last ℓ) / (m : ℤ) + k ∧
          (v₁ (Fin.last ℓ) : ZMod m) = (v₂ (Fin.last ℓ) : ZMod m) := fun k hk ↦ by
      have hv2 : v₂ (Fin.last ℓ) = v₁ (Fin.last ℓ) + (m : ℤ) * k := by linarith
      refine ⟨by rw [hk, Int.mul_ediv_cancel_left _ hm0],
        by rw [hv2, mul_comm (m : ℤ) k, Int.add_mul_ediv_right _ _ hm0],
        by rw [hv2, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          add_zero]⟩
    constructor
    · rintro ⟨⟨k, hk⟩, hq⟩
      obtain ⟨hdiv_sub, hdiv2, hz⟩ := hstep k hk
      rw [hinit, hdiv_sub] at hq
      have hq' : QuotientAddGroup.mk (Fin.init v₂) - QuotientAddGroup.mk (Fin.init v₁) = k • q :=
        hq
      refine ⟨?_, hz⟩; rw [hdiv2, add_zsmul, ← hq']; abel
    · rintro ⟨hq, hz⟩
      have hdvd : (m : ℤ) ∣ -v₁ (Fin.last ℓ) + v₂ (Fin.last ℓ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_neg, hz, neg_add_cancel]
      rcases hdvd with ⟨k, hk⟩
      obtain ⟨hdiv_sub, hdiv2, _⟩ := hstep k hk
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [hinit, hdiv_sub]
      change QuotientAddGroup.mk (Fin.init v₂) - QuotientAddGroup.mk (Fin.init v₁) = k • q
      rw [hdiv2, add_zsmul] at hq
      calc
        QuotientAddGroup.mk (Fin.init v₂) - QuotientAddGroup.mk (Fin.init v₁) =
            (QuotientAddGroup.mk (Fin.init v₂) - ((v₁ (Fin.last ℓ) / (m : ℤ)) • q + k • q)) +
              k • q - (QuotientAddGroup.mk (Fin.init v₁) - (v₁ (Fin.last ℓ) / (m : ℤ)) • q) := by
          abel
        _ = k • q := by rw [← hq]; abel
  let f : (Fin (ℓ + 1) → ℤ) ⧸ H → ((Fin ℓ → ℤ) ⧸ K) × ZMod m :=
    Quotient.lift ψ fun v₁ v₂ h ↦ (hrel v₁ v₂).mp h
  have hf_inj : Function.Injective f :=
    Quotient.ind₂ fun v₁ v₂ h ↦ Quotient.sound ((hrel v₁ v₂).mpr h)
  have hf_surj : Function.Surjective f := fun ⟨r, z⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective r
    have ht_div : (z.val : ℤ) / (m : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast z.val_lt)
    refine ⟨QuotientAddGroup.mk (Fin.snoc x (z.val : ℤ)), ?_⟩
    simp only [f, Quotient.lift_mk, ψ, Fin.init_snoc, Fin.snoc_last]
    rw [ht_div, zero_zsmul, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [AddSubgroup.index, Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
    Nat.card_zmod]; rfl

private noncomputable def addSubgroupIndexEquiv (ℓ d : ℕ) (hd : 1 ≤ d) :
    {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d} ≃
      Σ (j : d.divisors) (K : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j.1}),
        ((Fin ℓ → ℤ) ⧸ K.1) := by
  classical
  have hdiv_mem : ∀ H : {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d},
      (H.1.comap (inlHom ℓ)).index ∈ d.divisors := fun H ↦
    Nat.mem_divisors.mpr ⟨⟨(H.1.map (lastHom ℓ)).index, by
      rw [index_comap_inl_mul_map_last, H.2]⟩, by omega⟩
  have hexists : ∀ H : {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d},
      ∃ u : Fin ℓ → ℤ, Fin.snoc u ((d / (H.1.comap (inlHom ℓ)).index : ℕ) : ℤ) ∈ H.1 := fun H ↦ by
    have hm_mem : ((d / (H.1.comap (inlHom ℓ)).index : ℕ) : ℤ) ∈ H.1.map (lastHom ℓ) := by
      rw [map_last_eq_zmultiples hd H.1 H.2]; exact AddSubgroup.mem_zmultiples _
    rcases hm_mem with ⟨v, hv, hv_last⟩
    exact ⟨Fin.init v, by change v (Fin.last ℓ) = _ at hv_last; rwa [← hv_last, Fin.snoc_init_self]⟩
  let toFun : {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d} →
      Σ (j : d.divisors) (K : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j.1}),
        ((Fin ℓ → ℤ) ⧸ K.1) := fun H ↦
    ⟨⟨(H.1.comap (inlHom ℓ)).index, hdiv_mem H⟩, ⟨H.1.comap (inlHom ℓ), rfl⟩,
      QuotientAddGroup.mk (Classical.choose (hexists H))⟩
  let invFun : (Σ (j : d.divisors) (K : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j.1}),
      ((Fin ℓ → ℤ) ⧸ K.1)) → {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d} := fun ⟨j, K, q⟩ ↦
    ⟨subgroupFromData (d / j.1) (Nat.div_pos (Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_divisors j.2)) (Nat.pos_of_mem_divisors j.2)) K.1 q, by
      rw [index_subgroupFromData, K.2, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors j.2)]⟩
  have hq_unique : ∀ (H : {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d}) (u : Fin ℓ → ℤ),
      Fin.snoc u ((d / (H.1.comap (inlHom ℓ)).index : ℕ) : ℤ) ∈ H.1 →
      (QuotientAddGroup.mk u : (Fin ℓ → ℤ) ⧸ H.1.comap (inlHom ℓ)) =
        QuotientAddGroup.mk (Classical.choose (hexists H)) := fun H u hu ↦ by
    rw [QuotientAddGroup.eq]
    let u₀ : Fin ℓ → ℤ := Classical.choose (hexists H)
    have hdiff : inlHom ℓ (-u + u₀) =
        -Fin.snoc u ((d / (H.1.comap (inlHom ℓ)).index : ℕ) : ℤ) +
          Fin.snoc u₀ ((d / (H.1.comap (inlHom ℓ)).index : ℕ) : ℤ) := by
      ext i; cases i using Fin.lastCases <;> simp [inlHom]
    change inlHom ℓ (-u + u₀) ∈ H.1; rw [hdiff]
    exact H.1.add_mem (H.1.neg_mem hu) (Classical.choose_spec (hexists H))
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro H; apply Subtype.ext; ext v
    let K := H.1.comap (inlHom ℓ); let m := d / K.index
    let u₀ : Fin ℓ → ℤ := Classical.choose (hexists H)
    have hu₀ : Fin.snoc u₀ (m : ℤ) ∈ H.1 := Classical.choose_spec (hexists H)
    have hm_pos : 1 ≤ m := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (hdiv_mem H)))
      (Nat.pos_of_mem_divisors (hdiv_mem H))
    change v ∈ subgroupFromData m hm_pos K (QuotientAddGroup.mk u₀) ↔ v ∈ H.1
    rw [mem_subgroupFromData]
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    have hku : ∀ k : ℤ, Fin.snoc (α := fun _ ↦ ℤ) (k • u₀) ((m : ℤ) * k) ∈ H.1 := fun k ↦ by
      have : k • Fin.snoc (α := fun _ ↦ ℤ) u₀ (m : ℤ) =
          Fin.snoc (α := fun _ ↦ ℤ) (k • u₀) ((m : ℤ) * k) := by
        ext i; cases i using Fin.lastCases <;> simp [mul_comm]
      rw [← this]; exact H.1.zsmul_mem hu₀ k
    have hv_eq : ∀ k : ℤ, v (Fin.last ℓ) = (m : ℤ) * k →
        v = Fin.snoc (α := fun _ ↦ ℤ) (k • u₀) ((m : ℤ) * k) +
          inlHom ℓ (-(k • u₀) + Fin.init v) := fun k hk ↦ by
      ext i; cases i using Fin.lastCases <;> simp [inlHom, hk, Fin.init]
    constructor
    · rintro ⟨⟨k, hk⟩, hq⟩
      have hdiv : v (Fin.last ℓ) / (m : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hm0]
      rw [eq_comm, hdiv, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hq
      rw [hv_eq k hk]
      exact H.1.add_mem (hku k) (show inlHom ℓ (-(k • u₀) + Fin.init v) ∈ H.1 from hq)
    · intro hv
      have hv_last : v (Fin.last ℓ) ∈ H.1.map (lastHom ℓ) := ⟨v, hv, rfl⟩
      rw [map_last_eq_zmultiples hd H.1 H.2, AddSubgroup.mem_zmultiples_iff] at hv_last
      rcases hv_last with ⟨k, hk⟩
      have hk' : v (Fin.last ℓ) = (m : ℤ) * k := by rw [← hk, smul_eq_mul, mul_comm]
      refine ⟨⟨k, hk'⟩, ?_⟩
      have hdiv : v (Fin.last ℓ) / (m : ℤ) = k := by rw [hk', Int.mul_ediv_cancel_left _ hm0]
      rw [eq_comm, hdiv, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq]
      have hdiff : inlHom ℓ (-(k • u₀) + Fin.init v) =
          -Fin.snoc (α := fun _ ↦ ℤ) (k • u₀) ((m : ℤ) * k) + v := by
        ext i; cases i using Fin.lastCases <;> simp [inlHom, hk', Fin.init]
      change -(k • u₀) + Fin.init v ∈ K
      rw [show K = H.1.comap (inlHom ℓ) from rfl, AddSubgroup.mem_comap, hdiff]
      exact H.1.add_mem (H.1.neg_mem (hku k)) hv
  · rintro ⟨⟨j, hj⟩, ⟨K, hK⟩, q⟩
    have hm_pos : 1 ≤ d / j := Nat.div_pos
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hj)) (Nat.pos_of_mem_divisors hj)
    let H' := subgroupFromData (d / j) hm_pos K q
    have hK_eq : H'.comap (inlHom ℓ) = K := by
      ext u; simp [H', inlHom, mem_subgroupFromData, QuotientAddGroup.eq_zero_iff]
    have hIdx_eq : (H'.comap (inlHom ℓ)).index = j := by rw [hK_eq, hK]
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hu_mem : Fin.snoc u ((d / (H'.comap (inlHom ℓ)).index : ℕ) : ℤ) ∈ H' := by
      rw [hIdx_eq, mem_subgroupFromData]
      have hm0 : ((d / j : ℕ) : ℤ) ≠ 0 := by positivity
      refine ⟨by simp, ?_⟩; rw [Fin.init_snoc, Fin.snoc_last, Int.ediv_self hm0, one_zsmul]
    have hq_eq : (QuotientAddGroup.mk (Classical.choose (hexists (invFun ⟨⟨j, hj⟩, ⟨K, hK⟩,
        QuotientAddGroup.mk u⟩))) : (Fin ℓ → ℤ) ⧸ H'.comap (inlHom ℓ)) =
        QuotientAddGroup.mk u := (hq_unique _ u hu_mem).symm
    have h_sigma : ∀ (j₁ j₂ : d.divisors) (hj_eq : j₁ = j₂)
        (K₁ : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j₁.1})
        (K₂ : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j₂.1}) (hK_eq : K₁.1 = K₂.1)
        (q₁ : (Fin ℓ → ℤ) ⧸ K₁.1) (q₂ : (Fin ℓ → ℤ) ⧸ K₂.1)
        (hqx : ∃ x : Fin ℓ → ℤ, q₁ = QuotientAddGroup.mk x ∧ q₂ = QuotientAddGroup.mk x),
        (⟨j₁, K₁, q₁⟩ : Σ (j : d.divisors) (K : {K : AddSubgroup (Fin ℓ → ℤ) // K.index = j.1}),
          ((Fin ℓ → ℤ) ⧸ K.1)) = ⟨j₂, K₂, q₂⟩ := by
      rintro j₁ j₂ rfl ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ hK_eq q₁ q₂ ⟨x, rfl, rfl⟩
      dsimp only at hK_eq; subst hK_eq; rfl
    refine h_sigma _ _ (Subtype.ext hIdx_eq) _ _ hK_eq _ _ ⟨u, hq_eq, rfl⟩

private lemma natCard_addSubgroup_index_succ_eq (ℓ d : ℕ) (hd : 1 ≤ d) :
    Nat.card {H : AddSubgroup (Fin (ℓ + 1) → ℤ) // H.index = d} = iteratedDivisorSum ℓ d := by
  induction ℓ generalizing d with
  | zero => rw [iteratedDivisorSum_zero_left]; exact natCard_addSubgroup_fin_one_index_eq d
  | succ ℓ ih =>
    have hcongr := Nat.card_congr (addSubgroupIndexEquiv (ℓ + 1) d hd)
    have hfin_K : ∀ j : d.divisors, Finite {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1} :=
      fun j ↦ addSubgroup_finite_index_finite (ℓ + 1) j.1 (Nat.pos_of_mem_divisors j.2)
    have hfin_Q : ∀ (j : d.divisors) (K : {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1}),
        Finite ((Fin (ℓ + 1) → ℤ) ⧸ K.1) := fun j K ↦
      (AddSubgroup.fintypeOfIndexNeZero
        (by rw [K.2]; exact (Nat.pos_of_mem_divisors j.2).ne')).finite
    have hfin_inner : ∀ j : d.divisors,
        Finite (Σ K : {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1},
          (Fin (ℓ + 1) → ℤ) ⧸ K.1) := by
      intro j; have := hfin_K j; have := fun K ↦ hfin_Q j K; exact inferInstance
    rw [hcongr, @Nat.card_sigma _ _ inferInstance hfin_inner]
    have hsum :
        ∑ j : d.divisors, Nat.card (Σ K : {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1},
            (Fin (ℓ + 1) → ℤ) ⧸ K.1) =
          ∑ j : d.divisors, j.1 * iteratedDivisorSum ℓ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := Fintype.ofFinite {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1}
      rw [@Nat.card_sigma _ _ this (hfin_Q j)]
      have hconst : ∀ K : {K : AddSubgroup (Fin (ℓ + 1) → ℤ) // K.index = j.1},
          Nat.card ((Fin (ℓ + 1) → ℤ) ⧸ K.1) = j.1 := fun K ↦ K.2
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        ih j.1 (Nat.pos_of_mem_divisors j.2), mul_comm]
    rw [hsum, Finset.sum_coe_sort d.divisors (fun j ↦ j * iteratedDivisorSum ℓ j),
      iteratedDivisorSum_succ]

/-- For `1 ≤ ℓ` and `1 ≤ d`, the number of index-`d` subgroups of `Fin ℓ → ℤ` equals
`iteratedDivisorSum (ℓ - 1) d`. -/
theorem natCard_addSubgroup_index_eq {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) :
    Nat.card {H : AddSubgroup (Fin ℓ → ℤ) // H.index = d} = iteratedDivisorSum (ℓ - 1) d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simpa using natCard_addSubgroup_index_succ_eq k d hd

/-! ### Action of commuting tuples and counting transitive commuting tuples -/

private def commTupleEval {G : Type*} [Group G] :
    ∀ {ℓ : ℕ}, (Fin ℓ → G) → (Fin ℓ → ℤ) → G
  | 0, _, _ => 1
  | _ + 1, σ, v => σ 0 ^ v 0 * commTupleEval (fun i ↦ σ i.succ) (fun i ↦ v i.succ)

private lemma commTupleEval_zero {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} (σ : Fin ℓ → G), commTupleEval σ 0 = 1
  | 0, _ => rfl
  | _ + 1, σ => by
    change σ 0 ^ (0 : ℤ) * commTupleEval (fun i ↦ σ i.succ) 0 = 1
    rw [zpow_zero, one_mul, commTupleEval_zero]

private lemma commTupleEval_commute {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} {g : G} (σ : Fin ℓ → G) (v : Fin ℓ → ℤ),
      (∀ i, Commute g (σ i)) → Commute g (commTupleEval σ v)
  | 0, _, _, _, _ => Commute.one_right _
  | _ + 1, g, σ, v, h => by
    dsimp [commTupleEval]
    exact ((h 0).zpow_right (v 0)).mul_right
      (commTupleEval_commute (fun i ↦ σ i.succ) (fun i ↦ v i.succ) (fun i ↦ h i.succ))

private lemma commTupleEval_add {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} (σ : Fin ℓ → G), (∀ i j, σ i * σ j = σ j * σ i) →
      ∀ u v : Fin ℓ → ℤ, commTupleEval σ (u + v) = commTupleEval σ u * commTupleEval σ v
  | 0, _, _, _, _ => by simp [commTupleEval]
  | _ + 1, σ, hcomm, u, v => by
    dsimp [commTupleEval]
    have hadd : σ 0 ^ (u 0 + v 0) = σ 0 ^ u 0 * σ 0 ^ v 0 := zpow_add (σ 0) (u 0) (v 0)
    have hih : commTupleEval (fun i ↦ σ i.succ) (fun i ↦ u i.succ + v i.succ) =
        commTupleEval (fun i ↦ σ i.succ) (fun i ↦ u i.succ) *
          commTupleEval (fun i ↦ σ i.succ) (fun i ↦ v i.succ) :=
      commTupleEval_add (fun i ↦ σ i.succ) (fun i j ↦ hcomm i.succ j.succ)
        (fun i ↦ u i.succ) (fun i ↦ v i.succ)
    have hcm : Commute (σ 0 ^ v 0) (commTupleEval (fun i ↦ σ i.succ) (fun i ↦ u i.succ)) :=
      commTupleEval_commute (fun i ↦ σ i.succ) (fun i ↦ u i.succ) fun i ↦
        Commute.zpow_left (hcomm 0 i.succ) (v 0)
    rw [hadd, hih, mul_assoc, ← mul_assoc (σ 0 ^ v 0), hcm.eq, mul_assoc, mul_assoc]

private lemma commTupleEval_single {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} (σ : Fin ℓ → G) (i : Fin ℓ),
      commTupleEval σ (Pi.single i (1 : ℤ)) = σ i
  | 0, _, i => Fin.elim0 i
  | ℓ + 1, σ, i => by
    refine Fin.cases ?_ ?_ i
    · dsimp [commTupleEval]
      have hz : (fun j : Fin ℓ ↦ Pi.single (M := fun _ ↦ ℤ) (0 : Fin (ℓ + 1)) 1 j.succ) = 0 := by
        ext j; simp
      rw [Pi.single_eq_same, zpow_one, hz, commTupleEval_zero, mul_one]
    · intro j
      dsimp [commTupleEval]
      have hsingle : (fun k : Fin ℓ ↦ Pi.single (M := fun _ ↦ ℤ) j.succ 1 k.succ) =
          Pi.single (M := fun _ ↦ ℤ) j 1 := by
        ext k; simp [Pi.single_apply]
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, zpow_zero, one_mul, hsingle,
        commTupleEval_single]

private lemma commTupleEval_mem_closure {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} (σ : Fin ℓ → G) (v : Fin ℓ → ℤ),
      commTupleEval σ v ∈ Subgroup.closure (Set.range σ)
  | 0, _, _ => Subgroup.one_mem _
  | _ + 1, σ, v => Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (⟨0, rfl⟩ : σ 0 ∈ Set.range σ)) (v 0))
      (Subgroup.closure_mono (Set.range_comp_subset_range Fin.succ σ)
        (commTupleEval_mem_closure (fun i ↦ σ i.succ) (fun i ↦ v i.succ)))

private def commTupleHom {G : Type*} [Group G] {ℓ : ℕ} (σ : Fin ℓ → G)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i) : Multiplicative (Fin ℓ → ℤ) →* G where
  toFun v := commTupleEval σ v.toAdd
  map_one' := commTupleEval_zero σ
  map_mul' u v := commTupleEval_add σ hcomm u.toAdd v.toAdd

private lemma commTupleHom_range {G : Type*} [Group G] {ℓ : ℕ} (σ : Fin ℓ → G)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i) :
    (commTupleHom σ hcomm).range = Subgroup.closure (Set.range σ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩; exact commTupleEval_mem_closure σ v.toAdd
  · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd (Pi.single i 1), commTupleEval_single σ i⟩

private lemma commTupleHom_apply_single {G : Type*} [Group G] {ℓ : ℕ} (σ : Fin ℓ → G)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i) (i : Fin ℓ) :
    commTupleHom σ hcomm (Multiplicative.ofAdd (Pi.single i 1)) = σ i :=
  commTupleEval_single σ i

private lemma commTupleHom_eq_of_single {G : Type*} [Group G] :
    ∀ {ℓ : ℕ} (σ : Fin ℓ → G) (hcomm : ∀ i j, σ i * σ j = σ j * σ i)
      (ψ : Multiplicative (Fin ℓ → ℤ) →* G),
      (∀ i, ψ (Multiplicative.ofAdd (Pi.single i 1)) = σ i) →
      ψ = commTupleHom σ hcomm
  | 0, σ, hcomm, ψ, _ => MonoidHom.ext fun v ↦ by
    have hv : v = 1 := Subsingleton.elim _ _
    rw [hv, map_one, map_one]
  | ℓ + 1, σ, hcomm, ψ, hsingle => MonoidHom.ext fun v ↦ by
    let consHom : (Fin ℓ → ℤ) →+ (Fin (ℓ + 1) → ℤ) :=
      { toFun := Fin.cons (α := fun _ ↦ ℤ) 0
        map_zero' := by ext i; cases i using Fin.cases <;> simp
        map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp }
    let ψ' : Multiplicative (Fin ℓ → ℤ) →* G :=
      ψ.comp (AddMonoidHom.toMultiplicative consHom)
    have hψ' : ∀ i, ψ' (Multiplicative.ofAdd (Pi.single i 1)) = σ i.succ := fun i ↦ by
      have hs : consHom (Pi.single i 1) = Pi.single i.succ 1 := by
        ext j; cases j using Fin.cases <;> simp [consHom, Pi.single_apply]
      change ψ (Multiplicative.ofAdd (consHom (Pi.single i 1))) = σ i.succ
      rw [hs, hsingle i.succ]
    have hih := commTupleHom_eq_of_single (fun i ↦ σ i.succ)
      (fun i j ↦ hcomm i.succ j.succ) ψ' hψ'
    have hv_split : v.toAdd =
        (v.toAdd 0) • Pi.single (M := fun _ ↦ ℤ) 0 1 + consHom (fun i ↦ v.toAdd i.succ) := by
      ext j; cases j using Fin.cases <;> simp [consHom]
    have hmv : v = (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℤ) 0 1)) ^ v.toAdd 0 *
        Multiplicative.ofAdd (consHom (fun i ↦ v.toAdd i.succ)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, ← hv_split]
    rw [hmv, map_mul, map_zpow, hsingle 0, map_mul, map_zpow, commTupleHom_apply_single]
    have htail := DFunLike.congr_fun hih (Multiplicative.ofAdd (fun i ↦ v.toAdd i.succ))
    dsimp [ψ'] at htail
    rw [htail]
    change σ 0 ^ v.toAdd 0 *
        commTupleEval (fun i ↦ σ i.succ) (fun i ↦ v.toAdd i.succ) =
      σ 0 ^ v.toAdd 0 *
        (σ 0 ^ (consHom (fun i ↦ v.toAdd i.succ) 0) *
          commTupleEval (fun i ↦ σ i.succ) (fun i ↦ consHom (fun j ↦ v.toAdd j.succ) i.succ))
    simp [consHom]

private def tupleStabilizer {ℓ : ℕ} {α : Type*} (σ : Fin ℓ → Equiv.Perm α)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i) (a₀ : α) : AddSubgroup (Fin ℓ → ℤ) where
  carrier := {v | commTupleHom σ hcomm (Multiplicative.ofAdd v) a₀ = a₀}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change commTupleHom σ hcomm (Multiplicative.ofAdd (u + v)) a₀ = a₀
    rw [ofAdd_add, map_mul, Equiv.Perm.mul_apply, hv, hu]
  neg_mem' {u} hu := by
    change commTupleHom σ hcomm (Multiplicative.ofAdd (-u)) a₀ = a₀
    rw [ofAdd_neg, map_inv, Equiv.Perm.inv_def]
    exact (Equiv.symm_apply_eq _).mpr hu.symm

private noncomputable def tupleOrbitEquiv {ℓ : ℕ} {α : Type*} (σ : Fin ℓ → Equiv.Perm α)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i)
    (htrans : MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α) (a₀ : α) :
    (Fin ℓ → ℤ) ⧸ tupleStabilizer σ hcomm a₀ ≃ α := by
  let φ := commTupleHom σ hcomm
  let H := tupleStabilizer σ hcomm a₀
  have hrel : ∀ u v : Fin ℓ → ℤ,
      QuotientAddGroup.leftRel H u v ↔
        φ (Multiplicative.ofAdd u) a₀ = φ (Multiplicative.ofAdd v) a₀ := by
    intro u v
    rw [QuotientAddGroup.leftRel_apply]
    change φ (Multiplicative.ofAdd (-u + v)) a₀ = a₀ ↔
      φ (Multiplicative.ofAdd u) a₀ = φ (Multiplicative.ofAdd v) a₀
    rw [ofAdd_add, ofAdd_neg, map_mul, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  let orb : (Fin ℓ → ℤ) ⧸ H → α :=
    Quotient.lift (fun v ↦ φ (Multiplicative.ofAdd v) a₀) fun u v h ↦ (hrel u v).mp h
  have horb_inj : Function.Injective orb :=
    Quotient.ind₂ fun u v h ↦ Quotient.sound ((hrel u v).mpr h)
  have horb_surj : Function.Surjective orb := fun x ↦ by
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans.exists_smul_eq a₀ x
    rw [← commTupleHom_range σ hcomm] at hg
    rcases hg with ⟨v, rfl⟩
    exact ⟨QuotientAddGroup.mk v.toAdd, hgx⟩
  exact Equiv.ofBijective orb ⟨horb_inj, horb_surj⟩

private lemma tupleOrbitEquiv_mk {ℓ : ℕ} {α : Type*} (σ : Fin ℓ → Equiv.Perm α)
    (hcomm : ∀ i j, σ i * σ j = σ j * σ i)
    (htrans : MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α) (a₀ : α)
    (v : Fin ℓ → ℤ) :
    tupleOrbitEquiv σ hcomm htrans a₀ (QuotientAddGroup.mk v) =
      commTupleHom σ hcomm (Multiplicative.ofAdd v) a₀ :=
  rfl

private noncomputable def extendQuotEquiv {ℓ : ℕ} {H : AddSubgroup (Fin ℓ → ℤ)} {α : Type*}
    (a₀ : α) (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) :
    (Fin ℓ → ℤ) ⧸ H ≃ α := by
  classical
  exact
    { toFun := fun q ↦ if h : q = 0 then a₀ else (β ⟨q, h⟩).1
      invFun := fun x ↦ if h : x = a₀ then 0 else (β.symm ⟨x, h⟩).1
      left_inv := fun q ↦ by by_cases h : q = 0 <;> simp [h, (β ⟨q, _⟩).2]
      right_inv := fun x ↦ by by_cases h : x = a₀ <;> simp [h, (β.symm ⟨x, _⟩).2] }

private lemma extendQuotEquiv_zero {ℓ : ℕ} {H : AddSubgroup (Fin ℓ → ℤ)} {α : Type*} (a₀ : α)
    (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) :
    extendQuotEquiv a₀ β 0 = a₀ := by simp [extendQuotEquiv]

private lemma extendQuotEquiv_of_ne {ℓ : ℕ} {H : AddSubgroup (Fin ℓ → ℤ)} {α : Type*} (a₀ : α)
    (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀})
    {q : (Fin ℓ → ℤ) ⧸ H} (hq : q ≠ 0) :
    extendQuotEquiv a₀ β q = (β ⟨q, hq⟩).1 := by simp [extendQuotEquiv, hq]

private noncomputable def tupleFromQuotData {ℓ : ℕ} {α : Type*} {H : AddSubgroup (Fin ℓ → ℤ)}
    (a₀ : α) (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) :
    Fin ℓ → Equiv.Perm α := fun i ↦
  (extendQuotEquiv a₀ β).permCongrHom (Equiv.addLeft (QuotientAddGroup.mk (Pi.single i (1 : ℤ))))

private lemma tupleFromQuotData_comm {ℓ : ℕ} {α : Type*} {H : AddSubgroup (Fin ℓ → ℤ)}
    (a₀ : α) (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) :
    ∀ i j, tupleFromQuotData a₀ β i * tupleFromQuotData a₀ β j =
      tupleFromQuotData a₀ β j * tupleFromQuotData a₀ β i := fun i j ↦ by
  simp only [tupleFromQuotData, ← map_mul]; congr 1; ext q; simp [Equiv.addLeft, add_left_comm]

private lemma commTupleHom_tupleFromQuotData {ℓ : ℕ} {α : Type*} {H : AddSubgroup (Fin ℓ → ℤ)}
    (a₀ : α) (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) (v : Fin ℓ → ℤ) :
    commTupleHom (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)
        (Multiplicative.ofAdd v) =
      (extendQuotEquiv a₀ β).permCongrHom (Equiv.addLeft (QuotientAddGroup.mk v)) := by
  let ψ : Multiplicative (Fin ℓ → ℤ) →* Equiv.Perm α :=
    { toFun := fun w ↦
        (extendQuotEquiv a₀ β).permCongrHom (Equiv.addLeft (QuotientAddGroup.mk w.toAdd))
      map_one' := by ext x; simp
      map_mul' := fun u w ↦ by
        simp only [toAdd_mul, QuotientAddGroup.mk_add, ← map_mul]
        congr 1; ext q; simp [Equiv.addLeft, add_assoc] }
  exact (DFunLike.congr_fun (commTupleHom_eq_of_single (tupleFromQuotData a₀ β)
    (tupleFromQuotData_comm a₀ β) ψ (fun _ ↦ rfl)) (Multiplicative.ofAdd v)).symm

private lemma tupleFromQuotData_trans {ℓ : ℕ} {α : Type*} {H : AddSubgroup (Fin ℓ → ℤ)}
    (a₀ : α) (β : {q : (Fin ℓ → ℤ) ⧸ H // q ≠ 0} ≃ {x : α // x ≠ a₀}) :
    MulAction.IsPretransitive (Subgroup.closure (Set.range (tupleFromQuotData a₀ β))) α := by
  rw [MulAction.isPretransitive_iff_base a₀]; intro x
  let e := extendQuotEquiv a₀ β
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (e.symm x)
  refine ⟨⟨commTupleHom (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)
      (Multiplicative.ofAdd v), ?_⟩, ?_⟩
  · rw [← commTupleHom_range (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)]
    exact ⟨Multiplicative.ofAdd v, rfl⟩
  · change commTupleHom (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)
        (Multiplicative.ofAdd v) a₀ = x
    rw [commTupleHom_tupleFromQuotData]
    simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.coe_addLeft]
    have h0 : e.symm a₀ = 0 := e.symm_apply_eq.mpr (extendQuotEquiv_zero a₀ β).symm
    rw [h0, add_zero, hv, e.apply_symm_apply]

private noncomputable def transitiveTupleEquiv (ℓ : ℕ) {α : Type*} [Fintype α] (a₀ : α) :
    {σ : Fin ℓ → Equiv.Perm α //
      (∀ i j, σ i * σ j = σ j * σ i) ∧
        MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α} ≃
      Σ (H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α}),
        ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀}) := by
  let toFun : {σ : Fin ℓ → Equiv.Perm α //
      (∀ i j, σ i * σ j = σ j * σ i) ∧
        MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α} →
      Σ (H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α}),
        ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀}) := by
    rintro ⟨σ, hcomm, htrans⟩
    let H := tupleStabilizer σ hcomm a₀
    let e := tupleOrbitEquiv σ hcomm htrans a₀
    have hH_idx : H.index = Fintype.card α := by
      rw [AddSubgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card]
    have he0 : e 0 = a₀ := by
      change e (QuotientAddGroup.mk 0) = a₀; rw [tupleOrbitEquiv_mk]; simp
    exact ⟨⟨H, hH_idx⟩,
      { toFun := fun q ↦ ⟨e q.1, fun h ↦ q.2 (e.injective (h.trans he0.symm))⟩
        invFun := fun x ↦ ⟨e.symm x.1, fun h ↦
          x.2 (by have h' := congrArg e h; rwa [e.apply_symm_apply, he0] at h')⟩
        left_inv := fun q ↦ Subtype.ext (e.symm_apply_apply q.1)
        right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1) }⟩
  let invFun : (Σ (H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α}),
      ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀})) →
      {σ : Fin ℓ → Equiv.Perm α //
        (∀ i j, σ i * σ j = σ j * σ i) ∧
          MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α} :=
    fun ⟨H, β⟩ ↦ ⟨tupleFromQuotData a₀ β, tupleFromQuotData_comm a₀ β, tupleFromQuotData_trans a₀ β⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨σ, hcomm, htrans⟩
    apply Subtype.ext; ext i x
    dsimp only [toFun, invFun, tupleFromQuotData, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.coe_addLeft]
    let e := tupleOrbitEquiv σ hcomm htrans a₀
    have he_ext : ∀ q, extendQuotEquiv a₀ (toFun ⟨σ, hcomm, htrans⟩).2 q = e q := fun q ↦ by
      by_cases hq : q = 0
      · subst hq; rw [extendQuotEquiv_zero]
        rw [show (0 : (Fin ℓ → ℤ) ⧸ tupleStabilizer σ hcomm a₀) = QuotientAddGroup.mk 0 from rfl,
          tupleOrbitEquiv_mk]; simp
      · exact extendQuotEquiv_of_ne a₀ _ hq
    have he_symm : ∀ y, (extendQuotEquiv a₀ (toFun ⟨σ, hcomm, htrans⟩).2).symm y = e.symm y :=
      fun y ↦ by rw [Equiv.symm_apply_eq, he_ext, e.apply_symm_apply]
    rw [he_ext, he_symm]
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (e.symm x)
    have hx : x = commTupleHom σ hcomm (Multiplicative.ofAdd v) a₀ := by
      rw [← tupleOrbitEquiv_mk σ hcomm htrans a₀ v, hv, e.apply_symm_apply]
    rw [← hv, ← QuotientAddGroup.mk_add, tupleOrbitEquiv_mk, ofAdd_add, map_mul,
      commTupleHom_apply_single, Equiv.Perm.mul_apply, ← hx]
  · rintro ⟨⟨H, hH⟩, β⟩
    have hstab : tupleStabilizer (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β) a₀ = H := by
      ext v
      change commTupleHom (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)
          (Multiplicative.ofAdd v) a₀ = a₀ ↔ v ∈ H
      rw [commTupleHom_tupleFromQuotData]
      simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.coe_addLeft]
      let e := extendQuotEquiv a₀ β
      have h0 : e.symm a₀ = 0 := e.symm_apply_eq.mpr (extendQuotEquiv_zero a₀ β).symm
      rw [h0, add_zero, ← Equiv.eq_symm_apply, h0, QuotientAddGroup.eq_zero_iff]
    have h_sigma : ∀ (H₁ H₂ : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α})
        (h_eq : H₁.1 = H₂.1)
        (β₁ : {q : (Fin ℓ → ℤ) ⧸ H₁.1 // q ≠ 0} ≃ {x : α // x ≠ a₀})
        (β₂ : {q : (Fin ℓ → ℤ) ⧸ H₂.1 // q ≠ 0} ≃ {x : α // x ≠ a₀})
        (hβ : ∀ v : Fin ℓ → ℤ, (hq₁ : QuotientAddGroup.mk v ≠ (0 : (Fin ℓ → ℤ) ⧸ H₁.1)) →
          (hq₂ : QuotientAddGroup.mk v ≠ (0 : (Fin ℓ → ℤ) ⧸ H₂.1)) →
          β₁ ⟨QuotientAddGroup.mk v, hq₁⟩ = β₂ ⟨QuotientAddGroup.mk v, hq₂⟩),
        (⟨H₁, β₁⟩ : Σ H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α},
          ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀})) = ⟨H₂, β₂⟩ := by
      rintro ⟨H₁, h₁⟩ ⟨H₂, h₂⟩ h_eq β₁ β₂ hβ
      dsimp only at h_eq; subst h_eq; congr 1; ext ⟨q, hq⟩
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact congrArg Subtype.val (hβ v hq hq)
    refine h_sigma _ _ hstab _ _ fun v hq₁ hq₂ ↦ ?_
    apply Subtype.ext
    change tupleOrbitEquiv (tupleFromQuotData a₀ β) (tupleFromQuotData_comm a₀ β)
        (tupleFromQuotData_trans a₀ β) a₀ (QuotientAddGroup.mk v) =
      (β ⟨QuotientAddGroup.mk v, hq₂⟩).1
    rw [tupleOrbitEquiv_mk, commTupleHom_tupleFromQuotData]
    simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.coe_addLeft]
    let e := extendQuotEquiv a₀ β
    have h0 : e.symm a₀ = 0 := e.symm_apply_eq.mpr (extendQuotEquiv_zero a₀ β).symm
    rw [h0, add_zero, extendQuotEquiv_of_ne a₀ β hq₂]

private lemma natCard_transitiveTuple_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α : Type*} [Fintype α] (a₀ : α) :
    Nat.card {σ : Fin ℓ → Equiv.Perm α //
      (∀ i j, σ i * σ j = σ j * σ i) ∧
        MulAction.IsPretransitive (Subgroup.closure (Set.range σ)) α} =
      (Fintype.card α - 1)! * iteratedDivisorSum (ℓ - 1) (Fintype.card α) := by
  classical
  have hcongr := Nat.card_congr (transitiveTupleEquiv ℓ a₀)
  have hd_pos : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hfin_H := addSubgroup_finite_index_finite ℓ (Fintype.card α) hd_pos
  have hft_H : Fintype {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α} :=
    Fintype.ofFinite _
  have hfin_fib : ∀ H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α},
      Finite ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀}) := fun H ↦ by
    have := AddSubgroup.fintypeOfIndexNeZero (by rw [H.2]; omega)
    exact inferInstance
  rw [hcongr, @Nat.card_sigma _ _ hft_H hfin_fib]
  have hfib_card : ∀ H : {H : AddSubgroup (Fin ℓ → ℤ) // H.index = Fintype.card α},
      Nat.card ({q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} ≃ {x : α // x ≠ a₀}) =
        (Fintype.card α - 1)! := fun H ↦ by
    let hftQ : Fintype ((Fin ℓ → ℤ) ⧸ H.1) := AddSubgroup.fintypeOfIndexNeZero (by rw [H.2]; omega)
    have hc0 : Fintype.card {q : (Fin ℓ → ℤ) ⧸ H.1 // q = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hq⟩ ↦ Subtype.ext hq⟩
    have hca : Fintype.card {x : α // x = a₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨a₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
    have hcardQ : Fintype.card {q : (Fin ℓ → ℤ) ⧸ H.1 // q ≠ 0} = Fintype.card α - 1 := by
      rw [Fintype.card_subtype_compl, hc0, ← Nat.card_eq_fintype_card]
      change H.1.index - 1 = Fintype.card α - 1
      rw [H.2]
    have hcardα : Fintype.card {x : α // x ≠ a₀} = Fintype.card α - 1 := by
      rw [Fintype.card_subtype_compl, hca]
    let e := Fintype.equivOfCardEq (hcardQ.trans hcardα.symm)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv e, hcardQ]
  simp_rw [hfib_card]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← @Nat.card_eq_fintype_card _ hft_H,
    natCard_addSubgroup_index_eq hℓ hd_pos, mul_comm]

/-! ### Orbit partitioning and Bryan--Fulman's recurrence -/

private noncomputable def orbitFinset {ℓ n : ℕ} (hn : 1 ≤ n)
    (π : Fin ℓ → Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x ↦
    x ∈ MulAction.orbit (Subgroup.closure (Set.range π)) ⟨0, hn⟩

private lemma zero_mem_orbitFinset {ℓ n : ℕ} (hn : 1 ≤ n) (π : Fin ℓ → Equiv.Perm (Fin n)) :
    ⟨0, hn⟩ ∈ orbitFinset hn π := by
  classical
  simp [orbitFinset, MulAction.mem_orbit_self]

private lemma perm_mem_orbitFinset_iff {ℓ n : ℕ} (hn : 1 ≤ n)
    (π : Fin ℓ → Equiv.Perm (Fin n)) (i : Fin ℓ) (x : Fin n) :
    π i x ∈ orbitFinset hn π ↔ x ∈ orbitFinset hn π := by
  classical
  simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  let g : Subgroup.closure (Set.range π) := ⟨π i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ MulAction.mem_orbit_of_mem_orbit g h⟩
  have hg : g⁻¹ • (π i x) = x := by
    change (π i)⁻¹ (π i x) = x
    simp
  rw [← hg]
  exact MulAction.mem_orbit_of_mem_orbit g⁻¹ h

private lemma commTupleHom_subtypeCongr {ℓ n : ℕ} {O : Finset (Fin n)}
    (σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O}) (hσ : ∀ i j, σ i * σ j = σ j * σ i)
    (τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O}) (hτ : ∀ i j, τ i * τ j = τ j * τ i)
    (π : Fin ℓ → Equiv.Perm (Fin n)) (hπ : ∀ i j, π i * π j = π j * π i)
    (hsplit : ∀ i, Equiv.Perm.subtypeCongrHom (· ∈ O) (σ i, τ i) = π i)
    (v : Multiplicative (Fin ℓ → ℤ)) :
    Equiv.Perm.subtypeCongrHom (· ∈ O)
      (commTupleHom σ hσ v, commTupleHom τ hτ v) = commTupleHom π hπ v := by
  classical
  let f : Multiplicative (Fin ℓ → ℤ) →* Equiv.Perm (Fin n) :=
    (Equiv.Perm.subtypeCongrHom (· ∈ O)).comp
      (MonoidHom.prod (commTupleHom σ hσ) (commTupleHom τ hτ))
  have hf := commTupleHom_eq_of_single π hπ f fun i ↦ by
    simp [f, commTupleHom_apply_single, hsplit i]
  exact DFunLike.congr_fun hf v

private noncomputable def commutingPermTuplesPartitionEquiv {ℓ n : ℕ} (hn : 1 ≤ n) :
    {π : Fin ℓ → Equiv.Perm (Fin n) // ∀ i j, π i * π j = π j * π i} ≃
      Σ (O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O}),
        {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} //
          (∀ i j, σ i * σ j = σ j * σ i) ∧
            MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
              {x : Fin n // x ∈ O.1}} ×
        {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i} := by
  classical
  let toFun : {π : Fin ℓ → Equiv.Perm (Fin n) // ∀ i j, π i * π j = π j * π i} →
      Σ (O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O}),
        {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} //
          (∀ i j, σ i * σ j = σ j * σ i) ∧
            MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
              {x : Fin n // x ∈ O.1}} ×
        {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i} := by
    rintro ⟨π, hcomm⟩
    let O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O} := ⟨orbitFinset hn π, zero_mem_orbitFinset hn π⟩
    let σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} :=
      fun i ↦ (π i).subtypePerm fun x ↦ perm_mem_orbitFinset_iff hn π i x
    let τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} :=
      fun i ↦ (π i).subtypePerm fun x ↦ not_congr (perm_mem_orbitFinset_iff hn π i x)
    have hsplit : ∀ i, Equiv.Perm.subtypeCongrHom (· ∈ O.1) (σ i, τ i) = π i := fun i ↦ by
      ext x
      by_cases hx : x ∈ O.1
      · simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.left_apply _ _ hx, σ]
      · simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.right_apply _ _ hx, τ]
    have hst_comm : ∀ i j, (σ i * σ j, τ i * τ j) = (σ j * σ i, τ j * τ i) := fun i j ↦
      Equiv.Perm.subtypeCongrHom_injective (· ∈ O.1) (by
        rw [← Prod.mk_mul_mk, ← Prod.mk_mul_mk, map_mul, map_mul, hsplit, hsplit, hcomm i j])
    have hσ_comm : ∀ i j, σ i * σ j = σ j * σ i := fun i j ↦ congrArg Prod.fst (hst_comm i j)
    have hτ_comm : ∀ i j, τ i * τ j = τ j * τ i := fun i j ↦ congrArg Prod.snd (hst_comm i j)
    have hσ_trans : MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
        {x : Fin n // x ∈ O.1} := by
      rw [MulAction.isPretransitive_iff_base ⟨⟨0, hn⟩, O.2⟩]
      rintro ⟨x, hx⟩
      have hx_orb : x ∈ MulAction.orbit (Subgroup.closure (Set.range π)) ⟨0, hn⟩ := by
        simpa [O, orbitFinset] using hx
      obtain ⟨⟨g, hg⟩, hgx⟩ := hx_orb
      rw [← commTupleHom_range π hcomm] at hg
      rcases hg with ⟨v, rfl⟩
      refine ⟨⟨commTupleHom σ hσ_comm v, ?_⟩, ?_⟩
      · rw [← commTupleHom_range σ hσ_comm]; exact ⟨v, rfl⟩
      · apply Subtype.ext
        have heval := congrArg (fun p : Equiv.Perm (Fin n) ↦ p ⟨0, hn⟩)
          (commTupleHom_subtypeCongr σ hσ_comm τ hτ_comm π hcomm hsplit v)
        simp only [Equiv.Perm.subtypeCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.Perm.subtypeCongr.left_apply _ _ O.2] at heval
        exact heval.trans hgx
    exact ⟨O, ⟨σ, hσ_comm, hσ_trans⟩, ⟨τ, hτ_comm⟩⟩
  let invFun : (Σ (O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O}),
      {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} //
        (∀ i j, σ i * σ j = σ j * σ i) ∧
          MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
            {x : Fin n // x ∈ O.1}} ×
      {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i}) →
      {π : Fin ℓ → Equiv.Perm (Fin n) // ∀ i j, π i * π j = π j * π i} := by
    rintro ⟨O, ⟨σ, hσ_comm, _⟩, ⟨τ, hτ_comm⟩⟩
    refine ⟨fun i ↦ Equiv.Perm.subtypeCongrHom (· ∈ O.1) (σ i, τ i), fun i j ↦ ?_⟩
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, hσ_comm i j, hτ_comm i j]
  refine ⟨toFun, invFun, ?_, ?_⟩
  · rintro ⟨π, hcomm⟩
    apply Subtype.ext; ext i x
    dsimp only [toFun, invFun]
    by_cases hx : x ∈ orbitFinset hn π
    · simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.left_apply _ _ hx]
    · simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.right_apply _ _ hx]
  · rintro ⟨⟨O, hO0⟩, ⟨σ, hσ_comm, hσ_trans⟩, ⟨τ, hτ_comm⟩⟩
    let π : Fin ℓ → Equiv.Perm (Fin n) := fun i ↦ Equiv.Perm.subtypeCongrHom (· ∈ O) (σ i, τ i)
    have hπ_comm : ∀ i j, π i * π j = π j * π i := fun i j ↦ by
      simp only [π, ← map_mul, Prod.mk_mul_mk, hσ_comm i j, hτ_comm i j]
    have hO_eq : orbitFinset hn π = O := by
      ext x
      simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        have hpres : ∀ g ∈ Subgroup.closure (Set.range π), ∀ y, g y ∈ O ↔ y ∈ O := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem _ h =>
            rcases h with ⟨i, rfl⟩
            intro y
            by_cases hy : y ∈ O
            · simp only [π, Equiv.Perm.subtypeCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
                Equiv.Perm.subtypeCongr.left_apply _ _ hy, hy, iff_true]
              exact (σ i ⟨y, hy⟩).2
            · simp only [π, Equiv.Perm.subtypeCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
                Equiv.Perm.subtypeCongr.right_apply _ _ hy, hy, iff_false]
              exact (τ i ⟨y, hy⟩).2
          | one => intro _; rfl
          | mul _ _ _ _ ih1 ih2 => intro y; rw [Equiv.Perm.mul_apply, ih1, ih2]
          | inv g _ ih =>
            intro y
            rw [← ih (g⁻¹ y)]
            change (g * g⁻¹) y ∈ O ↔ _
            simp
        exact (hpres g hg ⟨0, hn⟩).mpr hO0
      · intro hx
        obtain ⟨⟨gσ, hgσ⟩, hgx⟩ := hσ_trans.exists_smul_eq ⟨⟨0, hn⟩, hO0⟩ ⟨x, hx⟩
        rw [← commTupleHom_range σ hσ_comm] at hgσ
        rcases hgσ with ⟨v, rfl⟩
        have hmem : commTupleHom π hπ_comm v ∈ Subgroup.closure (Set.range π) := by
          rw [← commTupleHom_range π hπ_comm]; exact ⟨v, rfl⟩
        refine ⟨⟨commTupleHom π hπ_comm v, hmem⟩, ?_⟩
        have heval := congrArg (fun p : Equiv.Perm (Fin n) ↦ p ⟨0, hn⟩)
          (commTupleHom_subtypeCongr σ hσ_comm τ hτ_comm π hπ_comm (fun _ ↦ rfl) v)
        simp only [Equiv.Perm.subtypeCongrHom, MonoidHom.coe_mk, OneHom.coe_mk,
          Equiv.Perm.subtypeCongr.left_apply _ _ hO0] at heval
        exact heval.symm.trans (congrArg Subtype.val hgx)
    have h_sigma : ∀ (O₁ O₂ : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O}) (h_eq : O₁.1 = O₂.1)
        (p₁ : {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O₁.1} //
          (∀ i j, σ i * σ j = σ j * σ i) ∧
            MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
              {x : Fin n // x ∈ O₁.1}} ×
          {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O₁.1} // ∀ i j, τ i * τ j = τ j * τ i})
        (p₂ : {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O₂.1} //
          (∀ i j, σ i * σ j = σ j * σ i) ∧
            MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
              {x : Fin n // x ∈ O₂.1}} ×
          {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O₂.1} // ∀ i j, τ i * τ j = τ j * τ i}),
        (∀ i (x : Fin n) (hx₁ : x ∈ O₁.1) (hx₂ : x ∈ O₂.1),
          (p₁.1.1 i ⟨x, hx₁⟩).1 = (p₂.1.1 i ⟨x, hx₂⟩).1) →
        (∀ i (x : Fin n) (hx₁ : x ∉ O₁.1) (hx₂ : x ∉ O₂.1),
          (p₁.2.1 i ⟨x, hx₁⟩).1 = (p₂.2.1 i ⟨x, hx₂⟩).1) →
        (⟨O₁, p₁⟩ : Σ (O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O}),
          {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} //
            (∀ i j, σ i * σ j = σ j * σ i) ∧
              MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
                {x : Fin n // x ∈ O.1}} ×
          {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i}) =
          ⟨O₂, p₂⟩ := by
      rintro ⟨O₁, h₁⟩ ⟨O₂, h₂⟩ h_eq ⟨⟨σ₁, hc₁, ht₁⟩, ⟨τ₁, hd₁⟩⟩ ⟨⟨σ₂, hc₂, ht₂⟩, ⟨τ₂, hd₂⟩⟩
        hσ_pt hτ_pt
      dsimp only at h_eq; subst h_eq; congr 1; ext1
      · exact Subtype.ext (funext fun i ↦ Equiv.ext fun x ↦ Subtype.ext (hσ_pt i x.1 x.2 x.2))
      · exact Subtype.ext (funext fun i ↦ Equiv.ext fun x ↦ Subtype.ext (hτ_pt i x.1 x.2 x.2))
    refine h_sigma ⟨orbitFinset hn π, zero_mem_orbitFinset hn π⟩ ⟨O, hO0⟩ hO_eq _ _ ?_ ?_
    · intro i x hx₁ hx₂
      dsimp only [toFun]
      rw [Equiv.Perm.subtypePerm_apply]
      simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.left_apply _ _ hx₂]
    · intro i x hx₁ hx₂
      dsimp only [toFun]
      rw [Equiv.Perm.subtypePerm_apply]
      simp [Equiv.Perm.subtypeCongrHom, Equiv.Perm.subtypeCongr.right_apply _ _ hx₂]

private lemma card_orbit_subsets_eq_choose (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    #{O ∈ (Finset.univ : Finset (Finset (Fin n))) | ⟨0, hn⟩ ∈ O ∧ #O = d} =
      (n - 1).choose (d - 1) := by
  let s₀ : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
  have hs₀ : #s₀ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [← hs₀, ← Finset.card_powersetCard (d - 1) s₀]
  refine Finset.card_nbij (fun O ↦ O.erase ⟨0, hn⟩) ?_ ?_ ?_
  · intro O hO
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hO
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hO.1, hO.2]⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
  · intro O₁ hO₁ O₂ hO₂ hEq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hO₁ hO₂
    dsimp only at hEq
    rw [← Finset.insert_erase hO₁.1, ← Finset.insert_erase hO₂.1, hEq]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS
    have h0S : ⟨0, hn⟩ ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
    refine ⟨insert ⟨0, hn⟩ S, ?_, Finset.erase_insert h0S⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem h0S, hS.2]; omega⟩

/-- Exact natural-number Bryan--Fulman recurrence for the number of commuting `ℓ`-tuples
in `Equiv.Perm (Fin n)` for `1 ≤ ℓ` and `1 ≤ n`. -/
theorem card_commutingPermTuples_recurrence {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    #(commutingPermTuples ℓ n) =
      ∑ d ∈ Finset.Icc 1 n,
        (n - 1).choose (d - 1) * (d - 1)! * iteratedDivisorSum (ℓ - 1) d *
          #(commutingPermTuples ℓ (n - d)) := by
  classical
  have hpart : ∀ m, #(commutingPermTuples ℓ m) =
      Nat.card {π : Fin ℓ → Equiv.Perm (Fin m) // ∀ i j, π i * π j = π j * π i} := fun m ↦ by
    rw [← Fintype.card_coe (commutingPermTuples ℓ m), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun ⟨π, hπ⟩ ↦ ⟨π, mem_commutingPermTuples.mp hπ⟩,
      fun ⟨π, hπ⟩ ↦ ⟨π, mem_commutingPermTuples.mpr hπ⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hpart n, Nat.card_congr (commutingPermTuplesPartitionEquiv hn), Nat.card_sigma]
  have hfib : ∀ O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O},
      Nat.card (
        {σ : Fin ℓ → Equiv.Perm {x : Fin n // x ∈ O.1} //
          (∀ i j, σ i * σ j = σ j * σ i) ∧
            MulAction.IsPretransitive (Subgroup.closure (Set.range σ))
              {x : Fin n // x ∈ O.1}} ×
        {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i}) =
        (#O.1 - 1)! * iteratedDivisorSum (ℓ - 1) #O.1 * #(commutingPermTuples ℓ (n - #O.1)) := by
    intro O
    rw [Nat.card_prod]
    have hσ := natCard_transitiveTuple_eq hℓ (α := {x : Fin n // x ∈ O.1}) ⟨⟨0, hn⟩, O.2⟩
    rw [Fintype.card_coe O.1] at hσ
    have hcard_compl : Fintype.card {x : Fin n // x ∉ O.1} = n - #O.1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe O.1]
    let e := Fintype.equivOfCardEq (hcard_compl.trans (Fintype.card_fin (n - #O.1)).symm)
    have hτ_equiv :
        {τ : Fin ℓ → Equiv.Perm {x : Fin n // x ∉ O.1} // ∀ i j, τ i * τ j = τ j * τ i} ≃
          {τ' : Fin ℓ → Equiv.Perm (Fin (n - #O.1)) // ∀ i j, τ' i * τ' j = τ' j * τ' i} :=
      { toFun := fun ⟨τ, hτ⟩ ↦ ⟨fun i ↦ e.permCongrHom (τ i), fun i j ↦ by
          rw [← map_mul, hτ i j, map_mul]⟩
        invFun := fun ⟨τ', hτ'⟩ ↦ ⟨fun i ↦ e.symm.permCongrHom (τ' i), fun i j ↦ by
          rw [← map_mul, hτ' i j, map_mul]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by ext y; simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by ext y; simp) }
    rw [hσ, Nat.card_congr hτ_equiv, ← hpart (n - #O.1)]
  simp_rw [hfib]
  let S : Finset (Finset (Fin n)) := Finset.univ.filter fun O ↦ ⟨0, hn⟩ ∈ O
  have hsum_eq :
      ∑ O : {O : Finset (Fin n) // ⟨0, hn⟩ ∈ O},
          (#O.1 - 1)! * iteratedDivisorSum (ℓ - 1) #O.1 * #(commutingPermTuples ℓ (n - #O.1)) =
        ∑ O ∈ S, (#O - 1)! * iteratedDivisorSum (ℓ - 1) #O *
          #(commutingPermTuples ℓ (n - #O)) :=
    Finset.sum_nbij Subtype.val (fun O _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun O hO ↦ ⟨⟨O, (Finset.mem_filter.mp hO).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc 1 n)
    (g := fun O ↦ #O) (f := fun O ↦ (#O - 1)! * iteratedDivisorSum (ℓ - 1) #O *
      #(commutingPermTuples ℓ (n - #O)))
    (fun O hO ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hO
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨_, hO⟩, by simpa using Finset.card_le_univ O⟩)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hcard_O : #{O ∈ S | #O = d} = (n - 1).choose (d - 1) := by
    rw [show S.filter (fun O ↦ #O = d) =
        (Finset.univ : Finset (Finset (Fin n))).filter fun O ↦ ⟨0, hn⟩ ∈ O ∧ #O = d by
      ext O; simp [S]]
    exact card_orbit_subsets_eq_choose n d hn (Finset.mem_Icc.mp hd).1
  have hconst : ∀ O ∈ S.filter (fun O ↦ #O = d),
      (#O - 1)! * iteratedDivisorSum (ℓ - 1) #O * #(commutingPermTuples ℓ (n - #O)) =
        (d - 1)! * iteratedDivisorSum (ℓ - 1) d * #(commutingPermTuples ℓ (n - d)) :=
    fun O hO ↦ by rw [(Finset.mem_filter.mp hO).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_O, smul_eq_mul]
  simp only [mul_assoc]

/-- Real-valued Bryan--Fulman counting recurrence for commuting `ℓ`-tuples in
`Equiv.Perm (Fin n)` (`1 ≤ ℓ`, `1 ≤ n`). -/
theorem card_commutingPermTuples_recurrence_real {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (#(commutingPermTuples ℓ n) : ℝ) =
      ∑ d ∈ Finset.Icc 1 n,
        ((n - 1).choose (d - 1) : ℝ) * ((d - 1).factorial : ℝ) *
          (iteratedDivisorSum (ℓ - 1) d : ℝ) * (#(commutingPermTuples ℓ (n - d)) : ℝ) := by
  rw [card_commutingPermTuples_recurrence hℓ hn]; push_cast; rfl

/-- Factorial-normalized Bryan--Fulman recurrence for `(#(commutingPermTuples ℓ n) : ℝ) / n!`
(`1 ≤ ℓ`, `1 ≤ n`). -/
theorem card_commutingPermTuples_div_factorial_recurrence {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (#(commutingPermTuples ℓ n) : ℝ) / (n ! : ℝ) =
      (1 / (n : ℝ)) *
        ∑ d ∈ Finset.Icc 1 n,
          (iteratedDivisorSum (ℓ - 1) d : ℝ) *
            ((#(commutingPermTuples ℓ (n - d)) : ℝ) / ((n - d)! : ℝ)) := by
  rw [card_commutingPermTuples_recurrence_real hℓ hn, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_bounds := Finset.mem_Icc.mp hd
  have hchoose_real : ((n - 1).choose (d - 1) : ℝ) * ((d - 1)! : ℝ) * ((n - d)! : ℝ) =
      ((n - 1)! : ℝ) := by
    have hsub : (n - 1) - (d - 1) = n - d := by omega
    exact_mod_cast (hsub ▸ Nat.choose_mul_factorial_mul_factorial (by omega : d - 1 ≤ n - 1))
  have hn_fac : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.factorial_succ, Nat.cast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hfac1_ne : ((n - 1)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n - 1))
  have hfac_sub_ne : ((n - d)! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (n - d))
  rw [hn_fac]; field_simp
  calc
    ((n - 1).choose (d - 1) : ℝ) * ((d - 1)! : ℝ) * (iteratedDivisorSum (ℓ - 1) d : ℝ) *
        (#(commutingPermTuples ℓ (n - d)) : ℝ) * ((n - d)! : ℝ) =
        (((n - 1).choose (d - 1) : ℝ) * ((d - 1)! : ℝ) * ((n - d)! : ℝ)) *
          ((iteratedDivisorSum (ℓ - 1) d : ℝ) * (#(commutingPermTuples ℓ (n - d)) : ℝ)) := by
      ring
    _ = ((n - 1)! : ℝ) *
          ((iteratedDivisorSum (ℓ - 1) d : ℝ) * (#(commutingPermTuples ℓ (n - d)) : ℝ)) := by
      rw [hchoose_real]
    _ = _ := by ring

end Papers.«arxiv_2607_11568»
