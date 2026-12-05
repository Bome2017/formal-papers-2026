module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Lattices and semilattices derived from commutative rings of characteristic 2
   satisfying the identity $x^{2^n}\approx x$", arXiv:2607.07323,
   https://arxiv.org/abs/2607.07323. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2607_07323.GeneralConstruction

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derived Meet-Semilattice from Commutative Rings of Characteristic 2 Satisfying $x^{2^n} = x$

This module formalizes Section 3 ("Derived semilattice") of Chajda, Kolařík, and Länger
(`arXiv:2607.07323`), constructing a meet-semilattice with least element $0$ on any (not
necessarily unitary) commutative ring of characteristic $2$ satisfying $x^{2^n} = x$ ($n \ge 1$).

## Main declarations

* `powMul`, `mulPow`, `powTerm`: non-unital left/right power actions (`a^0 b := b`, `a b^0 := a`)
  and monomial products `a^i b^j` without assuming a multiplicative identity.
* `posPow_add_two_pow_sub_one`: Lemma 3.1 (equation `(1)`), proving
  $(a + b)^{2^k - 1} = \sum_{i=0}^{2^k - 1} a^i b^{2^k - 1 - i}$ for $k \ge 1$.
* `semilatticeInfOp`: Definition 3.2, the binary term operation
  $x \wedge y := \sum_{i=1}^{2^n - 1} x^i y^{2^n - i}$.
* `semilatticeInfOp_self`, `semilatticeInfOp_comm`, `semilatticeInfOp_zero_right`,
  `semilatticeInfOp_zero_left`, `semilatticeInfOp_eq_add_mul`, `posPow_mul_semilatticeInfOp`,
  `posPow_semilatticeInfOp_two`, `add_mul_semilatticeInfOp`, `posPow_semilatticeInfOp`:
  Proposition 3.3(i)–(vi).
* `semilatticeInfOp_assoc`, `derivedSemilatticeInf`, `derivedOrderBot`: Theorem 3.4, showing
  $(R, \wedge)$ is a meet-semilattice with smallest element $0$ and induced order
  $x \le y \iff x y = x^2$.
* `derivedOrder_field_le_iff`, `derivedOrder_field_antichain`, `derivedOrder_pi_le_iff`,
  `derivedOrder_not_isTop_of_ne_one`, `derivedOrder_isTop_one_iff`,
  `derivedOrder_mul_le_mul_right`, `derivedOrder_add_le_add_iff`, `derivedOrder_add_one_le_iff`:
  Lemma 3.5(i)–(vii) and the Remark on non-zero elements in $\mathbb F_{2^n}$ forming an antichain.
* `example_field_pairwise_distinct`, `example_field_not_distributive`, `F4`, `f4Gen`,
  `f4_inVarietyV`, `f4_elements_distinct`, `f4_semilatticeInfOp_table`, `f4_not_distributive`:
  Example 3.6, demonstrating failure of distributivity of $\wedge$ over $+$ for $n > 1$ in
  $\mathbb F_{2^n}$ and giving the complete $4 \times 4$ operation table on
  $\mathbb F_4 \cong \mathbb Z_2[x]/(x^2 + x + 1)$.

## Source correspondence

* Section 3, `a^0 b := b` convention (`Cha_Kol_Lae_Rings.tex`, line 130):
  `powMul`, `mulPow`, `powTerm`.
* Lemma 3.1, equation `(1)` (`Cha_Kol_Lae_Rings.tex`, lines 132–147):
  `posPow_add_two_pow_sub_one`.
* Definition 3.2 (`\label{def1}`, `Cha_Kol_Lae_Rings.tex`, lines 151–157):
  `semilatticeInfOp`.
* Proposition 3.3 (`\label{prop2}`, `Cha_Kol_Lae_Rings.tex`, lines 161–206):
  `semilatticeInfOp_self`, `semilatticeInfOp_comm`, `semilatticeInfOp_zero_right`,
  `semilatticeInfOp_zero_left`, `semilatticeInfOp_eq_add_mul`,
  `semilatticeInfOp_eq_add_mul_right`, `posPow_mul_semilatticeInfOp`,
  `posPow_semilatticeInfOp_two`, `add_mul_semilatticeInfOp`, `posPow_semilatticeInfOp`,
  `posPow_semilatticeInfOp_right`.
* Theorem 3.4 (`Cha_Kol_Lae_Rings.tex`, lines 210–230):
  `semilatticeInfOp_assoc`, `semilatticeInfOp_eq_left_iff_mul_eq_posPow_two`,
  `derivedSemilatticeInf`, `derivedOrderBot`.
* Lemma 3.5 & Remark (`Cha_Kol_Lae_Rings.tex`, lines 234–260):
  `derivedOrder_field_le_iff`, `derivedOrder_field_antichain`, `derivedOrder_pi_le_iff`,
  `derivedOrder_not_isTop_of_ne_one`, `derivedOrder_isTop_one_iff`,
  `derivedOrder_mul_le_mul_right`, `derivedOrder_add_le_add_iff`, `derivedOrder_add_one_le_iff`.
* Example 3.6 (`Cha_Kol_Lae_Rings.tex`, lines 265–288):
  `example_field_pairwise_distinct`, `example_field_not_distributive`, `F4`, `f4Gen`,
  `f4_inVarietyV`, `f4_elements_distinct`, `f4_semilatticeInfOp_table`, `f4_not_distributive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07323

section NonUnitalPowerActions

/-- Left-power action `a ^ i * b` in a non-unital semiring `R`, defined by `powMul a 0 b = b`
and `powMul a (i + 1) b = posPow a (i + 1) * b` (Section 3, p. 4). -/
@[expose] def powMul {R : Type*} [NonUnitalSemiring R] (a : R) : ℕ → R → R
  | 0, b => b
  | i + 1, b => posPow a (i + 1) * b

/-- Right-power action `a * b ^ j` in a non-unital semiring `R`, defined by `mulPow a b 0 = a`
and `mulPow a b (j + 1) = a * posPow b (j + 1)` (symmetric to `powMul`). -/
@[expose] def mulPow {R : Type*} [NonUnitalSemiring R] (a b : R) : ℕ → R
  | 0 => a
  | j + 1 => a * posPow b (j + 1)

/-- Monomial `a ^ i * b ^ j` in a non-unital semiring `R`, interpreting `x ^ 0` as empty factor
(with `powTerm a b 0 0 = 0`). -/
@[expose] def powTerm {R : Type*} [NonUnitalSemiring R] (a b : R) : ℕ → ℕ → R
  | 0, 0 => 0
  | 0, j + 1 => posPow b (j + 1)
  | i + 1, 0 => posPow a (i + 1)
  | i + 1, j + 1 => posPow a (i + 1) * posPow b (j + 1)

section PowerActionAPI

variable {R : Type*} [NonUnitalSemiring R]

@[simp] theorem powMul_zero (a b : R) : powMul a 0 b = b := rfl
@[simp] theorem powMul_succ (a : R) (i : ℕ) (b : R) :
    powMul a (i + 1) b = posPow a (i + 1) * b := rfl
theorem powMul_one (a b : R) : powMul a 1 b = a * b := rfl

theorem powMul_of_pos (a : R) {i : ℕ} (hi : 0 < i) (b : R) : powMul a i b = posPow a i * b := by
  cases i with
  | zero => omega
  | succ i' => rfl

@[simp] theorem mulPow_zero (a b : R) : mulPow a b 0 = a := rfl
@[simp] theorem mulPow_succ (a b : R) (j : ℕ) :
    mulPow a b (j + 1) = a * posPow b (j + 1) := rfl
theorem mulPow_one (a b : R) : mulPow a b 1 = a * b := rfl

theorem mulPow_of_pos (a b : R) {j : ℕ} (hj : 0 < j) : mulPow a b j = a * posPow b j := by
  cases j with
  | zero => omega
  | succ j' => rfl

@[simp] theorem powTerm_zero_zero (a b : R) : powTerm a b 0 0 = 0 := rfl
@[simp] theorem powTerm_zero_left (a b : R) (j : ℕ) : powTerm a b 0 j = posPow b j := by
  cases j <;> rfl
@[simp] theorem powTerm_zero_right (a b : R) (i : ℕ) : powTerm a b i 0 = posPow a i := by
  cases i <;> rfl
@[simp] theorem powTerm_succ_succ (a b : R) (i j : ℕ) :
    powTerm a b (i + 1) (j + 1) = posPow a (i + 1) * posPow b (j + 1) := rfl

theorem powTerm_of_pos {a b : R} {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    powTerm a b i j = posPow a i * posPow b j := by
  cases i with
  | zero => omega
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' => rfl

theorem powMul_posPow_eq_powTerm (a b : R) (i : ℕ) {j : ℕ} (hj : 0 < j) :
    powMul a i (posPow b j) = powTerm a b i j := by
  cases i with
  | zero => simp
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' => rfl

theorem mulPow_posPow_eq_powTerm (a b : R) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    mulPow (posPow a i) b j = powTerm a b i j := by
  cases i with
  | zero => omega
  | succ i' =>
    cases j with
    | zero => simp
    | succ j' => rfl

theorem powMul_add_right (a : R) (i : ℕ) (x y : R) :
    powMul a i (x + y) = powMul a i x + powMul a i y := by
  cases i with
  | zero => rfl
  | succ i' => exact mul_add (posPow a (i' + 1)) x y

end PowerActionAPI

section CommPowerActionAPI

variable {R : Type*} [NonUnitalCommSemiring R]

theorem mul_powTerm_left (a b : R) {i j : ℕ} (hij : 0 < i + j) :
    a * powTerm a b i j = powTerm a b (i + 1) j := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j' => simp
  | succ i' =>
    have hi : 0 < i' + 1 := Nat.succ_pos i'
    cases j with
    | zero =>
      simp only [powTerm_zero_right]
      rw [mul_comm, ← posPow_succ_of_pos a hi]
    | succ j' =>
      simp only [powTerm_succ_succ]
      rw [← mul_assoc, mul_comm a (posPow a (i' + 1)), ← posPow_succ_of_pos a hi]

theorem powTerm_mul_right (a b : R) {i j : ℕ} (hij : 0 < i + j) :
    powTerm a b i j * b = powTerm a b i (j + 1) := by
  cases j with
  | zero =>
    cases i with
    | zero => omega
    | succ i' => simp
  | succ j' =>
    have hj : 0 < j' + 1 := Nat.succ_pos j'
    cases i with
    | zero =>
      simp only [powTerm_zero_left]
      rw [← posPow_succ_of_pos b hj]
    | succ i' =>
      simp only [powTerm_succ_succ]
      rw [mul_assoc, ← posPow_succ_of_pos b hj]

theorem posPow_powTerm_two (a b : R) (i j : ℕ) :
    posPow (powTerm a b i j) 2 = powTerm a b (2 * i) (2 * j) := by
  have h2 : (0 : ℕ) < 2 := Nat.zero_lt_two
  cases i with
  | zero =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.mul_zero, powTerm_zero_left]
      rw [← posPow_mul_of_pos b (Nat.succ_pos j') h2, Nat.mul_comm]
  | succ i' =>
    have hi : 0 < i' + 1 := Nat.succ_pos i'
    cases j with
    | zero =>
      simp only [Nat.mul_zero, powTerm_zero_right]
      rw [← posPow_mul_of_pos a hi h2, Nat.mul_comm]
    | succ j' =>
      have hj : 0 < j' + 1 := Nat.succ_pos j'
      have h2i : 0 < 2 * (i' + 1) := Nat.mul_pos h2 hi
      have h2j : 0 < 2 * (j' + 1) := Nat.mul_pos h2 hj
      calc
        posPow (powTerm a b (i' + 1) (j' + 1)) 2
            = (posPow a (i' + 1) * posPow b (j' + 1)) *
                (posPow a (i' + 1) * posPow b (j' + 1)) := rfl
        _ = (posPow a (i' + 1) * posPow a (i' + 1)) *
              (posPow b (j' + 1) * posPow b (j' + 1)) := by
              simp only [mul_left_comm, mul_comm, mul_assoc]
        _ = posPow (posPow a (i' + 1)) 2 * posPow (posPow b (j' + 1)) 2 := rfl
        _ = posPow a ((i' + 1) * 2) * posPow b ((j' + 1) * 2) := by
              rw [← posPow_mul_of_pos a hi h2, ← posPow_mul_of_pos b hj h2]
        _ = powTerm a b (2 * (i' + 1)) (2 * (j' + 1)) := by
              rw [Nat.mul_comm (i' + 1) 2, Nat.mul_comm (j' + 1) 2, powTerm_of_pos h2i h2j]

end CommPowerActionAPI

end NonUnitalPowerActions

section Lemma31

private theorem posPow_finset_sum_two {R : Type*} [NonUnitalCommRing R] (hchar : IsCharTwo R)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    posPow (∑ i ∈ s, f i) 2 = ∑ i ∈ s, posPow (f i) 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_posPow_two_of_isCharTwo hchar, ih]

private theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ i ∈ Finset.range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- **Lemma 3.1** (equation `(1)`, Section 3, p. 4): Let `R` be a (not necessarily unitary)
commutative ring of characteristic `2`, `a, b : R`, and `k : ℕ` with `0 < k`. Then
`(a + b) ^ (2 ^ k - 1) = ∑ i ∈ Finset.range (2 ^ k), a ^ i * b ^ (2 ^ k - 1 - i)`. -/
theorem posPow_add_two_pow_sub_one {R : Type*} [NonUnitalCommRing R] (hchar : IsCharTwo R)
    (a b : R) {k : ℕ} (hk : 0 < k) :
    posPow (a + b) (2 ^ k - 1) =
      ∑ i ∈ Finset.range (2 ^ k), powTerm a b i (2 ^ k - 1 - i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h2 : 2 ^ 1 = 1 + 1 := rfl
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp [add_comm]
    | succ k' =>
      have hk1 : 0 < k' + 1 := Nat.succ_pos k'
      set m : ℕ := 2 ^ (k' + 1) - 1
      have hm_pos : 0 < m := by
        have : 2 ≤ 2 ^ (k' + 1) := Nat.le_self_pow (Nat.ne_of_gt hk1) 2
        omega
      have hexp : 2 ^ (k' + 2) - 1 = m * 2 + 1 := by
        have hpow : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
        omega
      rw [hexp, posPow_succ_of_pos (a + b) (Nat.mul_pos hm_pos Nat.zero_lt_two),
        posPow_mul_of_pos (a + b) hm_pos Nat.zero_lt_two, ih hk1,
        posPow_finset_sum_two hchar, Finset.sum_mul]
      have hterm : ∀ i ∈ Finset.range (2 ^ (k' + 1)),
          posPow (powTerm a b i (m - i)) 2 * (a + b) =
            powTerm a b (2 * i) (2 ^ (k' + 2) - 1 - 2 * i) +
              powTerm a b (2 * i + 1) (2 ^ (k' + 2) - 1 - (2 * i + 1)) := by
        intro i hi
        have hi_lt : i < 2 ^ (k' + 1) := Finset.mem_range.mp hi
        have hij_pos : 0 < 2 * i + 2 * (m - i) := by omega
        have he1 : 2 * (m - i) + 1 = 2 ^ (k' + 2) - 1 - 2 * i := by omega
        have he2 : 2 * (m - i) = 2 ^ (k' + 2) - 1 - (2 * i + 1) := by omega
        rw [posPow_powTerm_two, mul_add, mul_comm _ a,
          mul_powTerm_left a b hij_pos, powTerm_mul_right a b hij_pos, he1, he2, add_comm]
      rw [Finset.sum_congr rfl hterm]
      have hpow2 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
      conv_rhs => rw [hpow2, sum_range_two_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hexp]

end Lemma31

section Definition32

/-- **Definition 3.2** (`\label{def1}`, Section 3, p. 4): On a non-unital ring `R`, the binary
term operation `semilatticeInfOp n x y` is defined for `n : ℕ` by
`x ∧ y := ∑ i ∈ Finset.Icc 1 (2 ^ n - 1), x ^ i * y ^ (2 ^ n - i)`. -/
@[expose] def semilatticeInfOp (n : ℕ) {R : Type*} [NonUnitalRing R] (x y : R) : R :=
  ∑ i ∈ Finset.Icc 1 (2 ^ n - 1), posPow x i * posPow y (2 ^ n - i)

theorem semilatticeInfOp_def (n : ℕ) {R : Type*} [NonUnitalRing R] (x y : R) :
    semilatticeInfOp n x y = ∑ i ∈ Finset.Icc 1 (2 ^ n - 1), posPow x i * posPow y (2 ^ n - i) :=
  rfl

end Definition32

section Proposition33

private theorem odd_nsmul_of_isCharTwo {R : Type*} [NonUnitalRing R] (hchar : IsCharTwo R)
    (m : ℕ) (a : R) : (2 * m + 1) • a = a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h1, add_nsmul, ih, two_nsmul, hchar a, add_zero]

/-- **Proposition 3.3(i)** (`\label{prop2}`, Section 3, p. 4): Idempotence `a ∧ a = a`. -/
theorem semilatticeInfOp_self {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a : R) : semilatticeInfOp n a a = a := by
  rw [semilatticeInfOp_def]
  have hterm : ∀ i ∈ Finset.Icc 1 (2 ^ n - 1),
      posPow a i * posPow a (2 ^ n - i) = a := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    have hi_pos : 0 < i := by omega
    have hni_pos : 0 < 2 ^ n - i := by
      have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
      omega
    have hsum : i + (2 ^ n - i) = 2 ^ n := by omega
    rw [← posPow_add_of_pos a hi_pos hni_pos, hsum, hR.2 a]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
  have hodd : ∃ m : ℕ, 2 ^ n - 1 + 1 - 1 = 2 * m + 1 := by
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨2 ^ k - 1, ?_⟩
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  rcases hodd with ⟨m, hm⟩
  rw [hm]
  exact odd_nsmul_of_isCharTwo hR.1 m a

/-- **Proposition 3.3(i)** (`\label{prop2}`, Section 3, p. 4): Commutativity `a ∧ b = b ∧ a`. -/
theorem semilatticeInfOp_comm (n : ℕ) {R : Type*} [NonUnitalCommRing R] (a b : R) :
    semilatticeInfOp n a b = semilatticeInfOp n b a := by
  rw [semilatticeInfOp_def, semilatticeInfOp_def]
  refine Finset.sum_bij (fun i _ => 2 ^ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ h
    rcases Finset.mem_Icc.mp hi₁ with ⟨_, hi₁'⟩
    rcases Finset.mem_Icc.mp hi₂ with ⟨_, hi₂'⟩
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    exact ⟨2 ^ n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨_, hi2⟩
    have hsub : 2 ^ n - (2 ^ n - i) = i := by omega
    rw [hsub, mul_comm]

/-- **Proposition 3.3(i)** (`\label{prop2}`, Section 3, p. 4): Right zero law `a ∧ 0 = 0`. -/
theorem semilatticeInfOp_zero_right (n : ℕ) {R : Type*} [NonUnitalRing R] (a : R) :
    semilatticeInfOp n a 0 = 0 := by
  rw [semilatticeInfOp_def]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Finset.mem_Icc.mp hi with ⟨_, hi2⟩
  cases h : 2 ^ n - i with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [posPow_succ_of_pos (0 : R) (Nat.succ_pos k'), mul_zero, mul_zero]

/-- **Proposition 3.3(i)** (`\label{prop2}`, Section 3, p. 4): Left zero law `0 ∧ b = 0`. -/
theorem semilatticeInfOp_zero_left (n : ℕ) {R : Type*} [NonUnitalCommRing R] (b : R) :
    semilatticeInfOp n 0 b = 0 := by
  rw [semilatticeInfOp_comm, semilatticeInfOp_zero_right]

/-- **Proposition 3.3(ii)** (`\label{prop2}`, Section 3, p. 4):
`a ∧ b = a + a * (a + b) ^ (2 ^ n - 1)`. -/
theorem semilatticeInfOp_eq_add_mul {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) :
    semilatticeInfOp n a b = a + a * posPow (a + b) (2 ^ n - 1) := by
  set m := 2 ^ n - 1
  have hm_pos : 0 < m := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
    omega
  have h2n : 2 ^ n = m + 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [posPow_add_two_pow_sub_one hR.1 a b hn, Finset.mul_sum]
  conv_rhs =>
    rw [h2n, Finset.sum_range_succ]
  have hlast : a * powTerm a b m (m + 1 - 1 - m) = a := by
    have h0 : m + 1 - 1 - m = 0 := by omega
    rw [h0, powTerm_zero_right, mul_comm, ← posPow_succ_of_pos a hm_pos, ← h2n, hR.2 a]
  rw [hlast]
  have hsum : ∑ i ∈ Finset.range m, a * powTerm a b i (m + 1 - 1 - i) =
      semilatticeInfOp n a b := by
    rw [semilatticeInfOp_def]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hi' : i < m := Finset.mem_range.mp hi
      have hij : 0 < i + (m + 1 - 1 - i) := by omega
      have hsub : 2 ^ n - (i + 1) = m + 1 - 1 - i := by omega
      rw [mul_powTerm_left a b hij, hsub, powTerm_of_pos (Nat.succ_pos i) (by omega)]
  rw [hsum, add_comm (semilatticeInfOp n a b) a, ← add_assoc, hR.1 a, zero_add]

/-- **Proposition 3.3(ii)** (`\label{prop2}`, Section 3, p. 4):
`a ∧ b = b + b * (a + b) ^ (2 ^ n - 1)`. -/
theorem semilatticeInfOp_eq_add_mul_right {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) :
    semilatticeInfOp n a b = b + b * posPow (a + b) (2 ^ n - 1) := by
  rw [semilatticeInfOp_comm, semilatticeInfOp_eq_add_mul hn hR, add_comm b a]

/-- **Proposition 3.3(iii)** (`\label{prop2}`, Section 3, p. 4):
`a ^ (2 ^ n - 1) * (a ∧ b) = a ∧ b`. -/
theorem posPow_mul_semilatticeInfOp {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) :
    posPow a (2 ^ n - 1) * semilatticeInfOp n a b = semilatticeInfOp n a b := by
  have hpos : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
    omega
  have h2n : (2 ^ n - 1) + 1 = 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have ha : posPow a (2 ^ n - 1) * a = a := by
    rw [← posPow_succ_of_pos a hpos, h2n, hR.2 a]
  rw [semilatticeInfOp_eq_add_mul hn hR, mul_add, ← mul_assoc, ha]

/-- **Proposition 3.3(iv)** (`\label{prop2}`, Section 3, p. 4):
`(a ∧ b) ^ 2 = a ^ 2 ∧ b ^ 2`. -/
theorem posPow_semilatticeInfOp_two {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) :
    posPow (semilatticeInfOp n a b) 2 = semilatticeInfOp n (posPow a 2) (posPow b 2) := by
  have hpos : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
    omega
  have h2 : (0 : ℕ) < 2 := Nat.zero_lt_two
  rw [semilatticeInfOp_eq_add_mul hn hR a b,
    semilatticeInfOp_eq_add_mul hn hR (posPow a 2) (posPow b 2),
    ← add_posPow_two_pow_of_isCharTwo hR.1 a b 1, pow_one,
    ← posPow_mul_of_pos (a + b) h2 hpos, Nat.mul_comm 2 (2 ^ n - 1),
    posPow_mul_of_pos (a + b) hpos h2, add_posPow_two_of_isCharTwo hR.1]
  simp only [posPow_two]
  simp only [mul_left_comm, mul_comm, mul_assoc]

/-- **Proposition 3.3(v)** (`\label{prop2}`, Section 3, p. 4):
`(a + b) * (a ∧ b) = 0`. -/
theorem add_mul_semilatticeInfOp {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) :
    (a + b) * semilatticeInfOp n a b = 0 := by
  have hpos : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
    omega
  have h2n : (2 ^ n - 1) + 1 = 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [semilatticeInfOp_eq_add_mul hn hR, mul_add]
  have h1 : (a + b) * (a * posPow (a + b) (2 ^ n - 1)) = a * (a + b) := by
    calc
      (a + b) * (a * posPow (a + b) (2 ^ n - 1))
          = a * (posPow (a + b) (2 ^ n - 1) * (a + b)) := by
              simp only [mul_left_comm, mul_comm]
      _ = a * posPow (a + b) ((2 ^ n - 1) + 1) := by
          rw [posPow_succ_of_pos (a + b) hpos]
      _ = a * (a + b) := by rw [h2n, hR.2 (a + b)]
  rw [h1, mul_comm (a + b) a, hR.1 (a * (a + b))]

private theorem posPow_two_mul_sub_one {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (u : R) :
    posPow u (2 * (2 ^ n - 1)) = posPow u (2 ^ n - 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [hR.2 u]
  · have h4 : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
      simpa using this
    have heq : 2 * (2 ^ n - 1) = 2 ^ n + (2 ^ n - 2) := by omega
    have heq2 : (2 ^ n - 2) + 1 = 2 ^ n - 1 := by omega
    rw [heq, posPow_add_of_pos u (Nat.two_pow_pos n) (by omega), hR.2 u,
      mul_comm, ← posPow_succ_of_pos u (by omega), heq2]

/-- **Proposition 3.3(vi)** (`\label{prop2}`, Section 3, p. 4):
`(a ∧ b) ^ k = a ^ k + a ^ k * (a + b) ^ (2 ^ n - 1)` for every `k ≥ 1`. -/
theorem posPow_semilatticeInfOp {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) {k : ℕ} (hk : 0 < k) :
    posPow (semilatticeInfOp n a b) k = posPow a k + posPow a k * posPow (a + b) (2 ^ n - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact semilatticeInfOp_eq_add_mul hn hR a b
    | succ k' =>
      have hk1 : 0 < k' + 1 := Nat.succ_pos k'
      have hpos : 0 < 2 ^ n - 1 := by
        have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
        omega
      rw [posPow_succ_of_pos _ hk1, ih hk1, semilatticeInfOp_eq_add_mul hn hR a b]
      set u : R := posPow (a + b) (2 ^ n - 1)
      have hmul : (posPow a (k' + 1) + posPow a (k' + 1) * u) * (a + a * u) =
          (posPow a (k' + 1) * a + posPow a (k' + 1) * a * u) +
            (posPow a (k' + 1) * a * u + posPow a (k' + 1) * a * (u * u)) := by
        rw [add_mul, mul_add, mul_add]
        simp only [mul_left_comm, mul_comm, mul_assoc, add_assoc]
      have hu2 : u * u = u := by
        rw [← posPow_two, ← posPow_mul_of_pos (a + b) hpos Nat.zero_lt_two,
          Nat.mul_comm (2 ^ n - 1) 2]
        exact posPow_two_mul_sub_one hn hR (a + b)
      rw [hmul, hu2, ← posPow_succ_of_pos a hk1,
        ← add_assoc (posPow a (k' + 1 + 1) + posPow a (k' + 1 + 1) * u)]
      exact add_add_cancel_right_of_isCharTwo hR.1 _ _

/-- **Proposition 3.3(vi)** (`\label{prop2}`, Section 3, p. 4):
`(a ∧ b) ^ k = b ^ k + b ^ k * (a + b) ^ (2 ^ n - 1)` for every `k ≥ 1`. -/
theorem posPow_semilatticeInfOp_right {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b : R) {k : ℕ} (hk : 0 < k) :
    posPow (semilatticeInfOp n a b) k = posPow b k + posPow b k * posPow (a + b) (2 ^ n - 1) := by
  rw [semilatticeInfOp_comm, posPow_semilatticeInfOp hn hR b a hk, add_comm b a]

end Proposition33

section Theorem34

private theorem inner_sum_symm_aux {n : ℕ} {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a c : R) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ n - 1) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), posPow a (j + k) * posPow c (2 ^ n - k) =
      ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), posPow c (j + k) * posPow a (2 ^ n - k) := by
  set q := 2 ^ n
  have hsplit : ∀ x y : R,
      ∑ k ∈ Finset.Icc 1 (q - 1), posPow x (j + k) * posPow y (q - k) =
        (posPow x j * posPow y j) *
          (∑ k ∈ Finset.Icc 1 (q - 1 - j), posPow x k * posPow y (q - j - k)) +
        ∑ m ∈ Finset.Icc 1 j, posPow x m * posPow y (j + 1 - m) := by
    intro x y
    have hIcc : Finset.Icc 1 (q - 1) =
        Finset.Icc 1 (q - 1 - j) ∪ Finset.Icc (q - j) (q - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q - 1 - j)) (Finset.Icc (q - j) (q - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_Icc.mp hk1 with ⟨_, hk1'⟩
      rcases Finset.mem_Icc.mp hk2 with ⟨hk2', _⟩
      omega
    rw [hIcc, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      have hqk : q - k = j + (q - j - k) := by omega
      rw [posPow_add_of_pos x (by omega) (by omega), hqk,
        posPow_add_of_pos y (by omega) (by omega)]
      simp only [mul_left_comm, mul_assoc]
    · refine Finset.sum_bij (fun k _ => j + k - q + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ h
        rcases Finset.mem_Icc.mp hk₁ with ⟨hk₁', _⟩
        rcases Finset.mem_Icc.mp hk₂ with ⟨hk₂', _⟩
        omega
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
        exact ⟨q + m - j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
        have hsub : j + 1 - (j + k - q + 1) = q - k := by omega
        rw [hsub]
        congr 1
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
        · have hqjk : j + (q - j) = q := by omega
          have hm1 : j + (q - j) - q + 1 = 1 := by omega
          have hx1 : posPow x (j + (q - j)) = posPow x (j + (q - j) - q + 1) := by
            conv_lhs => rw [hqjk]
            rw [hm1, posPow_one, hR.2 x]
          exact hx1
        · have hqjk : j + k = q + (j + k - q) := by omega
          have hrem_pos : 0 < j + k - q := by omega
          have hx2 : posPow x (j + k) = posPow x (j + k - q + 1) := by
            conv_lhs => rw [hqjk]
            rw [posPow_add_of_pos x (Nat.two_pow_pos n) hrem_pos, hR.2 x,
              mul_comm, ← posPow_succ_of_pos x hrem_pos]
          exact hx2
  rw [hsplit a c, hsplit c a, mul_comm (posPow a j) (posPow c j)]
  congr 1
  · congr 1
    refine Finset.sum_bij (fun k _ => q - j - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rcases Finset.mem_Icc.mp hk₁ with ⟨_, hk₁'⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨_, hk₂'⟩
      omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact ⟨q - j - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨_, hk2⟩
      have hsub : q - j - (q - j - k) = k := by omega
      rw [hsub, mul_comm]
  · refine Finset.sum_bij (fun m _ => j + 1 - m) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rcases Finset.mem_Icc.mp hm₁ with ⟨_, hm₁'⟩
      rcases Finset.mem_Icc.mp hm₂ with ⟨_, hm₂'⟩
      omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
      exact ⟨j + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨_, hm2⟩
      have hsub : j + 1 - (j + 1 - m) = m := by omega
      rw [hsub, mul_comm]

private theorem semilatticeInfOp_assoc_aux {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b c : R) :
    semilatticeInfOp n (semilatticeInfOp n a b) c =
      semilatticeInfOp n (semilatticeInfOp n c b) a := by
  set q := 2 ^ n
  have hexpand : ∀ x z : R,
      semilatticeInfOp n (semilatticeInfOp n x b) z =
        semilatticeInfOp n x z +
          (posPow b (q - 1) * semilatticeInfOp n x z +
            ∑ j ∈ Finset.Icc 1 (q - 1),
              powMul b (q - 1 - j)
                (∑ k ∈ Finset.Icc 1 (q - 1), posPow x (j + k) * posPow z (q - k))) := by
    intro x z
    rw [semilatticeInfOp_def]
    have h1 : ∀ i ∈ Finset.Icc 1 (q - 1),
        posPow (semilatticeInfOp n x b) i * posPow z (q - i) =
          posPow x i * posPow z (q - i) +
            posPow (x + b) (q - 1) * (posPow x i * posPow z (q - i)) := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      rw [posPow_semilatticeInfOp hn hR x b (by omega), add_mul]
      simp only [mul_left_comm, mul_comm, mul_assoc]
      rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← semilatticeInfOp_def, posPow_add_two_pow_sub_one hR.1 x b hn, Finset.sum_mul]
    congr 1
    have hq_pos : 0 < q := Nat.two_pow_pos n
    have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    · simp [semilatticeInfOp_def]; rfl
    · refine Finset.sum_congr rfl fun j hj => ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
      rw [semilatticeInfOp_def, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 (q - 1),
          powTerm x b j (q - 1 - j) * (posPow x k * posPow z (q - k)) =
            powMul b (q - 1 - j) (posPow x (j + k) * posPow z (q - k)) := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
        rcases Nat.eq_or_lt_of_le hj2 with rfl | hlt
        · simp only [Nat.sub_self, powTerm_zero_right, powMul_zero, ← mul_assoc]
          rw [← posPow_add_of_pos x (by omega) (by omega)]
        · rw [powTerm_of_pos (by omega) (by omega), powMul_of_pos b (by omega),
            posPow_add_of_pos x (by omega) (by omega)]
          simp only [mul_comm, mul_assoc]
      rw [Finset.sum_congr rfl hterm]
      induction Finset.Icc 1 (q - 1) using Finset.cons_induction_on with
      | empty =>
        cases h : q - 1 - j <;> simp
      | cons k s hks ih =>
        rw [Finset.sum_cons, Finset.sum_cons, powMul_add_right, ih]
  rw [hexpand a c, hexpand c a, semilatticeInfOp_comm n a c]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  rw [inner_sum_symm_aux hR a c hj1 hj2]

/-- **Theorem 3.4** (Section 3, p. 5): Associativity of `semilatticeInfOp n`. -/
theorem semilatticeInfOp_assoc {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (a b c : R) :
    semilatticeInfOp n (semilatticeInfOp n a b) c =
      semilatticeInfOp n a (semilatticeInfOp n b c) := by
  calc
    semilatticeInfOp n (semilatticeInfOp n a b) c
        = semilatticeInfOp n (semilatticeInfOp n c b) a :=
      semilatticeInfOp_assoc_aux hn hR a b c
    _ = semilatticeInfOp n a (semilatticeInfOp n c b) :=
      semilatticeInfOp_comm n _ a
    _ = semilatticeInfOp n a (semilatticeInfOp n b c) := by
      rw [semilatticeInfOp_comm n c b]

/-- **Theorem 3.4** (Section 3, p. 5): Characterization of `a ∧ b = a` as `a * b = a ^ 2`. -/
theorem semilatticeInfOp_eq_left_iff_mul_eq_posPow_two {n : ℕ} (hn : 0 < n) {R : Type*}
    [NonUnitalCommRing R] (hR : IsCharTwoPowRing n R) (a b : R) :
    semilatticeInfOp n a b = a ↔ a * b = posPow a 2 := by
  have hpos : 0 < 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := Nat.le_self_pow (Nat.ne_of_gt hn) 2
    omega
  have h2n : (2 ^ n - 1) + 1 = 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [semilatticeInfOp_eq_add_mul hn hR]
  have h1 : a + a * posPow (a + b) (2 ^ n - 1) = a ↔ a * posPow (a + b) (2 ^ n - 1) = 0 := by
    constructor
    · intro h
      have h' := congrArg (a + ·) h
      rwa [← add_assoc, hR.1 a, zero_add] at h'
    · intro h
      rw [h, add_zero]
  have h2 : a * posPow (a + b) (2 ^ n - 1) = 0 ↔ a * (a + b) = 0 := by
    constructor
    · intro h
      have h' : (a * posPow (a + b) (2 ^ n - 1)) * (a + b) = 0 := by rw [h, zero_mul]
      rwa [mul_assoc, ← posPow_succ_of_pos (a + b) hpos, h2n, hR.2 (a + b)] at h'
    · intro h
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · simpa using h
      · have h4 : 4 ≤ 2 ^ n := by
          have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
          simpa using this
        have heq : 2 ^ n - 1 = 1 + (2 ^ n - 2) := by omega
        rw [heq, posPow_add_of_pos (a + b) Nat.zero_lt_one (by omega), posPow_one,
          ← mul_assoc, h, zero_mul]
  rw [h1, h2, mul_add, ← posPow_two, add_eq_zero_iff_eq_of_isCharTwo hR.1, eq_comm]

/-- **Theorem 3.4** (Section 3, p. 5): The groupoid `(R, ∧)` is a meet-semilattice whose induced
order `≤` is given by `x ≤ y ↔ x * y = x ^ 2`. -/
@[expose, instance_reducible]
def derivedSemilatticeInf {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) : SemilatticeInf R where
  inf := semilatticeInfOp n
  le x y := x * y = posPow x 2
  lt x y := x * y = posPow x 2 ∧ ¬ (y * x = posPow y 2)
  le_refl x := (posPow_two x).symm
  le_trans x y z hxy hyz := by
    have hx : semilatticeInfOp n x y = x :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR x y).mpr hxy
    have hy : semilatticeInfOp n y z = y :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR y z).mpr hyz
    rw [← semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR x z]
    calc
      semilatticeInfOp n x z
          = semilatticeInfOp n (semilatticeInfOp n x y) z := by rw [hx]
      _ = semilatticeInfOp n x (semilatticeInfOp n y z) :=
          semilatticeInfOp_assoc hn hR x y z
      _ = semilatticeInfOp n x y := by rw [hy]
      _ = x := hx
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    have hx : semilatticeInfOp n x y = x :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR x y).mpr hxy
    have hy : semilatticeInfOp n y x = y :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR y x).mpr hyx
    rw [← hx, semilatticeInfOp_comm, hy]
  inf_le_left x y := by
    rw [← semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR,
      semilatticeInfOp_comm n (semilatticeInfOp n x y) x,
      ← semilatticeInfOp_assoc hn hR, semilatticeInfOp_self hn hR]
  inf_le_right x y := by
    rw [← semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR,
      semilatticeInfOp_assoc hn hR, semilatticeInfOp_self hn hR]
  le_inf x y z hxy hxz := by
    have hx1 : semilatticeInfOp n x y = x :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR x y).mpr hxy
    have hx2 : semilatticeInfOp n x z = x :=
      (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR x z).mpr hxz
    rw [← semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn hR,
      ← semilatticeInfOp_assoc hn hR, hx1, hx2]

/-- **Theorem 3.4** (Section 3, p. 5): `0` is the smallest element of `(R, ∧)`. -/
@[expose, instance_reducible]
def derivedOrderBot {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) :
    @OrderBot R (derivedSemilatticeInf hn hR).toLE :=
  @OrderBot.mk R (derivedSemilatticeInf hn hR).toLE ⟨0⟩ fun x => by
    change (0 : R) * x = posPow 0 2
    simp

theorem derivedSemilatticeInf_inf {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (x y : R) :
    (derivedSemilatticeInf hn hR).inf x y = semilatticeInfOp n x y :=
  rfl

theorem derivedSemilatticeInf_le_iff {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) (x y : R) :
    @LE.le R (derivedSemilatticeInf hn hR).toLE x y ↔ x * y = posPow x 2 :=
  Iff.rfl

theorem derivedOrderBot_bot {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) :
    @Bot.bot R (derivedOrderBot hn hR).toBot = 0 :=
  rfl

end Theorem34

section Lemma35

/-- **Lemma 3.5(i)** (Section 3, p. 5): In a field `F` in `𝒱_n`, `a ≤ b` iff `a = 0 ∨ a = b`. -/
theorem derivedOrder_field_le_iff {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    (hF : InVarietyV n F) (a b : F) :
    @LE.le F (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hF)).toLE a b ↔
      a = 0 ∨ a = b := by
  rw [derivedSemilatticeInf_le_iff, posPow_two]
  have h1 : a * b = a * a ↔ a * (a + b) = 0 := by
    rw [mul_add, add_eq_zero_iff_eq_of_isCharTwo hF.1, eq_comm]
  rw [h1, mul_eq_zero, add_eq_zero_iff_eq_of_isCharTwo hF.1]

/-- **Remark** (Section 3, p. 5): In `(F_{2^n}, ≤)`, the non-zero elements form an antichain. -/
theorem derivedOrder_field_antichain {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    (hF : InVarietyV n F) {a b : F} (ha : a ≠ 0)
    (hle : @LE.le F (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hF)).toLE a b) :
    a = b :=
  ((derivedOrder_field_le_iff hn hF a b).mp hle).resolve_left ha

/-- Product membership in `𝒱_n`: if `F` lies in `𝒱_n`, then so does `I → F`. -/
theorem inVarietyV_pi {n : ℕ} {I F : Type*} [CommRing F] (hF : InVarietyV n F) :
    InVarietyV n (I → F) :=
  ⟨fun f => funext fun i => hF.1 (f i), fun f => funext fun i => hF.2 (f i)⟩

/-- **Lemma 3.5(ii)** (Section 3, p. 5): In `(F_{2^n})^I`, `(a_i) ≤ (b_i)` iff
`∀ i, a_i = 0 ∨ a_i = b_i`. -/
theorem derivedOrder_pi_le_iff {n : ℕ} (hn : 0 < n) {I F : Type*} [Field F]
    (hF : InVarietyV n F) (a b : I → F) :
    @LE.le (I → F)
        (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing (inVarietyV_pi hF))).toLE a b ↔
      ∀ i : I, a i = 0 ∨ a i = b i := by
  rw [derivedSemilatticeInf_le_iff, posPow_two]
  constructor
  · intro h i
    have hi : a i * b i = posPow (a i) 2 := by
      rw [posPow_two]
      exact congrFun h i
    exact (derivedOrder_field_le_iff hn hF (a i) (b i)).mp hi
  · intro h
    funext i
    have hi := (derivedOrder_field_le_iff hn hF (a i) (b i)).mpr (h i)
    rwa [derivedSemilatticeInf_le_iff, posPow_two] at hi

/-- **Lemma 3.5(iii)** (Section 3, p. 5): If `R` is unitary and `a ≠ 1`, then `¬ (a + 1 ≤ a)` and
hence `a` is not the greatest element of `(R, ≤)`. -/
theorem derivedOrder_not_isTop_of_ne_one {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hR : InVarietyV n R) {a : R} (ha : a ≠ 1) :
    ¬ ∀ x : R, @LE.le R (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hR)).toLE x a := by
  intro htop
  have hle := htop (a + 1)
  rw [derivedSemilatticeInf_le_iff, posPow_two] at hle
  have hmul : (a + 1) * a = a * a + a := by ring
  have hsq : (a + 1) * (a + 1) = a * a + 1 := by
    calc
      (a + 1) * (a + 1) = a * a + (a + a) + 1 := by ring
      _ = a * a + 0 + 1 := by rw [hR.1 a]
      _ = a * a + 1 := by rw [add_zero]
  rw [hmul, hsq] at hle
  exact ha (add_left_cancel hle)

/-- **Lemma 3.5(iv)** (Section 3, p. 5): If `R` is unitary, then `1` is the greatest element of
`(R, ≤)` iff `R` satisfies `x ^ 2 = x`. -/
theorem derivedOrder_isTop_one_iff {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hR : InVarietyV n R) :
    (∀ a : R, @LE.le R (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hR)).toLE a 1) ↔
      ∀ x : R, x ^ 2 = x := by
  simp only [derivedSemilatticeInf_le_iff, posPow_two, mul_one, sq]
  exact ⟨fun h x => (h x).symm, fun h a => (h a).symm⟩

/-- **Lemma 3.5(v)** (Section 3, p. 5): Multiplication preserves `≤`: `a ≤ b → a * c ≤ b * c`. -/
theorem derivedOrder_mul_le_mul_right {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) {a b : R}
    (hab : @LE.le R (derivedSemilatticeInf hn hR).toLE a b) (c : R) :
    @LE.le R (derivedSemilatticeInf hn hR).toLE (a * c) (b * c) := by
  rw [derivedSemilatticeInf_le_iff, posPow_two] at hab ⊢
  calc
    (a * c) * (b * c) = (a * b) * (c * c) := by
          simp only [mul_left_comm, mul_comm]
    _ = (a * a) * (c * c) := by rw [hab]
    _ = (a * c) * (a * c) := by
          simp only [mul_left_comm, mul_comm]

/-- **Lemma 3.5(vi)** (Section 3, p. 5): If `a ≤ b`, then `a + c ≤ b + c` iff `a * c = b * c`. -/
theorem derivedOrder_add_le_add_iff {n : ℕ} (hn : 0 < n) {R : Type*} [NonUnitalCommRing R]
    (hR : IsCharTwoPowRing n R) {a b : R}
    (hab : @LE.le R (derivedSemilatticeInf hn hR).toLE a b) (c : R) :
    @LE.le R (derivedSemilatticeInf hn hR).toLE (a + c) (b + c) ↔ a * c = b * c := by
  rw [derivedSemilatticeInf_le_iff, posPow_two] at hab ⊢
  have hexp : (a + c) * (b + c) = (a * b + c * c) + (a * c + b * c) := by
    calc
      (a + c) * (b + c) = a * b + a * c + (c * b + c * c) := by
            rw [add_mul, mul_add, mul_add]
      _ = a * b + a * c + (b * c + c * c) := by rw [mul_comm c b]
      _ = a * b + a * c + (c * c + b * c) := by rw [add_comm (b * c) (c * c)]
      _ = (a * b + c * c) + (a * c + b * c) := by
            simp only [add_assoc, add_left_comm]
  have hsq : (a + c) * (a + c) = a * a + c * c := by
    calc
      (a + c) * (a + c) = a * a + (a * c + a * c) + c * c := by
            rw [add_mul, mul_add, mul_add]
            simp only [mul_comm, add_assoc, add_left_comm]
      _ = a * a + 0 + c * c := by rw [hR.1 (a * c)]
      _ = a * a + c * c := by rw [add_zero]
  rw [hexp, hab, hsq]
  constructor
  · intro h
    have h0 : a * c + b * c = 0 :=
      add_left_cancel (h.trans (add_zero (a * a + c * c)).symm)
    exact (add_eq_zero_iff_eq_of_isCharTwo hR.1 (a * c) (b * c)).mp h0
  · intro h
    rw [(add_eq_zero_iff_eq_of_isCharTwo hR.1 (a * c) (b * c)).mpr h, add_zero]

/-- **Lemma 3.5(vii)** (Section 3, p. 5): If `R` is unitary and `a ≤ b`, then `b + 1 ≤ a + 1` iff
`(a + b) ^ 2 = a + b`. -/
theorem derivedOrder_add_one_le_iff {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hR : InVarietyV n R) {a b : R}
    (hab : @LE.le R (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hR)).toLE a b) :
    @LE.le R (derivedSemilatticeInf hn (inVarietyV_toIsCharTwoPowRing hR)).toLE (b + 1) (a + 1) ↔
      (a + b) ^ 2 = a + b := by
  rw [derivedSemilatticeInf_le_iff, posPow_two] at hab ⊢
  have h1 : (b + 1) * (a + 1) = a * b + (a + b) + 1 := by ring
  have h2 : (b + 1) * (b + 1) = b * b + 1 := by
    calc
      (b + 1) * (b + 1) = b * b + (b + b) + 1 := by ring
      _ = b * b + 0 + 1 := by rw [hR.1 b]
      _ = b * b + 1 := by rw [add_zero]
  have h3 : (a + b) ^ 2 = a * a + b * b := by
    calc
      (a + b) ^ 2 = a * a + (a * b + a * b) + b * b := by ring
      _ = a * a + 0 + b * b := by rw [hR.1 (a * b)]
      _ = a * a + b * b := by rw [add_zero]
  rw [h1, hab, h2, h3]
  constructor
  · intro h
    have h' : a * a + (a + b) = b * b := add_right_cancel h
    have h'' : a * a + (a + b) + b * b = b * b + b * b := congrArg (· + b * b) h'
    rw [hR.1 (b * b)] at h''
    have hcomm : a * a + b * b + (a + b) = 0 := by
      calc
        a * a + b * b + (a + b) = a * a + (a + b) + b * b := by ring
        _ = 0 := h''
    exact (add_eq_zero_iff_eq_of_isCharTwo hR.1 (a * a + b * b) (a + b)).mp hcomm
  · intro h
    have h0 := (add_eq_zero_iff_eq_of_isCharTwo hR.1 (a * a + b * b) (a + b)).mpr h
    have h' : a * a + (a + b) + b * b = b * b + b * b := by
      rw [hR.1 (b * b)]
      calc
        a * a + (a + b) + b * b = a * a + b * b + (a + b) := by ring
        _ = 0 := h0
    rw [add_right_cancel h']

end Lemma35

section Example36

/-- **Example 3.6(a)** (Section 3, p. 5): In any field `F` in `𝒱_n` (`n > 1`), two distinct
non-zero elements `a, b` yield four pairwise distinct elements `0, a, b, a + b`. -/
theorem example_field_pairwise_distinct {n : ℕ} (_hn : 1 < n) {F : Type*} [Field F]
    (hF : InVarietyV n F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (0 : F) ≠ a ∧ (0 : F) ≠ b ∧ (0 : F) ≠ a + b ∧ a ≠ b ∧ a ≠ a + b ∧ b ≠ a + b := by
  refine ⟨ha.symm, hb.symm, ?_, hab, ?_, ?_⟩
  · intro h
    exact hab ((add_eq_zero_iff_eq_of_isCharTwo hF.1 a b).mp h.symm)
  · intro h
    have h0 : b = 0 := by
      have h' := congrArg (a + ·) h
      rwa [hF.1 a, ← add_assoc, hF.1 a, zero_add, eq_comm] at h'
    exact hb h0
  · intro h
    have h0 : a = 0 := by
      have h' := congrArg (· + b) h
      rwa [hF.1 b, add_assoc, hF.1 b, add_zero, eq_comm] at h'
    exact ha h0

/-- **Example 3.6(a)** (Section 3, p. 5): For `n > 1`, `semilatticeInfOp n` is not distributive
with respect to `+` in `F_{2^n}`: `(a + b) ∧ (a + b) ≠ (a ∧ (a + b)) + (b ∧ (a + b))`. -/
theorem example_field_not_distributive {n : ℕ} (hn : 1 < n) {F : Type*} [Field F]
    (hF : InVarietyV n F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    semilatticeInfOp n (a + b) (a + b) ≠
      semilatticeInfOp n a (a + b) + semilatticeInfOp n b (a + b) := by
  have hn0 : 0 < n := by omega
  have hR := inVarietyV_toIsCharTwoPowRing hF
  rcases example_field_pairwise_distinct hn hF ha hb hab with ⟨_, _, h0ab, _, haab, hbab⟩
  have hle_a : @LE.le F (derivedSemilatticeInf hn0 hR).toLE (semilatticeInfOp n a (a + b)) a :=
    (derivedSemilatticeInf hn0 hR).inf_le_left a (a + b)
  have ha_zero : semilatticeInfOp n a (a + b) = 0 := by
    rcases (derivedOrder_field_le_iff hn0 hF _ a).mp hle_a with h0 | heq
    · exact h0
    · exfalso
      have hle : @LE.le F (derivedSemilatticeInf hn0 hR).toLE a (a + b) :=
        (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn0 hR a (a + b)).mp heq
      rcases (derivedOrder_field_le_iff hn0 hF a (a + b)).mp hle with h0 | h1
      · exact ha h0
      · exact haab h1
  have hle_b : @LE.le F (derivedSemilatticeInf hn0 hR).toLE (semilatticeInfOp n b (a + b)) b :=
    (derivedSemilatticeInf hn0 hR).inf_le_left b (a + b)
  have hb_zero : semilatticeInfOp n b (a + b) = 0 := by
    rcases (derivedOrder_field_le_iff hn0 hF _ b).mp hle_b with h0 | heq
    · exact h0
    · exfalso
      have hle : @LE.le F (derivedSemilatticeInf hn0 hR).toLE b (a + b) :=
        (semilatticeInfOp_eq_left_iff_mul_eq_posPow_two hn0 hR b (a + b)).mp heq
      rcases (derivedOrder_field_le_iff hn0 hF b (a + b)).mp hle with h0 | h1
      · exact hb h0
      · exact hbab h1
  rw [semilatticeInfOp_self hn0 hR, ha_zero, hb_zero, add_zero]
  exact h0ab.symm

/-- The 4-element field model `𝔽_4 ≅ ℤ_2[x]/(x^2 + x + 1)` from Example 3.6 (p. 5). -/
abbrev F4 : Type :=
  AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))

/-- The canonical root `x` of `x^2 + x + 1` in `F4`. -/
@[expose] noncomputable def f4Gen : F4 :=
  AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))

private theorem f4_two_eq_zero : (1 : F4) + 1 = 0 := by
  have h : AdjoinRoot.mk (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
      ((1 : Polynomial (ZMod 2)) + 1) = 0 := by
    have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h11, map_zero]
  simpa using h

private theorem f4_isCharTwo : IsCharTwo F4 := by
  intro z
  calc
    z + z = ((1 : F4) + 1) * z := by ring
    _ = 0 * z := by rw [f4_two_eq_zero]
    _ = 0 := zero_mul z

private theorem f4Gen_sq : f4Gen ^ 2 = f4Gen + 1 := by
  have h0 : f4Gen ^ 2 + f4Gen + 1 = 0 := by
    have h := AdjoinRoot.mk_self
      (f := (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)))
    rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
    exact h
  calc
    f4Gen ^ 2 = (f4Gen ^ 2 + f4Gen + 1) + (f4Gen + 1) := by
      have h1 := f4_isCharTwo f4Gen
      have h2 := f4_two_eq_zero
      linear_combination -h1 - h2
    _ = 0 + (f4Gen + 1) := by rw [h0]
    _ = f4Gen + 1 := zero_add _

private theorem f4Poly_monic :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := by
  have h1 : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).Monic := Polynomial.monic_X_pow 2
  have hdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).degree := by
    rw [Polynomial.degree_X_pow]
    have hle : (Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≤ 1 :=
      le_trans (Polynomial.degree_add_le _ _) (by simp)
    exact lt_of_le_of_lt hle (by decide)
  simpa [add_assoc] using h1.add_of_left hdeg

private theorem f4Poly_natDegree :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
  have hdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hle : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    omega
  have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg
  simpa [add_assoc] using h

private theorem f4_mem_four (z : F4) :
    z = 0 ∨ z = 1 ∨ z = f4Gen ∨ z = f4Gen + 1 := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    have hdiv := Polynomial.modByMonic_add_div p
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
    have hmk : AdjoinRoot.mk (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) p =
        AdjoinRoot.mk (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
          (p %ₘ (Polynomial.X ^ 2 + Polynomial.X + 1)) := by
      conv_lhs => rw [← hdiv]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk]
    have hf1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 1 := by
      intro h1
      have hd := f4Poly_natDegree
      rw [h1, Polynomial.natDegree_one] at hd
      omega
    have hlt : (p %ₘ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).natDegree <
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree :=
      Polynomial.natDegree_modByMonic_lt p f4Poly_monic hf1
    rw [f4Poly_natDegree] at hlt
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega :
      (p %ₘ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).natDegree ≤ 1)
    rw [hlin, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
    have hz : ∀ c : ZMod 2,
        AdjoinRoot.of (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) c = 0 ∨
          AdjoinRoot.of (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) c = 1 := by
      intro c
      fin_cases c
      · exact Or.inl (map_zero _)
      · exact Or.inr (map_one _)
    rcases hz ((p %ₘ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).coeff 1) with
      h1 | h1 <;>
    rcases hz ((p %ₘ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))).coeff 0) with
      h0 | h0 <;>
    rw [h1, h0] <;> simp [f4Gen]

/-- **Example 3.6(b)** (Section 3, p. 5): `F4 = ℤ_2[x]/(x^2 + x + 1)` belongs to `𝒱_2`. -/
theorem f4_inVarietyV : InVarietyV 2 F4 := by
  refine ⟨f4_isCharTwo, fun z => ?_⟩
  rcases f4_mem_four z with rfl | rfl | rfl | rfl
  · simp
  · simp
  · calc
      f4Gen ^ 4 = (f4Gen ^ 2) ^ 2 := by ring
      _ = (f4Gen + 1) ^ 2 := by rw [f4Gen_sq]
      _ = f4Gen ^ 2 + (1 + 1) * f4Gen + 1 := by ring
      _ = (f4Gen + 1) + 0 * f4Gen + 1 := by rw [f4Gen_sq, f4_two_eq_zero]
      _ = f4Gen + (1 + 1) := by ring
      _ = f4Gen := by rw [f4_two_eq_zero, add_zero]
  · calc
      (f4Gen + 1) ^ 4 = ((f4Gen + 1) ^ 2) ^ 2 := by ring
      _ = (f4Gen ^ 2 + (1 + 1) * f4Gen + 1) ^ 2 := by ring
      _ = ((f4Gen + 1) + 0 * f4Gen + 1) ^ 2 := by rw [f4Gen_sq, f4_two_eq_zero]
      _ = (f4Gen + (1 + 1)) ^ 2 := by ring
      _ = f4Gen ^ 2 := by rw [f4_two_eq_zero, add_zero]
      _ = f4Gen + 1 := f4Gen_sq

/-- **Example 3.6(b)** (Section 3, p. 5): `0, 1, x, x + 1` are pairwise distinct in `F4`. -/
theorem f4_elements_distinct :
    (0 : F4) ≠ 1 ∧ (0 : F4) ≠ f4Gen ∧ (0 : F4) ≠ f4Gen + 1 ∧
      (1 : F4) ≠ f4Gen ∧ (1 : F4) ≠ f4Gen + 1 ∧ f4Gen ≠ f4Gen + 1 := by
  have h10 : (1 : F4) ≠ 0 := by
    have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt f4Poly_monic
      (one_ne_zero : (1 : Polynomial (ZMod 2)) ≠ 0) (by rw [f4Poly_natDegree]; simp)
    simpa using h
  have hx0 : f4Gen ≠ 0 := by
    have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt f4Poly_monic Polynomial.X_ne_zero
      (by rw [f4Poly_natDegree]; simp)
    simpa [f4Gen] using h
  have hx10 : f4Gen + 1 ≠ 0 := by
    have hne : (Polynomial.X + 1 : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_add_C_ne_zero 1
    have hdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree := by
      rw [f4Poly_natDegree]
      have hle : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      omega
    have h := AdjoinRoot.mk_ne_zero_of_natDegree_lt f4Poly_monic hne hdeg
    simpa [f4Gen] using h
  refine ⟨h10.symm, hx0.symm, hx10.symm, ?_, ?_, ?_⟩
  · intro h
    exact hx10 ((add_eq_zero_iff_eq_of_isCharTwo f4_isCharTwo f4Gen 1).mpr h.symm)
  · intro h
    exact hx0 (add_right_cancel (h.symm.trans (zero_add (1 : F4)).symm))
  · intro h
    exact h10 (add_left_cancel (h.symm.trans (add_zero f4Gen).symm))

private theorem f4_cube_eq_one {u : F4} (hu : u = 1 ∨ u = f4Gen ∨ u = f4Gen + 1) :
    u ^ 3 = 1 := by
  rcases hu with rfl | rfl | rfl
  · norm_num
  · calc
      f4Gen ^ 3 = f4Gen * f4Gen ^ 2 := by ring
      _ = f4Gen * (f4Gen + 1) := by rw [f4Gen_sq]
      _ = f4Gen ^ 2 + f4Gen := by ring
      _ = (f4Gen + 1) + f4Gen := by rw [f4Gen_sq]
      _ = (f4Gen + f4Gen) + 1 := by ring
      _ = 1 := by rw [f4_isCharTwo f4Gen, zero_add]
  · calc
      (f4Gen + 1) ^ 3 = (f4Gen + 1) * (f4Gen + 1) ^ 2 := by ring
      _ = (f4Gen + 1) * (f4Gen ^ 2 + (1 + 1) * f4Gen + 1) := by ring
      _ = (f4Gen + 1) * ((f4Gen + 1) + 0 * f4Gen + 1) := by rw [f4Gen_sq, f4_two_eq_zero]
      _ = (f4Gen + 1) * (f4Gen + (1 + 1)) := by ring
      _ = (f4Gen + 1) * f4Gen := by rw [f4_two_eq_zero, add_zero]
      _ = f4Gen ^ 2 + f4Gen := by ring
      _ = (f4Gen + 1) + f4Gen := by rw [f4Gen_sq]
      _ = (f4Gen + f4Gen) + 1 := by ring
      _ = 1 := by rw [f4_isCharTwo f4Gen, zero_add]

private theorem f4_semilatticeInfOp_of_ne {u v : F4} (hne : u ≠ v) :
    semilatticeInfOp 2 u v = 0 := by
  have hR := inVarietyV_toIsCharTwoPowRing f4_inVarietyV
  have huv0 : u + v ≠ 0 := fun h => hne ((add_eq_zero_iff_eq_of_isCharTwo f4_isCharTwo u v).mp h)
  have huv_mem : u + v = 1 ∨ u + v = f4Gen ∨ u + v = f4Gen + 1 :=
    (f4_mem_four (u + v)).resolve_left huv0
  rw [semilatticeInfOp_eq_add_mul (by omega : 0 < 2) hR u v,
    show 2 ^ 2 - 1 = 3 by norm_num, posPow_eq_pow (u + v) (by omega : 0 < 3),
    f4_cube_eq_one huv_mem, mul_one, f4_isCharTwo u]

/-- **Example 3.6(b)** (Section 3, p. 5): Complete 16-entry multiplication table for
`semilatticeInfOp 2` on `{0, 1, x, x + 1}` in `F4`. -/
theorem f4_semilatticeInfOp_table :
    semilatticeInfOp 2 (0 : F4) 0 = 0 ∧
    semilatticeInfOp 2 (0 : F4) 1 = 0 ∧
    semilatticeInfOp 2 (0 : F4) f4Gen = 0 ∧
    semilatticeInfOp 2 (0 : F4) (f4Gen + 1) = 0 ∧
    semilatticeInfOp 2 (1 : F4) 0 = 0 ∧
    semilatticeInfOp 2 (1 : F4) 1 = 1 ∧
    semilatticeInfOp 2 (1 : F4) f4Gen = 0 ∧
    semilatticeInfOp 2 (1 : F4) (f4Gen + 1) = 0 ∧
    semilatticeInfOp 2 f4Gen 0 = 0 ∧
    semilatticeInfOp 2 f4Gen 1 = 0 ∧
    semilatticeInfOp 2 f4Gen f4Gen = f4Gen ∧
    semilatticeInfOp 2 f4Gen (f4Gen + 1) = 0 ∧
    semilatticeInfOp 2 (f4Gen + 1) 0 = 0 ∧
    semilatticeInfOp 2 (f4Gen + 1) 1 = 0 ∧
    semilatticeInfOp 2 (f4Gen + 1) f4Gen = 0 ∧
    semilatticeInfOp 2 (f4Gen + 1) (f4Gen + 1) = f4Gen + 1 := by
  have hR := inVarietyV_toIsCharTwoPowRing f4_inVarietyV
  rcases f4_elements_distinct with ⟨_, _, _, h1x, h1x1, hxx1⟩
  refine ⟨semilatticeInfOp_zero_left 2 0, semilatticeInfOp_zero_left 2 1,
    semilatticeInfOp_zero_left 2 f4Gen, semilatticeInfOp_zero_left 2 (f4Gen + 1),
    semilatticeInfOp_zero_right 2 1, semilatticeInfOp_self (by omega : 0 < 2) hR 1,
    f4_semilatticeInfOp_of_ne h1x, f4_semilatticeInfOp_of_ne h1x1,
    semilatticeInfOp_zero_right 2 f4Gen, f4_semilatticeInfOp_of_ne h1x.symm,
    semilatticeInfOp_self (by omega : 0 < 2) hR f4Gen, f4_semilatticeInfOp_of_ne hxx1,
    semilatticeInfOp_zero_right 2 (f4Gen + 1), f4_semilatticeInfOp_of_ne h1x1.symm,
    f4_semilatticeInfOp_of_ne hxx1.symm,
    semilatticeInfOp_self (by omega : 0 < 2) hR (f4Gen + 1)⟩

/-- **Example 3.6(b)** (Section 3, p. 5): Explicit non-distributivity witness in `F4`:
`(x + 1) ∧ (x + 1) ≠ (x ∧ (x + 1)) + (1 ∧ (x + 1))`. -/
theorem f4_not_distributive :
    semilatticeInfOp 2 (f4Gen + 1) (f4Gen + 1) ≠
      semilatticeInfOp 2 f4Gen (f4Gen + 1) + semilatticeInfOp 2 1 (f4Gen + 1) := by
  rcases f4_elements_distinct with ⟨_, _, h0x1, _, _, _⟩
  rcases f4_semilatticeInfOp_table with ⟨_, _, _, _, _, _, _, h1x1, _, _, _, hxx1, _, _, _, hdiag⟩
  rw [hdiag, hxx1, h1x1, add_zero]
  exact h0x1.symm

end Example36

end Papers.arxiv_2607_07323
