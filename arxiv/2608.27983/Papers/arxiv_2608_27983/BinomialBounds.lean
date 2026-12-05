module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Seress,
"On the number of $2$-dice games with prime power dice-size",
arXiv:2608.27983 (v1), https://arxiv.org/abs/2608.27983.
Original paper copyright (c) 2026 Daniel Seress, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial Identities, Balanced Ternary Tuples, and Bounds for Prime-Power Dice Games

Combinatorial formulas, trinomial identities, balanced ternary tuple enumerations, even-index
binomial power sums, modular congruences, and sharp rational and real upper and lower bounds
from Daniel Seress, *On the number of $2$-dice games with prime power dice-size*
(`arXiv:2608.27983v1`).

## Main declarations

- **Combinatorial count and trinomial identities**:
  - `Combinatorics.primePowGameFormula`, `Combinatorics.primePowGameFormula_def`,
    `Combinatorics.primePowGameFormula_zero`, `Combinatorics.primePowGameFormula_one`,
    `Combinatorics.primePowGameFormula_two`, `Combinatorics.primePowGameFormula_three`,
    `Combinatorics.primePowGameFormula_four`.
  - `Combinatorics.choose_mul_choose_sub_eq`,
    `Combinatorics.choose_mul_choose_mul_factorial`,
    `Combinatorics.choose_mul_choose_eq_factorial_div_rat`,
    `Combinatorics.primePowGameFormula_eq_sum_choose_sub`,
    `Combinatorics.primePowGameFormula_eq_sum_factorial_div`.
- **Balanced ternary exponent tuples (`Fin k → Fin 3`)**:
  - `Combinatorics.card_eq_two_eq_card_eq_zero_of_sum_eq`,
    `Combinatorics.two_mul_card_eq_two_le_of_sum_eq`,
    `Combinatorics.eq_const_one_iff_card_eq_two_eq_zero`,
    `Combinatorics.card_balancedTernary_of_card_two`,
    `Combinatorics.card_nonstandard_balancedTernary`.
- **Even-index binomial sums and modular congruences**:
  - `Combinatorics.two_mul_sum_choose_even_mul_two_pow_int`,
    `Combinatorics.sum_choose_even_mul_two_pow_rat`,
    `Combinatorics.sum_choose_even_mul_two_pow_real`,
    `Combinatorics.three_pow_add_neg_one_pow_modEq_mul_four`,
    `Combinatorics.three_pow_add_neg_one_pow_modEq_four`,
    `Combinatorics.two_dvd_three_pow_add_neg_one_pow`,
    `Combinatorics.half_three_pow_add_neg_one_pow_modEq_two`,
    `Combinatorics.sum_Icc_choose_even_mul_two_pow_rat`,
    `Combinatorics.sum_Icc_choose_even_mul_two_pow_real`.
- **Central binomial upper bounds and game-count upper bounds**:
  - `Combinatorics.choose_two_mul_le_sum_odd_choose`,
    `Combinatorics.sum_odd_choose_two_mul_rat`,
    `Combinatorics.choose_two_mul_lt_sum_odd_choose`,
    `Combinatorics.choose_two_mul_lt_sum_even_choose`,
    `Combinatorics.sum_even_choose_two_mul_rat`,
    `Combinatorics.choose_two_mul_le_half_two_pow_rat`,
    `Combinatorics.choose_two_mul_lt_half_two_pow_rat_iff`,
    `Combinatorics.primePowGameFormula_le_upper_rat`,
    `Combinatorics.primePowGameFormula_le_upper_real`,
    `Combinatorics.primePowGameFormula_lt_upper_rat`,
    `Combinatorics.primePowGameFormula_lt_upper_real`.
- **Central binomial lower bounds and game-count lower bounds**:
  - `Combinatorics.two_pow_div_two_mul_le_choose_two_mul_rat`,
    `Combinatorics.two_pow_div_lt_two_pow_div_two_mul_rat`,
    `Combinatorics.lower_le_primePowGameFormula_rat`,
    `Combinatorics.lower_le_primePowGameFormula_real`,
    `Combinatorics.lower_lt_primePowGameFormula_rat`,
    `Combinatorics.lower_lt_primePowGameFormula_real`.

## Source correspondence

- Small-exponent values $S(2, p^k)$ for $k \in \{1, 2, 3\}$ and $k = 4$ (`arXiv:2608.27983v1`,
  lines 83–87, 97): `Combinatorics.primePowGameFormula_one`,
  `Combinatorics.primePowGameFormula_two`, `Combinatorics.primePowGameFormula_three`,
  `Combinatorics.primePowGameFormula_four`.
- Trinomial identities and balanced ternary counting proof of the combinatorial formula for
  $S(2, p^k)$ (`arXiv:2608.27983v1`, Theorem 0.0.4 proof, lines 92–97):
  `Combinatorics.primePowGameFormula`, `Combinatorics.choose_mul_choose_sub_eq`,
  `Combinatorics.choose_mul_choose_mul_factorial`,
  `Combinatorics.choose_mul_choose_eq_factorial_div_rat`,
  `Combinatorics.primePowGameFormula_eq_sum_choose_sub`,
  `Combinatorics.primePowGameFormula_eq_sum_factorial_div`,
  `Combinatorics.card_eq_two_eq_card_eq_zero_of_sum_eq`,
  `Combinatorics.two_mul_card_eq_two_le_of_sum_eq`,
  `Combinatorics.eq_const_one_iff_card_eq_two_eq_zero`,
  `Combinatorics.card_balancedTernary_of_card_two`,
  `Combinatorics.card_nonstandard_balancedTernary`.
- Lemma 0.0.5 and modular congruences (`arXiv:2608.27983v1`, lines 98–107):
  `Combinatorics.two_mul_sum_choose_even_mul_two_pow_int`,
  `Combinatorics.sum_choose_even_mul_two_pow_rat`,
  `Combinatorics.sum_choose_even_mul_two_pow_real`,
  `Combinatorics.three_pow_add_neg_one_pow_modEq_mul_four`,
  `Combinatorics.three_pow_add_neg_one_pow_modEq_four`,
  `Combinatorics.two_dvd_three_pow_add_neg_one_pow`,
  `Combinatorics.half_three_pow_add_neg_one_pow_modEq_two`,
  `Combinatorics.sum_Icc_choose_even_mul_two_pow_rat`,
  `Combinatorics.sum_Icc_choose_even_mul_two_pow_real`.
- Upper bound derivation for $S(2, p^k)$ (`arXiv:2608.27983v1`, Theorem 0.0.4 proof,
  lines 109–118): `Combinatorics.choose_two_mul_le_sum_odd_choose`,
  `Combinatorics.sum_odd_choose_two_mul_rat`, `Combinatorics.choose_two_mul_lt_sum_odd_choose`,
  `Combinatorics.choose_two_mul_lt_sum_even_choose`, `Combinatorics.sum_even_choose_two_mul_rat`,
  `Combinatorics.choose_two_mul_le_half_two_pow_rat`,
  `Combinatorics.choose_two_mul_lt_half_two_pow_rat_iff`,
  `Combinatorics.primePowGameFormula_le_upper_rat`,
  `Combinatorics.primePowGameFormula_le_upper_real`,
  `Combinatorics.primePowGameFormula_lt_upper_rat`,
  `Combinatorics.primePowGameFormula_lt_upper_real`.
- Lower bound derivation for $S(2, p^k)$ (`arXiv:2608.27983v1`, Theorem 0.0.4 proof,
  lines 119–128): `Combinatorics.two_pow_div_two_mul_le_choose_two_mul_rat`,
  `Combinatorics.two_pow_div_lt_two_pow_div_two_mul_rat`,
  `Combinatorics.lower_le_primePowGameFormula_rat`,
  `Combinatorics.lower_le_primePowGameFormula_real`,
  `Combinatorics.lower_lt_primePowGameFormula_rat`,
  `Combinatorics.lower_lt_primePowGameFormula_real`.

## Formalization Notes

None.
-/

public section

namespace Combinatorics

/-! ### Combinatorial formula and trinomial identities -/

/-- Combinatorial count $\sum_{l=1}^{\lfloor k/2 \rfloor} \binom{2l}{l} \binom{k}{2l}$ of
nonstandard solutions to a $2$-dice game of prime-power dice-size $p^k$. -/
def primePowGameFormula (k : ℕ) : ℕ :=
  ∑ l ∈ Finset.Icc 1 (k / 2), (2 * l).choose l * k.choose (2 * l)

/-- Unfolding equation for `primePowGameFormula`. -/
theorem primePowGameFormula_def (k : ℕ) :
    primePowGameFormula k = ∑ l ∈ Finset.Icc 1 (k / 2), (2 * l).choose l * k.choose (2 * l) := by
  rfl

@[simp, grind =]
theorem primePowGameFormula_zero : primePowGameFormula 0 = 0 := by
  rw [primePowGameFormula_def]
  simp

@[simp, grind =]
theorem primePowGameFormula_one : primePowGameFormula 1 = 0 := by
  rw [primePowGameFormula_def]
  simp

@[simp, grind =]
theorem primePowGameFormula_two : primePowGameFormula 2 = 2 := by
  rw [primePowGameFormula_def]
  norm_num

@[simp, grind =]
theorem primePowGameFormula_three : primePowGameFormula 3 = 6 := by
  rw [primePowGameFormula_def]
  norm_num

@[simp, grind =]
theorem primePowGameFormula_four : primePowGameFormula 4 = 18 := by
  rw [primePowGameFormula_def, show (4 : ℕ) / 2 = 1 + 1 by rfl,
    Finset.sum_Icc_succ_top (Nat.le_succ 1), Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose_two_right]

/-- Factorial form $\binom{k}{2l} \binom{2l}{l} l!^2 (k - 2l)! = k!$ for $2l \le k$. -/
theorem choose_mul_choose_mul_factorial {k l : ℕ} (hl : 2 * l ≤ k) :
    k.choose (2 * l) * (2 * l).choose l * (l.factorial ^ 2 * (k - 2 * l).factorial) =
      k.factorial := by
  have h2l : (2 * l).choose l * l.factorial ^ 2 = (2 * l).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left l zero_lt_two)
    have hsub : 2 * l - l = l := by omega
    rw [hsub] at h
    calc (2 * l).choose l * l.factorial ^ 2
        = (2 * l).choose l * l.factorial * l.factorial := by ring
      _ = (2 * l).factorial := h
  calc k.choose (2 * l) * (2 * l).choose l * (l.factorial ^ 2 * (k - 2 * l).factorial)
      = k.choose (2 * l) * ((2 * l).choose l * l.factorial ^ 2) * (k - 2 * l).factorial := by ring
    _ = k.choose (2 * l) * (2 * l).factorial * (k - 2 * l).factorial := by rw [h2l]
    _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hl

/-- Trinomial identity $\binom{k}{l} \binom{k - l}{l} = \binom{k}{2l} \binom{2l}{l}$ for
$2l \le k$. -/
theorem choose_mul_choose_sub_eq {k l : ℕ} (hl : 2 * l ≤ k) :
    k.choose l * (k - l).choose l = k.choose (2 * l) * (2 * l).choose l := by
  have hpos : 0 < l.factorial ^ 2 * (k - 2 * l).factorial := by positivity
  apply Nat.mul_right_cancel hpos
  rw [choose_mul_choose_mul_factorial hl]
  have hkl : (k - l).choose l * l.factorial * (k - 2 * l).factorial = (k - l).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ k - l by omega)
    have hsub : k - l - l = k - 2 * l := by omega
    rwa [hsub] at h
  calc k.choose l * (k - l).choose l * (l.factorial ^ 2 * (k - 2 * l).factorial)
      = k.choose l * l.factorial *
          ((k - l).choose l * l.factorial * (k - 2 * l).factorial) := by ring
    _ = k.choose l * l.factorial * (k - l).factorial := by rw [hkl]
    _ = k.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)

/-- Rational quotient form $\binom{k}{2l} \binom{2l}{l} = \frac{k!}{l!^2 (k - 2l)!}$ for
$2l \le k$. -/
theorem choose_mul_choose_eq_factorial_div_rat {k l : ℕ} (hl : 2 * l ≤ k) :
    ((k.choose (2 * l) * (2 * l).choose l : ℕ) : ℚ) =
      (k.factorial : ℚ) / ((l.factorial : ℚ) ^ 2 * ((k - 2 * l).factorial : ℚ)) := by
  have hpos : (0 : ℚ) < (l.factorial : ℚ) ^ 2 * ((k - 2 * l).factorial : ℚ) := by positivity
  rw [eq_div_iff hpos.ne']
  exact_mod_cast choose_mul_choose_mul_factorial hl

/-- Reformulation of `primePowGameFormula` as $\sum_{l=1}^{\lfloor k/2 \rfloor} \binom{k}{l}
\binom{k - l}{l}$. -/
theorem primePowGameFormula_eq_sum_choose_sub (k : ℕ) :
    primePowGameFormula k = ∑ l ∈ Finset.Icc 1 (k / 2), k.choose l * (k - l).choose l := by
  rw [primePowGameFormula_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h2l : 2 * l ≤ k := by
    rw [Finset.mem_Icc] at hl
    omega
  rw [choose_mul_choose_sub_eq h2l, mul_comm]

/-- Reformulation of `primePowGameFormula` as $\sum_{l=1}^{\lfloor k/2 \rfloor}
\frac{k!}{l!^2 (k - 2l)!}$. -/
theorem primePowGameFormula_eq_sum_factorial_div (k : ℕ) :
    primePowGameFormula k =
      ∑ l ∈ Finset.Icc 1 (k / 2), k.factorial / (l.factorial ^ 2 * (k - 2 * l).factorial) := by
  rw [primePowGameFormula_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h2l : 2 * l ≤ k := by
    rw [Finset.mem_Icc] at hl
    omega
  have hpos : 0 < l.factorial ^ 2 * (k - 2 * l).factorial := by positivity
  rw [mul_comm, ← choose_mul_choose_mul_factorial h2l, Nat.mul_div_cancel _ hpos]

/-! ### Balanced ternary exponent tuples -/

private lemma card_ternary_partition {k : ℕ} (u : Fin k → Fin 3) :
    (Finset.univ.filter fun j : Fin k ↦ u j = 0).card +
      (Finset.univ.filter fun j : Fin k ↦ u j = 1).card +
      (Finset.univ.filter fun j : Fin k ↦ u j = 2).card = k ∧
    (∑ j : Fin k, (u j : ℕ)) =
      (Finset.univ.filter fun j : Fin k ↦ u j = 1).card +
        2 * (Finset.univ.filter fun j : Fin k ↦ u j = 2).card := by
  set s0 := Finset.univ.filter fun j : Fin k ↦ u j = 0
  set s1 := Finset.univ.filter fun j : Fin k ↦ u j = 1
  set s2 := Finset.univ.filter fun j : Fin k ↦ u j = 2
  have hdisj01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
    rw [h0] at h1; nomatch h1
  have hdisj012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun j hj h2 ↦ by
    rcases Finset.mem_union.mp hj with h0 | h1
    · have h0' := (Finset.mem_filter.mp h0).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h0'] at h2'; nomatch h2'
    · have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      rw [h1'] at h2'; nomatch h2'
  have hunion : s0 ∪ s1 ∪ s2 = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s0, s1,
      s2]
    rcases u j with ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv' with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  have hcard : s0.card + s1.card + s2.card = k := by
    calc s0.card + s1.card + s2.card
        = (s0 ∪ s1).card + s2.card := by rw [Finset.card_union_of_disjoint hdisj01]
      _ = (s0 ∪ s1 ∪ s2).card := (Finset.card_union_of_disjoint hdisj012).symm
      _ = (Finset.univ : Finset (Fin k)).card := by rw [hunion]
      _ = k := by simp
  have hsum : (∑ j : Fin k, (u j : ℕ)) = s1.card + 2 * s2.card := by
    rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
    have hs0 : ∑ j ∈ s0, (u j : ℕ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; rfl
    have hs1 : ∑ j ∈ s1, (u j : ℕ) = s1.card := by
      have : ∀ j ∈ s1, (u j : ℕ) = 1 := fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ j ∈ s2, (u j : ℕ) = 2 * s2.card := by
      have : ∀ j ∈ s2, (u j : ℕ) = 2 := fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs0, hs1, hs2, zero_add]
  exact ⟨hcard, hsum⟩

/-- For any tuple $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ summing to $k$, the number of entries
equal to $2$ equals the number of entries equal to $0$. -/
theorem card_eq_two_eq_card_eq_zero_of_sum_eq {k : ℕ} {u : Fin k → Fin 3}
    (hu : ∑ j : Fin k, (u j : ℕ) = k) :
    (Finset.univ.filter fun j : Fin k ↦ u j = 2).card =
      (Finset.univ.filter fun j : Fin k ↦ u j = 0).card := by
  obtain ⟨hcard, hsum⟩ := card_ternary_partition u
  omega

/-- For any tuple $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ summing to $k$, twice the number of
entries equal to $2$ is at most $k$. -/
theorem two_mul_card_eq_two_le_of_sum_eq {k : ℕ} {u : Fin k → Fin 3}
    (hu : ∑ j : Fin k, (u j : ℕ) = k) :
    2 * (Finset.univ.filter fun j : Fin k ↦ u j = 2).card ≤ k := by
  obtain ⟨hcard, hsum⟩ := card_ternary_partition u
  omega

private lemma fin3_eq_one_of_ne {x : Fin 3} (h0 : x ≠ 0) (h2 : x ≠ 2) : x = 1 := by
  have hv : x.val < 3 := x.isLt
  have hv0 : x.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
  have hv2 : x.val ≠ 2 := fun h ↦ h2 (Fin.ext h)
  exact Fin.ext (show x.val = 1 by omega)

/-- A tuple $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ summing to $k$ is identically $1$ if and only
if no coordinate of $u$ equals $2$. -/
theorem eq_const_one_iff_card_eq_two_eq_zero {k : ℕ} {u : Fin k → Fin 3}
    (hu : ∑ j : Fin k, (u j : ℕ) = k) :
    (u = fun _ ↦ 1) ↔ (Finset.univ.filter fun j : Fin k ↦ u j = 2).card = 0 := by
  constructor
  · rintro rfl
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ h
    nomatch h
  · intro h2
    have h0 : (Finset.univ.filter fun j : Fin k ↦ u j = 0).card = 0 := by
      rw [← card_eq_two_eq_card_eq_zero_of_sum_eq hu, h2]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h2 h0
    funext j
    exact fin3_eq_one_of_ne (h0 (Finset.mem_univ j)) (h2 (Finset.mem_univ j))

/-- The number of balanced ternary tuples $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ summing to $k$
with exactly $l$ entries equal to $2$ is $\binom{k}{l} \binom{k - l}{l}$ for $2l \le k$. -/
theorem card_balancedTernary_of_card_two {k l : ℕ} (hl : 2 * l ≤ k) :
    (Finset.univ.filter fun u : Fin k → Fin 3 ↦
      (∑ j : Fin k, (u j : ℕ)) = k ∧
        (Finset.univ.filter fun j : Fin k ↦ u j = 2).card = l).card =
      k.choose l * (k - l).choose l := by
  let S := ((Finset.univ : Finset (Fin k)).powersetCard l).sigma
    fun A ↦ ((Finset.univ : Finset (Fin k)) \ A).powersetCard l
  have hScard : S.card = k.choose l * (k - l).choose l := by
    rw [Finset.card_sigma]
    have hinner : ∀ A ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
        (((Finset.univ : Finset (Fin k)) \ A).powersetCard l).card = (k - l).choose l := by
      intro A hA
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        (Finset.mem_powersetCard.mp hA).2, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← hScard]
  refine Finset.card_bij
    (fun u _ ↦ ⟨Finset.univ.filter fun j : Fin k ↦ u j = 2,
      Finset.univ.filter fun j : Fin k ↦ u j = 0⟩) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hsum, hc2⟩ := (Finset.mem_filter.mp hu).2
    have hc0 : (Finset.univ.filter fun j : Fin k ↦ u j = 0).card = l := by
      rw [← card_eq_two_eq_card_eq_zero_of_sum_eq hsum, hc2]
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hc2⟩, ?_, hc0⟩
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ j, fun hj2 ↦ ?_⟩
    have h0 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rw [h0] at h2; nomatch h2
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Sigma.mk.inj_iff] at heq
    obtain ⟨heq2, heq0⟩ := heq
    have heq0' : (Finset.univ.filter fun j : Fin k ↦ u₁ j = 0) =
        Finset.univ.filter fun j : Fin k ↦ u₂ j = 0 := eq_of_heq heq0
    rw [Finset.ext_iff] at heq2 heq0'
    funext j
    by_cases h2 : u₁ j = 2
    · have hj := (heq2 j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩)
      rw [h2, (Finset.mem_filter.mp hj).2]
    · by_cases h0 : u₁ j = 0
      · have hj := (heq0' j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        rw [h0, (Finset.mem_filter.mp hj).2]
      · have hj2 : u₂ j ≠ 2 := fun h ↦ h2 <|
          (Finset.mem_filter.mp ((heq2 j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))).2
        have hj0 : u₂ j ≠ 0 := fun h ↦ h0 <|
          (Finset.mem_filter.mp ((heq0' j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))).2
        rw [fin3_eq_one_of_ne h0 h2, fin3_eq_one_of_ne hj0 hj2]
  · rintro ⟨A, B⟩ hAB
    rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
    obtain ⟨⟨hAu, hAcard⟩, hBsdiff, hBcard⟩ := hAB
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB ↦
      (Finset.mem_sdiff.mp (hBsdiff hjB)).2 hjA
    let u : Fin k → Fin 3 := fun j ↦ if j ∈ A then 2 else if j ∈ B then 0 else 1
    have hfilt2 : (Finset.univ.filter fun j : Fin k ↦ u j = 2) = A := by
      ext j
      rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hj⟩ ↦ ?_, fun hjA ↦ ⟨Finset.mem_univ j, ite_eq_left hjA⟩⟩
      dsimp only [u] at hj
      by_cases hjA : j ∈ A
      · exact hjA
      · rw [ite_eq_right hjA] at hj
        by_cases hjB : j ∈ B
        · rw [ite_eq_left hjB] at hj; nomatch hj
        · rw [ite_eq_right hjB] at hj; nomatch hj
    have hfilt0 : (Finset.univ.filter fun j : Fin k ↦ u j = 0) = B := by
      ext j
      rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hj⟩ ↦ ?_, fun hjB ↦ ⟨Finset.mem_univ j, ?_⟩⟩
      · dsimp only [u] at hj
        by_cases hjA : j ∈ A
        · rw [ite_eq_left hjA] at hj; nomatch hj
        · rw [ite_eq_right hjA] at hj
          by_cases hjB : j ∈ B
          · exact hjB
          · rw [ite_eq_right hjB] at hj; nomatch hj
      · have hjA : j ∉ A := fun hjA ↦ Finset.disjoint_left.mp hdisj hjA hjB
        dsimp only [u]
        rw [ite_eq_right hjA, ite_eq_left hjB]
    obtain ⟨hpart, hsum⟩ := card_ternary_partition u
    rw [hfilt2, hfilt0, hAcard, hBcard] at hpart
    rw [hfilt2, hAcard] at hsum
    have h1card : (Finset.univ.filter fun j : Fin k ↦ u j = 1).card = k - 2 * l := by omega
    have hu_sum : (∑ j : Fin k, (u j : ℕ)) = k := by
      rw [hsum, h1card]
      exact Nat.sub_add_cancel hl
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_sum, ?_⟩, ?_⟩
    · rw [hfilt2, hAcard]
    · exact Sigma.ext hfilt2 (heq_of_eq hfilt0)

/-- The number of non-constant-one tuples $u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ summing to $k$
equals `primePowGameFormula k`. -/
theorem card_nonstandard_balancedTernary (k : ℕ) :
    (Finset.univ.filter fun u : Fin k → Fin 3 ↦
      (∑ j : Fin k, (u j : ℕ)) = k ∧ u ≠ fun _ ↦ 1).card =
      primePowGameFormula k := by
  let U := Finset.univ.filter fun u : Fin k → Fin 3 ↦
    (∑ j : Fin k, (u j : ℕ)) = k ∧ u ≠ fun _ ↦ 1
  let c2 : (Fin k → Fin 3) → ℕ := fun u ↦ (Finset.univ.filter fun j : Fin k ↦ u j = 2).card
  have hmaps : ∀ u ∈ U, c2 u ∈ Finset.Icc 1 (k / 2) := by
    intro u hu
    obtain ⟨hsum, hne⟩ := (Finset.mem_filter.mp hu).2
    have hle : 2 * c2 u ≤ k := two_mul_card_eq_two_le_of_sum_eq hsum
    have hne0 : c2 u ≠ 0 := mt (eq_const_one_iff_card_eq_two_eq_zero hsum).mpr hne
    rw [Finset.mem_Icc]
    omega
  rw [show U.card = ∑ l ∈ Finset.Icc 1 (k / 2), (U.filter fun u ↦ c2 u = l).card from
    Finset.card_eq_sum_card_fiberwise hmaps, primePowGameFormula_eq_sum_choose_sub]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have h2l : 2 * l ≤ k := by omega
  have hfib : (U.filter fun u ↦ c2 u = l) =
      Finset.univ.filter fun u : Fin k → Fin 3 ↦ (∑ j : Fin k, (u j : ℕ)) = k ∧ c2 u = l := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
    refine ⟨fun ⟨⟨hsum, _⟩, hc⟩ ↦ ⟨hsum, hc⟩, fun ⟨hsum, hc⟩ ↦ ⟨⟨hsum, ?_⟩, hc⟩⟩
    rw [ne_eq, eq_const_one_iff_card_eq_two_eq_zero hsum]
    change c2 u ≠ 0
    omega
  rw [hfib]
  exact card_balancedTernary_of_card_two h2l

/-! ### Even-index and odd-index binomial power sums and modular congruences -/

private lemma sum_filter_even_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ (Finset.range (n + 1)).filter Even, f m =
      ∑ l ∈ Finset.range (n / 2 + 1), f (2 * l) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ 2 * l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), even_two_mul l⟩
  · intro l₁ _ l₂ _ h
    omega
  · intro m hm
    obtain ⟨hmr, hme⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmr
    obtain ⟨l, rfl⟩ := hme
    exact ⟨l, Finset.mem_range.mpr (by omega), by ring⟩
  · intro _ _
    rfl

private lemma sum_filter_not_even_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬Even m), f m =
      ∑ l ∈ Finset.range ((n + 1) / 2), f (2 * l + 1) := by
  symm
  refine Finset.sum_bij (fun l _ ↦ 2 * l + 1) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.not_even_iff_odd]
    exact ⟨l, rfl⟩
  · intro l₁ _ l₂ _ h
    omega
  · intro m hm
    obtain ⟨hmr, hmo⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_range] at hmr
    rw [Nat.not_even_iff_odd] at hmo
    obtain ⟨l, rfl⟩ := hmo
    exact ⟨l, Finset.mem_range.mpr (by omega), rfl⟩
  · intro _ _
    rfl

private lemma two_mul_sum_choose_even_pow_int (n : ℕ) (x : ℤ) :
    2 * ∑ l ∈ Finset.range (n / 2 + 1), (n.choose (2 * l) : ℤ) * x ^ (2 * l) =
      (1 + x) ^ n + (1 - x) ^ n := by
  have h1 : (1 + x) ^ n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℤ) * x ^ m := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 : (1 - x) ^ n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℤ) * (-x) ^ m := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
    (fun m ↦ (n.choose m : ℤ) * x ^ m + (n.choose m : ℤ) * (-x) ^ m)).symm
  rw [hsplit]
  have hodd : ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ ¬Even m),
      ((n.choose m : ℤ) * x ^ m + (n.choose m : ℤ) * (-x) ^ m) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have ho : Odd m := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2
    rw [ho.neg_pow]
    ring
  rw [hodd, add_zero, sum_filter_even_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(even_two_mul l).neg_pow]
  ring

/-- Double-sum identity $2 \sum_{l=0}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} = 3^k + (-1)^k$
over $\mathbb{Z}$. -/
theorem two_mul_sum_choose_even_mul_two_pow_int (k : ℕ) :
    2 * ∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℤ) * 2 ^ (2 * l) =
      3 ^ k + (-1 : ℤ) ^ k := by
  simpa using two_mul_sum_choose_even_pow_int k 2

/-- Even-index weighted binomial sum $\sum_{l=0}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} =
\frac{3^k + (-1)^k}{2}$ over $\mathbb{Q}$. -/
theorem sum_choose_even_mul_two_pow_rat (k : ℕ) :
    ∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l) =
      (3 ^ k + (-1 : ℚ) ^ k) / 2 := by
  have h : (2 : ℚ) * ∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l) =
      3 ^ k + (-1 : ℚ) ^ k := by
    exact_mod_cast two_mul_sum_choose_even_mul_two_pow_int k
  linarith

/-- Even-index weighted binomial sum $\sum_{l=0}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} =
\frac{3^k + (-1)^k}{2}$ over $\mathbb{R}$. -/
theorem sum_choose_even_mul_two_pow_real (k : ℕ) :
    ∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℝ) * 2 ^ (2 * l) =
      (3 ^ k + (-1 : ℝ) ^ k) / 2 := by
  have h : (2 : ℝ) * ∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℝ) * 2 ^ (2 * l) =
      3 ^ k + (-1 : ℝ) ^ k := by
    exact_mod_cast two_mul_sum_choose_even_mul_two_pow_int k
  linarith

/-- Congruence $3^k + (-1)^k \equiv 2 \cdot (-1)^k \pmod{4}$ for every natural number $k$. -/
theorem three_pow_add_neg_one_pow_modEq_mul_four (k : ℕ) :
    (3 : ℤ) ^ k + (-1 : ℤ) ^ k ≡ 2 * (-1 : ℤ) ^ k [ZMOD 4] := by
  have h3 : (3 : ℤ) ≡ -1 [ZMOD 4] := rfl
  have hpow : (3 : ℤ) ^ k ≡ (-1 : ℤ) ^ k [ZMOD 4] := h3.pow k
  simpa [two_mul] using hpow.add_right ((-1 : ℤ) ^ k)

/-- Congruence $3^k + (-1)^k \equiv 2 \pmod{4}$ for every natural number $k$. -/
theorem three_pow_add_neg_one_pow_modEq_four (k : ℕ) :
    (3 : ℤ) ^ k + (-1 : ℤ) ^ k ≡ 2 [ZMOD 4] := by
  refine (three_pow_add_neg_one_pow_modEq_mul_four k).trans ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, mul_one]
  · rw [hk.neg_one_pow]
    rfl

/-- Every integer $3^k + (-1)^k$ is even. -/
theorem two_dvd_three_pow_add_neg_one_pow (k : ℕ) :
    (2 : ℤ) ∣ (3 : ℤ) ^ k + (-1 : ℤ) ^ k :=
  ⟨∑ l ∈ Finset.range (k / 2 + 1), (k.choose (2 * l) : ℤ) * 2 ^ (2 * l),
    (two_mul_sum_choose_even_mul_two_pow_int k).symm⟩

/-- Exact half-sum congruence $\frac{3^k + (-1)^k}{2} \equiv 1 \pmod{2}$ for every natural number
$k$. -/
theorem half_three_pow_add_neg_one_pow_modEq_two (k : ℕ) :
    ((3 : ℤ) ^ k + (-1 : ℤ) ^ k) / 2 ≡ 1 [ZMOD 2] := by
  have h4 := three_pow_add_neg_one_pow_modEq_four k
  rw [Int.ModEq] at h4 ⊢
  omega

/-- Shifted even-index binomial sum $\sum_{l=1}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} =
\frac{3^k + (-1)^k}{2} - 1$ over $\mathbb{Q}$. -/
theorem sum_Icc_choose_even_mul_two_pow_rat (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 (k / 2), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l) =
      (3 ^ k + (-1 : ℚ) ^ k) / 2 - 1 := by
  have hrange : Finset.range (k / 2 + 1) = insert 0 (Finset.Icc 1 (k / 2)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (k / 2) := by simp
  have hsum := sum_choose_even_mul_two_pow_rat k
  rw [hrange, Finset.sum_insert h0] at hsum
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hsum
  linarith

/-- Shifted even-index binomial sum $\sum_{l=1}^{\lfloor k/2 \rfloor} \binom{k}{2l} 2^{2l} =
\frac{3^k + (-1)^k}{2} - 1$ over $\mathbb{R}$. -/
theorem sum_Icc_choose_even_mul_two_pow_real (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 (k / 2), (k.choose (2 * l) : ℝ) * 2 ^ (2 * l) =
      (3 ^ k + (-1 : ℝ) ^ k) / 2 - 1 := by
  have hrange : Finset.range (k / 2 + 1) = insert 0 (Finset.Icc 1 (k / 2)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 (k / 2) := by simp
  have hsum := sum_choose_even_mul_two_pow_real k
  rw [hrange, Finset.sum_insert h0] at hsum
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hsum
  linarith

/-! ### Central binomial upper bounds and game-count upper bounds -/

/-- For odd $l \ge 1$, the central binomial coefficient $\binom{2l}{l}$ is bounded above by the sum
of odd-index binomial coefficients $\sum_{i=0}^{l-1} \binom{2l}{2i + 1}$. -/
theorem choose_two_mul_le_sum_odd_choose {l : ℕ} (hl_odd : Odd l) (hl : 1 ≤ l) :
    (2 * l).choose l ≤ ∑ i ∈ Finset.range l, (2 * l).choose (2 * i + 1) := by
  have hmem : (l - 1) / 2 ∈ Finset.range l :=
    Finset.mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Nat.sub_lt hl zero_lt_one))
  have hidx : 2 * ((l - 1) / 2) + 1 = l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  simpa only [hidx] using
    Finset.single_le_sum (f := fun i ↦ (2 * l).choose (2 * i + 1)) (fun _ _ ↦ Nat.zero_le _) hmem

/-- For $l \ge 1$, the sum of even-index binomial coefficients of row $2l$ equals
$\frac{1}{2} \cdot 2^{2l}$ over $\mathbb{Q}$. -/
theorem sum_even_choose_two_mul_rat {l : ℕ} (hl : 1 ≤ l) :
    ∑ i ∈ Finset.range (l + 1), ((2 * l).choose (2 * i) : ℚ) = (1 / 2 : ℚ) * 2 ^ (2 * l) := by
  have h := two_mul_sum_choose_even_pow_int (2 * l) 1
  have hdiv : 2 * l / 2 = l := by omega
  have h0 : (0 : ℤ) ^ (2 * l) = 0 := zero_pow (by omega)
  rw [hdiv, sub_self, h0, add_zero] at h
  have hq : (2 : ℚ) * ∑ i ∈ Finset.range (l + 1), ((2 * l).choose (2 * i) : ℚ) = 2 ^ (2 * l) := by
    simpa using congrArg (Int.cast (R := ℚ)) h
  linarith

/-- For $l \ge 1$, the sum of odd-index binomial coefficients of row $2l$ equals
$\frac{1}{2} \cdot 2^{2l}$ over $\mathbb{Q}$. -/
theorem sum_odd_choose_two_mul_rat {l : ℕ} (hl : 1 ≤ l) :
    ∑ i ∈ Finset.range l, ((2 * l).choose (2 * i + 1) : ℚ) = (1 / 2 : ℚ) * 2 ^ (2 * l) := by
  have htot : (∑ m ∈ Finset.range (2 * l + 1), ((2 * l).choose m : ℚ)) = 2 ^ (2 * l) := by
    exact_mod_cast Nat.sum_range_choose (2 * l)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * l + 1)) Even
    (fun m ↦ ((2 * l).choose m : ℚ))).symm
  rw [hsplit, sum_filter_even_range, sum_filter_not_even_range] at htot
  have hdiv1 : 2 * l / 2 = l := by omega
  have hdiv2 : (2 * l + 1) / 2 = l := by omega
  rw [hdiv1, hdiv2, sum_even_choose_two_mul_rat hl] at htot
  linarith

/-- For odd $l \ge 3$, the central binomial coefficient $\binom{2l}{l}$ is strictly less than
$\sum_{i=0}^{l-1} \binom{2l}{2i + 1}$. -/
theorem choose_two_mul_lt_sum_odd_choose {l : ℕ} (hl_odd : Odd l) (hl : 3 ≤ l) :
    (2 * l).choose l < ∑ i ∈ Finset.range l, (2 * l).choose (2 * i + 1) := by
  let i₀ := (l - 1) / 2
  have hne : 0 ≠ i₀ := by omega
  have hidx : 2 * i₀ + 1 = l := by
    obtain ⟨m, rfl⟩ := hl_odd
    omega
  have hsub : ({0, i₀} : Finset ℕ) ⊆ Finset.range l := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (2 * l).choose (2 * i + 1)) hsub
  rw [Finset.sum_pair hne, mul_zero, zero_add, Nat.choose_one_right, hidx] at hle
  omega

/-- For even $l \ge 2$, the central binomial coefficient $\binom{2l}{l}$ is strictly less than
$\sum_{i=0}^{l} \binom{2l}{2i}$. -/
theorem choose_two_mul_lt_sum_even_choose {l : ℕ} (hl_even : Even l) (hl : 2 ≤ l) :
    (2 * l).choose l < ∑ i ∈ Finset.range (l + 1), (2 * l).choose (2 * i) := by
  let i₀ := l / 2
  have hne : 0 ≠ i₀ := by omega
  have hidx : 2 * i₀ = l := by
    obtain ⟨m, rfl⟩ := hl_even
    omega
  have hsub : ({0, i₀} : Finset ℕ) ⊆ Finset.range (l + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ (2 * l).choose (2 * i)) hsub
  rw [Finset.sum_pair hne, mul_zero, Nat.choose_zero_right, hidx] at hle
  omega

/-- For $l \ge 1$, $\binom{2l}{l} \le \frac{1}{2} \cdot 2^{2l}$ over $\mathbb{Q}$. -/
theorem choose_two_mul_le_half_two_pow_rat {l : ℕ} (hl : 1 ≤ l) :
    ((2 * l).choose l : ℚ) ≤ (1 / 2 : ℚ) * 2 ^ (2 * l) := by
  rcases Nat.even_or_odd l with hl_even | hl_odd
  · have hl2 : 2 ≤ l := by
      obtain ⟨m, rfl⟩ := hl_even
      omega
    have hlt : ((2 * l).choose l : ℚ) < ∑ i ∈ Finset.range (l + 1), ((2 * l).choose (2 * i) : ℚ) :=
      by exact_mod_cast choose_two_mul_lt_sum_even_choose hl_even hl2
    rw [sum_even_choose_two_mul_rat hl] at hlt
    exact hlt.le
  · have hle : ((2 * l).choose l : ℚ) ≤ ∑ i ∈ Finset.range l, ((2 * l).choose (2 * i + 1) : ℚ) :=
      by exact_mod_cast choose_two_mul_le_sum_odd_choose hl_odd hl
    rwa [sum_odd_choose_two_mul_rat hl] at hle

/-- For $l \ge 1$, the bound $\binom{2l}{l} \le \frac{1}{2} \cdot 2^{2l}$ is strict if and only if
$1 < l$. -/
theorem choose_two_mul_lt_half_two_pow_rat_iff {l : ℕ} (hl : 1 ≤ l) :
    (((2 * l).choose l : ℚ) < (1 / 2 : ℚ) * 2 ^ (2 * l)) ↔ 1 < l := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · norm_num
  · refine iff_of_true ?_ hlt
    rcases Nat.even_or_odd l with hl_even | hl_odd
    · have h : ((2 * l).choose l : ℚ) < ∑ i ∈ Finset.range (l + 1), ((2 * l).choose (2 * i) : ℚ) :=
        by exact_mod_cast choose_two_mul_lt_sum_even_choose hl_even hlt
      rwa [sum_even_choose_two_mul_rat hl] at h
    · have hl3 : 3 ≤ l := by
        obtain ⟨m, rfl⟩ := hl_odd
        omega
      have h : ((2 * l).choose l : ℚ) < ∑ i ∈ Finset.range l, ((2 * l).choose (2 * i + 1) : ℚ) :=
        by exact_mod_cast choose_two_mul_lt_sum_odd_choose hl_odd hl3
      rwa [sum_odd_choose_two_mul_rat hl] at h

/-- Upper bound `primePowGameFormula k ≤ (3^k + (-1)^k - 2) / 4` over $\mathbb{Q}$ for
$k \ge 2$. -/
theorem primePowGameFormula_le_upper_rat {k : ℕ} (hk : 2 ≤ k) :
    (primePowGameFormula k : ℚ) ≤ ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / 4 := by
  have h1mem : 1 ∈ Finset.Icc 1 (k / 2) :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le zero_lt_two).mpr hk⟩
  rw [primePowGameFormula_def]
  push_cast
  let f : ℕ → ℚ := fun l ↦ ((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ)
  let g : ℕ → ℚ := fun l ↦ (1 / 2 : ℚ) * ((k.choose (2 * l) : ℚ) * 2 ^ (2 * l))
  have hle : ∑ l ∈ Finset.Icc 1 (k / 2), f l ≤ ∑ l ∈ Finset.Icc 1 (k / 2), g l := by
    rw [← Finset.add_sum_erase _ f h1mem, ← Finset.add_sum_erase _ g h1mem]
    have heq1 : f 1 = g 1 := by
      dsimp only [f, g]
      have hc2 : ((2 * 1).choose 1 : ℚ) = 2 := by norm_num
      rw [hc2]
      ring
    rw [heq1]
    refine add_le_add_right (Finset.sum_le_sum fun l hl ↦ ?_) (g 1)
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hl)).1
    have hcl := choose_two_mul_le_half_two_pow_rat hl1
    dsimp only [f, g]
    calc ((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ)
        ≤ ((1 / 2 : ℚ) * 2 ^ (2 * l)) * (k.choose (2 * l) : ℚ) :=
          mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg _)
      _ = (1 / 2 : ℚ) * ((k.choose (2 * l) : ℚ) * 2 ^ (2 * l)) := by ring
  refine hle.trans_eq ?_
  dsimp only [g]
  rw [← Finset.mul_sum, sum_Icc_choose_even_mul_two_pow_rat]
  ring

/-- Upper bound `primePowGameFormula k ≤ (3^k + (-1)^k - 2) / 4` over $\mathbb{R}$ for
$k \ge 2$. -/
theorem primePowGameFormula_le_upper_real {k : ℕ} (hk : 2 ≤ k) :
    (primePowGameFormula k : ℝ) ≤ ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / 4 := by
  exact_mod_cast primePowGameFormula_le_upper_rat hk

/-- Strict upper bound `primePowGameFormula k < (3^k + (-1)^k - 2) / 4` over $\mathbb{Q}$ for
$k \ge 4$. -/
theorem primePowGameFormula_lt_upper_rat {k : ℕ} (hk : 4 ≤ k) :
    (primePowGameFormula k : ℚ) < ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / 4 := by
  rw [primePowGameFormula_def]
  push_cast
  have hlt : ∑ l ∈ Finset.Icc 1 (k / 2), ((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ) <
      ∑ l ∈ Finset.Icc 1 (k / 2), (1 / 2 : ℚ) * ((k.choose (2 * l) : ℚ) * 2 ^ (2 * l)) := by
    refine Finset.sum_lt_sum ?_ ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    · intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hcl := choose_two_mul_le_half_two_pow_rat hl1
      calc ((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ)
          ≤ ((1 / 2 : ℚ) * 2 ^ (2 * l)) * (k.choose (2 * l) : ℚ) :=
            mul_le_mul_of_nonneg_right hcl (Nat.cast_nonneg _)
        _ = (1 / 2 : ℚ) * ((k.choose (2 * l) : ℚ) * 2 ^ (2 * l)) := by ring
    · have hcl : ((2 * 2).choose 2 : ℚ) < (1 / 2 : ℚ) * 2 ^ (2 * 2) :=
        (choose_two_mul_lt_half_two_pow_rat_iff (by omega)).mpr (by omega)
      have hpos : (0 : ℚ) < (k.choose (2 * 2) : ℚ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hk)
      calc ((2 * 2).choose 2 : ℚ) * (k.choose (2 * 2) : ℚ)
          < ((1 / 2 : ℚ) * 2 ^ (2 * 2)) * (k.choose (2 * 2) : ℚ) :=
            mul_lt_mul_of_pos_right hcl hpos
        _ = (1 / 2 : ℚ) * ((k.choose (2 * 2) : ℚ) * 2 ^ (2 * 2)) := by ring
  refine hlt.trans_eq ?_
  rw [← Finset.mul_sum, sum_Icc_choose_even_mul_two_pow_rat]
  ring

/-- Strict upper bound `primePowGameFormula k < (3^k + (-1)^k - 2) / 4` over $\mathbb{R}$ for
$k \ge 4$. -/
theorem primePowGameFormula_lt_upper_real {k : ℕ} (hk : 4 ≤ k) :
    (primePowGameFormula k : ℝ) < ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / 4 := by
  exact_mod_cast primePowGameFormula_lt_upper_rat hk

/-! ### Central binomial lower bounds and game-count lower bounds -/

/-- Lower bound $\frac{2^{2l}}{2l} \le \binom{2l}{l}$ over $\mathbb{Q}$ for $l \ge 1$. -/
theorem two_pow_div_two_mul_le_choose_two_mul_rat {l : ℕ} (hl : 1 ≤ l) :
    (2 ^ (2 * l) : ℚ) / (2 * l) ≤ ((2 * l).choose l : ℚ) := by
  have hnat : 2 ^ (2 * l) ≤ 2 * l * (2 * l).choose l := by
    have h4 := Nat.four_pow_le_two_mul_self_mul_centralBinom l hl
    rwa [show 4 ^ l = 2 ^ (2 * l) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul],
      Nat.centralBinom_eq_two_mul_choose] at h4
  have hpos : (0 : ℚ) < 2 * l := by positivity
  rw [div_le_iff₀ hpos]
  have hq : ((2 ^ (2 * l) : ℕ) : ℚ) ≤ ((2 * l * (2 * l).choose l : ℕ) : ℚ) :=
    Nat.cast_le.mpr hnat
  push_cast at hq
  linarith

/-- Strict monotonicity $\frac{2^{2l}}{k} < \frac{2^{2l}}{2l}$ over $\mathbb{Q}$ for $l \ge 1$ and
$2l < k$. -/
theorem two_pow_div_lt_two_pow_div_two_mul_rat {l k : ℕ} (hl : 1 ≤ l) (hlk : 2 * l < k) :
    (2 ^ (2 * l) : ℚ) / k < (2 ^ (2 * l) : ℚ) / (2 * l) := by
  have hnum : (0 : ℚ) < 2 ^ (2 * l) := by positivity
  have h2l : (0 : ℚ) < 2 * l := by positivity
  have hlt : (2 * l : ℚ) < k := by exact_mod_cast hlk
  exact div_lt_div_of_pos_left hnum h2l hlt

/-- Lower bound `(3^k + (-1)^k - 2) / (2 * k) ≤ primePowGameFormula k` over $\mathbb{Q}$ for
$k \ge 2$. -/
theorem lower_le_primePowGameFormula_rat {k : ℕ} (hk : 2 ≤ k) :
    ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / (2 * k) ≤ (primePowGameFormula k : ℚ) := by
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr (zero_lt_two.trans_le hk)
  have h2k_pos : (0 : ℚ) < 2 * k := mul_pos zero_lt_two hk_pos
  rw [div_le_iff₀ h2k_pos]
  have hsum : ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) =
      2 * ∑ l ∈ Finset.Icc 1 (k / 2), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l) := by
    rw [sum_Icc_choose_even_mul_two_pow_rat]
    ring
  rw [hsum, primePowGameFormula_def]
  push_cast
  have hterm : ∑ l ∈ Finset.Icc 1 (k / 2), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l) ≤
      (k : ℚ) * ∑ l ∈ Finset.Icc 1 (k / 2), ((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have h2l : (2 * l : ℚ) ≤ k := by exact_mod_cast (show 2 * l ≤ k by omega)
    have h2l_pos : (0 : ℚ) < 2 * l := by
      have : 1 ≤ l := hl.1
      positivity
    have hcl := two_pow_div_two_mul_le_choose_two_mul_rat hl.1
    have hdiv : (2 ^ (2 * l) : ℚ) ≤ (2 * l : ℚ) * ((2 * l).choose l : ℚ) := by
      rw [div_le_iff₀ h2l_pos] at hcl
      linarith
    have hpow : (2 ^ (2 * l) : ℚ) ≤ (k : ℚ) * ((2 * l).choose l : ℚ) :=
      hdiv.trans (mul_le_mul_of_nonneg_right h2l (Nat.cast_nonneg _))
    calc (k.choose (2 * l) : ℚ) * 2 ^ (2 * l)
        ≤ (k.choose (2 * l) : ℚ) * ((k : ℚ) * ((2 * l).choose l : ℚ)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (k : ℚ) * (((2 * l).choose l : ℚ) * (k.choose (2 * l) : ℚ)) := by ring
  linarith

/-- Lower bound `(3^k + (-1)^k - 2) / (2 * k) ≤ primePowGameFormula k` over $\mathbb{R}$ for
$k \ge 2$. -/
theorem lower_le_primePowGameFormula_real {k : ℕ} (hk : 2 ≤ k) :
    ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / (2 * k) ≤ (primePowGameFormula k : ℝ) := by
  exact_mod_cast lower_le_primePowGameFormula_rat hk

/-- Strict lower bound `(3^k + (-1)^k - 2) / (2 * k) < primePowGameFormula k` over $\mathbb{Q}$ for
$k \ge 4$. -/
theorem lower_lt_primePowGameFormula_rat {k : ℕ} (hk : 4 ≤ k) :
    ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / (2 * k) < (primePowGameFormula k : ℚ) := by
  have hrewrite : ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / (2 * k) =
      ∑ l ∈ Finset.Icc 1 (k / 2), ((2 ^ (2 * l) : ℚ) / k) * (k.choose (2 * l) : ℚ) := by
    have hsum : ∑ l ∈ Finset.Icc 1 (k / 2), ((2 ^ (2 * l) : ℚ) / k) * (k.choose (2 * l) : ℚ) =
        (∑ l ∈ Finset.Icc 1 (k / 2), (k.choose (2 * l) : ℚ) * 2 ^ (2 * l)) * (k : ℚ)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [div_eq_mul_inv]
      ring
    rw [hsum, sum_Icc_choose_even_mul_two_pow_rat, div_eq_mul_inv, mul_inv]
    ring
  rw [hrewrite, primePowGameFormula_def]
  push_cast
  refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
  · intro l hl
    rw [Finset.mem_Icc] at hl
    have h2l : (2 * l : ℚ) ≤ k := by exact_mod_cast (show 2 * l ≤ k by omega)
    have h2l_pos : (0 : ℚ) < 2 * l := by
      have : 1 ≤ l := hl.1
      positivity
    have hd : (2 ^ (2 * l) : ℚ) / k ≤ (2 ^ (2 * l) : ℚ) / (2 * l) :=
      div_le_div_of_nonneg_left (by positivity) h2l_pos h2l
    have hc := hd.trans (two_pow_div_two_mul_le_choose_two_mul_rat hl.1)
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  · have hd := two_pow_div_lt_two_pow_div_two_mul_rat le_rfl (show 2 * 1 < k by omega)
    have hc := hd.trans_le (two_pow_div_two_mul_le_choose_two_mul_rat le_rfl)
    have hpos : (0 : ℚ) < (k.choose (2 * 1) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact mul_lt_mul_of_pos_right hc hpos

/-- Strict lower bound `(3^k + (-1)^k - 2) / (2 * k) < primePowGameFormula k` over $\mathbb{R}$ for
$k \ge 4$. -/
theorem lower_lt_primePowGameFormula_real {k : ℕ} (hk : 4 ≤ k) :
    ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / (2 * k) < (primePowGameFormula k : ℝ) := by
  exact_mod_cast lower_lt_primePowGameFormula_rat hk

end Combinatorics
