module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Totient Increment Inequality (`lem:totient-increments`)

This module formalizes the totient increment inequality (`lem:totient-increments`) of Ricky
Cipollini's preprint *Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey
Problem* (`arXiv:2607.23302`):

- **Weighted totient sum $S(x)$ and cumulative sums**: `totientS`, `totientPhi`
  ($\Phi(m) = \sum_{j=1}^m \varphi(j)$), `totientRecipSum`
  ($A_m = \sum_{j=1}^m \varphi(j)/j$), and `totientF` ($F(x) = S(x) - x/4$), with exact
  piecewise representations on unit intervals $[m, m + 1]$.
- **Prime reciprocal-square and summatory totient bounds**: `sum_primes_inv_sq_lt`
  ($\sum_{p \le m} p^{-2} < 459 / 1000$), `four_mul_totientPhi_ge_mul_succ`
  ($\Phi(m) \ge m(m + 1)/4$ for $m \ge 1$), and `four_mul_totientPhi_ge_succ_sq`
  ($\Phi(m) \ge (m + 1)^2/4$ for $m \ge 7$).
- **Totient increment estimates**: `totientS_add_sub_ge_of_one_le`
  ($S(x + y) - S(x) \ge y/4$ for $x \ge 1, y \ge 1$), `totientS_add_sub_ge_of_two_le`
  ($S(x + y) - S(x) \ge y/4$ for $x \ge 0, y \ge 2$), `totientS_nat_ge`
  ($S(m) \ge m/4$ for $m \ge 2$), `totientS_nonneg` ($S(x) \ge 0$), `totientS_mono_of_le`
  ($S(x) \le S(y)$ for $0 \le x \le y$), and `totientS_ge_of_two_le`
  ($S(x) \ge x/4$ for $x \ge 2$).

## Main declarations

- `Papers.arxiv_2607_23302.totientS`, `Papers.arxiv_2607_23302.totientPhi`,
  `Papers.arxiv_2607_23302.totientRecipSum`, `Papers.arxiv_2607_23302.totientF`
- `Papers.arxiv_2607_23302.four_mul_totientPhi_ge_mul_succ`,
  `Papers.arxiv_2607_23302.four_mul_totientPhi_ge_succ_sq`
- `Papers.arxiv_2607_23302.totientS_add_sub_ge_of_one_le`,
  `Papers.arxiv_2607_23302.totientS_add_sub_ge_of_two_le`,
  `Papers.arxiv_2607_23302.totientS_nat_ge`,
  `Papers.arxiv_2607_23302.totientS_nonneg`,
  `Papers.arxiv_2607_23302.totientS_mono_of_le`,
  `Papers.arxiv_2607_23302.totientS_ge_of_two_le`

## Source correspondence

- `Erdos1005.tex`:
  - Section 3,
    `\label{eq:max-bound}`: all declarations in this module.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-! ### Weighted Totient Sum S(x), Cumulative Sums Φ(m) and A_m, and F(x) = S(x) - x/4 -/

/-- The weighted totient sum $S(x) = \sum_{1 \le e < x} (1 - e/x)\frac{\varphi(e)}{e}$ for
$x > 0$, with $S(x) = 0$ for $x \le 0$. -/
noncomputable def totientS (x : ℝ) : ℝ :=
  if 0 < x then
    ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ))
  else 0

/-- Definitional unfolding of `totientS`. -/
lemma totientS_def (x : ℝ) :
    totientS x =
      if 0 < x then
        ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ))
      else 0 :=
  rfl

/-- For `x ≤ 1` (in particular at `x = 0`), `totientS x = 0`. -/
theorem totientS_of_le_one {x : ℝ} (hx : x ≤ 1) : totientS x = 0 := by
  rw [totientS_def]
  split_ifs with hx0
  · have hceil : ⌈x⌉₊ = 1 :=
      (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by simpa using hx0, by simpa using hx⟩
    rw [hceil, Finset.Ico_self, Finset.sum_empty]
  · rfl

/-- At `x = 0`, `totientS 0 = 0`. -/
@[simp, grind =]
lemma totientS_zero : totientS 0 = 0 := totientS_of_le_one zero_le_one

/-- Cumulative Euler totient sum $\Phi(m) = \sum_{j=1}^m \varphi(j)$. -/
def totientPhi (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, j.totient

/-- Definitional unfolding of `totientPhi`. -/
lemma totientPhi_def (m : ℕ) : totientPhi m = ∑ j ∈ Finset.Icc 1 m, j.totient := rfl

/-- At `m = 0`, `totientPhi 0 = 0`. -/
@[simp, grind =]
lemma totientPhi_zero : totientPhi 0 = 0 := by simp [totientPhi_def]

/-- Cumulative reciprocal totient sum $A_m = \sum_{j=1}^m \frac{\varphi(j)}{j}$. -/
noncomputable def totientRecipSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (j.totient : ℝ) / (j : ℝ)

/-- Definitional unfolding of `totientRecipSum`. -/
lemma totientRecipSum_def (m : ℕ) :
    totientRecipSum m = ∑ j ∈ Finset.Icc 1 m, (j.totient : ℝ) / (j : ℝ) :=
  rfl

/-- At `m = 0`, `totientRecipSum 0 = 0`. -/
@[simp, grind =]
lemma totientRecipSum_zero : totientRecipSum 0 = 0 := by simp [totientRecipSum_def]

/-- Auxiliary function $F(x) = S(x) - x / 4$. -/
noncomputable def totientF (x : ℝ) : ℝ :=
  totientS x - x / 4

/-- Definitional unfolding of `totientF`. -/
lemma totientF_def (x : ℝ) : totientF x = totientS x - x / 4 := rfl

/-- On `[m, m + 1]` with `1 ≤ m`, `totientS x = A_m - Φ(m) / x`. -/
theorem totientS_eq_sub_div_on_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hmx : (m : ℝ) ≤ x)
    (hxm1 : x ≤ (m : ℝ) + 1) :
    totientS x = totientRecipSum m - (totientPhi m : ℝ) / x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr hm) hmx
  rw [totientS_def, ite_eq_left hx0]
  have hsum_Icc : ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ)) =
      ∑ e ∈ Finset.Icc 1 m, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ)) := by
    rcases eq_or_lt_of_le hmx with rfl | hlt
    · rw [Nat.ceil_natCast]
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext e
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
        rw [Finset.mem_Icc]
        omega
      have hcomm : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsplit, Finset.sum_insert hm_not, hcomm]
      simp [div_self hmR]
    · have hceil : ⌈x⌉₊ = m + 1 :=
        (Nat.ceil_eq_iff (Nat.add_one_ne_zero m)).mpr
          ⟨by simpa using hlt, by push_cast; exact hxm1⟩
      have hcomm : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
        ext e; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hceil, hcomm]
  rw [hsum_Icc]
  have hterm : ∑ e ∈ Finset.Icc 1 m, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ)) =
      ∑ e ∈ Finset.Icc 1 m, ((e.totient : ℝ) / (e : ℝ) - x⁻¹ * (e.totient : ℝ)) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp he).1; omega)
    field_simp
  rw [hterm, Finset.sum_sub_distrib, ← totientRecipSum_def, ← Finset.mul_sum,
    ← Nat.cast_sum, ← totientPhi_def, inv_mul_eq_div]

/-- On `[m, m + 1]` with `1 ≤ m`, `totientF x = A_m - Φ(m) / x - x / 4`. -/
theorem totientF_eq_on_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hmx : (m : ℝ) ≤ x)
    (hxm1 : x ≤ (m : ℝ) + 1) :
    totientF x = totientRecipSum m - (totientPhi m : ℝ) / x - x / 4 := by
  rw [totientF_def, totientS_eq_sub_div_on_Icc hm hmx hxm1]

/-! ### Prime Reciprocal-Square Bound and Summatory Totient Lower Bounds -/

private lemma primes_le_97_eq :
    (Finset.Icc 1 97).filter Nat.Prime =
      ({2, 3, 5, 7, 11} : Finset ℕ) ∪ {13, 17, 19, 23, 29} ∪ {31, 37, 41, 43, 47} ∪
        {53, 59, 61, 67, 71} ∪ {73, 79, 83, 89, 97} := by
  decide

private lemma sum_primes_le_97_lt :
    ∑ p ∈ (Finset.Icc 1 97).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 < 453 / 1000 := by
  have hQ : ∑ p ∈ (Finset.Icc 1 97).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 < 453 / 1000 := by
    rw [primes_le_97_eq]
    have h1 : ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 < 430 / 1000 := by
      norm_num
    have h2 : ∑ p ∈ ({13, 17, 19, 23, 29} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 < 16 / 1000 := by
      norm_num
    have h3 : ∑ p ∈ ({31, 37, 41, 43, 47} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 < 4 / 1000 := by
      norm_num
    have h4 : ∑ p ∈ ({53, 59, 61, 67, 71} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 < 2 / 1000 := by
      norm_num
    have h5 : ∑ p ∈ ({73, 79, 83, 89, 97} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 < 1 / 1000 := by
      norm_num
    have hd1 : Disjoint ({2, 3, 5, 7, 11} : Finset ℕ) {13, 17, 19, 23, 29} := by decide
    have hd2 : Disjoint ({2, 3, 5, 7, 11} ∪ {13, 17, 19, 23, 29} : Finset ℕ)
        {31, 37, 41, 43, 47} := by decide
    have hd3 : Disjoint (({2, 3, 5, 7, 11} ∪ {13, 17, 19, 23, 29}) ∪
        {31, 37, 41, 43, 47} : Finset ℕ) {53, 59, 61, 67, 71} := by decide
    have hd4 : Disjoint ((({2, 3, 5, 7, 11} ∪ {13, 17, 19, 23, 29}) ∪
        {31, 37, 41, 43, 47}) ∪ {53, 59, 61, 67, 71} : Finset ℕ)
        {73, 79, 83, 89, 97} := by decide
    rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    linarith
  have hR : ((∑ p ∈ (Finset.Icc 1 97).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 : ℚ) : ℝ) <
      ((453 / 1000 : ℚ) : ℝ) := Rat.cast_lt.mpr hQ
  simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat] using hR

/-- Explicit prime reciprocal-square bound: for every `m : ℕ`,
$\sum_{p \le m} \frac{1}{p^2} < \frac{459}{1000}$. -/
theorem sum_primes_inv_sq_lt (m : ℕ) :
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 < 459 / 1000 := by
  let P := (Finset.Icc 1 m).filter Nat.Prime
  let P₁ := P.filter fun p ↦ p ≤ 97
  let P₂ := P.filter fun p ↦ 98 ≤ p
  have hsplit : P = P₁ ∪ P₂ := by
    ext p
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h97 : p ≤ 97
      · exact Or.inl ⟨hp, h97⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P₁, P₂, Finset.mem_filter] at hp1 hp2
    omega
  have hP₁_sub : P₁ ⊆ (Finset.Icc 1 97).filter Nat.Prime := by
    intro p hp
    simp only [P₁, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
  have hP₁_le : ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) ^ 2 < 453 / 1000 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP₁_sub fun _ _ _ ↦ by positivity).trans_lt
      sum_primes_le_97_lt
  have hP₂_inj : P₂ ⊆ (Finset.range (m + 1)).image fun j : ℕ ↦ 99 + 2 * j := by
    intro p hp
    simp only [P₂, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range] at hp ⊢
    have hp_odd : p % 2 = 1 := by
      rcases hp.1.2.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    refine ⟨(p - 99) / 2, by omega, by omega⟩
  have hP₂_le : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ^ 2 < 6 / 1000 := by
    have hstep1 : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.range (m + 1)).image (fun j : ℕ ↦ 99 + 2 * j), (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP₂_inj fun _ _ _ ↦ by positivity
    have hstep2 : ∑ p ∈ (Finset.range (m + 1)).image (fun j : ℕ ↦ 99 + 2 * j),
          (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (99 + 2 * (j : ℝ)) ^ 2 := by
      refine (Finset.sum_image_le_of_nonneg (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ 2)
        (fun _ _ ↦ by positivity)).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    have hstep3 : ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / (99 + 2 * (j : ℝ)) ^ 2 =
        (1 : ℝ) / 99 ^ 2 +
          ∑ j ∈ Finset.range m, (1 : ℝ) / (99 + 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.sum_range_succ']
      push_cast
      ring
    have hstep4 : ∑ j ∈ Finset.range m, (1 : ℝ) / (99 + 2 * ((j + 1 : ℕ) : ℝ)) ^ 2 ≤
        ∑ j ∈ Finset.range m,
          ((1 : ℝ) / (2 * (99 + 2 * (j : ℝ))) - (1 : ℝ) / (2 * (99 + 2 * ((j + 1 : ℕ) : ℝ)))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hsub : (1 : ℝ) / (2 * (99 + 2 * (j : ℝ))) -
            (1 : ℝ) / (2 * (99 + 2 * ((j + 1 : ℕ) : ℝ))) =
          1 / ((99 + 2 * (j : ℝ)) * (101 + 2 * (j : ℝ))) := by
        push_cast
        field_simp
        ring
      rw [hsub]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
    have hstep5 : ∑ j ∈ Finset.range m,
          ((1 : ℝ) / (2 * (99 + 2 * (j : ℝ))) - (1 : ℝ) / (2 * (99 + 2 * ((j + 1 : ℕ) : ℝ)))) =
        (1 : ℝ) / (2 * (99 + 2 * (0 : ℝ))) - (1 : ℝ) / (2 * (99 + 2 * (m : ℝ))) := by
      simpa using
        (Finset.sum_range_sub' (fun j : ℕ ↦ (1 : ℝ) / (2 * (99 + 2 * (j : ℝ)))) m)
    have htail : (0 : ℝ) < (1 : ℝ) / (2 * (99 + 2 * (m : ℝ))) := by positivity
    have hnum : (1 : ℝ) / 99 ^ 2 + (1 : ℝ) / (2 * (99 + 2 * (0 : ℝ))) < 6 / 1000 := by norm_num
    linarith
  change ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 < 459 / 1000
  rw [hsplit, Finset.sum_union hdisj]
  linarith

private lemma card_coprime_square_eq {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p ↦ Nat.Coprime p.1 p.2).card + 1 =
      2 * totientPhi m := by
  let S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p ↦ Nat.Coprime p.1 p.2
  let S_lt := S.filter fun p ↦ p.1 < p.2
  let S_gt := S.filter fun p ↦ p.2 < p.1
  let S_eq := S.filter fun p ↦ p.1 = p.2
  have hS_eq : S_eq = {(1, 1)} := by
    ext ⟨u, v⟩
    simp only [S_eq, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hu1, _⟩, _⟩, hcop⟩, rfl⟩
      have h1 : u = 1 := by
        rw [Nat.coprime_self] at hcop
        exact hcop
      exact ⟨h1, h1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨⟨⟨le_rfl, hm⟩, ⟨le_rfl, hm⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
  have hS_swap : S_gt.card = S_lt.card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun q hq ↦ ?_)
    · simp only [S_gt, S_lt, S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · simp only [S_lt, S, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨Prod.swap q, ?_, Prod.swap_swap q⟩
      simp only [S_gt, S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
  have hS_lt_card : S_lt.card + 1 = totientPhi m := by
    have hfib : S_lt = (Finset.Icc 2 m).biUnion fun k ↦
        ((Finset.Icc 1 k).filter fun u ↦ Nat.Coprime u k).image fun u ↦ (u, k) := by
      ext ⟨u, k⟩
      simp only [S_lt, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, hum⟩, ⟨hk1, hkm⟩⟩, hcop⟩, huk⟩
        exact ⟨k, ⟨by omega, hkm⟩, u, ⟨⟨hu1, huk.le⟩, hcop⟩, rfl, rfl⟩
      · rintro ⟨k', ⟨hk'2, hk'm⟩, u', ⟨⟨hu'1, hu'k'⟩, hcop⟩, rfl, rfl⟩
        have hlt : u' < k' := by
          rcases eq_or_lt_of_le hu'k' with rfl | hlt
          · rw [Nat.coprime_self] at hcop; omega
          · exact hlt
        exact ⟨⟨⟨⟨hu'1, hlt.le.trans hk'm⟩, ⟨by omega, hk'm⟩⟩, hcop⟩, hlt⟩
    rw [hfib, Finset.card_biUnion]
    · have hterm : ∀ k ∈ Finset.Icc 2 m,
          (((Finset.Icc 1 k).filter fun u ↦ Nat.Coprime u k).image fun u ↦ (u, k)).card =
            k.totient := by
        intro k hk
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have heq : (Finset.Icc 1 k).filter (fun u ↦ Nat.Coprime u k) =
            (Finset.range k).filter (Nat.Coprime k) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          constructor
          · rintro ⟨⟨hu1, huk⟩, hcop⟩
            rcases eq_or_lt_of_le huk with rfl | hlt
            · rw [Nat.coprime_self] at hcop; omega
            · exact ⟨hlt, hcop.symm⟩
          · rintro ⟨huk, hcop⟩
            rcases Nat.eq_zero_or_pos u with rfl | hu0
            · rw [Nat.coprime_zero_right] at hcop; omega
            · exact ⟨⟨hu0, huk.le⟩, hcop.symm⟩
        rw [heq, Nat.totient_eq_card_coprime]
      have hsum_eq : ∑ k ∈ Finset.Icc 2 m,
            (((Finset.Icc 1 k).filter fun u ↦ Nat.Coprime u k).image fun u ↦ (u, k)).card =
          ∑ k ∈ Finset.Icc 2 m, k.totient := Finset.sum_congr rfl hterm
      have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hphi_eq : totientPhi m = 1 + ∑ k ∈ Finset.Icc 2 m, k.totient := by
        rw [totientPhi_def, hsplit, Finset.sum_insert (by simp), Nat.totient_one]
      rw [hsum_eq]
      omega
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter] at hp1 hp2
      rcases hp1 with ⟨u₁, _, rfl⟩
      rcases hp2 with ⟨u₂, _, heq⟩
      exact hne (Prod.mk.inj heq).2.symm
  have hpart : S = S_lt ∪ (S_gt ∪ S_eq) := by
    ext ⟨u, v⟩
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr (Or.inr ⟨h, heq⟩)
      · exact Or.inr (Or.inl ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_lt, S_gt, S_eq, Finset.mem_union, Finset.mem_filter] at hp1 hp2
    rcases hp2 with ⟨_, hgt⟩ | ⟨_, heq⟩ <;> omega
  have hd2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_gt, S_eq, Finset.mem_filter] at hp1 hp2
    omega
  have hScard : S.card = S_lt.card + S_gt.card + S_eq.card := by
    rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  rw [show ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p ↦ Nat.Coprime p.1 p.2).card = S.card
    from rfl, hScard, hS_eq, Finset.card_singleton, hS_swap]
  omega

private lemma card_coprime_square_gt {m : ℕ} (hm : 1 ≤ m) :
    (541 / 1000 : ℝ) * (m : ℝ) ^ 2 <
      (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) := by
  let R := Finset.Icc 1 m ×ˢ Finset.Icc 1 m
  let S := R.filter fun p ↦ Nat.Coprime p.1 p.2
  let N := R.filter fun p ↦ ¬ Nat.Coprime p.1 p.2
  let P := (Finset.Icc 1 m).filter Nat.Prime
  let M : ℕ → Finset (ℕ × ℕ) := fun p ↦ R.filter fun q ↦ p ∣ q.1 ∧ p ∣ q.2
  have hR_card : R.card = m ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc]
    simp [sq]
  have hpart : S.card + N.card = m ^ 2 := by
    rw [← hR_card]
    exact R.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2)
  have hcov : N ⊆ P.biUnion M := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq with ⟨hqR, hncop⟩
    have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hqR).1).1
    have hq1m : q.1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp hqR).1).2
    have hgcd_gt : 1 < Nat.gcd q.1 q.2 := by
      have hpos : 0 < Nat.gcd q.1 q.2 := Nat.gcd_pos_of_pos_left q.2 hq1
      rw [Nat.coprime_iff_gcd_eq_one] at hncop
      omega
    set p := (Nat.gcd q.1 q.2).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hgcd_gt.ne'
    have hp_dvd : p ∣ Nat.gcd q.1 q.2 := Nat.minFac_dvd _
    have hp1 : p ∣ q.1 := hp_dvd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ q.2 := hp_dvd.trans (Nat.gcd_dvd_right _ _)
    have hpm : p ≤ m := (Nat.le_of_dvd hq1 hp1).trans hq1m
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hpm⟩, hp_prime⟩,
      Finset.mem_filter.mpr ⟨hqR, hp1, hp2⟩⟩
  have hM_card : ∀ p ∈ P, ((M p).card : ℝ) ≤ (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
    intro p hp
    have hp_pos : 0 < p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hdiv : ((Finset.Icc 1 m).filter (p ∣ ·)).card = m / p := by
      have heq : (Finset.Icc 1 m).filter (p ∣ ·) = (Finset.Icc 1 (m / p)).image (p * ·) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx1, hxm⟩, k, rfl⟩
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · simp at hx1
            · exact hkpos
          exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le hp_pos).mpr (mul_comm p k ▸ hxm)⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hp_pos hk1, (Nat.mul_le_mul_left p hkm).trans (Nat.mul_div_le m p)⟩,
            dvd_mul_right p k⟩
      rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne'), Nat.card_Icc]
      simp
    have hprod : M p =
        ((Finset.Icc 1 m).filter (p ∣ ·)) ×ˢ ((Finset.Icc 1 m).filter (p ∣ ·)) := by
      ext ⟨x, y⟩
      simp [M, R, and_left_comm, and_assoc]
    have hcard : (M p).card = (m / p) ^ 2 := by
      rw [hprod, Finset.card_product, hdiv, sq]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hle : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) :=
      (le_div_iff₀ hpR).mpr (by exact_mod_cast Nat.div_mul_le_self m p)
    calc
      ((M p).card : ℝ) = ((m / p : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ ((m : ℝ) / (p : ℝ)) ^ 2 := by gcongr
      _ = (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := by ring
  have hN_le : (N.card : ℝ) ≤ (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have hN_nat : N.card ≤ ∑ p ∈ P, (M p).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc
      (N.card : ℝ) ≤ ∑ p ∈ P, ((M p).card : ℝ) := by exact_mod_cast hN_nat
      _ ≤ ∑ p ∈ P, (m : ℝ) ^ 2 / (p : ℝ) ^ 2 := Finset.sum_le_sum hM_card
      _ = (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hprime_lt := sum_primes_inv_sq_lt m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_lt : (N.card : ℝ) < (459 / 1000 : ℝ) * (m : ℝ) ^ 2 := by
    calc
      (N.card : ℝ) ≤ (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := hN_le
      _ < (m : ℝ) ^ 2 * (459 / 1000 : ℝ) := mul_lt_mul_of_pos_left hprime_lt (sq_pos_of_pos hm_pos)
      _ = (459 / 1000 : ℝ) * (m : ℝ) ^ 2 := by ring
  have hpartR : (S.card : ℝ) + (N.card : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast hpart
  linarith

private lemma four_mul_totientPhi_ge_mul_succ_small :
    ∀ m ∈ Finset.Icc 1 24, m * (m + 1) ≤ 4 * totientPhi m := by
  decide

private lemma four_mul_totientPhi_ge_succ_sq_small :
    ∀ m ∈ Finset.Icc 7 24, (m + 1) ^ 2 ≤ 4 * totientPhi m := by
  decide

/-- Quadratic lower bound on the cumulative Euler totient sum: for every `m ≥ 7`,
`(m + 1)^2 ≤ 4 * Φ(m)`. -/
theorem four_mul_totientPhi_ge_succ_sq {m : ℕ} (hm : 7 ≤ m) :
    (m + 1) ^ 2 ≤ 4 * totientPhi m := by
  by_cases hm24 : m ≤ 24
  · exact four_mul_totientPhi_ge_succ_sq_small m (Finset.mem_Icc.mpr ⟨hm, hm24⟩)
  · have hm_ge24 : 24 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have hcard := card_coprime_square_eq hm1
    have hgt := card_coprime_square_gt hm1
    have hmR : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge24
    have hpoly : (0 : ℝ) ≤ 41 * (m : ℝ) ^ 2 - 1000 * (m : ℝ) + 500 := by
      have : 41 * (m : ℝ) ^ 2 - 1000 * (m : ℝ) + 500 =
          ((m : ℝ) - 24) * (41 * (m : ℝ) - 16) + 116 := by ring
      rw [this]
      nlinarith
    have hquad : ((m : ℝ) + 1) ^ 2 / 2 - 1 ≤ (541 / 1000 : ℝ) * (m : ℝ) ^ 2 := by linarith
    have hcardR : (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
        fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) + 1 = 2 * (totientPhi m : ℝ) := by
      exact_mod_cast hcard
    have hreal : ((m : ℝ) + 1) ^ 2 < 4 * (totientPhi m : ℝ) := by linarith
    exact_mod_cast hreal.le

/-- Lower bound on the cumulative Euler totient sum: for every `m ≥ 1`,
`m * (m + 1) ≤ 4 * Φ(m)`. -/
theorem four_mul_totientPhi_ge_mul_succ {m : ℕ} (hm : 1 ≤ m) :
    m * (m + 1) ≤ 4 * totientPhi m := by
  by_cases hm7 : m < 7
  · exact four_mul_totientPhi_ge_mul_succ_small m (Finset.mem_Icc.mpr ⟨hm, by omega⟩)
  · have hsq := four_mul_totientPhi_ge_succ_sq (by omega : 7 ≤ m)
    exact (by nlinarith : m * (m + 1) ≤ (m + 1) ^ 2).trans hsq

/-! ### Properties of F(x) = S(x) - x/4 and Proof of the Totient Increment Inequality -/

private lemma totientF_nat_le_succ {m : ℕ} (hm : 1 ≤ m) :
    totientF (m : ℝ) ≤ totientF ((m + 1 : ℕ) : ℝ) := by
  rw [totientF_eq_on_Icc hm le_rfl (by linarith)]
  have hm1 : 1 ≤ m + 1 := by omega
  rw [totientF_eq_on_Icc hm1 le_rfl (by linarith)]
  have hA : totientRecipSum (m + 1) =
      totientRecipSum m + ((m + 1).totient : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [totientRecipSum_def, totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hP : (totientPhi (m + 1) : ℝ) = (totientPhi m : ℝ) + ((m + 1).totient : ℝ) := by
    rw [totientPhi_def, totientPhi_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring
  rw [hA, hP, Nat.cast_add]
  push_cast
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hphi := four_mul_totientPhi_ge_mul_succ hm
  have hphiR : (m : ℝ) * ((m : ℝ) + 1) ≤ 4 * (totientPhi m : ℝ) := by exact_mod_cast hphi
  have hdiff : (totientRecipSum m + ((m + 1).totient : ℝ) / ((m : ℝ) + 1) -
        ((totientPhi m : ℝ) + ((m + 1).totient : ℝ)) / ((m : ℝ) + 1) -
        ((m : ℝ) + 1) / 4) -
      (totientRecipSum m - (totientPhi m : ℝ) / (m : ℝ) - (m : ℝ) / 4) =
      ((totientPhi m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) - 1 / 4) := by
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  have : 1 / 4 ≤ (totientPhi m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

private lemma totientF_mono_on_Icc_of_le {m : ℕ} (hm : 7 ≤ m) {x y : ℝ}
    (hmx : (m : ℝ) ≤ x) (hxy : x ≤ y) (hym1 : y ≤ (m : ℝ) + 1) :
    totientF x ≤ totientF y := by
  have hm1 : 1 ≤ m := by omega
  rw [totientF_eq_on_Icc hm1 hmx (hxy.trans hym1),
    totientF_eq_on_Icc hm1 (hmx.trans hxy) hym1]
  have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr hm1) hmx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hphi : ((m : ℝ) + 1) ^ 2 ≤ 4 * (totientPhi m : ℝ) := by
    exact_mod_cast four_mul_totientPhi_ge_succ_sq hm
  have hxy_le : x * y ≤ ((m : ℝ) + 1) ^ 2 := by
    nlinarith [hxy.trans hym1, hym1]
  have hdiff : (totientRecipSum m - (totientPhi m : ℝ) / y - y / 4) -
      (totientRecipSum m - (totientPhi m : ℝ) / x - x / 4) =
      (y - x) * (4 * (totientPhi m : ℝ) - x * y) / (4 * x * y) := by
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by linarith)) (by positivity)

private lemma totientF_concave_on_Icc {m : ℕ} (hm : 1 ≤ m) {a b x : ℝ}
    (hma : (m : ℝ) ≤ a) (hab : a ≤ b) (hbm1 : b ≤ (m : ℝ) + 1)
    (hax : a ≤ x) (hxb : x ≤ b) :
    min (totientF a) (totientF b) ≤ totientF x := by
  have hmx : (m : ℝ) ≤ x := hma.trans hax
  have hxm1 : x ≤ (m : ℝ) + 1 := hxb.trans hbm1
  have ha0 : 0 < a := lt_of_lt_of_le (Nat.cast_pos.mpr hm) hma
  have hx0 : 0 < x := ha0.trans_le hax
  have hb0 : 0 < b := hx0.trans_le hxb
  rw [totientF_eq_on_Icc hm hmx hxm1, totientF_eq_on_Icc hm hma (hab.trans hbm1),
    totientF_eq_on_Icc hm (hma.trans hab) hbm1]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have : x = a := le_antisymm hxb hax
    subst this
    simp
  · set t := (x - a) / (b - a)
    have hba0 : 0 < b - a := sub_pos.mpr hab_lt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hba0.le
    have ht1 : t ≤ 1 := (div_le_one hba0).mpr (sub_le_sub_right hxb a)
    have hx_eq : x = (1 - t) * a + t * b := by
      dsimp [t]
      field_simp
      ring
    have hconc : (1 - t) * (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4) +
        t * (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4) ≤
        totientRecipSum m - (totientPhi m : ℝ) / x - x / 4 := by
      have hinv : (1 - t) / a + t / b - 1 / x = t * (1 - t) * (a - b) ^ 2 / (a * b * x) := by
        have hx_pos' : 0 < (1 - t) * a + t * b := hx_eq ▸ hx0
        conv_lhs => rw [hx_eq]
        conv_rhs => rw [hx_eq]
        field_simp
        ring
      have hdiff : (totientRecipSum m - (totientPhi m : ℝ) / x - x / 4) -
          ((1 - t) * (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4) +
            t * (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4)) =
          (totientPhi m : ℝ) * (t * (1 - t) * (a - b) ^ 2 / (a * b * x)) := by
        calc
          (totientRecipSum m - (totientPhi m : ℝ) / x - x / 4) -
              ((1 - t) * (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4) +
                t * (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4))
            = (totientPhi m : ℝ) * ((1 - t) / a + t / b - 1 / x) +
                (((1 - t) * a + t * b) - x) / 4 := by ring
          _ = (totientPhi m : ℝ) * (t * (1 - t) * (a - b) ^ 2 / (a * b * x)) := by
                rw [hinv, ← hx_eq, sub_self, zero_div, add_zero]
      rw [← sub_nonneg, hdiff]
      exact mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _))
          (by positivity))
    have hmin : min (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4)
        (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4) ≤
        (1 - t) * (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4) +
          t * (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4) := by
      nlinarith [min_le_left (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4)
          (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4),
        min_le_right (totientRecipSum m - (totientPhi m : ℝ) / a - a / 4)
          (totientRecipSum m - (totientPhi m : ℝ) / b - b / 4)]
    exact hmin.trans hconc

private lemma totientF_nat_mono {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    totientF (j : ℝ) ≤ totientF (k : ℝ) := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    have hk1 : 1 ≤ k := hj.trans hjk
    exact ih.trans (totientF_nat_le_succ hk1)

private lemma totientF_ge_nat_of_le {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (hmt : (m : ℝ) ≤ t) :
    totientF (m : ℝ) ≤ totientF t := by
  set k := ⌊t⌋₊
  have hk_ge_m : m ≤ k := Nat.le_floor hmt
  have hk1 : 1 ≤ k := by omega
  have hkt : (k : ℝ) ≤ t := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have htk1 : t ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hmin := totientF_concave_on_Icc hk1 le_rfl (by linarith) le_rfl hkt htk1
  have hm_le_k := totientF_nat_mono (by omega : 1 ≤ m) hk_ge_m
  have hm_le_k1 := totientF_nat_mono (by omega : 1 ≤ m) (by omega : m ≤ k + 1)
  push_cast at hm_le_k1
  exact (le_min hm_le_k hm_le_k1).trans hmin

private lemma totientF_mono_on_seven {x y : ℝ} (hx : 7 ≤ x) (hxy : x ≤ y) :
    totientF x ≤ totientF y := by
  set m := ⌊x⌋₊
  set k := ⌊y⌋₊
  have hm7 : 7 ≤ m := Nat.le_floor hx
  have hmk : m ≤ k := Nat.floor_le_floor hxy
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxm1 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hky : (k : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyk1 : y ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  rcases eq_or_lt_of_le hmk with hmk_eq | hlt
  · rw [← hmk_eq] at hyk1
    exact totientF_mono_on_Icc_of_le hm7 hmx hxy hyk1
  · have h1 := totientF_mono_on_Icc_of_le hm7 hmx hxm1 le_rfl
    have h2 := totientF_nat_mono (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ k)
    have h3 := totientF_mono_on_Icc_of_le (by omega : 7 ≤ k) le_rfl hky hyk1
    push_cast at h1 h2
    exact h1.trans (h2.trans h3)

private lemma totientRecipSum_six_values :
    totientRecipSum 1 = 1 ∧ totientRecipSum 2 = 3 / 2 ∧ totientRecipSum 3 = 13 / 6 ∧
      totientRecipSum 4 = 8 / 3 ∧ totientRecipSum 5 = 52 / 15 ∧ totientRecipSum 6 = 19 / 5 ∧
      totientRecipSum 7 = 163 / 35 := by
  have h1 : totientRecipSum 1 = 1 := by
    rw [totientRecipSum_def]
    norm_num [Finset.sum_Icc_succ_top]
  have h2 : totientRecipSum 2 = 3 / 2 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), ← totientRecipSum_def, h1]
    have ht : (2 : ℕ).totient = 1 := by decide
    rw [ht]
    norm_num
  have h3 : totientRecipSum 3 = 13 / 6 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), ← totientRecipSum_def, h2]
    have ht : (3 : ℕ).totient = 2 := by decide
    rw [ht]
    norm_num
  have h4 : totientRecipSum 4 = 8 / 3 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 4), ← totientRecipSum_def, h3]
    have ht : (4 : ℕ).totient = 2 := by decide
    rw [ht]
    norm_num
  have h5 : totientRecipSum 5 = 52 / 15 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 5), ← totientRecipSum_def, h4]
    have ht : (5 : ℕ).totient = 4 := by decide
    rw [ht]
    norm_num
  have h6 : totientRecipSum 6 = 19 / 5 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 6), ← totientRecipSum_def, h5]
    have ht : (6 : ℕ).totient = 2 := by decide
    rw [ht]
    norm_num
  have h7 : totientRecipSum 7 = 163 / 35 := by
    rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 7), ← totientRecipSum_def, h6]
    have ht : (7 : ℕ).totient = 6 := by decide
    rw [ht]
    norm_num
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private lemma totientPhi_small_values :
    totientPhi 1 = 1 ∧ totientPhi 2 = 2 ∧ totientPhi 3 = 4 ∧ totientPhi 4 = 6 ∧
      totientPhi 5 = 10 ∧ totientPhi 6 = 12 ∧ totientPhi 7 = 18 := by
  decide

private lemma totientF_shift_ge {x : ℝ} (hx : 1 ≤ x) : totientF x ≤ totientF (x + 1) := by
  by_cases hx7 : 7 ≤ x
  · exact totientF_mono_on_seven hx7 (by linarith)
  · set m := ⌊x⌋₊
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx)
    have hm7 : m < 7 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
    have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxm1 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hx1_lo : ((m + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith
    have hx1_hi : x + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    rw [totientF_eq_on_Icc hm1 hmx hxm1, totientF_eq_on_Icc (by omega : 1 ≤ m + 1) hx1_lo hx1_hi]
    have hx_pos : 0 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    rcases totientRecipSum_six_values with ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    rcases totientPhi_small_values with ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
      hm | hm | hm | hm | hm | hm
    · rw [hm]
      norm_num [hA1, hA2, hP1, hP2]
      rw [← sub_nonneg]
      have hnum : 0 ≤ x ^ 2 - 3 * x + 4 := by
        nlinarith [sq_nonneg (2 * x - 3)]
      have hpos : 0 ≤ (x ^ 2 - 3 * x + 4) / (4 * x * (x + 1)) :=
        div_nonneg hnum (by positivity)
      exact hpos.trans_eq (by field_simp; ring)
    · rw [hm]
      norm_num [hA2, hA3, hP2, hP3]
      rw [← sub_nonneg]
      have hnum : 0 ≤ 5 * x ^ 2 - 19 * x + 24 := by
        nlinarith [sq_nonneg (10 * x - 19)]
      have hpos : 0 ≤ (5 * x ^ 2 - 19 * x + 24) / (12 * x * (x + 1)) :=
        div_nonneg hnum (by positivity)
      exact hpos.trans_eq (by field_simp; ring)
    · rw [hm]
      norm_num [hA3, hA4, hP3, hP4]
      rw [← sub_nonneg]
      have hnum : 0 ≤ x ^ 2 - 7 * x + 16 := by
        nlinarith [sq_nonneg (2 * x - 7)]
      have hpos : 0 ≤ (x ^ 2 - 7 * x + 16) / (4 * x * (x + 1)) :=
        div_nonneg hnum (by positivity)
      exact hpos.trans_eq (by field_simp; ring)
    · rw [hm]
      norm_num [hA4, hA5, hP4, hP5]
      rw [← sub_nonneg]
      have hnum : 0 ≤ 11 * x ^ 2 - 69 * x + 120 := by
        nlinarith [sq_nonneg (22 * x - 69)]
      have hpos : 0 ≤ (11 * x ^ 2 - 69 * x + 120) / (20 * x * (x + 1)) :=
        div_nonneg hnum (by positivity)
      exact hpos.trans_eq (by field_simp; ring)
    · rw [hm]
      norm_num [hA5, hA6, hP5, hP6]
      rw [hm] at hmx hxm1
      norm_num at hmx hxm1
      rw [← sub_nonneg]
      have hpos : 0 ≤ (15 - x) * (8 - x) / (12 * x * (x + 1)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      exact hpos.trans_eq (by field_simp; ring)
    · rw [hm]
      norm_num [hA6, hA7, hP6, hP7]
      rw [hm] at hmx hxm1
      norm_num at hmx hxm1
      rw [← sub_nonneg]
      have hnum : 0 ≤ 17 * x ^ 2 - 151 * x + 336 := by
        nlinarith [sq_nonneg (34 * x - 151)]
      have hpos : 0 ≤ (17 * x ^ 2 - 151 * x + 336) / (28 * x * (x + 1)) :=
        div_nonneg hnum (by positivity)
      exact hpos.trans_eq (by field_simp; ring)

private lemma totientF_le_nat_add_two {m : ℕ} {x : ℝ} (hmx : (m : ℝ) ≤ x)
    (hxm1 : x ≤ (m : ℝ) + 1) :
    totientF x ≤ totientF ((m + 2 : ℕ) : ℝ) := by
  by_cases hm7 : 7 ≤ m
  · have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
    exact totientF_mono_on_seven (hmR.trans hmx) (by push_cast; linarith)
  · rcases totientRecipSum_six_values with ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩
    rcases totientPhi_small_values with ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩
    have hF2 : totientF (2 : ℝ) = 0 := by
      have h2 := totientF_eq_on_Icc (by omega : 1 ≤ 2) (le_rfl : (2 : ℝ) ≤ 2) (by norm_num)
      norm_num at h2
      rw [h2, hA2, hP2]
      norm_num
    have hF4 : totientF (4 : ℝ) = 1 / 6 := by
      have h4 := totientF_eq_on_Icc (by omega : 1 ≤ 4) (le_rfl : (4 : ℝ) ≤ 4) (by norm_num)
      norm_num at h4
      rw [h4, hA4, hP4]
      norm_num
    have hF6 : totientF (6 : ℝ) = 3 / 10 := by
      have h6 := totientF_eq_on_Icc (by omega : 1 ≤ 6) (le_rfl : (6 : ℝ) ≤ 6) (by norm_num)
      norm_num at h6
      rw [h6, hA6, hP6]
      norm_num
    have hF8 : totientF (8 : ℝ) = 57 / 140 := by
      have hA8 : totientRecipSum 8 = 163 / 35 + 4 / 8 := by
        rw [totientRecipSum_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 8),
          ← totientRecipSum_def, hA7]
        have ht : (8 : ℕ).totient = 4 := by decide
        rw [ht]
        norm_num
      have hP8 : totientPhi 8 = 22 := by decide
      have h8 := totientF_eq_on_Icc (by omega : 1 ≤ 8) (le_rfl : (8 : ℝ) ≤ 8) (by norm_num)
      norm_num at h8
      rw [h8, hA8, hP8]
      norm_num
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hmx hxm1 ⊢
      rw [totientF_def, totientS_of_le_one hxm1, zero_sub, hF2]
      linarith
    · norm_num at hmx hxm1 ⊢
      have hx0 : 0 < x := by linarith
      have h1 : totientF x ≤ totientF (2 : ℝ) := by
        rw [totientF_eq_on_Icc (by omega : 1 ≤ 1) (by simpa using hmx) (by norm_num; linarith),
          totientF_eq_on_Icc (by omega : 1 ≤ 1) (by norm_num) (by norm_num)]
        norm_num [hP1]
        rw [← sub_nonneg]
        have hpos : 0 ≤ (2 - x) ^ 2 / (4 * x) := div_nonneg (sq_nonneg _) (by positivity)
        exact hpos.trans_eq (by field_simp; ring)
      exact h1.trans (by simpa using totientF_nat_mono (by omega : 1 ≤ 2) (by omega : 2 ≤ 3))
    · norm_num at hmx hxm1 ⊢
      rw [totientF_eq_on_Icc (by omega : 1 ≤ 2) (by norm_num; linarith) (by norm_num; linarith),
        hA2, hP2, hF4]
      norm_num
      have hx_pos : 0 < x := by linarith
      have hsq : 16 / 9 ≤ ((2 : ℝ) / x + x / 4) ^ 2 := by
        have hs : ((2 : ℝ) / x + x / 4) ^ 2 - 2 = ((2 : ℝ) / x - x / 4) ^ 2 := by
          field_simp; ring
        nlinarith [sq_nonneg ((2 : ℝ) / x - x / 4)]
      have hnn : 0 ≤ (2 : ℝ) / x + x / 4 := by positivity
      nlinarith
    · norm_num at hmx hxm1 ⊢
      have hx0 : 0 < x := by linarith
      have h1 : totientF x ≤ totientF (4 : ℝ) := by
        rw [totientF_eq_on_Icc (by omega : 1 ≤ 3) (by norm_num; linarith) (by norm_num; linarith),
          totientF_eq_on_Icc (by omega : 1 ≤ 3) (by norm_num) (by norm_num)]
        norm_num [hP3]
        rw [← sub_nonneg]
        have hpos : 0 ≤ (4 - x) ^ 2 / (4 * x) := div_nonneg (sq_nonneg _) (by positivity)
        exact hpos.trans_eq (by field_simp; ring)
      exact h1.trans (by simpa using totientF_nat_mono (by omega : 1 ≤ 4) (by omega : 4 ≤ 5))
    · norm_num at hmx hxm1 ⊢
      rw [totientF_eq_on_Icc (by omega : 1 ≤ 4) (by norm_num; linarith) (by norm_num; linarith),
        hA4, hP4, hF6]
      norm_num
      have hx_pos : 0 < x := by linarith
      have hsq : 6 ≤ ((6 : ℝ) / x + x / 4) ^ 2 := by
        have hs : ((6 : ℝ) / x + x / 4) ^ 2 - 6 = ((6 : ℝ) / x - x / 4) ^ 2 := by
          field_simp; ring
        nlinarith [sq_nonneg ((6 : ℝ) / x - x / 4)]
      have hnn : 0 ≤ (6 : ℝ) / x + x / 4 := by positivity
      nlinarith
    · norm_num at hmx hxm1 ⊢
      have hx0 : 0 < x := by linarith
      have h1 : totientF x ≤ totientF (6 : ℝ) := by
        rw [totientF_eq_on_Icc (by omega : 1 ≤ 5) (by norm_num; linarith) (by norm_num; linarith),
          totientF_eq_on_Icc (by omega : 1 ≤ 5) (by norm_num) (by norm_num)]
        norm_num [hP5]
        rw [← sub_nonneg]
        have hpos : 0 ≤ (6 - x) * (20 - 3 * x) / (12 * x) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        exact hpos.trans_eq (by field_simp; ring)
      exact h1.trans (by simpa using totientF_nat_mono (by omega : 1 ≤ 6) (by omega : 6 ≤ 7))
    · norm_num at hmx hxm1 ⊢
      rw [totientF_eq_on_Icc (by omega : 1 ≤ 6) (by norm_num; linarith) (by norm_num; linarith),
        hA6, hP6, hF8]
      norm_num
      have hx_pos : 0 < x := by linarith
      have hsq : 12 ≤ ((12 : ℝ) / x + x / 4) ^ 2 := by
        have hs : ((12 : ℝ) / x + x / 4) ^ 2 - 12 = ((12 : ℝ) / x - x / 4) ^ 2 := by
          field_simp; ring
        nlinarith [sq_nonneg ((12 : ℝ) / x - x / 4)]
      have hnn : 0 ≤ (12 : ℝ) / x + x / 4 := by positivity
      nlinarith

/-- Totient increment inequality for large increments: if $x \ge 0$ and $y \ge 2$, then
$S(x + y) - S(x) \ge y / 4$. -/
theorem totientS_add_sub_ge_of_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y) :
    y / 4 ≤ totientS (x + y) - totientS x := by
  set m := ⌊x⌋₊
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx
  have hxm1 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hle1 : totientF x ≤ totientF ((m + 2 : ℕ) : ℝ) := totientF_le_nat_add_two hmx hxm1
  have hle2 : totientF ((m + 2 : ℕ) : ℝ) ≤ totientF (x + y) :=
    totientF_ge_nat_of_le (by omega) (by push_cast; linarith)
  have hF : totientF x ≤ totientF (x + y) := hle1.trans hle2
  rw [totientF_def, totientF_def] at hF
  linarith

/-- Totient increment inequality for unit-shifted inputs: if $x \ge 1$ and $y \ge 1$, then
$S(x + y) - S(x) \ge y / 4$. -/
theorem totientS_add_sub_ge_of_one_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    y / 4 ≤ totientS (x + y) - totientS x := by
  by_cases hy2 : 2 ≤ y
  · exact totientS_add_sub_ge_of_two_le (by linarith) hy2
  · set m := ⌊x⌋₊
    have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx)
    have hmx : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxm1 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    by_cases hzm2 : ((m + 2 : ℕ) : ℝ) ≤ x + y
    · have hle1 := totientF_le_nat_add_two hmx hxm1
      have hle2 := totientF_ge_nat_of_le (by omega : 2 ≤ m + 2) hzm2
      have hF := hle1.trans hle2
      rw [totientF_def, totientF_def] at hF
      linarith
    · have h1 : totientF x ≤ totientF (x + 1) := totientF_shift_ge hx
      have h2 : totientF x ≤ totientF ((m + 2 : ℕ) : ℝ) := totientF_le_nat_add_two hmx hxm1
      have h2' : totientF x ≤ totientF (((m + 1 : ℕ) : ℝ) + 1) := by
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rwa [← hcast]
      have hm_le_x1 : ((m + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith
      have hx1_le_xy : x + 1 ≤ x + y := by linarith
      have hxy_le_m2 : x + y ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast at hzm2 ⊢; linarith
      have hmin := totientF_concave_on_Icc (by omega : 1 ≤ m + 1)
        hm_le_x1 (by push_cast; linarith) (by push_cast; rfl) hx1_le_xy hxy_le_m2
      have hF : totientF x ≤ totientF (x + y) := (le_min h1 h2').trans hmin
      rw [totientF_def, totientF_def] at hF
      linarith

/-- Totient increment lower bound at integers: for every integer $m \ge 2$,
$S(m) \ge m / 4$. -/
theorem totientS_nat_ge {m : ℕ} (hm : 2 ≤ m) : (m : ℝ) / 4 ≤ totientS (m : ℝ) := by
  have h := totientS_add_sub_ge_of_two_le (x := 0) (y := (m : ℝ)) le_rfl (by exact_mod_cast hm)
  simpa using h

/-- Non-negativity of the weighted totient sum: for every `x : ℝ`, `0 ≤ totientS x`. -/
theorem totientS_nonneg {x : ℝ} : 0 ≤ totientS x := by
  rw [totientS_def]
  split_ifs with hx0
  · refine Finset.sum_nonneg fun e he ↦ ?_
    have he_lt : (e : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
    have h1 : 0 ≤ 1 - (e : ℝ) / x := sub_nonneg.mpr ((div_le_one hx0).mpr he_lt.le)
    exact mul_nonneg h1 (by positivity)
  · exact le_rfl

/-- Monotonicity of the weighted totient sum on `[0, ∞)`: if `0 ≤ x` and `x ≤ y`, then
`totientS x ≤ totientS y`. -/
theorem totientS_mono_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : totientS x ≤ totientS y := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simpa [totientS_zero] using totientS_nonneg
  · have hy0 : 0 < y := hx0.trans_le hxy
    rw [totientS_def, totientS_def, ite_eq_left hx0, ite_eq_left hy0]
    have hsub : Finset.Ico 1 ⌈x⌉₊ ⊆ Finset.Ico 1 ⌈y⌉₊ :=
      Finset.Ico_subset_Ico_right (Nat.ceil_le_ceil hxy)
    have hterm_le :
        ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / x) * ((e.totient : ℝ) / (e : ℝ)) ≤
          ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / y) * ((e.totient : ℝ) / (e : ℝ)) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have hdiv : (e : ℝ) / y ≤ (e : ℝ) / x := by gcongr
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) (by positivity)
    have hsub_le :
        ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / y) * ((e.totient : ℝ) / (e : ℝ)) ≤
          ∑ e ∈ Finset.Ico 1 ⌈y⌉₊, (1 - (e : ℝ) / y) * ((e.totient : ℝ) / (e : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ ?_
      have he_lt : (e : ℝ) < y := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
      exact mul_nonneg (sub_nonneg.mpr ((div_le_one hy0).mpr he_lt.le)) (by positivity)
    exact hterm_le.trans hsub_le

/-- Linear lower bound on the weighted totient sum: for every `x ≥ 2`, `x / 4 ≤ totientS x`. -/
theorem totientS_ge_of_two_le {x : ℝ} (hx : 2 ≤ x) : x / 4 ≤ totientS x := by
  have h := totientS_add_sub_ge_of_two_le (x := 0) (y := x) le_rfl hx
  simpa using h

end Papers.arxiv_2607_23302
