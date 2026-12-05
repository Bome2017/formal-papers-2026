module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collier Gaiser, Mojtaba Ramezanpour, "A
   sharp lower bound for some reciprocal Rado numbers", arXiv:2607.04373 (v1),
   https://arxiv.org/abs/2607.04373v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_04373.SpacingAndTwoTerm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $r$-Color Lower Bound $f_r(k) \ge (2^r - 1) k^r$ for $k \ge 3$

This module formalizes the $r$-color lower bound $f_r(k) \ge (2^r - 1) k^r$ for all $k \ge 3$ and
$r \ge 1$, together with the combined main lower-bound theorem, from Collier Gaiser and Mojtaba
Ramezanpour, *A sharp lower bound for some reciprocal Rado numbers* (`arXiv:2607.04373v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04373.recipRadoColoring` and
  `Papers.arxiv_2607_04373.recipRadoColoring_eq_zero_of_mem_outer`: explicit $r$-coloring of
  $\{1, \dots, (2^r - 1) k^r - 1\}$ into nested dyadic/geometric intervals and public API
  identifying color `0` on `{1, ..., 2^r - 2}` ($r = 2$) and `{(2^r - 1)k, ...}` when specialized.
- `Papers.arxiv_2607_04373.not_hasMonoUnitFractionSol_recipRadoColoring`: proof that
  `recipRadoColoring` admits no monochromatic solution to $\sum_{j=1}^k 1 / x_j = 1 / y$ when
  $k \ge 3$.
- `Papers.arxiv_2607_04373.two_pow_sub_one_mul_pow_le_recipRado`: $(2^r - 1) k^r \le f_r(k)$ for
  all $r \ge 1$ and $k \ge 3$.
- `Papers.arxiv_2607_04373.recipRado_main_lower_bounds`: combined statement of both parts of the
  main $r$-color lower bound ($4^r / 2 \le f_r(2)$ for $r \ge 1$, and $(2^r - 1) k^r \le f_r(k)$
  for $k \ge 3, r \ge 1$).

## Source correspondence

Corresponds to `Lower_Bound_Unit_Fractions.tex`
(`arXiv:2607.04373v1`):
- `\label{Lemma:CommonCoefficients_k>=3}` and `\label{Inequality:1}` (lines 213–293):
  `recipRadoColoring`, `not_hasMonoUnitFractionSol_recipRadoColoring`,
  `two_pow_sub_one_mul_pow_le_recipRado`.
- `\label{Theorem:Main}` (lines 88–94): `recipRado_main_lower_bounds`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2607_04373

/-! ### 1. Nested Interval Coloring and Avoidance for `k ≥ 3` -/

section CaseKGeThree

private def generalColorIndexAux (r k z : ℕ) : ℕ :=
  if z < 2 ^ r - 1 then
    if h : ∃ i ∈ Finset.Icc 2 r, 2 ^ (i - 1) - 1 ≤ z ∧ z < 2 ^ i - 1 then
      Nat.find h - 1
    else 0
  else if z < (2 ^ r - 1) * k then 0
  else if h : ∃ i ∈ Finset.Icc 2 r,
      (2 ^ r - 1) * k ^ (i - 1) ≤ z ∧ z < (2 ^ r - 1) * k ^ i then
    Nat.find h - 1
  else 0

private lemma generalColorIndexAux_lt {r k z : ℕ} (hr : 1 ≤ r) :
    generalColorIndexAux r k z < r := by
  dsimp [generalColorIndexAux]
  split_ifs with h1 hex1 h2 hex2
  · have hbd := Finset.mem_Icc.mp (Nat.find_spec hex1).1
    omega
  · exact hr
  · exact hr
  · have hbd := Finset.mem_Icc.mp (Nat.find_spec hex2).1
    omega
  · exact hr

/-- Explicit `r`-coloring of `{1, ..., (2^r - 1) * k^r - 1}` avoiding monochromatic solutions to
`∑ j : Fin k, 1 / x j = 1 / y` when `3 ≤ k`. Note that color `0` corresponds to `A₁` and color
`i - 1` (`2 ≤ i ≤ r`) corresponds to `A_i = A_i' ∪ A_i''`. -/
noncomputable def recipRadoColoring (r k : ℕ) (hr : 1 ≤ r) :
    Finset.Icc 1 ((2 ^ r - 1) * k ^ r - 1) → Fin r :=
  fun z ↦ ⟨generalColorIndexAux r k z.1, generalColorIndexAux_lt hr⟩

private lemma coe_recipRadoColoring {r k : ℕ} (hr : 1 ≤ r)
    (z : Finset.Icc 1 ((2 ^ r - 1) * k ^ r - 1)) :
    (recipRadoColoring r k hr z : ℕ) = generalColorIndexAux r k z.1 := rfl

/-- For `r = 2`, the second color class `1 : Fin 2` of `recipRadoColoring 2 k` covers
`{1, 2} ∪ {3k, ..., 3k² - 1}`, so `{1, 2} ∪ {3k, ..., 3k² - 1}` admits no solution to
`∑ j : Fin k, 1 / x j = 1 / y` when `3 ≤ k`. -/
theorem recipRadoColoring_two_eq_one {k : ℕ} (hk3 : 3 ≤ k)
    (z : Finset.Icc 1 ((2 ^ 2 - 1) * k ^ 2 - 1))
    (hz : z.1 ≤ 2 ∨ 3 * k ≤ z.1) :
    recipRadoColoring 2 k (by decide) z = ⟨1, by decide⟩ := by
  apply Fin.ext
  rw [coe_recipRadoColoring]
  dsimp [generalColorIndexAux]
  have hz_mem := Finset.mem_Icc.mp z.2
  have hpow : 2 ^ 2 - 1 = 3 := by norm_num
  rcases hz with hle2 | hge3k
  · have h3 : z.1 < 3 := by omega
    have hex1 : ∃ i ∈ Finset.Icc 2 2, 2 ^ (i - 1) - 1 ≤ z.1 ∧ z.1 < 2 ^ i - 1 :=
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by omega, by omega⟩
    split_ifs with h_lt
    · have hspec := (Finset.mem_Icc.mp (Nat.find_spec hex1).1)
      omega
    · exact absurd h3 h_lt
  · have h1 : ¬ z.1 < 3 := by omega
    have h2 : ¬ z.1 < 3 * k := by omega
    have hz_ub : z.1 < 3 * k ^ 2 := by
      have hk_sq : 1 ≤ 3 * k ^ 2 := by nlinarith
      omega
    have hex2 : ∃ i ∈ Finset.Icc 2 2,
        3 * k ^ (i - 1) ≤ z.1 ∧ z.1 < 3 * k ^ i :=
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hge3k, by simpa using hz_ub⟩
    split_ifs with h_lt h_ex1
    · exact absurd h_lt h1
    · exact absurd h_lt h1
    · have hspec := (Finset.mem_Icc.mp (Nat.find_spec hex2).1)
      omega

private lemma exists_pow_two_sub_one_interval {z M : ℕ} (hz1 : 1 ≤ z) (hzM : z < 2 ^ M - 1) :
    ∃ j ∈ Finset.Icc 1 M, 2 ^ j - 1 ≤ z ∧ z < 2 ^ (j + 1) - 1 := by
  induction M with
  | zero => simp at hzM
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM1
    · exfalso; simp at hzM; omega
    · by_cases hlt : z < 2 ^ M - 1
      · obtain ⟨j, hj, hlo, hhi⟩ := ih hlt
        have hjb := Finset.mem_Icc.mp hj
        exact ⟨j, Finset.mem_Icc.mpr ⟨hjb.1, by omega⟩, hlo, hhi⟩
      · exact ⟨M, Finset.mem_Icc.mpr ⟨hM1, Nat.le_succ M⟩, by omega, hzM⟩

private lemma exists_mul_pow_k_interval {z r k : ℕ} (hr : 1 ≤ r)
    (hz_ge : (2 ^ r - 1) * k ≤ z) (hz_lt : z < (2 ^ r - 1) * k ^ r) :
    ∃ i ∈ Finset.Icc 2 r, (2 ^ r - 1) * k ^ (i - 1) ≤ z ∧ z < (2 ^ r - 1) * k ^ i := by
  suffices ∀ m, 2 ≤ m → m ≤ r → z < (2 ^ r - 1) * k ^ m →
      ∃ i ∈ Finset.Icc 2 m, (2 ^ r - 1) * k ^ (i - 1) ≤ z ∧ z < (2 ^ r - 1) * k ^ i by
    exact this r (by
      by_contra hr1
      have hr_eq : r = 1 := by omega
      subst hr_eq; simp at hz_ge hz_lt; omega) le_rfl hz_lt
  intro m hm2
  induction m with
  | zero => omega
  | succ m ih =>
    intro hmr hzm
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hz_ge, hzm⟩
    · have hm2' : 2 ≤ m := by omega
      by_cases hlt : z < (2 ^ r - 1) * k ^ m
      · obtain ⟨i, hi, hlo, hhi⟩ := ih hm2' (by omega) hlt
        exact ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by
          have := (Finset.mem_Icc.mp hi).2; omega⟩, hlo, hhi⟩
      · exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          by simpa [Nat.add_sub_cancel] using not_lt.mp hlt, hzm⟩

private def generalColorClass (r k i : ℕ) : Set ℕ :=
  if i = 0 then {z | 2 ^ r - 1 ≤ z ∧ z < (2 ^ r - 1) * k}
  else {z | (2 ^ i - 1 ≤ z ∧ z < 2 ^ (i + 1) - 1) ∨
      ((2 ^ r - 1) * k ^ i ≤ z ∧ z < (2 ^ r - 1) * k ^ (i + 1))}

private lemma generalColorIndexAux_mem_class {r k z : ℕ} (hr : 1 ≤ r)
    (hz1 : 1 ≤ z) (hz_lt : z < (2 ^ r - 1) * k ^ r) :
    z ∈ generalColorClass r k (generalColorIndexAux r k z) := by
  dsimp [generalColorIndexAux]
  split_ifs with h1 hex1 h2 hex2
  · obtain ⟨hmem, hlo, hhi⟩ := Nat.find_spec hex1
    have hi2 := (Finset.mem_Icc.mp hmem).1
    have hne : Nat.find hex1 - 1 ≠ 0 := by omega
    simp only [generalColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq]
    have h1' : Nat.find hex1 - 1 + 1 = Nat.find hex1 := by omega
    exact Or.inl ⟨hlo, by simpa [h1'] using hhi⟩
  · exfalso
    obtain ⟨j, hj, hlo, hhi⟩ := exists_pow_two_sub_one_interval hz1 h1
    have hjb := Finset.mem_Icc.mp hj
    have hj_sub : j + 1 - 1 = j := by omega
    have hj_lt_r : j < r := by
      by_contra hge
      have h1_pow : 2 ^ r - 1 ≤ 2 ^ j - 1 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (not_lt.mp hge); omega
      omega
    exact hex1 ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj_sub ▸ hlo, hhi⟩
  · simp only [generalColorClass, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨not_lt.mp h1, h2⟩
  · obtain ⟨hmem, hlo, hhi⟩ := Nat.find_spec hex2
    have hi2 := (Finset.mem_Icc.mp hmem).1
    have hne : Nat.find hex2 - 1 ≠ 0 := by omega
    simp only [generalColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq]
    have h1' : Nat.find hex2 - 1 + 1 = Nat.find hex2 := by omega
    exact Or.inr ⟨hlo, by simpa [h1'] using hhi⟩
  · exfalso
    exact hex2 (exists_mul_pow_k_interval hr (not_lt.mp h2) hz_lt)

private lemma not_sol_generalColorClass_zero {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k)
    {x : Fin k → ℕ} {y : ℕ} (hx : ∀ j, x j ∈ generalColorClass r k 0)
    (hy : y ∈ generalColorClass r k 0) (hsol : Nat.IsUnitFractionSol k x y) : False := by
  simp only [generalColorClass, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
  have h2r_pos : 0 < 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr
    omega
  have hterm : ∀ j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k : ℕ) : ℚ) < 1 / (x j : ℚ) :=
    fun j ↦ one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left j))
      (Nat.cast_lt.mpr (hx j).2)
  have hsum_lt : ∑ j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k : ℕ) : ℚ) <
      ∑ j : Fin k, (1 : ℚ) / (x j : ℚ) :=
    Finset.sum_lt_sum (fun j _ ↦ (hterm j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm _⟩
  have hsum_eq : ∑ j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k : ℕ) : ℚ) =
      1 / ((2 ^ r - 1 : ℕ) : ℚ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2rq : ((2 ^ r - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2r_pos.ne'
    field_simp
  have hgt : (1 : ℚ) / ((2 ^ r - 1 : ℕ) : ℚ) < 1 / (y : ℚ) := by
    rw [← hsum_eq]; exact hsum_lt.trans_eq hsol.sum_eq
  have hy_lt : y < 2 ^ r - 1 := by
    have hq := (one_div_lt_one_div (Nat.cast_pos.mpr h2r_pos)
      (Nat.cast_pos.mpr hsol.pos_right)).mp hgt
    exact_mod_cast hq
  exact absurd hy.1 (not_le.mpr hy_lt)

private lemma ineq_one_contradiction {i r k : ℕ} (hi2 : 2 ≤ i) (hir : i ≤ r) (hk : 3 ≤ k)
    (hineq : ((2 ^ i - 3 : ℕ) : ℚ) * ((2 ^ i - 2 : ℕ) : ℚ) ≥
      ((k : ℚ) / ((k - 1 : ℕ) : ℚ)) * ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i - 2) : ℕ) : ℚ)) :
    False := by
  have hk_sub_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2r_ge : 2 ^ i - 1 ≤ 2 ^ r - 1 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hir; omega
  have h2i_ge4 : 4 ≤ 2 ^ i := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi2
    simpa using this
  have hnat_clear : (2 ^ i - 3) * (2 ^ i - 2) * (k - 1) ≥ k * (2 ^ r - 1) * k ^ (i - 2) := by
    have hq : ((k - 1 : ℕ) : ℚ) * (((2 ^ i - 3 : ℕ) : ℚ) * ((2 ^ i - 2 : ℕ) : ℚ)) ≥
        (k : ℚ) * ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i - 2) : ℕ) : ℚ) := by
      have hmul := mul_le_mul_of_nonneg_left hineq hk_sub_pos.le
      have hdiv : ((k - 1 : ℕ) : ℚ) * (((k : ℚ) / ((k - 1 : ℕ) : ℚ)) *
          ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i - 2) : ℕ) : ℚ)) =
          (k : ℚ) * ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i - 2) : ℕ) : ℚ) := by
        field_simp
      linarith
    have hq_nat : ((k * (2 ^ r - 1) * k ^ (i - 2) : ℕ) : ℚ) ≤
        (((2 ^ i - 3) * (2 ^ i - 2) * (k - 1) : ℕ) : ℚ) := by
      simp only [Nat.cast_mul]; linarith
    exact Nat.cast_le.mp hq_nat
  rcases eq_or_lt_of_le hi2 with rfl | hi3
  · have h2r_ge3 : 3 ≤ 2 ^ r - 1 := by omega
    have hpow2 : 2 ^ 2 = 4 := by norm_num
    have hk_pow : k ^ (2 - 2) = 1 := by simp
    rw [hpow2, hk_pow] at hnat_clear
    have h2_le : k * 3 ≤ k * (2 ^ r - 1) := Nat.mul_le_mul_left k h2r_ge3
    omega
  · rcases eq_or_lt_of_le (show 3 ≤ i from hi3) with rfl | hi4
    · have h2r_ge7 : 7 ≤ 2 ^ r - 1 := by omega
      have h30 : (2 ^ 3 - 3) * (2 ^ 3 - 2) * (k - 1) = 30 * (k - 1) := by ring
      have hrhs : 7 * k ^ 2 ≤ k * (2 ^ r - 1) * k ^ (3 - 2) := by
        have h1 : k * 7 * k ≤ k * (2 ^ r - 1) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left k h2r_ge7)
        have h2 : k * 7 * k = 7 * k ^ 2 := by ring
        have h3 : k * (2 ^ r - 1) * k ^ (3 - 2) = k * (2 ^ r - 1) * k := by simp [pow_one]
        omega
      have hbound : 7 * k ^ 2 ≤ 30 * (k - 1) := le_trans hrhs (h30 ▸ hnat_clear)
      rcases eq_or_lt_of_le hk with rfl | hk4
      · omega
      · rcases eq_or_lt_of_le (show 4 ≤ k from hk4) with rfl | hk5
        · omega
        · have h1 : 5 * k ≤ k * k := Nat.mul_le_mul_right k (by omega : 5 ≤ k)
          have hk_sq : k * k = k ^ 2 := by ring
          omega
    · rcases eq_or_lt_of_le (show 4 ≤ i from hi4) with rfl | hi5
      · have h2r_ge15 : 15 ≤ 2 ^ r - 1 := by omega
        have h182 : (2 ^ 4 - 3) * (2 ^ 4 - 2) * (k - 1) = 182 * (k - 1) := by ring
        have hrhs : 15 * k ^ 3 ≤ k * (2 ^ r - 1) * k ^ (4 - 2) := by
          have h1 : k * 15 * k ^ 2 ≤ k * (2 ^ r - 1) * k ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k h2r_ge15)
          have h2 : k * 15 * k ^ 2 = 15 * k ^ 3 := by ring
          have h3 : k * (2 ^ r - 1) * k ^ (4 - 2) = k * (2 ^ r - 1) * k ^ 2 := by norm_num
          omega
        have hbound : 15 * k ^ 3 ≤ 182 * (k - 1) := le_trans hrhs (h182 ▸ hnat_clear)
        rcases eq_or_lt_of_le hk with rfl | hk4
        · omega
        · have h1 : 4 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2 : 15 * 4 ^ 2 * k ≤ 15 * k ^ 2 * k := by nlinarith
          have h3 : 15 * k ^ 3 = 15 * k ^ 2 * k := by ring
          omega
      · have h2i_ge32 : 32 ≤ 2 ^ i := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi5
        by_cases hk4 : 4 ≤ k
        · have h4_2 : 2 ^ i ≤ 4 ^ (i - 2) := by
            have h4 : 4 ^ (i - 2) = 2 ^ (2 * (i - 2)) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            rw [h4]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have hk_pow : 2 ^ i ≤ k ^ (i - 2) := le_trans h4_2 (Nat.pow_le_pow_left hk4 (i - 2))
          have hbig : (2 ^ i - 3) * (2 ^ i - 1) < k ^ (i - 2) * (2 ^ r - 1) := by
            have hlt1 : 2 ^ i - 3 < k ^ (i - 2) := by omega
            have hle2 : 2 ^ i - 1 ≤ 2 ^ r - 1 := h2r_ge
            exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 (by omega))
              (Nat.mul_le_mul_left _ hle2)
          have hle_clear :
              (2 ^ i - 3) * (2 ^ i - 2) * (k - 1) ≤ (2 ^ i - 3) * (2 ^ i - 1) * (k - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          have hlt_clear : (2 ^ i - 3) * (2 ^ i - 1) < (2 ^ r - 1) * k ^ (i - 2) := by
            rw [Nat.mul_comm (2 ^ r - 1)]
            exact hbig
          have hlt_mul :
              (2 ^ i - 3) * (2 ^ i - 1) * (k - 1) < (2 ^ r - 1) * k ^ (i - 2) * k := by
            have h1 :
                (2 ^ i - 3) * (2 ^ i - 1) * (k - 1) < (2 ^ r - 1) * k ^ (i - 2) * (k - 1) :=
              Nat.mul_lt_mul_of_pos_right hlt_clear (by omega)
            have h2 : (2 ^ r - 1) * k ^ (i - 2) * (k - 1) ≤ (2 ^ r - 1) * k ^ (i - 2) * k :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have hcomm : (2 ^ r - 1) * k ^ (i - 2) * k = k * (2 ^ r - 1) * k ^ (i - 2) := by ring
          omega
        · have hk3 : k = 3 := by omega
          subst hk3
          have h34_pow : 2 ^ (i + 1) < 3 ^ (i - 1) := by
            have hind : ∀ d : ℕ, 2 ^ (d + 6) < 3 ^ (d + 4) := by
              intro d
              induction d with
              | zero => decide
              | succ d ih =>
                calc 2 ^ (d + 1 + 6)
                    = 2 * 2 ^ (d + 6) := by rw [show d + 1 + 6 = (d + 6) + 1 by omega, pow_succ']
                  _ < 2 * 3 ^ (d + 4) := Nat.mul_lt_mul_of_pos_left ih (by omega)
                  _ ≤ 3 * 3 ^ (d + 4) := by omega
                  _ = 3 ^ (d + 1 + 4) := by
                      rw [show d + 1 + 4 = (d + 4) + 1 by omega, ← pow_succ']
            have h5 : i + 1 = (i - 5) + 6 := by omega
            have h6 : i - 1 = (i - 5) + 4 := by omega
            rw [h5, h6]
            exact hind (i - 5)
          have hnat_clear3 :
              (2 ^ i - 3) * (2 ^ i - 2) * 2 ≥ 3 * (2 ^ r - 1) * 3 ^ (i - 2) := by
            simpa using hnat_clear
          have h3i_eq : 3 * 3 ^ (i - 2) = 3 ^ (i - 1) := by
            have hi_eq : i - 1 = (i - 2) + 1 := by omega
            rw [hi_eq, pow_succ', mul_comm]
          have hbound : (2 ^ i - 3) * (2 ^ i - 2) * 2 < 3 * (2 ^ i - 1) * 3 ^ (i - 2) := by
            have h1 : (2 ^ i - 3) * (2 ^ i - 2) * 2 < (2 ^ i - 1) * 2 ^ (i + 1) := by
              have hlt_a : 2 ^ i - 3 < 2 ^ i - 1 := by omega
              have hlt_b : (2 ^ i - 2) * 2 < 2 ^ (i + 1) := by
                rw [pow_succ']; omega
              calc (2 ^ i - 3) * (2 ^ i - 2) * 2
                  = (2 ^ i - 3) * ((2 ^ i - 2) * 2) := by ring
                _ < (2 ^ i - 1) * ((2 ^ i - 2) * 2) :=
                    Nat.mul_lt_mul_of_pos_right hlt_a (by omega)
                _ < (2 ^ i - 1) * 2 ^ (i + 1) := Nat.mul_lt_mul_of_pos_left hlt_b (by omega)
            have h2 : (2 ^ i - 1) * 2 ^ (i + 1) < (2 ^ i - 1) * 3 ^ (i - 1) :=
              Nat.mul_lt_mul_of_pos_left h34_pow (by omega)
            calc (2 ^ i - 3) * (2 ^ i - 2) * 2 < (2 ^ i - 1) * 2 ^ (i + 1) := h1
              _ < (2 ^ i - 1) * 3 ^ (i - 1) := h2
              _ = 3 * (2 ^ i - 1) * 3 ^ (i - 2) := by rw [← h3i_eq]; ring
          have hmono_r : 3 * (2 ^ i - 1) * 3 ^ (i - 2) ≤ 3 * (2 ^ r - 1) * 3 ^ (i - 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h2r_ge)
          omega

private lemma not_sol_generalColorClass_pos {r k i : ℕ} (hk : 3 ≤ k) (hir : i ≤ r - 1)
    (hi1 : 1 ≤ i) {x : Fin k → ℕ} {y : ℕ}
    (hx : ∀ j, x j ∈ generalColorClass r k i) (hy : y ∈ generalColorClass r k i)
    (hsol : Nat.IsUnitFractionSol k x y) : False := by
  have hne : i ≠ 0 := by omega
  simp only [generalColorClass, hne, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
  have hk_ge2 : 2 ≤ k := by omega
  have h2r_sub_ge2 : 3 ≤ 2 ^ r - 1 := by
    have : 4 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ r)
    omega
  have hgap : 2 ^ (i + 1) - 1 ≤ (2 ^ r - 1) * k ^ i := by
    have h1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
    have h2 : 2 ^ i ≤ k ^ i := Nat.pow_le_pow_left (by omega) i
    have hk_pow_pos : 0 < k ^ i := Nat.one_le_pow i k (by omega)
    calc 2 ^ (i + 1) - 1 ≤ 2 * 2 ^ i := by omega
      _ ≤ 2 * k ^ i := Nat.mul_le_mul_left 2 h2
      _ ≤ (2 ^ r - 1) * k ^ i := Nat.mul_le_mul_right _ (by omega)
  by_cases hex : ∃ j : Fin k, x j < 2 ^ (i + 1) - 1
  · obtain ⟨j₀, hj₀_lt⟩ := hex
    have hj₀S : 2 ^ i - 1 ≤ x j₀ ∧ x j₀ < 2 ^ (i + 1) - 1 := by
      rcases hx j₀ with hS | hL
      · exact hS
      · exfalso; exact absurd hL.1 (not_le.mpr (lt_of_lt_of_le hj₀_lt hgap))
    have hj₀_eq : (1 : ℚ) / (y : ℚ) - 1 / (x j₀ : ℚ) =
        ∑ j ∈ Finset.univ.erase j₀, (1 : ℚ) / (x j : ℚ) := by
      have h := hsol.sum_eq
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin k ↦ (1 : ℚ) / (x j : ℚ))
        (Finset.mem_univ j₀)] at h
      linarith
    have hy_lt_j₀ : y < x j₀ := hsol.lt hk_ge2 j₀
    have hyS : 2 ^ i - 1 ≤ y ∧ y < 2 ^ (i + 1) - 1 := by
      rcases hy with hS | hL
      · exact hS
      · exfalso; exact absurd hL.1 (not_le.mpr (lt_of_lt_of_le (lt_trans hy_lt_j₀ hj₀_lt) hgap))
    have hotherL : ∀ j : Fin k, j ≠ j₀ →
        (2 ^ r - 1) * k ^ i ≤ x j ∧ x j < (2 ^ r - 1) * k ^ (i + 1) := by
      intro j hjne
      rcases hx j with hS | hL
      · exfalso
        have hpos_sum : (0 : ℚ) < ∑ m ∈ (Finset.univ.erase j₀).erase j,
            (1 : ℚ) / (x m : ℚ) := by
          have : ∃ m : Fin k, m ≠ j₀ ∧ m ≠ j := by
            by_cases h0 : j₀.1 ≠ 0 ∧ j.1 ≠ 0
            · exact ⟨⟨0, by omega⟩, fun h ↦ h0.1 (congrArg Fin.val h.symm),
                fun h ↦ h0.2 (congrArg Fin.val h.symm)⟩
            · by_cases h1 : j₀.1 ≠ 1 ∧ j.1 ≠ 1
              · exact ⟨⟨1, by omega⟩, fun h ↦ h1.1 (congrArg Fin.val h.symm),
                  fun h ↦ h1.2 (congrArg Fin.val h.symm)⟩
              · have hij_val : j₀.1 ≠ j.1 := fun hv ↦ hjne (Fin.ext hv.symm)
                refine ⟨⟨2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩
                · have hv : 2 = j₀.1 := congrArg Fin.val h; omega
                · have hv : 2 = j.1 := congrArg Fin.val h; omega
          obtain ⟨m, hm1, hm2⟩ := this
          have hm_mem : m ∈ (Finset.univ.erase j₀).erase j :=
            Finset.mem_erase.mpr ⟨hm2, Finset.mem_erase.mpr ⟨hm1, Finset.mem_univ _⟩⟩
          exact lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr (hsol.pos_left m)))
            (Finset.single_le_sum (f := fun m : Fin k ↦ (1 : ℚ) / (x m : ℚ))
              (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) hm_mem)
        have hsub : (1 : ℚ) / (y : ℚ) - 1 / (x j₀ : ℚ) - 1 / (x j : ℚ) > 0 := by
          have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
          have hsum2 : ∑ m ∈ Finset.univ.erase j₀, (1 : ℚ) / (x m : ℚ) =
              1 / (x j : ℚ) + ∑ m ∈ (Finset.univ.erase j₀).erase j, (1 : ℚ) / (x m : ℚ) :=
            (Finset.add_sum_erase _ _ hj_mem).symm
          linarith
        have h2i_ge2 : 2 ≤ 2 ^ i := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi1
        have h2i_sub_pos : 0 < 2 ^ i - 1 := by omega
        have hy_ge_s : (1 : ℚ) / (y : ℚ) ≤ 1 / ((2 ^ i - 1 : ℕ) : ℚ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr h2i_sub_pos) (Nat.cast_le.mpr hyS.1)
        have h2i1_ge4 : 4 ≤ 2 ^ (i + 1) := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i + 1)
        have hj₀_ub : x j₀ ≤ 2 ^ (i + 1) - 2 := by omega
        have hj_ub : x j ≤ 2 ^ (i + 1) - 2 := by omega
        have hj₀_le : (1 : ℚ) / ((2 ^ (i + 1) - 2 : ℕ) : ℚ) ≤ 1 / (x j₀ : ℚ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr (hsol.pos_left j₀))
            (Nat.cast_le.mpr hj₀_ub)
        have hj_le : (1 : ℚ) / ((2 ^ (i + 1) - 2 : ℕ) : ℚ) ≤ 1 / (x j : ℚ) :=
          one_div_le_one_div_of_le (Nat.cast_pos.mpr (hsol.pos_left j))
            (Nat.cast_le.mpr hj_ub)
        have h2eq : ((2 ^ (i + 1) - 2 : ℕ) : ℚ) = 2 * ((2 ^ i - 1 : ℕ) : ℚ) := by
          have h1 : 2 ^ (i + 1) - 2 = 2 * (2 ^ i - 1) := by rw [pow_succ']; omega
          exact_mod_cast h1
        have hsum_zero : (1 : ℚ) / ((2 ^ i - 1 : ℕ) : ℚ) -
            1 / ((2 ^ (i + 1) - 2 : ℕ) : ℚ) - 1 / ((2 ^ (i + 1) - 2 : ℕ) : ℚ) = 0 := by
          have hpos_q : (0 : ℚ) < ((2 ^ i - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr h2i_sub_pos
          rw [h2eq]; field_simp; ring
        linarith
      · exact hL
    have hlow : (1 : ℚ) / (((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ)) ≤
        1 / (y : ℚ) - 1 / (x j₀ : ℚ) := by
      have h2i_ge2 : 2 ≤ 2 ^ i := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi1
      have h2i1_ge4 : 4 ≤ 2 ^ (i + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i + 1)
      have hs : 1 ≤ 2 ^ i - 1 := by omega
      have hst : (2 ^ i - 1) + (2 ^ i - 1) = 2 ^ (i + 1) - 2 := by rw [pow_succ']; omega
      have hst1 : 2 ^ (i + 1) - 2 - 1 = 2 ^ (i + 1) - 3 := by omega
      have hj₀_le : x j₀ ≤ (2 ^ i - 1) + (2 ^ i - 1) := by omega
      have h := sub_inv_le_inv_sub_inv (t := 2 ^ i - 1) hs hyS.1 hy_lt_j₀ hj₀_le
      rw [hst, hst1] at h
      linarith
    have hhi : (1 : ℚ) / (y : ℚ) - 1 / (x j₀ : ℚ) ≤
        ((k - 1 : ℕ) : ℚ) / (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) := by
      rw [hj₀_eq]
      have hterm_le : ∀ j ∈ Finset.univ.erase j₀,
          (1 : ℚ) / (x j : ℚ) ≤ 1 / (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) := fun j hj ↦ by
        have hL := hotherL j (Finset.mem_erase.mp hj).1
        have hcast : ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ) =
            (((2 ^ r - 1) * k ^ i : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity)) (Nat.cast_le.mpr hL.1)
      calc ∑ j ∈ Finset.univ.erase j₀, (1 : ℚ) / (x j : ℚ)
          ≤ ∑ _ ∈ Finset.univ.erase j₀,
              (1 : ℚ) / (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) :=
            Finset.sum_le_sum hterm_le
        _ = ((k - 1 : ℕ) : ℚ) / (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hcmp := le_trans hlow hhi
    have hk_sub_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2i1_ge4 : 4 ≤ 2 ^ (i + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ i + 1)
    have h2i_3_pos : (0 : ℚ) < ((2 ^ (i + 1) - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2i_2_pos : (0 : ℚ) < ((2 ^ (i + 1) - 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hineq : ((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ) ≥
        ((k : ℚ) / ((k - 1 : ℕ) : ℚ)) * ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i + 1 - 2) : ℕ) : ℚ) := by
      have hcross : ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ) ≤
          ((k - 1 : ℕ) : ℚ) * (((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ)) := by
        have hmul := mul_le_mul_of_nonneg_left hcmp (by positivity :
          0 ≤ ((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ) *
            (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)))
        have hl : ((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ) *
            (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) *
            (1 / (((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ))) =
            ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ) := by field_simp
        have hr_eq : ((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ) *
            (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ)) *
            (((k - 1 : ℕ) : ℚ) / (((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ i : ℕ) : ℚ))) =
            ((k - 1 : ℕ) : ℚ) * (((2 ^ (i + 1) - 3 : ℕ) : ℚ) * ((2 ^ (i + 1) - 2 : ℕ) : ℚ)) := by
          field_simp
        linarith
      have hki_eq : ((k ^ i : ℕ) : ℚ) = (k : ℚ) * ((k ^ (i + 1 - 2) : ℕ) : ℚ) := by
        have : k ^ i = k * k ^ (i + 1 - 2) := by
          have : i = (i + 1 - 2) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        exact_mod_cast this
      rw [hki_eq] at hcross
      have hdiv := div_le_div_of_nonneg_right hcross hk_sub_pos.le
      rw [mul_div_cancel_left₀ _ hk_sub_pos.ne'] at hdiv
      linarith [show ((2 ^ r - 1 : ℕ) : ℚ) * ((k : ℚ) * ((k ^ (i + 1 - 2) : ℕ) : ℚ)) /
          ((k - 1 : ℕ) : ℚ) =
          (k : ℚ) / ((k - 1 : ℕ) : ℚ) * ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i + 1 - 2) : ℕ) : ℚ) by
        ring]
    exact ineq_one_contradiction (i := i + 1) (by omega) (by omega) hk hineq
  · push Not at hex
    have hxL : ∀ j : Fin k, (2 ^ r - 1) * k ^ i ≤ x j ∧ x j < (2 ^ r - 1) * k ^ (i + 1) := by
      intro j
      rcases hx j with hS | hL
      · exact absurd hS.2 (not_lt.mpr (hex j))
      · exact hL
    have hyL : (2 ^ r - 1) * k ^ i ≤ y ∧ y < (2 ^ r - 1) * k ^ (i + 1) := by
      rcases hy with hS | hL
      · exfalso
        have h1 : (1 : ℚ) / (y : ℚ) ≤ 1 / ((2 ^ r - 1 : ℕ) * ((k ^ (i - 1) : ℕ) : ℚ)) := by
          have hsum_le : ∑ j : Fin k, (1 : ℚ) / (x j : ℚ) ≤
              ∑ _j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k ^ i : ℕ) : ℚ) :=
            Finset.sum_le_sum fun j _ ↦
              one_div_le_one_div_of_le (Nat.cast_pos.mpr (by positivity))
                (Nat.cast_le.mpr (hxL j).1)
          have hconst : ∑ _j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k ^ i : ℕ) : ℚ) =
              1 / ((2 ^ r - 1 : ℕ) * ((k ^ (i - 1) : ℕ) : ℚ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_pow]
            have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hk_pow : (k : ℚ) ^ i = (k : ℚ) * (k : ℚ) ^ (i - 1) := by
              have hnat : k ^ i = k * k ^ (i - 1) := by
                obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hne
                rw [hi', Nat.succ_sub_one, pow_succ']
              exact_mod_cast hnat
            rw [hk_pow]
            have h2r : ((2 ^ r - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
          linarith [hsol.sum_eq]
        have hy_ge : (2 ^ r - 1) * k ^ (i - 1) ≤ y := by
          have hcast : ((2 ^ r - 1 : ℕ) : ℚ) * ((k ^ (i - 1) : ℕ) : ℚ) =
              (((2 ^ r - 1) * k ^ (i - 1) : ℕ) : ℚ) := by push_cast; rfl
          rw [hcast] at h1
          have hq := (one_div_le_one_div (Nat.cast_pos.mpr hsol.pos_right)
            (Nat.cast_pos.mpr (by positivity : 0 < (2 ^ r - 1) * k ^ (i - 1)))).mp h1
          exact_mod_cast hq
        have hlt_left : 2 ^ (i + 1) - 1 ≤ (2 ^ r - 1) * k ^ (i - 1) := by
          have hle_r : 2 ^ (i + 1) - 1 ≤ 2 ^ r - 1 := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show i + 1 ≤ r by omega); omega
          exact le_trans hle_r (Nat.le_mul_of_pos_right _ (by positivity))
        omega
      · exact hL
    have hterm_lt : ∀ j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k ^ (i + 1) : ℕ) : ℚ) <
        1 / (x j : ℚ) := fun j ↦
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left j)) (Nat.cast_lt.mpr (hxL j).2)
    have hsum_gt : ∑ j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k ^ (i + 1) : ℕ) : ℚ) <
        ∑ j : Fin k, (1 : ℚ) / (x j : ℚ) :=
      Finset.sum_lt_sum (fun j _ ↦ (hterm_lt j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm_lt _⟩
    have hconst : ∑ _j : Fin k, (1 : ℚ) / (((2 ^ r - 1) * k ^ (i + 1) : ℕ) : ℚ) =
        1 / (((2 ^ r - 1) * k ^ i : ℕ) : ℚ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_pow, pow_succ']
      have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2r : ((2 ^ r - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hgt_y : (1 : ℚ) / (((2 ^ r - 1) * k ^ i : ℕ) : ℚ) < 1 / (y : ℚ) := by
      rw [← hconst]; exact hsum_gt.trans_eq hsol.sum_eq
    have hy_lt : y < (2 ^ r - 1) * k ^ i := by
      have hq := (one_div_lt_one_div (by positivity : (0 : ℚ) < (((2 ^ r - 1) * k ^ i : ℕ) : ℚ))
        (Nat.cast_pos.mpr hsol.pos_right)).mp hgt_y
      exact_mod_cast hq
    omega

/-- The `r`-coloring `recipRadoColoring r k hr` has no monochromatic solution to
`∑ j : Fin k, 1 / x j = 1 / y` when `3 ≤ k`. -/
theorem not_hasMonoUnitFractionSol_recipRadoColoring {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    ¬ Nat.HasMonoUnitFractionSol r k ((2 ^ r - 1) * k ^ r - 1) (recipRadoColoring r k hr) := by
  refine Nat.not_hasMonoUnitFractionSol_of_color_classes
    (fun col ↦ generalColorClass r k col.1) ?_ ?_
  · intro z
    have hz := Finset.mem_Icc.mp z.2
    have h2r : 1 ≤ 2 ^ r - 1 := by
      have : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr
      omega
    have hkr : 1 ≤ k ^ r := Nat.one_le_pow r k (by omega)
    have hpow_ge : 1 ≤ (2 ^ r - 1) * k ^ r := Nat.mul_pos h2r hkr
    have hz_lt : z.1 < (2 ^ r - 1) * k ^ r :=
      Nat.lt_of_le_of_lt hz.2 (Nat.sub_lt hpow_ge Nat.one_pos)
    rw [coe_recipRadoColoring]
    exact generalColorIndexAux_mem_class hr hz.1 hz_lt
  · intro col x y hx hy hsol
    rcases Nat.eq_zero_or_pos col.1 with h0 | hpos
    · rw [h0] at hx hy
      exact not_sol_generalColorClass_zero hr hk hx hy hsol
    · exact not_sol_generalColorClass_pos hk (by omega : col.1 ≤ r - 1) hpos hx hy hsol

/-- General lower bound `(2^r - 1) * k^r ≤ f_r(k)` for all `1 ≤ r` and `3 ≤ k`. -/
theorem two_pow_sub_one_mul_pow_le_recipRado {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k) :
    (2 ^ r - 1) * k ^ r ≤ Nat.recipRado r k := by
  have h2r : 1 ≤ 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hr
    omega
  have hkr : 1 ≤ k ^ r := Nat.one_le_pow r k (by omega)
  have hpow_ge : 1 ≤ (2 ^ r - 1) * k ^ r := Nat.mul_pos h2r hkr
  suffices hlt : (2 ^ r - 1) * k ^ r - 1 < Nat.recipRado r k by omega
  have h1 : 1 ≤ k := by omega
  rw [Nat.lt_recipRado_iff h1, Nat.isRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨recipRadoColoring r k hr, not_hasMonoUnitFractionSol_recipRadoColoring hr hk⟩

/-- Combined $r$-color reciprocal Rado lower bounds: `4^r / 2 ≤ f_r(2)` for all `1 ≤ r`, and
`(2^r - 1) * k^r ≤ f_r(k)` for all `3 ≤ k` and `1 ≤ r`. -/
theorem recipRado_main_lower_bounds :
    (∀ r : ℕ, 1 ≤ r → 4 ^ r / 2 ≤ Nat.recipRado r 2) ∧
      (∀ k r : ℕ, 3 ≤ k → 1 ≤ r → (2 ^ r - 1) * k ^ r ≤ Nat.recipRado r k) :=
  ⟨fun _ hr ↦ four_pow_div_two_le_recipRado_two hr,
   fun _ _ hk hr ↦ two_pow_sub_one_mul_pow_le_recipRado hr hk⟩

end CaseKGeThree

end Papers.arxiv_2607_04373
