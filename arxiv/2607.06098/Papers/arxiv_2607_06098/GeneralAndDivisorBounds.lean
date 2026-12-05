module

/-
Source paper attribution (adapted work):
* Title: "Small sums of roots of unity"
* Author: Alexandros Kalogirou
* Source: arXiv:2607.06098 (v1), https://arxiv.org/abs/2607.06098v1
* Copyright © 2026 Alexandros Kalogirou.
* License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
* Disclaimer of warranties: Provided without warranties per Section 5 of CC BY 4.0.
* Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  derived from the source preprint above.
* Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement
  by the original author or licensor.
-/

public import Papers.arxiv_2607_06098.RootOfUnitySum

import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold

/-!
# General Logarithmic Exponent Bounds and Divisor-Conditional Improvements for $f(k, N)$

This module formalizes Sections 3 and 4 of Alexandros Kalogirou, *Small sums of roots of unity*
(`arXiv:2607.06098v1`), proved under standard Lean axioms:

- Sylvester's Frobenius coin decomposition $k = 2^a p + 3^b q$ for $k \ge 2^a 3^b$
  (`exists_two_pow_mul_add_three_pow_mul`), derived from
  `PaperLib.NumberTheory.Diophantine.FrobeniusThreshold`;
- The product-perturbation bound $f(2^a p + 3^b q, N) \ll N^{-\min(a, b)}$
  (`exists_minNonzeroRootSumNorm_two_pow_three_pow_le`) and the general bound
  $f(k, N) = O(N^{-\lfloor \log k / \log 6 \rfloor})$ for all $k \ge 1$
  (`exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six`,
  `minNonzeroRootSumNorm_isBigO_rpow_neg_floor_log_div_log_six`);
- Divisor-conditional improvements $f(5, N) = O(N^{-2})$ for $6 \mid N$,
  $f(7, N) = O(N^{-2})$ for $10 \mid N$, and $f(8, N), f(10, N) = O(N^{-4})$ for $2 \mid N$.

## Main declarations

- `exists_two_pow_mul_add_three_pow_mul`: every $k \ge 2^a 3^b$ decomposes as
  $k = 2^a p + 3^b q$ with $p, q \in \mathbb{N}$.
- `exists_minNonzeroRootSumNorm_two_pow_three_pow_le`: uniform upper bound
  $f(2^a p + 3^b q, N) \le C N^{-\min(a, b)}$ for $N \ge 1$.
- `floor_log_div_log_six_eq_natLog`: identifies
  $\lfloor \log k / \log 6 \rfloor = \mathrm{Nat.log}\,6\,k$ for $k \ge 1$.
- `exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six`,
  `minNonzeroRootSumNorm_isBigO_rpow_neg_floor_log_div_log_six`: explicit and asymptotic
  forms of $f(k, N) = O(N^{-\lfloor \log k / \log 6 \rfloor})$.
- `neBot_atTop_inf_principal_dvd`: non-triviality (`Filter.NeBot`) of the divisibility
  filter `Filter.atTop ⊓ Filter.principal {N : ℕ | d ∣ N}` for $d \ge 1$.
- `exists_minNonzeroRootSumNorm_five_le_of_six_dvd`,
  `minNonzeroRootSumNorm_five_isBigO_of_six_dvd`: $f(5, N) = O(N^{-2})$ when $6 \mid N$.
- `exists_minNonzeroRootSumNorm_seven_le_of_ten_dvd`,
  `minNonzeroRootSumNorm_seven_isBigO_of_ten_dvd`: $f(7, N) = O(N^{-2})$ when $10 \mid N$.
- `prod_one_sub_stdExp_div_eq`,
  `exists_minNonzeroRootSumNorm_eight_le_of_two_dvd`,
  `exists_minNonzeroRootSumNorm_ten_le_of_two_dvd`,
  `minNonzeroRootSumNorm_ten_isBigO_of_two_dvd`: $8$-term product expansion and
  $O(N^{-4})$ bounds for $8$ and $10$ roots of unity when $2 \mid N$.

## Source correspondence

- Theorem 2 (Eq. (4), `main.tex`, lines 77–82) and
  Section 3 (`main.tex`, lines 281–297):
  `exists_two_pow_mul_add_three_pow_mul`,
  `exists_minNonzeroRootSumNorm_two_pow_three_pow_le`,
  `floor_log_div_log_six_eq_natLog`,
  `exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six`,
  `minNonzeroRootSumNorm_isBigO_rpow_neg_floor_log_div_log_six`.
- Section 4, Proposition 3 (`main.tex`, lines 300–307):
  `exists_minNonzeroRootSumNorm_five_le_of_six_dvd`,
  `minNonzeroRootSumNorm_five_isBigO_of_six_dvd`.
- Section 4, Proposition 4 (`main.tex`, lines 308–317):
  `exists_minNonzeroRootSumNorm_seven_le_of_ten_dvd`,
  `minNonzeroRootSumNorm_seven_isBigO_of_ten_dvd`.
- Section 4, Proposition 5 (`main.tex`, lines 319–328):
  `prod_one_sub_stdExp_div_eq`,
  `exists_minNonzeroRootSumNorm_eight_le_of_two_dvd`,
  `exists_minNonzeroRootSumNorm_ten_le_of_two_dvd`,
  `minNonzeroRootSumNorm_ten_isBigO_of_two_dvd`.
-/

public section

open Asymptotics

namespace Papers.arxiv_2607_06098

/-! ### Reusable Closure API for Sums of $k$ Complex $N$-th Roots of Unity -/

private def IsRootSum (N k : ℕ) (S : ℂ) : Prop :=
  ∃ ζ : Fin k → ℂ, (∀ i, ζ i ^ N = 1) ∧ S = ∑ i, ζ i

private lemma isRootSum_single {N : ℕ} {z : ℂ} (hz : z ^ N = 1) : IsRootSum N 1 z :=
  ⟨fun _ ↦ z, fun _ ↦ hz, by simp⟩

private lemma isRootSum_one {N : ℕ} : IsRootSum N 1 1 :=
  isRootSum_single (one_pow N)

private lemma isRootSum_natCast {N : ℕ} (p : ℕ) : IsRootSum N p (p : ℂ) :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pow N, by simp⟩

private lemma IsRootSum.add {N k₁ k₂ : ℕ} {S₁ S₂ : ℂ}
    (h₁ : IsRootSum N k₁ S₁) (h₂ : IsRootSum N k₂ S₂) :
    IsRootSum N (k₁ + k₂) (S₁ + S₂) := by
  obtain ⟨ζ₁, hζ₁, rfl⟩ := h₁
  obtain ⟨ζ₂, hζ₂, rfl⟩ := h₂
  refine ⟨Fin.append ζ₁ ζ₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using hζ₁ j
    · simpa using hζ₂ j
  · rw [Fin.sum_univ_add]
    simp

private lemma IsRootSum.mul_single {N k : ℕ} {S z : ℂ}
    (hS : IsRootSum N k S) (hz : z ^ N = 1) :
    IsRootSum N k (S * z) := by
  obtain ⟨ζ, hζ, rfl⟩ := hS
  refine ⟨fun i ↦ ζ i * z, fun i ↦ by rw [mul_pow, hζ i, hz, one_mul], ?_⟩
  rw [Finset.sum_mul]

private lemma IsRootSum.mul {N k₁ k₂ : ℕ} {S₁ S₂ : ℂ}
    (h₁ : IsRootSum N k₁ S₁) (h₂ : IsRootSum N k₂ S₂) :
    IsRootSum N (k₁ * k₂) (S₁ * S₂) := by
  obtain ⟨ζ₁, hζ₁, rfl⟩ := h₁
  obtain ⟨ζ₂, hζ₂, rfl⟩ := h₂
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨fun i ↦ ζ₁ (e.symm i).1 * ζ₂ (e.symm i).2, fun i ↦ ?_, ?_⟩
  · rw [mul_pow, hζ₁ _, hζ₂ _, one_mul]
  · have hcomp := e.symm.sum_comp (fun p : Fin k₁ × Fin k₂ ↦ ζ₁ p.1 * ζ₂ p.2)
    dsimp only
    rw [hcomp, Fintype.sum_prod_type, ← Finset.sum_mul_sum]

private lemma IsRootSum.pow {N k : ℕ} {S : ℂ} (hS : IsRootSum N k S) :
    ∀ a : ℕ, IsRootSum N (k ^ a) (S ^ a)
  | 0 => by simpa using isRootSum_one
  | a + 1 => by
      rw [pow_succ, pow_succ]
      exact (hS.pow a).mul hS

private lemma IsRootSum.minNonzeroRootSumNorm_le {N k : ℕ} {S : ℂ}
    (hS : IsRootSum N k S) (hne : S ≠ 0) :
    minNonzeroRootSumNorm k N ≤ ‖S‖ := by
  obtain ⟨ζ, hζ, rfl⟩ := hS
  exact minNonzeroRootSumNorm_le_of_sum_ne_zero hζ hne

/-! ### Section 3: Frobenius Coin Decomposition and Product-Perturbation Bound -/

/-- For any $a, b, k \in \mathbb{N}$ with $2^a 3^b \le k$, there exist $p, q \in \mathbb{N}$ such
that $k = 2^a p + 3^b q$. -/
theorem exists_two_pow_mul_add_three_pow_mul {a b k : ℕ}
    (hk : 2 ^ a * 3 ^ b ≤ k) :
    ∃ p q : ℕ, k = 2 ^ a * p + 3 ^ b * q := by
  have h2_pos : 0 < 2 ^ a := by positivity
  have h3_pos : 0 < 3 ^ b := by positivity
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := (by decide : Nat.Coprime 2 3).pow a b
  have hgcd : ({2 ^ a, 3 ^ b} : Finset ℕ).gcd id = 1 := by
    simpa [Finset.gcd_insert, Finset.gcd_singleton, gcd_eq_nat_gcd] using hcop.gcd_eq_one
  have hcond : Nat.frobeniusConductor ({2 ^ a, 3 ^ b} : Finset ℕ) ≤ k := by
    rw [Nat.frobeniusConductor_pair h2_pos h3_pos hcop]
    exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans hk
  obtain ⟨c, hc⟩ := Nat.exists_sum_mul_of_ge_frobeniusConductor_of_gcd_eq_one hgcd hcond
  by_cases heq : 2 ^ a = 3 ^ b
  · have hpair : ({2 ^ a, 3 ^ b} : Finset ℕ) = {2 ^ a} := by rw [heq, Finset.pair_eq_singleton]
    rw [hpair, Finset.sum_singleton] at hc
    exact ⟨c (2 ^ a), 0, by linarith⟩
  · rw [Finset.sum_pair heq] at hc
    exact ⟨c (2 ^ a), c (3 ^ b), by linarith⟩

private lemma exists_root_near_neg_one {N : ℕ} (hN : 4 ≤ N) :
    ∃ ζ : ℂ, ζ ^ N = 1 ∧ 1 + ζ ≠ 0 ∧ ‖1 + ζ‖ ≤ 2 * Real.pi / (N : ℝ) := by
  let m : ℕ := N / 2 + 1
  let ζ : ℂ := CircleMethod.stdExp (((m : ℤ) : ℝ) / (N : ℝ))
  have hN_pos : (0 : ℝ) < N := by positivity
  have h2m_bounds : N + 1 ≤ 2 * m ∧ 2 * m ≤ N + 2 := by
    have hdiv := Nat.div_add_mod N 2
    have hmod : N % 2 < 2 := Nat.mod_lt N zero_lt_two
    dsimp [m]
    omega
  have hdiff_bounds :
      1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (N : ℝ) - 1 / 2 ∧
        (m : ℝ) / (N : ℝ) - 1 / 2 ≤ 1 / (N : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast h2m_bounds.1
    have h2 : 2 * (m : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast h2m_bounds.2
    constructor
    · rw [div_sub_div _ _ hN_pos.ne' two_ne_zero, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_sub_div _ _ hN_pos.ne' two_ne_zero, div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
  have hhalf_eq : CircleMethod.stdExp (1 / 2) = -1 := by
    rw [stdExp_eq_cosUnit_add_sinUnit_mul_I, cosUnit_one_div_two,
      sinUnit_one_div_two]
    simp
  have hsum_eq : 1 + ζ = CircleMethod.stdExp ((m : ℝ) / (N : ℝ)) - CircleMethod.stdExp (1 / 2) := by
    dsimp [ζ]
    rw [Int.cast_natCast, hhalf_eq]
    ring
  refine ⟨ζ, stdExp_div_natCast_pow (m : ℤ) (by omega), ?_, ?_⟩
  · intro h0
    rw [hsum_eq, sub_eq_zero] at h0
    have h1 : CircleMethod.stdExp ((m : ℝ) / (N : ℝ) - 1 / 2) = 1 := by
      rw [CircleMethod.stdExp_sub, h0, div_self (CircleMethod.stdExp_ne_zero _)]
    obtain ⟨z, hz⟩ := (stdExp_eq_one_iff_exists_int _).mp h1
    have hgt0 : (0 : ℝ) < z := by
      have hpos : 0 < 1 / (2 * (N : ℝ)) := by positivity
      linarith [hdiff_bounds.1]
    have hlt1 : (z : ℝ) < 1 := by
      have hlt : 1 / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : 1 < N))
      linarith [hdiff_bounds.2]
    have hz0 : 0 < z := by exact_mod_cast hgt0
    have hz1 : z < 1 := by exact_mod_cast hlt1
    omega
  · rw [hsum_eq]
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le ((m : ℝ) / (N : ℝ)) (1 / 2)
    have hnonneg : 0 ≤ (m : ℝ) / (N : ℝ) - 1 / 2 :=
      le_trans (by positivity) hdiff_bounds.1
    rw [abs_of_nonneg hnonneg] at hlip
    calc ‖CircleMethod.stdExp ((m : ℝ) / (N : ℝ)) - CircleMethod.stdExp (1 / 2)‖
        ≤ 2 * Real.pi * ((m : ℝ) / (N : ℝ) - 1 / 2) := hlip
      _ ≤ 2 * Real.pi * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_bounds.2 (by positivity)
      _ = 2 * Real.pi / (N : ℝ) := by ring

private lemma exists_root_near_cube_root {N : ℕ} (hN : 4 ≤ N) :
    ∃ ω : ℂ, ω ^ N = 1 ∧ 1 + ω + ω ^ 2 ≠ 0 ∧ ‖1 + ω + ω ^ 2‖ ≤ 6 * Real.pi / (N : ℝ) := by
  let r : ℕ := N / 3 + 1
  let ω : ℂ := CircleMethod.stdExp (((r : ℤ) : ℝ) / (N : ℝ))
  have hN_pos : (0 : ℝ) < N := by positivity
  have h3r_bounds : N + 1 ≤ 3 * r ∧ 3 * r ≤ N + 3 := by
    have hdiv := Nat.div_add_mod N 3
    have hmod : N % 3 < 3 := Nat.mod_lt N (by norm_num)
    dsimp [r]
    omega
  have hdiff_bounds :
      1 / (3 * (N : ℝ)) ≤ (r : ℝ) / (N : ℝ) - 1 / 3 ∧
        (r : ℝ) / (N : ℝ) - 1 / 3 ≤ 1 / (N : ℝ) := by
    have h1 : (N : ℝ) + 1 ≤ 3 * (r : ℝ) := by exact_mod_cast h3r_bounds.1
    have h2 : 3 * (r : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast h3r_bounds.2
    constructor
    · rw [div_sub_div _ _ hN_pos.ne' (by norm_num),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_sub_div _ _ hN_pos.ne' (by norm_num), div_le_div_iff₀ (by positivity) hN_pos]
      nlinarith
  refine ⟨ω, stdExp_div_natCast_pow (r : ℤ) (by omega), ?_, ?_⟩
  · intro h0
    have hpow3 : ω ^ 3 = 1 := by
      have hcub : 1 - ω ^ 3 = (1 - ω) * (1 + ω + ω ^ 2) := by ring
      rw [h0, mul_zero] at hcub
      exact (sub_eq_zero.mp hcub).symm
    have hexp3 : CircleMethod.stdExp ((3 * (r : ℝ)) / (N : ℝ)) = 1 := by
      have hω3 : CircleMethod.stdExp ((3 : ℕ) * (((r : ℤ) : ℝ) / (N : ℝ))) = ω ^ 3 :=
        CircleMethod.stdExp_nat_mul 3 _
      rw [hpow3, Int.cast_natCast, Nat.cast_ofNat, mul_div_assoc'] at hω3
      exact hω3
    obtain ⟨z, hz⟩ := (stdExp_eq_one_iff_exists_int _).mp hexp3
    have hgt1 : (1 : ℝ) < (3 * (r : ℝ)) / (N : ℝ) := by
      rw [one_lt_div hN_pos]
      have h1 : (N : ℝ) + 1 ≤ 3 * (r : ℝ) := by exact_mod_cast h3r_bounds.1
      linarith
    have hlt2 : (3 * (r : ℝ)) / (N : ℝ) < 2 := by
      rw [div_lt_iff₀ hN_pos]
      have h2 : 3 * (r : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast h3r_bounds.2
      have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [hz] at hgt1 hlt2
    have hz1 : 1 < z := by exact_mod_cast hgt1
    have hz2 : z < 2 := by exact_mod_cast hlt2
    omega
  · let ω₀ : ℂ := CircleMethod.stdExp (1 / 3)
    have hω₀_sum : 1 + ω₀ + ω₀ ^ 2 = 0 := by
      have hsq : ω₀ ^ 2 = CircleMethod.stdExp (-(1 / 3)) := by
        dsimp [ω₀]
        rw [← CircleMethod.stdExp_nat_mul, Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 3) = -(1 / 3) + (1 : ℤ) by push_cast; ring,
          CircleMethod.stdExp_add_intCast]
      rw [hsq, add_assoc, stdExp_add_stdExp_neg, cosUnit_one_div_three]
      push_cast
      ring
    have hdecomp : 1 + ω + ω ^ 2 = (ω - ω₀) + (ω ^ 2 - ω₀ ^ 2) := by
      linear_combination hω₀_sum
    have hnonneg : 0 ≤ (r : ℝ) / (N : ℝ) - 1 / 3 :=
      le_trans (by positivity) hdiff_bounds.1
    have h1 : ‖ω - ω₀‖ ≤ 2 * Real.pi / (N : ℝ) := by
      dsimp [ω, ω₀]
      rw [Int.cast_natCast]
      have hlip := CircleMethod.norm_stdExp_sub_stdExp_le ((r : ℝ) / (N : ℝ)) (1 / 3)
      rw [abs_of_nonneg hnonneg] at hlip
      calc ‖CircleMethod.stdExp ((r : ℝ) / (N : ℝ)) - CircleMethod.stdExp (1 / 3)‖
          ≤ 2 * Real.pi * ((r : ℝ) / (N : ℝ) - 1 / 3) := hlip
        _ ≤ 2 * Real.pi * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff_bounds.2 (by positivity)
        _ = 2 * Real.pi / (N : ℝ) := by ring
    have h2 : ‖ω ^ 2 - ω₀ ^ 2‖ ≤ 4 * Real.pi / (N : ℝ) := by
      have hω2 : ω ^ 2 = CircleMethod.stdExp (2 * ((r : ℝ) / (N : ℝ))) := by
        dsimp [ω]
        rw [Int.cast_natCast, ← CircleMethod.stdExp_nat_mul, Nat.cast_ofNat]
      have hω₀2 : ω₀ ^ 2 = CircleMethod.stdExp (2 * (1 / 3)) := by
        dsimp [ω₀]
        rw [← CircleMethod.stdExp_nat_mul, Nat.cast_ofNat]
      rw [hω2, hω₀2]
      have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (2 * ((r : ℝ) / (N : ℝ))) (2 * (1 / 3))
      rw [show 2 * ((r : ℝ) / (N : ℝ)) - 2 * (1 / 3 : ℝ) = 2 * ((r : ℝ) / (N : ℝ) - 1 / 3) by ring,
        abs_of_nonneg (by positivity)] at hlip
      calc ‖CircleMethod.stdExp (2 * ((r : ℝ) / (N : ℝ))) - CircleMethod.stdExp (2 * (1 / 3))‖
          ≤ 2 * Real.pi * (2 * ((r : ℝ) / (N : ℝ) - 1 / 3)) := hlip
        _ ≤ 2 * Real.pi * (2 * (1 / (N : ℝ))) := by gcongr; exact hdiff_bounds.2
        _ = 4 * Real.pi / (N : ℝ) := by ring
    rw [hdecomp]
    calc ‖(ω - ω₀) + (ω ^ 2 - ω₀ ^ 2)‖
        ≤ ‖ω - ω₀‖ + ‖ω ^ 2 - ω₀ ^ 2‖ := norm_add_le _ _
      _ ≤ 2 * Real.pi / (N : ℝ) + 4 * Real.pi / (N : ℝ) := add_le_add h1 h2
      _ = 6 * Real.pi / (N : ℝ) := by ring

/-- For any $a, b, p, q \in \mathbb{N}$ with $2^a p + 3^b q \ge 1$, there exists a constant
$C > 0$ such that $f(2^a p + 3^b q, N) \le C N^{-\min(a, b)}$ for every $N \ge 1$. -/
theorem exists_minNonzeroRootSumNorm_two_pow_three_pow_le
    (a b p q : ℕ) (hk : 1 ≤ 2 ^ a * p + 3 ^ b * q) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      minNonzeroRootSumNorm (2 ^ a * p + 3 ^ b * q) N ≤
        C * (N : ℝ) ^ (-(min a b : ℝ)) := by
  let K : ℕ := 2 ^ a * p + 3 ^ b * q
  let m_ab : ℕ := min a b
  let C_small : ℝ := (K : ℝ) * (3 : ℝ) ^ m_ab
  let C_large : ℝ := (p : ℝ) * (2 * Real.pi) ^ a + (q : ℝ) * (6 * Real.pi) ^ b
  let C : ℝ := max 1 (max C_small C_large)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hexp_eq : (-(min a b : ℝ)) = -(m_ab : ℝ) := by simp [m_ab]
  rw [hexp_eq]
  have hrpow_pos : 0 < (N : ℝ) ^ (-(m_ab : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  rcases lt_or_ge N 4 with hN4 | hN4
  · have htriv : minNonzeroRootSumNorm K N ≤ (K : ℝ) := minNonzeroRootSumNorm_le_natCast hk N
    have hN3 : (N : ℝ) ≤ 3 := by exact_mod_cast (by omega : N ≤ 3)
    have hpow_le : (N : ℝ) ^ m_ab ≤ (3 : ℝ) ^ m_ab :=
      pow_le_pow_left₀ hN_pos.le hN3 m_ab
    have hrpow_inv : (N : ℝ) ^ m_ab * (N : ℝ) ^ (-(m_ab : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (N : ℝ) m_ab, ← Real.rpow_add hN_pos, add_neg_cancel,
        Real.rpow_zero]
    have hC_ge : C_small ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc minNonzeroRootSumNorm K N
        ≤ (K : ℝ) * 1 := by linarith
      _ = (K : ℝ) * ((N : ℝ) ^ m_ab * (N : ℝ) ^ (-(m_ab : ℝ))) := by rw [hrpow_inv]
      _ = ((K : ℝ) * (N : ℝ) ^ m_ab) * (N : ℝ) ^ (-(m_ab : ℝ)) := by ring
      _ ≤ C_small * (N : ℝ) ^ (-(m_ab : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg K))
            hrpow_pos.le
      _ ≤ C * (N : ℝ) ^ (-(m_ab : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_ge hrpow_pos.le
  · obtain ⟨ζ, hζ_pow, hζ_ne, hζ_norm⟩ := exists_root_near_neg_one hN4
    obtain ⟨ω, hω_pow, hω_ne, hω_norm⟩ := exists_root_near_cube_root hN4
    let A : ℂ := (1 + ζ) ^ a * (p : ℂ)
    let B : ℂ := (1 + ω + ω ^ 2) ^ b * (q : ℂ)
    let ξ₂ : ℂ := CircleMethod.stdExp (((1 : ℤ) : ℝ) / (N : ℝ))
    have hξ₂_pow : ξ₂ ^ N = 1 := stdExp_div_natCast_pow 1 hN
    have hξ₂_ne_one : ξ₂ ≠ 1 := by
      intro h1
      obtain ⟨z, hz⟩ := (stdExp_eq_one_iff_exists_int _).mp h1
      have hgt0 : (0 : ℝ) < z := by rw [← hz]; positivity
      have hlt1 : (z : ℝ) < 1 := by
        rw [← hz, Int.cast_one]
        exact (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : 1 < N))
      have hz0 : 0 < z := by exact_mod_cast hgt0
      have hz1 : z < 1 := by exact_mod_cast hlt1
      omega
    have hexists_ξ : ∃ ξ : ℂ, ξ ^ N = 1 ∧ ‖ξ‖ = 1 ∧ A + B * ξ ≠ 0 := by
      by_cases h1 : A + B * 1 ≠ 0
      · exact ⟨1, one_pow N, norm_one, h1⟩
      · push Not at h1
        refine ⟨ξ₂, hξ₂_pow, CircleMethod.norm_stdExp _, fun h2 ↦ ?_⟩
        have hdiff : B * (1 - ξ₂) = 0 := by linear_combination h1 - h2
        have hB0 : B = 0 := (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hξ₂_ne_one.symm)
        have hA0 : A = 0 := by linear_combination h1 - hB0
        have hp0 : p = 0 := by
          have hpC : (p : ℂ) = 0 := (mul_eq_zero.mp hA0).resolve_left (pow_ne_zero a hζ_ne)
          exact Nat.cast_eq_zero.mp hpC
        have hq0 : q = 0 := by
          have hqC : (q : ℂ) = 0 := (mul_eq_zero.mp hB0).resolve_left (pow_ne_zero b hω_ne)
          exact Nat.cast_eq_zero.mp hqC
        subst hp0 hq0
        omega
    obtain ⟨ξ, hξ_pow, hξ_norm, hAB_ne⟩ := hexists_ξ
    have hA_rs : IsRootSum N (2 ^ a * p) A :=
      ((isRootSum_one.add (isRootSum_single hζ_pow)).pow a).mul (isRootSum_natCast p)
    have hω2_pow : (ω ^ 2) ^ N = 1 := by rw [pow_right_comm, hω_pow, one_pow]
    have hB_rs : IsRootSum N (3 ^ b * q) (B * ξ) :=
      ((((isRootSum_one.add (isRootSum_single hω_pow)).add (isRootSum_single hω2_pow)).pow b).mul
        (isRootSum_natCast q)).mul_single hξ_pow
    have hAB_rs : IsRootSum N K (A + B * ξ) := hA_rs.add hB_rs
    have hA_norm : ‖A‖ ≤ (p : ℝ) * (2 * Real.pi) ^ a * (N : ℝ) ^ (-(m_ab : ℝ)) := by
      have hpow_eq : ((N : ℝ) ^ a)⁻¹ = (N : ℝ) ^ (-(a : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) a, Real.rpow_neg hN_pos.le]
      have hrpow_le : (N : ℝ) ^ (-(a : ℝ)) ≤ (N : ℝ) ^ (-(m_ab : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1R
          (neg_le_neg (by exact_mod_cast Nat.min_le_left a b))
      calc ‖A‖ = ‖1 + ζ‖ ^ a * (p : ℝ) := by simp [A]
        _ ≤ (2 * Real.pi / (N : ℝ)) ^ a * (p : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hζ_norm a)
              (Nat.cast_nonneg p)
        _ = (p : ℝ) * (2 * Real.pi) ^ a * ((N : ℝ) ^ a)⁻¹ := by rw [div_pow]; ring
        _ = (p : ℝ) * (2 * Real.pi) ^ a * (N : ℝ) ^ (-(a : ℝ)) := by rw [hpow_eq]
        _ ≤ (p : ℝ) * (2 * Real.pi) ^ a * (N : ℝ) ^ (-(m_ab : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hB_norm : ‖B * ξ‖ ≤ (q : ℝ) * (6 * Real.pi) ^ b * (N : ℝ) ^ (-(m_ab : ℝ)) := by
      have hpow_eq : ((N : ℝ) ^ b)⁻¹ = (N : ℝ) ^ (-(b : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) b, Real.rpow_neg hN_pos.le]
      have hrpow_le : (N : ℝ) ^ (-(b : ℝ)) ≤ (N : ℝ) ^ (-(m_ab : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1R
          (neg_le_neg (by exact_mod_cast Nat.min_le_right a b))
      calc ‖B * ξ‖ = ‖1 + ω + ω ^ 2‖ ^ b * (q : ℝ) := by simp [B, hξ_norm]
        _ ≤ (6 * Real.pi / (N : ℝ)) ^ b * (q : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω_norm b)
              (Nat.cast_nonneg q)
        _ = (q : ℝ) * (6 * Real.pi) ^ b * ((N : ℝ) ^ b)⁻¹ := by rw [div_pow]; ring
        _ = (q : ℝ) * (6 * Real.pi) ^ b * (N : ℝ) ^ (-(b : ℝ)) := by rw [hpow_eq]
        _ ≤ (q : ℝ) * (6 * Real.pi) ^ b * (N : ℝ) ^ (-(m_ab : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    have hC_ge : C_large ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc minNonzeroRootSumNorm K N
        ≤ ‖A + B * ξ‖ := hAB_rs.minNonzeroRootSumNorm_le hAB_ne
      _ ≤ ‖A‖ + ‖B * ξ‖ := norm_add_le _ _
      _ ≤ (p : ℝ) * (2 * Real.pi) ^ a * (N : ℝ) ^ (-(m_ab : ℝ)) +
            (q : ℝ) * (6 * Real.pi) ^ b * (N : ℝ) ^ (-(m_ab : ℝ)) := add_le_add hA_norm hB_norm
      _ = C_large * (N : ℝ) ^ (-(m_ab : ℝ)) := by dsimp [C_large]; ring
      _ ≤ C * (N : ℝ) ^ (-(m_ab : ℝ)) := mul_le_mul_of_nonneg_right hC_ge hrpow_pos.le

/-! ### General Logarithmic Upper Bound on $f(k, N)$ -/

/-- For every $k \ge 1$, the real floor $\lfloor \log k / \log 6 \rfloor$ agrees with the natural
base-$6$ logarithm $\mathrm{Nat.log}\,6\,k$. -/
theorem floor_log_div_log_six_eq_natLog {k : ℕ} (hk : 1 ≤ k) :
    ⌊Real.log (k : ℝ) / Real.log 6⌋ = (Nat.log 6 k : ℤ) := by
  let m : ℕ := Nat.log 6 k
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlow_nat : 6 ^ m ≤ k := Nat.pow_log_le_self 6 (by omega)
  have hhigh_nat : k < 6 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlow_log : (m : ℝ) * Real.log 6 ≤ Real.log (k : ℝ) := by
    have hle : Real.log ((6 : ℝ) ^ m) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hlow_nat)
    rwa [Real.log_pow] at hle
  have hhigh_log : Real.log (k : ℝ) < ((m : ℝ) + 1) * Real.log 6 := by
    have hlt : Real.log (k : ℝ) < Real.log ((6 : ℝ) ^ (m + 1)) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hhigh_nat)
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlt
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · rw [Int.cast_natCast, le_div_iff₀ hlog6_pos]
    exact hlow_log
  · rw [Int.cast_natCast, div_lt_iff₀ hlog6_pos]
    exact hhigh_log

/-- For every $k \ge 1$, there exists a constant $C > 0$ such that
$f(k, N) \le C N^{-\lfloor \log k / \log 6 \rfloor}$ for all $N \ge 1$. -/
theorem exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      minNonzeroRootSumNorm k N ≤
        C * (N : ℝ) ^ (-(⌊Real.log (k : ℝ) / Real.log 6⌋ : ℝ)) := by
  let a : ℕ := Nat.log 6 k
  have hpow_le : 2 ^ a * 3 ^ a ≤ k := by
    calc 2 ^ a * 3 ^ a = (2 * 3) ^ a := (Nat.mul_pow 2 3 a).symm
      _ = 6 ^ a := rfl
      _ ≤ k := Nat.pow_log_le_self 6 (by omega)
  obtain ⟨p, q, hk_eq⟩ := exists_two_pow_mul_add_three_pow_mul hpow_le
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_minNonzeroRootSumNorm_two_pow_three_pow_le a a p q (hk_eq ▸ hk)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hfloor : (⌊Real.log (k : ℝ) / Real.log 6⌋ : ℝ) = (a : ℝ) := by
    rw [floor_log_div_log_six_eq_natLog hk, Int.cast_natCast]
  rw [hfloor]
  have hbound := hC N hN
  rwa [← hk_eq, min_self] at hbound

/-- Asymptotic upper bound $f(k, N) = O(N^{-\lfloor \log k / \log 6 \rfloor})$ as
$N \to \infty$ for every $k \ge 1$. -/
theorem minNonzeroRootSumNorm_isBigO_rpow_neg_floor_log_div_log_six
    (k : ℕ) (hk : 1 ≤ k) :
    (fun N : ℕ ↦ minNonzeroRootSumNorm k N) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-(⌊Real.log (k : ℝ) / Real.log 6⌋ : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_minNonzeroRootSumNorm_le_rpow_neg_floor_log_div_log_six k hk
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
  have hf_nonneg : 0 ≤ minNonzeroRootSumNorm k N :=
    (minNonzeroRootSumNorm_pos hk hN).le
  have hg_nonneg : 0 ≤ (N : ℝ) ^ (-(⌊Real.log (k : ℝ) / Real.log 6⌋ : ℝ)) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg, abs_of_nonneg hg_nonneg]
  exact hC N hN

/-! ### Section 4: Improvements Conditional on Divisors of $N$ -/

/-- For every divisor $d \ge 1$, the filter of arbitrarily large multiples of $d$ is non-trivial
(`Filter.NeBot`). -/
theorem neBot_atTop_inf_principal_dvd {d : ℕ} (hd : 1 ≤ d) :
    (Filter.atTop ⊓ Filter.principal {N : ℕ | d ∣ N}).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hU
  refine ⟨d * (M + 1), hM (d * (M + 1)) ?_, dvd_mul_right d (M + 1)⟩
  calc M ≤ 1 * (M + 1) := by omega
    _ ≤ d * (M + 1) := Nat.mul_le_mul_right (M + 1) hd

private lemma isBigO_of_forall_dvd_le {k d : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hex : ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → d ∣ N →
      minNonzeroRootSumNorm k N ≤ C * (N : ℝ) ^ α) :
    (fun N : ℕ ↦ minNonzeroRootSumNorm k N) =O[Filter.atTop ⊓ Filter.principal {N : ℕ | d ∣ N}]
      (fun N : ℕ ↦ (N : ℝ) ^ α) := by
  obtain ⟨C, _, hC⟩ := hex
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : {N : ℕ | 1 ≤ N} ∩ {N : ℕ | d ∣ N} ∈
      Filter.atTop ⊓ Filter.principal {N : ℕ | d ∣ N} :=
    Filter.inter_mem_inf (Filter.mem_atTop 1) (Filter.mem_principal_self _)
  refine Filter.mem_of_superset hmem fun N ⟨hN, hdvd⟩ ↦ ?_
  change 1 ≤ N at hN
  change d ∣ N at hdvd
  change ‖minNonzeroRootSumNorm k N‖ ≤ C * ‖(N : ℝ) ^ α‖
  have hf_nonneg : 0 ≤ minNonzeroRootSumNorm k N := (minNonzeroRootSumNorm_pos hk hN).le
  have hg_nonneg : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos (by positivity) _).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf_nonneg, abs_of_nonneg hg_nonneg]
  exact hC N hN hdvd

private lemma minNonzeroRootSumNorm_add_two_le_of_two_mul_dvd {d N : ℕ}
    (hd : 2 ≤ d) (hN : 1 ≤ N) (hdvd : (2 * d) ∣ N) :
    minNonzeroRootSumNorm (d + 2) N ≤ 4 * Real.pi ^ 2 * (N : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · omega
    · omega
  let M : ℕ := 2 * d * m
  have hM4 : 4 ≤ M := by
    dsimp [M]
    nlinarith
  have hM_pos : (0 : ℝ) < M := by positivity
  have hneg1_pow : (-1 : ℂ) ^ M = 1 := by
    have heven : M = 2 * (d * m) := by dsimp [M]; ring
    rw [heven, pow_mul]
    norm_num
  let z : ℂ := CircleMethod.stdExp (((1 : ℤ) : ℝ) / (M : ℝ))
  have hz_pow : z ^ M = 1 := stdExp_div_natCast_pow 1 (by omega)
  have hnegz_pow : (-z) ^ M = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, hneg1_pow, hz_pow, one_mul]
  let ω : ℂ := CircleMethod.stdExp (((2 * (m : ℤ) : ℤ) : ℝ) / (M : ℝ))
  have hω_pow : ω ^ M = 1 := stdExp_div_natCast_pow (2 * (m : ℤ)) (by omega)
  have hω_eq : ω = CircleMethod.stdExp (1 / (d : ℝ)) := by
    dsimp [ω, M]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1
    push_cast
    field_simp [hm_ne, hd_ne]
  have hω_ne_one : ω ≠ 1 := by
    rw [hω_eq]
    intro h1
    obtain ⟨q, hq⟩ := (stdExp_eq_one_iff_exists_int _).mp h1
    have hgt0 : (0 : ℝ) < q := by rw [← hq]; positivity
    have hlt1 : (q : ℝ) < 1 := by
      rw [← hq]
      exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < d))
    have hq0 : 0 < q := by exact_mod_cast hgt0
    have hq1 : q < 1 := by exact_mod_cast hlt1
    omega
  have hω_geom : ∑ i : Fin (d - 1), ω ^ (i.val + 1) = -1 := by
    have hω_d : ω ^ d = 1 := by
      rw [hω_eq, ← CircleMethod.stdExp_nat_mul, mul_one_div_cancel (by positivity),
        CircleMethod.stdExp_one]
    have hgeom_full : ∑ j ∈ Finset.range d, ω ^ j = 0 := by
      have hmul := geom_sum_mul ω d
      rw [hω_d, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne_one)
    have hd_succ : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
    rw [hd_succ, Finset.sum_range_succ', pow_zero] at hgeom_full
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ (k + 1))]
    linear_combination hgeom_full
  have hhead_rs : IsRootSum M 3 (1 - 2 * z) := by
    have h3 : IsRootSum M (1 + 1 + 1) (1 + (-z) + (-z)) :=
      (isRootSum_one.add (isRootSum_single hnegz_pow)).add (isRootSum_single hnegz_pow)
    convert h3 using 2
    ring
  have htail_rs : IsRootSum M (d - 1) (z ^ 2) := by
    refine ⟨fun i : Fin (d - 1) ↦ -z ^ 2 * ω ^ (i.val + 1), fun i ↦ ?_, ?_⟩
    · dsimp only
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, hneg1_pow, pow_right_comm z, hz_pow,
        pow_right_comm ω, hω_pow, one_pow, one_pow, mul_one, mul_one]
    · rw [← Finset.mul_sum, hω_geom]
      ring
  have htot_rs : IsRootSum M (d + 2) ((1 - z) ^ 2) := by
    have hsum := hhead_rs.add htail_rs
    have hlen : 3 + (d - 1) = d + 2 := by omega
    have hval : (1 - 2 * z) + z ^ 2 = (1 - z) ^ 2 := by ring
    rwa [hlen, hval] at hsum
  have hz_ne_one : z ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := (stdExp_eq_one_iff_exists_int _).mp h1
    have hgt0 : (0 : ℝ) < q := by rw [← hq]; positivity
    have hlt1 : (q : ℝ) < 1 := by
      rw [← hq, Int.cast_one]
      exact (div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : 1 < M))
    have hq0 : 0 < q := by exact_mod_cast hgt0
    have hq1 : q < 1 := by exact_mod_cast hlt1
    omega
  have hnorm_1z : ‖1 - z‖ ≤ 2 * Real.pi / (M : ℝ) := by
    rw [norm_sub_rev]
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (((1 : ℤ) : ℝ) / (M : ℝ)) 0
    rw [CircleMethod.stdExp_zero, sub_zero, Int.cast_one,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ))] at hlip
    calc ‖z - 1‖ ≤ 2 * Real.pi * (1 / (M : ℝ)) := by simpa [z] using hlip
      _ = 2 * Real.pi / (M : ℝ) := by ring
  have hrpow_neg2 : ((M : ℝ) ^ 2)⁻¹ = (M : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hM_pos.le]
  calc minNonzeroRootSumNorm (d + 2) M
      ≤ ‖(1 - z) ^ 2‖ :=
        htot_rs.minNonzeroRootSumNorm_le (pow_ne_zero 2 (sub_ne_zero.mpr hz_ne_one.symm))
    _ = ‖1 - z‖ ^ 2 := norm_pow _ 2
    _ ≤ (2 * Real.pi / (M : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_1z 2
    _ = 4 * Real.pi ^ 2 * ((M : ℝ) ^ 2)⁻¹ := by ring
    _ = 4 * Real.pi ^ 2 * (M : ℝ) ^ (-2 : ℝ) := by rw [hrpow_neg2]

/-- There exists a constant $C > 0$ such that $f(5, N) \le C N^{-2}$ whenever $N \ge 1$ and
$6 \mid N$. -/
theorem exists_minNonzeroRootSumNorm_five_le_of_six_dvd :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → 6 ∣ N →
      minNonzeroRootSumNorm 5 N ≤ C * (N : ℝ) ^ (-2 : ℝ) :=
  ⟨4 * Real.pi ^ 2, by positivity, fun N hN h6 ↦
    minNonzeroRootSumNorm_add_two_le_of_two_mul_dvd (d := 3) (by omega) hN h6⟩

/-- Divisor-conditional asymptotic bound $f(5, N) = O(N^{-2})$ along multiples of $6$. -/
theorem minNonzeroRootSumNorm_five_isBigO_of_six_dvd :
    (fun N : ℕ ↦ minNonzeroRootSumNorm 5 N) =O[Filter.atTop ⊓ Filter.principal {N : ℕ | 6 ∣ N}]
      (fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ)) :=
  isBigO_of_forall_dvd_le (by omega) exists_minNonzeroRootSumNorm_five_le_of_six_dvd

/-- There exists a constant $C > 0$ such that $f(7, N) \le C N^{-2}$ whenever $N \ge 1$ and
$10 \mid N$. -/
theorem exists_minNonzeroRootSumNorm_seven_le_of_ten_dvd :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → 10 ∣ N →
      minNonzeroRootSumNorm 7 N ≤ C * (N : ℝ) ^ (-2 : ℝ) :=
  ⟨4 * Real.pi ^ 2, by positivity, fun N hN h10 ↦
    minNonzeroRootSumNorm_add_two_le_of_two_mul_dvd (d := 5) (by omega) hN h10⟩

/-- Divisor-conditional asymptotic bound $f(7, N) = O(N^{-2})$ along multiples of $10$. -/
theorem minNonzeroRootSumNorm_seven_isBigO_of_ten_dvd :
    (fun N : ℕ ↦ minNonzeroRootSumNorm 7 N) =O[Filter.atTop ⊓ Filter.principal {N : ℕ | 10 ∣ N}]
      (fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ)) :=
  isBigO_of_forall_dvd_le (by omega) exists_minNonzeroRootSumNorm_seven_le_of_ten_dvd

/-- Exact $8$-term expansion of $\prod_{a \in \{-3, -2, -1, 1\}} (1 - e(a / N))$ as
$2 - e(1/N) - e(-2/N) - e(-3/N) + 2 e(-5/N) - e(-6/N)$. -/
theorem prod_one_sub_stdExp_div_eq (N : ℕ) :
    (1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ))) =
    2 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ)) -
      CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ)) -
      CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ)) +
      2 * CircleMethod.stdExp ((-5 : ℝ) / (N : ℝ)) -
      CircleMethod.stdExp ((-6 : ℝ) / (N : ℝ)) := by
  let z : ℂ := CircleMethod.stdExp ((1 : ℝ) / (N : ℝ))
  let u : ℂ := CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))
  have hzu : z * u = 1 := by
    dsimp [z, u]
    rw [← CircleMethod.stdExp_add, show (1 : ℝ) / (N : ℝ) + (-1 : ℝ) / (N : ℝ) = 0 by ring,
      CircleMethod.stdExp_zero]
  have hu_pow : ∀ n : ℕ, CircleMethod.stdExp ((-(n : ℝ)) / (N : ℝ)) = u ^ n := fun n ↦ by
    dsimp [u]
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1
    ring
  have hu2 : CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ)) = u ^ 2 := by simpa using hu_pow 2
  have hu3 : CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ)) = u ^ 3 := by simpa using hu_pow 3
  have hu5 : CircleMethod.stdExp ((-5 : ℝ) / (N : ℝ)) = u ^ 5 := by simpa using hu_pow 5
  have hu6 : CircleMethod.stdExp ((-6 : ℝ) / (N : ℝ)) = u ^ 6 := by simpa using hu_pow 6
  rw [hu2, hu3, hu5, hu6]
  change (1 - u ^ 3) * (1 - u ^ 2) * (1 - u) * (1 - z) =
    2 - z - u ^ 2 - u ^ 3 + 2 * u ^ 5 - u ^ 6
  linear_combination (1 + u - u ^ 3 - u ^ 4 + u ^ 5) * hzu

private lemma eight_term_sum_spec {N : ℕ} (hN4 : 4 ≤ N) (h2 : 2 ∣ N) :
    ∃ S : ℂ, IsRootSum N 8 S ∧ S ≠ 0 ∧ ‖S‖ ≤ 96 * Real.pi ^ 4 * (N : ℝ) ^ (-4 : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hneg1_pow : (-1 : ℂ) ^ N = 1 := by
    obtain ⟨m, rfl⟩ := h2
    rw [pow_mul]
    norm_num
  have hneg_pow : ∀ a : ℤ, (-CircleMethod.stdExp ((a : ℝ) / (N : ℝ))) ^ N = 1 := fun a ↦ by
    rw [neg_eq_neg_one_mul, mul_pow, hneg1_pow,
      stdExp_div_natCast_pow a (by omega), one_mul]
  let S : ℂ :=
    (1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))) *
      (1 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ)))
  have hS_rs : IsRootSum N 8 S := by
    let e1 := CircleMethod.stdExp (((1 : ℤ) : ℝ) / (N : ℝ))
    let em2 := CircleMethod.stdExp (((-2 : ℤ) : ℝ) / (N : ℝ))
    let em3 := CircleMethod.stdExp (((-3 : ℤ) : ℝ) / (N : ℝ))
    let em5 := CircleMethod.stdExp (((-5 : ℤ) : ℝ) / (N : ℝ))
    let em6 := CircleMethod.stdExp (((-6 : ℤ) : ℝ) / (N : ℝ))
    have h8 : IsRootSum N (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
        (1 + 1 + (-e1) + (-em2) + (-em3) + em5 + em5 + (-em6)) :=
      (((((((isRootSum_one.add isRootSum_one).add (isRootSum_single (hneg_pow 1))).add
        (isRootSum_single (hneg_pow (-2)))).add (isRootSum_single (hneg_pow (-3)))).add
        (isRootSum_single (stdExp_div_natCast_pow (-5) (by omega)))).add
        (isRootSum_single (stdExp_div_natCast_pow (-5) (by omega)))).add
        (isRootSum_single (hneg_pow (-6))))
    convert h8 using 2
    rw [show S = _ from prod_one_sub_stdExp_div_eq N]
    dsimp [e1, em2, em3, em5, em6]
    push_cast
    ring
  have hfactor_ne : ∀ a : ℤ, a ≠ 0 → |a| < (N : ℤ) →
      1 - CircleMethod.stdExp ((a : ℝ) / (N : ℝ)) ≠ 0 := by
    intro a ha0 haN h0
    have hexp1 : CircleMethod.stdExp ((a : ℝ) / (N : ℝ)) = 1 := (sub_eq_zero.mp h0).symm
    obtain ⟨m, hm⟩ := (stdExp_eq_one_iff_exists_int _).mp hexp1
    have hmulR : (a : ℝ) = (m : ℝ) * (N : ℝ) := by
      rw [div_eq_iff hN_pos.ne'] at hm
      exact hm
    have hmulZ : a = m * (N : ℤ) := by exact_mod_cast hmulR
    rw [hmulZ, abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)] at haN
    have hm_nonneg : 0 ≤ |m| := abs_nonneg m
    have hm0 : |m| = 0 := by
      by_contra! hm1
      have hle : 1 * (N : ℤ) ≤ |m| * (N : ℤ) :=
        Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ |m|) (by omega)
      omega
    rw [abs_eq_zero.mp hm0, zero_mul] at hmulZ
    exact ha0 hmulZ
  have hS_ne : S ≠ 0 := by
    dsimp [S]
    have h1 : 1 - CircleMethod.stdExp (((-3 : ℤ) : ℝ) / (N : ℝ)) ≠ 0 :=
      hfactor_ne (-3) (by omega) (by norm_num; omega)
    have h2' : 1 - CircleMethod.stdExp (((-2 : ℤ) : ℝ) / (N : ℝ)) ≠ 0 :=
      hfactor_ne (-2) (by omega) (by norm_num; omega)
    have h3 : 1 - CircleMethod.stdExp (((-1 : ℤ) : ℝ) / (N : ℝ)) ≠ 0 :=
      hfactor_ne (-1) (by omega) (by norm_num; omega)
    have h4 : 1 - CircleMethod.stdExp (((1 : ℤ) : ℝ) / (N : ℝ)) ≠ 0 :=
      hfactor_ne 1 (by omega) (by norm_num; omega)
    push_cast at h1 h2' h3 h4
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2') h3) h4
  have hfactor_norm : ∀ c : ℝ, ‖1 - CircleMethod.stdExp (c / (N : ℝ))‖ ≤
      2 * Real.pi * |c| / (N : ℝ) := fun c ↦ by
    rw [norm_sub_rev]
    have hlip := CircleMethod.norm_stdExp_sub_stdExp_le (c / (N : ℝ)) 0
    rw [CircleMethod.stdExp_zero, sub_zero, abs_div, abs_of_pos hN_pos] at hlip
    calc ‖CircleMethod.stdExp (c / (N : ℝ)) - 1‖
        ≤ 2 * Real.pi * (|c| / (N : ℝ)) := hlip
      _ = 2 * Real.pi * |c| / (N : ℝ) := by ring
  have hS_norm : ‖S‖ ≤ 96 * Real.pi ^ 4 * (N : ℝ) ^ (-4 : ℝ) := by
    have b1 : ‖1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))‖ ≤ 6 * Real.pi / (N : ℝ) := by
      calc ‖1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))‖
          ≤ 2 * Real.pi * |-3| / (N : ℝ) := hfactor_norm (-3)
        _ = 6 * Real.pi / (N : ℝ) := by rw [show |(-3 : ℝ)| = 3 by norm_num]; ring
    have b2 : ‖1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))‖ ≤ 4 * Real.pi / (N : ℝ) := by
      calc ‖1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))‖
          ≤ 2 * Real.pi * |-2| / (N : ℝ) := hfactor_norm (-2)
        _ = 4 * Real.pi / (N : ℝ) := by rw [show |(-2 : ℝ)| = 2 by norm_num]; ring
    have b3 : ‖1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))‖ ≤ 2 * Real.pi / (N : ℝ) := by
      calc ‖1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))‖
          ≤ 2 * Real.pi * |-1| / (N : ℝ) := hfactor_norm (-1)
        _ = 2 * Real.pi / (N : ℝ) := by rw [show |(-1 : ℝ)| = 1 by norm_num]; ring
    have b4 : ‖1 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ))‖ ≤ 2 * Real.pi / (N : ℝ) := by
      calc ‖1 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ))‖
          ≤ 2 * Real.pi * |1| / (N : ℝ) := hfactor_norm 1
        _ = 2 * Real.pi / (N : ℝ) := by rw [show |(1 : ℝ)| = 1 by norm_num]; ring
    have hrpow_neg4 : ((N : ℝ) ^ 4)⁻¹ = (N : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 4, ← Real.rpow_neg hN_pos.le, Nat.cast_ofNat]
    dsimp [S]
    rw [norm_mul, norm_mul, norm_mul]
    have h12 :
        ‖1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))‖ *
          ‖1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))‖ ≤
          (6 * Real.pi / (N : ℝ)) * (4 * Real.pi / (N : ℝ)) :=
      mul_le_mul b1 b2 (norm_nonneg _) (by positivity)
    have h123 :
        ‖1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))‖ *
          ‖1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))‖ *
          ‖1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))‖ ≤
          (6 * Real.pi / (N : ℝ)) * (4 * Real.pi / (N : ℝ)) * (2 * Real.pi / (N : ℝ)) :=
      mul_le_mul h12 b3 (norm_nonneg _) (by positivity)
    have h1234 := mul_le_mul h123 b4 (norm_nonneg _) (by positivity)
    calc ‖1 - CircleMethod.stdExp ((-3 : ℝ) / (N : ℝ))‖ *
            ‖1 - CircleMethod.stdExp ((-2 : ℝ) / (N : ℝ))‖ *
            ‖1 - CircleMethod.stdExp ((-1 : ℝ) / (N : ℝ))‖ *
            ‖1 - CircleMethod.stdExp ((1 : ℝ) / (N : ℝ))‖
        ≤ (6 * Real.pi / (N : ℝ)) * (4 * Real.pi / (N : ℝ)) *
            (2 * Real.pi / (N : ℝ)) * (2 * Real.pi / (N : ℝ)) := h1234
      _ = 96 * Real.pi ^ 4 * ((N : ℝ) ^ 4)⁻¹ := by ring
      _ = 96 * Real.pi ^ 4 * (N : ℝ) ^ (-4 : ℝ) := by rw [hrpow_neg4]
  exact ⟨S, hS_rs, hS_ne, hS_norm⟩

/-- There exists a constant $C > 0$ such that $f(8, N) \le C N^{-4}$ whenever $N \ge 1$ and
$2 \mid N$. -/
theorem exists_minNonzeroRootSumNorm_eight_le_of_two_dvd :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → 2 ∣ N →
      minNonzeroRootSumNorm 8 N ≤ C * (N : ℝ) ^ (-4 : ℝ) := by
  let C : ℝ := max 128 (96 * Real.pi ^ 4)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun N hN h2 ↦ ?_⟩
  have hrpow_pos : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rcases lt_or_ge N 4 with hN4 | hN4
  · obtain ⟨m, rfl⟩ := h2
    have hm1 : m = 1 := by omega
    subst hm1
    have htriv : minNonzeroRootSumNorm 8 2 ≤ 8 :=
      by simpa using minNonzeroRootSumNorm_le_natCast (by omega : 1 ≤ 8) 2
    have h2rpow : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    calc minNonzeroRootSumNorm 8 (2 * 1)
        ≤ 8 := htriv
      _ = 128 * ((2 * 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by push_cast; rw [h2rpow]; norm_num
      _ ≤ C * ((2 * 1 : ℕ) : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le
  · obtain ⟨S, hS_rs, hS_ne, hS_norm⟩ := eight_term_sum_spec hN4 h2
    calc minNonzeroRootSumNorm 8 N
        ≤ ‖S‖ := hS_rs.minNonzeroRootSumNorm_le hS_ne
      _ ≤ 96 * Real.pi ^ 4 * (N : ℝ) ^ (-4 : ℝ) := hS_norm
      _ ≤ C * (N : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le

/-- There exists a constant $C > 0$ such that $f(10, N) \le C N^{-4}$ whenever $N \ge 1$ and
$2 \mid N$. -/
theorem exists_minNonzeroRootSumNorm_ten_le_of_two_dvd :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → 2 ∣ N →
      minNonzeroRootSumNorm 10 N ≤ C * (N : ℝ) ^ (-4 : ℝ) := by
  let C : ℝ := max 160 (96 * Real.pi ^ 4)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun N hN h2 ↦ ?_⟩
  have hrpow_pos : 0 < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rcases lt_or_ge N 4 with hN4 | hN4
  · obtain ⟨m, rfl⟩ := h2
    have hm1 : m = 1 := by omega
    subst hm1
    have htriv : minNonzeroRootSumNorm 10 2 ≤ 10 :=
      by simpa using minNonzeroRootSumNorm_le_natCast (by omega : 1 ≤ 10) 2
    have h2rpow : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    calc minNonzeroRootSumNorm 10 (2 * 1)
        ≤ 10 := htriv
      _ = 160 * ((2 * 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by push_cast; rw [h2rpow]; norm_num
      _ ≤ C * ((2 * 1 : ℕ) : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le
  · obtain ⟨S, hS_rs, hS_ne, hS_norm⟩ := eight_term_sum_spec hN4 h2
    have hneg1_pow : (-1 : ℂ) ^ N = 1 := by
      obtain ⟨m, rfl⟩ := h2
      rw [pow_mul]
      norm_num
    have hzero2 : IsRootSum N 2 0 := by
      have hpair := isRootSum_one.add (isRootSum_single hneg1_pow)
      simpa using hpair
    have hS10 : IsRootSum N 10 S := by
      simpa using hS_rs.add hzero2
    calc minNonzeroRootSumNorm 10 N
        ≤ ‖S‖ := hS10.minNonzeroRootSumNorm_le hS_ne
      _ ≤ 96 * Real.pi ^ 4 * (N : ℝ) ^ (-4 : ℝ) := hS_norm
      _ ≤ C * (N : ℝ) ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le

/-- Divisor-conditional asymptotic bound $f(10, N) = O(N^{-4})$ along even $N$. -/
theorem minNonzeroRootSumNorm_ten_isBigO_of_two_dvd :
    (fun N : ℕ ↦ minNonzeroRootSumNorm 10 N) =O[Filter.atTop ⊓ Filter.principal {N : ℕ | 2 ∣ N}]
      (fun N : ℕ ↦ (N : ℝ) ^ (-4 : ℝ)) :=
  isBigO_of_forall_dvd_le (by omega) exists_minNonzeroRootSumNorm_ten_le_of_two_dvd

end Papers.arxiv_2607_06098
