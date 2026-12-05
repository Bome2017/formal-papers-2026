module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11070.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2609_11070.ComparisonFamily
import Papers.arxiv_2609_11070.LogarithmicIdentity
import Papers.arxiv_2609_11070.MontgomeryVaughanInput
import Papers.arxiv_2609_11070.PrimeBlockSieve
import Papers.arxiv_2609_11070.SmallPrimes

/-!
# Proofs of the Main Exponential Sum Bounds and Simultaneous Exceptional Set

Proofs under standard Lean axioms of the main effective displacement-sensitive exponential sum
theorem, its minor-arc $R$-form corollary, and the simultaneous exceptional-set measure bounds for
Nicolas Robles, *Effective estimates for exponential sums with multiplicative coefficients*
(`arXiv:2609.11070`):

- **Main displacement bound** (`exists_main_displacement_bound`,
  `exists_main_displacement_bound_of_approx`): for $f \in \mathcal{F}_A$ ($A \ge 1$), real $N \ge
  3$, $L = \log N$, $Q_0 = N / L^3$, coprime $a \in \mathbb{Z}$ and $1 \le r \le Q_0$, and $|\beta|
  \le 1 / (r Q_0)$ with $B = \max(1, N |\beta|)$,
  $$|S_f(N, a/r + \beta)| \ll_A \frac{N}{\log N} + \frac{N}{\sqrt{\varphi(r) B}}.$$
- **Minor-arc $R$-form corollary** (`exists_main_R_bound`, `exists_main_R_bound_of_two_le`): under
  $\gcd(a_0, q) = 1$, $|\alpha - a_0 / q| \le q^{-2}$, and $3 \le R \le q \le N / R$ (and extended
  to $2 \le R$),
  $$|S_f(N, \alpha)| \ll_A \frac{N}{\log N} + \frac{N}{\sqrt{R}} \sqrt{\log\log(3 R)}.$$
- **Simultaneous exceptional set** (`exceptionalSet`, `isOpen_exceptionalSet`,
  `exists_simultaneous_exceptional_measure_le`, `exists_simultaneous_exceptional_set_log_pow_four`,
  `haarAddCircle_fixed_exceptional_le`): openness of $\mathcal{E}_A(N, \lambda) \subseteq
  \mathbb{R}/\mathbb{Z}$, the uniform measure bound $\mathrm{meas}\,\mathcal{E}_A(N, \lambda) \le
  K_A / (N \lambda^4)$ for $c_A / \log N \le \lambda \le 1$, the $(\log N)^4 / N$ specialization
  for $N \ge e^{c_A}$, and the fixed-$f$ Parseval bound $A^2 / (N \lambda^2)$.

## Main declarations

- `Papers.«arxiv-2609.11070».exists_main_displacement_bound`
- `Papers.«arxiv-2609.11070».exists_main_displacement_bound_of_approx`
- `Papers.«arxiv-2609.11070».exists_main_R_bound`
- `Papers.«arxiv-2609.11070».exists_main_R_bound_of_two_le`
- `Papers.«arxiv-2609.11070».exceptionalSet`, `Papers.«arxiv-2609.11070».isOpen_exceptionalSet`
- `Papers.«arxiv-2609.11070».exists_simultaneous_exceptional_measure_le`
- `Papers.«arxiv-2609.11070».exists_simultaneous_exceptional_set_log_pow_four`
- `Papers.«arxiv-2609.11070».haarAddCircle_fixed_exceptional_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{thm:main}`, `\label{eq:Q0}`, `\label{eq:main-approx}`, `\label{eq:main-bound}`,
  `\label{sec:proof}`, `\label{eq:dyadic-reduction}`, `\label{eq:main-block-sum}`,
  `\label{eq:geometric-sum}`, `\label{eq:short-sum}`:
  `exists_main_displacement_bound`, `exists_main_displacement_bound_of_approx`.
- `\label{cor:R}`, `\label{eq:R-approx}`, `\label{eq:R-bound}`, `\label{eq:transfer-goal}`:
  `exists_main_R_bound`, `exists_main_R_bound_of_two_le`.
- `\label{sec:exceptional}`, `\label{eq:exceptional-definition}`, `\label{cor:simultaneous}`,
  `\label{eq:exceptional-bound}`:
  `exceptionalSet`, `exceptionalSet_def`, `mem_exceptionalSet_iff`, `isOpen_exceptionalSet`,
  `measurableSet_exceptionalSet`, `exists_simultaneous_exceptional_measure_le`,
  `exists_simultaneous_exceptional_set_log_pow_four`, `haarAddCircle_fixed_exceptional_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open MeasureTheory
open scoped ENNReal Finset

/-! ### Algebraic and dyadic-partition helpers for the global proof -/

private lemma log_two_mul_cube_rpow_div_sqrt_cube_le {L : ℝ} (hL : 2 ≤ L) :
    Real.log (2 * L ^ 3) ^ ((3 : ℝ) / 2) / Real.sqrt (L ^ 3) ≤ 2500 / L := by
  have hL_pos : 0 < L := by linarith
  have h2L_pos : 0 < 2 * L := by positivity
  set u : ℝ := (2 * L) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos h2L_pos _
  have hu3 : u ^ (3 : ℕ) = 2 * L := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2L_pos.le]; norm_num
  have hlog_2L : Real.log (2 * L) ≤ 3 * u := by
    rw [← hu3, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_cube : Real.log (2 * L ^ 3) ≤ 9 * u := by
    have hpow : 2 * L ^ 3 ≤ (2 * L) ^ (3 : ℕ) := by
      rw [show (2 * L) ^ (3 : ℕ) = 8 * L ^ 3 by ring]
      linarith [pow_pos hL_pos 3]
    have h1 : Real.log (2 * L ^ 3) ≤ 3 * Real.log (2 * L) :=
      (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
    linarith
  have hrpow : Real.log (2 * L ^ 3) ^ ((3 : ℝ) / 2) ≤ 54 * Real.sqrt L := by
    have hL3_ge1 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith : 1 ≤ L)
    have hlu_nn : 0 ≤ Real.log (2 * L ^ 3) := Real.log_nonneg (by linarith)
    have h9 : (9 : ℝ) ^ ((3 : ℝ) / 2) = 27 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hu_rpow : u ^ ((3 : ℝ) / 2) = Real.sqrt 2 * Real.sqrt L := by
      dsimp [u]
      rw [← Real.rpow_mul h2L_pos.le, show (1 : ℝ) / 3 * (3 / 2) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le]
    have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
    calc Real.log (2 * L ^ 3) ^ ((3 : ℝ) / 2)
        ≤ (9 * u) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow hlu_nn hlog_cube (by positivity)
      _ = 27 * (Real.sqrt 2 * Real.sqrt L) := by
          rw [Real.mul_rpow (by positivity) hu_pos.le, h9, hu_rpow]
      _ ≤ 27 * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _))
            (by positivity)
      _ = 54 * Real.sqrt L := by ring
  have hsq_L3 : Real.sqrt (L ^ 3) = L * Real.sqrt L := by
    rw [show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  rw [hsq_L3]
  calc Real.log (2 * L ^ 3) ^ ((3 : ℝ) / 2) / (L * Real.sqrt L)
      ≤ (54 * Real.sqrt L) / (L * Real.sqrt L) :=
        div_le_div_of_nonneg_right hrpow (by positivity)
    _ = 54 / L := by field_simp [hL_pos.ne', hsqL_pos.ne']
    _ ≤ 2500 / L := div_le_div_of_nonneg_right (by norm_num) hL_pos.le

private lemma nat_add_three_le_twenty_four_pow (j : ℕ) :
    ((j : ℝ) + 3) ≤ 24 * (9 / 8 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases lt_or_ge j 6 with hj6 | hj6
    · have h1 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ (j + 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 9 / 8)
      have hjR : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
      push_cast; nlinarith
    · have hjR : (6 : ℝ) ≤ j := by exact_mod_cast hj6
      have hstep : ((j : ℝ) + 1 + 3) ≤ (9 / 8 : ℝ) * ((j : ℝ) + 3) := by linarith
      rw [pow_succ', Nat.cast_add, Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 9 / 8)]

private lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    Real.sqrt (a ^ m) = Real.sqrt a ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih, pow_succ]

private lemma sum_range_sqrt_add_three_div_two_pow_le (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ)) ≤ 20 := by
  have hterm : ∀ j : ℕ, Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ)) ≤ 5 * (3 / 4 : ℝ) ^ j :=
    fun j ↦ by
      have h1 := nat_add_three_le_twenty_four_pow j
      have h916 : (9 / 8 : ℝ) ^ j / (2 : ℝ) ^ j = ((3 / 4 : ℝ) ^ j) ^ 2 := by
        rw [← div_pow, show (9 / 8 : ℝ) / 2 = (3 / 4 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm,
          pow_mul]
      have hdiv : ((j : ℝ) + 3) / (2 ^ j : ℝ) ≤ (5 * (3 / 4 : ℝ) ^ j) ^ 2 := by
        calc ((j : ℝ) + 3) / (2 ^ j : ℝ)
            ≤ (24 * (9 / 8 : ℝ) ^ j) / (2 ^ j : ℝ) :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ = 24 * ((3 / 4 : ℝ) ^ j) ^ 2 := by rw [mul_div_assoc, h916]
          _ ≤ (5 * (3 / 4 : ℝ) ^ j) ^ 2 := by nlinarith [sq_nonneg ((3 / 4 : ℝ) ^ j)]
      exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hgeo := geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) M
  have hsum : ∑ j ∈ Finset.range M, (3 / 4 : ℝ) ^ j ≤ 4 := by
    have : 0 ≤ (3 / 4 : ℝ) ^ M := by positivity
    have hrhs : ((3 / 4 : ℝ) ^ M - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ M := by ring
    rw [hrhs] at hgeo
    linarith
  calc ∑ j ∈ Finset.range M, Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ))
      ≤ ∑ j ∈ Finset.range M, 5 * (3 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 5 * ∑ j ∈ Finset.range M, (3 / 4 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ 20 := by linarith

private lemma prime_tail_eq_sum_dyadicPrimeBlockSum (f : ℕ → ℂ) {N : ℝ} {k₀ : ℕ}
    (hY_lt_N : ((2 ^ k₀ : ℕ) : ℝ) < N) (α : ℝ) :
    let k_star : ℕ := Nat.log 2 (⌈N⌉₊ - 1)
    (∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime,
        f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) -
      (∑ p ∈ (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime,
        f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) =
      ∑ k ∈ Finset.Icc k₀ k_star, dyadicPrimeBlockSum f N α ((2 ^ k : ℕ) : ℝ) := by
  classical
  intro k_star
  have h1_lt_N : 1 < N := lt_of_le_of_lt
    (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k₀)) hY_lt_N
  have hN_pos : 0 < N := zero_lt_one.trans h1_lt_N
  have h2k₀_fl : 2 ^ k₀ ≤ ⌊N⌋₊ := Nat.le_floor hY_lt_N.le
  have hsub_P : (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime ⊆
      (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h2k₀_fl)
  rw [← Finset.sum_sdiff_eq_sub hsub_P]
  have hsdiff : (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime \
      (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime =
      (Finset.Ioc (2 ^ k₀) ⌊N⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨⟨hp1, hpN⟩, hpr⟩, hnot⟩ ↦ ⟨⟨?_, hpN⟩, hpr⟩,
      fun ⟨⟨hpgt, hpN⟩, hpr⟩ ↦ ⟨⟨⟨hpr.one_le, hpN⟩, hpr⟩, fun ⟨⟨_, hple⟩, _⟩ ↦ by omega⟩⟩
    by_contra! hle
    exact hnot ⟨⟨hp1, hle⟩, hpr⟩
  rw [hsdiff]
  let B : ℕ → Finset ℕ := fun k ↦ primeBlock ((2 ^ k : ℕ) : ℝ)
  have hdisj : (Finset.Icc k₀ k_star : Set ℕ).PairwiseDisjoint B := fun k₁ _ k₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    dsimp only [B] at hp₁ hp₂
    rw [primeBlock_natCast] at hp₁ hp₂
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hlt
      omega
  simp_rw [dyadicPrimeBlockSum_def]
  rw [← Finset.sum_biUnion hdisj]
  let g : ℕ → ℂ := fun p ↦
    f p * (Real.log (p : ℝ) : ℂ) * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α)
  have hsub_union : (Finset.Ioc (2 ^ k₀) ⌊N⌋₊).filter Nat.Prime ⊆
      (Finset.Icc k₀ k_star).biUnion B := fun p hp ↦ by
    obtain ⟨hp_Ioc, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpgt, hpfl⟩ := Finset.mem_Ioc.mp hp_Ioc
    have hp2 : 2 ≤ p := hpr.two_le
    obtain ⟨k, hk_def⟩ : ∃ k : ℕ, Nat.log 2 (p - 1) = k := ⟨_, rfl⟩
    have hk_lo : k₀ ≤ k := by
      rw [← hk_def]; exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ k₀ ≤ p - 1)
    have hp_le_N : (p : ℝ) ≤ N := (Nat.cast_le.mpr hpfl).trans (Nat.floor_le hN_pos.le)
    have hp1_lt_N : ((p - 1 : ℕ) : ℝ) < N := by
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]; linarith
    have hp1_ceil : p - 1 ≤ ⌈N⌉₊ - 1 := by
      have hlt : p - 1 < ⌈N⌉₊ := Nat.lt_ceil.mpr hp1_lt_N
      omega
    have hk_hi : k ≤ k_star := by
      rw [← hk_def]; exact Nat.log_mono_right hp1_ceil
    have hlo : 2 ^ k ≤ p - 1 := by
      rw [← hk_def]; exact Nat.pow_log_le_self 2 (by omega)
    have hhi : p - 1 < 2 ^ (k + 1) := by
      rw [← hk_def]; exact Nat.lt_pow_succ_log_self (by decide) (p - 1)
    rw [pow_succ'] at hhi
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
    dsimp only [B]; rw [primeBlock_natCast]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpr⟩
  have hzero : ∀ p ∈ (Finset.Icc k₀ k_star).biUnion B,
      p ∉ (Finset.Ioc (2 ^ k₀) ⌊N⌋₊).filter Nat.Prime → g p = 0 := fun p hp hnot ↦ by
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    dsimp only [B] at hpk; rw [primeBlock_natCast] at hpk
    obtain ⟨hpk_Ioc, hpr⟩ := Finset.mem_filter.mp hpk
    have hk_lo : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hpgt : 2 ^ k₀ < p := lt_of_le_of_lt
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk_lo)
      (Finset.mem_Ioc.mp hpk_Ioc).1
    have hgt_N : N < (p : ℝ) := by
      by_contra! hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpgt, Nat.le_floor hle⟩, hpr⟩)
    have hdiv_lt : N / (p : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hpr.pos)).mpr hgt_N
    dsimp [g]
    rw [multExpSum_of_lt_one hdiv_lt, mul_zero]
  rw [← Finset.sum_subset hsub_union hzero]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp [g]; ring

/-! ### Proof of the main displacement-sensitive exponential sum theorem -/

private lemma sum_dyadicPrimeBlockSum_long_le {A C_blk N β : ℝ} {f : ℕ → ℂ} {a : ℤ}
    {r k₀ k_star : ℕ} {S_A : Finset ℕ}
    (hCblk_pos : 0 < C_blk)
    (hCblk : ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C_blk * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
          Real.sqrt ((r : ℝ) * N * P / (r.totient : ℝ))))
    (hf : IsMontgomeryVaughanClass A f) (hN_pos : 0 < N) (hr1 : 1 ≤ r) (hcop : IsCoprime a (r : ℤ))
    (hY_ge16D2 : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ ((2 ^ k₀ : ℕ) : ℝ))
    (hPstar_lt_N : ((2 ^ k_star : ℕ) : ℝ) < N)
    (hk_star_log : (k_star : ℝ) + 1 ≤ 3 * Real.log N)
    (hSA_mem : ∀ k ∈ S_A, k ∈ Finset.Icc k₀ k_star ∧ ((2 ^ k : ℕ) : ℝ) ≤ N / (r : ℝ))
    (hSA_card : S_A.card ≤ k_star + 1) :
    ∑ k ∈ S_A, ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖ ≤
      3 * C_blk * Real.log N * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) +
        5 * C_blk * N := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hNphiB_nn : 0 ≤ N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) := by positivity
  have hptA : ∀ k ∈ S_A,
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖ ≤
        C_blk * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
          Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) * Real.sqrt ((2 ^ k : ℕ) : ℝ)) :=
    fun k hk ↦ by
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp (hSA_mem k hk).1
      have hPk_lt_N : ((2 ^ k : ℕ) : ℝ) < N :=
        (Nat.cast_le.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk_hi)).trans_lt hPstar_lt_N
      have hPk_16D2 : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) :=
        hY_ge16D2.trans (Nat.cast_le.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk_lo))
      refine (hCblk hf hPk_lt_N hr1 hcop hPk_16D2).trans_eq ?_
      congr 1; congr 1
      rw [show (r : ℝ) * N * ((2 ^ k : ℕ) : ℝ) / (r.totient : ℝ) =
        ((r : ℝ) * N / (r.totient : ℝ)) * ((2 ^ k : ℕ) : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
  have hcard_SA : (S_A.card : ℝ) ≤ 3 * Real.log N :=
    (by exact_mod_cast hSA_card : (S_A.card : ℝ) ≤ (k_star : ℝ) + 1).trans hk_star_log
  have hgeom_prod : Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) *
      (∑ k ∈ S_A, Real.sqrt ((2 ^ k : ℕ) : ℝ)) ≤ 5 * N := by
    have hsum5 : ∑ k ∈ S_A, Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ 5 * Real.sqrt (N / (r : ℝ)) := by
      rcases S_A.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty]; positivity
      · obtain ⟨K, hK⟩ : ∃ K : ℕ, S_A.max' hne = K := ⟨_, rfl⟩
        have h2K : ((2 ^ K : ℕ) : ℝ) ≤ N / (r : ℝ) :=
          (hSA_mem K (hK ▸ Finset.max'_mem S_A hne)).2
        have hsubK : S_A ⊆ Finset.range (K + 1) := fun k hk ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hK ▸ Finset.le_max' S_A k hk))
        have h75 : (7 / 5 : ℝ) < Real.sqrt 2 :=
          (Real.lt_sqrt (by positivity)).mpr (by norm_num)
        have hgeo := geom_sum_eq (ne_of_gt ((by norm_num : (1 : ℝ) < 7 / 5).trans h75)) (K + 1)
        have hd_pos : 0 < Real.sqrt 2 - 1 := by linarith
        have hsq2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
        have hnum_le : (Real.sqrt 2) ^ (K + 1) - 1 ≤ 2 * Real.sqrt (N / (r : ℝ)) := by
          calc (Real.sqrt 2) ^ (K + 1) - 1
              ≤ Real.sqrt 2 * (Real.sqrt 2) ^ K := by rw [pow_succ']; linarith
            _ = Real.sqrt 2 * Real.sqrt ((2 ^ K : ℕ) : ℝ) := by
                rw [Nat.cast_pow, Nat.cast_ofNat, real_sqrt_pow two_pos.le]
            _ ≤ 2 * Real.sqrt (N / (r : ℝ)) :=
                mul_le_mul hsq2_le (Real.sqrt_le_sqrt h2K) (Real.sqrt_nonneg _) two_pos.le
        calc ∑ k ∈ S_A, Real.sqrt ((2 ^ k : ℕ) : ℝ)
            ≤ ∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ ↦
                Real.sqrt_nonneg _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
                  rw [Nat.cast_pow, Nat.cast_ofNat, real_sqrt_pow two_pos.le])
          _ ≤ 5 * Real.sqrt (N / (r : ℝ)) := by
              rw [hgeo, div_le_iff₀ hd_pos]; nlinarith [Real.sqrt_nonneg (N / (r : ℝ))]
    have htot1 : (1 : ℝ) ≤ r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
    calc Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) *
          (∑ k ∈ S_A, Real.sqrt ((2 ^ k : ℕ) : ℝ))
        ≤ Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) * (5 * Real.sqrt (N / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum5 (Real.sqrt_nonneg _)
      _ = 5 * Real.sqrt (((r : ℝ) * N / (r.totient : ℝ)) * (N / (r : ℝ))) := by
          rw [← mul_assoc, mul_comm _ 5, mul_assoc, ← Real.sqrt_mul (by positivity)]
      _ = 5 * (N / Real.sqrt (r.totient : ℝ)) := by
          rw [show ((r : ℝ) * N / (r.totient : ℝ)) * (N / (r : ℝ)) =
            N ^ 2 / (r.totient : ℝ) by field_simp [hr_pos.ne'],
            Real.sqrt_div (sq_nonneg N), Real.sqrt_sq hN_pos.le]
      _ ≤ 5 * N := mul_le_mul_of_nonneg_left
          (div_le_self hN_pos.le (Real.one_le_sqrt.mpr htot1)) (by positivity)
  calc ∑ k ∈ S_A, ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖
      ≤ ∑ k ∈ S_A, C_blk * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
          Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) * Real.sqrt ((2 ^ k : ℕ) : ℝ)) :=
        Finset.sum_le_sum hptA
    _ = C_blk * ((S_A.card : ℝ) * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) +
          Real.sqrt ((r : ℝ) * N / (r.totient : ℝ)) *
            ∑ k ∈ S_A, Real.sqrt ((2 ^ k : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ C_blk * ((3 * Real.log N) *
          (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) + 5 * N) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hcard_SA hNphiB_nn) hgeom_prod) hCblk_pos.le
    _ = 3 * C_blk * Real.log N * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) +
          5 * C_blk * N := by ring

private lemma sum_dyadicPrimeBlockSum_short_le {A C_sblk N β : ℝ} {f : ℕ → ℂ} {a : ℤ}
    {r k₀ k_star : ℕ} {S_B : Finset ℕ}
    (hCsblk_pos : 0 < C_sblk)
    (hCsblk : ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P → ⌊N / P⌋₊ ≤ r →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C_sblk * N * Real.sqrt (Real.log (Real.log (3 * (⌊N / P⌋₊ : ℝ))) / (⌊N / P⌋₊ : ℝ)))
    (hf : IsMontgomeryVaughanClass A f) (hN_pos : 0 < N) (hr1 : 1 ≤ r) (hcop : IsCoprime a (r : ℤ))
    (hY_ge16D2 : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ ((2 ^ k₀ : ℕ) : ℝ))
    (hPstar_lt_N : ((2 ^ k_star : ℕ) : ℝ) < N)
    (hN_le_2Pstar : N ≤ 2 * ((2 ^ k_star : ℕ) : ℝ))
    (hSB_mem : ∀ k ∈ S_B, k ∈ Finset.Icc k₀ k_star ∧ ¬ ((2 ^ k : ℕ) : ℝ) ≤ N / (r : ℝ)) :
    ∑ k ∈ S_B, ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖ ≤
      20 * C_sblk * N := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hptB : ∀ k ∈ S_B,
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖ ≤
        C_sblk * N * Real.sqrt (((((k_star - k : ℕ) : ℝ) + 3) / (2 ^ (k_star - k) : ℝ))) :=
    fun k hk ↦ by
      obtain ⟨hk_Icc, hnot_le⟩ := hSB_mem k hk
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk_Icc
      have hPk_gt_Nr : N / (r : ℝ) < ((2 ^ k : ℕ) : ℝ) := not_le.mp hnot_le
      have hPk_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hPk_lt_N : ((2 ^ k : ℕ) : ℝ) < N :=
        (Nat.cast_le.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk_hi)).trans_lt hPstar_lt_N
      have hPk_16D2 : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ ((2 ^ k : ℕ) : ℝ) :=
        hY_ge16D2.trans (Nat.cast_le.mpr (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk_lo))
      obtain ⟨U, hU⟩ : ∃ U : ℕ, ⌊N / ((2 ^ k : ℕ) : ℝ)⌋₊ = U := ⟨_, rfl⟩
      have hUr : U ≤ r := by
        rw [← hU]
        have hlt : N / ((2 ^ k : ℕ) : ℝ) < (r : ℝ) :=
          (div_lt_iff₀ hPk_pos).mpr ((div_lt_iff₀' hr_pos).mp hPk_gt_Nr)
        exact ((Nat.floor_lt (by positivity)).mpr hlt).le
      have hs := hCsblk hf hPk_lt_N hr1 hcop hPk_16D2 (hU ▸ hUr)
      rw [hU] at hs
      obtain ⟨j, hj⟩ : ∃ j : ℕ, k_star - k = j := ⟨_, rfl⟩
      rw [hj]
      have hpow_split : (2 ^ k_star : ℕ) = (2 ^ k : ℕ) * (2 ^ j : ℕ) := by
        rw [← pow_add, show k + j = k_star by omega]
      have hU_ge : 2 ^ j ≤ U := by
        rw [← hU]
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hPk_pos, mul_comm]
        exact (by exact_mod_cast hpow_split.symm :
          ((2 ^ k : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) = ((2 ^ k_star : ℕ) : ℝ)).trans_le
          hPstar_lt_N.le
      have hU_le : (U : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
        rw [← hU]
        refine (Nat.floor_le (by positivity)).trans ?_
        rw [div_le_iff₀ hPk_pos]
        calc N ≤ 2 * ((2 ^ k_star : ℕ) : ℝ) := hN_le_2Pstar
          _ = 2 * (((2 ^ k : ℕ) : ℝ) * (2 ^ j : ℝ)) := by
              rw [hpow_split]; push_cast; rfl
          _ = (2 * (2 ^ j : ℝ)) * ((2 ^ k : ℕ) : ℝ) := by ring
      have h3U_pow : 3 * (U : ℝ) ≤ (2 : ℝ) ^ (j + 3) := by
        calc 3 * (U : ℝ) ≤ 6 * (2 ^ j : ℝ) := by linarith
          _ ≤ 8 * (2 ^ j : ℝ) := by linarith [show (0 : ℝ) ≤ 2 ^ j by positivity]
          _ = (2 : ℝ) ^ (j + 3) := by rw [pow_add]; norm_num; ring
      have hU1 : (1 : ℝ) ≤ U := by
        exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j).trans hU_ge
      have hll_le : Real.log (Real.log (3 * (U : ℝ))) ≤ (j : ℝ) + 3 := by
        have hl1 : Real.log (3 * (U : ℝ)) ≤ (j : ℝ) + 3 := by
          have h1 := Real.log_le_log (by positivity) h3U_pow
          rw [Real.log_pow] at h1; push_cast at h1
          nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) j]
        exact ((Real.log_le_sub_one_of_pos (Real.log_pos (by linarith))).trans
          (by linarith)).trans hl1
      have hquot : Real.log (Real.log (3 * (U : ℝ))) / (U : ℝ) ≤
          ((j : ℝ) + 3) / (2 ^ j : ℝ) :=
        div_le_div₀ (by positivity) hll_le (by positivity) (by exact_mod_cast hU_ge)
      exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hquot) (by positivity))
  classical
  let φ_j : ℕ → ℕ := fun k ↦ k_star - k
  have hinj_j : Set.InjOn φ_j S_B := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 := (Finset.mem_Icc.mp (hSB_mem k₁ hk₁).1).2
    have h2 := (Finset.mem_Icc.mp (hSB_mem k₂ hk₂).1).2
    dsimp [φ_j] at heq; omega
  have hsub_img : S_B.image φ_j ⊆ Finset.range (k_star + 1) := fun j hj ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by dsimp [φ_j]; omega)
  have hsum_j : ∑ k ∈ S_B, Real.sqrt (((((k_star - k : ℕ) : ℝ) + 3) /
      (2 ^ (k_star - k) : ℝ))) ≤ 20 := by
    calc ∑ k ∈ S_B, Real.sqrt (((((φ_j k : ℕ) : ℝ) + 3) / (2 ^ (φ_j k) : ℝ)))
        = ∑ j ∈ S_B.image φ_j, Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ)) :=
          (Finset.sum_image
            (f := fun j : ℕ ↦ Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ))) hinj_j).symm
      _ ≤ ∑ j ∈ Finset.range (k_star + 1), Real.sqrt (((j : ℝ) + 3) / (2 ^ j : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ Real.sqrt_nonneg _
      _ ≤ 20 := sum_range_sqrt_add_three_div_two_pow_le (k_star + 1)
  calc ∑ k ∈ S_B, ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖
      ≤ C_sblk * N * ∑ k ∈ S_B,
          Real.sqrt (((((k_star - k : ℕ) : ℝ) + 3) / (2 ^ (k_star - k) : ℝ))) :=
        (Finset.sum_le_sum hptB).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ C_sblk * N * 20 := mul_le_mul_of_nonneg_left hsum_j (by positivity)
    _ = 20 * C_sblk * N := by ring

private lemma sum_dyadicPrimeBlockSum_tail_le {A C_blk C_sblk N β : ℝ} {f : ℕ → ℂ} {a : ℤ}
    {r k₀ k_star : ℕ}
    (hCblk_pos : 0 < C_blk)
    (hCblk : ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C_blk * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|)) +
          Real.sqrt ((r : ℝ) * N * P / (r.totient : ℝ))))
    (hCsblk_pos : 0 < C_sblk)
    (hCsblk : ∀ ⦃f : ℕ → ℂ⦄ ⦃N P : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄ ⦃β : ℝ⦄,
      IsMontgomeryVaughanClass A f → P < N → 1 ≤ r → IsCoprime a (r : ℤ) →
      16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ P → ⌊N / P⌋₊ ≤ r →
      ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) P‖ ≤
        C_sblk * N * Real.sqrt (Real.log (Real.log (3 * (⌊N / P⌋₊ : ℝ))) / (⌊N / P⌋₊ : ℝ)))
    (hf : IsMontgomeryVaughanClass A f) (hN_pos : 0 < N) (hr1 : 1 ≤ r) (hcop : IsCoprime a (r : ℤ))
    (hY_ge16D2 : 16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2 ≤ ((2 ^ k₀ : ℕ) : ℝ))
    (hPstar_lt_N : ((2 ^ k_star : ℕ) : ℝ) < N)
    (hN_le_2Pstar : N ≤ 2 * ((2 ^ k_star : ℕ) : ℝ))
    (hk_star_log : (k_star : ℝ) + 1 ≤ 3 * Real.log N) :
    ∑ k ∈ Finset.Icc k₀ k_star,
        ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖ ≤
      3 * C_blk * Real.log N * (N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) +
        (5 * C_blk + 20 * C_sblk) * N := by
  classical
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc k₀ k_star)
    (fun k ↦ ((2 ^ k : ℕ) : ℝ) ≤ N / (r : ℝ))
    (fun k ↦ ‖dyadicPrimeBlockSum f N ((a : ℝ) / (r : ℝ) + β) ((2 ^ k : ℕ) : ℝ)‖)).symm
  have hA := sum_dyadicPrimeBlockSum_long_le hCblk_pos hCblk hf hN_pos hr1 hcop hY_ge16D2
    hPstar_lt_N hk_star_log
    (S_A := (Finset.Icc k₀ k_star).filter (fun k ↦ ((2 ^ k : ℕ) : ℝ) ≤ N / (r : ℝ)))
    (fun k hk ↦ Finset.mem_filter.mp hk)
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp only [Nat.card_Icc]; omega))
  have hB := sum_dyadicPrimeBlockSum_short_le hCsblk_pos hCsblk hf hN_pos hr1 hcop hY_ge16D2
    hPstar_lt_N hN_le_2Pstar
    (S_B := (Finset.Icc k₀ k_star).filter (fun k ↦ ¬ ((2 ^ k : ℕ) : ℝ) ≤ N / (r : ℝ)))
    (fun k hk ↦ Finset.mem_filter.mp hk)
  linarith

/-- **Main displacement-sensitive exponential sum bound**: for every $A \ge 1$, there exists an
effective constant $C > 0$ depending only on $A$ such that for every $f \in \mathcal{F}_A$, real
$N \ge 3$ ($L = \log N$, $Q_0 = N / L^3$), coprime $a \in \mathbb{Z}$ and $r \in \mathbb{N}$ with
$1 \le r \le Q_0$, and real $\beta$ with $|\beta| \le 1 / (r Q_0)$ and $B = \max(1, N |\beta|)$,
$$|S_f(N, a/r + \beta)| \le C \left(\frac{N}{\log N} + \frac{N}{\sqrt{\varphi(r) B}}\right).$$ -/
theorem exists_main_displacement_bound {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N β : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      IsCoprime a (r : ℤ) → 1 ≤ r → (r : ℝ) ≤ N / Real.log N ^ 3 →
      |β| ≤ 1 / ((r : ℝ) * (N / Real.log N ^ 3)) →
      ‖multExpSum f N ((a : ℝ) / (r : ℝ) + β)‖ ≤
        C * (N / Real.log N + N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |β|))) := by
  obtain ⟨N₀, hN₀3, C_sm, hCsm_pos, hCsm⟩ := exists_small_primes_dyadic_cutoff_le hA
  obtain ⟨C_log, hClog_pos, hClog⟩ := exists_log_mul_multExpSum_sub_prime_sum_le hA
  obtain ⟨C_mv, hCmv_pos, hCmv⟩ := exists_montgomery_vaughan_minor_arc_bound hA
  obtain ⟨C_blk, hCblk_pos, hCblk⟩ := exists_dyadic_prime_block_le hA
  obtain ⟨C_sblk, hCsblk_pos, hCsblk⟩ := exists_dyadic_prime_short_block_le hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set N₁ : ℝ := max N₀ 64
  have hN₁64 : 64 ≤ N₁ := le_max_right _ _
  have hlogN₁_pos : 0 < Real.log N₁ := Real.log_pos (by linarith)
  set C_tot : ℝ := A * Real.log N₁ + 2501 * C_mv + C_log + C_sm + 8 * C_blk + 20 * C_sblk
  refine ⟨C_tot, by positivity, fun {f N β a r} hf hN3 hcop hr1 hrQ₀ hβ ↦ ?_⟩
  set L : ℝ := Real.log N
  set Q₀ : ℝ := N / L ^ 3
  set B : ℝ := max 1 (N * |β|)
  set α : ℝ := (a : ℝ) / (r : ℝ) + β
  have hN_pos : 0 < N := by linarith
  have hL1 : 1 ≤ L := by
    have hexp : Real.exp 1 < N := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN3
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp.le)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hrR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr_pos : 0 < (r : ℝ) := zero_lt_one.trans_le hrR1
  have hNL_nn : 0 ≤ N / L := div_nonneg hN_pos.le hL_pos.le
  have hNphiB_nn : 0 ≤ N / Real.sqrt ((r.totient : ℝ) * B) := by positivity
  rcases lt_or_ge N N₁ with hNN₁ | hNN₁
  · have hlog_le : L ≤ Real.log N₁ := Real.log_le_log hN_pos hNN₁.le
    have htriv : ‖multExpSum f N α‖ ≤ A * N := hf.norm_multExpSum_le (by linarith) α
    have hN_div : N ≤ Real.log N₁ * (N / L) := by
      rw [mul_div_assoc', le_div_iff₀' hL_pos]; exact mul_le_mul_of_nonneg_right hlog_le hN_pos.le
    have h1 : A * N ≤ (A * Real.log N₁) * (N / L) :=
      (mul_le_mul_of_nonneg_left hN_div hA_pos.le).trans_eq (by ring)
    have hC_ge : A * Real.log N₁ ≤ C_tot := by
      dsimp [C_tot]; linarith [hCmv_pos, hClog_pos, hCsm_pos, hCblk_pos, hCsblk_pos]
    calc ‖multExpSum f N α‖
        ≤ (A * Real.log N₁) * (N / L) := htriv.trans h1
      _ ≤ (A * Real.log N₁) * (N / L + N / Real.sqrt ((r.totient : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C_tot * (N / L + N / Real.sqrt ((r.totient : ℝ) * B)) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · have hN64 : 64 ≤ N := hN₁64.trans hNN₁
    have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hNN₁
    have hL4 : 4 ≤ L := by
      have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ N := by norm_num; exact hN64
      have h1 := (Real.log_pow 2 6).symm.trans_le (Real.log_le_log (by positivity) h64)
      push_cast at h1; dsimp [L]; linarith [Real.log_two_gt_d9]
    rcases le_or_gt (L ^ 3) (r : ℝ) with hr_ge_L3 | hr_lt_L3
    · have hR₀2 : 2 ≤ L ^ 3 :=
        le_trans (by norm_num : (2 : ℝ) ≤ 4 ^ 3) (pow_le_pow_left₀ (by positivity) hL4 3)
      have hβ_r2 : |α - (a : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 := by
        have hsub : α - (a : ℝ) / (r : ℝ) = β := by dsimp [α]; ring
        rw [hsub]
        exact hβ.trans (one_div_le_one_div_of_le (sq_pos_of_pos hr_pos)
          (by rw [sq]; exact mul_le_mul_of_nonneg_left hrQ₀ hr_pos.le))
      have hmv := hCmv hf hN3 hR₀2 hcop hβ_r2 hr_ge_L3 hrQ₀
      have hlog_N : N / Real.log (2 * N) ≤ N / L :=
        div_le_div_of_nonneg_left hN_pos.le hL_pos
          (Real.log_le_log hN_pos (by linarith))
      have hmv2 : N / Real.sqrt (L ^ 3) * Real.log (2 * L ^ 3) ^ ((3 : ℝ) / 2) ≤
          2500 * (N / L) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left
          (log_two_mul_cube_rpow_div_sqrt_cube_le (by linarith : 2 ≤ L)) hN_pos.le).trans_eq
          (by ring)
      have hC_ge : 2501 * C_mv ≤ C_tot := by
        dsimp [C_tot]
        linarith [mul_nonneg hA_pos.le hlogN₁_pos.le, hClog_pos, hCsm_pos, hCblk_pos, hCsblk_pos]
      calc ‖multExpSum f N α‖
          ≤ C_mv * (2501 * (N / L)) :=
            hmv.trans (mul_le_mul_of_nonneg_left (by linarith) hCmv_pos.le)
        _ ≤ C_tot * (N / L + N / Real.sqrt ((r.totient : ℝ) * B)) := by nlinarith
    · set D : ℝ := (r : ℝ) * B
      have hDL3 : D ≤ L ^ 3 := by
        rcases le_or_gt (N * |β|) 1 with hle1 | hgt1
        · have : B = 1 := max_eq_left hle1
          dsimp [D]; rw [this, mul_one]; exact hr_lt_L3.le
        · have : B = N * |β| := max_eq_right hgt1.le
          dsimp [D]; rw [this, ← mul_assoc]
          have hm := mul_le_mul_of_nonneg_left hβ (mul_nonneg hr_pos.le hN_pos.le)
          have hrhs : (r : ℝ) * N * (1 / ((r : ℝ) * Q₀)) = L ^ 3 := by
            dsimp [Q₀]; field_simp [hr_pos.ne', hN_pos.ne', hL_pos.ne']
          linarith
      obtain ⟨hY_sqN, _, _, _, hsm_bd⟩ := hCsm hf hNN₀ hr1 hcop hDL3
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, Nat.clog 2 ⌈16 * D ^ 2⌉₊ = k₀ := ⟨_, rfl⟩
      have hY_eq_pow : leastDyadicGe (16 * D ^ 2) = 2 ^ k₀ := by
        rw [leastDyadicGe_def, hk₀]
      have hY_ge16D2 : 16 * D ^ 2 ≤ ((2 ^ k₀ : ℕ) : ℝ) := by
        rw [← hY_eq_pow]; exact le_leastDyadicGe (by positivity)
      have hY_lt_N : ((2 ^ k₀ : ℕ) : ℝ) < N := by
        rw [← hY_eq_pow]
        have h1 : (leastDyadicGe (16 * D ^ 2) : ℝ) < Real.sqrt N := hY_sqN
        exact h1.trans_le (by
          nlinarith [Real.sq_sqrt hN_pos.le, Real.one_le_sqrt.mpr (by linarith : 1 ≤ N)])
      have hsm_bd' : ‖∑ p ∈ (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime,
          f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)‖ ≤
          C_sm * N := by
        have hfl_eq : ⌊(leastDyadicGe (16 * ((r : ℝ) * max 1 (N * |β|)) ^ 2) : ℝ)⌋₊ = 2 ^ k₀ := by
          change ⌊(leastDyadicGe (16 * D ^ 2) : ℝ)⌋₊ = 2 ^ k₀
          rw [hY_eq_pow, Nat.floor_natCast]
        exact hfl_eq ▸ hsm_bd
      obtain ⟨k_star, hk_star⟩ : ∃ k_star : ℕ, Nat.log 2 (⌈N⌉₊ - 1) = k_star := ⟨_, rfl⟩
      have h1_lt_N : 1 < N := by linarith
      have hceil_ge2 : 2 ≤ ⌈N⌉₊ := by
        have : 1 < ⌈N⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1_lt_N)
        omega
      have hPstar_lt_N : ((2 ^ k_star : ℕ) : ℝ) < N := by
        have h1 : 2 ^ k_star ≤ ⌈N⌉₊ - 1 := by
          rw [← hk_star]; exact Nat.pow_log_le_self 2 (by omega)
        exact Nat.lt_ceil.mp (by omega : 2 ^ k_star < ⌈N⌉₊)
      have hN_le_2Pstar : N ≤ 2 * ((2 ^ k_star : ℕ) : ℝ) := by
        have h1 : ⌈N⌉₊ - 1 < 2 ^ (k_star + 1) := by
          rw [← hk_star]; exact Nat.lt_pow_succ_log_self (by decide) _
        have h2 : ⌈N⌉₊ ≤ 2 * 2 ^ k_star := by rw [pow_succ'] at h1; omega
        exact (Nat.le_ceil N).trans (by exact_mod_cast h2)
      have hk_star_log : (k_star : ℝ) + 1 ≤ 3 * L := by
        have hpow : (2 : ℝ) ^ k_star ≤ N := by exact_mod_cast hPstar_lt_N.le
        have h1 := (Real.log_pow 2 k_star).symm.trans_le (Real.log_le_log (by positivity) hpow)
        have hk_nn : (0 : ℝ) ≤ k_star := Nat.cast_nonneg k_star
        dsimp [L]; nlinarith [Real.log_two_gt_d9, hL4, hk_nn]
      have htail_eq :
          (∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime,
              f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) -
            (∑ p ∈ (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime,
              f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) =
            ∑ k ∈ Finset.Icc k₀ k_star, dyadicPrimeBlockSum f N α ((2 ^ k : ℕ) : ℝ) := by
        have ht := prime_tail_eq_sum_dyadicPrimeBlockSum f hY_lt_N α
        dsimp only at ht
        rwa [hk_star] at ht
      have htail_sum := sum_dyadicPrimeBlockSum_tail_le hCblk_pos hCblk hCsblk_pos hCsblk hf
        hN_pos hr1 hcop hY_ge16D2 hPstar_lt_N hN_le_2Pstar hk_star_log
      have hlog_id := hClog hf hN3 (α := α)
      have hnorm_L : ‖(L : ℂ) * multExpSum f N α‖ = L * ‖multExpSum f N α‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
      obtain ⟨P_N, hPN⟩ : ∃ P_N : ℂ,
        (∑ p ∈ (Finset.Icc 1 ⌊N⌋₊).filter Nat.Prime,
          f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) = P_N :=
        ⟨_, rfl⟩
      obtain ⟨P_Y, hPY⟩ : ∃ P_Y : ℂ,
        (∑ p ∈ (Finset.Icc 1 (2 ^ k₀)).filter Nat.Prime,
          f p * multExpSum f (N / (p : ℝ)) ((p : ℝ) * α) * (Real.log (p : ℝ) : ℂ)) = P_Y :=
        ⟨_, rfl⟩
      rw [hPN] at hlog_id htail_eq
      rw [hPY] at hsm_bd' htail_eq
      have htri1 : L * ‖multExpSum f N α‖ ≤ C_log * N + ‖P_Y‖ + ‖P_N - P_Y‖ := by
        have h1 : ‖(L : ℂ) * multExpSum f N α‖ ≤ ‖(L : ℂ) * multExpSum f N α - P_N‖ + ‖P_N‖ := by
          have h := norm_add_le ((L : ℂ) * multExpSum f N α - P_N) P_N
          rwa [sub_add_cancel] at h
        have h2 : ‖P_N‖ ≤ ‖P_Y‖ + ‖P_N - P_Y‖ := by
          have h := norm_add_le P_Y (P_N - P_Y)
          rwa [add_sub_cancel] at h
        rw [← hnorm_L]; linarith
      have htail_norm : ‖P_N - P_Y‖ ≤
          3 * C_blk * L * (N / Real.sqrt ((r.totient : ℝ) * B)) +
            (5 * C_blk + 20 * C_sblk) * N := by
        rw [htail_eq]
        exact (norm_sum_le _ _).trans htail_sum
      have hL_mul_bd : L * ‖multExpSum f N α‖ ≤
          (C_log + C_sm + 5 * C_blk + 20 * C_sblk) * N +
            (3 * C_blk) * L * (N / Real.sqrt ((r.totient : ℝ) * B)) := by
        linarith [htri1, hsm_bd', htail_norm]
      have hdiv := (le_div_iff₀' hL_pos).mpr hL_mul_bd
      have hsplit_div : ((C_log + C_sm + 5 * C_blk + 20 * C_sblk) * N +
          (3 * C_blk) * L * (N / Real.sqrt ((r.totient : ℝ) * B))) / L =
          (C_log + C_sm + 5 * C_blk + 20 * C_sblk) * (N / L) +
            (3 * C_blk) * (N / Real.sqrt ((r.totient : ℝ) * B)) := by
        field_simp [hL_pos.ne']
      rw [hsplit_div] at hdiv
      dsimp [C_tot]
      have : 0 ≤ (A * Real.log N₁ + 2501 * C_mv + 3 * C_blk) * (N / L) := by positivity
      have : 0 ≤ (A * Real.log N₁ + 2501 * C_mv + C_log + C_sm + 5 * C_blk + 20 * C_sblk) *
          (N / Real.sqrt ((r.totient : ℝ) * B)) := by positivity
      linarith

/-- Phase-centered restatement of `exists_main_displacement_bound` in terms of $\alpha \in
\mathbb{R}$ satisfying $|\alpha - a/r| \le 1 / (r Q_0)$ and $B = \max(1, N |\alpha - a/r|)$. -/
theorem exists_main_displacement_bound_of_approx {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N α : ℝ⦄ ⦃a : ℤ⦄ ⦃r : ℕ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      IsCoprime a (r : ℤ) → 1 ≤ r → (r : ℝ) ≤ N / Real.log N ^ 3 →
      |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (N / Real.log N ^ 3)) →
      ‖multExpSum f N α‖ ≤
        C * (N / Real.log N +
          N / Real.sqrt ((r.totient : ℝ) * max 1 (N * |α - (a : ℝ) / (r : ℝ)|))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_main_displacement_bound hA
  refine ⟨C, hC_pos, fun {f N α a r} hf hN3 hcop hr1 hrQ₀ hα ↦ ?_⟩
  simpa [add_sub_cancel] using hC hf hN3 hcop hr1 hrQ₀ hα

/-! ### Proof of the minor-arc $R$-form corollary -/

private lemma log_log_three_mul_div_anti {R u : ℝ} (hR : 3 ≤ R) (hRu : R ≤ u) :
    Real.log (Real.log (3 * u)) / u ≤ Real.log (Real.log (3 * R)) / R := by
  have hR_pos : 0 < R := by linarith
  have hu_pos : 0 < u := by linarith
  set x : ℝ := Real.log (3 * R)
  set y : ℝ := Real.log (3 * u)
  have hx2 : 2 < x := by
    have he2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) (by linarith))
  have hx_pos : 0 < x := by linarith
  have hxy : x ≤ y := Real.log_le_log (by positivity) (by linarith)
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx_half : (1 / 2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos hx2.le)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hdiff : Real.log y - Real.log x ≤ (y - x) / 2 := by
    rw [← Real.log_div hy_pos.ne' hx_pos.ne']
    calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (y - x) / x := by field_simp [hx_pos.ne']
      _ ≤ (y - x) / 2 := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) two_pos hx2.le
  have hquot : Real.log y / Real.log x ≤ u / R := by
    have h1 : Real.log y / Real.log x = 1 + (Real.log y - Real.log x) / Real.log x := by
      field_simp [hlogx_pos.ne']; ring
    have h2 : (Real.log y - Real.log x) / Real.log x ≤ y - x :=
      (div_le_div₀ (div_nonneg (sub_nonneg.mpr hxy) two_pos.le) hdiff (by positivity)
        hlogx_half).trans_eq (by ring)
    have hexp : Real.exp (y - x) = u / R := by
      dsimp [x, y]
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
      field_simp
    have h12 : Real.log y / Real.log x ≤ (y - x) + 1 := by linarith
    exact h12.trans ((Real.add_one_le_exp (y - x)).trans_eq hexp)
  rw [div_le_div_iff₀ hlogx_pos hR_pos] at hquot
  rw [div_le_div_iff₀ hu_pos hR_pos]
  linarith

private lemma one_le_div_log_cube_of_six_le_log {N : ℝ} (hN : 0 < N) (hL : 6 ≤ Real.log N) :
    1 ≤ N / Real.log N ^ 3 := by
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hexp := Real.sum_le_exp_of_nonneg hL_pos.le 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  rw [Real.exp_log hN] at hexp
  have hL4 : 6 * L ^ 3 ≤ L ^ 4 := by nlinarith [pow_pos hL_pos 3]
  have hL5 : 36 * L ^ 3 ≤ L ^ 5 := by nlinarith [pow_pos hL_pos 3]
  have hL6 : 216 * L ^ 3 ≤ L ^ 6 := by nlinarith [pow_pos hL_pos 3]
  have hcube_le : L ^ 3 ≤ N := by nlinarith [pow_pos hL_pos 2, pow_pos hL_pos 3]
  exact (one_le_div (pow_pos hL_pos 3)).mpr hcube_le

/-- **Minor-arc $R$-form exponential sum bound**: for every $A \ge 1$, there exists an effective
constant $C > 0$ depending only on $A$ such that for every $f \in \mathcal{F}_A$, real $N \ge 3$,
$a_0 \in \mathbb{Z}$, $q \in \mathbb{N}$, and real $R$ satisfying $\gcd(a_0, q) = 1$,
$|\alpha - a_0 / q| \le q^{-2}$, and $3 \le R \le q \le N / R$,
$$|S_f(N, \alpha)| \le C \left(\frac{N}{\log N}
  + \frac{N}{\sqrt{R}} \sqrt{\log\log(3 R)}\right).$$ -/
theorem exists_main_R_bound {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N α R : ℝ⦄ ⦃a₀ : ℤ⦄ ⦃q : ℕ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      IsCoprime a₀ (q : ℤ) → |α - (a₀ : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      3 ≤ R → R ≤ (q : ℝ) → (q : ℝ) ≤ N / R →
      ‖multExpSum f N α‖ ≤
        C * (N / Real.log N + N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by
  obtain ⟨C_main, hCmain_pos, hCmain⟩ := exists_main_displacement_bound_of_approx hA
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_div_totient_le_log_log
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set N_cut : ℝ := Real.exp 6
  set C_R : ℝ := 6 * A + C_main * (1 + Real.sqrt (2 * Cφ))
  refine ⟨C_R, by positivity, fun {f N α R a₀ q} hf hN3 hcop happrox hR3 hRq hqNR ↦ ?_⟩
  have hN_pos : 0 < N := by linarith
  have hL_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hR_pos : 0 < R := by linarith
  have hq1 : 1 ≤ q := by exact_mod_cast (by linarith : (1 : ℝ) ≤ q)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hNL_nn : 0 ≤ N / Real.log N := div_nonneg hN_pos.le hL_pos.le
  have htermR_nn : 0 ≤ N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R))) := by positivity
  rcases lt_or_ge N N_cut with hN_lt | hN_ge
  · have hlog_le : Real.log N ≤ 6 :=
      (Real.log_le_log hN_pos hN_lt.le).trans_eq (Real.log_exp 6)
    have htriv : ‖multExpSum f N α‖ ≤ A * N := hf.norm_multExpSum_le (by linarith) α
    have hN_div : N ≤ 6 * (N / Real.log N) := by
      rw [mul_div_assoc', le_div_iff₀ hL_pos]
      linarith [mul_le_mul_of_nonneg_left hlog_le hN_pos.le]
    have h6A : 6 * A ≤ C_R := by
      dsimp [C_R]
      linarith [mul_nonneg hCmain_pos.le (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt (2 * Cφ))]
    calc ‖multExpSum f N α‖
        ≤ A * N := htriv
      _ ≤ 6 * A * (N / Real.log N) :=
          (mul_le_mul_of_nonneg_left hN_div hA_pos.le).trans_eq (by ring)
      _ ≤ 6 * A * (N / Real.log N +
            N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C_R * (N / Real.log N +
            N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) :=
          mul_le_mul_of_nonneg_right h6A (by positivity)
  · have hL6 : 6 ≤ Real.log N :=
      (Real.log_exp 6).symm.trans_le (Real.log_le_log (Real.exp_pos 6) hN_ge)
    set Q₀ : ℝ := N / Real.log N ^ 3
    have hQ₀1 : 1 ≤ Q₀ := one_le_div_log_cube_of_six_le_log hN_pos hL6
    obtain ⟨a, r, ha_cop, hr1, hrQ₀, hαa⟩ := exists_rat_approx_le hQ₀1 α
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
    set β : ℝ := α - (a : ℝ) / (r : ℝ)
    set B : ℝ := max 1 (N * |β|)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hm := hCmain hf hN3 ha_cop hr1 hrQ₀ hαa
    have htransfer : 1 / ((r.totient : ℝ) * B) ≤
        2 * Cφ * (Real.log (Real.log (3 * R)) / R) := by
      have htot_r := hCφ hr1
      rcases lt_or_ge (r : ℝ) (R / 2) with hr_small | hr_mid
      · have h2rq : 2 * (r : ℝ) < (q : ℝ) := by linarith
        have hne_frac : (a : ℝ) / (r : ℝ) ≠ (a₀ : ℝ) / (q : ℝ) := fun heq ↦ by
          have hmulZ : a * (q : ℤ) = a₀ * (r : ℤ) := by
            exact_mod_cast (div_eq_div_iff hr_pos.ne' hq_pos.ne').mp heq
          have hrq : r = q := Nat.dvd_antisymm
            (Int.ofNat_dvd.mp (ha_cop.symm.dvd_of_dvd_mul_left ⟨a₀, by linarith⟩))
            (Int.ofNat_dvd.mp (hcop.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩))
          subst hrq; linarith
        have hgap : 1 / ((r : ℝ) * (q : ℝ)) ≤ |(a : ℝ) / (r : ℝ) - (a₀ : ℝ) / (q : ℝ)| := by
          have hmul_ne : a * (q : ℤ) ≠ (r : ℤ) * a₀ := fun h ↦ hne_frac <| by
            rw [div_eq_div_iff hr_pos.ne' hq_pos.ne']
            have hR : (a : ℝ) * (q : ℝ) = (r : ℝ) * (a₀ : ℝ) := by exact_mod_cast h
            linarith
          have habs : (1 : ℝ) ≤ |(a : ℝ) * (q : ℝ) - (r : ℝ) * (a₀ : ℝ)| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmul_ne)
          rw [div_sub_div _ _ hr_pos.ne' hq_pos.ne', abs_div, abs_of_pos (mul_pos hr_pos hq_pos)]
          exact div_le_div_of_nonneg_right habs (mul_pos hr_pos hq_pos).le
        have htri : |(a : ℝ) / (r : ℝ) - (a₀ : ℝ) / (q : ℝ)| ≤ |β| + 1 / (q : ℝ) ^ 2 := by
          rw [show (a : ℝ) / (r : ℝ) - (a₀ : ℝ) / (q : ℝ) = (α - (a₀ : ℝ) / (q : ℝ)) + (-β) by
            dsimp [β]; ring]
          exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
        have hq2_le : 1 / (q : ℝ) ^ 2 ≤ 1 / (2 * (r : ℝ) * (q : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have hβ_lb : 1 / (2 * (r : ℝ) * (q : ℝ)) ≤ |β| := by
          have : 1 / ((r : ℝ) * (q : ℝ)) - 1 / (2 * (r : ℝ) * (q : ℝ)) =
              1 / (2 * (r : ℝ) * (q : ℝ)) := by field_simp [hr_pos.ne', hq_pos.ne']; ring
          linarith
        have hrB_lb : R / 2 ≤ (r : ℝ) * B := by
          have h1 : N / (2 * (q : ℝ)) ≤ (r : ℝ) * (N * |β|) := by
            refine (by field_simp [hr_pos.ne', hq_pos.ne'] :
              N / (2 * (q : ℝ)) = (r : ℝ) * (N * (1 / (2 * (r : ℝ) * (q : ℝ))))).trans_le ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hβ_lb hN_pos.le) hr_pos.le
          have h2 : R / 2 ≤ N / (2 * (q : ℝ)) := by
            rw [div_le_div_iff₀ two_pos (mul_pos two_pos hq_pos)]
            have := (le_div_iff₀ hR_pos).mp hqNR
            linarith
          exact (h2.trans h1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hr_pos.le)
        have hll_mono : Real.log (Real.log (3 * (r : ℝ))) ≤ Real.log (Real.log (3 * R)) :=
          Real.log_le_log (Real.log_pos (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]))
            (Real.log_le_log (by positivity) (by linarith))
        calc 1 / ((r.totient : ℝ) * B)
            = ((r : ℝ) / (r.totient : ℝ)) / ((r : ℝ) * B) := by
              field_simp [hr_pos.ne', htot_pos.ne']
          _ ≤ (Cφ * Real.log (Real.log (3 * (r : ℝ)))) / (R / 2) :=
              div_le_div₀ (mul_nonneg hCφ_pos.le
                (log_log_three_mul_pos (by exact_mod_cast hr1)).le)
                htot_r (by positivity) hrB_lb
          _ ≤ 2 * Cφ * (Real.log (Real.log (3 * R)) / R) := by
              rw [show (Cφ * Real.log (Real.log (3 * (r : ℝ)))) / (R / 2) =
                2 * Cφ * (Real.log (Real.log (3 * (r : ℝ))) / R) by field_simp [hR_pos.ne']]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hll_mono hR_pos.le) (by positivity)
      · rcases le_or_gt (r : ℝ) R with hr_le_R | hr_gt_R
        · have hll_mono : Real.log (Real.log (3 * (r : ℝ))) ≤ Real.log (Real.log (3 * R)) :=
            Real.log_le_log (Real.log_pos (by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]))
              (Real.log_le_log (by positivity) (by linarith))
          calc 1 / ((r.totient : ℝ) * B)
              ≤ 1 / (r.totient : ℝ) :=
                one_div_le_one_div_of_le htot_pos (le_mul_of_one_le_right htot_pos.le hB1)
            _ = ((r : ℝ) / (r.totient : ℝ)) / (r : ℝ) := by field_simp [hr_pos.ne']
            _ ≤ (Cφ * Real.log (Real.log (3 * (r : ℝ)))) / (R / 2) :=
                div_le_div₀ (mul_nonneg hCφ_pos.le
                  (log_log_three_mul_pos (by exact_mod_cast hr1)).le)
                  htot_r (by positivity) hr_mid
            _ ≤ 2 * Cφ * (Real.log (Real.log (3 * R)) / R) := by
                rw [show (Cφ * Real.log (Real.log (3 * (r : ℝ)))) / (R / 2) =
                  2 * Cφ * (Real.log (Real.log (3 * (r : ℝ))) / R) by field_simp [hR_pos.ne']]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hll_mono hR_pos.le) (by positivity)
        · have hanti := log_log_three_mul_div_anti hR3 hr_gt_R.le
          have hll_pos := log_log_three_mul_pos (x := R) (by linarith)
          calc 1 / ((r.totient : ℝ) * B)
              ≤ ((r : ℝ) / (r.totient : ℝ)) / (r : ℝ) := by
                rw [show ((r : ℝ) / r.totient) / (r : ℝ) = 1 / (r.totient : ℝ) by
                  field_simp [hr_pos.ne']]
                exact one_div_le_one_div_of_le htot_pos (le_mul_of_one_le_right htot_pos.le hB1)
            _ ≤ Cφ * (Real.log (Real.log (3 * (r : ℝ))) / (r : ℝ)) := by
                rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right htot_r hr_pos.le
            _ ≤ Cφ * (Real.log (Real.log (3 * R)) / R) :=
                mul_le_mul_of_nonneg_left hanti hCφ_pos.le
            _ ≤ 2 * Cφ * (Real.log (Real.log (3 * R)) / R) := by
                nlinarith [div_pos hll_pos hR_pos]
    have hsq_tr : N / Real.sqrt ((r.totient : ℝ) * B) ≤
        Real.sqrt (2 * Cφ) * (N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by
      have h1 := Real.sqrt_le_sqrt htransfer
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (mul_nonneg two_pos.le hCφ_pos.le),
        Real.sqrt_div (log_log_three_mul_pos (by linarith : 1 ≤ R)).le] at h1
      calc N / Real.sqrt ((r.totient : ℝ) * B)
          = N * (1 / Real.sqrt ((r.totient : ℝ) * B)) := by ring
        _ ≤ N * (Real.sqrt (2 * Cφ) *
              (Real.sqrt (Real.log (Real.log (3 * R))) / Real.sqrt R)) :=
            mul_le_mul_of_nonneg_left h1 hN_pos.le
        _ = Real.sqrt (2 * Cφ) *
              (N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by ring
    dsimp [C_R]
    have : 0 ≤ 6 * A * (N / Real.log N +
        N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by positivity
    have : 0 ≤ C_main * Real.sqrt (2 * Cφ) * (N / Real.log N) := by positivity
    have : 0 ≤ C_main *
        (N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by positivity
    nlinarith [hm, mul_le_mul_of_nonneg_left hsq_tr hCmain_pos.le]

/-- Extension of `exists_main_R_bound` to the full Montgomery–Vaughan range $2 \le R \le q \le
N / R$, absorbing $2 \le R < 3$ via the trivial $\ell^1$ bound $|S_f(N, \alpha)| \le A N$. -/
theorem exists_main_R_bound_of_two_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > 0, ∀ ⦃f : ℕ → ℂ⦄ ⦃N α R : ℝ⦄ ⦃a₀ : ℤ⦄ ⦃q : ℕ⦄,
      IsMontgomeryVaughanClass A f → 3 ≤ N →
      IsCoprime a₀ (q : ℤ) → |α - (a₀ : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
      2 ≤ R → R ≤ (q : ℝ) → (q : ℝ) ≤ N / R →
      ‖multExpSum f N α‖ ≤
        C * (N / Real.log N + N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_main_R_bound hA
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨max (12 * A) C₃, by positivity, fun {f N α R a₀ q} hf hN3 hcop happrox hR2 hRq hqNR ↦ ?_⟩
  rcases le_or_gt 3 R with hR3 | hR3
  · exact (hC₃ hf hN3 hcop happrox hR3 hRq hqNR).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (add_nonneg (div_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)))
  · have hN_pos : 0 < N := by linarith
    have hlog6 : (3 / 2 : ℝ) ≤ Real.log (3 * R) := by
      have he : Real.exp (3 / 2) < 6 := by
        have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have he1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have he1_sq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1, he1_lt3]
        have hlt : Real.exp (3 / 2) ^ 2 < 36 := by
          rw [hsq, show Real.exp 1 ^ 3 = Real.exp 1 ^ 2 * Real.exp 1 by ring]
          nlinarith [Real.exp_pos 1, he1_lt3, he1_sq]
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      exact (Real.log_exp (3 / 2)).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (he.le.trans (by linarith)))
    have hll_lb : (1 / 4 : ℝ) ≤ Real.log (Real.log (3 * R)) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < Real.log (3 * R)))
      rw [Real.log_inv] at h1
      have hinv : (Real.log (3 * R))⁻¹ ≤ 2 / 3 :=
        (inv_le_comm₀ (by linarith) (by positivity)).mpr (by norm_num; exact hlog6)
      linarith
    have hsq_ll : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (Real.log (3 * R))) := by
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      rw [hhalf]; exact Real.sqrt_le_sqrt hll_lb
    have hsq_R : Real.sqrt R ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num; linarith)
    have hterm_ge : (1 / 4 : ℝ) * N ≤
        N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R))) :=
      (by ring : (1 / 4 : ℝ) * N = (N / 2) * (1 / 2)).trans_le
        (mul_le_mul (div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr (by linarith)) hsq_R)
          hsq_ll (by positivity) (by positivity))
    have htriv := hf.norm_multExpSum_le (by linarith : 1 ≤ N) α
    have hNL_nn : 0 ≤ N / Real.log N := div_nonneg hN_pos.le (Real.log_nonneg (by linarith))
    have hC_ge : 4 * A ≤ max (12 * A) C₃ := (by linarith : 4 * A ≤ 12 * A).trans (le_max_left _ _)
    have hAN : A * N ≤ 4 * A * (N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := by
      have hm := mul_le_mul_of_nonneg_left hterm_ge (by positivity : 0 ≤ 4 * A)
      linarith [show 4 * A * ((1 / 4 : ℝ) * N) = A * N by ring]
    calc ‖multExpSum f N α‖
        ≤ 4 * A * (N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) := htriv.trans hAN
      _ ≤ 4 * A * (N / Real.log N +
            N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max (12 * A) C₃ * (N / Real.log N +
            N / Real.sqrt R * Real.sqrt (Real.log (Real.log (3 * R)))) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-! ### Simultaneous exceptional set on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ -/

/-- The simultaneous exceptional set
$$\mathcal{E}_A(N, \lambda) = \{\alpha \in \mathbb{R}/\mathbb{Z} :
  \exists f \in \mathcal{F}_A,\; |S_f(N, \alpha)| > \lambda N\}$$
on the unit circle `AddCircle (1 : ℝ)`. -/
def exceptionalSet (A N lam : ℝ) : Set (AddCircle (1 : ℝ)) :=
  {α : AddCircle (1 : ℝ) |
    ∃ f : ℕ → ℂ, IsMontgomeryVaughanClass A f ∧ lam * N < ‖multExpSumCircle f N α‖}

/-- Definitional equality for `exceptionalSet`. -/
theorem exceptionalSet_def (A N lam : ℝ) :
    exceptionalSet A N lam =
      {α : AddCircle (1 : ℝ) |
        ∃ f : ℕ → ℂ, IsMontgomeryVaughanClass A f ∧ lam * N < ‖multExpSumCircle f N α‖} := by
  rfl

/-- Membership characterization for `exceptionalSet`. -/
@[simp, grind =]
theorem mem_exceptionalSet_iff {A N lam : ℝ} {α : AddCircle (1 : ℝ)} :
    α ∈ exceptionalSet A N lam ↔
      ∃ f : ℕ → ℂ, IsMontgomeryVaughanClass A f ∧ lam * N < ‖multExpSumCircle f N α‖ := by
  rfl

/-- Openness of `exceptionalSet A N lam` on `AddCircle (1 : ℝ)` as a union of open superlevel sets
of continuous functions. -/
theorem isOpen_exceptionalSet (A N lam : ℝ) : IsOpen (exceptionalSet A N lam) := by
  have heq : exceptionalSet A N lam =
      ⋃ (f : ℕ → ℂ) (_ : IsMontgomeryVaughanClass A f),
        {α : AddCircle (1 : ℝ) | lam * N < ‖multExpSumCircle f N α‖} := by
    ext α; simp [exceptionalSet_def]
  rw [heq]
  exact isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const (continuous_multExpSumCircle f N).norm

/-- Measurability of `exceptionalSet A N lam`. -/
theorem measurableSet_exceptionalSet (A N lam : ℝ) : MeasurableSet (exceptionalSet A N lam) :=
  (isOpen_exceptionalSet A N lam).measurableSet

private lemma norm_coe_addCircle_unit_le_abs (β : ℝ) :
    ‖(β : AddCircle (1 : ℝ))‖ ≤ |β| := by
  rcases le_or_gt |β| ((1 : ℝ) / 2) with hle | hgt
  · exact ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by simpa using hle)).le
  · exact ((AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero).trans_eq (by norm_num)).trans hgt.le

private lemma haarAddCircle_unit_closedBall_le (x : AddCircle (1 : ℝ)) (ρ : ℝ) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (Metric.closedBall x ρ) ≤
      ENNReal.ofReal (2 * ρ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol_eq : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol_eq, AddCircle.volume_closedBall]
  exact ENNReal.ofReal_le_ofReal (min_le_right 1 (2 * ρ))

/-- **Simultaneous exceptional-set measure bound**: for every $A \ge 1$, there exist effective
constants $c_A \ge 6$ and $K_A > 0$ depending only on $A$ such that for every real $N \ge 3$ and
every $\lambda$ with $c_A / \log N \le \lambda \le 1$,
$$\mathrm{meas}\,\mathcal{E}_A(N, \lambda) \le \frac{K_A}{N \lambda^4}.$$ -/
theorem exists_simultaneous_exceptional_measure_le {A : ℝ} (hA : 1 ≤ A) :
    ∃ c_A ≥ 6, ∃ K_A > 0, ∀ ⦃N lam : ℝ⦄,
      3 ≤ N → c_A / Real.log N ≤ lam → lam ≤ 1 →
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (exceptionalSet A N lam) ≤
        ENNReal.ofReal (K_A / (N * lam ^ 4)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_main_displacement_bound_of_approx hA
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_inverse_totient_card_le
  set C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  set c_A : ℝ := max 6 (2 * C)
  have hcA6 : 6 ≤ c_A := le_max_left _ _
  set K_A : ℝ := 2 * Cφ * (2 * C) ^ 4
  refine ⟨c_A, hcA6, K_A, by dsimp [K_A]; positivity, fun {N lam} hN3 hlam_lo hlam_hi ↦ ?_⟩
  set L : ℝ := Real.log N
  have hN_pos : 0 < N := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hlam_pos : 0 < lam := (div_pos (by linarith) hL_pos).trans_le hlam_lo
  have hL6 : 6 ≤ L := by
    have hc_le : c_A ≤ lam * L := (div_le_iff₀ hL_pos).mp hlam_lo
    nlinarith
  set Q₀ : ℝ := N / L ^ 3
  have hQ₀1 : 1 ≤ Q₀ := one_le_div_log_cube_of_six_le_log hN_pos hL6
  set H : ℝ := (2 * C / lam) ^ 2
  have hH1 : 1 ≤ H := by
    have h2 : 2 ≤ 2 * C / lam := (le_div_iff₀ hlam_pos).mpr (by nlinarith)
    dsimp [H]; nlinarith
  have hfin := finite_pos_totient_le (H := H)
  let R_fin : Finset ℕ := hfin.toFinset
  let arc : ℕ → ℕ → Set (AddCircle (1 : ℝ)) := fun r b ↦
    Metric.closedBall ((((b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)))
      (H / (N * (r.totient : ℝ)))
  have hcover : exceptionalSet A N lam ⊆
      ⋃ r ∈ R_fin, ⋃ b ∈ reducedResidues r, arc r b := by
    intro α hα
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective α
    obtain ⟨f, hf, hgt⟩ := mem_exceptionalSet_iff.mp hα
    rw [multExpSumCircle_coe] at hgt
    obtain ⟨a, r, ha_cop, hr1, hrQ₀, hθa⟩ := exists_rat_approx_le hQ₀1 θ
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
    set β : ℝ := θ - (a : ℝ) / (r : ℝ)
    set B : ℝ := max 1 (N * |β|)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hbd := (hC₀ hf hN3 ha_cop hr1 hrQ₀ hθa).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C₀)
        (add_nonneg (div_nonneg hN_pos.le hL_pos.le) (by positivity)))
    have hCNL : C * (N / L) ≤ lam * N / 2 := by
      have h2C : 2 * C ≤ c_A := le_max_right _ _
      have h1 : 2 * C / L ≤ lam := (div_le_div_of_nonneg_right h2C hL_pos.le).trans hlam_lo
      have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
      linarith [show (2 * C / L) * N = 2 * (C * (N / L)) by ring]
    have hdisp_gt : lam * N / 2 < C * (N / Real.sqrt ((r.totient : ℝ) * B)) := by
      linarith [hgt, hbd, mul_add C (N / L) (N / Real.sqrt ((r.totient : ℝ) * B))]
    have hsq_lt : Real.sqrt ((r.totient : ℝ) * B) < 2 * C / lam := by
      have hsq_pos : 0 < Real.sqrt ((r.totient : ℝ) * B) := Real.sqrt_pos.mpr (by positivity)
      rw [lt_div_iff₀ hlam_pos]
      have hmul := (lt_div_iff₀ hsq_pos).mp
        (show lam * N / (2 * C) < N / Real.sqrt ((r.totient : ℝ) * B) by
          rw [div_lt_iff₀' (by positivity)]; linarith)
      have hN_cancel : lam / (2 * C) * Real.sqrt ((r.totient : ℝ) * B) < 1 := by
        nlinarith [show (lam * N / (2 * C)) * Real.sqrt ((r.totient : ℝ) * B) =
          N * (lam / (2 * C) * Real.sqrt ((r.totient : ℝ) * B)) by ring]
      have hrw : 2 * C * (lam / (2 * C) * Real.sqrt ((r.totient : ℝ) * B)) =
          Real.sqrt ((r.totient : ℝ) * B) * lam := by
        field_simp [hC_pos.ne']
      linarith [mul_lt_mul_of_pos_left hN_cancel (by positivity : 0 < 2 * C)]
    have hphiB_lt : (r.totient : ℝ) * B < H := by
      have hsq := pow_lt_pow_left₀ hsq_lt (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have htot_le_H : (r.totient : ℝ) ≤ H :=
      (le_mul_of_one_le_right htot_pos.le hB1).trans hphiB_lt.le
    have hr_mem : r ∈ R_fin := hfin.mem_toFinset.mpr ⟨hr1, htot_le_H⟩
    have hβ_lt : |β| ≤ H / (N * (r.totient : ℝ)) := by
      have hNβ : N * |β| ≤ B := le_max_right _ _
      rw [le_div_iff₀ (mul_pos hN_pos htot_pos)]
      nlinarith
    have hrZ_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr1
    let b : ℕ := Int.toNat (a % (r : ℤ))
    have hb_lt : b < r := by
      dsimp [b]
      have := Int.emod_nonneg a hrZ_pos.ne'
      have := Int.emod_lt_of_pos a hrZ_pos
      omega
    have hb_mem : b ∈ reducedResidues r := by
      rw [mem_reducedResidues_iff]
      refine ⟨hb_lt, Nat.isCoprime_iff_coprime.mp ?_⟩
      obtain ⟨u, v, huv⟩ := ha_cop
      refine ⟨u, v + u * (a / (r : ℤ)), ?_⟩
      have hqr : (b : ℤ) + (r : ℤ) * (a / (r : ℤ)) = a := by
        dsimp [b]
        rw [Int.toNat_of_nonneg (Int.emod_nonneg a hrZ_pos.ne')]
        exact Int.emod_add_mul_ediv a (r : ℤ)
      calc u * (b : ℤ) + (v + u * (a / (r : ℤ))) * (r : ℤ)
          = u * ((b : ℤ) + (r : ℤ) * (a / (r : ℤ))) + v * (r : ℤ) := by ring
        _ = u * a + v * (r : ℤ) := by rw [hqr]
        _ = 1 := huv
    set qZ : ℤ := a / (r : ℤ)
    have ha_decomp : (a : ℝ) / (r : ℝ) = (qZ : ℝ) + (b : ℝ) / (r : ℝ) := by
      have hqrR : (b : ℝ) + (r : ℝ) * (qZ : ℝ) = (a : ℝ) := by
        exact_mod_cast (show (b : ℤ) + (r : ℤ) * qZ = a by
          dsimp [b, qZ]
          rw [Int.toNat_of_nonneg (Int.emod_nonneg a hrZ_pos.ne')]
          exact Int.emod_add_mul_ediv a (r : ℤ))
      rw [← hqrR]; field_simp [hr_pos.ne']; ring
    have hcoe_eq : (θ : AddCircle (1 : ℝ)) - (((b : ℝ) / (r : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        (β : AddCircle (1 : ℝ)) := by
      have hθ_eq : θ - (b : ℝ) / (r : ℝ) = β + (qZ : ℝ) := by
        dsimp [β]; rw [ha_decomp]; ring
      have hqZ_zero : ((qZ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨qZ, zsmul_one qZ⟩
      rw [← AddCircle.coe_sub, hθ_eq, AddCircle.coe_add, hqZ_zero, add_zero]
    refine Set.mem_iUnion₂.mpr ⟨r, hr_mem, Set.mem_iUnion₂.mpr ⟨b, hb_mem, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hcoe_eq]
    exact (norm_coe_addCircle_unit_le_abs β).trans hβ_lt
  have hmeas_r : ∀ r ∈ R_fin,
      ∑ b ∈ reducedResidues r,
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (arc r b) ≤
      ENNReal.ofReal (2 * H / N) := fun r hr ↦ by
    have hr1 : 1 ≤ r := (hfin.mem_toFinset.mp hr).1
    have htot_pos : (0 : ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
    have hpt : ∀ b ∈ reducedResidues r,
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (arc r b) ≤
          ENNReal.ofReal (2 * (H / (N * (r.totient : ℝ)))) := fun b _ ↦
      haarAddCircle_unit_closedBall_le _ _
    calc ∑ b ∈ reducedResidues r,
          (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (arc r b)
        ≤ ∑ _b ∈ reducedResidues r, ENNReal.ofReal (2 * (H / (N * (r.totient : ℝ)))) :=
          Finset.sum_le_sum hpt
      _ = (r.totient : ℝ≥0∞) * ENNReal.ofReal (2 * (H / (N * (r.totient : ℝ)))) := by
          rw [Finset.sum_const, card_reducedResidues, nsmul_eq_mul]
      _ = ENNReal.ofReal (2 * H / N) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; field_simp [hN_pos.ne', htot_pos.ne']
  have hcard_R : (R_fin.card : ℝ) ≤ Cφ * H := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hCφ hH1
  calc (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (exceptionalSet A N lam)
      ≤ ∑ r ∈ R_fin, ∑ b ∈ reducedResidues r,
          (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (arc r b) :=
        (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ ↦ measure_biUnion_finset_le _ _))
    _ ≤ ∑ _r ∈ R_fin, ENNReal.ofReal (2 * H / N) := Finset.sum_le_sum hmeas_r
    _ = ENNReal.ofReal ((R_fin.card : ℝ) * (2 * H / N)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal ((Cφ * H) * (2 * H / N)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard_R (by positivity))
    _ = ENNReal.ofReal (K_A / (N * lam ^ 4)) := by
        congr 1; dsimp [K_A, H]; field_simp [hN_pos.ne', hlam_pos.ne']

/-- **$O_A((\log N)^4 / N)$ simultaneous exceptional-set corollary**: for every $A \ge 1$, there
exist effective constants $c_A \ge 6$ and $C'_A > 0$ depending only on $A$ such that for every real
$N \ge e^{c_A}$, the open set $\mathcal{E}_A(N) = \mathcal{E}_A(N, c_A / \log N)$ satisfies
$\mathrm{meas}\,\mathcal{E}_A(N) \le C'_A (\log N)^4 / N$ and $|S_f(N, \alpha)| \le c_A N / \log N$
simultaneously for all $\alpha \notin \mathcal{E}_A(N)$ and all $f \in \mathcal{F}_A$. -/
theorem exists_simultaneous_exceptional_set_log_pow_four {A : ℝ} (hA : 1 ≤ A) :
    ∃ c_A ≥ 6, ∃ C'_A > 0, ∀ ⦃N : ℝ⦄, Real.exp c_A ≤ N →
      let E : Set (AddCircle (1 : ℝ)) := exceptionalSet A N (c_A / Real.log N)
      IsOpen E ∧
        (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) E ≤
          ENNReal.ofReal (C'_A * Real.log N ^ 4 / N) ∧
        ∀ α ∉ E, ∀ ⦃f : ℕ → ℂ⦄, IsMontgomeryVaughanClass A f →
          ‖multExpSumCircle f N α‖ ≤ c_A * N / Real.log N := by
  obtain ⟨c_A, hcA6, K_A, hKA_pos, hmeas⟩ := exists_simultaneous_exceptional_measure_le hA
  have hcA_pos : 0 < c_A := by linarith
  refine ⟨c_A, hcA6, K_A / c_A ^ 4, by positivity, fun {N} hN ↦ ?_⟩
  intro E
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos c_A) hN
  have hN3 : 3 ≤ N := by
    have he6 : (7 : ℝ) ≤ Real.exp c_A := by linarith [Real.add_one_le_exp c_A]
    linarith
  have hcA_le_L : c_A ≤ Real.log N :=
    (Real.log_exp c_A).symm.trans_le (Real.log_le_log (Real.exp_pos c_A) hN)
  have hL_pos : 0 < Real.log N := hcA_pos.trans_le hcA_le_L
  have hlam_hi : c_A / Real.log N ≤ 1 := (div_le_one hL_pos).mpr hcA_le_L
  refine ⟨isOpen_exceptionalSet A N _, ?_, fun α hα f hf ↦ ?_⟩
  · refine (hmeas hN3 le_rfl hlam_hi).trans_eq ?_
    congr 1; field_simp [hN_pos.ne', hL_pos.ne', hcA_pos.ne']
  · by_contra! hgt
    exact hα (mem_exceptionalSet_iff.mpr ⟨f, hf, by simpa [div_mul_eq_mul_div] using hgt⟩)

/-- **Fixed-function Parseval exceptional-set bound**: for a single fixed $f \in \mathcal{F}_A$,
real $N \ge 1$, and $\lambda > 0$, the superlevel set $\{\alpha \in \mathbb{T} :
|S_f(N, \alpha)| > \lambda N\}$ has `haarAddCircle` measure at most $A^2 / (N \lambda^2)$. -/
theorem haarAddCircle_fixed_exceptional_le {A N lam : ℝ} {f : ℕ → ℂ}
    (hf : IsMontgomeryVaughanClass A f) (hN : 1 ≤ N) (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
        {α : AddCircle (1 : ℝ) | lam * N < ‖multExpSumCircle f N α‖} ≤
      ENNReal.ofReal (A ^ 2 / (N * lam ^ 2)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  let g : AddCircle (1 : ℝ) → ℂ := multExpSumCircle f N
  have hg_cont : Continuous g := continuous_multExpSumCircle f N
  have hg_mem : MemLp g 2 AddCircle.haarAddCircle :=
    hg_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hparseval := hasSum_sq_fourierCoeff (hg_mem.toLp g)
  rw [integral_congr_ae (by filter_upwards [hg_mem.coeFn_toLp] with α hα; rw [hα])] at hparseval
  let cZ : ℤ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ (⌊N⌋₊ : ℤ) then f m.toNat else 0
  have hhas : ∀ α : AddCircle (1 : ℝ),
      HasSum (fun m : ℤ ↦ fourier (T := (1 : ℝ)) m α • cZ m) (g α) := fun α ↦ by
    dsimp [g]; rw [multExpSumCircle_def]
    rw [← show ∑ m ∈ (Finset.Icc 1 ⌊N⌋₊).image (Nat.cast : ℕ → ℤ),
        fourier (T := (1 : ℝ)) m α • cZ m =
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, f n * fourier (T := (1 : ℝ)) (n : ℤ) α by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
      have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (⌊N⌋₊ : ℤ) := ⟨by omega, by omega⟩
      simp only [cZ, hcond, and_self, ↓reduceIte, Int.toNat_natCast, smul_eq_mul, mul_comm]]
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    have hnot : ¬ ((1 : ℤ) ≤ m ∧ m ≤ (⌊N⌋₊ : ℤ)) := fun ⟨_, _⟩ ↦
      hm (Finset.mem_image.mpr ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    simp [cZ, hnot]
  have hfc_eq : ∀ k : ℤ, fourierCoeff (hg_mem.toLp g) k = cZ k := fun k ↦ by
    rw [fourierCoeff_congr_ae hg_mem.coeFn_toLp]
    exact congrFun (fourierCoeff_eq_of_hasSum hhas) k
  have hint_eq : (∫ α : AddCircle (1 : ℝ), ‖g α‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖f n‖ ^ 2 := by
    refine hparseval.unique ?_
    rw [← show ∑ k ∈ (Finset.Icc 1 ⌊N⌋₊).image (Nat.cast : ℕ → ℤ),
        ‖fourierCoeff (hg_mem.toLp g) k‖ ^ 2 = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖f n‖ ^ 2 by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hn
      have hcond : (1 : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (⌊N⌋₊ : ℤ) := ⟨by omega, by omega⟩
      simp only [hfc_eq, cZ, hcond, and_self, ↓reduceIte, Int.toNat_natCast]]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnot : ¬ ((1 : ℤ) ≤ k ∧ k ≤ (⌊N⌋₊ : ℤ)) := fun ⟨_, _⟩ ↦
      hk (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    simp [hfc_eq, cZ, hnot]
  set E_f : Set (AddCircle (1 : ℝ)) := {α : AddCircle (1 : ℝ) | lam * N < ‖g α‖}
  have hEf_meas : MeasurableSet E_f := (isOpen_lt continuous_const hg_cont.norm).measurableSet
  have hint_int : Integrable (fun α : AddCircle (1 : ℝ) ↦ ‖g α‖ ^ 2) AddCircle.haarAddCircle :=
    (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcheb : (lam * N) ^ 2 *
      (AddCircle.haarAddCircle E_f).toReal ≤ A ^ 2 * N := by
    calc (lam * N) ^ 2 * (AddCircle.haarAddCircle E_f).toReal
        = ∫ _α in E_f, (lam * N) ^ 2 ∂AddCircle.haarAddCircle := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ α in E_f, ‖g α‖ ^ 2 ∂AddCircle.haarAddCircle :=
          setIntegral_mono_on (integrable_const _) hint_int.integrableOn hEf_meas
            fun α hα ↦ pow_le_pow_left₀ (by positivity) (le_of_lt hα) 2
      _ ≤ ∫ α : AddCircle (1 : ℝ), ‖g α‖ ^ 2 ∂AddCircle.haarAddCircle :=
          setIntegral_le_integral hint_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖f n‖ ^ 2 := hint_eq
      _ ≤ A ^ 2 * N := hf.sum_norm_sq_le hN
  have htoReal_le : (AddCircle.haarAddCircle E_f).toReal ≤ A ^ 2 / (N * lam ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (lam * N) ^ 2 = N * (N * lam ^ 2) := by ring
    nlinarith [hN_pos]
  have hne_top : AddCircle.haarAddCircle E_f ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.ofReal_toReal hne_top) ▸ ENNReal.ofReal_le_ofReal htoReal_le

end Papers.arxiv_2609_11070
