module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06068.Defs
public import Papers.arxiv_2606_06068.PrimeExpSum
public import Papers.arxiv_2606_06068.PrimeUpper

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2606_06068.Estimations
import Papers.arxiv_2606_06068.Recursion

/-!
# Lower Bound and Asymptotic Formula for the Prime Partition Function

This module completes the formalization of Theorem `\label{thm:primes}` from Sections 1, 5, and 6
of Asaf Cohen Antonir and Asaf Shapira, *An Elementary Analysis of the Prime Partition Function*
(`arXiv:2606.06068v1`):
$$
\log pp(n) \sim 2\pi\sqrt{\frac{n}{3\log n}} \qquad (n \to \infty).
$$

## Main declarations

- `Papers.arxiv_2606_06068.not_exists_primePartitionCount_lower_at_one`: counterexample showing
  that the exponential lower bound fails at $n = 1$ since $pp(1) = 0$.
- `Papers.arxiv_2606_06068.exists_le_primePartitionCount_exp`: the inductive lower bound
  $K^{-1} \exp\bigl((1 - \varepsilon) c f(n)\bigr) \le pp(n)$ for all $\varepsilon > 0$ and
  $n \neq 1$ (Section 6).
- `Papers.arxiv_2606_06068.log_primePartitionCount_isEquivalent_auxF` and
  `Papers.arxiv_2606_06068.log_primePartitionCount_isEquivalent`: the full asymptotic equivalence
  $\log pp(n) \sim 2\pi\sqrt{n / (3\log n)}$ as $n \to \infty$.

## Source correspondence

- `PrimePartitionsFinal.tex`, Section 1 (`\label{thm:primes}`,
  lines 196–206) and Section 6 (lines 604–647):
  `Papers.arxiv_2606_06068.exists_le_primePartitionCount_exp`,
  `Papers.arxiv_2606_06068.log_primePartitionCount_isEquivalent_auxF`,
  `Papers.arxiv_2606_06068.log_primePartitionCount_isEquivalent`.

## Formalization Notes

- In Section 6 (lines 605–607), the inductive lower bound
  $pp(n) \ge K^{-1} \exp\bigl((1 - \varepsilon) c f(n)\bigr)$ is stated for all
  $n \le n_0(\varepsilon)$ and the induction hypothesis is applied to every summand $pp(n - pk)$
  before restricting $p$ and $k$. Because $pp(1) = 0$
  (`Papers.arxiv_2606_06068.primePartitionCount_one`), no positive constant $K$ satisfies the
  lower bound at $n = 1$
  (`Papers.arxiv_2606_06068.not_exists_primePartitionCount_lower_at_one`). Restricting
  `Papers.arxiv_2606_06068.exists_le_primePartitionCount_exp` to $n \neq 1$ and restricting
  $1 \le k \le \lfloor \log n \rfloor$ and $p \le \lfloor n^{3/4} \rfloor$ before applying
  the induction hypothesis (so $n - pk \ge 2 \neq 1$) repairs the step while leaving the
  $n \to \infty$ asymptotic unchanged.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace Papers.arxiv_2606_06068

private lemma two_lt_log_ten_mul {n : ℕ} (hn : 1 ≤ n) : 2 < Real.log (10 * (n : ℝ)) := by
  have h2 : (2 : ℝ) < Real.log 10 := by
    rw [Real.log_ten_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact lt_of_lt_of_le h2 (Real.log_le_log (by norm_num) (by linarith))

private lemma inv_scaled_sq_log_eq (q a k f' l : ℝ)
    (ha : a ≠ 0) (hk : k ≠ 0) (hf' : f' ≠ 0) (hl : l ≠ 0) :
    q / ((a * k * f') ^ 2 * l) = (q / a ^ 2) * (f' ^ (-2 : ℤ) / l) * (1 / k ^ 2) := by
  rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]; field_simp

private lemma sum_Icc_inv_sq_le_zeta_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
  sum_le_hasSum (Finset.Icc 1 N) (fun _ _ ↦ by positivity) hasSum_zeta_two

private lemma tendsto_sum_Icc_inv_sq :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (Nat.succ_pos N)]
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton, hIco]; simp

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_ten_mul_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (10 * (n : ℝ)) / Real.log n) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log 10 / Real.log n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop tendsto_log_nat_atTop).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.log_mul (by norm_num) hn_pos.ne']; field_simp [hlog_pos.ne']

/-! ### Base-Case Counterexample at `n = 1` and Lower Bound (Section 6) -/

/-- Counterexample showing that no constant $K > 0$ satisfies the Section 6 lower bound at $n = 1$,
since $pp(1) = 0$. -/
theorem not_exists_primePartitionCount_lower_at_one (ε : ℝ) :
    ¬ ∃ K : ℝ, 0 < K ∧
      (1 / K) * Real.exp ((1 - ε) * primePartitionConst * primeAuxF 1) ≤
        (primePartitionCount 1 : ℝ) := by
  rintro ⟨K, hK_pos, hle⟩
  rw [primePartitionCount_one, Nat.cast_zero] at hle
  have hpos : 0 < (1 / K) * Real.exp ((1 - ε) * primePartitionConst * primeAuxF 1) :=
    mul_pos (one_div_pos.mpr hK_pos) (Real.exp_pos _)
  linarith

private lemma prime_lower_A_bound {ε δ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 12)
    (hδ₀ : ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (1 - ε / 4) / (δ ^ 2 * Real.log (1 / δ)) ≤ primeExpWeightSum δ)
    {n M : ℕ} (hn2 : 2 ≤ n) (hM_le : (M : ℝ) ≤ Real.log n)
    (hdelta_max : (1 - ε) * primePartitionConst * Real.log n * primeAuxFDeriv (n : ℝ) < min δ₀ 1)
    (hlog_inv_bd : 8 * (1 - ε / 4) ≤ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) /
      ((n : ℝ) * Real.log (1 / ((1 - ε) * primePartitionConst * primeAuxFDeriv (n : ℝ)))))
    (hzeta_bd : (1 - ε / 4) * (Real.pi ^ 2 / 6) ≤
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) :
    (1 + ε / 2) * (n : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M,
        primeExpWeightSum ((1 - ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) := by
  let c : ℝ := primePartitionConst
  let α : ℝ := (1 - ε) * c
  have h1e_pos : 0 < 1 - ε := by linarith
  have hα_pos : 0 < α := mul_pos h1e_pos primePartitionConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
  let δmin : ℝ := α * primeAuxFDeriv (n : ℝ)
  have hδmin_pos : 0 < δmin := mul_pos hα_pos hf'_pos
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      ((1 - ε / 4) ^ 2 * 8 / ((1 - ε) ^ 2 * c ^ 2)) * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) ≤
        primeExpWeightSum (α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    let δk : ℝ := α * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hδk_pos : 0 < δk := mul_pos (mul_pos hα_pos hk_pos) hf'_pos
    have hδk_ge : δmin ≤ δk := by
      dsimp [δk, δmin]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα_pos.le (by exact_mod_cast hk.1))
        hf'_pos.le
    have hδk_le_max : δk ≤ α * Real.log n * primeAuxFDeriv (n : ℝ) := by
      have hk_le : (k : ℝ) ≤ Real.log n := (Nat.cast_le.mpr hk.2).trans hM_le
      dsimp [δk]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le hα_pos.le) hf'_pos.le
    have h_prime_sum := hδ₀ δk hδk_pos (hδk_le_max.trans_lt (hdelta_max.trans_le (min_le_left _ _)))
    have hδk_lt1 : δk < 1 := hδk_le_max.trans_lt (hdelta_max.trans_le (min_le_right _ _))
    have hlog_k_pos : 0 < Real.log (1 / δk) := Real.log_pos (one_lt_one_div hδk_pos hδk_lt1)
    have hlog_le := Real.log_le_log (one_div_pos.mpr hδk_pos)
      (one_div_le_one_div_of_le hδmin_pos hδk_ge)
    have h_inv_log_ge :
        8 * (1 - ε / 4) * (n : ℝ) ≤ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / Real.log (1 / δk) := by
      refine le_trans ?_ (div_le_div_of_nonneg_left (zpow_nonneg hf'_pos.le _) hlog_k_pos hlog_le)
      refine (mul_le_mul_of_nonneg_right hlog_inv_bd hn_pos.le).trans_eq ?_
      dsimp [δmin]; rw [div_mul_eq_mul_div, mul_comm _ (n : ℝ), mul_div_mul_left _ _ hn_pos.ne']
    refine le_trans ?_ h_prime_sum
    rw [show δk = α * (k : ℝ) * primeAuxFDeriv (n : ℝ) from rfl,
      inv_scaled_sq_log_eq _ α (k : ℝ) (primeAuxFDeriv (n : ℝ)) (Real.log (1 / δk))
        hα_pos.ne' hk_pos.ne' hf'_pos.ne' hlog_k_pos.ne']
    have h1e4_nn : 0 ≤ 1 - ε / 4 := by linarith
    have h1 : (1 - ε / 4) / α ^ 2 * (8 * (1 - ε / 4) * (n : ℝ)) * (1 / (k : ℝ) ^ 2) ≤
        (1 - ε / 4) / α ^ 2 * ((primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) / Real.log (1 / δk)) *
          (1 / (k : ℝ) ^ 2) := by gcongr
    refine le_trans (le_of_eq ?_) h1; dsimp [α]; ring
  have h1e4_nn : 0 ≤ 1 - ε / 4 := by linarith
  calc (1 + ε / 2) * (n : ℝ)
      ≤ ((1 - ε / 4) ^ 3 / (1 - ε) ^ 2) * (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
        rw [le_div_iff₀ (sq_pos_of_pos h1e_pos)]; nlinarith [sq_nonneg ε, hε0, hε1]
    _ = ((1 - ε / 4) ^ 2 * 8 / ((1 - ε) ^ 2 * c ^ 2)) * (n : ℝ) *
          ((1 - ε / 4) * (Real.pi ^ 2 / 6)) := by
        have h_eq : ((1 - ε / 4) ^ 2 * 8 / ((1 - ε) ^ 2 * c ^ 2)) * (n : ℝ) *
              ((1 - ε / 4) * (Real.pi ^ 2 / 6)) =
            ((1 - ε / 4) ^ 3 / (1 - ε) ^ 2) * (n : ℝ) *
              (8 / primePartitionConst ^ 2 * (Real.pi ^ 2 / 6)) := by
          dsimp [c]; field_simp [primePartitionConst_pos.ne', h1e_pos.ne']
        rw [h_eq, eight_div_const_sq_mul_zeta, mul_one]
    _ ≤ ((1 - ε / 4) ^ 2 * 8 / ((1 - ε) ^ 2 * c ^ 2)) * (n : ℝ) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 := by gcongr
    _ = ∑ k ∈ Finset.Icc 1 M,
          ((1 - ε / 4) ^ 2 * 8 / ((1 - ε) ^ 2 * c ^ 2)) * (n : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 M, primeExpWeightSum (α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) :=
        Finset.sum_le_sum h_per_k

private lemma prime_lower_B_bound {ε : ℝ} (hε1 : ε ≤ 1 / 12) {n M P : ℕ} (hn2 : 2 ≤ n)
    (hP_def : P = Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))) (hM_le : (M : ℝ) ≤ Real.log n)
    (hr34_ge2 : 2 ≤ (n : ℝ) ^ (3 / 4 : ℝ)) (hr34_le_n : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ))
    (hf'_half : primePartitionConst * primeAuxFDeriv (n : ℝ) / 2 < 1 / 2)
    (hf'_sq_bd : (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) ≤ 5 * (n : ℝ) * Real.log n)
    (hb_arg_bd : (n : ℝ) ^ (1 / 8 : ℝ) ≤
      (primePartitionConst * primeAuxFDeriv (n : ℝ) / 2) * (n : ℝ) ^ (3 / 4 : ℝ))
    (hb_dec_bd : (160 / primePartitionConst ^ 2) * (n : ℝ) ^ (3 : ℝ) *
      Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) ≤ ε / 4) :
    (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ,
        ((j + (P + 1) : ℕ) : ℝ) *
          Real.exp (-((1 - ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) *
            (j + (P + 1) : ℕ))) ≤ (ε / 4) * (n : ℝ) := by
  let c : ℝ := primePartitionConst
  let α : ℝ := (1 - ε) * c
  have hc_pos : 0 < c := primePartitionConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
  let x₁ : ℝ := c * primeAuxFDeriv (n : ℝ) / 2
  have hx₁_pos : 0 < x₁ := by positivity
  have hx₁_half : x₁ < 1 / 2 := hf'_half
  have h_1e_ge : x₁ / 2 ≤ 1 - Real.exp (-x₁) := by
    linarith only [one_sub_exp_neg_gt_sub_sq hx₁_pos (by linarith),
      show x₁ ^ 2 ≤ x₁ / 2 by nlinarith only [hx₁_pos, hx₁_half]]
  have hP1_gt : (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by
    subst hP_def; push_cast; exact (Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ))).le
  have hP2_le : ((P + 1 : ℕ) + 1 : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hP_le : (P : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      subst hP_def; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    push_cast; linarith only [hP_le, hr34_ge2]
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) *
          Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (j + (P + 1) : ℕ))) ≤
        (32 / c ^ 2) * (n : ℝ) ^ (3 / 4 : ℝ) * (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) *
          Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    let δk : ℝ := α * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hxk : x₁ ≤ δk := by
      dsimp [x₁, δk, α]
      have h1e_half : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      calc c * primeAuxFDeriv (n : ℝ) / 2 = (1 / 2 : ℝ) * c * 1 * primeAuxFDeriv (n : ℝ) := by ring
        _ ≤ (1 - ε) * c * (k : ℝ) * primeAuxFDeriv (n : ℝ) := by gcongr
    have hδk_pos : 0 < δk := hx₁_pos.trans_le hxk
    have hexp_nn : 0 ≤ Real.exp (-δk) := (Real.exp_pos _).le
    have h_tsum_rew :
        (∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) * Real.exp (-δk * (j + (P + 1) : ℕ))) =
          ∑' j : ℕ, ((j + (P + 1) : ℕ) : ℝ) * (Real.exp (-δk)) ^ (j + (P + 1)) := by
      refine tsum_congr fun j ↦ ?_; rw [← Real.exp_nat_mul]; congr 2; ring
    have hpow_le : (Real.exp (-δk)) ^ (P + 1) ≤ Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul hxk hP1_gt (Real.rpow_nonneg hn_pos.le _) hδk_pos.le])
    have hden_ge : x₁ / 2 ≤ 1 - Real.exp (-δk) := by
      linarith only [h_1e_ge, Real.exp_le_exp.mpr (neg_le_neg hxk)]
    have hnum_le := mul_le_mul hP2_le hpow_le (pow_nonneg hexp_nn _) (by positivity)
    have hdiv1 := div_le_div₀ (by positivity : 0 ≤ (2 * (n : ℝ) ^ (3 / 4 : ℝ)) *
      Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ))) hnum_le
      (sq_pos_of_pos (half_pos hx₁_pos)) (pow_le_pow_left₀ (half_pos hx₁_pos).le hden_ge 2)
    refine (h_tsum_rew ▸ tsum_Ici_mul_pow_le (P + 1) hexp_nn
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδk_pos))).trans (hdiv1.trans_eq ?_)
    dsimp [x₁]; rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hf'_ne : primeAuxFDeriv (n : ℝ) ≠ 0 := hf'_pos.ne'
    field_simp; ring
  have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := hM_le.trans hlog_le_n
  have hexp_tail : Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ)) ≤ Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ))) :=
    Real.exp_le_exp.mpr (by dsimp [x₁]; linarith only [hb_arg_bd])
  have h_f5 : (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) ≤ 5 * (n : ℝ) * (n : ℝ) :=
    hf'_sq_bd.trans (mul_le_mul_of_nonneg_left hlog_le_n (by positivity))
  calc (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ,
          ((j + (P + 1) : ℕ) : ℝ) *
            Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (j + (P + 1) : ℕ)))
      ≤ ∑ _k ∈ Finset.Icc 1 M,
          (32 / c ^ 2) * (n : ℝ) ^ (3 / 4 : ℝ) * (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) *
            Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ)) := Finset.sum_le_sum h_per_k
    _ = (M : ℝ) * ((32 / c ^ 2) * (n : ℝ) ^ (3 / 4 : ℝ) * (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) *
          Real.exp (-x₁ * (n : ℝ) ^ (3 / 4 : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((32 / c ^ 2) * (n : ℝ) * (5 * (n : ℝ) * (n : ℝ)) *
          Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ)))) := by gcongr
    _ = ((160 / c ^ 2) * (n : ℝ) ^ (3 : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ)))) * (n : ℝ) := by
        rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]; ring
    _ ≤ (ε / 4) * (n : ℝ) := mul_le_mul_of_nonneg_right hb_dec_bd hn_pos.le

private lemma prime_lower_C_bound {ε : ℝ} (hε1 : ε ≤ 1 / 12) {n M P : ℕ} (hn2 : 2 ≤ n)
    (hM_le : (M : ℝ) ≤ Real.log n)
    (heta_max : (5 / 6 : ℝ) * primePartitionConst * Real.log n * primeAuxFDeriv (n : ℝ) < 1)
    (hc_dec_bd : 36 * (6 : ℝ) ^ 4 / (5 ^ 4 * primePartitionConst ^ 3) * (Real.pi ^ 2 / 6) *
      (-primeAuxFSecondDeriv (n : ℝ) / ((primeAuxFDeriv (n : ℝ)) ^ 4 * (n : ℝ))) ≤ ε / 4) :
    -(ε / 4) * (n : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
        2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 * primeAuxFSecondDeriv (n : ℝ) *
          Real.exp (-((1 - ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) *
            (p : ℝ)) := by
  let c : ℝ := primePartitionConst
  let α : ℝ := (1 - ε) * c
  have hc_pos : 0 < c := primePartitionConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
  have hf''_neg : primeAuxFSecondDeriv (n : ℝ) < 0 := primeAuxFSecondDeriv_neg_of_one_le (by omega)
  have h_per_k : ∀ k ∈ Finset.Icc 1 M,
      (36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3)) *
          (primeAuxFSecondDeriv (n : ℝ) / (primeAuxFDeriv (n : ℝ)) ^ 4) *
          ((1 : ℝ) / (k : ℝ) ^ 2) ≤
        ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
          2 * c * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 * primeAuxFSecondDeriv (n : ℝ) *
            Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hk_le_log : (k : ℝ) ≤ Real.log n := (Nat.cast_le.mpr hk.2).trans hM_le
    let ηk : ℝ := (5 / 6 : ℝ) * c * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hηk_pos : 0 < ηk := mul_pos (mul_pos (mul_pos (by norm_num) hc_pos) hk_pos) hf'_pos
    have hηk_lt1 : ηk < 1 :=
      (by dsimp [ηk]; gcongr : ηk ≤ (5 / 6 : ℝ) * c * Real.log n * primeAuxFDeriv (n : ℝ)).trans_lt
        heta_max
    have hηk_le_δ : ηk ≤ α * (k : ℝ) * primeAuxFDeriv (n : ℝ) := by
      have h1e_ge56 : (5 / 6 : ℝ) ≤ 1 - ε := by linarith
      dsimp [ηk, α]; gcongr
    have hexp_nn : 0 ≤ Real.exp (-ηk) := (Real.exp_pos _).le
    have hexp_lt1 : Real.exp (-ηk) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hηk_pos)
    have h_pos_sum :
        (∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            (p : ℝ) ^ 3 * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
          ∑' m : ℕ, (m : ℝ) ^ 3 * (Real.exp (-ηk)) ^ m := by
      have h1 :
          (∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
              (p : ℝ) ^ 3 * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) ≤
            ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, (p : ℝ) ^ 3 * (Real.exp (-ηk)) ^ p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_; rw [← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (Nat.cast_nonneg _) 3)
        linarith only [mul_le_mul_of_nonneg_right hηk_le_δ (Nat.cast_nonneg (α := ℝ) p)]
      exact h1.trans ((summable_nat_pow_mul_pow 3 hexp_nn hexp_lt1).sum_le_tsum _
        fun m _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (pow_nonneg hexp_nn m))
    have h_tsum_bound : (∑' m : ℕ, (m : ℝ) ^ 3 * (Real.exp (-ηk)) ^ m) ≤ 18 / ηk ^ 4 := by
      have h1 : ∑' m : ℕ, (m : ℝ) ^ 3 * (Real.exp (-ηk)) ^ m ≤
          6 * (Real.exp (-ηk) / (1 - Real.exp (-ηk)) ^ 4) := by
        simpa [mul_div_assoc'] using tsum_nat_cube_mul_pow_le hexp_nn hexp_lt1
      exact h1.trans ((mul_le_mul_of_nonneg_left
        (exp_neg_div_one_sub_exp_neg_pow_four_le hηk_pos hηk_lt1) (by norm_num)).trans_eq (by ring))
    have h_sum_rew :
        (∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            2 * c * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 * primeAuxFSecondDeriv (n : ℝ) *
              Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ))) =
          (2 * c * (k : ℝ) ^ 2 * primeAuxFSecondDeriv (n : ℝ)) *
            ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
              (p : ℝ) ^ 3 * Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hcoeff_nonpos : 2 * c * (k : ℝ) ^ 2 * primeAuxFSecondDeriv (n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hf''_neg.le
    rw [h_sum_rew]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonpos_left (h_pos_sum.trans h_tsum_bound) hcoeff_nonpos)
    dsimp [ηk]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have hf'_ne : primeAuxFDeriv (n : ℝ) ≠ 0 := hf'_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp; ring
  have hcoeff_neg :
      (36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3)) *
        (primeAuxFSecondDeriv (n : ℝ) / (primeAuxFDeriv (n : ℝ)) ^ 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg hf''_neg.le (pow_nonneg hf'_pos.le 4))
  calc -(ε / 4) * (n : ℝ)
      ≤ -(36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3) * (Real.pi ^ 2 / 6) *
          (-primeAuxFSecondDeriv (n : ℝ) / ((primeAuxFDeriv (n : ℝ)) ^ 4 * (n : ℝ)))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_neg hc_dec_bd) hn_pos.le
    _ = (36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3)) *
          (primeAuxFSecondDeriv (n : ℝ) / (primeAuxFDeriv (n : ℝ)) ^ 4) * (Real.pi ^ 2 / 6) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hf'_ne : primeAuxFDeriv (n : ℝ) ≠ 0 := hf'_pos.ne'
        field_simp
    _ ≤ (36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3)) *
          (primeAuxFSecondDeriv (n : ℝ) / (primeAuxFDeriv (n : ℝ)) ^ 4) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonpos_left (sum_Icc_inv_sq_le_zeta_two M) hcoeff_neg
    _ = ∑ k ∈ Finset.Icc 1 M,
          (36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3)) *
            (primeAuxFSecondDeriv (n : ℝ) / (primeAuxFDeriv (n : ℝ)) ^ 4) *
            ((1 : ℝ) / (k : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
          2 * c * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 * primeAuxFSecondDeriv (n : ℝ) *
            Real.exp (-(α * (k : ℝ) * primeAuxFDeriv (n : ℝ)) * (p : ℝ)) :=
        Finset.sum_le_sum h_per_k

private lemma eventually_lower_b_arg :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 8 : ℝ) ≤
        (primePartitionConst * primeAuxFDeriv (n : ℝ) / 2) * (n : ℝ) ^ (3 / 4 : ℝ) := by
  let c : ℝ := primePartitionConst
  have hc_pos : 0 < c := primePartitionConst_pos
  have h10_div : Tendsto (fun n : ℕ ↦ Real.log (10 * (n : ℝ)) / (10 * (n : ℝ)) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hthresh : (0 : ℝ) < (c / 8) ^ 2 / (10 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  filter_upwards [eventually_ge_atTop 1, h10_div.eventually (Iic_mem_nhds hthresh)]
    with n hn hle
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog10_gt2 : 2 < Real.log (10 * (n : ℝ)) := two_lt_log_ten_mul hn
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hn14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hsqrt_log_le : Real.sqrt (Real.log (10 * (n : ℝ))) ≤ (c / 8) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have h1 : Real.log (10 * (n : ℝ)) / ((10 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        (c / 8) ^ 2 / (10 : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 10) hn_pos.le] using mem_Iic.mp hle
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos h10_pos hn14_pos).le
    have h3 : Real.log (10 * (n : ℝ)) ≤ (c / 8) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      refine (le_of_eq ?_).trans (h2.trans_eq ?_)
      · field_simp [h10_pos.ne', hn14_pos.ne']
      · field_simp [h10_pos.ne']
    refine h3.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
  have hnum_ge : (1 / 2 : ℝ) ≤ 1 - 1 / Real.log (10 * (n : ℝ)) := by
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num) hlog10_gt2.le]
  have hden_le : 2 * Real.sqrt ((n : ℝ) * Real.log (10 * (n : ℝ))) ≤
      2 * (Real.sqrt (n : ℝ) * ((c / 8) * (n : ℝ) ^ (1 / 8 : ℝ))) := by
    rw [Real.sqrt_mul hn_pos.le]; gcongr
  have hf'_ge : (1 / 2 : ℝ) / (2 * (Real.sqrt (n : ℝ) * ((c / 8) * (n : ℝ) ^ (1 / 8 : ℝ)))) ≤
      primeAuxFDeriv (n : ℝ) := by
    rw [primeAuxFDeriv_def]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le).trans
      (div_le_div_of_nonneg_right hnum_ge (by positivity))
  have hmul :
      (c * ((1 / 2 : ℝ) / (2 * (Real.sqrt (n : ℝ) * ((c / 8) * (n : ℝ) ^ (1 / 8 : ℝ)))) / 2)) *
          (n : ℝ) ^ (3 / 4 : ℝ) ≤
        (c * primeAuxFDeriv (n : ℝ) / 2) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hf'_ge (by norm_num : (0 : ℝ) ≤ 2)) hc_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (3 / 4 : ℝ))
    simpa only [mul_div_assoc] using h2
  refine le_trans (le_of_eq ?_) hmul
  dsimp [c]; rw [Real.sqrt_eq_rpow]
  have hnr12_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hnr18_ne : (n : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hc_ne : primePartitionConst ≠ 0 := hc_pos.ne'
  have hrpow : (n : ℝ) ^ (3 / 4 : ℝ) =
      (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
  rw [hrpow]; field_simp; ring

private lemma prime_lower_step_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 12) :
    ∃ n₀ : ℕ, 100 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let M : ℕ := Nat.floor (Real.log n)
      let P : ℕ := Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))
      2 ≤ M ∧ 2 ≤ P ∧ P ≤ n ∧ (P : ℝ) * (M : ℝ) ≤ (n : ℝ) / 10 ∧
        (n : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            (p : ℝ) *
              Real.exp (-((1 - ε) * primePartitionConst * (k : ℝ) * primeAuxFDeriv (n : ℝ)) *
                (p : ℝ)) *
              (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
                primeAuxFSecondDeriv (n : ℝ)) := by
  let c : ℝ := primePartitionConst
  have hc_pos : 0 < c := primePartitionConst_pos
  let α : ℝ := (1 - ε) * c
  have hα_pos : 0 < α := mul_pos (by linarith) hc_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_le_primeExpWeightSum (ε := ε / 4) (by positivity)
  have h_delta_lim : Tendsto (fun n : ℕ ↦ α * Real.log n * primeAuxFDeriv (n : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_scaled_rpow_log_mul_primeAuxFDeriv hα_pos 1
  have h_eta_lim : Tendsto (fun n : ℕ ↦ (5 / 6 : ℝ) * c * Real.log n * primeAuxFDeriv (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_scaled_rpow_log_mul_primeAuxFDeriv (mul_pos (by norm_num) hc_pos) 1
  have h_log_lim : Tendsto (fun n : ℕ ↦ (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) /
      ((n : ℝ) * Real.log (1 / (α * primeAuxFDeriv (n : ℝ))))) atTop (𝓝 8) := by
    simpa only [pow_zero, mul_one] using tendsto_primeAuxFDeriv_inv_sq_div_mul_log hα_pos 0
  have h_b_decay :
      Tendsto (fun n : ℕ ↦
        (160 / c ^ 2) * (n : ℝ) ^ (3 : ℝ) * Real.exp (-((n : ℝ) ^ (1 / 8 : ℝ)))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 24 1 one_pos).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop)).const_mul (160 / c ^ 2)
    rw [mul_zero] at h0
    refine h0.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num [one_mul, mul_assoc]
  let C_c : ℝ := 36 * (6 : ℝ) ^ 4 / (5 ^ 4 * c ^ 3) * (Real.pi ^ 2 / 6)
  have h_c_decay :
      Tendsto (fun n : ℕ ↦
        C_c * (-primeAuxFSecondDeriv (n : ℝ) / ((primeAuxFDeriv (n : ℝ)) ^ 4 * (n : ℝ))))
        atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_primeAuxFSecondDeriv_div_pow_four_mul.neg).const_mul C_c
  have h_fderiv_small : ∀ᶠ n : ℕ in atTop, c * primeAuxFDeriv (n : ℝ) / 2 < 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ c * primeAuxFDeriv (n : ℝ) / 2) atTop (𝓝 0) :=
      (tendsto_scaled_rpow_log_mul_primeAuxFDeriv (half_pos hc_pos) 0).congr fun n ↦ by
        rw [pow_zero, mul_one]; ring
    exact h0.eventually (Iio_mem_nhds (by norm_num))
  have h_ev : ∀ᶠ n : ℕ in atTop, 100 ≤ n ∧
      (let M : ℕ := Nat.floor (Real.log n)
       let P : ℕ := Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))
       2 ≤ M ∧ 2 ≤ P ∧ P ≤ n ∧ (P : ℝ) * (M : ℝ) ≤ (n : ℝ) / 10 ∧
         (n : ℝ) ≤
           ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
             (p : ℝ) * Real.exp (-((1 - ε) * primePartitionConst * (k : ℝ) *
               primeAuxFDeriv (n : ℝ)) * (p : ℝ)) *
               (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
                 primeAuxFSecondDeriv (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 100, tendsto_log_nat_atTop.eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)),
      h_delta_lim.eventually (Iio_mem_nhds (lt_min hδ₀_pos one_pos)),
      h_eta_lim.eventually (Iio_mem_nhds one_pos), h_fderiv_small,
      h_log_lim.eventually (Ici_mem_nhds (by linarith : 8 * (1 - ε / 4) < 8)),
      (tendsto_sum_Icc_inv_sq.comp (tendsto_nat_floor_atTop.comp
        tendsto_log_nat_atTop)).eventually (Ici_mem_nhds
        (by nlinarith [sq_pos_of_pos Real.pi_pos, hε0] :
          (1 - ε / 4) * (Real.pi ^ 2 / 6) < Real.pi ^ 2 / 6)),
      tendsto_primeAuxFDeriv_sq_inv_div.eventually (Iic_mem_nhds (by norm_num : (4 : ℝ) < 5)),
      eventually_lower_b_arg,
      h_b_decay.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4)),
      h_c_decay.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 4))]
      with n hn100 hlog2 hr34_ge2 hprod_le hdelta_max heta_max hf'_half hlog_inv_bd hzeta_bd
        hf'_sq_le5 hb_arg_bd hb_dec_bd hc_dec_bd
    dsimp only [Function.comp_apply] at hr34_ge2 hprod_le hzeta_bd
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hf'_pos : 0 < primeAuxFDeriv (n : ℝ) := primeAuxFDeriv_pos_of_one_le (by omega)
    have hr34_le_n : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        (by norm_num)).trans_eq (Real.rpow_one _)
    have hprod_bd : (n : ℝ) ^ (3 / 4 : ℝ) * Real.log n ≤ (n : ℝ) / 10 := by
      have hn_eq : (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hdiv : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
        nth_rw 1 [hn_eq]; exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hn_pos _).ne'
      have hmul := mul_le_mul_of_nonneg_right (mem_Iic.mp hprod_le) hn_pos.le
      refine le_trans (le_of_eq ?_) (hmul.trans_eq (by ring)); rw [← hdiv]; ring
    have hf'_sq_bd : (primeAuxFDeriv (n : ℝ)) ^ (-2 : ℤ) ≤ 5 * (n : ℝ) * Real.log n := by
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hmul := mul_le_mul_of_nonneg_right (mem_Iic.mp hf'_sq_le5) (mul_pos hn_pos hlog_pos).le
      refine le_trans (le_of_eq ?_) (hmul.trans_eq (by ring))
      rw [div_mul_cancel₀ _ (mul_pos hn_pos hlog_pos).ne']
    let M : ℕ := Nat.floor (Real.log n)
    let P : ℕ := Nat.floor ((n : ℝ) ^ (3 / 4 : ℝ))
    have hPn : P ≤ n := Nat.floor_le_of_le (by exact_mod_cast hr34_le_n)
    have hM_le : (M : ℝ) ≤ Real.log n := Nat.floor_le (by linarith)
    have hPM : (P : ℝ) * (M : ℝ) ≤ (n : ℝ) / 10 :=
      (mul_le_mul (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)) hM_le
        (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)).trans hprod_bd
    refine ⟨hn100, Nat.le_floor hlog2, Nat.le_floor hr34_ge2, hPn, hPM, ?_⟩
    let δ : ℕ → ℝ := fun k ↦ α * (k : ℝ) * primeAuxFDeriv (n : ℝ)
    have hsplit :
        (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            (p : ℝ) * Real.exp (-(δ k) * (p : ℝ)) *
              (1 + 2 * c * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 * primeAuxFSecondDeriv (n : ℝ))) =
          (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
              (p : ℝ) * Real.exp (-(δ k) * (p : ℝ))) +
            (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
              2 * c * (k : ℝ) ^ 2 * (p : ℝ) ^ 3 * primeAuxFSecondDeriv (n : ℝ) *
                Real.exp (-(δ k) * (p : ℝ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    have h_tail_split :
        (∑ k ∈ Finset.Icc 1 M, primeExpWeightSum (δ k)) -
            (∑ k ∈ Finset.Icc 1 M, ∑' j : ℕ,
              ((j + (P + 1) : ℕ) : ℝ) * Real.exp (-(δ k) * (j + (P + 1) : ℕ))) ≤
          ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            (p : ℝ) * Real.exp (-(δ k) * (p : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact primeExpWeightSum_sub_tail_le_sum_primes P
        (mul_pos (mul_pos hα_pos (Nat.cast_pos.mpr hk.1)) hf'_pos)
    have hA :=
      prime_lower_A_bound hε0 hε1 hδ₀ (by omega) hM_le hdelta_max hlog_inv_bd hzeta_bd
    have hB := prime_lower_B_bound hε1 (by omega) rfl hM_le hr34_ge2 hr34_le_n hf'_half hf'_sq_bd
      hb_arg_bd hb_dec_bd
    have hC := prime_lower_C_bound (P := P) hε1 (by omega) hM_le heta_max hc_dec_bd
    rw [hsplit]; linarith only [h_tail_split, hA, hB, hC]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h_ev
  exact ⟨n₀, (hn₀ n₀ le_rfl).1, fun n hn ↦ (hn₀ n hn).2⟩

private lemma prime_lower_ind_sub_sum {m M P : ℕ} (hm_pos : 0 < m) (hPm : P ≤ m)
    (hPM : (P : ℝ) * (M : ℝ) ≤ (m : ℝ) / 10) :
    (∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
        (p : ℝ) * (primePartitionCount (m - p * k) : ℝ)) ≤
      (m : ℝ) * (primePartitionCount m : ℝ) := by
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hrec : (m : ℝ) * (primePartitionCount m : ℝ) =
      ∑ p ∈ (Finset.Icc 2 m).filter Nat.Prime,
        (p : ℝ) * ∑ k ∈ Finset.Icc 1 (m / p), (primePartitionCount (m - p * k) : ℝ) := by
    exact_mod_cast primePartitionCount_recursion m
  rw [Finset.sum_comm, hrec]
  have h_inner :
      (∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 1 M, (p : ℝ) * (primePartitionCount (m - p * k) : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
          (p : ℝ) * ∑ k ∈ Finset.Icc 1 (m / p), (primePartitionCount (m - p * k) : ℝ) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hp; rw [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr ?_⟩
    have hpk_real : (p : ℝ) * (k : ℝ) ≤ (m : ℝ) / 10 :=
      (mul_le_mul (by exact_mod_cast hp.1.2) (by exact_mod_cast hk.2)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hPM
    have hle_m : (p * k : ℕ) ≤ m := by
      exact_mod_cast show (p : ℝ) * (k : ℝ) ≤ (m : ℝ) by linarith only [hpk_real, hm_real_pos]
    rwa [Nat.mul_comm]
  refine h_inner.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨hp.1.1, hp.1.2.trans hPm⟩, hp.2⟩)
    (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)))

private lemma prime_lower_taylor_exp {ε' : ℝ} (hε'0 : 0 < ε') (h1e'_nn : 0 ≤ 1 - ε')
    {m p k : ℕ} (hm100 : 100 < m) (hpk_le : ((p * k : ℕ) : ℝ) ≤ (m : ℝ) / 10)
    (hpk_le_m : p * k ≤ m) :
    Real.exp ((1 - ε') * primePartitionConst * primeAuxF m) *
        (Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) * primeAuxFDeriv (m : ℝ)) *
          (p : ℝ)) *
        (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
          primeAuxFSecondDeriv (m : ℝ))) ≤
      Real.exp ((1 - ε') * primePartitionConst * primeAuxF ((m - p * k : ℕ) : ℝ)) := by
  have htay := primeAuxF_sub_ge (by exact_mod_cast hm100 : (100 : ℝ) < m)
    (Nat.cast_nonneg _) hpk_le
  have hf''_neg : primeAuxFSecondDeriv (m : ℝ) < 0 := primeAuxFSecondDeriv_neg_of_one_le (by omega)
  have h_lin : 1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
      primeAuxFSecondDeriv (m : ℝ) ≤
      1 + (1 - ε') * primePartitionConst * ((p * k : ℕ) : ℝ) ^ 2 *
        primeAuxFSecondDeriv (m : ℝ) := by
    have hdiff := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith only [hε'0] : 0 ≤ 2 - (1 - ε')) primePartitionConst_pos.le)
      (sq_nonneg (k : ℝ))) (sq_nonneg (p : ℝ))) hf''_neg.le
    push_cast; linarith only [hdiff]
  have h1_le : 1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
      primeAuxFSecondDeriv (m : ℝ) ≤
      Real.exp ((1 - ε') * primePartitionConst * ((p * k : ℕ) : ℝ) ^ 2 *
        primeAuxFSecondDeriv (m : ℝ)) :=
    h_lin.trans ((Real.add_one_le_exp _).trans_eq' (by ring))
  have hmul :
      Real.exp ((1 - ε') * primePartitionConst * primeAuxF m) *
          (Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) * primeAuxFDeriv (m : ℝ)) *
            (p : ℝ)) *
          (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
            primeAuxFSecondDeriv (m : ℝ))) ≤
        Real.exp ((1 - ε') * primePartitionConst * primeAuxF m) *
          (Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) * primeAuxFDeriv (m : ℝ)) *
            (p : ℝ)) *
          Real.exp ((1 - ε') * primePartitionConst * ((p * k : ℕ) : ℝ) ^ 2 *
            primeAuxFSecondDeriv (m : ℝ))) := by gcongr
  refine hmul.trans ?_; rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  rw [Nat.cast_sub hpk_le_m]
  have hmul_tay := mul_le_mul_of_nonneg_left htay (mul_nonneg h1e'_nn primePartitionConst_pos.le)
  refine le_trans (le_of_eq ?_) hmul_tay; push_cast; ring

/-- **Inductive lower bound for the prime partition function** (Section 6, lines 604–647):
for every $\varepsilon > 0$, there exists $K > 0$ such that for all $n \neq 1$,
$K^{-1} \exp\bigl((1 - \varepsilon) c f(n)\bigr) \le pp(n)$. -/
theorem exists_le_primePartitionCount_exp {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 1 →
      (1 / K) * Real.exp ((1 - ε) * primePartitionConst * primeAuxF n) ≤
        (primePartitionCount n : ℝ) := by
  let ε' : ℝ := min ε (1 / 12)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 12 := min_le_right _ _
  have h1e'_pos : 0 < 1 - ε' := by linarith only [hε'1]
  obtain ⟨n₀, hn₀100, hstep⟩ := prime_lower_step_bound hε'0 hε'1
  let S : ℝ := ∑ i ∈ Finset.range (n₀ + 1), primeAuxF (i : ℝ)
  let K : ℝ := Real.exp ((1 - ε') * primePartitionConst * S)
  have hK_pos : 0 < K := Real.exp_pos _
  refine ⟨K, hK_pos, fun n hn1 ↦ ?_⟩
  have h_le_eps' :
      ∀ m : ℕ, m ≠ 1 →
        (1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m) ≤
          (primePartitionCount m : ℝ) := by
    intro m hm1
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm_le : m ≤ n₀
      · have hpp : (1 : ℝ) ≤ (primePartitionCount m : ℝ) := by
          exact_mod_cast one_le_primePartitionCount_of_ne_one m hm1
        have hmem : m ∈ Finset.range (n₀ + 1) := Finset.mem_range.mpr (by omega)
        have hS : primeAuxF (m : ℝ) ≤ S := Finset.single_le_sum
          (f := fun i : ℕ ↦ primeAuxF (i : ℝ)) (fun i _ ↦ primeAuxF_nonneg (i : ℝ)) hmem
        have hexp_le : Real.exp ((1 - ε') * primePartitionConst * primeAuxF m) ≤ K :=
          Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hS (mul_nonneg h1e'_pos.le primePartitionConst_pos.le))
        calc (1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)
            ≤ (1 / K) * K := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = 1 := one_div_mul_cancel hK_pos.ne'
          _ ≤ (primePartitionCount m : ℝ) := hpp
      · push Not at hm_le
        have hm100 : 100 < m := by omega
        have hm_pos : 0 < m := by omega
        have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        obtain ⟨_, _, hPm, hPM, hsum_ge⟩ := hstep m hm_le.le
        let M : ℕ := Nat.floor (Real.log m)
        let P : ℕ := Nat.floor ((m : ℝ) ^ (3 / 4 : ℝ))
        have h_ih_lower :
            ((1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)) *
                ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
                  (p : ℝ) *
                    Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) *
                      primeAuxFDeriv (m : ℝ)) * (p : ℝ)) *
                    (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
                      primeAuxFSecondDeriv (m : ℝ)) ≤
              ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
                (p : ℝ) * (primePartitionCount (m - p * k) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_Icc] at hp
          have hpk_pos : 0 < p * k := Nat.mul_pos (by omega) hk.1
          have hpk_real_le : ((p * k : ℕ) : ℝ) ≤ (m : ℝ) / 10 := by
            push_cast
            exact (mul_le_mul (by exact_mod_cast hp.1.2) (by exact_mod_cast hk.2)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hPM
          have hpk_le_div10 : p * k ≤ m / 10 := by
            have h1 : (p : ℝ) * (k : ℝ) * 10 ≤ (m : ℝ) := by
              push_cast at hpk_real_le; linarith only [hpk_real_le]
            exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr (by exact_mod_cast h1)
          have h_ih := ih (m - p * k) (Nat.sub_lt hm_pos hpk_pos) (by omega)
          have h_texp := prime_lower_taylor_exp hε'0 h1e'_pos.le hm100 hpk_real_le (by omega)
          have h1 :
              ((1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)) *
                  ((p : ℝ) *
                    Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) *
                      primeAuxFDeriv (m : ℝ)) * (p : ℝ)) *
                    (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
                      primeAuxFSecondDeriv (m : ℝ))) ≤
                (p : ℝ) * ((1 / K) * Real.exp ((1 - ε') * primePartitionConst *
                  primeAuxF ((m - p * k : ℕ) : ℝ))) := by
            have h2 := mul_le_mul_of_nonneg_left h_texp (by positivity : 0 ≤ (p : ℝ) * (1 / K))
            refine (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
          exact h1.trans (mul_le_mul_of_nonneg_left h_ih (Nat.cast_nonneg _))
        have h_mul_m :
            (m : ℝ) * ((1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)) ≤
              (m : ℝ) * (primePartitionCount m : ℝ) := by
          have hm1 : (m : ℝ) * ((1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)) ≤
              ((1 / K) * Real.exp ((1 - ε') * primePartitionConst * primeAuxF m)) *
                ∑ k ∈ Finset.Icc 1 M, ∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
                  (p : ℝ) * Real.exp (-((1 - ε') * primePartitionConst * (k : ℝ) *
                    primeAuxFDeriv (m : ℝ)) * (p : ℝ)) *
                    (1 + 2 * primePartitionConst * (k : ℝ) ^ 2 * (p : ℝ) ^ 2 *
                      primeAuxFSecondDeriv (m : ℝ)) :=
            (mul_le_mul_of_nonneg_left hsum_ge (by positivity)).trans_eq' (mul_comm _ _)
          exact (hm1.trans h_ih_lower).trans (prime_lower_ind_sub_sum hm_pos hPm hPM)
        exact le_of_mul_le_mul_left h_mul_m hm_real_pos
  have hexp_eps :
      Real.exp ((1 - ε) * primePartitionConst * primeAuxF n) ≤
        Real.exp ((1 - ε') * primePartitionConst * primeAuxF n) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn := mul_nonneg primePartitionConst_pos.le (primeAuxF_nonneg (n : ℝ))
    nlinarith only [hnn, min_le_left ε (1 / 12)]
  exact (mul_le_mul_of_nonneg_left hexp_eps (by positivity)).trans (h_le_eps' n hn1)

/-! ### Main Asymptotic Equivalences -/

/-- **Prime partition logarithmic asymptotic in terms of `primeAuxF`**:
$\log pp(n) \sim \frac{2\pi}{\sqrt{3}} \sqrt{n / \log(10n)}$ as $n \to \infty$. -/
theorem log_primePartitionCount_isEquivalent_auxF :
    (fun n : ℕ ↦ Real.log (primePartitionCount n)) ~[atTop]
      fun n : ℕ ↦ primePartitionConst * primeAuxF n := by
  have hc_pos : 0 < primePartitionConst := primePartitionConst_pos
  have hne : ∀ᶠ n : ℕ in atTop, primePartitionConst * primeAuxF n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_pos hc_pos (primeAuxF_pos_of_one_le hn)).ne'
  rw [isEquivalent_iff_tendsto_one hne, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_primePartitionCount_le_exp hδ
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := exists_le_primePartitionCount_exp hδ
  have h_aux_tend := tendsto_primeAuxF_atTop.const_mul_atTop hc_pos
  have h_err₁ := (tendsto_const_nhds (x := |Real.log K₁|)).div_atTop h_aux_tend
  have h_err₂ := (tendsto_const_nhds (x := |Real.log K₂|)).div_atTop h_aux_tend
  filter_upwards [eventually_ge_atTop 2, h_err₁.eventually (Iio_mem_nhds hδ),
    h_err₂.eventually (Iio_mem_nhds hδ)] with n hn hsm₁ hsm₂
  have hne1 : n ≠ 1 := by omega
  have hden_pos : 0 < primePartitionConst * primeAuxF n :=
    mul_pos hc_pos (primeAuxF_pos_of_one_le (by omega))
  have hpp_pos : (0 : ℝ) < (primePartitionCount n : ℝ) := by
    exact_mod_cast one_le_primePartitionCount_of_ne_one n hne1
  have hup := Real.log_le_log hpp_pos (hK₁ n)
  rw [Real.log_mul hK₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hup
  have hlo := Real.log_le_log (by positivity) (hK₂ n hne1)
  rw [Real.log_mul (one_div_pos.mpr hK₂_pos).ne' (Real.exp_pos _).ne', one_div,
    Real.log_inv, Real.log_exp] at hlo
  have hdiv_up : Real.log (primePartitionCount n) / (primePartitionConst * primeAuxF n) ≤
      (1 + δ) + |Real.log K₁| / (primePartitionConst * primeAuxF n) := by
    rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
    linarith only [hup, le_abs_self (Real.log K₁)]
  have hdiv_lo : (1 - δ) - |Real.log K₂| / (primePartitionConst * primeAuxF n) ≤
      Real.log (primePartitionCount n) / (primePartitionConst * primeAuxF n) := by
    rw [le_div_iff₀ hden_pos, sub_mul, div_mul_cancel₀ _ hden_pos.ne']
    linarith only [hlo, le_abs_self (Real.log K₂)]
  rw [Real.dist_eq, abs_lt]
  dsimp only [Pi.div_apply]
  constructor <;>
    linarith only [hdiv_up, hdiv_lo, mem_Iio.mp hsm₁, mem_Iio.mp hsm₂, show δ = ε / 2 from rfl]

/-- **Prime partition asymptotic**:
$\log pp(n) \sim 2\pi \sqrt{\frac{n}{3\log n}}$ as $n \to \infty$. -/
theorem log_primePartitionCount_isEquivalent :
    (fun n : ℕ ↦ Real.log (primePartitionCount n)) ~[atTop]
      fun n : ℕ ↦ 2 * Real.pi * Real.sqrt ((n : ℝ) / (3 * Real.log n)) := by
  refine log_primePartitionCount_isEquivalent_auxF.trans ?_
  have h_log_div : Tendsto (fun n : ℕ ↦ Real.log n / Real.log (10 * (n : ℝ))) atTop (𝓝 1) := by
    simpa only [inv_one, one_div, inv_div] using tendsto_log_ten_mul_div_log.inv₀ one_ne_zero
  have h_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n / Real.log (10 * (n : ℝ))))
      atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 1).comp h_log_div
  refine isEquivalent_of_tendsto_one (h_sqrt.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog10_pos : 0 < Real.log (10 * (n : ℝ)) := by
    linarith [two_lt_log_ten_mul (by omega : 1 ≤ n)]
  dsimp only [Pi.div_apply]
  rw [primeAuxF_of_ne_zero hn_pos.ne', primePartitionConst_def,
    Real.sqrt_div hn_pos.le _, Real.sqrt_div hn_pos.le _, Real.sqrt_mul (by norm_num),
    Real.sqrt_div hlog_pos.le _]
  field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
    (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hlog_pos).ne',
    (Real.sqrt_pos.mpr hlog10_pos).ne']


end Papers.arxiv_2606_06068
