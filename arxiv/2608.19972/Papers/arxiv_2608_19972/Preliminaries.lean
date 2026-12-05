module

/- Source paper attribution (adapted work):
   Adapted from: Aimin Guo, "Exceptional sets for compositions involving Euler's
   function, the sum-of-divisors function and Dedekind's function", arXiv:2608.19972,
   https://arxiv.org/abs/2608.19972. Copyright (c) 2026 Aimin Guo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic
public import Papers.arxiv_2608_19972.Defs

import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
import PaperLib.NumberTheory.EulerProduct.PositiveMertensProduct
import PaperLib.NumberTheory.Sieve.PrimeAvoidance
import Papers.arxiv_2608_19972.SmallPrimeDivisibility

/-!
# Analytic and Sieve Preliminaries for Exceptional Sets

This module develops the prime-product, sieve, prime-counting, small-prime-power divisibility,
and second-moment preliminaries used in the proofs of the main exceptional-set bounds for
compositions involving Euler's totient function `Nat.totient`, the sum-of-divisors function
`ArithmeticFunction.sigma 1`, and Dedekind's function `ArithmeticFunction.dedekindPsi`.

## Main declarations

- `Papers.arxiv_2608_19972.six_mul_exp_eulerMascheroniConstant_div_pi_sq_gt_one`,
  `Papers.arxiv_2608_19972.sieve1_log_prod_one_add_inv`,
  `Papers.arxiv_2608_19972.eventually_log_lt_prod_one_add_inv`,
  `Papers.arxiv_2608_19972.sieve1_log_lt_prod_one_add_inv`: positive-sign Mertens product
  asymptotics `∏_{p ≤ x} (1 + 1 / p) ~ (6 * exp γ / π^2) * log x` and the strict lower bound
  `> log x`.
- `Papers.arxiv_2608_19972.eventually_prod_prime_lt_one_sub_inv_lt_inv_log`,
  `Papers.arxiv_2608_19972.exists_prod_prime_lt_one_sub_inv_lt_inv_log`: Mertens third theorem
  bound `∏_{p < y} (1 - 1 / p) < 1 / log y` for sufficiently large `y`.
- `Papers.arxiv_2608_19972.sieve_lemma`, `Papers.arxiv_2608_19972.sieve_lemma_natCard`:
  Pollack–Pomerance prime-avoidance sieve estimate uniformly over prime sets `K`.
- `Papers.arxiv_2608_19972.siegel_walfisz_pi`: unconditional Siegel–Walfisz theorem for primes in
  arithmetic progressions.
- `Papers.arxiv_2608_19972.nonDivPsiCount_bound`, `Papers.arxiv_2608_19972.nonDivSigmaCount_bound`:
  Dixit–Bhattacharjee bounds for `nonDivPsiCount` (`T_p(x)`) and `nonDivSigmaCount` (`S_p(x)`).
- `Papers.arxiv_2608_19972.div_lemma`, `Papers.arxiv_2608_19972.div_lemma1`,
  `Papers.arxiv_2608_19972.tendsto_smallDivisorThreshold_atTop`,
  `Papers.arxiv_2608_19972.tendsto_log_smallDivisorThreshold_div_iterLog_three`,
  `Papers.arxiv_2608_19972.eventually_half_iterLog_three_le_log_smallDivisorThreshold`: uniform
  small-prime-power divisibility outside `O(x / (log₃ x)^2)` exceptions and asymptotics of
  `y_x = c * (log₂ x / log₃ x)`.
- `Papers.arxiv_2608_19972.second_moment_sigma_one_le`,
  `Papers.arxiv_2608_19972.second_moment_dedekindPsi_le`,
  `Papers.arxiv_2608_19972.second_moment_dedekindPsi_isBigO`,
  `Papers.arxiv_2608_19972.second_moment_sigma_one_isBigO`: linear-growth second-moment bounds for
  `ψ(n) / n` and `σ(n) / n`.
- `Papers.arxiv_2608_19972.sum_Icc_two_dedekindPsi_div_sq`,
  `Papers.arxiv_2608_19972.sum_Icc_two_sigma_one_div_sq`,
  `Papers.arxiv_2608_19972.prod_primesLE_five_one_add_inv_gt_log`,
  `Papers.arxiv_2608_19972.prod_primesBelow_five_one_sub_inv_lt_inv_log`,
  `Papers.arxiv_2608_19972.nonDivPsiCount_two_eight`,
  `Papers.arxiv_2608_19972.nonDivSigmaCount_two_eight`:
  concrete non-vacuity evaluations and boundary witnesses.

## Source correspondence

- `main.tex` (`arXiv:2608.19972`):
  - Section 2 (`\label{sieve1-lemma}`):
    `six_mul_exp_eulerMascheroniConstant_div_pi_sq_gt_one`, `sieve1_log_prod_one_add_inv`,
    `eventually_log_lt_prod_one_add_inv`, `sieve1_log_lt_prod_one_add_inv`.
  - Section 2 (`\label{sieve-lemma}`): `sieve_lemma`, `sieve_lemma_natCard`.
  - Section 2 (`\label{siegel}`): `siegel_walfisz_pi`.
  - Section 2 (`\label{main1-lemma}`): `nonDivPsiCount_bound`.
  - Section 2 (`\label{div-lemma}`): `div_lemma`.
  - Section 2 (`\label{div-lemma1}`): `div_lemma1`.
  - Section 2 (`\label{lem:second-moments}`): `second_moment_sigma_one_le`,
    `second_moment_dedekindPsi_le`, `second_moment_dedekindPsi_isBigO`,
    `second_moment_sigma_one_isBigO`.
  - Sections 3–4 (lines 935–939, 1059–1072, 1127–1131, 1422–1425):
    `eventually_prod_prime_lt_one_sub_inv_lt_inv_log`,
    `exists_prod_prime_lt_one_sub_inv_lt_inv_log`, `tendsto_smallDivisorThreshold_atTop`,
    `tendsto_log_smallDivisorThreshold_div_iterLog_three`,
    `eventually_half_iterLog_three_le_log_smallDivisorThreshold`.
  - Section 5 (`S_p(x)`, lines 1646–1656): `nonDivSigmaCount_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2608_19972

open Asymptotics Filter Finset
open scoped Topology

/-! ### Product estimates over primes -/

section ProductEstimates

/-- Numerical inequality `1 < 6 * exp γ / π^2` for the leading constant in the positive-sign
Mertens product. -/
theorem six_mul_exp_eulerMascheroniConstant_div_pi_sq_gt_one :
    1 < 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 := by
  have hpi_sq : Real.pi ^ 2 < 9.87 := by
    have hpi1 : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hexp_half : (1.648 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  have hexp_g : Real.exp (1 / 2 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr Real.one_half_lt_eulerMascheroniConstant
  have hnum : Real.pi ^ 2 < 6 * Real.exp Real.eulerMascheroniConstant := by linarith
  exact (one_lt_div (sq_pos_of_pos Real.pi_pos)).mpr hnum

/-- Logarithmic positive-sign Mertens asymptotic:
`log (∏_{p ≤ ⌊x⌋₊} (1 + 1 / p)) - log ((6 * exp γ / π^2) * log x) = o(1)` as `x → +∞`. -/
theorem sieve1_log_prod_one_add_inv :
    (fun x : ℝ ↦
        Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) -
          Real.log ((6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2) * Real.log x))
      =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  let c : ℝ := 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have htend_div :
      Tendsto (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) / Real.log x)
        atTop (𝓝 c) := by
    refine EulerProduct.tendsto_prod_prime_one_add_inv_div_log.congr fun x ↦ ?_
    rw [Nat.primesLE_eq_filter_Icc_one]
  have htend_log :
      Tendsto
        (fun x : ℝ ↦
          Real.log ((∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) / Real.log x) - Real.log c)
        atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log hc_pos.ne').tendsto.comp htend_div
    simpa [sub_self] using hlog.sub_const (Real.log c)
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Metric.tendsto_nhds.mp htend_log ε hε] with x hx1 hdist
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ)) :=
    Finset.prod_pos fun p _ ↦ by positivity
  have heq :
      Real.log (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) - Real.log (c * Real.log x) =
        Real.log ((∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) / Real.log x) - Real.log c := by
    rw [Real.log_div hprod_pos.ne' hlogx_pos.ne', Real.log_mul hc_pos.ne' hlogx_pos.ne']
    ring
  rw [heq, norm_one, mul_one]
  simpa [Real.dist_eq] using hdist.le

/-- Eventually as `x → +∞`, `log x < ∏_{p ≤ ⌊x⌋₊} (1 + 1 / p)`. -/
theorem eventually_log_lt_prod_one_add_inv :
    ∀ᶠ x : ℝ in atTop, Real.log x < ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ)) := by
  let c : ℝ := 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2
  have htend_div :
      Tendsto (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) / Real.log x)
        atTop (𝓝 c) := by
    refine EulerProduct.tendsto_prod_prime_one_add_inv_div_log.congr fun x ↦ ?_
    rw [Nat.primesLE_eq_filter_Icc_one]
  have hev_gt :
      ∀ᶠ x : ℝ in atTop, 1 < (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ))) / Real.log x :=
    htend_div.eventually (lt_mem_nhds six_mul_exp_eulerMascheroniConstant_div_pi_sq_gt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_gt] with x hx1 hgt
  exact (one_lt_div (Real.log_pos hx1)).mp hgt

/-- Threshold form of the positive-sign Mertens lower bound: there exists `X₀ > 1` such that for
all `x ≥ X₀`, `log x < ∏_{p ≤ ⌊x⌋₊} (1 + 1 / p)`. -/
theorem sieve1_log_lt_prod_one_add_inv :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → Real.log x < ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + 1 / (p : ℝ)) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp eventually_log_lt_prod_one_add_inv
  refine ⟨max X₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right X₁ 2), fun x hx ↦ ?_⟩
  exact hX₁ x ((le_max_left X₁ 2).trans hx)

private lemma filter_Icc_one_sub_one_subset_primesBelow_ceil {y : ℝ} (hy : 1 ≤ y) :
    (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime ⊆ Nat.primesBelow ⌈y⌉₊ := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpI, hp_prime⟩
  have hp_le : (p : ℝ) ≤ y - 1 :=
    (Nat.le_floor_iff (sub_nonneg.mpr hy)).mp (Finset.mem_Icc.mp hpI).2
  exact Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr (by linarith), hp_prime⟩

private lemma tendsto_log_div_log_sub_one :
    Tendsto (fun y : ℝ ↦ Real.log y / Real.log (y - 1)) atTop (𝓝 1) := by
  have htend_sub : Tendsto (fun y : ℝ ↦ y - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have htend_ub : Tendsto (fun y : ℝ ↦ 1 + Real.log 2 / Real.log (y - 1)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun y : ℝ ↦ Real.log 2 / Real.log (y - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp htend_sub)
    simpa using tendsto_const_nhds.add hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
    have hy1 : 1 < y - 1 := by linarith
    have hlog_sub_pos : 0 < Real.log (y - 1) := Real.log_pos hy1
    have hlog_le : Real.log (y - 1) ≤ Real.log y :=
      Real.log_le_log (by linarith) (by linarith)
    exact (one_le_div hlog_sub_pos).mpr hlog_le
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
    have hy1_pos : 0 < y - 1 := by linarith
    have hy_pos : 0 < y := by linarith
    have hlog_sub_pos : 0 < Real.log (y - 1) := Real.log_pos (by linarith)
    have hratio_le : y / (y - 1) ≤ 2 := (div_le_iff₀ hy1_pos).mpr (by linarith)
    have hlog_ratio_le : Real.log (y / (y - 1)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos hy_pos hy1_pos) hratio_le
    have hlog_eq : Real.log y = Real.log (y - 1) + Real.log (y / (y - 1)) := by
      rw [← Real.log_mul hy1_pos.ne' (div_pos hy_pos hy1_pos).ne']
      congr 1
      field_simp [hy1_pos.ne']
    rw [hlog_eq, add_div, div_self hlog_sub_pos.ne']
    gcongr

/-- Eventually as `y → +∞`, `∏_{p < ⌈y⌉₊} (1 - 1 / p) < 1 / log y`. -/
theorem eventually_prod_prime_lt_one_sub_inv_lt_inv_log :
    ∀ᶠ y : ℝ in atTop, ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) < 1 / Real.log y := by
  have htend_sub : Tendsto (fun y : ℝ ↦ y - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have htend_mert :
      Tendsto
        (fun y : ℝ ↦
          (∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
            Real.log (y - 1))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.comp htend_sub
  have htend_prod :
      Tendsto
        (fun y : ℝ ↦
          (∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log y)
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have hmul := htend_mert.mul tendsto_log_div_log_sub_one
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with y hy
    have hlog_ne : Real.log (y - 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hlog_ne]
  have hexp_lt : Real.exp (-Real.eulerMascheroniConstant) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hev_lt :
      ∀ᶠ y : ℝ in atTop,
        (∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log y < 1 :=
    htend_prod.eventually (gt_mem_nhds hexp_lt)
  filter_upwards [eventually_gt_atTop (2 : ℝ), hev_lt] with y hy2 hlt
  have hy1 : 1 ≤ y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hsub := filter_Icc_one_sub_one_subset_primesBelow_ceil hy1
  have hprod_le :
      ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) ≤
        ∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_sdiff hsub]
    have hterm : ∀ p ∈ Nat.primesBelow ⌈y⌉₊, 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
      intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      exact ⟨sub_nonneg.mpr ((div_le_one hp_pos).mpr hp1),
        by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]⟩
    have htail_le :
        ∏ p ∈ Nat.primesBelow ⌈y⌉₊ \ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime,
            (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp ↦ (hterm p (Finset.sdiff_subset hp)).1)
        (fun p hp ↦ (hterm p (Finset.sdiff_subset hp)).2)
    have hhead_nn :
        0 ≤ ∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp ↦ (hterm p (hsub hp)).1
    calc
      (∏ p ∈ Nat.primesBelow ⌈y⌉₊ \ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime,
            (1 - 1 / (p : ℝ))) *
          ∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
          ≤ 1 * ∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right htail_le hhead_nn
      _ = ∏ p ∈ (Finset.Icc 1 ⌊y - 1⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := one_mul _
  have hmul_lt :
      (∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ))) * Real.log y < 1 :=
    (mul_le_mul_of_nonneg_right hprod_le hlog_pos.le).trans_lt hlt
  exact (lt_div_iff₀ hlog_pos).mpr hmul_lt

/-- Threshold form of Mertens' third theorem upper bound: there exists `Y₀ > 1` such that for all
`y ≥ Y₀`, `∏_{p < ⌈y⌉₊} (1 - 1 / p) < 1 / log y`. -/
theorem exists_prod_prime_lt_one_sub_inv_lt_inv_log :
    ∃ Y₀ : ℝ, 1 < Y₀ ∧
      ∀ y : ℝ, Y₀ ≤ y → ∏ p ∈ Nat.primesBelow ⌈y⌉₊, (1 - 1 / (p : ℝ)) < 1 / Real.log y := by
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp eventually_prod_prime_lt_one_sub_inv_lt_inv_log
  refine ⟨max Y₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right Y₁ 2), fun y hy ↦ ?_⟩
  exact hY₁ y ((le_max_left Y₁ 2).trans hy)

end ProductEstimates

/-! ### Prime-avoidance sieve and Siegel–Walfisz theorem -/

section SieveAndPrimesInProgressions

/-- Pollack–Pomerance prime-avoidance sieve estimate: uniformly over all sets of primes `K` and
`x > 1`, the proportion of integers `n ∈ [1, ⌊x⌋₊]` divisible by no prime in `K` is bounded by
`C * exp (-∑_{p ≤ ⌊x⌋₊, p ∈ K} 1 / p)`. -/
theorem sieve_lemma :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set ℕ), (∀ p ∈ K, p.Prime) →
      ∀ [DecidablePred fun n : ℕ ↦ ∀ p ∈ K, ¬ p ∣ n] {x : ℝ}, 1 < x →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ p ∈ K, ¬ p ∣ n)).card : ℝ) / x ≤
          C * Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) :=
  Nat.exists_card_filter_Icc_not_dvd_proportion_le

/-- `DecidablePred`-free `Nat.card` form of `sieve_lemma`. -/
theorem sieve_lemma_natCard :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set ℕ), (∀ p ∈ K, p.Prime) → ∀ {x : ℝ}, 1 < x →
      (Nat.card {n : ℕ // n ∈ Finset.Icc 1 ⌊x⌋₊ ∧ ∀ p ∈ K, ¬ p ∣ n} : ℝ) / x ≤
        C * Real.exp (-∑ p ∈ Nat.primesLE ⌊x⌋₊, K.indicator (fun p ↦ (1 : ℝ) / (p : ℝ)) p) := by
  refine ⟨25 * Real.exp 24, by positivity, fun K hK x hx ↦ ?_⟩
  exact (div_le_iff₀ (zero_lt_one.trans hx)).mpr
    ((Nat.natCard_Icc_not_dvd_le K hK hx.le).trans_eq (by ring))

/-- Unconditional Siegel–Walfisz theorem for primes in arithmetic progressions: there exists an
absolute constant `c₃ > 0` such that for any `B > 0`, `x ≥ 2`, `1 ≤ q ≤ (log x)^B`, and `b`
coprime to `q`, `|π(x; q, b) - li(x) / φ(q)| ≤ C * x * exp (-c₃ * √(log x))`. -/
theorem siegel_walfisz_pi :
    ∃ c₃ > 0, ∀ (B : ℝ), 0 < B → ∃ C > 0, ∀ (x : ℝ), 2 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ B →
      ∀ (b : ℤ), IsCoprime b (q : ℤ) →
        |(Nat.primeCountingMod x q b : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)| ≤
          C * x * Real.exp (-c₃ * Real.sqrt (Real.log x)) :=
  Nat.exists_abs_primeCountingMod_sub_logIntegral_le

end SieveAndPrimesInProgressions

/-! ### Prime non-divisibility counts -/

section NonDivisibilityCounts

/-- Dixit–Bhattacharjee upper bound for `nonDivPsiCount`: there exists an absolute constant
`C > 0` such that for every prime `p` and every `x ≥ exp p`,
`T_p(x) ≤ C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / (p - 1))`. -/
theorem nonDivPsiCount_bound :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (x : ℝ), Real.exp (p : ℝ) ≤ x →
      (nonDivPsiCount p x : ℝ) ≤
        C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / ((p : ℝ) - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_card_filter_not_dvd_dedekindPsi_le
  refine ⟨C, hC_pos, fun p hp x hx ↦ ?_⟩
  rw [nonDivPsiCount_def, iterLog_one, iterLog_two]
  exact hC p hp x hx

/-- Dixit–Bhattacharjee upper bound for `nonDivSigmaCount`: there exists an absolute constant
`C > 0` such that for every prime `p` and every `x ≥ exp p`,
`S_p(x) ≤ C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / (p - 1))`. -/
theorem nonDivSigmaCount_bound :
    ∃ C > 0, ∀ (p : ℕ), p.Prime → ∀ (x : ℝ), Real.exp (p : ℝ) ≤ x →
      (nonDivSigmaCount p x : ℝ) ≤
        C * x * (iterLog 2 x / iterLog 1 x) ^ (1 / ((p : ℝ) - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_card_filter_not_dvd_sigma_one_le
  refine ⟨C, hC_pos, fun p hp x hx ↦ ?_⟩
  rw [nonDivSigmaCount_def, iterLog_one, iterLog_two]
  exact hC p hp x hx

end NonDivisibilityCounts

/-! ### Small-prime-power divisibility and threshold asymptotics -/

section SmallPrimeDivisibility

/-- Simultaneous small-prime-power divisibility of `φ(n)` and `ψ(n)`: there exist `c₁ > 0`,
`C > 0`, and `X₀ > exp (exp (exp 1))` such that for all `x ≥ X₀`, outside an exceptional finset
`E ⊆ Finset.Icc 1 ⌊x⌋₊` of cardinality `≤ C * (x / (iterLog 3 x)^2)`, every `n ∈ [1, ⌊x⌋₊] \ E`
satisfies `p ^ a ∣ n.totient` and `p ^ a ∣ ArithmeticFunction.dedekindPsi n` for every prime
power `p ^ a < c₁ * (iterLog 2 x / iterLog 3 x)`. -/
theorem div_lemma :
    ∃ c₁ > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (iterLog 3 x) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime → (p ^ a : ℝ) < c₁ * (iterLog 2 x / iterLog 3 x) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.dedekindPsi n := by
  obtain ⟨c₁, hc₁, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_and_dedekindPsi_le
  refine ⟨c₁, hc₁, C, hC, X₀, hX₀, fun x hx ↦ ?_⟩
  obtain ⟨E, hEs, hEc, hEd⟩ := hmain x hx
  refine ⟨E, hEs, ?_, ?_⟩
  · rw [iterLog_three]
    exact hEc
  · intro n hnI hnE p a hp hpa
    rw [iterLog_two, iterLog_three] at hpa
    exact hEd n hnI hnE p a hp hpa

/-- Simultaneous small-prime-power divisibility of `φ(n)` and `σ(n)`: there exist `c₂ > 0`,
`C > 0`, and `X₀ > exp (exp (exp 1))` such that for all `x ≥ X₀`, outside an exceptional finset
`E ⊆ Finset.Icc 1 ⌊x⌋₊` of cardinality `≤ C * (x / (iterLog 3 x)^2)`, every `n ∈ [1, ⌊x⌋₊] \ E`
satisfies `p ^ a ∣ n.totient` and `p ^ a ∣ ArithmeticFunction.sigma 1 n` for every prime power
`p ^ a < c₂ * (iterLog 2 x / iterLog 3 x)`. -/
theorem div_lemma1 :
    ∃ c₂ > 0, ∃ C > 0, ∃ X₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) < X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        ∃ E ⊆ Finset.Icc 1 ⌊x⌋₊,
          (E.card : ℝ) ≤ C * (x / (iterLog 3 x) ^ 2) ∧
          ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, n ∉ E →
            ∀ (p a : ℕ), p.Prime → (p ^ a : ℝ) < c₂ * (iterLog 2 x / iterLog 3 x) →
              p ^ a ∣ n.totient ∧ p ^ a ∣ ArithmeticFunction.sigma 1 n := by
  obtain ⟨c₂, hc₂, C, hC, X₀, hX₀, hmain⟩ :=
    exists_finset_card_Icc_not_primePow_dvd_totient_and_sigma_one_le
  refine ⟨c₂, hc₂, C, hC, X₀, hX₀, fun x hx ↦ ?_⟩
  obtain ⟨E, hEs, hEc, hEd⟩ := hmain x hx
  refine ⟨E, hEs, ?_, ?_⟩
  · rw [iterLog_three]
    exact hEc
  · intro n hnI hnE p a hp hpa
    rw [iterLog_two, iterLog_three] at hpa
    exact hEd n hnI hnE p a hp hpa

private lemma tendsto_log_div_self_zero :
    Tendsto (fun v : ℝ ↦ Real.log v / v) atTop (𝓝 0) := by
  have htend_ub : Tendsto (fun v : ℝ ↦ 2 / Real.sqrt v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    exact div_nonneg (Real.log_nonneg hv) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have hv_pos : 0 < v := by linarith
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
    have hlog_sqrt : Real.log (Real.sqrt v) ≤ Real.sqrt v :=
      (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
    have hlog_v : Real.log v = 2 * Real.log (Real.sqrt v) := by
      have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
      calc
        Real.log v = Real.log (Real.sqrt v ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt v) := by rw [Real.log_pow]; norm_num
    have hle : Real.log v ≤ 2 * Real.sqrt v := by linarith
    calc
      Real.log v / v ≤ (2 * Real.sqrt v) / v := div_le_div_of_nonneg_right hle hv_pos.le
      _ = (2 * Real.sqrt v) / (Real.sqrt v ^ 2) := by rw [Real.sq_sqrt hv_pos.le]
      _ = 2 / Real.sqrt v := by
        field_simp [hsqrt_pos.ne']

private lemma exp_exp_one_lt_exp_exp_exp_one :
    Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) :=
  Real.exp_lt_exp.mpr
    (Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))

/-- Asymptotic ratio `log (c * (iterLog 2 x / iterLog 3 x)) / iterLog 3 x → 1` as `x → +∞`
for any `c > 0`. -/
theorem tendsto_log_smallDivisorThreshold_div_iterLog_three {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c * (iterLog 2 x / iterLog 3 x)) / iterLog 3 x)
      atTop (𝓝 1) := by
  have ht3 : Tendsto (iterLog 3) atTop atTop := tendsto_iterLog_atTop 3
  have ht_const : Tendsto (fun x : ℝ ↦ Real.log c / iterLog 3 x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht3
  have ht_log : Tendsto (fun x : ℝ ↦ Real.log (iterLog 3 x) / iterLog 3 x) atTop (𝓝 0) :=
    tendsto_log_div_self_zero.comp ht3
  have ht_sum :
      Tendsto
        (fun x : ℝ ↦ 1 + Real.log c / iterLog 3 x - Real.log (iterLog 3 x) / iterLog 3 x)
        atTop (𝓝 (1 + 0 - 0)) :=
    (tendsto_const_nhds.add ht_const).sub ht_log
  rw [add_zero, sub_zero] at ht_sum
  refine ht_sum.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1)))] with x hx
  have h3_gt1 : 1 < iterLog 3 x := one_lt_iterLog_three_of_exp_exp_exp_lt hx
  have h3_pos : 0 < iterLog 3 x := by linarith
  have h2_gt1 : 1 < iterLog 2 x :=
    one_lt_iterLog_two_of_exp_exp_lt (exp_exp_one_lt_exp_exp_exp_one.trans hx)
  have h2_pos : 0 < iterLog 2 x := by linarith
  have hlog2_eq : Real.log (iterLog 2 x) = iterLog 3 x := by
    rw [iterLog_two, iterLog_three]
  rw [Real.log_mul hc.ne' (div_pos h2_pos h3_pos).ne', Real.log_div h2_pos.ne' h3_pos.ne',
    hlog2_eq]
  field_simp [h3_pos.ne']
  ring

/-- Eventually as `x → +∞`, `(1 / 2) * iterLog 3 x ≤ log (c * (iterLog 2 x / iterLog 3 x))` for
any `c > 0`. -/
theorem eventually_half_iterLog_three_le_log_smallDivisorThreshold {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      (1 / 2) * iterLog 3 x ≤ Real.log (c * (iterLog 2 x / iterLog 3 x)) := by
  have hev_ratio :
      ∀ᶠ x : ℝ in atTop,
        (1 / 2 : ℝ) < Real.log (c * (iterLog 2 x / iterLog 3 x)) / iterLog 3 x :=
    (tendsto_log_smallDivisorThreshold_div_iterLog_three hc).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards
    [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))), hev_ratio] with x hx hratio
  have h3_pos : 0 < iterLog 3 x := by linarith [one_lt_iterLog_three_of_exp_exp_exp_lt hx]
  exact ((le_div_iff₀ h3_pos).mp hratio.le)

/-- Divergence `c * (iterLog 2 x / iterLog 3 x) → +∞` as `x → +∞` for any `c > 0`. -/
theorem tendsto_smallDivisorThreshold_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * (iterLog 2 x / iterLog 3 x)) atTop atTop := by
  have ht_exp : Tendsto (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * iterLog 3 x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_iterLog_atTop 3).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  refine tendsto_atTop_mono' atTop ?_ ht_exp
  filter_upwards
    [eventually_gt_atTop (Real.exp (Real.exp (Real.exp 1))),
      eventually_half_iterLog_three_le_log_smallDivisorThreshold hc] with x hx hle
  have h3_pos : 0 < iterLog 3 x := by linarith [one_lt_iterLog_three_of_exp_exp_exp_lt hx]
  have h2_pos : 0 < iterLog 2 x :=
    lt_trans zero_lt_one
      (one_lt_iterLog_two_of_exp_exp_lt (exp_exp_one_lt_exp_exp_exp_one.trans hx))
  have hy_pos : 0 < c * (iterLog 2 x / iterLog 3 x) := mul_pos hc (div_pos h2_pos h3_pos)
  calc
    Real.exp ((1 / 2 : ℝ) * iterLog 3 x)
        ≤ Real.exp (Real.log (c * (iterLog 2 x / iterLog 3 x))) := Real.exp_le_exp.mpr hle
    _ = c * (iterLog 2 x / iterLog 3 x) := Real.exp_log hy_pos

end SmallPrimeDivisibility

/-! ### Second-moment bounds -/

section SecondMoments

/-- Linear-growth second-moment bound for `σ(n) / n`: there exists `Cσ > 0` such that for all
`x ≥ 1`, `∑_{1 ≤ n ≤ ⌊x⌋₊} (σ(n) / n)^2 ≤ Cσ * x`. -/
theorem second_moment_sigma_one_le :
    ∃ Cσ > 0, ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) ^ 2 ≤ Cσ * x := by
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := Nat.exists_const_sum_reciprocalDivisorSum_pow_le 2
  refine ⟨Cσ, hCσ_pos, fun x hx ↦ ?_⟩
  have hsum :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) ^ 2 =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Nat.reciprocalDivisorSum n ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [Nat.reciprocalDivisorSum_eq_sigma_div hn0]
  rw [hsum]
  exact hCσ x hx

/-- Linear-growth second-moment bound for `ψ(n) / n`: there exists `Cψ > 0` such that for all
`x ≥ 1`, `∑_{1 ≤ n ≤ ⌊x⌋₊} (ψ(n) / n)^2 ≤ Cψ * x`. -/
theorem second_moment_dedekindPsi_le :
    ∃ Cψ > 0, ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.dedekindPsi n : ℝ) / (n : ℝ)) ^ 2 ≤ Cψ * x := by
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := second_moment_sigma_one_le
  refine ⟨Cσ, hCσ_pos, fun x hx ↦ ?_⟩
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hCσ x hx)
  have hle :
      (ArithmeticFunction.dedekindPsi n : ℝ) / (n : ℝ) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (dedekindPsi_le_sigma_one n)) (Nat.cast_nonneg n)
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hle 2

/-- Big-O second-moment bound for `ψ(n) / n`:
`∑_{1 ≤ n ≤ ⌊x⌋₊} (ψ(n) / n)^2 = O(x)` as `x → +∞`. -/
theorem second_moment_dedekindPsi_isBigO :
    (fun x : ℝ ↦
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.dedekindPsi n : ℝ) / (n : ℝ)) ^ 2)
      =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨Cψ, _, hCψ⟩ := second_moment_dedekindPsi_le
  refine IsBigO.of_bound Cψ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum_nn :
      0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.dedekindPsi n : ℝ) / (n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact hCψ x hx

/-- Big-O second-moment bound for `σ(n) / n`:
`∑_{1 ≤ n ≤ ⌊x⌋₊} (σ(n) / n)^2 = O(x)` as `x → +∞`. -/
theorem second_moment_sigma_one_isBigO :
    (fun x : ℝ ↦
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) ^ 2)
      =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨Cσ, _, hCσ⟩ := second_moment_sigma_one_le
  refine IsBigO.of_bound Cσ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum_nn :
      0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg (zero_le_one.trans hx)]
  exact hCσ x hx

end SecondMoments

/-! ### Concrete sanity witnesses -/

section Witnesses

/-- Exact second-moment evaluation for `ArithmeticFunction.dedekindPsi` at `x = 2`:
`(ψ(1) / 1)^2 + (ψ(2) / 2)^2 = 1 + (3 / 2)^2 = 13 / 4`. -/
theorem sum_Icc_two_dedekindPsi_div_sq :
    ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
      ((ArithmeticFunction.dedekindPsi n : ℝ) / (n : ℝ)) ^ 2 = 13 / 4 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h1 : ArithmeticFunction.dedekindPsi 1 = 1 :=
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_one
  have h2 : ArithmeticFunction.dedekindPsi 2 = 3 :=
    ArithmeticFunction.dedekindPsi_apply_prime Nat.prime_two
  rw [hfl, hIcc, Finset.sum_pair (by decide), h1, h2]
  norm_num

/-- Exact second-moment evaluation for `ArithmeticFunction.sigma 1` at `x = 2`:
`(σ(1) / 1)^2 + (σ(2) / 2)^2 = 1 + (3 / 2)^2 = 13 / 4`. -/
theorem sum_Icc_two_sigma_one_div_sq :
    ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊,
      ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ)) ^ 2 = 13 / 4 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h1 : ArithmeticFunction.sigma 1 1 = 1 :=
    ArithmeticFunction.isMultiplicative_sigma.map_one
  have h2 : ArithmeticFunction.sigma 1 2 = 3 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two (i := 1)
  rw [hfl, hIcc, Finset.sum_pair (by decide), h1, h2]
  norm_num

private lemma log_five_lt_two : Real.log 5 < 2 := by
  have hexp2 : (5 : ℝ) < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith
  simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp2

/-- Non-vacuity witness for `sieve1_log_lt_prod_one_add_inv` at `x = 5`:
`log 5 < 2 < 12 / 5 = ∏_{p ≤ 5} (1 + 1 / p)`. -/
theorem prod_primesLE_five_one_add_inv_gt_log :
    Real.log 5 < ∏ p ∈ Nat.primesLE ⌊(5 : ℝ)⌋₊, (1 + 1 / (p : ℝ)) := by
  have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have hset : (Finset.Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide
  rw [Nat.primesLE_eq_filter_Icc_one, hfl, hset]
  have hprod : ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 + 1 / (p : ℝ)) = 12 / 5 := by norm_num
  linarith [log_five_lt_two]

/-- Non-vacuity witness for `exists_prod_prime_lt_one_sub_inv_lt_inv_log` at `y = 5`:
`∏_{p < 5} (1 - 1 / p) = 1 / 3 < 1 / 2 < 1 / log 5`. -/
theorem prod_primesBelow_five_one_sub_inv_lt_inv_log :
    ∏ p ∈ Nat.primesBelow ⌈(5 : ℝ)⌉₊, (1 - 1 / (p : ℝ)) < 1 / Real.log 5 := by
  have hceil : ⌈(5 : ℝ)⌉₊ = 5 := by norm_num
  have hset : Nat.primesBelow 5 = {2, 3} := by decide
  rw [hceil, hset, Finset.prod_pair (by decide)]
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) < 1 / Real.log 5 :=
    one_div_lt_one_div_of_lt hlog5_pos log_five_lt_two |>.trans_eq (by norm_num)
  linarith [show ((1 - 1 / ((2 : ℕ) : ℝ)) * (1 - 1 / ((3 : ℕ) : ℝ))) = 1 / 3 by norm_num]

/-- Non-vacuity evaluation witness for `nonDivPsiCount` at `p = 2, x = 8`: `T_2(8) = 2`. -/
theorem nonDivPsiCount_two_eight : nonDivPsiCount 2 8 = 2 := by
  rw [nonDivPsiCount_def]
  exact card_filter_Icc_eight_not_two_dvd_dedekindPsi

/-- Non-vacuity evaluation witness for `nonDivSigmaCount` at `p = 2, x = 8`: `S_2(8) = 4`. -/
theorem nonDivSigmaCount_two_eight : nonDivSigmaCount 2 8 = 4 := by
  rw [nonDivSigmaCount_def]
  exact card_filter_Icc_eight_not_two_dvd_sigma_one

end Witnesses

end Papers.arxiv_2608_19972
