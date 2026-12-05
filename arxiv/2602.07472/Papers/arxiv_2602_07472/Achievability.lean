module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilun Chen, Jiaqi Lu, "Bandit Allocational
   Instability", arXiv:2602.07472 (v1), https://arxiv.org/abs/2602.07472v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_07472.UCBConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bandit Allocational Instability: Achievability Bounds for UCB-f

This module integrates the uniform fourth-moment pull-count tail bounds for `UCB-f` via finite
dyadic shell summation to establish uniform second-moment, standard-deviation, and expected
pull-count bounds around the deterministic fluid approximation, and deduces the worst-case regret,
worst-case allocation variability, active-learning, and two-arm regret variability upper bounds
from:

* Yilun Chen, Jiaqi Lu, *"Bandit Allocational Instability"*, arXiv:2602.07472v1.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_07472.exists_ucbF_second_moment_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.exists_ucbF_second_moment_le`,
  `Papers.arxiv_2602_07472.exists_ucbF_expectedPulls_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.exists_ucbF_expectedPulls_le`: uniform second-moment, pull-count
  standard-deviation, and expected pull-count bounds for `UCB-f` around `fluidPulls`.
* `Papers.arxiv_2602_07472.ucbF_worstCaseRegret_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseRegret_le`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseRegret_isBigO_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseRegret_isBigO`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseVariability_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseVariability_le`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseVariability_isBigO_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbF_worstCaseVariability_isBigO`: fixed-`K` worst-case regret
  `O(T^{1/2} f(T))` and allocation variability `O(T \log T / f(T))` bounds for `UCB-f`.
* `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseRegret_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseRegret_le`,
  `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseRegret_isBigO`,
  `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseVariability_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseVariability_le`,
  `Papers.arxiv_2602_07472.ucbFPolicy_worstCaseVariability_isBigO`: multi-arm policy upper bounds
  over `BoundedArmSubgaussianClass M σ Kbar`.
* `Papers.arxiv_2602_07472.ucbF_powLogExploration_bounds`,
  `Papers.arxiv_2602_07472.ucbFPolicy_powLogExploration_bounds`,
  `Papers.arxiv_2602_07472.isActiveLearning_ucbFAlgorithm_powLogExploration`,
  `Papers.arxiv_2602_07472.isActiveLearningPolicy_ucbFPolicy_powLogExploration`: explicit bounds
  for `powLogExploration γ` (`\gamma ∈ [0, 1 / 2]`) and active-learning for `\gamma ∈ [0, 1 / 2)`.
* `Papers.arxiv_2602_07472.ucbF_twoArm_worstCaseRegretVariability_le_of_fluidGrowth`,
  `Papers.arxiv_2602_07472.ucbF_twoArm_worstCaseRegretVariability_le`,
  `Papers.arxiv_2602_07472.ucbF_twoArm_worstCaseRegretVariability_isBigO`: two-arm worst-case
  regret variability upper bound `\sqrt{2} \sqrt{T} \log T` for `UCB-f`.

## Source correspondence

* `Arxiv_main.tex`, Section 4,
  Appendix C, and Appendix D:
  `\label{thm:ucb-f}` and the `UCB-f` achievability bound of `\label{prop:regret-variability}`.

## Formalization notes

* `\label{thm:ucb-f}` and the achievability part of `\label{prop:regret-variability}` are proved
  both under eventual exploration monotonicity (`IsAdmissibleExploration`) and under the structural
  fluid growth condition (`HasSubgaussianFluidGrowth`), covering `powLogExploration (1 / 2)`
  (`f(t) = \sqrt{t} \log t`) at `\rho = 2` in `\label{cor:platform-value-lower-bound}`.
-/

public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- Local measurable-space instance on `History K t` for kernel and integral synthesis. -/
local instance instMeasurableSpaceHistoryArchLocal (K t : ℕ) : MeasurableSpace (History K t) :=
  instMeasurableSpaceHistory K t

/-! ### 1. Finite Dyadic Shell Moment Integration and Uniform Fluid Deviation Moments -/

private lemma sq_le_add_sum_dyadic_indicator {y q₀ : ℝ} (hy : 0 ≤ y) (hq₀ : 0 ≤ q₀) :
    ∀ {m : ℕ}, y ≤ q₀ * (2 : ℝ) ^ m →
      y ^ 2 ≤ q₀ ^ 2 + ∑ k ∈ Finset.range m,
        (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (if q₀ * (2 : ℝ) ^ k < y then (1 : ℝ) else 0)
  | 0, hle => by simp at hle ⊢; nlinarith
  | m + 1, hle => by
    rw [Finset.sum_range_succ]
    by_cases hgt : q₀ * (2 : ℝ) ^ m < y
    · simp only [hgt, ↓reduceIte, mul_one]
      have hsq : y ^ 2 ≤ (q₀ * (2 : ℝ) ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hy hle 2
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m,
          (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (if q₀ * (2 : ℝ) ^ k < y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
      linarith [sq_nonneg q₀]
    · simp only [hgt, ↓reduceIte, mul_zero, add_zero]
      exact sq_le_add_sum_dyadic_indicator hy hq₀ (not_lt.mp hgt)

private lemma le_add_sum_dyadic_indicator {y q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    ∀ {m : ℕ}, y ≤ q₀ * (2 : ℝ) ^ m →
      y ≤ q₀ + ∑ k ∈ Finset.range m,
        (q₀ * (2 : ℝ) ^ (k + 1)) * (if q₀ * (2 : ℝ) ^ k < y then (1 : ℝ) else 0)
  | 0, hle => by simpa using hle
  | m + 1, hle => by
    rw [Finset.sum_range_succ]
    by_cases hgt : q₀ * (2 : ℝ) ^ m < y
    · simp only [hgt, ↓reduceIte, mul_one]
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m,
          (q₀ * (2 : ℝ) ^ (k + 1)) * (if q₀ * (2 : ℝ) ^ k < y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)
      linarith
    · simp only [hgt, ↓reduceIte, mul_zero, add_zero]
      exact le_add_sum_dyadic_indicator hq₀ (not_lt.mp hgt)

private lemma sum_range_inv_four_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 / 4 : ℝ) ^ k) ≤ 4 / 3 := by
  have hgeom : (3 / 4 : ℝ) * ∑ k ∈ Finset.range m, ((1 / 4 : ℝ) ^ k) =
      1 - (1 / 4 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ m := by positivity
  linarith

private lemma sum_range_inv_eight_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 / 8 : ℝ) ^ k) ≤ 8 / 7 := by
  have hgeom : (7 / 8 : ℝ) * ∑ k ∈ Finset.range m, ((1 / 8 : ℝ) ^ k) =
      1 - (1 / 8 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hpow : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ m := by positivity
  linarith

private lemma natCast_le_two_pow (T : ℕ) : (T : ℝ) ≤ (2 : ℝ) ^ T := by
  induction T with
  | zero => simp
  | succ s ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} (hg : ∀ k, Integrable (g k) P) :
    ∀ m : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range m, g k ω) P
  | 0 => by simp
  | m + 1 => by
      simp_rw [Finset.sum_range_succ]
      exact (integrable_sum_range hg m).add (hg m)

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ℕ → Ω → ℝ} (hg : ∀ k, Integrable (g k) P) :
    ∀ m : ℕ, ∫ ω, ∑ k ∈ Finset.range m, g k ω ∂P = ∑ k ∈ Finset.range m, ∫ ω, g k ω ∂P
  | 0 => by simp
  | m + 1 => by
      simp_rw [Finset.sum_range_succ]
      rw [integral_add (integrable_sum_range hg m) (hg m), integral_sum_range hg m]

private lemma integral_sq_le_of_fourth_moment_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {B q₀ C : ℝ} (hY_bound : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ B) (hq₀ : 0 < q₀) (hC : 0 ≤ C)
    {m : ℕ} (hBm : B ≤ q₀ * (2 : ℝ) ^ m) (htail : ∀ q ≥ q₀, P.real {ω | q < Y ω} ≤ C / q ^ 4) :
    ∫ ω, (Y ω) ^ 2 ∂P ≤ q₀ ^ 2 + (16 / 3 : ℝ) * C / q₀ ^ 2 := by
  have hY_lp : MemLp Y 2 P :=
    memLp_of_bounded (ae_of_all P hY_bound) hY_meas.aestronglyMeasurable 2
  have hint_sq : Integrable (fun ω ↦ (Y ω) ^ 2) P := hY_lp.integrable_sq
  let S : ℕ → Set Ω := fun k ↦ {ω | q₀ * (2 : ℝ) ^ k < Y ω}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ measurableSet_lt measurable_const hY_meas
  let g : ℕ → Ω → ℝ := fun k ↦ (S k).indicator fun _ ↦ (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦ (integrable_const _).indicator (hS_meas k)
  have hpt : ∀ ω, (Y ω) ^ 2 ≤ q₀ ^ 2 + ∑ k ∈ Finset.range m, g k ω := fun ω ↦ by
    refine (sq_le_add_sum_dyadic_indicator (hY_bound ω).1 hq₀.le
      ((hY_bound ω).2.trans hBm)).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : q₀ * (2 : ℝ) ^ k < Y ω
    · have hm_S : ω ∈ S k := hk
      simp [hk, g, Set.indicator_of_mem hm_S]
    · have hm_S : ω ∉ S k := hk
      simp [hk, g, Set.indicator_of_notMem hm_S]
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, g k ω) P :=
    integrable_sum_range hg_int m
  have hint_rhs : Integrable (fun ω ↦ q₀ ^ 2 + ∑ k ∈ Finset.range m, g k ω) P :=
    (integrable_const _).add hint_sum
  have hle_int : ∫ ω, (Y ω) ^ 2 ∂P ≤
      q₀ ^ 2 + ∑ k ∈ Finset.range m, (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * P.real (S k) := by
    refine (integral_mono hint_sq hint_rhs hpt).trans_eq ?_
    rw [integral_add (integrable_const _) hint_sum,
      integral_const, probReal_univ, one_smul, integral_sum_range hg_int m]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hS_meas k), smul_eq_mul, mul_comm]
  have hterm : ∀ k ∈ Finset.range m,
      (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * P.real (S k) ≤ (4 * C / q₀ ^ 2) * (1 / 4 : ℝ) ^ k := by
    intro k _
    have hqk_ge : q₀ ≤ q₀ * (2 : ℝ) ^ k :=
      le_mul_of_one_le_right hq₀.le (one_le_pow₀ (by norm_num))
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * P.real (S k)
        ≤ (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (C / (q₀ * (2 : ℝ) ^ k) ^ 4) :=
          mul_le_mul_of_nonneg_left (htail _ hqk_ge) (sq_nonneg _)
      _ = (4 * C / q₀ ^ 2) * (1 / 4 : ℝ) ^ k := by
          have h4k : (1 / 4 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 2 := by
            rw [one_div_pow]; congr 1; rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [pow_succ, h4k]; field_simp [hq₀.ne', h2k_pos.ne']; ring
  calc ∫ ω, (Y ω) ^ 2 ∂P
      ≤ q₀ ^ 2 + ∑ k ∈ Finset.range m, (q₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * P.real (S k) := hle_int
    _ ≤ q₀ ^ 2 + ∑ k ∈ Finset.range m, (4 * C / q₀ ^ 2) * (1 / 4 : ℝ) ^ k :=
        add_le_add_right (Finset.sum_le_sum hterm) _
    _ = q₀ ^ 2 + (4 * C / q₀ ^ 2) * ∑ k ∈ Finset.range m, (1 / 4 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ q₀ ^ 2 + (4 * C / q₀ ^ 2) * (4 / 3) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (sum_range_inv_four_pow_le m) (by positivity)) _
    _ = q₀ ^ 2 + (16 / 3 : ℝ) * C / q₀ ^ 2 := by ring

private lemma integral_le_of_fourth_moment_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    {B q₀ C : ℝ} (hY_bound : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ B) (hq₀ : 0 < q₀) (hC : 0 ≤ C)
    {m : ℕ} (hBm : B ≤ q₀ * (2 : ℝ) ^ m) (htail : ∀ q ≥ q₀, P.real {ω | q < Y ω} ≤ C / q ^ 4) :
    ∫ ω, Y ω ∂P ≤ q₀ + (16 / 7 : ℝ) * C / q₀ ^ 3 := by
  have hint_Y : Integrable Y P :=
    (memLp_of_bounded (ae_of_all P hY_bound) hY_meas.aestronglyMeasurable 1).integrable le_rfl
  let S : ℕ → Set Ω := fun k ↦ {ω | q₀ * (2 : ℝ) ^ k < Y ω}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ measurableSet_lt measurable_const hY_meas
  let g : ℕ → Ω → ℝ := fun k ↦ (S k).indicator fun _ ↦ q₀ * (2 : ℝ) ^ (k + 1)
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦ (integrable_const _).indicator (hS_meas k)
  have hpt : ∀ ω, Y ω ≤ q₀ + ∑ k ∈ Finset.range m, g k ω := fun ω ↦ by
    refine (le_add_sum_dyadic_indicator hq₀.le ((hY_bound ω).2.trans hBm)).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : q₀ * (2 : ℝ) ^ k < Y ω
    · have hm_S : ω ∈ S k := hk
      simp [hk, g, Set.indicator_of_mem hm_S]
    · have hm_S : ω ∉ S k := hk
      simp [hk, g, Set.indicator_of_notMem hm_S]
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, g k ω) P :=
    integrable_sum_range hg_int m
  have hint_rhs : Integrable (fun ω ↦ q₀ + ∑ k ∈ Finset.range m, g k ω) P :=
    (integrable_const _).add hint_sum
  have hle_int : ∫ ω, Y ω ∂P ≤
      q₀ + ∑ k ∈ Finset.range m, (q₀ * (2 : ℝ) ^ (k + 1)) * P.real (S k) := by
    refine (integral_mono hint_Y hint_rhs hpt).trans_eq ?_
    rw [integral_add (integrable_const _) hint_sum,
      integral_const, probReal_univ, one_smul, integral_sum_range hg_int m]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hS_meas k), smul_eq_mul, mul_comm]
  have hterm : ∀ k ∈ Finset.range m,
      (q₀ * (2 : ℝ) ^ (k + 1)) * P.real (S k) ≤ (2 * C / q₀ ^ 3) * (1 / 8 : ℝ) ^ k := by
    intro k _
    have hqk_ge : q₀ ≤ q₀ * (2 : ℝ) ^ k :=
      le_mul_of_one_le_right hq₀.le (one_le_pow₀ (by norm_num))
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc (q₀ * (2 : ℝ) ^ (k + 1)) * P.real (S k)
        ≤ (q₀ * (2 : ℝ) ^ (k + 1)) * (C / (q₀ * (2 : ℝ) ^ k) ^ 4) :=
          mul_le_mul_of_nonneg_left (htail _ hqk_ge) (by positivity)
      _ = (2 * C / q₀ ^ 3) * (1 / 8 : ℝ) ^ k := by
          have h8k : (1 / 8 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 3 := by
            rw [one_div_pow]; congr 1; rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
          rw [pow_succ, h8k]; field_simp [hq₀.ne', h2k_pos.ne']
  calc ∫ ω, Y ω ∂P
      ≤ q₀ + ∑ k ∈ Finset.range m, (q₀ * (2 : ℝ) ^ (k + 1)) * P.real (S k) := hle_int
    _ ≤ q₀ + ∑ k ∈ Finset.range m, (2 * C / q₀ ^ 3) * (1 / 8 : ℝ) ^ k :=
        add_le_add_right (Finset.sum_le_sum hterm) _
    _ = q₀ + (2 * C / q₀ ^ 3) * ∑ k ∈ Finset.range m, (1 / 8 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ q₀ + (2 * C / q₀ ^ 3) * (8 / 7) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (sum_range_inv_eight_pow_le m) (by positivity)) _
    _ = q₀ + (16 / 7 : ℝ) * C / q₀ ^ 3 := by ring

private lemma variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    Var[X; P] ≤ ∫ ω, (X ω - c) ^ 2 ∂P := by
  set μX := ∫ ω, X ω ∂P
  have hX_int : Integrable X P := hX.integrable (by norm_num)
  have hsq_μ : Integrable (fun ω ↦ (X ω - μX) ^ 2) P := (hX.sub (memLp_const μX)).integrable_sq
  have hsq_c : Integrable (fun ω ↦ (X ω - c) ^ 2) P := (hX.sub (memLp_const c)).integrable_sq
  have hlin_int : Integrable (fun ω ↦ 2 * (μX - c) * X ω + (c ^ 2 - μX ^ 2)) P :=
    (hX_int.const_mul (2 * (μX - c))).add (integrable_const _)
  have hident : (fun ω ↦ (X ω - c) ^ 2) =
      fun ω ↦ (X ω - μX) ^ 2 + (2 * (μX - c) * X ω + (c ^ 2 - μX ^ 2)) := by ext ω; ring
  have heq : ∫ ω, (X ω - c) ^ 2 ∂P = Var[X; P] + (μX - c) ^ 2 := by
    rw [variance_eq_integral hX.aemeasurable, hident, integral_add hsq_μ hlin_int,
      integral_add (hX_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    dsimp [μX]; ring
  linarith [sq_nonneg (μX - c)]

/-- **Uniform second-moment and standard-deviation bounds for `UCB-f` pull counts under structural
fluid growth**: eventually in `T`, across all `ν ∈ SubgaussianClass M σ K` and `i : Fin K`,
`𝔼_ν[(N_{i, T} - n_i^T)^2] ≤ 2 ((K - 1) \log T \cdot n_2^T / f(T))^2` and
`\mathrm{sd}(N_{i, T}) ≤ \sqrt{2} (K - 1) (\log T / f(T)) n_2^T`. -/
theorem exists_ucbF_second_moment_le_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    ∀ᶠ T : ℕ in atTop, ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∫ h, ((pullCount i T h : ℝ) - fluidPulls ν f T i) ^ 2
          ∂(interactionMeasure (ucbFAlgorithm K f) ν T) ≤
        2 * (((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T) ^ 2 ∧
      armPullStdDev (ucbFAlgorithm K f) ν T i ≤
        √2 * (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T := by
  obtain ⟨T_min, _, htail⟩ := exists_ucbF_pullCount_tail_bounds_of_fluidGrowth hσ hK hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, _, _, _, hft₀, hf_mono, _, _, _, _, _, htend_sec⟩
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK1_ge1 : (1 : ℝ) ≤ K - 1 := by linarith
  have hev_sec := (htend_sec hσ).eventually_ge_atTop (2 * (K - 1 : ℝ) ^ 2)
  filter_upwards [hev_sec, eventually_ge_atTop (max T_min (max t₀ ⌈Real.exp 1⌉₊))] with T hsec hT
  intro ν hν i
  have hT_min : T_min ≤ T := (le_max_left _ _).trans hT
  have hT_rest := (le_max_right _ _).trans hT
  have hT_t0 : t₀ ≤ T := (le_max_left _ _).trans hT_rest
  have hT_exp1 : Real.exp 1 ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right t₀ ⌈Real.exp 1⌉₊).trans hT_rest)
  have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT_exp1
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT_t0)
  have hsec_ν : 2 * (K - 1 : ℝ) ^ 2 ≤ secondBestFluidPulls ν f T / f T :=
    hsec.trans (csInf_le ⟨0, by
      rintro _ ⟨ν', _, rfl⟩; exact div_nonneg (secondBestFluidPulls_nonneg ν' f T) hfT.le⟩
      ⟨ν, hν, rfl⟩)
  set P := interactionMeasure (ucbFAlgorithm K f) ν T
  set q₀ := ((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T
  have hq₀_ge : 2 * (K - 1 : ℝ) ^ 2 ≤ q₀ := by
    have hklog : 1 ≤ (K - 1 : ℝ) * Real.log (T : ℝ) :=
      one_le_mul_of_one_le_of_one_le hK1_ge1 hlogT_ge1
    calc 2 * (K - 1 : ℝ) ^ 2 = 1 * (2 * (K - 1 : ℝ) ^ 2) := (one_mul _).symm
      _ ≤ ((K - 1 : ℝ) * Real.log (T : ℝ)) * (secondBestFluidPulls ν f T / f T) :=
          mul_le_mul hklog hsec_ν (by positivity) (zero_le_one.trans hklog)
      _ = q₀ := by dsimp [q₀]; ring
  have hq₀_ge1 : 1 ≤ q₀ := (by nlinarith : (1 : ℝ) ≤ 2 * (K - 1 : ℝ) ^ 2).trans hq₀_ge
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans_le hq₀_ge1
  let Y : History K T → ℝ := fun h ↦ |(pullCount i T h : ℝ) - fluidPulls ν f T i|
  have hY_meas : Measurable Y :=
    continuous_abs.measurable.comp ((measurable_coe_pullCount i T).sub measurable_const)
  have hY_bound : ∀ h : History K T, 0 ≤ Y h ∧ Y h ≤ (T : ℝ) := fun h ↦ by
    refine ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · linarith [(Nat.cast_le (α := ℝ)).mpr (pullCount_le i T h), fluidPulls_nonneg ν f T i]
    · linarith [Nat.cast_nonneg (α := ℝ) (pullCount i T h), fluidPulls_le ν f T i hfT]
  have hTm : (T : ℝ) ≤ q₀ * (2 : ℝ) ^ T :=
    (natCast_le_two_pow T).trans (le_mul_of_one_le_left (by positivity) hq₀_ge1)
  set C := (K - 1 : ℝ) ^ 6 / 2
  have hY_tail : ∀ q ≥ q₀, P.real {h | q < Y h} ≤ C / q ^ 4 := fun q hq ↦ by
    have hsub : {h : History K T | q < Y h} ⊆
        {h : History K T | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} ∪
          {h : History K T | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} := by
      intro h hh
      dsimp [Y] at hh
      rcases lt_abs.mp hh with hr | hl
      · exact Or.inl (show fluidPulls ν f T i + q < (pullCount i T h : ℝ) by linarith)
      · exact Or.inr (show (pullCount i T h : ℝ) < fluidPulls ν f T i - q by linarith)
    obtain ⟨hright, hleft⟩ := htail ν hν T hT_min i
    have hq_right : (Real.log (T : ℝ) / f T) *
        min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) ≤ q := by
      have h1 : (Real.log (T : ℝ) / f T) *
          min (fluidPulls ν f T i) (secondBestFluidPulls ν f T) ≤
          (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg (by linarith) hfT.le)
      have h2 : (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T ≤ q₀ := by
        dsimp [q₀]
        have hnn : 0 ≤ (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T :=
          mul_nonneg (div_nonneg (by linarith) hfT.le) (secondBestFluidPulls_nonneg ν f T)
        calc (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T
            = 1 * ((Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T) := (one_mul _).symm
          _ ≤ (K - 1 : ℝ) * ((Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T) :=
              mul_le_mul_of_nonneg_right hK1_ge1 hnn
          _ = ((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T := by ring
      exact h1.trans (h2.trans hq)
    have hpow_le : (K - 1 : ℝ) ≤ (K - 1 : ℝ) ^ 6 := by
      simpa using pow_le_pow_right₀ hK1_ge1 (by omega : 1 ≤ 6)
    have h4q_nn : 0 ≤ 4 * q ^ 4 :=
      mul_nonneg (by norm_num) (pow_nonneg (hq₀_pos.trans_le hq).le 4)
    calc P.real {h | q < Y h}
        ≤ P.real {h | fluidPulls ν f T i + q < (pullCount i T h : ℝ)} +
            P.real {h | (pullCount i T h : ℝ) < fluidPulls ν f T i - q} :=
          (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      _ ≤ (K - 1 : ℝ) / (4 * q ^ 4) + (K - 1 : ℝ) ^ 6 / (4 * q ^ 4) :=
          add_le_add (hright q hq_right) (hleft q hq)
      _ ≤ (K - 1 : ℝ) ^ 6 / (4 * q ^ 4) + (K - 1 : ℝ) ^ 6 / (4 * q ^ 4) :=
          add_le_add_left (div_le_div_of_nonneg_right hpow_le h4q_nn) _
      _ = C / q ^ 4 := by dsimp [C]; ring
  have hC_nn : 0 ≤ C := div_nonneg (pow_nonneg (by linarith) 6) (by norm_num)
  have hint_Y := integral_sq_le_of_fourth_moment_tail P hY_meas hY_bound hq₀_pos hC_nn
    hTm hY_tail
  have hsq_eq : (fun h : History K T ↦ ((pullCount i T h : ℝ) - fluidPulls ν f T i) ^ 2) =
      fun h ↦ (Y h) ^ 2 := by ext h; exact (sq_abs _).symm
  have htail_rem : (16 / 3 : ℝ) * C / q₀ ^ 2 ≤ q₀ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hq₀_pos), show q₀ ^ 2 * q₀ ^ 2 = q₀ ^ 4 by ring]
    have hk6_nn : 0 ≤ (K - 1 : ℝ) ^ 6 := pow_nonneg (by linarith) 6
    have hk68 : (K - 1 : ℝ) ^ 6 ≤ (K - 1 : ℝ) ^ 8 :=
      pow_le_pow_right₀ hK1_ge1 (by omega : 6 ≤ 8)
    have hq4 : 16 * (K - 1 : ℝ) ^ 8 ≤ q₀ ^ 4 := by
      calc 16 * (K - 1 : ℝ) ^ 8 = (2 * (K - 1 : ℝ) ^ 2) ^ 4 := by ring
        _ ≤ q₀ ^ 4 := pow_le_pow_left₀ (by positivity) hq₀_ge 4
    dsimp [C]; linarith
  have hmom2 : ∫ h, ((pullCount i T h : ℝ) - fluidPulls ν f T i) ^ 2 ∂P ≤ 2 * q₀ ^ 2 := by
    rw [hsq_eq]; linarith
  refine ⟨hmom2, ?_⟩
  have hvar_le : Var[fun h : History K T ↦ (pullCount i T h : ℝ); P] ≤ 2 * q₀ ^ 2 :=
    (variance_le_integral_sub_sq P (memLp_pullCount i T P 2) (fluidPulls ν f T i)).trans hmom2
  rw [armPullStdDev_def]
  calc √(Var[fun h : History K T ↦ (pullCount i T h : ℝ); P])
      ≤ √(2 * q₀ ^ 2) := Real.sqrt_le_sqrt hvar_le
    _ = √2 * q₀ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hq₀_pos.le]
    _ = √2 * (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T := by
        dsimp [q₀]; ring

/-- **Uniform second-moment and standard-deviation bounds for `UCB-f`** under
`IsAdmissibleExploration f`. -/
theorem exists_ucbF_second_moment_le {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∀ᶠ T : ℕ in atTop, ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      ∫ h, ((pullCount i T h : ℝ) - fluidPulls ν f T i) ^ 2
          ∂(interactionMeasure (ucbFAlgorithm K f) ν T) ≤
        2 * (((K - 1 : ℝ) * Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T) ^ 2 ∧
      armPullStdDev (ucbFAlgorithm K f) ν T i ≤
        √2 * (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T :=
  exists_ucbF_second_moment_le_of_fluidGrowth hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-- **Uniform linear fluid upper bound on expected arm pull counts under structural fluid growth**:
there exists `C_E > 0` such that eventually in `T`, `𝔼_ν[N_{i, T}] ≤ C_E * n_i^T` for all
`ν ∈ SubgaussianClass M σ K` and `i : Fin K`. -/
theorem exists_ucbF_expectedPulls_le_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    ∃ C_E > (0 : ℝ), ∀ᶠ T : ℕ in atTop, ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      expectedPulls (ucbFAlgorithm K f) ν T i ≤ C_E * fluidPulls ν f T i := by
  obtain ⟨T_min, _, htail⟩ := exists_ucbF_pullCount_tail_bounds_of_fluidGrowth hσ hK hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, _, c₁, hc₁, hft₀, hf_mono, hf_log, _, _, htend_pull, _, _⟩
  set L := max 1 (1 / c₁)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_c1 : 1 / c₁ ≤ L := le_max_right _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  refine ⟨L + 2, by positivity, ?_⟩
  have hev_pull : ∀ᶠ T : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset (Fin K)),
      (K : ℝ) ≤ sInf ((fun ν ↦ fluidPulls ν f T i) '' SubgaussianClass M σ K) :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦ (htend_pull hσ i).eventually_ge_atTop (K : ℝ)
  filter_upwards [hev_pull, eventually_ge_atTop (max T_min t₀)] with T hp hT
  intro ν hν i
  have hT_min : T_min ≤ T := (le_max_left _ _).trans hT
  have hT_t0 : t₀ ≤ T := (le_max_right _ _).trans hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT_t0)
  have hlog_div : Real.log (T : ℝ) / f T ≤ L := by
    refine (le_trans ?_ hL_c1)
    rw [div_le_div_iff₀ hfT hc₁]
    linarith [hf_log T hT_t0]
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set n_i := fluidPulls ν f T i
  have hni_ge_K : (K : ℝ) ≤ n_i :=
    (hp i (Finset.mem_univ i)).trans
      (csInf_le ⟨0, by rintro _ ⟨ν', _, rfl⟩; exact fluidPulls_nonneg ν' f T i⟩ ⟨ν, hν, rfl⟩)
  have hni_ge2 : 2 ≤ n_i := hK_ge2.trans hni_ge_K
  set P := interactionMeasure (ucbFAlgorithm K f) ν T
  set q₀ := L * n_i
  have hq₀_ge1 : 1 ≤ q₀ := by
    calc (1 : ℝ) ≤ 1 * 2 := by norm_num
      _ ≤ L * n_i := mul_le_mul hL_ge1 hni_ge2 (by norm_num) hL_pos.le
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans_le hq₀_ge1
  let Y : History K T → ℝ := fun h ↦ max ((pullCount i T h : ℝ) - n_i) 0
  have hY_meas : Measurable Y :=
    ((measurable_coe_pullCount i T).sub measurable_const).max measurable_const
  have hY_bound : ∀ h : History K T, 0 ≤ Y h ∧ Y h ≤ (T : ℝ) := fun h ↦
    ⟨le_max_right _ _,
      max_le (by linarith [(Nat.cast_le (α := ℝ)).mpr (pullCount_le i T h),
        fluidPulls_nonneg ν f T i]) (Nat.cast_nonneg (α := ℝ) T)⟩
  have hTm : (T : ℝ) ≤ q₀ * (2 : ℝ) ^ T :=
    (natCast_le_two_pow T).trans (le_mul_of_one_le_left (by positivity) hq₀_ge1)
  have hY_tail : ∀ q ≥ q₀, P.real {h | q < Y h} ≤ ((K - 1 : ℝ) / 4) / q ^ 4 := fun q hq ↦ by
    have heq_set : {h : History K T | q < Y h} =
        {h : History K T | n_i + q < (pullCount i T h : ℝ)} := by
      ext h; simp only [Set.mem_ofPred_eq, Y, lt_max_iff]
      exact ⟨fun h1 ↦ by rcases h1 with h1 | h1 <;> linarith, fun h1 ↦ Or.inl (by linarith)⟩
    have hq_thresh : (Real.log (T : ℝ) / f T) * min n_i (secondBestFluidPulls ν f T) ≤ q := by
      have hmin_nn : 0 ≤ min n_i (secondBestFluidPulls ν f T) :=
        le_min (by linarith) (secondBestFluidPulls_nonneg ν f T)
      calc (Real.log (T : ℝ) / f T) * min n_i (secondBestFluidPulls ν f T)
          ≤ L * n_i := mul_le_mul hlog_div (min_le_left _ _) hmin_nn hL_pos.le
        _ ≤ q := hq
    rw [heq_set]
    exact ((htail ν hν T hT_min i).1 q hq_thresh).trans_eq (by ring)
  have hC_nn : 0 ≤ (K - 1 : ℝ) / 4 := by linarith
  have hint_Y := integral_le_of_fourth_moment_tail P hY_meas hY_bound hq₀_pos hC_nn
    hTm hY_tail
  have hrem_le : (16 / 7 : ℝ) * ((K - 1 : ℝ) / 4) / q₀ ^ 3 ≤ n_i := by
    rw [div_le_iff₀ (pow_pos hq₀_pos 3)]
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL_ge1
    have hni4 : (K : ℝ) ≤ n_i ^ 4 := by
      have hK4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
        calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
      exact hK4.trans (pow_le_pow_left₀ (by linarith) hni_ge_K 4)
    have h1 : (16 / 7 : ℝ) * ((K - 1 : ℝ) / 4) ≤ (K : ℝ) := by linarith
    have h2 : n_i ^ 4 ≤ n_i * q₀ ^ 3 := by
      dsimp [q₀]; rw [mul_pow, ← mul_assoc, mul_comm n_i (L ^ 3), mul_assoc, ← pow_succ']
      exact le_mul_of_one_le_left (by positivity) hL3
    linarith
  have hint_Y_int : Integrable Y P :=
    (memLp_of_bounded (ae_of_all P hY_bound) hY_meas.aestronglyMeasurable 1).integrable le_rfl
  have hpt : ∀ h : History K T, (pullCount i T h : ℝ) ≤ n_i + Y h := fun h ↦ by
    dsimp [Y]; linarith [le_max_left ((pullCount i T h : ℝ) - n_i) 0]
  rw [expectedPulls_def]
  calc ∫ h, (pullCount i T h : ℝ) ∂P
      ≤ ∫ h, (n_i + Y h) ∂P :=
        integral_mono (integrable_pullCount i T P) ((integrable_const n_i).add hint_Y_int) hpt
    _ = n_i + ∫ h, Y h ∂P := by
        rw [integral_add (integrable_const n_i) hint_Y_int, integral_const, probReal_univ, one_smul]
    _ ≤ n_i + (q₀ + n_i) := by linarith
    _ = (L + 2) * n_i := by dsimp [q₀]; ring

/-- **Uniform linear fluid upper bound on expected arm pull counts** under
`IsAdmissibleExploration f`. -/
theorem exists_ucbF_expectedPulls_le {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∃ C_E > (0 : ℝ), ∀ᶠ T : ℕ in atTop, ∀ ν ∈ SubgaussianClass M σ K, ∀ i : Fin K,
      expectedPulls (ucbFAlgorithm K f) ν T i ≤ C_E * fluidPulls ν f T i :=
  exists_ucbF_expectedPulls_le_of_fluidGrowth hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-! ### 2. Worst-Case Regret and Allocation Variability Upper Bounds -/

/-- **Worst-case regret upper bound for `UCB-f` under structural fluid growth**: `\mathcal{R}_T
≤ C_R \sqrt{T} f(T)` eventually in `T`. -/
theorem ucbF_worstCaseRegret_le_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (ucbFAlgorithm K f) M σ T ≤ C_R * (√(T : ℝ) * f T) := by
  obtain ⟨C_E, hCE, hev_exp⟩ := exists_ucbF_expectedPulls_le_of_fluidGrowth hσ hK hf
  have hfg := hf; rw [hasSubgaussianFluidGrowth_def] at hfg
  rcases hfg with ⟨t₀, _, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  refine ⟨C_E * (K : ℝ), mul_pos hCE hK_pos, ?_⟩
  filter_upwards [hev_exp, eventually_ge_atTop t₀] with T hE hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  dsimp only
  rw [pseudoRegret_def]
  calc ∑ i : Fin K, armGap ν i * expectedPulls (ucbFAlgorithm K f) ν T i
      ≤ ∑ i : Fin K, armGap ν i * (C_E * fluidPulls ν f T i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hE ν hν i) (armGap_nonneg ν i)
    _ = ∑ i : Fin K, C_E * (fluidPulls ν f T i * armGap ν i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ _ : Fin K, C_E * (√(T : ℝ) * f T) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (fluidPulls_mul_armGap_le ν f T i hfT.le) hCE.le
    _ = (C_E * (K : ℝ)) * (√(T : ℝ) * f T) := by simp [mul_comm (K : ℝ), mul_assoc]

/-- **Worst-case regret upper bound for `UCB-f`** under `IsAdmissibleExploration f`. -/
theorem ucbF_worstCaseRegret_le {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (ucbFAlgorithm K f) M σ T ≤ C_R * (√(T : ℝ) * f T) :=
  ucbF_worstCaseRegret_le_of_fluidGrowth hM hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-- **Asymptotic `O(T^{1/2} f(T))` worst-case regret bound for `UCB-f`** under structural fluid
growth. -/
theorem ucbF_worstCaseRegret_isBigO_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    (fun T : ℕ ↦ worstCaseRegret (ucbFAlgorithm K f) M σ T) =O[atTop]
      fun T : ℕ ↦ √(T : ℝ) * f T := by
  obtain ⟨C_R, _, hev⟩ := ucbF_worstCaseRegret_le_of_fluidGrowth hM hσ hK hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, _, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty hK hM hσ
  refine IsBigO.of_bound C_R ?_
  filter_upwards [hev, eventually_ge_atTop t₀] with T hle hT
  have hfT : 0 ≤ f T := (hft₀.trans_le (hf_mono le_rfl hT)).le
  have hR_nn : 0 ≤ worstCaseRegret (ucbFAlgorithm K f) M σ T :=
    (pseudoRegret_nonneg _ ν₀ T).trans (le_worstCaseRegret _ hν₀ T)
  have hrhs_nn : 0 ≤ √(T : ℝ) * f T := mul_nonneg (Real.sqrt_nonneg _) hfT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hR_nn, abs_of_nonneg hrhs_nn]
  exact hle

/-- **Asymptotic `O(T^{1/2} f(T))` worst-case regret bound for `UCB-f`** under
`IsAdmissibleExploration f`. -/
theorem ucbF_worstCaseRegret_isBigO {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    (fun T : ℕ ↦ worstCaseRegret (ucbFAlgorithm K f) M σ T) =O[atTop]
      fun T : ℕ ↦ √(T : ℝ) * f T :=
  ucbF_worstCaseRegret_isBigO_of_fluidGrowth hM hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-- **Worst-case allocation variability upper bound for `UCB-f` under structural fluid growth**:
`\mathcal{S}_T ≤ \sqrt{2} (K - 1) (T \log T / f(T))` eventually in `T`. -/
theorem ucbF_worstCaseVariability_le_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    ∀ᶠ T : ℕ in atTop,
      worstCaseVariability (ucbFAlgorithm K f) M σ T ≤
        √2 * (K - 1 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) / f T) := by
  have hev_sd := exists_ucbF_second_moment_le_of_fluidGrowth hσ hK hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, ht₀, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  have hK_ge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  filter_upwards [hev_sd, eventually_ge_atTop t₀] with T hsd hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hrhs_nn : 0 ≤ √2 * (K - 1 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) / f T) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg T) hlogT_nn) hfT.le)
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  dsimp only
  rw [allocVariability_def]
  refine Real.iSup_le (fun i ↦ ?_) hrhs_nn
  calc armPullStdDev (ucbFAlgorithm K f) ν T i
      ≤ √2 * (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * secondBestFluidPulls ν f T := (hsd ν hν i).2
    _ ≤ √2 * (K - 1 : ℝ) * (Real.log (T : ℝ) / f T) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left (secondBestFluidPulls_le ν f T hfT)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (div_nonneg hlogT_nn hfT.le))
    _ = √2 * (K - 1 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) / f T) := by ring

/-- **Worst-case allocation variability upper bound for `UCB-f`** under `IsAdmissibleExploration
f`. -/
theorem ucbF_worstCaseVariability_le {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∀ᶠ T : ℕ in atTop,
      worstCaseVariability (ucbFAlgorithm K f) M σ T ≤
        √2 * (K - 1 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) / f T) :=
  ucbF_worstCaseVariability_le_of_fluidGrowth hM hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-- **Asymptotic `O(T \log T / f(T))` worst-case allocation variability bound for `UCB-f`** under
structural fluid growth. -/
theorem ucbF_worstCaseVariability_isBigO_of_fluidGrowth {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M K f) :
    (fun T : ℕ ↦ worstCaseVariability (ucbFAlgorithm K f) M σ T) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) * Real.log (T : ℝ) / f T := by
  have hev := ucbF_worstCaseVariability_le_of_fluidGrowth hM hσ hK hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, ht₀, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty hK hM hσ
  refine IsBigO.of_bound (√2 * (K - 1 : ℝ)) ?_
  filter_upwards [hev, eventually_ge_atTop t₀] with T hle hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hS_nn : 0 ≤ worstCaseVariability (ucbFAlgorithm K f) M σ T :=
    (allocVariability_nonneg _ ν₀ T).trans (le_worstCaseVariability _ hν₀ T)
  have hrhs_nn : 0 ≤ (T : ℝ) * Real.log (T : ℝ) / f T :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) hlogT_nn) hfT.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS_nn, abs_of_nonneg hrhs_nn]
  exact hle

/-- **Asymptotic `O(T \log T / f(T))` worst-case allocation variability bound for `UCB-f`** under
`IsAdmissibleExploration f`. -/
theorem ucbF_worstCaseVariability_isBigO {M σ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    (fun T : ℕ ↦ worstCaseVariability (ucbFAlgorithm K f) M σ T) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) * Real.log (T : ℝ) / f T :=
  ucbF_worstCaseVariability_isBigO_of_fluidGrowth hM hσ hK (hf.hasSubgaussianFluidGrowth hM hK)

/-! ### 3. Multi-Arm Policy Bounds, Power-Log Schedules, Active Learning, and Regret Variability -/

/-- **Multi-arm policy worst-case regret upper bound for `ucbFPolicy f`** over
`BoundedArmSubgaussianClass M σ Kbar` under structural fluid growth. -/
theorem ucbFPolicy_worstCaseRegret_le_of_fluidGrowth {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ}
    (hf : ∀ K ∈ Finset.Icc 2 ⌊Kbar⌋₊, HasSubgaussianFluidGrowth M K f) :
    ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret (ucbFPolicy f) M σ Kbar T ≤ C_R * (√(T : ℝ) * f T) := by
  let S := (Finset.Icc 2 ⌊Kbar⌋₊).attach
  have h2_mem : 2 ∈ Finset.Icc 2 ⌊Kbar⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hKbar⟩
  have hS_ne : S.Nonempty := ⟨⟨2, h2_mem⟩, Finset.mem_attach _ _⟩
  have hneK : ∀ k : {K // K ∈ Finset.Icc 2 ⌊Kbar⌋₊}, NeZero k.1 :=
    fun k ↦ ⟨by have := (Finset.mem_Icc.mp k.2).1; omega⟩
  have hex : ∀ k : {K // K ∈ Finset.Icc 2 ⌊Kbar⌋₊}, ∃ C > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      @worstCaseRegret k.1 (@ucbFAlgorithm k.1 (hneK k) f) M σ T ≤ C * (√(T : ℝ) * f T) :=
    fun k ↦ @ucbF_worstCaseRegret_le_of_fluidGrowth M σ k.1 (hneK k) hM hσ
      (Finset.mem_Icc.mp k.2).1 f (hf k.1 k.2)
  let C_fn : {K // K ∈ Finset.Icc 2 ⌊Kbar⌋₊} → ℝ := fun k ↦ Classical.choose (hex k)
  set C_R := S.sup' hS_ne C_fn
  have hCR_pos : 0 < C_R :=
    (Classical.choose_spec (hex ⟨2, h2_mem⟩)).1.trans_le
      (Finset.le_sup' C_fn (Finset.mem_attach _ ⟨2, h2_mem⟩))
  have hf2 := hf 2 h2_mem; rw [hasSubgaussianFluidGrowth_def] at hf2
  rcases hf2 with ⟨t₀, _, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  have hev_all : ∀ᶠ T : ℕ in atTop, ∀ k ∈ S,
      @worstCaseRegret k.1 (@ucbFAlgorithm k.1 (hneK k) f) M σ T ≤
        C_fn k * (√(T : ℝ) * f T) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦ (Classical.choose_spec (hex k)).2
  refine ⟨C_R, hCR_pos, ?_⟩
  filter_upwards [hev_all, eventually_ge_atTop t₀] with T hall hT
  have hprod_nn : 0 ≤ √(T : ℝ) * f T :=
    mul_nonneg (Real.sqrt_nonneg _) (hft₀.trans_le (hf_mono le_rfl hT)).le
  refine policyWorstCaseRegret_le_of_forall_arms (ucbFPolicy f) hM hσ hKbar T fun K instK hK ↦ ?_
  rw [ucbFPolicy_alg]
  have hsub : instK = hneK ⟨K, hK⟩ := Subsingleton.elim _ _
  rw [hsub]
  exact (hall ⟨K, hK⟩ (Finset.mem_attach _ _)).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' C_fn (Finset.mem_attach _ ⟨K, hK⟩)) hprod_nn)

/-- **Multi-arm policy worst-case regret upper bound for `ucbFPolicy f`** under
`IsAdmissibleExploration f`. -/
theorem ucbFPolicy_worstCaseRegret_le {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret (ucbFPolicy f) M σ Kbar T ≤ C_R * (√(T : ℝ) * f T) :=
  ucbFPolicy_worstCaseRegret_le_of_fluidGrowth hM hσ hKbar
    fun _ hK ↦ hf.hasSubgaussianFluidGrowth hM (Finset.mem_Icc.mp hK).1

/-- **Asymptotic `O(T^{1/2} f(T))` multi-arm policy regret bound for `ucbFPolicy f`** over
`BoundedArmSubgaussianClass M σ Kbar`. -/
theorem ucbFPolicy_worstCaseRegret_isBigO {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    (fun T : ℕ ↦ policyWorstCaseRegret (ucbFPolicy f) M σ Kbar T) =O[atTop]
      fun T : ℕ ↦ √(T : ℝ) * f T := by
  obtain ⟨C_R, _, hev⟩ := ucbFPolicy_worstCaseRegret_le hM hσ hKbar hf
  refine IsBigO.of_bound C_R ?_
  filter_upwards [hev, hf.eventually_pos] with T hle hfT
  have hR_nn := policyWorstCaseRegret_nonneg (ucbFPolicy f) hM hσ hKbar T
  have hrhs_nn : 0 ≤ √(T : ℝ) * f T := mul_nonneg (Real.sqrt_nonneg _) hfT.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hR_nn, abs_of_nonneg hrhs_nn]
  exact hle

/-- **Multi-arm policy worst-case allocation variability upper bound for `ucbFPolicy f`** over
`BoundedArmSubgaussianClass M σ Kbar` under structural fluid growth. -/
theorem ucbFPolicy_worstCaseVariability_le_of_fluidGrowth {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ}
    (hf : ∀ K ∈ Finset.Icc 2 ⌊Kbar⌋₊, HasSubgaussianFluidGrowth M K f) :
    ∀ᶠ T : ℕ in atTop,
      policyWorstCaseVariability (ucbFPolicy f) M σ Kbar T ≤
        √2 * (Kbar - 1) * ((T : ℝ) * Real.log (T : ℝ) / f T) := by
  let S := (Finset.Icc 2 ⌊Kbar⌋₊).attach
  have h2_mem : 2 ∈ Finset.Icc 2 ⌊Kbar⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hKbar⟩
  have hneK : ∀ k : {K // K ∈ Finset.Icc 2 ⌊Kbar⌋₊}, NeZero k.1 :=
    fun k ↦ ⟨by have := (Finset.mem_Icc.mp k.2).1; omega⟩
  have hf2 := hf 2 h2_mem; rw [hasSubgaussianFluidGrowth_def] at hf2
  rcases hf2 with ⟨t₀, ht₀, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  have hev_all : ∀ᶠ T : ℕ in atTop, ∀ k ∈ S,
      @worstCaseVariability k.1 (@ucbFAlgorithm k.1 (hneK k) f) M σ T ≤
        √2 * (k.1 - 1 : ℝ) * ((T : ℝ) * Real.log (T : ℝ) / f T) :=
    (Filter.eventually_all_finset _).mpr fun k _ ↦
      @ucbF_worstCaseVariability_le_of_fluidGrowth M σ k.1 (hneK k) hM hσ
        (Finset.mem_Icc.mp k.2).1 f (hf k.1 k.2)
  filter_upwards [hev_all, eventually_ge_atTop t₀] with T hall hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hrat_nn : 0 ≤ (T : ℝ) * Real.log (T : ℝ) / f T :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) hlogT_nn) hfT.le
  refine policyWorstCaseVariability_le_of_forall_arms (ucbFPolicy f) hM hσ hKbar T
    fun K instK hK ↦ ?_
  rw [ucbFPolicy_alg]
  have hsub : instK = hneK ⟨K, hK⟩ := Subsingleton.elim _ _
  rw [hsub]
  have hK_le : (K : ℝ) ≤ Kbar :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hK).2).trans (Nat.floor_le (by linarith))
  exact (hall ⟨K, hK⟩ (Finset.mem_attach _ _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
      hrat_nn)

/-- **Multi-arm policy worst-case allocation variability upper bound for `ucbFPolicy f`** under
`IsAdmissibleExploration f`. -/
theorem ucbFPolicy_worstCaseVariability_le {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∀ᶠ T : ℕ in atTop,
      policyWorstCaseVariability (ucbFPolicy f) M σ Kbar T ≤
        √2 * (Kbar - 1) * ((T : ℝ) * Real.log (T : ℝ) / f T) :=
  ucbFPolicy_worstCaseVariability_le_of_fluidGrowth hM hσ hKbar
    fun _ hK ↦ hf.hasSubgaussianFluidGrowth hM (Finset.mem_Icc.mp hK).1

/-- **Asymptotic `O(T \log T / f(T))` multi-arm policy allocation variability bound for
`ucbFPolicy f`** over `BoundedArmSubgaussianClass M σ Kbar`. -/
theorem ucbFPolicy_worstCaseVariability_isBigO {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    (fun T : ℕ ↦ policyWorstCaseVariability (ucbFPolicy f) M σ Kbar T) =O[atTop]
      fun T : ℕ ↦ (T : ℝ) * Real.log (T : ℝ) / f T := by
  have hev := ucbFPolicy_worstCaseVariability_le hM hσ hKbar hf
  refine IsBigO.of_bound (√2 * (Kbar - 1)) ?_
  filter_upwards [hev, hf.eventually_pos, eventually_ge_atTop 2] with T hle hfT hT2
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  have hS_nn := policyWorstCaseVariability_nonneg (ucbFPolicy f) hM hσ hKbar T
  have hrhs_nn : 0 ≤ (T : ℝ) * Real.log (T : ℝ) / f T :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) hlogT_nn) hfT.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hS_nn, abs_of_nonneg hrhs_nn]
  exact hle

/-- **Explicit fixed-`K` regret and allocation variability upper bounds for `powLogExploration γ`**
across the entire closed interval `\gamma ∈ [0, 1 / 2]` (including `\gamma = 1 / 2`). -/
theorem ucbF_powLogExploration_bounds {M σ γ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ C_R > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (ucbFAlgorithm K (powLogExploration γ)) M σ T ≤
        C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ) ∧
      worstCaseVariability (ucbFAlgorithm K (powLogExploration γ)) M σ T ≤
        √2 * (K - 1 : ℝ) * (T : ℝ) ^ (1 - γ) := by
  have hf := hasSubgaussianFluidGrowth_powLogExploration hM hK hγ
  obtain ⟨C_R, hCR, hev_R⟩ := ucbF_worstCaseRegret_le_of_fluidGrowth hM hσ hK hf
  have hev_S := ucbF_worstCaseVariability_le_of_fluidGrowth hM hσ hK hf
  refine ⟨C_R, hCR, ?_⟩
  filter_upwards [hev_R, hev_S, eventually_ge_atTop 2] with T hR hS hT2
  have ht_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hdiv : (T : ℝ) / (T : ℝ) ^ γ = (T : ℝ) ^ (1 - γ) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · refine hR.trans_eq ?_
    rw [powLogExploration_apply, Real.sqrt_eq_rpow, ← mul_assoc, ← mul_assoc, mul_assoc C_R,
      ← Real.rpow_add ht_pos]
  · refine hS.trans_eq ?_
    rw [powLogExploration_apply, mul_div_mul_right _ _ hlog_pos.ne', hdiv]

/-- **Explicit multi-arm policy regret and allocation variability upper bounds for
`powLogExploration γ`** across `\gamma ∈ [0, 1 / 2]` over `BoundedArmSubgaussianClass M σ Kbar`. -/
theorem ucbFPolicy_powLogExploration_bounds {M σ Kbar γ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ C_R > (0 : ℝ), ∃ C_S > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret (ucbFPolicy (powLogExploration γ)) M σ Kbar T ≤
        C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ) ∧
      policyWorstCaseVariability (ucbFPolicy (powLogExploration γ)) M σ Kbar T ≤
        C_S * (T : ℝ) ^ (1 - γ) := by
  have hf : ∀ K ∈ Finset.Icc 2 ⌊Kbar⌋₊, HasSubgaussianFluidGrowth M K (powLogExploration γ) :=
    fun _ hK ↦ hasSubgaussianFluidGrowth_powLogExploration hM (Finset.mem_Icc.mp hK).1 hγ
  obtain ⟨C_R, hCR, hev_R⟩ := ucbFPolicy_worstCaseRegret_le_of_fluidGrowth hM hσ hKbar hf
  have hev_S := ucbFPolicy_worstCaseVariability_le_of_fluidGrowth hM hσ hKbar hf
  have hCS_pos : 0 < √2 * (Kbar - 1) := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
  refine ⟨C_R, hCR, √2 * (Kbar - 1), hCS_pos, ?_⟩
  filter_upwards [hev_R, hev_S, eventually_ge_atTop 2] with T hR hS hT2
  have ht_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hdiv : (T : ℝ) / (T : ℝ) ^ γ = (T : ℝ) ^ (1 - γ) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · refine hR.trans_eq ?_
    rw [powLogExploration_apply, Real.sqrt_eq_rpow, ← mul_assoc, ← mul_assoc, mul_assoc C_R,
      ← Real.rpow_add ht_pos]
  · refine hS.trans_eq ?_
    rw [powLogExploration_apply, mul_div_mul_right _ _ hlog_pos.ne', hdiv]

private lemma tendsto_log_div_rpow_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ) ^ δ) atTop (nhds 0) := by
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hub : ∀ᶠ T : ℕ in atTop, Real.log (T : ℝ) / (T : ℝ) ^ δ ≤ (1 / r) / (T : ℝ) ^ r := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have ht_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have htr_pos : 0 < (T : ℝ) ^ r := Real.rpow_pos_of_pos ht_pos r
    have hlog_le : Real.log (T : ℝ) ≤ (1 / r) * (T : ℝ) ^ r := by
      have h1 : Real.log ((T : ℝ) ^ r) = r * Real.log (T : ℝ) := Real.log_rpow ht_pos r
      have h2 : Real.log ((T : ℝ) ^ r) ≤ (T : ℝ) ^ r - 1 := Real.log_le_sub_one_of_pos htr_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    have hsq : (T : ℝ) ^ δ = ((T : ℝ) ^ r) ^ 2 := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ r) 2, ← Real.rpow_mul ht_pos.le]
      congr 1; dsimp [r]; ring
    calc Real.log (T : ℝ) / (T : ℝ) ^ δ
        ≤ ((1 / r) * (T : ℝ) ^ r) / ((T : ℝ) ^ r) ^ 2 := by
          rw [hsq]; exact div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
      _ = (1 / r) / (T : ℝ) ^ r := by field_simp [htr_pos.ne']
  have hnn : ∀ᶠ T : ℕ in atTop, 0 ≤ Real.log (T : ℝ) / (T : ℝ) ^ δ := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hT))
      (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop))
    hnn hub

/-- **Active-learning of `UCB-f` with `powLogExploration γ`** for any `\gamma ∈ [0, 1 / 2)`. -/
theorem isActiveLearning_ucbFAlgorithm_powLogExploration {M σ γ : ℝ} {K : ℕ} [NeZero K]
    (hM : 0 < M) (hσ : 0 < σ) (hK : 2 ≤ K) (hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    IsActiveLearning (ucbFAlgorithm K (powLogExploration γ)) M σ := by
  obtain ⟨C_R, _, hev⟩ :=
    ucbF_powLogExploration_bounds hM hσ hK ⟨hγ.1, hγ.2.le⟩
  obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty hK hM hσ
  set δ := (1 / 2 : ℝ) - γ
  have hδ : 0 < δ := sub_pos.mpr hγ.2
  rw [isActiveLearning_def]
  have hnn : ∀ᶠ T : ℕ in atTop,
      0 ≤ worstCaseRegret (ucbFAlgorithm K (powLogExploration γ)) M σ T / (T : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with T _
    exact div_nonneg ((pseudoRegret_nonneg _ ν₀ T).trans (le_worstCaseRegret _ hν₀ T))
      (Nat.cast_nonneg T)
  have hub : ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (ucbFAlgorithm K (powLogExploration γ)) M σ T / (T : ℝ) ≤
        C_R * (Real.log (T : ℝ) / (T : ℝ) ^ δ) := by
    filter_upwards [hev, eventually_ge_atTop 1] with T hT hT1
    have ht_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
    refine (div_le_div_of_nonneg_right hT.1 ht_pos.le).trans_eq ?_
    have hrpow : (T : ℝ) ^ ((1 / 2 : ℝ) + γ) / (T : ℝ) = ((T : ℝ) ^ δ)⁻¹ := by
      calc (T : ℝ) ^ ((1 / 2 : ℝ) + γ) / (T : ℝ)
          = (T : ℝ) ^ ((1 / 2 : ℝ) + γ) / (T : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (T : ℝ) ^ (((1 / 2 : ℝ) + γ) - 1) := (Real.rpow_sub ht_pos _ _).symm
        _ = (T : ℝ) ^ (-δ) := by congr 1; dsimp [δ]; ring
        _ = ((T : ℝ) ^ δ)⁻¹ := Real.rpow_neg ht_pos.le δ
    calc C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + γ) * Real.log (T : ℝ) / (T : ℝ)
        = C_R * Real.log (T : ℝ) * ((T : ℝ) ^ ((1 / 2 : ℝ) + γ) / (T : ℝ)) := by ring
      _ = C_R * Real.log (T : ℝ) * ((T : ℝ) ^ δ)⁻¹ := by rw [hrpow]
      _ = C_R * (Real.log (T : ℝ) / (T : ℝ) ^ δ) := by ring
  have htend0 : Tendsto (fun T : ℕ ↦ C_R * (Real.log (T : ℝ) / (T : ℝ) ^ δ)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_log_div_rpow_atTop hδ).const_mul C_R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hnn hub

/-- **Active-learning of `ucbFPolicy (powLogExploration γ)`** over
`BoundedArmSubgaussianClass M σ Kbar` for any `\gamma ∈ [0, 1 / 2)`. -/
theorem isActiveLearningPolicy_ucbFPolicy_powLogExploration {M σ Kbar γ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    IsActiveLearningPolicy (ucbFPolicy (powLogExploration γ)) M σ Kbar :=
  isActiveLearningPolicy_of_forall_arms hM hσ hKbar fun K _ hK ↦ by
    rw [ucbFPolicy_alg]
    exact isActiveLearning_ucbFAlgorithm_powLogExploration hM hσ (Finset.mem_Icc.mp hK).1 hγ

/-- **Two-arm worst-case regret variability upper bound for `UCB-f` under structural fluid
growth**: for any `f` satisfying `HasSubgaussianFluidGrowth M 2 f`,
eventually in `T`,
`\sup_{ν ∈ \mathfrak{P}_{\mathrm{sg}}^2} \mathrm{sd}(\hat{R}_T(ν)) ≤ \sqrt{2} \sqrt{T} \log T`. -/
theorem ucbF_twoArm_worstCaseRegretVariability_le_of_fluidGrowth {M σ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) {f : ℕ → ℝ} (hf : HasSubgaussianFluidGrowth M 2 f) :
    ∀ᶠ T : ℕ in atTop,
      worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T ≤
        √2 * (√(T : ℝ) * Real.log (T : ℝ)) := by
  have hev_sd := exists_ucbF_second_moment_le_of_fluidGrowth hσ (le_rfl : 2 ≤ 2) hf
  rw [hasSubgaussianFluidGrowth_def] at hf
  rcases hf with ⟨t₀, ht₀, _, _, hft₀, hf_mono, _, _, _, _, _, _⟩
  filter_upwards [hev_sd, eventually_ge_atTop t₀] with T hsd hT
  have hfT : 0 < f T := hft₀.trans_le (hf_mono le_rfl hT)
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < T))).le
  refine csSup_le ((subgaussianClass_nonempty (K := 2) le_rfl hM hσ).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  dsimp only
  set i₀ : Fin 2 := optArm ν
  set j : Fin 2 := secondOptArm ν le_rfl
  have hj_ne : j ≠ i₀ := secondOptArm_ne_optArm ν le_rfl
  have hreg_eq : randomPseudoRegret ν T =
      fun h : History 2 T ↦ armGap ν j * (pullCount j T h : ℝ) := by
    ext h
    rw [randomPseudoRegret_def, Finset.sum_eq_single j]
    · intro k _ hkj
      have hki : k = i₀ := by
        ext
        have hkv := k.isLt; have hiv := i₀.isLt; have hjv := j.isLt
        have h1 : k.val ≠ j.val := Fin.val_ne_of_ne hkj
        have h2 : j.val ≠ i₀.val := Fin.val_ne_of_ne hj_ne
        omega
      rw [hki, armGap_optArm, zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_univ j)).elim
  have hrv_eq : regretVariability (ucbFAlgorithm 2 f) ν T =
      armGap ν j * armPullStdDev (ucbFAlgorithm 2 f) ν T j := by
    rw [regretVariability_def, hreg_eq, variance_const_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (armGap_nonneg ν j), ← armPullStdDev_def]
  have hsd_j := (hsd ν hν j).2
  rw [secondBestFluidPulls_eq ν f T le_rfl] at hsd_j
  rw [hrv_eq]
  calc armGap ν j * armPullStdDev (ucbFAlgorithm 2 f) ν T j
      ≤ armGap ν j * (√2 * (2 - 1 : ℝ) * (Real.log (T : ℝ) / f T) * fluidPulls ν f T j) :=
        mul_le_mul_of_nonneg_left hsd_j (armGap_nonneg ν j)
    _ = (√2 * Real.log (T : ℝ) / f T) * (fluidPulls ν f T j * armGap ν j) := by ring
    _ ≤ (√2 * Real.log (T : ℝ) / f T) * (√(T : ℝ) * f T) :=
        mul_le_mul_of_nonneg_left (fluidPulls_mul_armGap_le ν f T j hfT.le)
          (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlogT_nn) hfT.le)
    _ = √2 * (√(T : ℝ) * Real.log (T : ℝ)) := by field_simp [hfT.ne']

/-- **Two-arm worst-case regret variability upper bound for `UCB-f`** under
`IsAdmissibleExploration f`. -/
theorem ucbF_twoArm_worstCaseRegretVariability_le {M σ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    ∀ᶠ T : ℕ in atTop,
      worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T ≤
        √2 * (√(T : ℝ) * Real.log (T : ℝ)) :=
  ucbF_twoArm_worstCaseRegretVariability_le_of_fluidGrowth hM hσ
    (hf.hasSubgaussianFluidGrowth hM le_rfl)

/-- **Asymptotic `O(\sqrt{T} \log T)` two-arm worst-case regret variability bound for `UCB-f`**
under `IsAdmissibleExploration f`. -/
theorem ucbF_twoArm_worstCaseRegretVariability_isBigO {M σ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) {f : ℕ → ℝ} (hf : IsAdmissibleExploration f) :
    (fun T : ℕ ↦ worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T) =O[atTop]
      fun T : ℕ ↦ √(T : ℝ) * Real.log (T : ℝ) := by
  have hev := ucbF_twoArm_worstCaseRegretVariability_le hM hσ hf
  obtain ⟨ν₀, hν₀⟩ := subgaussianClass_nonempty (K := 2) le_rfl hM hσ
  refine IsBigO.of_bound √2 ?_
  filter_upwards [hev, eventually_ge_atTop 1] with T hle hT1
  have hrv_nn : 0 ≤ worstCaseRegretVariability (ucbFAlgorithm 2 f) M σ T :=
    (regretVariability_nonneg _ ν₀ T).trans (le_worstCaseRegretVariability _ hν₀ T)
  have hrhs_nn : 0 ≤ √(T : ℝ) * Real.log (T : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast hT1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrv_nn, abs_of_nonneg hrhs_nn]
  exact hle

end Papers.arxiv_2602_07472
