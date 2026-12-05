module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2604_06909.StepSchedules

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mini-Batch Size Schedules, Counterexamples, and Asymptotic Convergence Rates

Formalizes the polynomial, exponential, and constant batch-size schedules, concrete counterexamples
and repaired partial-sum bounds, and quantitative and asymptotic convergence-rate estimates from
Sections 3.1 and 3.2.1 of Hideaki Iiduka, *Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for
Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`).

## Main declarations

- **Polynomial, exponential, and constant batch-size schedules**:
  `Papers.arxiv_2604_06909.polyBatchReal`, `Papers.arxiv_2604_06909.polyBatchReal_def`,
  `Papers.arxiv_2604_06909.polyBatchReal_apply`, `Papers.arxiv_2604_06909.polyBatchNat`,
  `Papers.arxiv_2604_06909.polyBatchNat_def`, `Papers.arxiv_2604_06909.polyBatchNat_apply`,
  `Papers.arxiv_2604_06909.expBatchReal`, `Papers.arxiv_2604_06909.expBatchReal_def`,
  `Papers.arxiv_2604_06909.expBatchReal_apply`, `Papers.arxiv_2604_06909.expBatchNat`,
  `Papers.arxiv_2604_06909.expBatchNat_def`, `Papers.arxiv_2604_06909.expBatchNat_apply`,
  `Papers.arxiv_2604_06909.polyBatchReal_pos`, `Papers.arxiv_2604_06909.polyBatchNat_pos`,
  `Papers.arxiv_2604_06909.expBatchReal_pos`, `Papers.arxiv_2604_06909.expBatchNat_pos`,
  `Papers.arxiv_2604_06909.cast_polyBatchNat`, `Papers.arxiv_2604_06909.cast_expBatchNat`,
  `Papers.arxiv_2604_06909.not_summable_const_inv_sqrt`.
- **Counterexamples and repaired partial-sum bounds**:
  `Papers.arxiv_2604_06909.not_summable_inv_sqrt_polyBatchNat_two`,
  `Papers.arxiv_2604_06909.not_summable_inv_sqrt_polyBatchReal_of_le_two`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_polyBatchNat_two_range_eleven_eq`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_polyBatchNat_two_gt_paper_bound`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_polyBatchReal_le`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_polyBatchReal_le_min`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_polyBatchReal`,
  `Papers.arxiv_2604_06909.tsum_inv_sqrt_polyBatchReal_le_min`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_of_polyBatchReal_le`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_le_min_of_polyBatchReal_le`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_ceil_polyBatchReal`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_ceil_polyBatchReal_le_min`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_polyBatchNat`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_polyBatchNat_le_min`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_expBatchNat_one_four_range_three_eq`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_expBatchNat_gt_paper_bound`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_expBatchNat_four_four_range_one_gt`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_expBatchReal`,
  `Papers.arxiv_2604_06909.tsum_inv_sqrt_expBatchReal`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_expBatchReal_le`,
  `Papers.arxiv_2604_06909.summable_inv_sqrt_expBatchNat`,
  `Papers.arxiv_2604_06909.sum_inv_sqrt_expBatchNat_le`.
- **Quantitative and asymptotic convergence-rate bounds**:
  `Papers.arxiv_2604_06909.constStepSize_rate_bound_le`,
  `Papers.arxiv_2604_06909.isBigO_constStepSize_rate`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_of_lt_half_sharp`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_of_lt_half`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_half`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_half_rpow`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_of_half_lt`,
  `Papers.arxiv_2604_06909.isBigO_diminishingStepSize_rate_one`.

## Source correspondence

Read against `iiduka2026_v1.tex` (`arXiv:2604.06909v1`):

- `\label{increasing}` and `\label{B_value}` (lines 818–837):
  `polyBatchReal`, `polyBatchNat`, `expBatchReal`, `expBatchNat`,
  `not_summable_const_inv_sqrt`, counterexamples, and repaired upper bounds.
- `\label{rate}` and Section 3.2.1 concrete convergence rates (lines 908–947):
  `constStepSize_rate_bound_le`, `isBigO_constStepSize_rate`,
  `isBigO_diminishingStepSize_rate_of_lt_half_sharp`,
  `isBigO_diminishingStepSize_rate_of_lt_half`,
  `isBigO_diminishingStepSize_rate_half`, `isBigO_diminishingStepSize_rate_half_rpow`,
  `isBigO_diminishingStepSize_rate_of_half_lt`, `isBigO_diminishingStepSize_rate_one`.

## Formalization Notes

In `arXiv:2604.06909v1`, Section 3.1 (`\label{increasing}` and `\label{B_value}`, lines 826–835) and
Section 3.2.1 (line 925):

1. For polynomial batch sizes `b_k = (a k + b_0)^c`, summability of `1 / √b_k = (a k + b_0)^{-c/2}`
   requires `c > 2` rather than `c > 1`. At `a = 1, b_0 = 1, c = 2`, the positive integer batch
   sequence `b_k = (k + 1)^2` yields the divergent harmonic series `∑ 1 / (k + 1)`
   (`not_summable_inv_sqrt_polyBatchNat_two`), and at `K = 11` its partial sum is `83711 / 27720`,
   exceeding the displayed bound `(2c - 1) / ((c - 1) min {a, b_0}) = 3`
   (`sum_inv_sqrt_polyBatchNat_two_gt_paper_bound`). For `c > 2`, the repaired upper bounds
   `1 / b_0^{c / 2} + 2 / (a (c - 2) b_0^{c / 2 - 1})` and
   `c / ((c - 2) (min a b_0)^{c / 2})` hold for all `K` (`sum_inv_sqrt_polyBatchReal_le`,
   `sum_inv_sqrt_polyBatchReal_le_min`).
2. For exponential batch sizes `b_k = b_0 δ^k` (`b_0 > 0, δ > 1`), the displayed bound
   `δ / ((δ - 1) b_0)` is the sum of `1 / b_k` rather than `1 / √b_k`. At `b_0 = 1, δ = 4, K = 3`
   (`b_k = 4^k`), `∑_{k=0}^2 1 / √b_k = 7 / 4 > 4 / 3 = δ / ((δ - 1) b_0)`
   (`sum_inv_sqrt_expBatchNat_gt_paper_bound`). The exact series value and universal partial-sum
   upper bound is `√δ / ((√δ - 1) √b_0)` (`tsum_inv_sqrt_expBatchReal`,
   `sum_inv_sqrt_expBatchReal_le`).
3. In Section 3.2.1 (line 925), for `a ∈ (0, 1 / 2)` the lower bound in `\label{diminishing}` has
   dominant term `((K + 1)^{1 - a} - 1) / (1 - a)` since `1 - a > 1 - 2a`, yielding the sharper
   asymptotic rate `O(1 / √(K^{1 - a}))` (`isBigO_diminishingStepSize_rate_of_lt_half_sharp`) in
   addition to the valid stated upper bound `O(1 / √(K^{1 - 2a}))`
   (`isBigO_diminishingStepSize_rate_of_lt_half`).
-/

@[expose] public section

namespace Papers.arxiv_2604_06909

open Filter Set Asymptotics
open scoped BigOperators

/-! ### 1. Batch-Size Schedule Definitions and Positivity -/

/-- Real-valued polynomial batch-size profile `(a k + b₀)^c`. -/
noncomputable def polyBatchReal (a b₀ c : ℝ) (k : ℕ) : ℝ :=
  (a * (k : ℝ) + b₀) ^ c

theorem polyBatchReal_def (a b₀ c : ℝ) :
    polyBatchReal a b₀ c = fun k : ℕ ↦ (a * (k : ℝ) + b₀) ^ c := rfl

@[simp, grind =]
theorem polyBatchReal_apply (a b₀ c : ℝ) (k : ℕ) :
    polyBatchReal a b₀ c k = (a * (k : ℝ) + b₀) ^ c := rfl

/-- Integer-valued polynomial batch-size schedule `(a k + b₀)^c`. -/
def polyBatchNat (a b₀ c : ℕ) (k : ℕ) : ℕ :=
  (a * k + b₀) ^ c

theorem polyBatchNat_def (a b₀ c : ℕ) :
    polyBatchNat a b₀ c = fun k ↦ (a * k + b₀) ^ c := rfl

@[simp, grind =]
theorem polyBatchNat_apply (a b₀ c : ℕ) (k : ℕ) :
    polyBatchNat a b₀ c k = (a * k + b₀) ^ c := rfl

/-- Real-valued exponential batch-size profile `b₀ δ^k`. -/
noncomputable def expBatchReal (b₀ δ : ℝ) (k : ℕ) : ℝ :=
  b₀ * δ ^ k

theorem expBatchReal_def (b₀ δ : ℝ) :
    expBatchReal b₀ δ = fun k ↦ b₀ * δ ^ k := rfl

@[simp, grind =]
theorem expBatchReal_apply (b₀ δ : ℝ) (k : ℕ) :
    expBatchReal b₀ δ k = b₀ * δ ^ k := rfl

/-- Integer-valued exponential batch-size schedule `b₀ δ^k`. -/
def expBatchNat (b₀ δ : ℕ) (k : ℕ) : ℕ :=
  b₀ * δ ^ k

theorem expBatchNat_def (b₀ δ : ℕ) :
    expBatchNat b₀ δ = fun k ↦ b₀ * δ ^ k := rfl

@[simp, grind =]
theorem expBatchNat_apply (b₀ δ : ℕ) (k : ℕ) :
    expBatchNat b₀ δ k = b₀ * δ ^ k := rfl

/-- Positivity of `polyBatchReal a b₀ c k` when `0 ≤ a` and `0 < b₀`. -/
theorem polyBatchReal_pos {a b₀ : ℝ} (ha : 0 ≤ a) (hb₀ : 0 < b₀) (c : ℝ) (k : ℕ) :
    0 < polyBatchReal a b₀ c k := by
  rw [polyBatchReal_apply]
  have hbase : 0 < a * (k : ℝ) + b₀ :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha (Nat.cast_nonneg k)) hb₀
  exact Real.rpow_pos_of_pos hbase c

/-- Positivity of `polyBatchNat a b₀ c k` when `0 < b₀`. -/
theorem polyBatchNat_pos (a : ℕ) {b₀ : ℕ} (hb₀ : 0 < b₀) (c k : ℕ) :
    0 < polyBatchNat a b₀ c k := by
  rw [polyBatchNat_apply]
  exact Nat.pow_pos (Nat.add_pos_right _ hb₀)

/-- Positivity of `expBatchReal b₀ δ k` when `0 < b₀` and `0 < δ`. -/
theorem expBatchReal_pos {b₀ δ : ℝ} (hb₀ : 0 < b₀) (hδ : 0 < δ) (k : ℕ) :
    0 < expBatchReal b₀ δ k := by
  rw [expBatchReal_apply]
  positivity

/-- Positivity of `expBatchNat b₀ δ k` when `0 < b₀` and `0 < δ`. -/
theorem expBatchNat_pos {b₀ δ : ℕ} (hb₀ : 0 < b₀) (hδ : 0 < δ) (k : ℕ) :
    0 < expBatchNat b₀ δ k := by
  rw [expBatchNat_apply]
  exact Nat.mul_pos hb₀ (Nat.pow_pos hδ)

/-- Cast bridge from `polyBatchNat` to `polyBatchReal`. -/
theorem cast_polyBatchNat (a b₀ c k : ℕ) :
    (polyBatchNat a b₀ c k : ℝ) = polyBatchReal (a : ℝ) (b₀ : ℝ) (c : ℝ) k := by
  simp [polyBatchNat_apply, polyBatchReal_apply, Real.rpow_natCast]

/-- Cast bridge from `expBatchNat` to `expBatchReal`. -/
theorem cast_expBatchNat (b₀ δ k : ℕ) :
    (expBatchNat b₀ δ k : ℝ) = expBatchReal (b₀ : ℝ) (δ : ℝ) k := by
  simp [expBatchNat_apply, expBatchReal_apply]

/-- A constant positive batch size `b > 0` fails the summability condition `∑ 1 / √b < ∞`. -/
theorem not_summable_const_inv_sqrt {b : ℕ} (hb : 0 < b) :
    ¬ Summable (fun _ ↦ 1 / Real.sqrt (b : ℝ) : ℕ → ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hne : (1 / Real.sqrt (b : ℝ) : ℝ) ≠ 0 := by positivity
  intro hs
  exact hne (tendsto_const_nhds_iff.mp hs.tendsto_atTop_zero)

/-! ### 2. Polynomial Batch-Size Counterexamples and Repaired Bounds -/

private lemma exists_rpow_mean_value_batch {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (s : ℝ) :
    ∃ c ∈ Set.Ioo x (x + d), ((x + d) ^ s - x ^ s) / d = s * c ^ (s - 1) := by
  have hxy : x < x + d := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ s) (Set.Icc x (x + d)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t s (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + d),
      HasDerivAt (fun u : ℝ ↦ u ^ s) (s * t ^ (s - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ s)
    (fun t : ℝ ↦ s * t ^ (s - 1)) hxy hcont hderiv
  refine ⟨c, hc, ?_⟩
  simpa [add_sub_cancel_left] using hslope.symm

private lemma inv_rpow_add_le_inv_rpow_sub_batch {x d p : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hp1 : 1 < p) :
    1 / (x + d) ^ p ≤ (1 / x ^ (p - 1) - 1 / (x + d) ^ (p - 1)) / (d * (p - 1)) := by
  obtain ⟨c, hc, hmv⟩ := exists_rpow_mean_value_batch hx hd (1 - p)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hsub : 1 - p - 1 = -p := by ring
  rw [hsub] at hmv
  have hc_pos : 0 < c := hx.trans hc.1
  have hxd_pos : 0 < x + d := by linarith
  have hc_ge : (x + d) ^ (-p) ≤ c ^ (-p) := by
    rw [Real.rpow_neg hxd_pos.le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos p)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  have hrew_x : x ^ (1 - p) = 1 / x ^ (p - 1) := by
    have hexp : 1 - p = -(p - 1) := by ring
    rw [hexp, Real.rpow_neg hx.le, one_div]
  have hrew_xd : (x + d) ^ (1 - p) = 1 / (x + d) ^ (p - 1) := by
    have hexp : 1 - p = -(p - 1) := by ring
    rw [hexp, Real.rpow_neg hxd_pos.le, one_div]
  have heq : 1 / x ^ (p - 1) - 1 / (x + d) ^ (p - 1) = d * (p - 1) * c ^ (-p) := by
    have h1 : (x + d) ^ (1 - p) - x ^ (1 - p) = (1 - p) * c ^ (-p) * d :=
      (div_eq_iff hd.ne').mp hmv
    rw [hrew_x, hrew_xd] at h1
    linear_combination -h1
  have hdp : 0 < d * (p - 1) := mul_pos hd hp_sub
  rw [le_div_iff₀ hdp, heq]
  calc
    1 / (x + d) ^ p * (d * (p - 1)) = d * (p - 1) * (x + d) ^ (-p) := by
      rw [Real.rpow_neg hxd_pos.le, one_div]
      ring
    _ ≤ d * (p - 1) * c ^ (-p) := mul_le_mul_of_nonneg_left hc_ge hdp.le

private lemma inv_sqrt_polyBatchReal_eq {a b₀ : ℝ} (ha : 0 ≤ a) (hb₀ : 0 < b₀)
    (c : ℝ) (k : ℕ) :
    1 / Real.sqrt (polyBatchReal a b₀ c k) = 1 / (a * (k : ℝ) + b₀) ^ (c / 2) := by
  rw [polyBatchReal_apply, Real.sqrt_eq_rpow]
  have hbase : 0 ≤ a * (k : ℝ) + b₀ :=
    add_nonneg (mul_nonneg ha (Nat.cast_nonneg k)) hb₀.le
  rw [← Real.rpow_mul hbase]
  ring_nf

private lemma not_summable_inv_succ : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg]
  have ht_add : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlog : ∀ K : ℕ, Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) := by
    intro K
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hl := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
      rw [Real.log_div hn2.ne' hn1.ne'] at hl
      have hdiff : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by field_simp; ring
      rw [hdiff] at hl
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  exact tendsto_atTop_mono hlog (Real.tendsto_log_atTop.comp ht_add)

/-- Counterexample to summability of `1 / √b_k` at `c = 2`: for the positive integer polynomial
batch schedule `b_k = (k + 1)^2` (`a = 1, b₀ = 1, c = 2 > 1`), `1 / √b_k = 1 / (k + 1)` is not
summable. -/
theorem not_summable_inv_sqrt_polyBatchNat_two :
    ¬ Summable (fun k ↦ 1 / Real.sqrt (polyBatchNat 1 1 2 k : ℝ)) := by
  have hsimp : (fun k : ℕ ↦ 1 / Real.sqrt (polyBatchNat 1 1 2 k : ℝ)) =
      fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    ext k
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp [polyBatchNat_apply, Real.sqrt_sq hk]
  rw [hsimp]
  exact not_summable_inv_succ

/-- General non-summability of `1 / √(polyBatchReal a b₀ c k)` for every `a > 0`, `b₀ > 0`, and
`c ≤ 2` (in particular for all `c ∈ (1, 2]`). -/
theorem not_summable_inv_sqrt_polyBatchReal_of_le_two {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : c ≤ 2) :
    ¬ Summable (fun k ↦ 1 / Real.sqrt (polyBatchReal a b₀ c k)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
  rw [← summable_nat_add_iff N]
  set M := a + (a * (N : ℝ) + b₀)
  have hM : 0 < M := by positivity
  intro hs
  have hharm : Summable (fun k : ℕ ↦ (1 / M) * (1 / ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    rw [inv_sqrt_polyBatchReal_eq ha.le hb₀ c (k + N)]
    have haN : 1 ≤ a * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN.le ha.le
      rw [mul_one_div_cancel ha.ne'] at hmul
      exact hmul
    have hbase_ge1 : 1 ≤ a * ((k + N : ℕ) : ℝ) + b₀ := by
      push_cast
      linarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)]
    have hbase_pos : 0 < a * ((k + N : ℕ) : ℝ) + b₀ := by linarith
    have hbase_le : a * ((k + N : ℕ) : ℝ) + b₀ ≤ M * ((k : ℝ) + 1) := by
      simp only [M]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hrpow_le : (a * ((k + N : ℕ) : ℝ) + b₀) ^ (c / 2) ≤
        (a * ((k + N : ℕ) : ℝ) + b₀) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
    rw [Real.rpow_one] at hrpow_le
    calc
      (1 / M) * (1 / ((k : ℝ) + 1)) = 1 / (M * ((k : ℝ) + 1)) := one_div_mul_one_div _ _
      _ ≤ 1 / (a * ((k + N : ℕ) : ℝ) + b₀) := one_div_le_one_div_of_le hbase_pos hbase_le
      _ ≤ 1 / (a * ((k + N : ℕ) : ℝ) + b₀) ^ (c / 2) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hbase_pos _) hrpow_le
  have h1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    refine (hharm.mul_left M).congr fun k ↦ ?_
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hM.ne', hk_ne]
  exact not_summable_inv_succ h1

/-- Exact evaluation of the `11`-term harmonic partial sum for the positive integer polynomial
batch schedule `b_k = (k + 1)^2` (`a = 1, b₀ = 1, c = 2`):
`∑_{k=0}^{10} 1 / √((k + 1)^2) = 83711 / 27720`. -/
theorem sum_inv_sqrt_polyBatchNat_two_range_eleven_eq :
    ∑ k ∈ Finset.range 11, 1 / Real.sqrt (polyBatchNat 1 1 2 k : ℝ) = 83711 / 27720 := by
  have hcongr : ∑ k ∈ Finset.range 11, 1 / Real.sqrt (polyBatchNat 1 1 2 k : ℝ) =
      ∑ k ∈ Finset.range 11, (1 : ℝ) / ((k : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp [polyBatchNat_apply, Real.sqrt_sq hk]
  rw [hcongr]
  norm_num [Finset.sum_range_succ]

/-- Counterexample to the displayed polynomial batch-sum bound at `a = 1, b₀ = 1, c = 2, K = 11`:
`∑_{k=0}^{10} 1 / √((k + 1)^2) = 83711 / 27720 > 3 = (2c - 1) / ((c - 1) min {a, b₀})`. -/
theorem sum_inv_sqrt_polyBatchNat_two_gt_paper_bound :
    (2 * (2 : ℝ) - 1) / ((2 - 1) * min (1 : ℝ) 1) <
      ∑ k ∈ Finset.range 11, 1 / Real.sqrt (polyBatchNat 1 1 2 k : ℝ) := by
  rw [sum_inv_sqrt_polyBatchNat_two_range_eleven_eq]
  norm_num

/-- Sharp repaired partial-sum upper bound for polynomial batch sizes with `a > 0`, `b₀ > 0`, and
`c > 2`:
`∑_{k=0}^{K-1} 1 / √((a k + b₀)^c) ≤ 1 / b₀^{c / 2} + 2 / (a (c - 2) b₀^{c / 2 - 1})`. -/
theorem sum_inv_sqrt_polyBatchReal_le {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (polyBatchReal a b₀ c k) ≤
      1 / b₀ ^ (c / 2) + 2 / (a * (c - 2) * b₀ ^ (c / 2 - 1)) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · rw [Finset.range_zero, Finset.sum_empty]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hp1 : 1 < c / 2 := by linarith
  have hc2 : 0 < c - 2 := by linarith
  suffices h : ∑ k ∈ Finset.range (m + 1), 1 / (a * (k : ℝ) + b₀) ^ (c / 2) ≤
      1 / b₀ ^ (c / 2) +
        (1 / b₀ ^ (c / 2 - 1) - 1 / (a * (m : ℝ) + b₀) ^ (c / 2 - 1)) /
          (a * (c / 2 - 1)) by
    have hcongr : ∑ k ∈ Finset.range (m + 1), 1 / Real.sqrt (polyBatchReal a b₀ c k) =
        ∑ k ∈ Finset.range (m + 1), 1 / (a * (k : ℝ) + b₀) ^ (c / 2) :=
      Finset.sum_congr rfl fun k _ ↦ inv_sqrt_polyBatchReal_eq ha.le hb₀ c k
    rw [hcongr]
    have hbase_m : 0 < a * (m : ℝ) + b₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le (Nat.cast_nonneg m)) hb₀
    have hdrop : (1 / b₀ ^ (c / 2 - 1) - 1 / (a * (m : ℝ) + b₀) ^ (c / 2 - 1)) /
          (a * (c / 2 - 1)) ≤
        (1 / b₀ ^ (c / 2 - 1)) / (a * (c / 2 - 1)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hpos_term : 0 ≤ 1 / (a * (m : ℝ) + b₀) ^ (c / 2 - 1) := by positivity
      linarith
    have hrew : (1 / b₀ ^ (c / 2 - 1)) / (a * (c / 2 - 1)) =
        2 / (a * (c - 2) * b₀ ^ (c / 2 - 1)) := by
      have hb_ne : b₀ ^ (c / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hb₀ _).ne'
      have ha_ne : a ≠ 0 := ha.ne'
      have hc2_ne : c - 2 ≠ 0 := hc2.ne'
      have hc_half : c / 2 - 1 = (c - 2) / 2 := by ring
      rw [hc_half]
      field_simp
    linarith
  clear hK
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hbase_n : 0 < a * (n : ℝ) + b₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le (Nat.cast_nonneg n)) hb₀
    have hstep := inv_rpow_add_le_inv_rpow_sub_batch hbase_n ha hp1
    have hcast : a * ((n + 1 : ℕ) : ℝ) + b₀ = a * (n : ℝ) + b₀ + a := by push_cast; ring
    rw [hcast]
    have hsplit :
        (1 / b₀ ^ (c / 2 - 1) - 1 / (a * (n : ℝ) + b₀ + a) ^ (c / 2 - 1)) /
            (a * (c / 2 - 1)) =
          (1 / b₀ ^ (c / 2 - 1) - 1 / (a * (n : ℝ) + b₀) ^ (c / 2 - 1)) /
              (a * (c / 2 - 1)) +
            (1 / (a * (n : ℝ) + b₀) ^ (c / 2 - 1) -
              1 / (a * (n : ℝ) + b₀ + a) ^ (c / 2 - 1)) / (a * (c / 2 - 1)) := by ring
    linarith

/-- Symmetric `min a b₀` upper bound for polynomial batch sizes with `a > 0`, `b₀ > 0`, and
`c > 2`:
`∑_{k=0}^{K-1} 1 / √((a k + b₀)^c) ≤ c / ((c - 2) (min a b₀)^{c / 2})`. -/
theorem sum_inv_sqrt_polyBatchReal_le_min {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (polyBatchReal a b₀ c k) ≤
      c / ((c - 2) * (min a b₀) ^ (c / 2)) := by
  set m := min a b₀
  have hm : 0 < m := lt_min ha hb₀
  have hc2 : 0 < c - 2 := by linarith
  have h1 : 1 / b₀ ^ (c / 2) ≤ 1 / m ^ (c / 2) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm _)
      (Real.rpow_le_rpow hm.le (min_le_right a b₀) (by linarith))
  have hm_prod : m ^ (c / 2) ≤ a * b₀ ^ (c / 2 - 1) := by
    have hsplit : m ^ (c / 2) = m * m ^ (c / 2 - 1) := by
      conv_lhs => rw [show c / 2 = 1 + (c / 2 - 1) by ring]
      rw [Real.rpow_add hm, Real.rpow_one]
    rw [hsplit]
    exact mul_le_mul (min_le_left a b₀)
      (Real.rpow_le_rpow hm.le (min_le_right a b₀) (by linarith))
      (Real.rpow_nonneg hm.le _) ha.le
  have h2 : 2 / (a * (c - 2) * b₀ ^ (c / 2 - 1)) ≤ 2 / ((c - 2) * m ^ (c / 2)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      (c - 2) * m ^ (c / 2) ≤ (c - 2) * (a * b₀ ^ (c / 2 - 1)) :=
        mul_le_mul_of_nonneg_left hm_prod hc2.le
      _ = a * (c - 2) * b₀ ^ (c / 2 - 1) := by ring
  have hcomb : 1 / m ^ (c / 2) + 2 / ((c - 2) * m ^ (c / 2)) =
      c / ((c - 2) * m ^ (c / 2)) := by
    have hm_ne : m ^ (c / 2) ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hc2_ne : c - 2 ≠ 0 := hc2.ne'
    field_simp
    ring
  calc
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (polyBatchReal a b₀ c k) ≤
        1 / b₀ ^ (c / 2) + 2 / (a * (c - 2) * b₀ ^ (c / 2 - 1)) :=
      sum_inv_sqrt_polyBatchReal_le ha hb₀ hc K
    _ ≤ 1 / m ^ (c / 2) + 2 / ((c - 2) * m ^ (c / 2)) := add_le_add h1 h2
    _ = c / ((c - 2) * m ^ (c / 2)) := hcomb

/-- For `a > 0`, `b₀ > 0`, and `c > 2`, `k ↦ 1 / √(polyBatchReal a b₀ c k)` is summable. -/
theorem summable_inv_sqrt_polyBatchReal {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) :
    Summable (fun k ↦ 1 / Real.sqrt (polyBatchReal a b₀ c k)) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (sum_inv_sqrt_polyBatchReal_le_min ha hb₀ hc)

/-- Infinite-series upper bound for polynomial batch sizes with `a > 0`, `b₀ > 0`, and `c > 2`. -/
theorem tsum_inv_sqrt_polyBatchReal_le_min {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) :
    ∑' k, 1 / Real.sqrt (polyBatchReal a b₀ c k) ≤ c / ((c - 2) * (min a b₀) ^ (c / 2)) :=
  (summable_inv_sqrt_polyBatchReal ha hb₀ hc).tsum_le_of_sum_range_le
    (sum_inv_sqrt_polyBatchReal_le_min ha hb₀ hc)

/-- Any integer batch-size sequence dominating `polyBatchReal a b₀ c` with `a > 0`, `b₀ > 0`, and
`c > 2` satisfies `Summable (fun k ↦ 1 / √b_k)`. -/
theorem summable_inv_sqrt_of_polyBatchReal_le {a b₀ c : ℝ} {b : ℕ → ℕ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c)
    (hb : ∀ k, polyBatchReal a b₀ c k ≤ (b k : ℝ)) :
    Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_inv_sqrt_polyBatchReal ha hb₀ hc)
  have hp : 0 < polyBatchReal a b₀ c k := polyBatchReal_pos ha.le hb₀ c k
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt (hb k))

/-- Partial-sum upper bound for any integer batch-size sequence dominating `polyBatchReal a b₀ c`
with `a > 0`, `b₀ > 0`, and `c > 2`. -/
theorem sum_inv_sqrt_le_min_of_polyBatchReal_le {a b₀ c : ℝ} {b : ℕ → ℕ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c)
    (hb : ∀ k, polyBatchReal a b₀ c k ≤ (b k : ℝ)) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (b k : ℝ) ≤
      c / ((c - 2) * (min a b₀) ^ (c / 2)) := by
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_inv_sqrt_polyBatchReal_le_min ha hb₀ hc K)
  have hp : 0 < polyBatchReal a b₀ c k := polyBatchReal_pos ha.le hb₀ c k
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt (hb k))

/-- Summability of `1 / √⌈(a k + b₀)^c⌉₊` for `a > 0`, `b₀ > 0`, and `c > 2`. -/
theorem summable_inv_sqrt_ceil_polyBatchReal {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) :
    Summable (fun k ↦ 1 / Real.sqrt (Nat.ceil (polyBatchReal a b₀ c k) : ℝ)) :=
  summable_inv_sqrt_of_polyBatchReal_le ha hb₀ hc fun _ ↦ Nat.le_ceil _

/-- Partial-sum bound for `1 / √⌈(a k + b₀)^c⌉₊` when `a > 0`, `b₀ > 0`, and `c > 2`. -/
theorem sum_inv_sqrt_ceil_polyBatchReal_le_min {a b₀ c : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 2 < c) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (Nat.ceil (polyBatchReal a b₀ c k) : ℝ) ≤
      c / ((c - 2) * (min a b₀) ^ (c / 2)) :=
  sum_inv_sqrt_le_min_of_polyBatchReal_le ha hb₀ hc (fun _ ↦ Nat.le_ceil _) K

/-- Summability of `1 / √(polyBatchNat a b₀ c k)` for positive integer parameters `a > 0`,
`b₀ > 0`, and integer exponent `c ≥ 3`. -/
theorem summable_inv_sqrt_polyBatchNat {a b₀ c : ℕ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 3 ≤ c) :
    Summable (fun k ↦ 1 / Real.sqrt (polyBatchNat a b₀ c k : ℝ)) := by
  have hc_real : (2 : ℝ) < (c : ℝ) := by
    have h3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  exact summable_inv_sqrt_of_polyBatchReal_le (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb₀)
    hc_real fun k ↦ (cast_polyBatchNat a b₀ c k).ge

/-- Partial-sum upper bound for `1 / √(polyBatchNat a b₀ c k)` when `a > 0`, `b₀ > 0`, and
`c ≥ 3`. -/
theorem sum_inv_sqrt_polyBatchNat_le_min {a b₀ c : ℕ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hc : 3 ≤ c) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (polyBatchNat a b₀ c k : ℝ) ≤
      (c : ℝ) / (((c : ℝ) - 2) * (min (a : ℝ) (b₀ : ℝ)) ^ ((c : ℝ) / 2)) := by
  have hc_real : (2 : ℝ) < (c : ℝ) := by
    have h3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  exact sum_inv_sqrt_le_min_of_polyBatchReal_le (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb₀)
    hc_real (fun k ↦ (cast_polyBatchNat a b₀ c k).ge) K

/-! ### 3. Exponential Batch-Size Counterexamples and Repaired Bounds -/

/-- Exact evaluation of `∑_{k=0}^2 1 / √(4^k) = 7 / 4` for the positive integer exponential batch
schedule `expBatchNat 1 4 k = 4^k`. -/
theorem sum_inv_sqrt_expBatchNat_one_four_range_three_eq :
    ∑ k ∈ Finset.range 3, 1 / Real.sqrt (expBatchNat 1 4 k : ℝ) = 7 / 4 := by
  have h0 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
  have h1 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, expBatchNat_apply]
  norm_num [h0, h1, h2]

/-- Counterexample to the displayed exponential batch-sum bound at `b₀ = 1, δ = 4, K = 3`:
`∑_{k=0}^2 1 / √(4^k) = 7 / 4 > 4 / 3 = δ / ((δ - 1) b₀)`. -/
theorem sum_inv_sqrt_expBatchNat_gt_paper_bound :
    (4 : ℝ) / ((4 - 1) * 1) <
      ∑ k ∈ Finset.range 3, 1 / Real.sqrt (expBatchNat 1 4 k : ℝ) := by
  rw [sum_inv_sqrt_expBatchNat_one_four_range_three_eq]
  norm_num

/-- Single-term (`K = 1`) counterexample to the displayed exponential batch-sum bound at
`b₀ = 4, δ = 4`: `1 / √4 = 1 / 2 > 1 / 3 = 4 / ((4 - 1) * 4)`. -/
theorem sum_inv_sqrt_expBatchNat_four_four_range_one_gt :
    (4 : ℝ) / ((4 - 1) * 4) <
      ∑ k ∈ Finset.range 1, 1 / Real.sqrt (expBatchNat 4 4 k : ℝ) := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_range_one, expBatchNat_apply, pow_zero, mul_one, Nat.cast_ofNat, h4]
  norm_num

private lemma inv_sqrt_expBatchReal_eq {b₀ δ : ℝ} (hb₀ : 0 < b₀) (hδ : 0 < δ) (k : ℕ) :
    1 / Real.sqrt (expBatchReal b₀ δ k) = (1 / Real.sqrt b₀) * (1 / Real.sqrt δ) ^ k := by
  have hsqrt_pow : Real.sqrt (δ ^ k) = (Real.sqrt δ) ^ k := by
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hδ.le n), ih, pow_succ]
  rw [expBatchReal_apply, Real.sqrt_mul hb₀.le, hsqrt_pow, one_div_pow]
  ring

/-- For `b₀ > 0` and `δ > 1`, `k ↦ 1 / √(expBatchReal b₀ δ k)` is summable. -/
theorem summable_inv_sqrt_expBatchReal {b₀ δ : ℝ} (hb₀ : 0 < b₀) (hδ : 1 < δ) :
    Summable (fun k ↦ 1 / Real.sqrt (expBatchReal b₀ δ k)) := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hsqrt_gt1 : 1 < Real.sqrt δ := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hδ
  have hratio_lt1 : 1 / Real.sqrt δ < 1 := (div_lt_one (by positivity)).mpr hsqrt_gt1
  simp_rw [inv_sqrt_expBatchReal_eq hb₀ hδ_pos]
  exact (summable_geometric_of_lt_one (by positivity) hratio_lt1).mul_left _

/-- Exact infinite-series sum for exponential batch sizes with `b₀ > 0` and `δ > 1`:
`∑' k, 1 / √(b₀ δ^k) = √δ / ((√δ - 1) √b₀)`. -/
theorem tsum_inv_sqrt_expBatchReal {b₀ δ : ℝ} (hb₀ : 0 < b₀) (hδ : 1 < δ) :
    ∑' k, 1 / Real.sqrt (expBatchReal b₀ δ k) =
      Real.sqrt δ / ((Real.sqrt δ - 1) * Real.sqrt b₀) := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hsqrt_gt1 : 1 < Real.sqrt δ := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hδ
  have hsqrt_pos : 0 < Real.sqrt δ := zero_lt_one.trans hsqrt_gt1
  have hsqrt_b0_pos : 0 < Real.sqrt b₀ := Real.sqrt_pos.mpr hb₀
  have hsub_pos : 0 < Real.sqrt δ - 1 := sub_pos.mpr hsqrt_gt1
  have hratio_lt1 : 1 / Real.sqrt δ < 1 := (div_lt_one hsqrt_pos).mpr hsqrt_gt1
  simp_rw [inv_sqrt_expBatchReal_eq hb₀ hδ_pos]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hratio_lt1]
  have h1 : (1 - 1 / Real.sqrt δ) ≠ 0 := by
    have hgt : 0 < 1 - 1 / Real.sqrt δ := sub_pos.mpr hratio_lt1
    exact hgt.ne'
  field_simp [hsqrt_pos.ne', hsqrt_b0_pos.ne', hsub_pos.ne', h1]

/-- Sharp repaired partial-sum upper bound for exponential batch sizes with `b₀ > 0` and `δ > 1`:
`∑_{k=0}^{K-1} 1 / √(b₀ δ^k) ≤ √δ / ((√δ - 1) √b₀)`. -/
theorem sum_inv_sqrt_expBatchReal_le {b₀ δ : ℝ} (hb₀ : 0 < b₀) (hδ : 1 < δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (expBatchReal b₀ δ k) ≤
      Real.sqrt δ / ((Real.sqrt δ - 1) * Real.sqrt b₀) := by
  rw [← tsum_inv_sqrt_expBatchReal hb₀ hδ]
  exact (summable_inv_sqrt_expBatchReal hb₀ hδ).sum_le_tsum (Finset.range K)
    fun _ _ ↦ by positivity

/-- Summability of `1 / √(expBatchNat b₀ δ k)` for positive integer `b₀ > 0` and `δ > 1`. -/
theorem summable_inv_sqrt_expBatchNat {b₀ δ : ℕ} (hb₀ : 0 < b₀) (hδ : 1 < δ) :
    Summable (fun k ↦ 1 / Real.sqrt (expBatchNat b₀ δ k : ℝ)) := by
  simp_rw [cast_expBatchNat]
  exact summable_inv_sqrt_expBatchReal (Nat.cast_pos.mpr hb₀) (by exact_mod_cast hδ)

/-- Partial-sum upper bound for `1 / √(expBatchNat b₀ δ k)` when `b₀ > 0` and `δ > 1`. -/
theorem sum_inv_sqrt_expBatchNat_le {b₀ δ : ℕ} (hb₀ : 0 < b₀) (hδ : 1 < δ) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / Real.sqrt (expBatchNat b₀ δ k : ℝ) ≤
      Real.sqrt (δ : ℝ) / ((Real.sqrt (δ : ℝ) - 1) * Real.sqrt (b₀ : ℝ)) := by
  simp_rw [cast_expBatchNat]
  exact sum_inv_sqrt_expBatchReal_le (Nat.cast_pos.mpr hb₀) (by exact_mod_cast hδ) K

/-! ### 4. Quantitative and Asymptotic Convergence-Rate Bounds -/

/-- Quantitative rate upper bound for a constant step size `α ∈ (0, 1)` combined with any positive
batch-size schedule satisfying `∀ K, ∑_{k=0}^{K-1} 1 / √b_k ≤ B`:
`√(D + σ^2 ∑' k, α / b_k) / √(∑_{k=0}^{K-1} α (1 - α)) ≤ √((D + σ^2 α B) / (α (1 - α) K))`. -/
theorem constStepSize_rate_bound_le {α D σ B : ℝ} {b : ℕ → ℕ} {K : ℕ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hD : 0 ≤ D) (hb : ∀ k, 0 < b k)
    (hB : ∀ n, ∑ k ∈ Finset.range n, 1 / Real.sqrt (b k : ℝ) ≤ B) (hK : 0 < K) :
    Real.sqrt (D + σ ^ 2 * ∑' k, constStepSize α k / (b k : ℝ)) /
        Real.sqrt (∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k)) ≤
      Real.sqrt ((D + σ ^ 2 * α * B) / (α * (1 - α) * (K : ℝ))) := by
  rw [sum_constStepSize_mul_one_sub]
  have hden_pos : 0 < α * (1 - α) * (K : ℝ) :=
    mul_pos (mul_pos hα.1 (sub_pos.mpr hα.2)) (Nat.cast_pos.mpr hK)
  have hs_sqrt : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hB
  have hs_inv : Summable (fun k ↦ 1 / (b k : ℝ)) := by
    have h1 : ∀ k, constStepSize (1 / 2) k ∈ Set.Ioc (0 : ℝ) 1 := fun _ ↦ by
      simp [constStepSize_apply]; norm_num
    have hs_half := summable_div_batch_of_summable_inv_sqrt h1 hb hs_sqrt
    have hmul := hs_half.mul_left 2
    refine hmul.congr fun k ↦ ?_
    simp [constStepSize_apply]
    ring
  have htsum_inv_le : ∑' k, 1 / (b k : ℝ) ≤ B := by
    refine hs_inv.tsum_le_of_sum_range_le fun n ↦ (Finset.sum_le_sum fun k _ ↦ ?_).trans (hB n)
    have hb1 : (1 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hb k
    have hsqrt_ge1 : 1 ≤ Real.sqrt (b k : ℝ) := by simpa using Real.sqrt_le_sqrt hb1
    have hsqrt_pos : 0 < Real.sqrt (b k : ℝ) := by positivity
    have hsqrt_le : Real.sqrt (b k : ℝ) ≤ (b k : ℝ) := by
      calc
        Real.sqrt (b k : ℝ) = 1 * Real.sqrt (b k : ℝ) := (one_mul _).symm
        _ ≤ Real.sqrt (b k : ℝ) * Real.sqrt (b k : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge1 hsqrt_pos.le
        _ = (b k : ℝ) := Real.mul_self_sqrt (by positivity)
    exact one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have htsum_eq : ∑' k, constStepSize α k / (b k : ℝ) = α * ∑' k, 1 / (b k : ℝ) := by
    have hfun : (fun k ↦ constStepSize α k / (b k : ℝ)) = fun k ↦ α * (1 / (b k : ℝ)) := by
      ext k; simp [div_eq_mul_inv]
    rw [hfun, tsum_mul_left]
  have hnum_le : D + σ ^ 2 * ∑' k, constStepSize α k / (b k : ℝ) ≤ D + σ ^ 2 * α * B := by
    rw [htsum_eq]
    have hαB : α * ∑' k, 1 / (b k : ℝ) ≤ α * B :=
      mul_le_mul_of_nonneg_left htsum_inv_le hα.1.le
    have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
    nlinarith
  have hnum_nonneg : 0 ≤ D + σ ^ 2 * ∑' k, constStepSize α k / (b k : ℝ) := by
    have htsum_nonneg : 0 ≤ ∑' k, constStepSize α k / (b k : ℝ) :=
      tsum_nonneg fun k ↦ div_nonneg hα.1.le (Nat.cast_nonneg _)
    positivity
  rw [← Real.sqrt_div hnum_nonneg]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_le hden_pos.le)

private lemma isBigO_div_sqrt_of_eventually_ge {S φ : ℕ → ℝ} (C : ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ K in atTop, 0 < φ K ∧ c * φ K ≤ S K) :
    (fun K ↦ C / Real.sqrt (S K)) =O[atTop] (fun K ↦ 1 / Real.sqrt (φ K)) := by
  refine IsBigO.of_bound (|C| / Real.sqrt c) ?_
  filter_upwards [h] with K ⟨hφ, hS⟩
  have hcφ : 0 < c * φ K := mul_pos hc hφ
  have hSK : 0 < S K := hcφ.trans_le hS
  have hsqrt_c : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsqrt_φ : 0 < Real.sqrt (φ K) := Real.sqrt_pos.mpr hφ
  have hsqrt_S : 0 < Real.sqrt (S K) := Real.sqrt_pos.mpr hSK
  have hprod_le : Real.sqrt c * Real.sqrt (φ K) ≤ Real.sqrt (S K) := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt hS
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hsqrt_S,
    abs_of_pos (one_div_pos.mpr hsqrt_φ)]
  calc
    |C| / Real.sqrt (S K) ≤ |C| / (Real.sqrt c * Real.sqrt (φ K)) :=
      div_le_div_of_nonneg_left (abs_nonneg C) (mul_pos hsqrt_c hsqrt_φ) hprod_le
    _ = |C| / Real.sqrt c * (1 / Real.sqrt (φ K)) := by ring

/-- For a constant step size `α ∈ (0, 1)`, the rate bound
`C / √(∑_{k=0}^{K-1} α_k (1 - α_k))` is `O(1 / √K)` as `K → ∞`. -/
theorem isBigO_constStepSize_rate (C : ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun K ↦ C / Real.sqrt (∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt (K : ℝ)) := by
  refine isBigO_div_sqrt_of_eventually_ge C (mul_pos hα.1 (sub_pos.mpr hα.2)) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [sum_constStepSize_mul_one_sub]
  exact ⟨Nat.cast_pos.mpr hK, le_rfl⟩

/-- Sharp asymptotic convergence rate for diminishing step sizes `α_k = (k + 1)^{-a}` with
`a ∈ (0, 1 / 2)`: `C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / √(K^{1 - a}))`. -/
theorem isBigO_diminishingStepSize_rate_of_lt_half_sharp (C : ℝ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - a))) := by
  have hc : 0 < 1 / (2 * (1 - a)) := by
    have h1a : 0 < 1 - a := by linarith [ha.2]
    positivity
  exact isBigO_div_sqrt_of_eventually_ge C hc (eventually_diminishing_lt_half_ge ha)

/-- Stated asymptotic convergence rate for diminishing step sizes `α_k = (k + 1)^{-a}` with
`a ∈ (0, 1 / 2)`: `C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / √(K^{1 - 2a}))`. -/
theorem isBigO_diminishingStepSize_rate_of_lt_half (C : ℝ) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - 2 * a))) := by
  have hc : 0 < 1 / (2 * (1 - a)) := by
    have h1a : 0 < 1 - a := by linarith [ha.2]
    positivity
  refine isBigO_div_sqrt_of_eventually_ge C hc ?_
  filter_upwards [eventually_ge_atTop 1, eventually_diminishing_lt_half_ge ha] with K hK ⟨_, hS⟩
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hrpow_le : (K : ℝ) ^ (1 - 2 * a) ≤ (K : ℝ) ^ (1 - a) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith [ha.1])
  exact ⟨Real.rpow_pos_of_pos hK_pos _,
    (mul_le_mul_of_nonneg_left hrpow_le hc.le).trans hS⟩

/-- Asymptotic convergence rate for diminishing step sizes `α_k = (k + 1)^{-1/2}` (`a = 1 / 2`):
`C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / √(√K - log K))`. -/
theorem isBigO_diminishingStepSize_rate_half (C : ℝ) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K,
          diminishingStepSize (1 / 2) k * (1 - diminishingStepSize (1 / 2) k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt (Real.sqrt (K : ℝ) - Real.log (K : ℝ))) := by
  refine isBigO_div_sqrt_of_eventually_ge C (c := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_diminishing_half_ge] with K hK ⟨hpos, hS⟩
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg hK1
  refine ⟨hpos, ?_⟩
  linarith

/-- Simplified power-law asymptotic convergence rate for diminishing step sizes with `a = 1 / 2`:
`C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / K^{1 / 4})`. -/
theorem isBigO_diminishingStepSize_rate_half_rpow (C : ℝ) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K,
          diminishingStepSize (1 / 2) k * (1 - diminishingStepSize (1 / 2) k)))
      =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ) ^ (1 / 4 : ℝ)) := by
  have hbig : (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K,
          diminishingStepSize (1 / 2) k * (1 - diminishingStepSize (1 / 2) k)))
      =O[atTop] (fun K ↦ 1 / Real.sqrt (Real.sqrt (K : ℝ))) := by
    refine isBigO_div_sqrt_of_eventually_ge C (c := 1 / 2) (by norm_num) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_diminishing_half_ge] with K hK ⟨_, hS⟩
    exact ⟨Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK), hS⟩
  refine hbig.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hK_nonneg]
  norm_num

/-- Asymptotic convergence rate for diminishing step sizes `α_k = (k + 1)^{-a}` with
`a ∈ (1 / 2, 1)`: `C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / √(K^{1 - a}))`. -/
theorem isBigO_diminishingStepSize_rate_of_half_lt (C : ℝ) {a : ℝ}
    (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt ((K : ℝ) ^ (1 - a))) := by
  have hc : 0 < 1 / (2 * (1 - a)) := by
    have h1a : 0 < 1 - a := by linarith [ha.2]
    positivity
  exact isBigO_div_sqrt_of_eventually_ge C hc (eventually_diminishing_half_lt_ge ha)

/-- Asymptotic convergence rate for diminishing step sizes `α_k = (k + 1)^{-1}` (`a = 1`):
`C / √(∑_{k=0}^{K-1} α_k (1 - α_k)) = O(1 / √(log K))`. -/
theorem isBigO_diminishingStepSize_rate_one (C : ℝ) :
    (fun K ↦ C / Real.sqrt
        (∑ k ∈ Finset.range K, diminishingStepSize 1 k * (1 - diminishingStepSize 1 k)))
      =O[atTop] (fun K : ℕ ↦ 1 / Real.sqrt (Real.log (K : ℝ))) := by
  refine isBigO_div_sqrt_of_eventually_ge C (c := 1 / 2) (by norm_num) ?_
  have ht_log : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht_log.eventually_ge_atTop 4] with K hK hlog4
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log hK_pos (by linarith)
  have hbase := sum_diminishingStepSize_mul_one_sub_ge_one hK
  refine ⟨by linarith, by linarith⟩

end Papers.arxiv_2604_06909
