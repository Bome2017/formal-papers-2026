module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Mini-Batch Stochastic Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point
Problems", arXiv:2604.06909 (v1), https://arxiv.org/abs/2604.06909. Original paper copyright (c)
2026 Hideaki Iiduka, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step-Size Schedules and Partial-Sum Estimates for Mini-Batch Stochastic Krasnosel'skiĭ–Mann

Formalizes the step-size condition implications, constant step-size schedule, and diminishing
power-law step-size schedule from Sections 3.1 and 3.2.1 of Hideaki Iiduka, *Mini-Batch Stochastic
Krasnosel'skiĭ-Mann Algorithm for Nonexpansive Fixed Point Problems* (`arXiv:2604.06909v1`).

## Main declarations

- **Schedule condition implications and step-sum ratios**:
  `Papers.arxiv_2604_06909.div_batch_le_inv_sqrt`,
  `Papers.arxiv_2604_06909.summable_div_batch_of_summable_inv_sqrt`,
  `Papers.arxiv_2604_06909.tsum_div_batch_le_tsum_inv_sqrt`,
  `Papers.arxiv_2604_06909.sum_div_batch_le_of_sum_inv_sqrt_le`,
  `Papers.arxiv_2604_06909.tsum_div_batch_le_of_sum_inv_sqrt_le`,
  `Papers.arxiv_2604_06909.sum_mul_one_sub_pos`,
  `Papers.arxiv_2604_06909.sum_mul_one_sub_le_sum`,
  `Papers.arxiv_2604_06909.one_le_sum_div_sum_mul_one_sub`.
- **Constant step-size schedule**:
  `Papers.arxiv_2604_06909.constStepSize`, `Papers.arxiv_2604_06909.constStepSize_def`,
  `Papers.arxiv_2604_06909.constStepSize_apply`,
  `Papers.arxiv_2604_06909.sum_constStepSize_mul_one_sub`,
  `Papers.arxiv_2604_06909.tendsto_sum_constStepSize_mul_one_sub_atTop`,
  `Papers.arxiv_2604_06909.not_summable_constStepSize_mul_one_sub`.
- **Diminishing power-law step-size schedule**:
  `Papers.arxiv_2604_06909.diminishingStepSize`,
  `Papers.arxiv_2604_06909.diminishingStepSize_def`,
  `Papers.arxiv_2604_06909.diminishingStepSize_apply`,
  `Papers.arxiv_2604_06909.diminishingStepSize_zero`,
  `Papers.arxiv_2604_06909.diminishingStepSize_mem_Ioc`,
  `Papers.arxiv_2604_06909.diminishingStepSize_mem_Ioo`,
  `Papers.arxiv_2604_06909.sum_diminishingStepSize_mul_one_sub_ge_of_lt_half`,
  `Papers.arxiv_2604_06909.sum_diminishingStepSize_mul_one_sub_ge_half`,
  `Papers.arxiv_2604_06909.sum_diminishingStepSize_mul_one_sub_ge_of_half_lt`,
  `Papers.arxiv_2604_06909.sum_diminishingStepSize_mul_one_sub_ge_one`,
  `Papers.arxiv_2604_06909.eventually_diminishing_lt_half_ge`,
  `Papers.arxiv_2604_06909.eventually_diminishing_half_ge`,
  `Papers.arxiv_2604_06909.eventually_diminishing_half_lt_ge`,
  `Papers.arxiv_2604_06909.tendsto_sum_diminishingStepSize_mul_one_sub_atTop`,
  `Papers.arxiv_2604_06909.not_summable_diminishingStepSize_mul_one_sub`.

## Source correspondence

Read against `iiduka2026_v1.tex` (`arXiv:2604.06909v1`):

- Theorem 3.1 step-size condition and proof step `∑ α_k / b_k ≤ ∑ 1 / √b_k` (Section 3.1,
  lines 765–773):
  `summable_div_batch_of_summable_inv_sqrt`, `tsum_div_batch_le_tsum_inv_sqrt`,
  `sum_div_batch_le_of_sum_inv_sqrt_le`, `tsum_div_batch_le_of_sum_inv_sqrt_le`.
- Constant step-size condition and partial-sum identity (Section 3.1, lines 787–796):
  `constStepSize`, `sum_constStepSize_mul_one_sub`,
  `tendsto_sum_constStepSize_mul_one_sub_atTop`, `not_summable_constStepSize_mul_one_sub`.
- Diminishing step-size condition and lower bounds (Section 3.1, lines 798–816):
  `diminishingStepSize`, `sum_diminishingStepSize_mul_one_sub_ge_of_lt_half`,
  `sum_diminishingStepSize_mul_one_sub_ge_half`,
  `sum_diminishingStepSize_mul_one_sub_ge_of_half_lt`,
  `sum_diminishingStepSize_mul_one_sub_ge_one`,
  `tendsto_sum_diminishingStepSize_mul_one_sub_atTop`,
  `not_summable_diminishingStepSize_mul_one_sub`.
- Step-sum ratio `1 ≤ (∑ α_k) / (∑ α_k (1 - α_k))` (Section 3.2.1, line 947):
  `one_le_sum_div_sum_mul_one_sub`.

## Formalization Notes

None in this module; schedule-related errata appear in `BatchSchedules.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_06909

open Filter Set
open scoped BigOperators

/-! ### 1. Schedule Condition Implications and Step-Sum Ratios -/

/-- For a step-size sequence `α_k ∈ (0, 1]` and positive integer batch sizes `b_k ≥ 1`, each term
satisfies `α_k / b_k ≤ 1 / √b_k`. -/
theorem div_batch_le_inv_sqrt {α : ℕ → ℝ} {b : ℕ → ℕ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (hb : ∀ k, 0 < b k) (k : ℕ) :
    α k / (b k : ℝ) ≤ 1 / Real.sqrt (b k : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hb k
  have hb_pos : (0 : ℝ) < (b k : ℝ) := by positivity
  have hsqrt_ge_one : 1 ≤ Real.sqrt (b k : ℝ) := by
    simpa using Real.sqrt_le_sqrt hb1
  have hsqrt_pos : 0 < Real.sqrt (b k : ℝ) := by positivity
  have hsqrt_le : Real.sqrt (b k : ℝ) ≤ (b k : ℝ) := by
    calc
      Real.sqrt (b k : ℝ) = 1 * Real.sqrt (b k : ℝ) := (one_mul _).symm
      _ ≤ Real.sqrt (b k : ℝ) * Real.sqrt (b k : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_ge_one hsqrt_pos.le
      _ = (b k : ℝ) := Real.mul_self_sqrt hb_pos.le
  calc
    α k / (b k : ℝ) ≤ 1 / (b k : ℝ) :=
      div_le_div_of_nonneg_right (hα k).2 hb_pos.le
    _ ≤ 1 / Real.sqrt (b k : ℝ) :=
      one_div_le_one_div_of_le hsqrt_pos hsqrt_le

/-- If `α_k ∈ (0, 1]`, `b_k ≥ 1`, and `∑ 1 / √b_k` is summable, then `∑ α_k / b_k` is summable. -/
theorem summable_div_batch_of_summable_inv_sqrt {α : ℕ → ℝ} {b : ℕ → ℕ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (hb : ∀ k, 0 < b k)
    (hs : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    Summable (fun k ↦ α k / (b k : ℝ)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg (hα k).1.le (Nat.cast_nonneg _))
    (div_batch_le_inv_sqrt hα hb) hs

/-- Under `α_k ∈ (0, 1]`, `b_k ≥ 1`, and summability of `1 / √b_k`,
`∑' k, α_k / b_k ≤ ∑' k, 1 / √b_k`. -/
theorem tsum_div_batch_le_tsum_inv_sqrt {α : ℕ → ℝ} {b : ℕ → ℕ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (hb : ∀ k, 0 < b k)
    (hs : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ))) :
    ∑' k, α k / (b k : ℝ) ≤ ∑' k, 1 / Real.sqrt (b k : ℝ) :=
  (summable_div_batch_of_summable_inv_sqrt hα hb hs).tsum_le_tsum
    (div_batch_le_inv_sqrt hα hb) hs

/-- If `α_k ∈ (0, 1]`, `b_k ≥ 1`, and every partial sum of `1 / √b_k` is at most `B`, then every
partial sum of `α_k / b_k` is at most `B`. -/
theorem sum_div_batch_le_of_sum_inv_sqrt_le {α : ℕ → ℝ} {b : ℕ → ℕ} {B : ℝ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (hb : ∀ k, 0 < b k)
    (hB : ∀ K, ∑ k ∈ Finset.range K, 1 / Real.sqrt (b k : ℝ) ≤ B) (K : ℕ) :
    ∑ k ∈ Finset.range K, α k / (b k : ℝ) ≤ B :=
  (Finset.sum_le_sum fun k _ ↦ div_batch_le_inv_sqrt hα hb k).trans (hB K)

/-- If `α_k ∈ (0, 1]`, `b_k ≥ 1`, and every partial sum of `1 / √b_k` is at most `B`, then the
infinite series `∑' k, α_k / b_k` is at most `B`. -/
theorem tsum_div_batch_le_of_sum_inv_sqrt_le {α : ℕ → ℝ} {b : ℕ → ℕ} {B : ℝ}
    (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (hb : ∀ k, 0 < b k)
    (hB : ∀ K, ∑ k ∈ Finset.range K, 1 / Real.sqrt (b k : ℝ) ≤ B) :
    ∑' k, α k / (b k : ℝ) ≤ B := by
  have hs_sqrt : Summable (fun k ↦ 1 / Real.sqrt (b k : ℝ)) :=
    summable_of_sum_range_le (fun k ↦ by positivity) hB
  have hs_div : Summable (fun k ↦ α k / (b k : ℝ)) :=
    summable_div_batch_of_summable_inv_sqrt hα hb hs_sqrt
  exact hs_div.tsum_le_of_sum_range_le (sum_div_batch_le_of_sum_inv_sqrt_le hα hb hB)

/-- For `α_k ∈ (0, 1)` and `K > 0`, the cumulative weight `∑_{k=0}^{K-1} α_k (1 - α_k)` is strictly
positive. -/
theorem sum_mul_one_sub_pos {α : ℕ → ℝ} {K : ℕ}
    (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K) :
    0 < ∑ k ∈ Finset.range K, α k * (1 - α k) := by
  refine Finset.sum_pos (fun k _ ↦ ?_) (Finset.nonempty_range_iff.mpr hK.ne')
  exact mul_pos (hα k).1 (sub_pos.mpr (hα k).2)

/-- For `α_k ∈ (0, 1]`, `∑_{k=0}^{K-1} α_k (1 - α_k) ≤ ∑_{k=0}^{K-1} α_k`. -/
theorem sum_mul_one_sub_le_sum {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Ioc (0 : ℝ) 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, α k * (1 - α k) ≤ ∑ k ∈ Finset.range K, α k := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  nlinarith [(hα k).1]

/-- For `α_k ∈ (0, 1)` and `K > 0`,
`1 ≤ (∑_{k=0}^{K-1} α_k) / (∑_{k=0}^{K-1} α_k (1 - α_k))`. -/
theorem one_le_sum_div_sum_mul_one_sub {α : ℕ → ℝ} {K : ℕ}
    (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1) (hK : 0 < K) :
    1 ≤ (∑ k ∈ Finset.range K, α k) / (∑ k ∈ Finset.range K, α k * (1 - α k)) := by
  rw [one_le_div (sum_mul_one_sub_pos hα hK)]
  exact sum_mul_one_sub_le_sum (fun k ↦ Set.Ioo_subset_Ioc_self (hα k)) K

/-! ### 2. Constant Step-Size Schedule -/

/-- Constant step-size schedule `α_k = α`. -/
@[expose] def constStepSize (α : ℝ) : ℕ → ℝ := fun _ ↦ α

theorem constStepSize_def (α : ℝ) : constStepSize α = fun _ ↦ α := rfl

theorem constStepSize_apply (α : ℝ) (k : ℕ) : constStepSize α k = α := rfl

/-- Exact partial-sum identity for a constant step size:
`∑_{k=0}^{K-1} α (1 - α) = α (1 - α) K`. -/
theorem sum_constStepSize_mul_one_sub (α : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k) =
      α * (1 - α) * (K : ℝ) := by
  simp [constStepSize_apply, mul_comm]

/-- For `α ∈ (0, 1)`, the partial sums `∑_{k=0}^{K-1} α (1 - α)` diverge to `+∞` as `K → ∞`. -/
theorem tendsto_sum_constStepSize_mul_one_sub_atTop {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun K ↦ ∑ k ∈ Finset.range K, constStepSize α k * (1 - constStepSize α k))
      atTop atTop := by
  simp_rw [sum_constStepSize_mul_one_sub]
  have hpos : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.mpr hα.2)
  exact Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop

/-- For `α ∈ (0, 1)`, the sequence `k ↦ α (1 - α)` is not summable. -/
theorem not_summable_constStepSize_mul_one_sub {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Summable (fun k ↦ constStepSize α k * (1 - constStepSize α k)) := by
  have hnonneg : ∀ k, 0 ≤ constStepSize α k * (1 - constStepSize α k) := fun _ ↦
    mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg]
  exact tendsto_sum_constStepSize_mul_one_sub_atTop hα

/-! ### 3. Diminishing Power-Law Step-Size Schedule -/

/-- Diminishing power-law step-size schedule `α_k = 1 / (k + 1)^a`. -/
@[expose] noncomputable def diminishingStepSize (a : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ a

theorem diminishingStepSize_def (a : ℝ) :
    diminishingStepSize a = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ a := rfl

theorem diminishingStepSize_apply (a : ℝ) (k : ℕ) :
    diminishingStepSize a k = 1 / ((k : ℝ) + 1) ^ a := rfl

/-- At `k = 0`, the diminishing step size equals `1` for every exponent `a`. -/
theorem diminishingStepSize_zero (a : ℝ) : diminishingStepSize a 0 = 1 := by
  simp [diminishingStepSize_apply]

/-- For `a > 0`, every iterate `k` satisfies `diminishingStepSize a k ∈ (0, 1]`. -/
theorem diminishingStepSize_mem_Ioc {a : ℝ} (ha : 0 < a) (k : ℕ) :
    diminishingStepSize a k ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [diminishingStepSize_apply]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrpow : 1 ≤ ((k : ℝ) + 1) ^ a := Real.one_le_rpow hk1 ha.le
  refine ⟨by positivity, ?_⟩
  exact div_le_one_of_le₀ hrpow (by positivity)

/-- For `a > 0` and `k ≥ 1`, `diminishingStepSize a k ∈ (0, 1)`. -/
theorem diminishingStepSize_mem_Ioo {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    diminishingStepSize a k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [diminishingStepSize_apply]
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith
  have hrpow : 1 < ((k : ℝ) + 1) ^ a := Real.one_lt_rpow hk1 ha
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one (by positivity)).mpr hrpow

private lemma exists_rpow_mean_value {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (s : ℝ) :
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

private lemma rpow_sub_le_inv_rpow {x d p : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ((x + d) ^ (1 - p) - x ^ (1 - p)) / (1 - p) ≤ d / x ^ p := by
  obtain ⟨c, hc, hmv⟩ := exists_rpow_mean_value hx hd (1 - p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsub : 1 - p - 1 = -p := by ring
  rw [hsub] at hmv
  have hc_pos : 0 < c := hx.trans hc.1
  have hc_le : c ^ (-p) ≤ x ^ (-p) := by
    rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx p) (Real.rpow_le_rpow hx.le hc.1.le hp0.le)
  have hdiff : (x + d) ^ (1 - p) - x ^ (1 - p) ≤ d * (1 - p) * x ^ (-p) := by
    have heq : (x + d) ^ (1 - p) - x ^ (1 - p) = (1 - p) * c ^ (-p) * d :=
      (div_eq_iff hd.ne').mp hmv
    have hmul : (1 - p) * c ^ (-p) * d ≤ (1 - p) * x ^ (-p) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le h1p.le) hd.le
    linarith
  rw [div_le_iff₀ h1p]
  calc
    (x + d) ^ (1 - p) - x ^ (1 - p) ≤ d * (1 - p) * x ^ (-p) := hdiff
    _ = d / x ^ p * (1 - p) := by
      rw [Real.rpow_neg hx.le, div_eq_mul_inv]
      ring

private lemma inv_rpow_add_le_rpow_sub {x d p : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hp0 : 0 < p) (hp1 : p < 1) :
    d / (x + d) ^ p ≤ ((x + d) ^ (1 - p) - x ^ (1 - p)) / (1 - p) := by
  obtain ⟨c, hc, hmv⟩ := exists_rpow_mean_value hx hd (1 - p)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsub : 1 - p - 1 = -p := by ring
  rw [hsub] at hmv
  have hc_pos : 0 < c := hx.trans hc.1
  have hxd_pos : 0 < x + d := by linarith
  have hc_ge : (x + d) ^ (-p) ≤ c ^ (-p) := by
    rw [Real.rpow_neg hxd_pos.le, Real.rpow_neg hc_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos p) (Real.rpow_le_rpow hc_pos.le hc.2.le hp0.le)
  have hdiff : d * (1 - p) * (x + d) ^ (-p) ≤ (x + d) ^ (1 - p) - x ^ (1 - p) := by
    have heq : (x + d) ^ (1 - p) - x ^ (1 - p) = (1 - p) * c ^ (-p) * d :=
      (div_eq_iff hd.ne').mp hmv
    have hmul : (1 - p) * (x + d) ^ (-p) * d ≤ (1 - p) * c ^ (-p) * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge h1p.le) hd.le
    linarith
  rw [le_div_iff₀ h1p]
  calc
    d / (x + d) ^ p * (1 - p) = d * (1 - p) * (x + d) ^ (-p) := by
      rw [Real.rpow_neg hxd_pos.le, div_eq_mul_inv]
      ring
    _ ≤ (x + d) ^ (1 - p) - x ^ (1 - p) := hdiff

private lemma inv_rpow_add_le_inv_rpow_sub {x d p : ℝ} (hx : 0 < x) (hd : 0 < d)
    (hp1 : 1 < p) :
    1 / (x + d) ^ p ≤ (1 / x ^ (p - 1) - 1 / (x + d) ^ (p - 1)) / (d * (p - 1)) := by
  obtain ⟨c, hc, hmv⟩ := exists_rpow_mean_value hx hd (1 - p)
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

private lemma sum_inv_rpow_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (K : ℕ) :
    (((K : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ≤
      ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ a := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep := rpow_sub_le_inv_rpow hn1 zero_lt_one ha0 ha1
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 := by push_cast; ring
    rw [hcast]
    have hsplit :
        (((n : ℝ) + 1 + 1) ^ (1 - a) - 1) / (1 - a) =
          (((n : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) +
            (((n : ℝ) + 1 + 1) ^ (1 - a) - ((n : ℝ) + 1) ^ (1 - a)) / (1 - a) := by ring
    linarith

private lemma sum_inv_nat_succ_ge_log (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
    rw [Real.log_div hn2.ne' hn1.ne'] at hlog
    have hdiff : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hdiff] at hlog
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma sum_inv_rpow_le_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ p ≤ (K : ℝ) ^ (1 - p) / (1 - p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  suffices h : ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ p ≤
      1 + (((m + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) by
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hgap : 1 + (((m + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) =
        (((m + 1 : ℕ) : ℝ) ^ (1 - p) - p) / (1 - p) := by
      field_simp
      ring
    have hle : (((m + 1 : ℕ) : ℝ) ^ (1 - p) - p) / (1 - p) ≤
        ((m + 1 : ℕ) : ℝ) ^ (1 - p) / (1 - p) := by
      apply div_le_div_of_nonneg_right _ h1p.le
      linarith
    exact h.trans (hgap.le.trans hle)
  clear hK
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep := inv_rpow_add_le_rpow_sub hn1 zero_lt_one hp0 hp1
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hsplit : 1 + ((((n + 1 : ℕ) : ℝ) + 1) ^ (1 - p) - 1) / (1 - p) =
        1 + (((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) +
          ((((n + 1 : ℕ) : ℝ) + 1) ^ (1 - p) - ((n + 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) := by ring
    linarith

private lemma sum_inv_nat_succ_le_one_add_log {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  clear hK
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn1 hn2)
    rw [Real.log_div hn1.ne' hn2.ne'] at hlog
    have hdiff : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) - 1 =
        -(1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      field_simp
      ring
    rw [hdiff] at hlog
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hcast_succ : ((n.succ : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := rfl
    rw [hcast_succ] at ih
    linarith

private lemma sum_inv_rpow_le_of_one_lt {p : ℝ} (hp1 : 1 < p) {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ p ≤ p / (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  clear hK
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  suffices h : ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ p ≤
      1 + (1 - 1 / ((m + 1 : ℕ) : ℝ) ^ (p - 1)) / (p - 1) by
    have hnonneg : 0 ≤ (1 / ((m + 1 : ℕ) : ℝ) ^ (p - 1)) / (p - 1) := by positivity
    have hrew : 1 + 1 / (p - 1) = p / (p - 1) := by
      field_simp
      ring
    calc
      ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ p ≤
          1 + (1 - 1 / ((m + 1 : ℕ) : ℝ) ^ (p - 1)) / (p - 1) := h
      _ = 1 + 1 / (p - 1) - (1 / ((m + 1 : ℕ) : ℝ) ^ (p - 1)) / (p - 1) := by ring
      _ ≤ 1 + 1 / (p - 1) := by linarith
      _ = p / (p - 1) := hrew
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep := inv_rpow_add_le_inv_rpow_sub hn1 zero_lt_one hp1
    rw [one_mul] at hstep
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hsplit : 1 + (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1)) / (p - 1) =
        1 + (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ (p - 1)) / (p - 1) +
          (1 / ((n + 1 : ℕ) : ℝ) ^ (p - 1) -
            1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1)) / (p - 1) := by ring
    linarith

private lemma sum_diminishingStepSize_mul_one_sub_eq (a : ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) =
      (∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ a) -
        ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (2 * a) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [diminishingStepSize_apply]
  have h2a : ((k : ℝ) + 1) ^ (2 * a) = ((k : ℝ) + 1) ^ a * ((k : ℝ) + 1) ^ a := by
    rw [two_mul, Real.rpow_add hk_pos]
  rw [h2a]
  ring

/-- Lower bound on `∑_{k=0}^{K-1} α_k (1 - α_k)` for diminishing step sizes `α_k = (k + 1)^{-a}`
with `a ∈ (0, 1 / 2)` and `K > 0`. -/
theorem sum_diminishingStepSize_mul_one_sub_ge_of_lt_half {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) {K : ℕ} (hK : 0 < K) :
    (((K : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) - (K : ℝ) ^ (1 - 2 * a) / (1 - 2 * a) ≤
      ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) := by
  rw [sum_diminishingStepSize_mul_one_sub_eq]
  have hlow := sum_inv_rpow_ge ha.1 (by linarith [ha.2]) K
  have hupp := sum_inv_rpow_le_of_lt_one (p := 2 * a) (by linarith [ha.1]) (by linarith [ha.2]) hK
  linarith

/-- Lower bound on `∑_{k=0}^{K-1} α_k (1 - α_k)` for diminishing step sizes `α_k = (k + 1)^{-1/2}`
(`a = 1 / 2`) and `K > 0`:
`2 √(K + 1) - log K - 3 ≤ ∑_{k=0}^{K-1} α_k (1 - α_k)`. -/
theorem sum_diminishingStepSize_mul_one_sub_ge_half {K : ℕ} (hK : 0 < K) :
    2 * Real.sqrt ((K : ℝ) + 1) - Real.log (K : ℝ) - 3 ≤
      ∑ k ∈ Finset.range K,
        diminishingStepSize (1 / 2) k * (1 - diminishingStepSize (1 / 2) k) := by
  rw [sum_diminishingStepSize_mul_one_sub_eq]
  have hlow := sum_inv_rpow_ge (a := 1 / 2) (by norm_num) (by norm_num) K
  have hsqrt : (((K : ℝ) + 1) ^ (1 - (1 / 2 : ℝ)) - 1) / (1 - (1 / 2 : ℝ)) =
      2 * Real.sqrt ((K : ℝ) + 1) - 2 := by
    have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    ring
  rw [hsqrt] at hlow
  have hsum2 : (∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (2 * (1 / 2 : ℝ))) =
      ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
  rw [hsum2]
  have hupp := sum_inv_nat_succ_le_one_add_log hK
  linarith

/-- Lower bound on `∑_{k=0}^{K-1} α_k (1 - α_k)` for diminishing step sizes `α_k = (k + 1)^{-a}`
with `a ∈ (1 / 2, 1)` and `K > 0`. -/
theorem sum_diminishingStepSize_mul_one_sub_ge_of_half_lt {a : ℝ}
    (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1) {K : ℕ} (hK : 0 < K) :
    (((K : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) - 2 * a / (2 * a - 1) ≤
      ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) := by
  rw [sum_diminishingStepSize_mul_one_sub_eq]
  have hlow := sum_inv_rpow_ge (by linarith [ha.1]) ha.2 K
  have hupp := sum_inv_rpow_le_of_one_lt (p := 2 * a) (by linarith [ha.1]) hK
  linarith

/-- Lower bound on `∑_{k=0}^{K-1} α_k (1 - α_k)` for diminishing step sizes `α_k = (k + 1)^{-1}`
(`a = 1`) and `K > 0`:
`log (K + 1) - 2 ≤ ∑_{k=0}^{K-1} α_k (1 - α_k)`. -/
theorem sum_diminishingStepSize_mul_one_sub_ge_one {K : ℕ} (hK : 0 < K) :
    Real.log ((K : ℝ) + 1) - 2 ≤
      ∑ k ∈ Finset.range K, diminishingStepSize 1 k * (1 - diminishingStepSize 1 k) := by
  rw [sum_diminishingStepSize_mul_one_sub_eq]
  have hsum1 : (∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (1 : ℝ)) =
      ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_one]
  rw [hsum1]
  have hlow := sum_inv_nat_succ_ge_log K
  have hupp := sum_inv_rpow_le_of_one_lt (p := 2 * (1 : ℝ)) (by norm_num) hK
  have hp2 : (2 : ℝ) * 1 / (2 * 1 - 1) = 2 := by norm_num
  rw [hp2] at hupp
  linarith

private lemma log_le_half_sqrt_add_two {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ Real.sqrt x / 2 + 2 := by
  set y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.mpr hx
  have hy4 : 0 < y / 4 := by positivity
  have h1 : Real.log (y / 4) ≤ y / 4 - 1 := Real.log_le_sub_one_of_pos hy4
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h4 : Real.log 4 ≤ 2 := by
    have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4eq, Real.log_mul two_ne_zero two_ne_zero]
    linarith
  have hlogy : Real.log y ≤ y / 4 + 1 := by
    have hmul : y = y / 4 * 4 := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul hy4.ne' (by norm_num)]
    linarith
  have hx_sq : y ^ 2 = x := Real.sq_sqrt hx.le
  calc
    Real.log x = Real.log (y ^ 2) := by rw [hx_sq]
    _ = 2 * Real.log y := Real.log_pow y 2
    _ ≤ 2 * (y / 4 + 1) := by linarith
    _ = y / 2 + 2 := by ring

/-- Eventually in `K`, for `a ∈ (0, 1 / 2)`, the cumulative diminishing step-size weight dominates
`(1 / (2 (1 - a))) K^{1 - a}`. -/
theorem eventually_diminishing_lt_half_ge {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∀ᶠ K : ℕ in atTop,
      0 < (K : ℝ) ^ (1 - a) ∧
        (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a) ≤
          ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) := by
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h12a : 0 < 1 - 2 * a := by linarith [ha.2]
  have ht_a : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha.1).comp tendsto_natCast_atTop_atTop
  have ht_1a : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 - a)) atTop atTop :=
    (tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    ht_a.eventually_ge_atTop (4 * (1 - a) / (1 - 2 * a)),
    ht_1a.eventually_ge_atTop 4] with K hK hKa hK1a
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨Real.rpow_pos_of_pos hK_pos (1 - a), ?_⟩
  have hbase := sum_diminishingStepSize_mul_one_sub_ge_of_lt_half ha hK
  have hmono : (K : ℝ) ^ (1 - a) ≤ ((K : ℝ) + 1) ^ (1 - a) :=
    Real.rpow_le_rpow hK_pos.le (by linarith) h1a.le
  have hsplit : (K : ℝ) ^ (1 - a) = (K : ℝ) ^ a * (K : ℝ) ^ (1 - 2 * a) := by
    rw [← Real.rpow_add hK_pos]
    congr 1
    ring
  have hterm2 : (K : ℝ) ^ (1 - 2 * a) / (1 - 2 * a) ≤ (K : ℝ) ^ (1 - a) / (4 * (1 - a)) := by
    have hpos2a : 0 < (K : ℝ) ^ (1 - 2 * a) := Real.rpow_pos_of_pos hK_pos (1 - 2 * a)
    have hka_div : 1 / (1 - 2 * a) ≤ (K : ℝ) ^ a / (4 * (1 - a)) := by
      rw [div_le_div_iff₀ h12a (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hKa h12a.le
      rw [div_mul_cancel₀ _ h12a.ne'] at hmul
      linarith
    calc
      (K : ℝ) ^ (1 - 2 * a) / (1 - 2 * a) =
          (1 / (1 - 2 * a)) * (K : ℝ) ^ (1 - 2 * a) := by ring
      _ ≤ ((K : ℝ) ^ a / (4 * (1 - a))) * (K : ℝ) ^ (1 - 2 * a) :=
        mul_le_mul_of_nonneg_right hka_div hpos2a.le
      _ = ((K : ℝ) ^ a * (K : ℝ) ^ (1 - 2 * a)) / (4 * (1 - a)) := by ring
      _ = (K : ℝ) ^ (1 - a) / (4 * (1 - a)) := by rw [← hsplit]
  have hterm1 : 1 / (1 - a) ≤ (K : ℝ) ^ (1 - a) / (4 * (1 - a)) := by
    have h4 : 1 ≤ (K : ℝ) ^ (1 - a) / 4 := by linarith
    calc
      1 / (1 - a) ≤ ((K : ℝ) ^ (1 - a) / 4) / (1 - a) :=
        div_le_div_of_nonneg_right h4 h1a.le
      _ = (K : ℝ) ^ (1 - a) / (4 * (1 - a)) := div_div _ _ _
  have hdiv_le : (K : ℝ) ^ (1 - a) / (1 - a) ≤ ((K : ℝ) + 1) ^ (1 - a) / (1 - a) :=
    div_le_div_of_nonneg_right hmono h1a.le
  have halg : (((K : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) =
      ((K : ℝ) + 1) ^ (1 - a) / (1 - a) - 1 / (1 - a) := sub_div _ _ _
  have hquarter :
      (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a) =
        (K : ℝ) ^ (1 - a) / (1 - a) - (K : ℝ) ^ (1 - a) / (4 * (1 - a)) -
          (K : ℝ) ^ (1 - a) / (4 * (1 - a)) := by
    have h1a_ne : 1 - a ≠ 0 := h1a.ne'
    field_simp
    ring
  linarith

/-- Eventually in `K` (for `K ≥ 25`), the cumulative diminishing step-size weight for `a = 1 / 2`
dominates `(1 / 2) √K`. -/
theorem eventually_diminishing_half_ge :
    ∀ᶠ K : ℕ in atTop,
      0 < Real.sqrt (K : ℝ) - Real.log (K : ℝ) ∧
        (1 / 2 : ℝ) * Real.sqrt (K : ℝ) ≤
          ∑ k ∈ Finset.range K,
            diminishingStepSize (1 / 2) k * (1 - diminishingStepSize (1 / 2) k) := by
  filter_upwards [eventually_ge_atTop 25] with K hK
  have hK_pos : 0 < K := by omega
  have hK_real_ge : (25 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hsqrt_ge : (5 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h25 ▸ Real.sqrt_le_sqrt hK_real_ge
  have hlog := log_le_half_sqrt_add_two hK_real_pos
  have hbase := sum_diminishingStepSize_mul_one_sub_ge_half hK_pos
  have hsqrt_mono : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  refine ⟨by linarith, by linarith⟩

/-- Eventually in `K`, for `a ∈ (1 / 2, 1)`, the cumulative diminishing step-size weight dominates
`(1 / (2 (1 - a))) K^{1 - a}`. -/
theorem eventually_diminishing_half_lt_ge {a : ℝ} (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ K : ℕ in atTop,
      0 < (K : ℝ) ^ (1 - a) ∧
        (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a) ≤
          ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k) := by
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have ht_1a : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 - a)) atTop atTop :=
    (tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop
  set C₀ := 1 / (1 - a) + 2 * a / (2 * a - 1)
  filter_upwards [eventually_gt_atTop 0,
    ht_1a.eventually_ge_atTop (2 * (1 - a) * C₀)] with K hK hK1a
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨Real.rpow_pos_of_pos hK_pos (1 - a), ?_⟩
  have hbase := sum_diminishingStepSize_mul_one_sub_ge_of_half_lt ha hK
  have hmono : (K : ℝ) ^ (1 - a) / (1 - a) ≤ ((K : ℝ) + 1) ^ (1 - a) / (1 - a) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hK_pos.le (by linarith) h1a.le) h1a.le
  have hconst : C₀ ≤ (K : ℝ) ^ (1 - a) / (2 * (1 - a)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have halg : (((K : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) - 2 * a / (2 * a - 1) =
      ((K : ℝ) + 1) ^ (1 - a) / (1 - a) - C₀ := by
    simp only [C₀]
    ring
  have hhalf : (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a) =
      (K : ℝ) ^ (1 - a) / (1 - a) - (K : ℝ) ^ (1 - a) / (2 * (1 - a)) := by
    have h1a_ne : 1 - a ≠ 0 := h1a.ne'
    field_simp
    ring
  linarith

/-- For every `a ∈ (0, 1]`, the cumulative step-size weights
`∑_{k=0}^{K-1} diminishingStepSize a k * (1 - diminishingStepSize a k)` diverge to `+∞`. -/
theorem tendsto_sum_diminishingStepSize_mul_one_sub_atTop {a : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun K ↦ ∑ k ∈ Finset.range K, diminishingStepSize a k * (1 - diminishingStepSize a k))
      atTop atTop := by
  rcases lt_trichotomy a (1 / 2) with hlt | rfl | hgt
  · have h1a : 0 < 1 - a := by linarith
    have ht : Tendsto (fun K : ℕ ↦ (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop
      ((eventually_diminishing_lt_half_ge ⟨ha.1, hlt⟩).mono fun _ h ↦ h.2) ht
  · have ht : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt (K : ℝ)) atTop atTop := by
      have hsqrt : Tendsto (fun K : ℕ ↦ Real.sqrt (K : ℝ)) atTop atTop := by
        refine ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
          tendsto_natCast_atTop_atTop).congr fun K ↦ ?_
        simp [Real.sqrt_eq_rpow]
      exact Tendsto.const_mul_atTop (by norm_num) hsqrt
    exact tendsto_atTop_mono' atTop (eventually_diminishing_half_ge.mono fun _ h ↦ h.2) ht
  · rcases lt_or_eq_of_le ha.2 with hlt1 | rfl
    · have h1a : 0 < 1 - a := by linarith
      have ht : Tendsto (fun K : ℕ ↦ (1 / (2 * (1 - a))) * (K : ℝ) ^ (1 - a)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_rpow_atTop h1a).comp tendsto_natCast_atTop_atTop)
      exact tendsto_atTop_mono' atTop
        ((eventually_diminishing_half_lt_ge ⟨hgt, hlt1⟩).mono fun _ h ↦ h.2) ht
    · have ht_add : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht_log : Tendsto (fun K : ℕ ↦ Real.log ((K : ℝ) + 1) - 2) atTop atTop :=
        (Real.tendsto_log_atTop.comp ht_add).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ ht_log
      filter_upwards [eventually_gt_atTop 0] with K hK
      exact sum_diminishingStepSize_mul_one_sub_ge_one hK

/-- For every `a ∈ (0, 1]`, the sequence
`k ↦ diminishingStepSize a k * (1 - diminishingStepSize a k)` is not summable. -/
theorem not_summable_diminishingStepSize_mul_one_sub {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ Summable (fun k ↦ diminishingStepSize a k * (1 - diminishingStepSize a k)) := by
  have hnonneg : ∀ k, 0 ≤ diminishingStepSize a k * (1 - diminishingStepSize a k) := fun k ↦ by
    have hmem := diminishingStepSize_mem_Ioc ha.1 k
    exact mul_nonneg hmem.1.le (sub_nonneg.mpr hmem.2)
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg]
  exact tendsto_sum_diminishingStepSize_mul_one_sub_atTop ha

end Papers.arxiv_2604_06909
