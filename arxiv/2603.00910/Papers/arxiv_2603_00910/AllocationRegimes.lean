module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theophilus Amaefuna, Hitesh Vaidya,
   Anshuman Chhabra, Ankur Mali, "Curvature-Weighted Capacity Allocation: A Minimum Description
   Length Framework for Layer-Adaptive Large Language Model Optimization", arXiv:2603.00910
   (v3), https://arxiv.org/abs/2603.00910. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00910.CapacityAllocation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Basic

/-!
# Capacity Allocation Exponent Regimes ($\beta = 0$, $\beta = 1$, $\beta \to \infty$)

This module formalizes the three curvature-emphasis exponent regimes ($\beta = 0$, $\beta = 1$,
and $\beta \to \infty$) of Section 2.3 and Section 3.1 together with the
two-layer allocation benchmark witness for:

* Theophilus Amaefuna, Hitesh Vaidya, Anshuman Chhabra, Ankur Mali,
  *Curvature-Weighted Capacity Allocation: A Minimum Description Length Framework for
  Layer-Adaptive Large Language Model Optimization*, arXiv:2603.00910 (v3).

## Main declarations

* **Uniform regime ($\beta = 0$)**: `allocWaterfill_beta_zero`,
  `allocWaterfill_beta_zero_eq_of_eq_cost`, `optimal_alloc_beta_zero`,
  `optimal_alloc_beta_zero_eq_of_eq_cost`.
* **Proportional regime ($\beta = 1$)**: `allocWaterfill_beta_one`,
  `allocWaterfill_beta_one_normQualityScore`, `optimal_alloc_beta_one_normQualityScore`,
  `optimal_alloc_beta_one_active_eq`.
* **Winner-take-all concentration regime ($\beta \to \infty$)**:
  `tendsto_rpow_div_sum_rpow_atTop`, `tendsto_rpow_div_sum_rpow_atTop_of_lt`,
  `tendsto_rpow_div_sum_rpow_atTop_unique_max`, `eventually_allocWaterfill_eq_zero_of_lt`,
  `eventually_optimal_alloc_eq_zero_of_lt`, `alloc_unique_pos_concentration`,
  `not_alloc_unique_pos_concentration_beta_zero`,
  `not_forall_alloc_unique_pos_concentration_beta_zero`,
  `tendsto_allocWaterfill_normalized_atTop`, `allocWaterfill_maxShare_eq_zero_of_lt`,
  `tendsto_allocWaterfill_normalized_atTop_of_lt`, `tendsto_optimal_alloc_normalized_atTop`,
  `exists_tendsto_optimal_alloc_normalized_atTop`.
* **Benchmark witness**: `fin2_allocation_benchmark`.

## Formalization notes

In Lean's `ℝ`, `0 ^ (0 : ℝ) = 1`, so `q j ^ 0 = 1` even when `q j = 0`. Consequently,
single-layer concentration `alloc_unique_pos_concentration` requires `β ≠ 0`, and
`not_alloc_unique_pos_concentration_beta_zero` exhibits an explicit two-layer counterexample at
`β = 0` where `eStar = ![1 / 2, 1 / 2]` has `eStar 1 ≠ 0` and `eStar 0 ≠ 1`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_00910

section BetaZeroAndOneRegimes

variable {K : ℕ}

/-- Regime $\beta = 0$: `q k ^ 0 = 1` uniformly, so curvature information is discarded and
`allocWaterfill` depends only on the layer costs `c k` and hyperparameters `α, γ, lam`. -/
theorem allocWaterfill_beta_zero (q c : Fin K → ℝ) (α γ lam : ℝ) (k : Fin K) :
    allocWaterfill q c α γ 0 lam k = max (γ / ((α + lam) * c k) - 1) 0 := by
  simp [allocWaterfill_def]

/-- Under $\beta = 0$, any two layers with equal costs `c j = c k` receive identical water-filling
capacity allocations regardless of their curvature quality scores. -/
theorem allocWaterfill_beta_zero_eq_of_eq_cost (q c : Fin K → ℝ) (α γ lam : ℝ)
    {j k : Fin K} (hcost : c j = c k) :
    allocWaterfill q c α γ 0 lam j = allocWaterfill q c α γ 0 lam k := by
  rw [allocWaterfill_beta_zero, allocWaterfill_beta_zero, hcost]

/-- Complete characterization of the $\beta = 0$ optimal capacity allocation regime: there exists
a unique KKT multiplier `lamStar ≥ 0` such that
`eStar k = max (γ / ((α + lamStar) * c k) - 1) 0` is the unique global minimizer of
`logAllocObj q c α γ 0` over `allocFeasibleSet c B`. -/
theorem optimal_alloc_beta_zero {q c : Fin K → ℝ} {α γ B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hq : ∀ k, 0 ≤ q k) (hB : 0 < B) :
    ∃ lamStar : ℝ,
      0 ≤ lamStar ∧
      (∀ lam' : ℝ, 0 ≤ lam' →
        ∑ k, c k * allocWaterfill q c α γ 0 lam' k ≤ B →
        lam' * (∑ k, c k * allocWaterfill q c α γ 0 lam' k - B) = 0 →
        lam' = lamStar) ∧
      let eStar := allocWaterfill q c α γ 0 lamStar
      (∀ k, eStar k = max (γ / ((α + lamStar) * c k) - 1) 0) ∧
      eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ 0) (allocFeasibleSet c B) eStar ∧
      (∀ e ∈ allocFeasibleSet c B,
        IsMinOn (logAllocObj q c α γ 0) (allocFeasibleSet c B) e → e = eStar) ∧
      (0 < lamStar → ∑ k, c k * eStar k = B) ∧
      (lamStar = 0 → ∑ k, c k * allocWaterfill q c α γ 0 0 k ≤ B) := by
  obtain ⟨lamStar, hlam, huniq, hmem, hmin, he_uniq, hact, hunc⟩ :=
    alloc_closed_form_theorem (q := q) (c := c) (α := α) (γ := γ) (β := 0) (B := B)
      hα hγ hc hq hB
  exact ⟨lamStar, hlam, huniq, fun k ↦ allocWaterfill_beta_zero q c α γ lamStar k,
    hmem, hmin, he_uniq, hact, hunc⟩

/-- Under $\beta = 0$, any optimal capacity allocation `eStar` minimizing `logAllocObj q c α γ 0`
over `allocFeasibleSet c B` assigns equal capacity to layers with equal costs `c j = c k`. -/
theorem optimal_alloc_beta_zero_eq_of_eq_cost {q c : Fin K → ℝ} {α γ B : ℝ}
    {eStar : Fin K → ℝ} (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ j, 0 < c j)
    (hq : ∀ j, 0 ≤ q j) (hB : 0 < B)
    (heStar_mem : eStar ∈ allocFeasibleSet c B)
    (heStar_min : IsMinOn (logAllocObj q c α γ 0) (allocFeasibleSet c B) eStar)
    {j k : Fin K} (hcost : c j = c k) :
    eStar j = eStar k := by
  obtain ⟨lamStar, _, _, _, _, heStar_uniq, _, _⟩ :=
    alloc_closed_form_theorem (q := q) (c := c) (α := α) (γ := γ) (β := 0) (B := B)
      hα hγ hc hq hB
  have heq : eStar = allocWaterfill q c α γ 0 lamStar :=
    heStar_uniq eStar heStar_mem heStar_min
  rw [heq]
  exact allocWaterfill_beta_zero_eq_of_eq_cost q c α γ lamStar hcost

/-- Regime $\beta = 1$: capacity allocation uses the linear curvature weight `q k ^ 1 = q k`. -/
theorem allocWaterfill_beta_one (q c : Fin K → ℝ) (α γ lam : ℝ) (k : Fin K) :
    allocWaterfill q c α γ 1 lam k = max (γ * q k / ((α + lam) * c k) - 1) 0 := by
  simp [allocWaterfill_def]

/-- Under $\beta = 1$ and normalized curvature scores `q = normQualityScore ζSq`, the water-filling
formula scales proportionally to `ζSq k / ∑ j, ζSq j`. -/
theorem allocWaterfill_beta_one_normQualityScore (ζSq c : Fin K → ℝ) (α γ lam : ℝ) (k : Fin K) :
    allocWaterfill (normQualityScore ζSq) c α γ 1 lam k =
      max (γ * (ζSq k / ∑ j, ζSq j) / ((α + lam) * c k) - 1) 0 := by
  rw [allocWaterfill_beta_one, normQualityScore_def]

/-- Complete characterization of the $\beta = 1$ optimal capacity allocation regime with
normalized curvature quality scores `q = normQualityScore ζSq`: there exists a unique dual
multiplier `lamStar ≥ 0` such that
`eStar k = max (γ * (ζSq k / ∑ j, ζSq j) / ((α + lamStar) * c k) - 1) 0` is the unique global
minimizer of `logAllocObj (normQualityScore ζSq) c α γ 1` over `allocFeasibleSet c B`. -/
theorem optimal_alloc_beta_one_normQualityScore {ζSq c : Fin K → ℝ} {α γ B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ k, 0 < c k) (hζ : ∀ k, 0 ≤ ζSq k) (hB : 0 < B) :
    ∃ lamStar : ℝ,
      0 ≤ lamStar ∧
      (∀ lam' : ℝ, 0 ≤ lam' →
        ∑ k, c k * allocWaterfill (normQualityScore ζSq) c α γ 1 lam' k ≤ B →
        lam' * (∑ k, c k * allocWaterfill (normQualityScore ζSq) c α γ 1 lam' k - B) = 0 →
        lam' = lamStar) ∧
      let eStar := allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar
      (∀ k, eStar k = max (γ * (ζSq k / ∑ j, ζSq j) / ((α + lamStar) * c k) - 1) 0) ∧
      eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj (normQualityScore ζSq) c α γ 1) (allocFeasibleSet c B) eStar ∧
      (∀ e ∈ allocFeasibleSet c B,
        IsMinOn (logAllocObj (normQualityScore ζSq) c α γ 1) (allocFeasibleSet c B) e →
        e = eStar) ∧
      (0 < lamStar → ∑ k, c k * eStar k = B) ∧
      (lamStar = 0 → ∑ k, c k * allocWaterfill (normQualityScore ζSq) c α γ 1 0 k ≤ B) := by
  have hq : ∀ k, 0 ≤ normQualityScore ζSq k := normQualityScore_nonneg hζ
  obtain ⟨lamStar, hlam, huniq, hmem, hmin, he_uniq, hact, hunc⟩ :=
    alloc_closed_form_theorem (q := normQualityScore ζSq) (c := c) (α := α) (γ := γ)
      (β := 1) (B := B) hα hγ hc hq hB
  exact ⟨lamStar, hlam, huniq,
    fun k ↦ allocWaterfill_beta_one_normQualityScore ζSq c α γ lamStar k,
    hmem, hmin, he_uniq, hact, hunc⟩

/-- Proportionality identity on active layers under $\beta = 1$ with normalized curvature gains:
for any optimal allocation `eStar` minimizing `logAllocObj (normQualityScore ζSq) c α γ 1` over
`allocFeasibleSet c B` and any two active layers `j, k` (`0 < eStar j`, `0 < eStar k`),
`(1 + eStar k) * c k * ζSq j = (1 + eStar j) * c j * ζSq k`. -/
theorem optimal_alloc_beta_one_active_eq {ζSq c : Fin K → ℝ} {α γ B : ℝ}
    {eStar : Fin K → ℝ} (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ i, 0 < c i)
    (hζ : ∀ i, 0 ≤ ζSq i) (hB : 0 < B)
    (heStar_mem : eStar ∈ allocFeasibleSet c B)
    (heStar_min : IsMinOn (logAllocObj (normQualityScore ζSq) c α γ 1)
      (allocFeasibleSet c B) eStar)
    {j k : Fin K} (hj : 0 < eStar j) (hk : 0 < eStar k) :
    (1 + eStar k) * c k * ζSq j = (1 + eStar j) * c j * ζSq k := by
  have hq : ∀ i, 0 ≤ normQualityScore ζSq i := normQualityScore_nonneg hζ
  obtain ⟨lamStar, hlamStar, _, _, _, heStar_uniq, _, _⟩ :=
    alloc_closed_form_theorem (q := normQualityScore ζSq) (c := c) (α := α) (γ := γ)
      (β := 1) (B := B) hα hγ hc hq hB
  have heq : eStar = allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar :=
    heStar_uniq eStar heStar_mem heStar_min
  rw [heq] at hj hk ⊢
  have hden_j : 0 < (α + lamStar) * c j := mul_pos (by linarith) (hc j)
  have hden_k : 0 < (α + lamStar) * c k := mul_pos (by linarith) (hc k)
  have hmj := allocWaterfill_marginal_eq_of_pos hden_j hj
  have hmk := allocWaterfill_marginal_eq_of_pos hden_k hk
  simp only [Real.rpow_one, normQualityScore_def] at hmj hmk
  have hsum_pos : 0 < ∑ i, ζSq i := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ i, ζSq i = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hζ i)
    rw [hsum0, div_zero, mul_zero, zero_div] at hmk
    linarith
  have h1j : 0 < 1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar j := by linarith
  have h1k : 0 < 1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar k := by linarith
  have hmul_j : γ * (ζSq j / ∑ i, ζSq i) =
      (α + lamStar) * c j * (1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar j) :=
    (div_eq_iff h1j.ne').mp hmj
  have hmul_k : γ * (ζSq k / ∑ i, ζSq i) =
      (α + lamStar) * c k * (1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar k) :=
    (div_eq_iff h1k.ne').mp hmk
  have hprod : ((α + lamStar) * c k *
      (1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar k)) * ζSq j =
      ((α + lamStar) * c j *
      (1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar j)) * ζSq k := by
    rw [← hmul_k, ← hmul_j]
    ring
  have hfactor : (α + lamStar) * ((1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar k) *
      c k * ζSq j) =
      (α + lamStar) * ((1 + allocWaterfill (normQualityScore ζSq) c α γ 1 lamStar j) *
      c j * ζSq k) := by
    linear_combination hprod
  exact mul_left_cancel₀ (by linarith : α + lamStar ≠ 0) hfactor

end BetaZeroAndOneRegimes

section BetaInfinityRegime

variable {K : ℕ}

/-- Regime $\beta \to \infty$ (relative weight concentration): for nonnegative scores `q` with at
least one strictly positive entry, let `M = Finset.univ.sup' Finset.univ_nonempty q` be the
maximum gain. As $\beta \to \infty$, the power-normalized share $q_k^\beta / \sum_j q_j^\beta$
converges to $1 / |\{j : q_j = M\}|$ if $q_k = M$, and to $0$ if $q_k < M$. -/
theorem tendsto_rpow_div_sum_rpow_atTop [Nonempty (Fin K)] {q : Fin K → ℝ}
    (hq : ∀ j, 0 ≤ q j) (hpos : ∃ j, 0 < q j) (k : Fin K) :
    let M := Finset.univ.sup' Finset.univ_nonempty q
    let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
    Tendsto (fun β : ℝ ↦ q k ^ β / ∑ j, q j ^ β) atTop
      (𝓝 (if q k = M then (1 : ℝ) / maxCount else 0)) := by
  intro M maxCount
  obtain ⟨j₀, hj₀⟩ := hpos
  have hM_pos : 0 < M := lt_of_lt_of_le hj₀ (Finset.le_sup' q (Finset.mem_univ j₀))
  have hrew : (fun β : ℝ ↦ q k ^ β / ∑ j, q j ^ β) =
      fun β : ℝ ↦ (q k / M) ^ β / ∑ j, (q j / M) ^ β := by
    ext β
    have hMβ : M ^ β ≠ 0 := (Real.rpow_pos_of_pos hM_pos β).ne'
    simp only [Real.div_rpow (hq _) hM_pos.le, ← Finset.sum_div]
    exact (div_div_div_cancel_right₀ hMβ (q k ^ β) (∑ j, q j ^ β)).symm
  rw [hrew]
  have hterm : ∀ j : Fin K, Tendsto (fun β : ℝ ↦ (q j / M) ^ β) atTop
      (𝓝 (if q j = M then (1 : ℝ) else 0)) := by
    intro j
    split_ifs with hj
    · simp [hj, hM_pos.ne']
    · have hj_le : q j ≤ M := Finset.le_sup' q (Finset.mem_univ j)
      have hj_lt : q j < M := lt_of_le_of_ne hj_le hj
      have hb0 : -1 < q j / M := by
        have h0 : 0 ≤ q j / M := div_nonneg (hq j) hM_pos.le
        linarith
      have hb1 : q j / M < 1 := (div_lt_one hM_pos).mpr hj_lt
      exact tendsto_rpow_atTop_of_base_lt_one (q j / M) hb0 hb1
  have hden : Tendsto (fun β : ℝ ↦ ∑ j, (q j / M) ^ β) atTop (𝓝 (maxCount : ℝ)) := by
    have hsum_eq : (maxCount : ℝ) = ∑ j : Fin K, if q j = M then (1 : ℝ) else 0 := by
      simp only [maxCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [hsum_eq]
    refine Finset.induction_on (Finset.univ : Finset (Fin K)) ?_ ?_
    · simp
    · intro a s ha ih
      simpa only [Finset.sum_insert ha] using (hterm a).add ih
  have hmax_mem : ∃ jMax ∈ (Finset.univ : Finset (Fin K)), q jMax = M := by
    obtain ⟨jMax, hj1, hj2⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
    exact ⟨jMax, hj1, hj2.symm⟩
  have hmaxCount_pos : (0 : ℝ) < maxCount := by
    obtain ⟨jMax, _, hjMax⟩ := hmax_mem
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨jMax, Finset.mem_filter.mpr
      ⟨Finset.mem_univ jMax, hjMax⟩⟩)
  have hquot : Tendsto (fun β : ℝ ↦ (q k / M) ^ β / ∑ j, (q j / M) ^ β) atTop
      (𝓝 ((if q k = M then (1 : ℝ) else 0) / maxCount)) :=
    (hterm k).div hden hmaxCount_pos.ne'
  simpa only [ite_div, zero_div] using hquot

/-- For any layer `k` strictly dominated by another layer (`q k < q j₀`), the power-normalized
share $q_k^\beta / \sum_j q_j^\beta$ vanishes as $\beta \to \infty$. -/
theorem tendsto_rpow_div_sum_rpow_atTop_of_lt {q : Fin K → ℝ}
    (hq : ∀ j, 0 ≤ q j) {k j₀ : Fin K} (hk : q k < q j₀) :
    Tendsto (fun β : ℝ ↦ q k ^ β / ∑ j, q j ^ β) atTop (𝓝 0) := by
  have : Nonempty (Fin K) := ⟨k⟩
  have hpos : ∃ j, 0 < q j := ⟨j₀, (hq k).trans_lt hk⟩
  have ht := tendsto_rpow_div_sum_rpow_atTop hq hpos k
  have hk_lt_M : q k < Finset.univ.sup' Finset.univ_nonempty q :=
    lt_of_lt_of_le hk (Finset.le_sup' q (Finset.mem_univ j₀))
  simpa [hk_lt_M.ne] using ht

/-- When layer `k` is the unique maximum-gain layer (`0 < q k` and `∀ j ≠ k, q j < q k`), its
power-normalized share $q_k^\beta / \sum_j q_j^\beta$ converges to `1` as $\beta \to \infty$. -/
theorem tendsto_rpow_div_sum_rpow_atTop_unique_max {q : Fin K → ℝ}
    (hq : ∀ j, 0 ≤ q j) {k : Fin K} (hk_pos : 0 < q k) (hk_max : ∀ j, j ≠ k → q j < q k) :
    Tendsto (fun β : ℝ ↦ q k ^ β / ∑ j, q j ^ β) atTop (𝓝 1) := by
  have : Nonempty (Fin K) := ⟨k⟩
  have hM : Finset.univ.sup' Finset.univ_nonempty q = q k := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty q fun j _ ↦ ?_)
      (Finset.le_sup' q (Finset.mem_univ k))
    rcases eq_or_ne j k with rfl | hjk
    · exact le_rfl
    · exact (hk_max j hjk).le
  have hfilter : (Finset.univ.filter fun j : Fin K ↦
      q j = Finset.univ.sup' Finset.univ_nonempty q) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hM]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    by_contra hjk
    exact (hk_max j hjk).ne h
  rw [hM] at hfilter
  have ht := tendsto_rpow_div_sum_rpow_atTop hq ⟨k, hk_pos⟩ k
  simp only [hM, hfilter, Finset.card_singleton, Nat.cast_one, div_one, ↓reduceIte] at ht
  exact ht

/-- For normalized quality scores (`∀ j, 0 ≤ q j` and `∑ j, q j = 1`), any non-maximal layer `k`
(`∃ j₀, q k < q j₀`) satisfies `q k < 1` and therefore receives zero water-filling capacity for
all sufficiently large $\beta$. -/
theorem eventually_allocWaterfill_eq_zero_of_lt {q c : Fin K → ℝ} {α γ lam : ℝ}
    (hα : 0 < α) (hc : ∀ j, 0 < c j) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j = 1) (hlam : 0 ≤ lam) {k j₀ : Fin K} (hk : q k < q j₀) :
    ∀ᶠ β : ℝ in atTop, allocWaterfill q c α γ β lam k = 0 := by
  have hne : k ≠ j₀ := fun h ↦ hk.ne (congrArg q h)
  have hle_sum : q k + q j₀ ≤ ∑ j, q j := by
    have hsub : ({k, j₀} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ j ∈ ({k, j₀} : Finset (Fin K)), q j = q k + q j₀ :=
      Finset.sum_pair hne
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hq j
  have hqk_lt_one : q k < 1 := by linarith [hq k]
  have hb0 : -1 < q k := by linarith [hq k]
  have hlim : Tendsto (fun β : ℝ ↦ γ * q k ^ β) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_atTop_of_base_lt_one (q k) hb0 hqk_lt_one).const_mul γ
  have hden_pos : 0 < (α + lam) * c k := mul_pos (by linarith) (hc k)
  have hev : ∀ᶠ β : ℝ in atTop, γ * q k ^ β < (α + lam) * c k :=
    hlim.eventually (Iio_mem_nhds hden_pos)
  filter_upwards [hev] with β hβ
  exact (allocWaterfill_eq_zero_iff hden_pos).mpr hβ.le

/-- Asymptotic concentration of optimal allocations as $\beta \to \infty$: for normalized quality
scores (`∀ j, 0 ≤ q j` and `∑ j, q j = 1`), any non-maximal layer `k` (`∃ j₀, q k < q j₀`)
receives zero capacity in the optimal allocation for all sufficiently large $\beta$. -/
theorem eventually_optimal_alloc_eq_zero_of_lt {q c : Fin K → ℝ} {α γ B : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ j, 0 < c j) (hq : ∀ j, 0 ≤ q j)
    (hsum : ∑ j, q j = 1) (hB : 0 < B) {k j₀ : Fin K} (hk : q k < q j₀) :
    ∀ᶠ β : ℝ in atTop, ∃ eStar ∈ allocFeasibleSet c B,
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar ∧ eStar k = 0 := by
  have hev0 := eventually_allocWaterfill_eq_zero_of_lt (c := c) (α := α) (γ := γ) (lam := 0)
    hα hc hq hsum le_rfl hk
  filter_upwards [hev0] with β hβ0
  obtain ⟨lamStar, hlam_nonneg, _, heStar_mem, heStar_min, _, _, _⟩ :=
    alloc_closed_form_theorem (β := β) hα hγ hc hq hB
  have hle : allocWaterfill q c α γ β lamStar k ≤ allocWaterfill q c α γ β 0 k :=
    allocWaterfill_le_of_le hα hγ.le (hc k) (hq k) le_rfl hlam_nonneg
  have hk_zero : allocWaterfill q c α γ β lamStar k = 0 :=
    le_antisymm (hle.trans hβ0.le) (allocWaterfill_nonneg q c α γ β lamStar k)
  exact ⟨allocWaterfill q c α γ β lamStar, heStar_mem, heStar_min, hk_zero⟩

/-- Single-layer curvature concentration: when a single layer `k₀` carries all curvature
(`q k₀ = 1` and `∀ j ≠ k₀, q j = 0`) and `β ≠ 0`, the unique optimal allocation places zero
capacity on all `j ≠ k₀` and `min (max (γ / (α * c k₀) - 1) 0) (B / c k₀)` on layer `k₀`.
(Note: `β ≠ 0` is necessary because in Lean `ℝ`, `0 ^ (0 : ℝ) = 1`.) -/
theorem alloc_unique_pos_concentration {q c : Fin K → ℝ} {α γ B : ℝ} (k₀ : Fin K)
    (hα : 0 < α) (hγ : 0 < γ) (hc : ∀ j, 0 < c j) (hB : 0 < B)
    (hq_k₀ : q k₀ = 1) (hq_other : ∀ j, j ≠ k₀ → q j = 0) (β : ℝ) (hβ : β ≠ 0) :
    ∃! eStar : Fin K → ℝ, eStar ∈ allocFeasibleSet c B ∧
      IsMinOn (logAllocObj q c α γ β) (allocFeasibleSet c B) eStar ∧
      (∀ j, j ≠ k₀ → eStar j = 0) ∧
      eStar k₀ = min (max (γ / (α * c k₀) - 1) 0) (B / c k₀) := by
  have hq : ∀ j, 0 ≤ q j := fun j ↦ by
    rcases eq_or_ne j k₀ with rfl | hj
    · linarith [hq_k₀]
    · rw [hq_other j hj]
  obtain ⟨lamStar, hlamStar, huniq_lam, heStar_mem, heStar_min, heStar_uniq, hpos_act, _⟩ :=
    alloc_closed_form_theorem (q := q) (c := c) (α := α) (γ := γ) (β := β) (B := B)
      hα hγ hc hq hB
  set eStar : Fin K → ℝ := allocWaterfill q c α γ β lamStar
  have hwater_other : ∀ lam : ℝ, 0 ≤ lam →
      ∀ j, j ≠ k₀ → allocWaterfill q c α γ β lam j = 0 := by
    intro lam hlam j hj
    have hden : 0 < (α + lam) * c j := mul_pos (by linarith) (hc j)
    rw [allocWaterfill_eq_zero_iff hden, hq_other j hj, Real.zero_rpow hβ, mul_zero]
    exact hden.le
  have heStar_other : ∀ j, j ≠ k₀ → eStar j = 0 := hwater_other lamStar hlamStar
  have hsum_single : ∀ lam : ℝ, 0 ≤ lam →
      ∑ j, c j * allocWaterfill q c α γ β lam j =
        c k₀ * allocWaterfill q c α γ β lam k₀ := by
    intro lam hlam
    refine Finset.sum_eq_single k₀ (fun j _ hj ↦ ?_) (fun hk₀_mem ↦
      absurd (Finset.mem_univ k₀) hk₀_mem)
    rw [hwater_other lam hlam j hj, mul_zero]
  set u : ℝ := max (γ / (α * c k₀) - 1) 0
  have hu_eq : allocWaterfill q c α γ β 0 k₀ = u := by
    simp [allocWaterfill_def, hq_k₀, Real.one_rpow, add_zero, u]
  have heStar_k₀ : eStar k₀ = min u (B / c k₀) := by
    rcases le_or_gt u (B / c k₀) with hu_le | hB_lt_u
    · have hfeas0 : ∑ j, c j * allocWaterfill q c α γ β 0 j ≤ B := by
        rw [hsum_single 0 le_rfl, hu_eq]
        exact (le_div_iff₀' (hc k₀)).mp hu_le
      have hlam0 : lamStar = 0 :=
        (huniq_lam 0 le_rfl hfeas0 (zero_mul _)).symm
      have hek0 : eStar k₀ = u := by
        rw [show eStar k₀ = allocWaterfill q c α γ β lamStar k₀ from rfl, hlam0, hu_eq]
      rw [hek0, min_eq_left hu_le]
    · have hB_lt_cu : B < c k₀ * u := (div_lt_iff₀' (hc k₀)).mp hB_lt_u
      have hlam_pos : 0 < lamStar := by
        rcases eq_or_lt_of_le hlamStar with h0 | hpos
        · have hle : c k₀ * u ≤ B := by
            have h1 := heStar_mem.2
            change ∑ j, c j * allocWaterfill q c α γ β lamStar j ≤ B at h1
            rw [hsum_single lamStar hlamStar, ← h0, hu_eq] at h1
            exact h1
          linarith
        · exact hpos
      have hsum_eq_B : ∑ j, c j * eStar j = B := hpos_act hlam_pos
      rw [hsum_single lamStar hlamStar] at hsum_eq_B
      have hek0 : eStar k₀ = B / c k₀ :=
        (eq_div_iff (hc k₀).ne').mpr (by rw [mul_comm]; exact hsum_eq_B)
      rw [hek0, min_eq_right hB_lt_u.le]
  exact ⟨eStar, ⟨heStar_mem, heStar_min, heStar_other, heStar_k₀⟩,
    fun e ⟨he_mem, he_min, _, _⟩ ↦ heStar_uniq e he_mem he_min⟩

/-- Sharpness counterexample for `alloc_unique_pos_concentration` when `β = 0`: in `ℝ`,
`0 ^ (0 : ℝ) = 1`, so for `K = 2`, `k₀ = 0`, `q = ![1, 0]`, `c = ![1, 1]`, `α = 1`, `γ = 4`,
and `B = 1`, the unique optimal allocation at `β = 0` is `eStar = ![1 / 2, 1 / 2]`, which
satisfies `eStar 1 ≠ 0` and `eStar 0 ≠ 1`. -/
theorem not_alloc_unique_pos_concentration_beta_zero :
    let q : Fin 2 → ℝ := ![1, 0]
    let c : Fin 2 → ℝ := ![1, 1]
    let eStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    q 0 = 1 ∧ (∀ j : Fin 2, j ≠ 0 → q j = 0) ∧
      eStar ∈ allocFeasibleSet c 1 ∧
      IsMinOn (logAllocObj q c 1 4 0) (allocFeasibleSet c 1) eStar ∧
      (∀ e ∈ allocFeasibleSet c 1,
        IsMinOn (logAllocObj q c 1 4 0) (allocFeasibleSet c 1) e → e = eStar) ∧
      eStar 1 ≠ 0 ∧
      eStar 0 ≠ 1 ∧
      min (max ((4 : ℝ) / (1 * c 0) - 1) 0) (1 / c 0) = 1 ∧
      ¬ (∃! e : Fin 2 → ℝ, e ∈ allocFeasibleSet c 1 ∧
        IsMinOn (logAllocObj q c 1 4 0) (allocFeasibleSet c 1) e ∧
        (∀ j : Fin 2, j ≠ 0 → e j = 0) ∧
        e 0 = min (max ((4 : ℝ) / (1 * c 0) - 1) 0) (1 / c 0)) := by
  intro q c eStar
  have hq0 : q 0 = 1 := rfl
  have hq_other : ∀ j : Fin 2, j ≠ 0 → q j = 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have hwater : allocWaterfill q c 1 4 0 (5 / 3) = eStar := by
    ext k
    fin_cases k <;> simp only [allocWaterfill_def, q, c, eStar, Real.rpow_zero] <;> norm_num
  have hsum : ∑ k : Fin 2, c k * allocWaterfill q c 1 4 0 (5 / 3) k = 1 := by
    rw [hwater, Fin.sum_univ_two]
    norm_num [c, eStar]
  have hslack : (5 / 3 : ℝ) * (∑ k : Fin 2, c k * allocWaterfill q c 1 4 0 (5 / 3) k - 1) = 0 := by
    rw [hsum, sub_self, mul_zero]
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hq_nonneg : ∀ k : Fin 2, 0 ≤ q k := fun k ↦ by fin_cases k <;> norm_num [q]
  obtain ⟨heStar_mem, heStar_min, heStar_uniq⟩ :=
    alloc_kkt_sufficient (β := 0) one_pos (by norm_num) hc_pos hq_nonneg
      (by norm_num) hsum.le hslack
  rw [hwater] at heStar_mem heStar_min heStar_uniq
  have he1_ne : eStar 1 ≠ 0 := by norm_num [eStar]
  have he0_ne : eStar 0 ≠ 1 := by norm_num [eStar]
  have hmin_eq : min (max ((4 : ℝ) / (1 * c 0) - 1) 0) (1 / c 0) = 1 := by norm_num [c]
  refine ⟨hq0, hq_other, heStar_mem, heStar_min, heStar_uniq, he1_ne, he0_ne, hmin_eq, ?_⟩
  rintro ⟨e, ⟨he_mem, he_min, he_other, _⟩, _⟩
  have he_eq : e = eStar := heStar_uniq e he_mem he_min
  have he1_zero : e 1 = 0 := he_other 1 (by decide)
  rw [he_eq] at he1_zero
  exact he1_ne he1_zero

/-- Universal negation showing that `alloc_unique_pos_concentration` fails at `β = 0`. -/
theorem not_forall_alloc_unique_pos_concentration_beta_zero :
    ¬ (∀ {K : ℕ} {q c : Fin K → ℝ} {α γ B : ℝ} (k₀ : Fin K),
      0 < α → 0 < γ → (∀ j, 0 < c j) → 0 < B →
      q k₀ = 1 → (∀ j, j ≠ k₀ → q j = 0) →
      ∃! eStar : Fin K → ℝ, eStar ∈ allocFeasibleSet c B ∧
        IsMinOn (logAllocObj q c α γ 0) (allocFeasibleSet c B) eStar ∧
        (∀ j, j ≠ k₀ → eStar j = 0) ∧
        eStar k₀ = min (max (γ / (α * c k₀) - 1) 0) (B / c k₀)) := by
  intro h
  have h2 := @h 2 ![1, 0] ![1, 1] 1 4 1 (0 : Fin 2) one_pos (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) one_pos rfl
    (fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · rfl)
  exact not_alloc_unique_pos_concentration_beta_zero.2.2.2.2.2.2.2.2 h2

/-- Pointwise convergence of water-filling capacity allocation under power-normalized quality
scores as $\beta \to \infty$: for any fixed dual multiplier `lam ≥ 0`,
`allocWaterfill (fun j ↦ q j ^ β / ∑ i, q i ^ β) c α γ 1 lam k` converges to
`allocWaterfill wInf c α γ 1 lam k`, where `wInf j` equals `1 / maxCount` on maximum-gain layers
`q j = M` and `0` on non-maximal layers `q j < M`. -/
theorem tendsto_allocWaterfill_normalized_atTop [Nonempty (Fin K)] {q c : Fin K → ℝ}
    {α γ lam : ℝ} (hq : ∀ j, 0 ≤ q j) (hpos : ∃ j, 0 < q j) (hα : 0 < α)
    {k : Fin K} (hc : 0 < c k) (hlam : 0 ≤ lam) :
    let M := Finset.univ.sup' Finset.univ_nonempty q
    let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
    Tendsto (fun β : ℝ ↦ allocWaterfill (fun j ↦ q j ^ β / ∑ i, q i ^ β) c α γ 1 lam k)
      atTop (𝓝 (allocWaterfill (fun j ↦ if q j = M then (1 : ℝ) / maxCount else 0)
        c α γ 1 lam k)) := by
  intro M maxCount
  have hw := tendsto_rpow_div_sum_rpow_atTop hq hpos k
  have hden_ne : (α + lam) * c k ≠ 0 := (mul_pos (by linarith) hc).ne'
  have hg_cont : ContinuousAt (fun w : ℝ ↦ max (γ * w / ((α + lam) * c k) - 1) 0)
      (if q k = M then (1 : ℝ) / maxCount else 0) := by
    have hlin : ContinuousAt (fun w : ℝ ↦ γ * w / ((α + lam) * c k) - 1)
        (if q k = M then (1 : ℝ) / maxCount else 0) :=
      (((continuous_const.mul continuous_id).div continuous_const
        (fun _ ↦ hden_ne)).sub continuous_const).continuousAt
    exact hlin.sup continuousAt_const
  have hcomp := hg_cont.tendsto.comp hw
  simpa only [Function.comp_def, allocWaterfill_def, Real.rpow_one] using hcomp

/-- On any non-maximal layer (`q k < M`), the limit water-filling allocation with uniform
maximum-share weights vanishes identically. -/
theorem allocWaterfill_maxShare_eq_zero_of_lt [Nonempty (Fin K)] {q c : Fin K → ℝ}
    {α γ lam : ℝ} {k : Fin K}
    (hk : q k < Finset.univ.sup' Finset.univ_nonempty q) :
    let M := Finset.univ.sup' Finset.univ_nonempty q
    let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
    allocWaterfill (fun j ↦ if q j = M then (1 : ℝ) / maxCount else 0) c α γ 1 lam k = 0 := by
  intro M maxCount
  have hne : q k ≠ M := hk.ne
  simp [allocWaterfill_def, hne]

/-- For any non-maximal layer (`q k < M`), the power-normalized water-filling allocation
`allocWaterfill (fun j ↦ q j ^ β / ∑ i, q i ^ β) c α γ 1 lam k` converges to `0` as
$\beta \to \infty$. -/
theorem tendsto_allocWaterfill_normalized_atTop_of_lt [Nonempty (Fin K)] {q c : Fin K → ℝ}
    {α γ lam : ℝ} (hq : ∀ j, 0 ≤ q j) (hpos : ∃ j, 0 < q j) (hα : 0 < α)
    {k : Fin K} (hc : 0 < c k) (hlam : 0 ≤ lam)
    (hk : q k < Finset.univ.sup' Finset.univ_nonempty q) :
    Tendsto (fun β : ℝ ↦ allocWaterfill (fun j ↦ q j ^ β / ∑ i, q i ^ β) c α γ 1 lam k)
      atTop (𝓝 0) := by
  have ht := tendsto_allocWaterfill_normalized_atTop (γ := γ) hq hpos hα hc hlam
  dsimp only at ht
  rw [allocWaterfill_maxShare_eq_zero_of_lt hk] at ht
  exact ht

private lemma sum_waterfill_strict_lt_of_lt' {w c : Fin K → ℝ} {α γ β lam₁ lam₂ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) (hc : ∀ k, 0 < c k) (hw : ∀ k, 0 ≤ w k)
    (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    (hsum_pos : 0 < ∑ k, c k * allocWaterfill w c α γ β lam₁ k) :
    ∑ k, c k * allocWaterfill w c α γ β lam₂ k <
      ∑ k, c k * allocWaterfill w c α γ β lam₁ k := by
  have hk₀ : ∃ k₀ : Fin K, 0 < allocWaterfill w c α γ β lam₁ k₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k, allocWaterfill w c α γ β lam₁ k = 0 :=
      fun k ↦ le_antisymm (hall k) (allocWaterfill_nonneg w c α γ β lam₁ k)
    simp only [hzero, mul_zero, Finset.sum_const_zero, lt_self_iff_false] at hsum_pos
  obtain ⟨k₀, hk₀⟩ := hk₀
  refine Finset.sum_lt_sum
    (fun k _ ↦ mul_le_mul_of_nonneg_left
      (allocWaterfill_le_of_le hα hγ (hc k) (hw k) hlam₁ hlam.le) (hc k).le)
    ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
      (allocWaterfill_lt_of_lt_of_pos hα (hc k₀) hlam₁ hlam hk₀) (hc k₀)⟩

/-- Full $\beta \to \infty$ convergence of optimal capacity allocations under power-normalized
quality scores: let `wβ β j := q j ^ β / ∑ i, q i ^ β` and
`wInf j := if q j = M then 1 / maxCount else 0` where `M = max_j q j` and
`maxCount = |{j : q j = M}|`. If `lamβ β ≥ 0` and `lamInf ≥ 0` are the KKT multipliers for
`wβ β` and `wInf` under budget `B > 0`, then:
1. `lamβ β → lamInf` as `β → ∞`;
2. for every layer `k`, `allocWaterfill (wβ β) c α γ 1 (lamβ β) k` converges to
   `allocWaterfill wInf c α γ 1 lamInf k`;
3. every non-maximal layer (`q k < M`) receives zero capacity in the limit optimal allocation. -/
theorem tendsto_optimal_alloc_normalized_atTop [Nonempty (Fin K)] {q c : Fin K → ℝ}
    {α γ B : ℝ} (hq : ∀ j, 0 ≤ q j) (hpos : ∃ j, 0 < q j) (hα : 0 < α) (hγ : 0 < γ)
    (hc : ∀ j, 0 < c j) (hB : 0 < B)
    {lamβ : ℝ → ℝ}
    (hlamβ : ∀ β : ℝ,
      let wβ : Fin K → ℝ := fun j ↦ q j ^ β / ∑ i, q i ^ β
      0 ≤ lamβ β ∧
      ∑ k, c k * allocWaterfill wβ c α γ 1 (lamβ β) k ≤ B ∧
      lamβ β * (∑ k, c k * allocWaterfill wβ c α γ 1 (lamβ β) k - B) = 0)
    {lamInf : ℝ}
    (hlamInf :
      let M := Finset.univ.sup' Finset.univ_nonempty q
      let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
      let wInf : Fin K → ℝ := fun j ↦ if q j = M then (1 : ℝ) / maxCount else 0
      0 ≤ lamInf ∧
      ∑ k, c k * allocWaterfill wInf c α γ 1 lamInf k ≤ B ∧
      lamInf * (∑ k, c k * allocWaterfill wInf c α γ 1 lamInf k - B) = 0) :
    let M := Finset.univ.sup' Finset.univ_nonempty q
    let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
    let wβ : ℝ → Fin K → ℝ := fun β j ↦ q j ^ β / ∑ i, q i ^ β
    let wInf : Fin K → ℝ := fun j ↦ if q j = M then (1 : ℝ) / maxCount else 0
    Tendsto lamβ atTop (𝓝 lamInf) ∧
      (∀ k : Fin K,
        Tendsto (fun β ↦ allocWaterfill (wβ β) c α γ 1 (lamβ β) k)
          atTop (𝓝 (allocWaterfill wInf c α γ 1 lamInf k))) ∧
      (∀ k : Fin K, q k < M → allocWaterfill wInf c α γ 1 lamInf k = 0) := by
  intro M maxCount wβ wInf
  have hwβ_nonneg : ∀ β : ℝ, ∀ j : Fin K, 0 ≤ wβ β j := fun β j ↦
    div_nonneg (Real.rpow_nonneg (hq j) β) (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hq i) β)
  have hwInf_nonneg : ∀ j : Fin K, 0 ≤ wInf j := fun j ↦ by
    dsimp only [wInf]
    split_ifs <;> positivity
  let Sβ : ℝ → ℝ → ℝ := fun β lam ↦ ∑ k, c k * allocWaterfill (wβ β) c α γ 1 lam k
  let SInf : ℝ → ℝ := fun lam ↦ ∑ k, c k * allocWaterfill wInf c α γ 1 lam k
  have hS_tendsto : ∀ {lam : ℝ}, 0 ≤ lam → Tendsto (fun β ↦ Sβ β lam) atTop (𝓝 (SInf lam)) := by
    intro lam hlam
    change Tendsto (fun β ↦ ∑ k ∈ (Finset.univ : Finset (Fin K)),
        c k * allocWaterfill (wβ β) c α γ 1 lam k)
      atTop (𝓝 (∑ k ∈ (Finset.univ : Finset (Fin K)),
        c k * allocWaterfill wInf c α γ 1 lam k))
    refine Finset.induction_on (Finset.univ : Finset (Fin K)) ?_ ?_
    · simp
    · intro k s hk ih
      have hterm :=
        (tendsto_allocWaterfill_normalized_atTop (γ := γ) hq hpos hα (hc k) hlam).const_mul (c k)
      simpa only [Finset.sum_insert hk] using hterm.add ih
  have hlam_tendsto : Tendsto lamβ atTop (𝓝 lamInf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev_upper : ∀ᶠ β : ℝ in atTop, lamβ β ≤ lamInf + ε / 2 := by
      set lamPlus : ℝ := lamInf + ε / 2 with hlamPlus_def
      have hlamPlus_pos : 0 < lamPlus := by linarith [hlamInf.1]
      have hSInf_lt : SInf lamPlus < B := by
        rcases eq_or_lt_of_le hlamInf.1 with h0 | hpos_inf
        · have hS0_le : SInf 0 ≤ B := by
            change ∑ k, c k * allocWaterfill wInf c α γ 1 0 k ≤ B
            simpa only [← h0] using hlamInf.2.1
          rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦
              mul_nonneg (hc k).le (allocWaterfill_nonneg wInf c α γ 1 0 k)) with hS0_0 | hS0_pos
          · have hle : SInf lamPlus ≤ SInf 0 :=
              allocWaterfill_sum_antitoneOn hα hγ.le hc hwInf_nonneg le_rfl hlamPlus_pos.le
                hlamPlus_pos.le
            have hS0_eq : SInf 0 = 0 := hS0_0.symm
            linarith
          · have hlt : SInf lamPlus < SInf 0 :=
              sum_waterfill_strict_lt_of_lt' hα hγ.le hc hwInf_nonneg le_rfl hlamPlus_pos
                hS0_pos
            exact hlt.trans_le hS0_le
        · have hSInf_eq : SInf lamInf = B := by
            have hsub : SInf lamInf - B = 0 :=
              (mul_eq_zero.mp hlamInf.2.2).resolve_left hpos_inf.ne'
            linarith
          have hlamInf_lt : lamInf < lamPlus := by linarith
          have hSInf_pos : 0 < SInf lamInf := by linarith
          have hlt : SInf lamPlus < SInf lamInf :=
            sum_waterfill_strict_lt_of_lt' hα hγ.le hc hwInf_nonneg hlamInf.1
              hlamInf_lt hSInf_pos
          linarith
      have hev_S : ∀ᶠ β : ℝ in atTop, Sβ β lamPlus < B :=
        (hS_tendsto hlamPlus_pos.le).eventually (Iio_mem_nhds hSInf_lt)
      filter_upwards [hev_S] with β hβ_lt
      by_contra hgt
      push Not at hgt
      have hlamβ_pos : 0 < lamβ β := hlamPlus_pos.trans hgt
      have hSβ_eq : Sβ β (lamβ β) = B := by
        have hsub : Sβ β (lamβ β) - B = 0 :=
          (mul_eq_zero.mp (hlamβ β).2.2).resolve_left hlamβ_pos.ne'
        linarith
      have hanti : Sβ β (lamβ β) ≤ Sβ β lamPlus :=
        allocWaterfill_sum_antitoneOn hα hγ.le hc (hwβ_nonneg β) hlamPlus_pos.le
          (hlamβ β).1 hgt.le
      linarith
    have hev_lower : ∀ᶠ β : ℝ in atTop, lamInf - ε / 2 ≤ lamβ β := by
      rcases le_or_gt lamInf (ε / 2) with hle | hlt
      · exact Eventually.of_forall fun β ↦ by linarith [(hlamβ β).1]
      · set lamMinus : ℝ := lamInf - ε / 2 with hlamMinus_def
        have hlamMinus_pos : 0 < lamMinus := by linarith
        have hlamMinus_lt : lamMinus < lamInf := by linarith
        have hSInf_eq : SInf lamInf = B := by
          have hsub : SInf lamInf - B = 0 :=
            (mul_eq_zero.mp hlamInf.2.2).resolve_left (hlamMinus_pos.trans hlamMinus_lt).ne'
          linarith
        have hSMinus_pos : 0 < SInf lamMinus := by
          have hanti : SInf lamInf ≤ SInf lamMinus :=
            allocWaterfill_sum_antitoneOn hα hγ.le hc hwInf_nonneg hlamMinus_pos.le hlamInf.1
              hlamMinus_lt.le
          linarith
        have hB_lt : B < SInf lamMinus := by
          have hlt' : SInf lamInf < SInf lamMinus :=
            sum_waterfill_strict_lt_of_lt' hα hγ.le hc hwInf_nonneg hlamMinus_pos.le
              hlamMinus_lt hSMinus_pos
          linarith
        have hev_S : ∀ᶠ β : ℝ in atTop, B < Sβ β lamMinus :=
          (hS_tendsto hlamMinus_pos.le).eventually (Ioi_mem_nhds hB_lt)
        filter_upwards [hev_S] with β hβ_gt
        by_contra hlt_lam
        push Not at hlt_lam
        have hanti : Sβ β lamMinus ≤ Sβ β (lamβ β) :=
          allocWaterfill_sum_antitoneOn hα hγ.le hc (hwβ_nonneg β) (hlamβ β).1
            hlamMinus_pos.le hlt_lam.le
        have hfeas : Sβ β (lamβ β) ≤ B := (hlamβ β).2.1
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_upper.and hev_lower)
    refine ⟨N, fun β hβ ↦ ?_⟩
    obtain ⟨hup, hlo⟩ := hN β hβ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨hlam_tendsto, fun k ↦ ?_, fun k hk ↦ allocWaterfill_maxShare_eq_zero_of_lt hk⟩
  have hw_tendsto : Tendsto (fun β : ℝ ↦ wβ β k) atTop (𝓝 (wInf k)) :=
    tendsto_rpow_div_sum_rpow_atTop hq hpos k
  have hpair : Tendsto (fun β : ℝ ↦ (wβ β k, lamβ β)) atTop (𝓝 (wInf k, lamInf)) :=
    hw_tendsto.prodMk_nhds hlam_tendsto
  have hden_ne : (α + lamInf) * c k ≠ 0 := (mul_pos (by linarith [hlamInf.1]) (hc k)).ne'
  have hF_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ max (γ * p.1 / ((α + p.2) * c k) - 1) 0) (wInf k, lamInf) := by
    have hnum : ContinuousAt (fun p : ℝ × ℝ ↦ γ * p.1) (wInf k, lamInf) :=
      (continuous_const.mul continuous_fst).continuousAt
    have hden : ContinuousAt (fun p : ℝ × ℝ ↦ (α + p.2) * c k) (wInf k, lamInf) :=
      ((continuous_const.add continuous_snd).mul continuous_const).continuousAt
    have hdiv : ContinuousAt (fun p : ℝ × ℝ ↦ γ * p.1 / ((α + p.2) * c k) - 1)
        (wInf k, lamInf) :=
      (hnum.div hden hden_ne).sub continuousAt_const
    exact hdiv.sup continuousAt_const
  have hcomp := hF_cont.tendsto.comp hpair
  simpa only [Function.comp_def, allocWaterfill_def, Real.rpow_one] using hcomp

/-- Existence form of full $\beta \to \infty$ convergence of optimal capacity allocations under
power-normalized quality scores. -/
theorem exists_tendsto_optimal_alloc_normalized_atTop [Nonempty (Fin K)] {q c : Fin K → ℝ}
    {α γ B : ℝ} (hq : ∀ j, 0 ≤ q j) (hpos : ∃ j, 0 < q j) (hα : 0 < α) (hγ : 0 < γ)
    (hc : ∀ j, 0 < c j) (hB : 0 < B) :
    let M := Finset.univ.sup' Finset.univ_nonempty q
    let maxCount := (Finset.univ.filter fun j ↦ q j = M).card
    let wβ : ℝ → Fin K → ℝ := fun β j ↦ q j ^ β / ∑ i, q i ^ β
    let wInf : Fin K → ℝ := fun j ↦ if q j = M then (1 : ℝ) / maxCount else 0
    ∃ (lamβ : ℝ → ℝ) (lamInf : ℝ),
      (∀ β : ℝ,
        0 ≤ lamβ β ∧
        ∑ k, c k * allocWaterfill (wβ β) c α γ 1 (lamβ β) k ≤ B ∧
        lamβ β * (∑ k, c k * allocWaterfill (wβ β) c α γ 1 (lamβ β) k - B) = 0) ∧
      (0 ≤ lamInf ∧
        ∑ k, c k * allocWaterfill wInf c α γ 1 lamInf k ≤ B ∧
        lamInf * (∑ k, c k * allocWaterfill wInf c α γ 1 lamInf k - B) = 0) ∧
      Tendsto lamβ atTop (𝓝 lamInf) ∧
      (∀ k : Fin K,
        Tendsto (fun β ↦ allocWaterfill (wβ β) c α γ 1 (lamβ β) k)
          atTop (𝓝 (allocWaterfill wInf c α γ 1 lamInf k))) ∧
      (∀ k : Fin K, q k < M → allocWaterfill wInf c α γ 1 lamInf k = 0) := by
  intro M maxCount wβ wInf
  have hβ_ex : ∀ β : ℝ, ∃ lam : ℝ, 0 ≤ lam ∧
      ∑ k, c k * allocWaterfill (wβ β) c α γ 1 lam k ≤ B ∧
      lam * (∑ k, c k * allocWaterfill (wβ β) c α γ 1 lam k - B) = 0 := by
    intro β
    have hwβ : ∀ j, 0 ≤ wβ β j := fun j ↦
      div_nonneg (Real.rpow_nonneg (hq j) β)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hq i) β)
    obtain ⟨lam, hlam, _⟩ :=
      existsUnique_alloc_kkt_multiplier (q := wβ β) (c := c) (α := α) (γ := γ) (β := 1) (B := B)
        hα hγ hc hwβ hB
    exact ⟨lam, hlam⟩
  choose lamβ hlamβ using hβ_ex
  have hwInf : ∀ j, 0 ≤ wInf j := fun j ↦ by
    dsimp only [wInf]
    split_ifs <;> positivity
  obtain ⟨lamInf, hlamInf, _⟩ :=
    existsUnique_alloc_kkt_multiplier (q := wInf) (c := c) (α := α) (γ := γ) (β := 1) (B := B)
      hα hγ hc hwInf hB
  obtain ⟨ht1, ht2, ht3⟩ :=
    tendsto_optimal_alloc_normalized_atTop hq hpos hα hγ hc hB hlamβ hlamInf
  exact ⟨lamβ, lamInf, hlamβ, hlamInf, ht1, ht2, ht3⟩

end BetaInfinityRegime

section BenchmarkWitness

/-- Concrete two-layer benchmark instance verifying joint satisfiability of the allocation
hypotheses, active budget saturation, closed-form KKT optimality, and Euclidean lift membership. -/
theorem fin2_allocation_benchmark :
    let ζSq : Fin 2 → ℝ := ![3, 1]
    let q : Fin 2 → ℝ := normQualityScore ζSq
    let c : Fin 2 → ℝ := ![1, 1]
    let eStar : Fin 2 → ℝ := allocWaterfill q c 1 4 1 (1 / 2)
    q 0 = 3 / 4 ∧ q 1 = 1 / 4 ∧
      eStar 0 = 1 ∧ eStar 1 = 0 ∧
      eStar ∈ allocFeasibleSet c 1 ∧
      WithLp.toLp 2 eStar ∈ allocEuclideanFeasibleSet c 1 ∧
      IsMinOn (logAllocObj q c 1 4 1) (allocFeasibleSet c 1) eStar := by
  intro ζSq q c eStar
  have hsum : ∑ j : Fin 2, ζSq j = 4 := by
    rw [Fin.sum_univ_two]
    norm_num [ζSq]
  have hq0 : q 0 = 3 / 4 := by
    simp only [q, normQualityScore_def, hsum]
    norm_num [ζSq]
  have hq1 : q 1 = 1 / 4 := by
    simp only [q, normQualityScore_def, hsum]
    norm_num [ζSq]
  have he0 : eStar 0 = 1 := by
    simp only [eStar, allocWaterfill_def, hq0]
    norm_num [c]
  have he1 : eStar 1 = 0 := by
    simp only [eStar, allocWaterfill_def, hq1]
    norm_num [c]
  have hq_nonneg : ∀ k : Fin 2, 0 ≤ q k :=
    normQualityScore_nonneg (fun k ↦ by fin_cases k <;> norm_num [ζSq])
  have hc_pos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hfeas : ∑ k : Fin 2, c k * eStar k ≤ 1 := by
    rw [Fin.sum_univ_two, he0, he1]
    norm_num [c]
  have hslack : (1 / 2 : ℝ) * (∑ k : Fin 2, c k * eStar k - 1) = 0 := by
    rw [Fin.sum_univ_two, he0, he1]
    norm_num [c]
  obtain ⟨heStar_mem, heStar_min, _⟩ :=
    alloc_kkt_sufficient (β := 1) zero_lt_one (by norm_num) hc_pos hq_nonneg
      (by norm_num) hfeas hslack
  exact ⟨hq0, hq1, he0, he1, heStar_mem,
    toLp_mem_allocEuclideanFeasibleSet_iff.mpr heStar_mem, heStar_min⟩

end BenchmarkWitness

end Papers.arxiv_2603_00910
