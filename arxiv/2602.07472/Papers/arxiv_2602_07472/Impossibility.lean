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

public import Papers.arxiv_2602_07472.Preliminary
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Pi

import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Bandit Allocational Instability: Impossibility Theorem and Worst-Case Regimes

This module formalizes the main impossibility theorem characterizing the fundamental trade-off
between worst-case expected pseudo-regret `\mathcal{R}_T` and worst-case allocation variability
`\mathcal{S}_T`, its consequences across regret-scaling regimes, the localization of worst-case
allocation variability to vanishing-gap instances, the Gaussian reward-table change-of-measure
identity, and the uniform `\Theta(T)` allocation-variability lower bound over `\Delta \in
[0, c_1 / \sqrt{T}]` for minimax regret-optimal algorithms from Yilun Chen and Jiaqi Lu,
*"Bandit Allocational Instability"*, arXiv:2602.07472v1, proved under standard Lean axioms.

## Main declarations

* `expectedPulls_sub_le_mul_sqrt_klDiv`, `sqrt_div_twenty_seven_le_sSup_inferiorPulls_mul`,
  `exists_const_sqrt_le_worstCaseRegret`, `exists_const_sqrt_le_policyWorstCaseRegret`.
* `gapSeq`, `exists_gap_step_of_lt_div_eight`, `le_sSup_inferiorPulls_mul_or_le_mul_sSup_abs_sub`,
  `eventually_twoArm_tradeoff_ge`, `liminf_twoArm_tradeoff_gt`.
* `worstCaseRegret_ge_or_worstCaseRegret_mul_worstCaseVariability_ge`,
  `policyWorstCaseRegret_ge_or_mul_policyWorstCaseVariability_ge`,
  `eventually_worstCaseRegret_mul_worstCaseVariability_ge_explicit`,
  `liminf_worstCaseRegret_mul_worstCaseVariability_gt_explicit`,
  `exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge`,
  `exists_const_liminf_worstCaseRegret_mul_worstCaseVariability_gt`,
  `exists_const_eventually_policyWorstCaseRegret_mul_Variability_ge`,
  `exists_const_liminf_policyWorstCaseRegret_mul_Variability_gt`.
* `exists_worstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow`,
  `exists_worstCaseVariability_bounds_of_regret_le_sqrt`,
  `tendsto_worstCaseVariability_div_sqrt_atTop`,
  `exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow`,
  `exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt`,
  `tendsto_policyWorstCaseVariability_div_sqrt_atTop`,
  `exists_sSup_allocVariability_twoArmGaussianScaled_ge_of_regret_le_rpow`,
  `exists_sSup_twoArmVariability_ge_of_regret_le_rpow`.
* `twoArmGaussianTableMeasure`, `twoArmGaussianTablePDF`, `twoArmGaussianTablePDF_div_zero`,
  `integral_twoArmGaussianTableMeasure_change_of_measure`,
  `exists_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc`,
  `exists_twoArmVariability_ge_of_minimax_regret_on_Icc`,
  `exists_policy_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc`,
  `exists_policy_twoArmVariability_ge_of_minimax_regret_on_Icc`.

## Source correspondence

* `Arxiv_main.tex`, Sections 3 and 6, Appendices A and B:
  `\label{thm:lower-bound}`,
  `\label{lem:change-of-measure}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07472

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Scaled Two-Armed Gaussian Instances and Minimax Regret Lower Bound -/
private noncomputable abbrev gScaled (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) (Δ : ℝ) : ℝ :=
  expectedPulls π (twoArmGaussianScaled σ Δ) T 1
private noncomputable abbrev cLoc : ℝ := √((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4
private noncomputable abbrev supRegretScaled (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) (B : ℝ) : ℝ :=
  sSup ((fun Δ : ℝ ↦ expectedPulls π (twoArmGaussianScaled σ Δ) T 1 * Δ) '' Set.Icc 0 B)
private noncomputable abbrev supRegretIcc (π : BanditAlgorithm 2) (T : ℕ) : ℝ :=
  sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1)
private noncomputable abbrev supStepIcc (π : BanditAlgorithm 2) (T : ℕ) : ℝ := sSup ((fun Δ : ℝ ↦
    |inferiorPulls π T Δ - inferiorPulls π T (Δ + 1 / √(inferiorPulls π T Δ))|) '' Set.Icc 0 1)
/-- Optimal mean reward of `twoArmGaussianScaled σ Δ` is `0` for `Δ ≥ 0`. -/
theorem optMean_twoArmGaussianScaled_of_nonneg (σ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    optMean (twoArmGaussianScaled σ Δ) = 0 := by
  refine le_antisymm ((optMean_le_iff _ 0).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [hΔ]
  · simpa using armMean_le_optMean (twoArmGaussianScaled σ Δ) 0
/-- Expected pseudo-regret on `twoArmGaussianScaled σ Δ` is `Δ * 𝔼[N_{2, T}]` for `Δ ≥ 0`. -/
theorem pseudoRegret_twoArmGaussianScaled_of_nonneg (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    pseudoRegret π (twoArmGaussianScaled σ Δ) T =
      Δ * expectedPulls π (twoArmGaussianScaled σ Δ) T 1 := by
  simp [pseudoRegret_def, Fin.sum_univ_two, armGap_def,
    optMean_twoArmGaussianScaled_of_nonneg σ hΔ]
/-- Finiteness of single-arm KL divergence between `twoArmGaussianScaled σ Δ` and `Δ'`. -/
theorem klDiv_law_twoArmGaussianScaled_ne_top {σ : ℝ} (hσ : σ ≠ 0) (Δ Δ' : ℝ) (i : Fin 2) :
    klDiv ((twoArmGaussianScaled σ Δ).law i) ((twoArmGaussianScaled σ Δ').law i) ≠ ∞ := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun h0 ↦ hσ (sq_eq_zero_iff.mp (congrArg
    NNReal.toReal h0))
  fin_cases i
  · simp
  · simpa using InformationTheory.klDiv_gaussianReal_ne_top (m₁ := -Δ) (m₂ := -Δ') hv hv
/-- Finiteness of interaction-measure KL divergence on `twoArmGaussianScaled σ`. -/
theorem klDiv_interactionMeasure_twoArmGaussianScaled_ne_top (π : BanditAlgorithm 2) {σ : ℝ}
    (hσ : σ ≠ 0) (T : ℕ) (Δ Δ' : ℝ) : klDiv (interactionMeasure π (twoArmGaussianScaled σ Δ) T)
    (interactionMeasure π (twoArmGaussianScaled σ Δ') T) ≠ ∞ :=
  klDiv_interactionMeasure_ne_top π _ _ T (klDiv_law_twoArmGaussianScaled_ne_top hσ Δ Δ')
/-- Exact KL divergence between interaction measures on `twoArmGaussianScaled σ`. -/
theorem toReal_klDiv_interactionMeasure_twoArmGaussianScaled (π : BanditAlgorithm 2) {σ : ℝ}
    (hσ : σ ≠ 0) (T : ℕ) (Δ Δ' : ℝ) : (klDiv (interactionMeasure π (twoArmGaussianScaled σ Δ) T)
    (interactionMeasure π (twoArmGaussianScaled σ Δ') T)).toReal =
      expectedPulls π (twoArmGaussianScaled σ Δ) T 1 * ((Δ - Δ') ^ 2 / (2 * σ ^ 2)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun h0 ↦ hσ (sq_eq_zero_iff.mp (congrArg
    NNReal.toReal h0))
  rw [toReal_klDiv_interactionMeasure_two_arm π _ _ T (klDiv_law_twoArmGaussianScaled_ne_top hσ Δ
    Δ')]
  simp only [twoArmGaussianScaled_law_zero, klDiv_self, ENNReal.toReal_zero, mul_zero, zero_add,
    twoArmGaussianScaled_law_one]
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var (-Δ) (-Δ') hv]
  congr 1; change (-Δ - -Δ') ^ 2 / (2 * σ ^ 2) = (Δ - Δ') ^ 2 / (2 * σ ^ 2); ring
/-- Local sensitivity lower bound on `twoArmGaussianScaled σ Δ` at step `σ / √(g(Δ))`. -/
theorem max_allocVariability_twoArmGaussianScaled_ge_local_step (π : BanditAlgorithm 2)
    {σ : ℝ} (hσ : 0 < σ) (T : ℕ) (Δ : ℝ)
    (hg : 0 < expectedPulls π (twoArmGaussianScaled σ Δ) T 1) :
    let Δ' := Δ + σ / √(expectedPulls π (twoArmGaussianScaled σ Δ) T 1)
    (√((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4) *
        |expectedPulls π (twoArmGaussianScaled σ Δ) T 1 -
          expectedPulls π (twoArmGaussianScaled σ Δ') T 1| ≤
      max (allocVariability π (twoArmGaussianScaled σ Δ) T)
        (allocVariability π (twoArmGaussianScaled σ Δ') T) := by
  intro Δ'; have hvar := max_allocVariability_ge_of_klDiv_ne_top π (twoArmGaussianScaled σ Δ)
    (twoArmGaussianScaled σ Δ') T (klDiv_interactionMeasure_twoArmGaussianScaled_ne_top π hσ.ne' T
    Δ Δ')
  have hkl : (klDiv (interactionMeasure π (twoArmGaussianScaled σ Δ) T) (interactionMeasure π
    (twoArmGaussianScaled σ Δ') T)).toReal = 1 / 2 := by
    rw [toReal_klDiv_interactionMeasure_twoArmGaussianScaled π hσ.ne' T Δ Δ']
    have hsub : Δ - Δ' = -(σ / √(expectedPulls π (twoArmGaussianScaled σ Δ) T 1)) := by
      dsimp [Δ']; ring
    have hsq : (Δ - Δ') ^ 2 = σ ^ 2 / expectedPulls π (twoArmGaussianScaled σ Δ) T 1 := by
      rw [hsub, neg_sq, div_pow, Real.sq_sqrt hg.le]
    rw [hsq]; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'; field_simp [hg.ne', hσ2]
  rw [hkl, ← neg_div] at hvar; linarith
/-- Under any regular algorithm, `𝔼[N_{2, T}] = T / 2` on `twoArmGaussianScaled σ 0`. -/
theorem expectedPulls_twoArmGaussianScaled_zero {π : BanditAlgorithm 2} (hπ :
    IsRegularAlgorithm π) (σ : ℝ) (T : ℕ) :
    expectedPulls π (twoArmGaussianScaled σ 0) T 1 = (T : ℝ) / 2 := by
  have hsymm := hπ.symm_expectedPulls (twoArmGaussianScaled σ 0) T 0 1 (by simp)
  have hsum := expectedPulls_zero_add_expectedPulls_one π (twoArmGaussianScaled σ 0) T
  linarith
private lemma natCast_eq_sum_range_ite {n T : ℕ} (hn : n ≤ T) : (n : ℝ) = ∑ k ∈ Finset.range T, if
    k < n then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, Nat.cast_inj]
  have hfilt : (Finset.range T).filter (· < n) = Finset.range n := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]
private lemma expectedPulls_one_eq_sum_range_measureReal (π : BanditAlgorithm 2) (ν :
    BanditInstance 2) (T : ℕ) : expectedPulls π ν T 1 = ∑ k ∈ Finset.range T, (interactionMeasure π
    ν T).real {h : History 2 T | k < pullCount 1 T h} := by
  let E : ℕ → Set (History 2 T) := fun k ↦ {h | k < pullCount 1 T h}
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_lt measurable_const
    (measurable_pullCount 1 T)
  have hfun : (fun h : History 2 T ↦ (pullCount 1 T h : ℝ)) = fun h ↦ ∑ k ∈ Finset.range T, (E
    k).indicator (fun _ ↦ (1 : ℝ)) h := by
    ext h; rw [natCast_eq_sum_range_ite (pullCount_le 1 T h)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [E, Set.indicator]
  rw [expectedPulls_def, hfun,
    integral_finsetSum (Finset.range T) fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hE k)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_indicator_const _ (hE k), smul_eq_mul, mul_one]
/-- Layer-cake and Pinsker perturbation bound on expected pull counts: for any two-armed bandit
instances `ν, ν'` and algorithm `π`, `𝔼_ν[N_{2, T}] - 𝔼_{ν'}[N_{2, T}] ≤ T * √(D_{\mathrm{KL}}(P_{ν,
π} ‖ P_{ν', π}) / 2)`. -/
theorem expectedPulls_sub_le_mul_sqrt_klDiv (π : BanditAlgorithm 2) (ν ν' : BanditInstance 2) (T :
    ℕ) (hfin : klDiv (interactionMeasure π ν T) (interactionMeasure π ν' T) ≠ ∞) : expectedPulls π
    ν T 1 - expectedPulls π ν' T 1 ≤ (T : ℝ) * √((klDiv (interactionMeasure π ν T)
    (interactionMeasure π ν' T)).toReal / 2) := by
  let P := interactionMeasure π ν T; let P' := interactionMeasure π ν' T
  let E : ℕ → Set (History 2 T) := fun k ↦ {h | k < pullCount 1 T h}
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_lt measurable_const
    (measurable_pullCount 1 T)
  rw [expectedPulls_one_eq_sum_range_measureReal π ν T, expectedPulls_one_eq_sum_range_measureReal
    π ν' T, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range T, P.real (E k) - P'.real (E k) ≤ √((klDiv P P').toReal / 2) :=
    fun k _ ↦ by
    have hpinsker := (ENNReal.ofReal_le_iff_le_toReal hfin).mp
      (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := P) (ν := P') (hE k))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  calc ∑ k ∈ Finset.range T, (P.real (E k) - P'.real (E k))
      ≤ ∑ _k ∈ Finset.range T, √((klDiv P P').toReal / 2) := Finset.sum_le_sum hterm
    _ = (T : ℝ) * √((klDiv P P').toReal / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private lemma bddAbove_expectedPulls_twoArmGaussianScaled_mul (π : BanditAlgorithm 2) (σ : ℝ) (T :
    ℕ) {S : Set ℝ} {B : ℝ} (hB : 0 ≤ B) (hS : ∀ Δ ∈ S, Δ ≤ B) : BddAbove ((fun Δ : ℝ ↦ gScaled π σ
    T Δ * Δ) '' S) := by
  refine ⟨(T : ℝ) * B, ?_⟩; rintro _ ⟨Δ, hΔ, rfl⟩
  have hg0 := expectedPulls_nonneg π (twoArmGaussianScaled σ Δ) T 1
  have hgT := expectedPulls_le π (twoArmGaussianScaled σ Δ) T 1
  rcases le_or_gt 0 Δ with hΔ0 | hΔ0
  · exact mul_le_mul hgT (hS Δ hΔ) hΔ0 (Nat.cast_nonneg T)
  · exact (mul_nonpos_of_nonneg_of_nonpos hg0 hΔ0.le).trans (mul_nonneg (Nat.cast_nonneg T) hB)
private lemma bddAbove_inferiorPulls_mul (π : BanditAlgorithm 2) (T : ℕ) {S : Set ℝ} {B : ℝ} (hB :
    0 ≤ B) (hS : ∀ Δ ∈ S, Δ ≤ B) : BddAbove ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' S) := by
  have heq : (fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) = fun Δ : ℝ ↦ gScaled π 1 T Δ * Δ := by
    ext Δ; simp [gScaled, inferiorPulls_def, twoArmGaussianScaled_one]
  rw [heq]; exact bddAbove_expectedPulls_twoArmGaussianScaled_mul π 1 T hB hS
private lemma bddAbove_abs_inferiorPulls_sub (π : BanditAlgorithm 2) (T : ℕ) (f : ℝ → ℝ) (S : Set
    ℝ) : BddAbove ((fun Δ : ℝ ↦ |inferiorPulls π T Δ - inferiorPulls π T (f Δ)|) '' S) := by
  refine ⟨(T : ℝ), ?_⟩; rintro _ ⟨Δ, _, rfl⟩; rw [abs_le]
  have h1 := inferiorPulls_nonneg π T Δ; have h2 := inferiorPulls_le π T Δ
  have h3 := inferiorPulls_nonneg π T (f Δ); have h4 := inferiorPulls_le π T (f Δ)
  constructor <;> linarith
private lemma sqrt_div_le_sSup_expectedPulls_twoArmGaussianScaled_mul {π : BanditAlgorithm 2} (hπ :
    IsRegularAlgorithm π) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hBσ : B ≤ σ) {T : ℕ} (hT : 1 ≤ T) :
    (B / (4 * √2)) * √(T : ℝ) ≤ supRegretScaled π σ T B := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have h2T_ge_one : (1 : ℝ) ≤ 2 * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  let Δ := B / √(2 * (T : ℝ)); have hΔ_nonneg : 0 ≤ Δ := div_nonneg hB.le (Real.sqrt_nonneg _)
  have hΔ_le : Δ ≤ B := div_le_self hB.le (Real.one_le_sqrt.mpr h2T_ge_one)
  have hdiff := expectedPulls_sub_le_mul_sqrt_klDiv π (twoArmGaussianScaled σ 0)
    (twoArmGaussianScaled σ Δ) T (klDiv_interactionMeasure_twoArmGaussianScaled_ne_top π hσ.ne' T 0
    Δ)
  change gScaled π σ T 0 - gScaled π σ T Δ ≤ _ at hdiff
  rw [toReal_klDiv_interactionMeasure_twoArmGaussianScaled π hσ.ne' T 0 Δ,
    expectedPulls_twoArmGaussianScaled_zero hπ σ T] at hdiff
  have hkl_le : ((T : ℝ) / 2 * ((0 - Δ) ^ 2 / (2 * σ ^ 2))) / 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have hΔ_sq : Δ ^ 2 = B ^ 2 / (2 * (T : ℝ)) := by
      dsimp [Δ]; rw [div_pow, Real.sq_sqrt (by positivity)]
    have hEq : ((T : ℝ) / 2 * ((0 - Δ) ^ 2 / (2 * σ ^ 2))) / 2 = (B / (4 * σ)) ^ 2 := by
      rw [zero_sub, neg_sq, hΔ_sq]; field_simp [hT_pos.ne', hσ.ne']; ring
    rw [hEq]
    have hdiv : B / (4 * σ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  have hsqrt_le : √(((T : ℝ) / 2 * ((0 - Δ) ^ 2 / (2 * σ ^ 2))) / 2) ≤ 1 / 4 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] using Real.sqrt_le_sqrt hkl_le
  have hg_ge : (T : ℝ) / 4 ≤ gScaled π σ T Δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hT_pos.le
    have h0 := expectedPulls_twoArmGaussianScaled_zero hπ σ T
    dsimp [gScaled] at hdiff ⊢; linarith
  have hprod : (B / (4 * √2)) * √(T : ℝ) ≤ gScaled π σ T Δ * Δ := by
    calc (B / (4 * √2)) * √(T : ℝ) = ((T : ℝ) / 4) * Δ := by
          dsimp [Δ]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsqrtT : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
          have hsqrt2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hsqrtT, hsqrt2]; exact Real.sq_sqrt hT_pos.le
      _ ≤ gScaled π σ T Δ * Δ := mul_le_mul_of_nonneg_right hg_ge hΔ_nonneg
  exact hprod.trans (le_csSup (bddAbove_expectedPulls_twoArmGaussianScaled_mul π σ T hB.le fun _ hx
    ↦ hx.2) ⟨Δ, ⟨hΔ_nonneg, hΔ_le⟩, rfl⟩)
/-- **Two-armed Gaussian minimax regret lower bound** (`1 / 27` constant): for any regular algorithm
`π : BanditAlgorithm 2` and horizon `T ≥ 1`, `√T / 27 ≤ \sup_{Δ ∈ [0, 1]} g_T(Δ) * Δ`. -/
theorem sqrt_div_twenty_seven_le_sSup_inferiorPulls_mul {π : BanditAlgorithm 2} (hπ :
    IsRegularAlgorithm π) {T : ℕ} (hT : 1 ≤ T) : √(T : ℝ) / 27 ≤ sSup ((fun Δ : ℝ ↦ inferiorPulls π
    T Δ * Δ) '' Set.Icc 0 1) := by
  have h := sqrt_div_le_sSup_expectedPulls_twoArmGaussianScaled_mul hπ zero_lt_one zero_lt_one
    le_rfl hT
  have heq : (fun Δ : ℝ ↦ gScaled π 1 T Δ * Δ) = fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ := by
    ext Δ; simp [gScaled, inferiorPulls_def, twoArmGaussianScaled_one]
  unfold supRegretScaled at h; rw [heq, one_div_mul_eq_div] at h
  have hle : 4 * √(2 : ℝ) ≤ 27 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ←
      Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hle).trans h

private lemma supRegretScaled_le_worstCaseRegret (π : BanditAlgorithm 2) {M σ B : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hB : 0 ≤ B) (hBM : B ≤ M) (T : ℕ) :
    supRegretScaled π σ T B ≤ worstCaseRegret π M σ T := by
  refine csSup_le ((Set.nonempty_Icc.mpr hB).image _) ?_
  rintro _ ⟨Δ, hΔ, rfl⟩; dsimp only
  rw [mul_comm, ← pseudoRegret_twoArmGaussianScaled_of_nonneg π σ T hΔ.1]
  exact le_worstCaseRegret π
    (isSubgaussianInstance_twoArmGaussianScaled hM hσ hΔ.1 (hΔ.2.trans hBM)) T

/-- **Minimax expected pseudo-regret lower bound** over `SubgaussianClass M σ 2` for general
`0 < M` and `0 < σ`: `\mathcal{R}_T = \Omega(\sqrt{T})` for all `T ≥ 1`. -/
theorem exists_const_sqrt_le_worstCaseRegret {M σ : ℝ} (hM : 0 < M) (hσ : 0 < σ) :
    ∃ c_min > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
      ∀ (T : ℕ), 1 ≤ T → c_min * √(T : ℝ) ≤ worstCaseRegret π M σ T := by
  let B := min M σ; have hB : 0 < B := lt_min hM hσ
  refine ⟨B / (4 * √2), by positivity, fun π hπ T hT ↦ ?_⟩
  exact (sqrt_div_le_sSup_expectedPulls_twoArmGaussianScaled_mul hπ hσ hB
    (min_le_right M σ) hT).trans
    (supRegretScaled_le_worstCaseRegret π hM hσ hB.le (min_le_left M σ) T)

/-- **Minimax expected pseudo-regret lower bound** over `BoundedArmSubgaussianClass M σ Kbar`
(`0 < M`, `0 < σ`, `2 ≤ Kbar`): `\mathcal{R}_T = \Omega(\sqrt{T})` for all `T ≥ 1`. -/
theorem exists_const_sqrt_le_policyWorstCaseRegret {M σ Kbar : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hKbar : 2 ≤ Kbar) :
    ∃ c_min > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      ∀ (T : ℕ), 1 ≤ T → c_min * √(T : ℝ) ≤ policyWorstCaseRegret pol M σ Kbar T := by
  obtain ⟨c_min, hc_pos, hc⟩ := exists_const_sqrt_le_worstCaseRegret hM hσ
  refine ⟨c_min, hc_pos, fun pol hpol T hT ↦ (hc (pol.alg 2) (hpol 2 le_rfl) T hT).trans ?_⟩
  exact worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl (by exact_mod_cast hKbar) T

/-! ### 2. Recursive Gap Sequence and Fundamental Tension Lemma -/
/-- Recursive gap sequence `Δ_{m, T}^{(σ)}` for scaled two-armed Gaussian instances. -/
noncomputable def gapSeqScaled (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => gapSeqScaled π σ T m +
      σ / √(expectedPulls π (twoArmGaussianScaled σ (gapSeqScaled π σ T m)) T 1)
/-- Recursive gap sequence `Δ_{m, T}` for unit-variance two-armed Gaussian instances:
`Δ_{0, T} = 0` and `Δ_{m + 1, T} = Δ_{m, T} + 1 / √(g_T(Δ_{m, T}))`. -/
noncomputable def gapSeq (π : BanditAlgorithm 2) (T : ℕ) : ℕ → ℝ := gapSeqScaled π 1 T
@[simp] theorem gapSeq_zero (π : BanditAlgorithm 2) (T : ℕ) : gapSeq π T 0 = 0 := rfl
@[simp] theorem gapSeq_succ (π : BanditAlgorithm 2) (T m : ℕ) : gapSeq π T (m + 1) = gapSeq π T m +
    1 / √(inferiorPulls π T (gapSeq π T m)) := by
  simp [gapSeq, gapSeqScaled, inferiorPulls_def, twoArmGaussianScaled_one]
private lemma gapSeqScaled_nonneg (π : BanditAlgorithm 2) {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) :
    ∀ m : ℕ, 0 ≤ gapSeqScaled π σ T m
  | 0 => le_rfl
  | m + 1 => add_nonneg (gapSeqScaled_nonneg π hσ T m) (div_nonneg hσ (Real.sqrt_nonneg _))
theorem gapSeq_nonneg (π : BanditAlgorithm 2) (T m : ℕ) : 0 ≤ gapSeq π T m :=
  gapSeqScaled_nonneg π zero_le_one T m
private lemma gapSeqScaled_mono (π : BanditAlgorithm 2) {σ : ℝ} (hσ : 0 ≤ σ) (T : ℕ) : Monotone
    (gapSeqScaled π σ T) :=
  monotone_nat_of_le_succ fun _ ↦ le_add_of_nonneg_right (div_nonneg hσ (Real.sqrt_nonneg _))
theorem gapSeq_mono (π : BanditAlgorithm 2) (T : ℕ) : Monotone (gapSeq π T) :=
  gapSeqScaled_mono π zero_le_one T
private lemma mul_div_sqrt_le_gapSeqScaled {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π)
    {σ : ℝ} (hσ : 0 ≤ σ) {T : ℕ} (hT : 2 ≤ T) :
    ∀ m : ℕ, (m : ℝ) * σ / √(T : ℝ) ≤ gapSeqScaled π σ T m
  | 0 => by simp [gapSeqScaled]
  | m + 1 => by
    rw [gapSeqScaled, Nat.cast_succ, add_mul, one_mul, add_div]
    refine add_le_add (mul_div_sqrt_le_gapSeqScaled hπ hσ hT m) ?_
    have h1 := hπ.one_le_expectedPulls (twoArmGaussianScaled σ (gapSeqScaled π σ T m)) T 1 hT
    have hle := expectedPulls_le π (twoArmGaussianScaled σ (gapSeqScaled π σ T m)) T 1
    exact div_le_div_of_nonneg_left hσ (Real.sqrt_pos.mpr (zero_lt_one.trans_le h1))
      (Real.sqrt_le_sqrt hle)
/-- For `T ≥ 2` and any regular algorithm `π`, `m / √T ≤ gapSeq π T m` for all `m : ℕ`. -/
theorem div_sqrt_le_gapSeq {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π) {T : ℕ} (hT : 2 ≤ T)
    (m : ℕ) : (m : ℝ) / √(T : ℝ) ≤ gapSeq π T m := by
  simpa [gapSeq] using mul_div_sqrt_le_gapSeqScaled hπ zero_le_one hT m
private lemma exists_lt_of_lt_sum_range {τ : ℕ} (hτ : 1 ≤ τ) {f : ℕ → ℝ} {c : ℝ} (hsum : c ≤ ∑ m ∈
    Finset.range τ, f m) : ∃ m < τ, c / (τ : ℝ) ≤ f m := by
  by_contra! hlt
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hτ)
  have hstrict : ∑ m ∈ Finset.range τ, f m < ∑ _m ∈ Finset.range τ, (c / (τ : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun m hm ↦ hlt m
    (Finset.mem_range.mp hm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ c hτ_pos.ne'] at hstrict
  exact hstrict.not_ge hsum
private lemma sum_range_sub_gapSeqScaled (π : BanditAlgorithm 2) (σ : ℝ) (T : ℕ) (g : ℝ → ℝ) :
    ∀ n : ℕ, ∑ m ∈ Finset.range n, (g (gapSeqScaled π σ T m) - g (gapSeqScaled π σ T (m + 1))) =
        g (gapSeqScaled π σ T 0) - g (gapSeqScaled π σ T n)
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_sub_gapSeqScaled π σ T g n]; ring
private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) : x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]
private lemma four_mul_sqrt_two_le_sixteen : 4 * √(2 : ℝ) ≤ 16 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ←
    Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by norm_num)
private lemma exists_gap_step_scaled_of_lt_div_eight {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hBσ : B ≤ σ) {T : ℕ}
    (hT2 : 2 ≤ T) (hT_scale : (4 * σ / B) ^ 2 ≤ (T : ℝ))
    (hreg : supRegretScaled π σ T B < (B / 8) * (T : ℝ)) :
    ∃ Δ ∈ Set.Icc (0 : ℝ) B,
      let Δ' := Δ + σ / √(gScaled π σ T Δ)
      Δ' ∈ Set.Icc (0 : ℝ) B ∧ (T : ℝ) / 4 ≤ gScaled π σ T Δ ∧
      (B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        supRegretScaled π σ T B * |gScaled π σ T Δ - gScaled π σ T Δ'| := by
  classical
  let g : ℝ → ℝ := gScaled π σ T; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hbdd_reg : BddAbove ((fun x : ℝ ↦ g x * x) '' Set.Icc 0 B) :=
    bddAbove_expectedPulls_twoArmGaussianScaled_mul π σ T hB.le fun _ hx ↦ hx.2
  let P : ℕ → Prop := fun m ↦ g (gapSeqScaled π σ T m) < (T : ℝ) / 4 ∨ B ≤ gapSeqScaled π σ T m
  have hex : ∃ m : ℕ, P m := by
    refine ⟨T, Or.inr ?_⟩
    have hsqrt_ge_one : (1 : ℝ) ≤ √(T : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1
      ≤ T))
    calc B ≤ 1 * σ := by linarith
      _ ≤ √(T : ℝ) * σ := mul_le_mul_of_nonneg_right hsqrt_ge_one hσ.le
      _ = (T : ℝ) * σ / √(T : ℝ) := by rw [mul_div_right_comm, Real.div_sqrt]
      _ ≤ gapSeqScaled π σ T T := mul_div_sqrt_le_gapSeqScaled hπ hσ.le hT2 T
  let τ : ℕ := Nat.find hex; have hτ_spec : P τ := Nat.find_spec hex
  have h0_not : ¬ P 0 := by
    dsimp [P]; push Not
    rw [show g (gapSeqScaled π σ T 0) = (T : ℝ) / 2 from expectedPulls_twoArmGaussianScaled_zero hπ
      σ T]
    exact ⟨by linarith, hB⟩
  have hτ_pos : 1 ≤ τ := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero fun h0 ↦ h0_not (h0 ▸ hτ_spec))
  have hbefore : ∀ m < τ, (T : ℝ) / 4 ≤ g (gapSeqScaled π σ T m) ∧ gapSeqScaled π σ T m < B := by
    intro m hm; have hnot := Nat.find_min hex hm; dsimp [P] at hnot; push Not at hnot; exact hnot
  have hτ_lt_B : gapSeqScaled π σ T τ < B := by
    by_contra! hge_B
    let m₀ := τ - 1; have hm₀_lt : m₀ < τ := Nat.sub_lt hτ_pos zero_lt_one
    have hm₀_succ : m₀ + 1 = τ := Nat.sub_add_cancel hτ_pos
    let Δ₀ := gapSeqScaled π σ T m₀; have hg_ge := (hbefore m₀ hm₀_lt).1
    have hΔ₀_mem : Δ₀ ∈ Set.Icc (0 : ℝ) B := ⟨gapSeqScaled_nonneg π hσ.le T m₀, (hbefore m₀
      hm₀_lt).2.le⟩
    have hstep_le : σ / √(g Δ₀) ≤ B / 2 := by
      have hsq : (2 * σ / B) ^ 2 ≤ g Δ₀ := by
        calc (2 * σ / B) ^ 2 = (4 * σ / B) ^ 2 / 4 := by ring
          _ ≤ (T : ℝ) / 4 := div_le_div_of_nonneg_right hT_scale (by norm_num)
          _ ≤ g Δ₀ := hg_ge
      have hle := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by positivity : 0 ≤ 2 * σ / B)] at hle
      have hsqrt_pos : 0 < √(g Δ₀) := Real.sqrt_pos.mpr (by linarith); rw [div_le_iff₀ hsqrt_pos]
      have hmul := mul_le_mul_of_nonneg_left hle (half_pos hB).le
      have hsimp : (B / 2) * (2 * σ / B) = σ := by field_simp [hB.ne']
      linarith
    have hsucc : gapSeqScaled π σ T τ = Δ₀ + σ / √(g Δ₀) := by rw [← hm₀_succ]; rfl
    have hΔ₀_ge : B / 2 ≤ Δ₀ := by linarith
    have hprod_ge : (B / 8) * (T : ℝ) ≤ g Δ₀ * Δ₀ :=
      (by ring : (B / 8) * (T : ℝ) = ((T : ℝ) / 4) * (B / 2)).le.trans
        (mul_le_mul hg_ge hΔ₀_ge (by positivity) (by linarith))
    exact hreg.not_ge (hprod_ge.trans (le_csSup hbdd_reg ⟨Δ₀, hΔ₀_mem, rfl⟩))
  have hmem_le_τ : ∀ m ≤ τ, gapSeqScaled π σ T m ∈ Set.Icc (0 : ℝ) B := fun m hm ↦
    ⟨gapSeqScaled_nonneg π hσ.le T m, ((gapSeqScaled_mono π hσ.le T hm).trans_lt hτ_lt_B).le⟩
  rcases le_or_gt (g (gapSeqScaled π σ T τ)) ((T : ℝ) / 20) with hcase1 | hcase2
  · let m₀ := τ - 1; have hm₀_lt : m₀ < τ := Nat.sub_lt hτ_pos zero_lt_one
    have hm₀_succ : m₀ + 1 = τ := Nat.sub_add_cancel hτ_pos
    refine ⟨gapSeqScaled π σ T m₀, hmem_le_τ m₀ hm₀_lt.le, ?_⟩; dsimp only
    rw [show gapSeqScaled π σ T m₀ + σ / √(gScaled π σ T (gapSeqScaled π σ T m₀)) = gapSeqScaled π
      σ T τ by rw [← hm₀_succ]; rfl]
    have hg_ge := (hbefore m₀ hm₀_lt).1; refine ⟨hmem_le_τ τ le_rfl, hg_ge, ?_⟩
    have hstep_ge : (T : ℝ) / 5 ≤ |g (gapSeqScaled π σ T m₀) - g (gapSeqScaled π σ T τ)| :=
      (by linarith : (T : ℝ) / 5 ≤ g (gapSeqScaled π σ T m₀) - g (gapSeqScaled π σ T τ)).trans
        (le_abs_self _)
    have hminimax : (B / 16) * √(T : ℝ) ≤ supRegretScaled π σ T B := (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hB.le (by positivity) four_mul_sqrt_two_le_sixteen)
      (Real.sqrt_nonneg _)).trans (sqrt_div_le_sSup_expectedPulls_twoArmGaussianScaled_mul hπ hσ hB
      hBσ (by omega))
    calc (B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) = ((B / 16) * √(T : ℝ)) * ((T : ℝ) / 5) := by
          rw [rpow_three_halves_eq_mul_sqrt hT_pos]; ring
      _ ≤ supRegretScaled π σ T B * |g (gapSeqScaled π σ T m₀) - g (gapSeqScaled π σ T τ)| :=
          mul_le_mul hminimax hstep_ge (by positivity)
            ((by positivity : 0 ≤ (B / 16) * √(T : ℝ)).trans hminimax)
  · have htele : (T : ℝ) / 4 ≤
        ∑ m ∈ Finset.range τ, (g (gapSeqScaled π σ T m) - g (gapSeqScaled π σ T (m + 1))) := by
      rw [sum_range_sub_gapSeqScaled, show g (gapSeqScaled π σ T 0) = (T : ℝ) / 2 from
        expectedPulls_twoArmGaussianScaled_zero hπ σ T]
      linarith [hτ_spec.resolve_right hτ_lt_B.not_ge]
    obtain ⟨m, hm_lt, hm_step⟩ := exists_lt_of_lt_sum_range hτ_pos htele
    refine ⟨gapSeqScaled π σ T m, hmem_le_τ m hm_lt.le, ?_⟩; dsimp only
    rw [show gapSeqScaled π σ T m + σ / √(gScaled π σ T (gapSeqScaled π σ T m)) = gapSeqScaled π σ
      T (m + 1) from rfl]
    refine ⟨hmem_le_τ (m + 1) hm_lt, (hbefore m hm_lt).1, ?_⟩
    have habs_ge : (T : ℝ) / (4 * (τ : ℝ)) ≤
        |g (gapSeqScaled π σ T m) - g (gapSeqScaled π σ T (m + 1))| :=
      ((by ring : (T : ℝ) / (4 * (τ : ℝ)) = ((T : ℝ) / 4) / (τ : ℝ)).le.trans hm_step).trans
        (le_abs_self _)
    have hΔτ_ge := mul_div_sqrt_le_gapSeqScaled hπ hσ.le hT2 τ
    have hτ_real_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hτ_pos)
    have hsup_ge : (B / 20) * (τ : ℝ) * √(T : ℝ) ≤ supRegretScaled π σ T B := by
      have h1 : (B / 20) * (τ : ℝ) * √(T : ℝ) ≤ g (gapSeqScaled π σ T τ) * gapSeqScaled π σ T τ :=
        by
        calc (B / 20) * (τ : ℝ) * √(T : ℝ) ≤ (σ / 20) * (τ : ℝ) * √(T : ℝ) := by gcongr
          _ = ((T : ℝ) / 20) * ((τ : ℝ) * σ / √(T : ℝ)) := by
              field_simp [hsqrtT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
          _ ≤ g (gapSeqScaled π σ T τ) * gapSeqScaled π σ T τ :=
              mul_le_mul hcase2.le hΔτ_ge (by positivity) (by linarith)
      exact h1.trans (le_csSup hbdd_reg ⟨gapSeqScaled π σ T τ, hmem_le_τ τ le_rfl, rfl⟩)
    calc (B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2)
        = ((B / 20) * (τ : ℝ) * √(T : ℝ)) * ((T : ℝ) / (4 * (τ : ℝ))) := by
          rw [rpow_three_halves_eq_mul_sqrt hT_pos]; field_simp [hτ_real_pos.ne']; ring
      _ ≤ supRegretScaled π σ T B *
            |g (gapSeqScaled π σ T m) - g (gapSeqScaled π σ T (m + 1))| :=
          mul_le_mul hsup_ge habs_ge (by positivity)
            ((by positivity : 0 ≤ (B / 20) * (τ : ℝ) * √(T : ℝ)).trans hsup_ge)
/-- Finite-time gap-sequence step witness on `[0, 1]` for `16 ≤ T`: if `\sup_{Δ ∈ [0, 1]} g_T(Δ) *
Δ < T / 8`, there exists `Δ ∈ [0, 1]` such that `Δ' = Δ + 1 / √(g_T(Δ)) ∈ [0, 1]`, `g_T(Δ) ≥ T /
4`, and `(1 / 80) * T ^ (3 / 2) ≤ (\sup_{x ∈ [0, 1]} g_T(x) * x) * |g_T(Δ) - g_T(Δ')|`. -/
theorem exists_gap_step_of_lt_div_eight {π : BanditAlgorithm 2} (hπ : IsRegularAlgorithm π)
    {T : ℕ} (hT : 16 ≤ T)
    (hreg : sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1) < (T : ℝ) / 8) :
    ∃ Δ ∈ Set.Icc (0 : ℝ) 1, let Δ' := Δ + 1 / √(inferiorPulls π T Δ); Δ' ∈ Set.Icc (0 : ℝ) 1 ∧
      (T : ℝ) / 4 ≤ inferiorPulls π T Δ ∧ ((1 : ℝ) / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        sSup ((fun x : ℝ ↦ inferiorPulls π T x * x) '' Set.Icc 0 1) *
          |inferiorPulls π T Δ - inferiorPulls π T Δ'| := by
  have hg_eq : ∀ x, expectedPulls π (twoArmGaussianScaled 1 x) T 1 = inferiorPulls π T x :=
    fun x ↦ by simp [inferiorPulls_def, twoArmGaussianScaled_one]
  have hreg' : supRegretScaled π 1 T 1 < ((1 : ℝ) / 8) * (T : ℝ) := by
    unfold supRegretScaled; simp_rw [hg_eq]; linarith
  have hT_scale : (4 * (1 : ℝ) / 1) ^ 2 ≤ (T : ℝ) :=
    (by norm_num : (4 * (1 : ℝ) / 1) ^ 2 ≤ 16).trans (by exact_mod_cast hT)
  obtain ⟨Δ, hΔ, hprops⟩ := exists_gap_step_scaled_of_lt_div_eight hπ zero_lt_one zero_lt_one
    le_rfl (by omega : 2 ≤ T) hT_scale hreg'
  refine ⟨Δ, hΔ, ?_⟩; dsimp only [supRegretScaled, gScaled] at hprops ⊢
  simp_rw [hg_eq] at hprops; exact hprops
private lemma supRegretIcc_nonneg (π : BanditAlgorithm 2) (T : ℕ) : 0 ≤ supRegretIcc π T :=
  Real.sSup_nonneg (by rintro _ ⟨_, h, rfl⟩; exact mul_nonneg (inferiorPulls_nonneg _ _ _) h.1)
/-- Finite-time dichotomy between worst-case two-armed Gaussian regret over `Δ ∈ [0, 1]` and the
product of regret with the local sensitivity of `g_T`. -/
theorem le_sSup_inferiorPulls_mul_or_le_mul_sSup_abs_sub {π : BanditAlgorithm 2}
    (hπ : IsRegularAlgorithm π) {T : ℕ} (hT : 16 ≤ T) :
    (T : ℝ) / 8 ≤ sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1) ∨
      ((1 : ℝ) / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1) * sSup ((fun Δ : ℝ ↦
            |inferiorPulls π T Δ - inferiorPulls π T (Δ + 1 / √(inferiorPulls π T Δ))|) ''
            Set.Icc 0 1) := by
  rcases le_or_gt ((T : ℝ) / 8) (supRegretIcc π T) with hge | hlt
  · exact Or.inl hge
  · right; obtain ⟨Δ, hΔ, _, _, hprod⟩ := exists_gap_step_of_lt_div_eight hπ hT hlt
    have hstep_le_sup := le_csSup (bddAbove_abs_inferiorPulls_sub π T (fun x ↦ x + 1 /
      √(inferiorPulls π T x)) (Set.Icc 0 1)) ⟨Δ, hΔ, rfl⟩
    exact hprod.trans (mul_le_mul_of_nonneg_left hstep_le_sup (supRegretIcc_nonneg π T))
private lemma sSup_inferiorPulls_mul_le_worstCaseRegret (π : BanditAlgorithm 2) {M σ : ℝ} (hM : 1 ≤
    M) (hσ : 1 ≤ σ) (T : ℕ) : supRegretIcc π T ≤ worstCaseRegret π M σ T := by
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨Δ, hΔ, rfl⟩; dsimp only; rw [mul_comm, ← pseudoRegret_twoArmGaussian_of_nonneg π T hΔ.1]
  exact le_worstCaseRegret π (isSubgaussianInstance_twoArmGaussian (zero_lt_one.trans_le hM) hσ
    hΔ.1 (hΔ.2.trans hM)) T
/-- Eventual lower bound for the two-armed Gaussian tension product over `SubgaussianClass M σ 2`
with `1 ≤ M` and `1 ≤ σ`. -/
theorem eventually_twoArm_tradeoff_ge {π : BanditAlgorithm 2} {M σ : ℝ}
    (hM : 1 ≤ M) (hσ : 1 ≤ σ) (hπ : IsRegularAlgorithm π) (hact : IsActiveLearning π M σ) :
    ∀ᶠ T : ℕ in atTop, (1 / 80 : ℝ) ≤
        (sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1) * sSup ((fun Δ : ℝ ↦
            |inferiorPulls π T Δ - inferiorPulls π T (Δ + 1 / √(inferiorPulls π T Δ))|) ''
            Set.Icc 0 1)) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
  have hev_lt : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T / (T : ℝ) < 1 / 8 := hact.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hev_lt, eventually_ge_atTop 16] with T hlt hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsup_le_wc := sSup_inferiorPulls_mul_le_worstCaseRegret π hM hσ T
  have hreg_lt : supRegretIcc π T < (T : ℝ) / 8 := by
    have := (div_lt_iff₀ hT_pos).mp hlt; exact hsup_le_wc.trans_lt (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
  exact (le_sSup_inferiorPulls_mul_or_le_mul_sSup_abs_sub hπ hT).resolve_left hreg_lt.not_ge
/-- **Fundamental tension lemma for `g_T`** (`ℝ≥0∞`-valued `liminf` form). -/
theorem liminf_twoArm_tradeoff_gt {π : BanditAlgorithm 2} {M σ : ℝ}
    (hM : 1 ≤ M) (hσ : 1 ≤ σ) (hπ : IsRegularAlgorithm π) (hact : IsActiveLearning π M σ) :
    ENNReal.ofReal (1 / 135 : ℝ) < liminf (fun T : ℕ ↦ ENNReal.ofReal
        ((sSup ((fun Δ : ℝ ↦ inferiorPulls π T Δ * Δ) '' Set.Icc 0 1) * sSup ((fun Δ : ℝ ↦
            |inferiorPulls π T Δ - inferiorPulls π T (Δ + 1 / √(inferiorPulls π T Δ))|) ''
            Set.Icc 0 1)) / (T : ℝ) ^ ((3 : ℝ) / 2))) atTop := by
  have hlt : ENNReal.ofReal (1 / 135 : ℝ) < ENNReal.ofReal (1 / 80 : ℝ) :=
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr (by norm_num)
  refine hlt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [eventually_twoArm_tradeoff_ge hM hσ hπ hact] with T hT
  exact ENNReal.ofReal_le_ofReal hT

/-! ### 3. Main Impossibility Theorem -/
/-- Nonnegativity of worst-case expected pseudo-regret `\mathcal{R}_T` when `2 ≤ K`, `0 < M, σ`. -/
theorem worstCaseRegret_nonneg {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ} (hK : 2 ≤ K) (hM : 0 < M)
    (hσ : 0 < σ) (T : ℕ) : 0 ≤ worstCaseRegret π M σ T := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty hK hM hσ
  exact (pseudoRegret_nonneg π ν T).trans (le_worstCaseRegret π hν T)
/-- Nonnegativity of worst-case allocation variability `\mathcal{S}_T` when `2 ≤ K`, `0 < M, σ`. -/
theorem worstCaseVariability_nonneg {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ} (hK : 2 ≤ K) (hM : 0
    < M) (hσ : 0 < σ) (T : ℕ) : 0 ≤ worstCaseVariability π M σ T := by
  obtain ⟨ν, hν⟩ := subgaussianClass_nonempty hK hM hσ
  exact (allocVariability_nonneg π ν T).trans (le_worstCaseVariability π hν T)
/-- Upper bound `\mathcal{S}_T ≤ T` on worst-case allocation variability. -/
theorem worstCaseVariability_le {K : ℕ} (π : BanditAlgorithm K) {M σ : ℝ} (hK : 2 ≤ K) (hM : 0 < M)
    (hσ : 0 < σ) (T : ℕ) : worstCaseVariability π M σ T ≤ T := by
  rw [worstCaseVariability_def]; refine csSup_le ((subgaussianClass_nonempty hK hM hσ).image _) ?_
  rintro _ ⟨ν, _, rfl⟩; exact allocVariability_le π ν T
private lemma worstCaseRegret_mono_sigma {K : ℕ} (π : BanditAlgorithm K) {M σ₁ σ₂ : ℝ}
    (hK : 2 ≤ K) (hM : 0 < M) (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ ≤ σ₂) (T : ℕ) :
    worstCaseRegret π M σ₁ T ≤ worstCaseRegret π M σ₂ T := by
  refine csSup_le ((subgaussianClass_nonempty hK hM hσ₁).image _) ?_
  rintro _ ⟨ν, hν, rfl⟩
  refine le_worstCaseRegret π ⟨hν.two_le_arms, hν.M_pos, hσ₁.trans_le hσ₁₂, hν.mean_mem_Icc,
    fun i ↦ ⟨(hν.hasSubgaussianMGF i).1, fun t ↦ ((hν.hasSubgaussianMGF i).2 t).trans ?_⟩⟩ T
  have hpow : σ₁ ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ hσ₁.le hσ₁₂ 2
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (sq_nonneg t)) zero_le_two)
/-- Lower bound on `\mathcal{S}_T` via the local step sensitivity of `g_T` for `2 ≤ M`, `1 ≤ σ`. -/
theorem mul_sSup_abs_inferiorPulls_sub_le_worstCaseVariability {π : BanditAlgorithm 2}
    {M σ : ℝ} (hM : 2 ≤ M) (hσ : 1 ≤ σ) (hπ : IsRegularAlgorithm π) {T : ℕ} (hT2 : 2 ≤ T) :
    (√((1 / 2 : ℝ) * Real.exp (-1 / 2)) / 4) * sSup ((fun Δ : ℝ ↦
          |inferiorPulls π T Δ - inferiorPulls π T (Δ + 1 / √(inferiorPulls π T Δ))|) ''
          Set.Icc 0 1) ≤
      worstCaseVariability π M σ T := by
  have hM_pos : 0 < M := by linarith
  have hc_pos : 0 < cLoc := by dsimp [cLoc]; positivity
  change cLoc * supStepIcc π T ≤ worstCaseVariability π M σ T; rw [← le_div_iff₀' hc_pos]
  refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
  rintro _ ⟨Δ, hΔ, rfl⟩; rw [le_div_iff₀' hc_pos]
  have hg1 : 1 ≤ inferiorPulls π T Δ := hπ.one_le_inferiorPulls hT2 Δ
  have hloc := max_twoArmVariability_ge_local_step π T Δ (zero_lt_one.trans_le hg1)
  have hstep_le_one : 1 / √(inferiorPulls π T Δ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.mpr
    hg1) (Real.sqrt_nonneg _)
  refine hloc.trans (max_le ?_ ?_)
  · exact le_worstCaseVariability π
      (isSubgaussianInstance_twoArmGaussian hM_pos hσ hΔ.1 (by linarith [hΔ.2])) T
  · exact le_worstCaseVariability π (isSubgaussianInstance_twoArmGaussian hM_pos hσ
        (add_nonneg hΔ.1 (by positivity)) (by linarith [hΔ.2, hstep_le_one])) T
/-- Explicit eventual lower bound on `(\mathcal{R}_T \cdot \mathcal{S}_T) / T ^ (3 / 2)` for `2 ≤ M`
and `1 ≤ σ`. -/
theorem eventually_worstCaseRegret_mul_worstCaseVariability_ge_explicit {π : BanditAlgorithm 2} {M
    σ : ℝ} (hM : 2 ≤ M) (hσ : 1 ≤ σ) (hπ : IsRegularAlgorithm π) (hact : IsActiveLearning π M σ) :
    ∀ᶠ T : ℕ in atTop, (1 / 320 : ℝ) * √((1 / 2 : ℝ) * Real.exp (-1 / 2)) ≤ (worstCaseRegret π M σ
    T * worstCaseVariability π M σ T) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
  have hM1 : 1 ≤ M := by linarith
  filter_upwards [eventually_twoArm_tradeoff_ge hM1 hσ hπ hact, eventually_ge_atTop 2] with T hT hT2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hT_pos _
  have hreg_le := sSup_inferiorPulls_mul_le_worstCaseRegret π hM1 hσ T
  have hvar_le : cLoc * supStepIcc π T ≤ worstCaseVariability π M σ T :=
    mul_sSup_abs_inferiorPulls_sub_le_worstCaseVariability hM hσ hπ hT2
  have hvar_nn : 0 ≤ cLoc * supStepIcc π T := mul_nonneg (by dsimp [cLoc]; positivity)
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _))
  have hT' : (1 / 80 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ supRegretIcc π T * supStepIcc π T :=
    (le_div_iff₀ hrpow_pos).mp hT
  rw [le_div_iff₀ hrpow_pos]
  calc (1 / 320 : ℝ) * √((1 / 2 : ℝ) * Real.exp (-1 / 2)) * (T : ℝ) ^ ((3 : ℝ) / 2)
      = cLoc * ((1 / 80 : ℝ) * (T : ℝ) ^ ((3 : ℝ) / 2)) := by dsimp [cLoc]; ring
    _ ≤ cLoc * (supRegretIcc π T * supStepIcc π T) :=
        mul_le_mul_of_nonneg_left hT' (by dsimp [cLoc]; positivity)
    _ = supRegretIcc π T * (cLoc * supStepIcc π T) := by ring
    _ ≤ worstCaseRegret π M σ T * worstCaseVariability π M σ T :=
        mul_le_mul hreg_le hvar_le hvar_nn ((supRegretIcc_nonneg π T).trans hreg_le)
/-- **Main impossibility theorem with explicit constant** (`2 ≤ M`, `1 ≤ σ`, `ℝ≥0∞`-valued `liminf`
form): `(1 / 540) * √((1 / 2) * exp (-1 / 2)) < \liminf_{T → ∞} (\mathcal{R}_T \cdot \mathcal{S}_T)
/ T ^ (3 / 2)`. -/
theorem liminf_worstCaseRegret_mul_worstCaseVariability_gt_explicit {π : BanditAlgorithm 2} {M σ :
    ℝ} (hM : 2 ≤ M) (hσ : 1 ≤ σ) (hπ : IsRegularAlgorithm π) (hact : IsActiveLearning π M σ) :
    ENNReal.ofReal ((1 / 540 : ℝ) * √((1 / 2 : ℝ) * Real.exp (-1 / 2))) < liminf (fun T : ℕ ↦
    ENNReal.ofReal ((worstCaseRegret π M σ T * worstCaseVariability π M σ T) / (T : ℝ) ^ ((3 : ℝ) /
    2))) atTop := by
  have hlt : ENNReal.ofReal ((1 / 540 : ℝ) * √((1 / 2 : ℝ) * Real.exp (-1 / 2))) < ENNReal.ofReal
    ((1 / 320 : ℝ) * √((1 / 2 : ℝ) * Real.exp (-1 / 2))) := by
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine hlt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [eventually_worstCaseRegret_mul_worstCaseVariability_ge_explicit
    hM hσ hπ hact] with T hT
  exact ENNReal.ofReal_le_ofReal hT
/-- **Finite-time regret–variability dichotomy** over `SubgaussianClass M σ 2`: for any `0 < M` and
`0 < σ`, there exist `c_lin > 0`, `C > 0`, and `T₀ : ℕ` depending only on `(M, σ)` such that every
regular `π : BanditAlgorithm 2` (active-learning or not) and `T ≥ T₀` satisfies either
`c_lin * T ≤ \mathcal{R}_T` or `C * T ^ (3 / 2) ≤ \mathcal{R}_T * \mathcal{S}_T`. -/
theorem worstCaseRegret_ge_or_worstCaseRegret_mul_worstCaseVariability_ge {M σ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) :
    ∃ c_lin > (0 : ℝ), ∃ C > (0 : ℝ), ∃ T₀ : ℕ,
      ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π → ∀ (T : ℕ), T₀ ≤ T →
        c_lin * (T : ℝ) ≤ worstCaseRegret π M σ T ∨
          C * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ worstCaseRegret π M σ T * worstCaseVariability π M σ T := by
  let B := min M σ; have hB : 0 < B := lt_min hM hσ
  have hBM : B ≤ M := min_le_left M σ; have hBσ : B ≤ σ := min_le_right M σ
  refine ⟨B / 8, by positivity, (B / 320) * √((1 / 2 : ℝ) * Real.exp (-1 / 2)), by positivity,
    max 2 ⌈(4 * σ / B) ^ 2⌉₊, fun π hπ T hT ↦ ?_⟩
  rcases le_or_gt ((B / 8) * (T : ℝ)) (worstCaseRegret π M σ T) with hge | hlt
  · exact Or.inl hge
  · right
    have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
    have hT_scale : (4 * σ / B) ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hT))
    let g : ℝ → ℝ := gScaled π σ T
    have hsup_le_wc := supRegretScaled_le_worstCaseRegret π hM hσ hB.le hBM T
    obtain ⟨Δ, hΔ, hΔ'_mem, _, hprod⟩ := exists_gap_step_scaled_of_lt_div_eight hπ hσ hB hBσ hT2
      hT_scale (hsup_le_wc.trans_lt hlt)
    let Δ' := Δ + σ / √(g Δ)
    have hgΔ_pos : 0 < g Δ :=
      zero_lt_one.trans_le (hπ.one_le_expectedPulls (twoArmGaussianScaled σ Δ) T 1 hT2)
    have hvar_ge : cLoc * |g Δ - g Δ'| ≤ worstCaseVariability π M σ T :=
      (max_allocVariability_twoArmGaussianScaled_ge_local_step π hσ T Δ hgΔ_pos).trans
        (max_le
          (le_worstCaseVariability π
            (isSubgaussianInstance_twoArmGaussianScaled hM hσ hΔ.1 (hΔ.2.trans hBM)) T)
          (le_worstCaseVariability π
            (isSubgaussianInstance_twoArmGaussianScaled hM hσ hΔ'_mem.1 (hΔ'_mem.2.trans hBM)) T))
    have hB_le : (B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤ worstCaseRegret π M σ T * |g Δ - g Δ'| :=
      hprod.trans (mul_le_mul_of_nonneg_right hsup_le_wc (abs_nonneg _))
    calc ((B / 320) * √((1 / 2 : ℝ) * Real.exp (-1 / 2))) * (T : ℝ) ^ ((3 : ℝ) / 2)
        = cLoc * ((B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2)) := by dsimp [cLoc]; ring
      _ ≤ cLoc * (worstCaseRegret π M σ T * |g Δ - g Δ'|) :=
          mul_le_mul_of_nonneg_left hB_le (by dsimp [cLoc]; positivity)
      _ = worstCaseRegret π M σ T * (cLoc * |g Δ - g Δ'|) := by ring
      _ ≤ worstCaseRegret π M σ T * worstCaseVariability π M σ T :=
          mul_le_mul_of_nonneg_left hvar_ge (worstCaseRegret_nonneg π le_rfl hM hσ T)
/-- **Main impossibility theorem** (eventual real form for general `0 < M` and `0 < σ`). -/
theorem exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) : ∃ C > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
    IsActiveLearning π M σ → ∀ᶠ T : ℕ in atTop, C ≤ (worstCaseRegret π M σ T * worstCaseVariability
    π M σ T) / (T : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨c_lin, hc_lin, C, hC, T₀, hdichot⟩ :=
    worstCaseRegret_ge_or_worstCaseRegret_mul_worstCaseVariability_ge hM hσ
  refine ⟨C, hC, fun π hπ hact ↦ ?_⟩
  filter_upwards [hact.eventually (gt_mem_nhds hc_lin), eventually_ge_atTop (max T₀ 1)] with T hlt
    hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr ((le_max_right T₀ 1).trans hT)
  have hreg_lt : worstCaseRegret π M σ T < c_lin * (T : ℝ) := (div_lt_iff₀ hT_pos).mp hlt
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
  exact (hdichot π hπ T ((le_max_left T₀ 1).trans hT)).resolve_left hreg_lt.not_ge
/-- **Main impossibility theorem** (`ℝ≥0∞`-valued `liminf` form for general `0 < M` and `0 < σ`). -/
theorem exists_const_liminf_worstCaseRegret_mul_worstCaseVariability_gt {M σ : ℝ} (hM : 0 < M) (hσ
    : 0 < σ) : ∃ C > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π → IsActiveLearning π
    M σ → ENNReal.ofReal C < liminf (fun T : ℕ ↦ ENNReal.ofReal ((worstCaseRegret π M σ T *
    worstCaseVariability π M σ T) / (T : ℝ) ^ ((3 : ℝ) / 2))) atTop := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge
    hM hσ
  refine ⟨C₀ / 2, half_pos hC₀_pos, fun π hπ hact ↦ ?_⟩
  have hlt : ENNReal.ofReal (C₀ / 2) < ENNReal.ofReal C₀ := (ENNReal.ofReal_lt_ofReal_iff
    hC₀_pos).mpr (half_lt_self hC₀_pos)
  refine hlt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [hC₀ π hπ hact] with T hT; exact ENNReal.ofReal_le_ofReal hT
/-- **Finite-time regret–variability dichotomy** over `BoundedArmSubgaussianClass M σ Kbar`
(`0 < M`, `0 < σ`, `2 ≤ Kbar`). -/
theorem policyWorstCaseRegret_ge_or_mul_policyWorstCaseVariability_ge {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ∃ c_lin > (0 : ℝ), ∃ C > (0 : ℝ), ∃ T₀ : ℕ,
      ∀ (pol : BanditPolicy), IsRegularPolicy pol → ∀ (T : ℕ), T₀ ≤ T →
        c_lin * (T : ℝ) ≤ policyWorstCaseRegret pol M σ Kbar T ∨
          C * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
            policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T := by
  obtain ⟨c_lin, hc_lin, C, hC, T₀, hdichot⟩ :=
    worstCaseRegret_ge_or_worstCaseRegret_mul_worstCaseVariability_ge hM hσ
  refine ⟨c_lin, hc_lin, C, hC, T₀, fun pol hpol T hT ↦ ?_⟩
  have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  have hR := worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl hK2 T
  have hS := worstCaseVariability_le_policyWorstCaseVariability pol hM hσ le_rfl hK2 T
  rcases hdichot (pol.alg 2) (hpol 2 le_rfl) T hT with hlin | hprod
  · exact Or.inl (hlin.trans hR)
  · exact Or.inr (hprod.trans (mul_le_mul hR hS (worstCaseVariability_nonneg (pol.alg 2) le_rfl hM
      hσ T) (policyWorstCaseRegret_nonneg pol hM hσ hKbar T)))
/-- **Main impossibility theorem over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`** (eventual real
form for `0 < M`, `0 < σ`, and `2 ≤ Kbar`). -/
theorem exists_const_eventually_policyWorstCaseRegret_mul_Variability_ge {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ∃ C > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      IsActiveLearningPolicy pol M σ Kbar → ∀ᶠ T : ℕ in atTop,
        C ≤ (policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T) /
          (T : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge
    hM hσ
  have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  refine ⟨C, hC_pos, fun pol hpol hact ↦ ?_⟩
  filter_upwards [hC (pol.alg 2) (hpol 2 le_rfl) (hact.at_arms hM hσ le_rfl hK2)] with T hT
  have hprod : worstCaseRegret (pol.alg 2) M σ T * worstCaseVariability (pol.alg 2) M σ T ≤
      policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T :=
    mul_le_mul (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl hK2 T)
      (worstCaseVariability_le_policyWorstCaseVariability pol hM hσ le_rfl hK2 T)
      (worstCaseVariability_nonneg (pol.alg 2) le_rfl hM hσ T)
      (policyWorstCaseRegret_nonneg pol hM hσ hKbar T)
  exact hT.trans (div_le_div_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg T) _))

/-- **Main impossibility theorem over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`** (`ℝ≥0∞`-valued
`liminf` form). -/
theorem exists_const_liminf_policyWorstCaseRegret_mul_Variability_gt {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) :
    ∃ C > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      IsActiveLearningPolicy pol M σ Kbar →
        ENNReal.ofReal C < liminf (fun T : ℕ ↦ ENNReal.ofReal
          ((policyWorstCaseRegret pol M σ Kbar T * policyWorstCaseVariability pol M σ Kbar T) /
            (T : ℝ) ^ ((3 : ℝ) / 2))) atTop := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_const_eventually_policyWorstCaseRegret_mul_Variability_ge hM hσ hKbar
  refine ⟨C₀ / 2, half_pos hC₀_pos, fun pol hpol hact ↦ ?_⟩
  have hlt : ENNReal.ofReal (C₀ / 2) < ENNReal.ofReal C₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hC₀_pos).mpr (half_lt_self hC₀_pos)
  refine hlt.trans_le (le_liminf_of_le (h := ?_))
  filter_upwards [hC₀ pol hpol hact] with T hT
  exact ENNReal.ofReal_le_ofReal hT

/-! ### 4. Regret-Scaling Regimes and Vanishing-Gap Hard Instances -/
/-- Any algorithm with near-minimax worst-case regret `\mathcal{R}_T ≤ C_R * √T * (\log T) ^ k`
eventually is an active-learning algorithm (`\lim_{T → ∞} \mathcal{R}_T / T = 0`). -/
theorem isActiveLearning_of_worstCaseRegret_le_sqrt_mul_log_rpow {K : ℕ} {π : BanditAlgorithm K} {M
    σ C_R k : ℝ} (hK : 2 ≤ K) (hM : 0 < M) (hσ : 0 < σ) (hreg : ∀ᶠ T : ℕ in atTop, worstCaseRegret
    π M σ T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) : IsActiveLearning π M σ := by
  rw [isActiveLearning_def]
  have hlo : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop k (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hupper : Tendsto (fun T : ℕ ↦ C_R * ((Real.log (T : ℝ)) ^ k / (T : ℝ) ^ (1 / 2 : ℝ))) atTop
    (𝓝 0) := by
    simpa [mul_zero] using (hlo.comp tendsto_natCast_atTop_atTop).const_mul C_R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T _
    exact div_nonneg (worstCaseRegret_nonneg π hK hM hσ T) (Nat.cast_nonneg T)
  · filter_upwards [hreg, eventually_ge_atTop 1] with T hle hT1
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
    have hsqrt_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    calc worstCaseRegret π M σ T / (T : ℝ) ≤ (C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) / (T : ℝ) :=
          div_le_div_of_nonneg_right hle hT_pos.le
      _ = C_R * ((Real.log (T : ℝ)) ^ k / (T : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← Real.sqrt_eq_rpow]; field_simp [hsqrt_ne]; rw [Real.sq_sqrt hT_pos.le]; ring
/-- **Near-minimax regret–variability trade-off** (`\mathcal{R}_T = \tilde{O}(\sqrt{T}) ⇒
\mathcal{S}_T = \tilde{\Theta}(T)`). -/
theorem exists_worstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow {π : BanditAlgorithm 2}
    {M σ C_R k : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hCR : 0 < C_R) (hπ : IsRegularAlgorithm π) (hreg :
    ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) : ∃ c₁ >
    (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ T : ℕ in atTop, c₁ * (T : ℝ) / (Real.log (T : ℝ)) ^ k ≤
    worstCaseVariability π M σ T ∧ worstCaseVariability π M σ T ≤ c₂ * (T : ℝ) := by
  have hact := isActiveLearning_of_worstCaseRegret_le_sqrt_mul_log_rpow le_rfl hM hσ hreg
  obtain ⟨C, hC_pos, hC_ev⟩ := exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge
    hM hσ
  refine ⟨C / C_R, div_pos hC_pos hCR, 1, zero_lt_one, ?_⟩
  filter_upwards [hC_ev π hπ hact, hreg, eventually_ge_atTop 3] with T hprod hregT hT3
  refine ⟨?_, by simpa using worstCaseVariability_le π le_rfl hM hσ T⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_gt_one : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  have hlogk_pos : 0 < (Real.log (T : ℝ)) ^ k := Real.rpow_pos_of_pos (Real.log_pos hT_gt_one) k
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hrpow_pos : 0 < (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hT_pos _
  have hprod' : C * ((T : ℝ) * √(T : ℝ)) ≤ (C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) *
    worstCaseVariability π M σ T := by
    calc C * ((T : ℝ) * √(T : ℝ))
        = C * (T : ℝ) ^ ((3 : ℝ) / 2) := by rw [rpow_three_halves_eq_mul_sqrt hT_pos]
      _ ≤ worstCaseRegret π M σ T * worstCaseVariability π M σ T := (le_div_iff₀ hrpow_pos).mp hprod
      _ ≤ (C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) * worstCaseVariability π M σ T :=
          mul_le_mul_of_nonneg_right hregT (worstCaseVariability_nonneg π le_rfl hM hσ T)
  rw [div_le_iff₀ hlogk_pos]
  have hcancel : (C / C_R * (T : ℝ)) * (C_R * √(T : ℝ)) ≤ (worstCaseVariability π M σ T * (Real.log
    (T : ℝ)) ^ k) * (C_R * √(T : ℝ)) := by
    calc (C / C_R * (T : ℝ)) * (C_R * √(T : ℝ)) = (C / C_R * C_R) * ((T : ℝ) * √(T : ℝ)) := by ring
      _ = C * ((T : ℝ) * √(T : ℝ)) := by rw [div_mul_cancel₀ C hCR.ne']
      _ ≤ (C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) * worstCaseVariability π M σ T := hprod'
      _ = (worstCaseVariability π M σ T * (Real.log (T : ℝ)) ^ k) * (C_R * √(T : ℝ)) := by ring
  exact le_of_mul_le_mul_right hcancel (mul_pos hCR hsqrt_pos)
/-- **Minimax regret–variability trade-off** (`\mathcal{R}_T = O(\sqrt{T}) ⇒ \mathcal{S}_T =
\Theta(T)`). -/
theorem exists_worstCaseVariability_bounds_of_regret_le_sqrt {π : BanditAlgorithm 2} {M σ C_R : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hCR : 0 < C_R) (hπ : IsRegularAlgorithm π) (hreg : ∀ᶠ T : ℕ in
    atTop, worstCaseRegret π M σ T ≤ C_R * √(T : ℝ)) : ∃ c₁ > (0 : ℝ), ∀ᶠ T : ℕ in atTop, c₁ * (T :
    ℝ) ≤ worstCaseVariability π M σ T ∧ worstCaseVariability π M σ T ≤ (T : ℝ) := by
  have hreg0 : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^
    (0 : ℝ) := by
    filter_upwards [hreg] with T hT; simpa using hT
  obtain ⟨c₁, hc₁, _, _, hev⟩ := exists_worstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow
    hM hσ hCR hπ hreg0
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [hev] with T hT
  exact ⟨by simpa using hT.1, worstCaseVariability_le π le_rfl hM hσ T⟩
/-- **Price of learning** (`\mathcal{S}_T = \omega(\sqrt{T})`): for any `0 < M, σ` and regular
active-learning algorithm `π : BanditAlgorithm 2`, `\lim_{T → ∞} \mathcal{S}_T / √T = +∞`. -/
theorem tendsto_worstCaseVariability_div_sqrt_atTop {π : BanditAlgorithm 2} {M σ : ℝ} (hM : 0 < M)
    (hσ : 0 < σ) (hπ : IsRegularAlgorithm π) (hact : IsActiveLearning π M σ) : Tendsto (fun T : ℕ ↦
    worstCaseVariability π M σ T / √(T : ℝ)) atTop atTop := by
  obtain ⟨C, hC_pos, hC_ev⟩ := exists_const_eventually_worstCaseRegret_mul_worstCaseVariability_ge
    hM hσ
  rw [Filter.tendsto_atTop]; intro b
  let b' := max b 1; have hb'_pos : 0 < b' := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hev_small : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T / (T : ℝ) < C / b' := hact.eventually
    (gt_mem_nhds (div_pos hC_pos hb'_pos))
  filter_upwards [hC_ev π hπ hact, hev_small, eventually_ge_atTop 1] with T hprod hsmall hT1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hprod_fact : C ≤ (worstCaseRegret π M σ T / (T : ℝ)) * (worstCaseVariability π M σ T / √(T :
    ℝ)) := by
    refine hprod.trans (le_of_eq ?_); rw [rpow_three_halves_eq_mul_sqrt hT_pos, div_mul_div_comm]
  have hvar_nn : 0 ≤ worstCaseVariability π M σ T / √(T : ℝ) := div_nonneg
    (worstCaseVariability_nonneg π le_rfl hM hσ T) hsqrt_pos.le
  have hmul_le : C ≤ (C / b') * (worstCaseVariability π M σ T / √(T : ℝ)) := hprod_fact.trans
    (mul_le_mul_of_nonneg_right hsmall.le hvar_nn)
  have hb'_le : b' ≤ worstCaseVariability π M σ T / √(T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmul_le hb'_pos.le
    rw [mul_right_comm, div_mul_cancel₀ C hb'_pos.ne'] at h1; exact le_of_mul_le_mul_left h1 hC_pos
  exact (le_max_left b 1).trans hb'_le
/-- Any policy family with near-minimax worst-case regret
`\mathcal{R}_T(\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})) ≤ C_R * √T * (\log T) ^ k` eventually is
an active-learning policy (`2 ≤ Kbar`). -/
theorem isActiveLearningPolicy_of_regret_le_sqrt_mul_log_rpow {pol : BanditPolicy}
    {M σ Kbar C_R k : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (hreg : ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret pol M σ Kbar T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) :
    IsActiveLearningPolicy pol M σ Kbar := by
  refine isActiveLearningPolicy_of_forall_arms hM hσ hKbar fun K _ hK ↦ ?_
  have hK2 : 2 ≤ K := (Finset.mem_Icc.mp hK).1
  have hKle : (K : ℝ) ≤ Kbar :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hK).2).trans (Nat.floor_le (by linarith))
  refine isActiveLearning_of_worstCaseRegret_le_sqrt_mul_log_rpow (C_R := C_R) (k := k) hK2 hM hσ ?_
  filter_upwards [hreg] with T hT
  exact (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ hK2 hKle T).trans hT

/-- **Near-minimax regret–variability trade-off over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`**
(`\mathcal{R}_T = \tilde{O}(\sqrt{T}) ⇒ \mathcal{S}_T = \tilde{\Theta}(T)`). -/
theorem exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow
    {pol : BanditPolicy} {M σ Kbar C_R k : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar)
    (hCR : 0 < C_R) (hpol : IsRegularPolicy pol)
    (hreg : ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret pol M σ Kbar T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      c₁ * (T : ℝ) / (Real.log (T : ℝ)) ^ k ≤ policyWorstCaseVariability pol M σ Kbar T ∧
        policyWorstCaseVariability pol M σ Kbar T ≤ c₂ * (T : ℝ) := by
  have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  have hreg2 : ∀ᶠ T : ℕ in atTop,
      worstCaseRegret (pol.alg 2) M σ T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ k := by
    filter_upwards [hreg] with T hT
    exact (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl hK2 T).trans hT
  obtain ⟨c₁, hc₁, _, _, hev⟩ :=
    exists_worstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow hM hσ hCR (hpol 2 le_rfl)
      hreg2
  refine ⟨c₁, hc₁, 1, zero_lt_one, ?_⟩
  filter_upwards [hev] with T hT
  exact ⟨hT.1.trans (worstCaseVariability_le_policyWorstCaseVariability pol hM hσ le_rfl hK2 T),
    by simpa using policyWorstCaseVariability_le pol hM hσ hKbar T⟩

/-- **Minimax regret–variability trade-off over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`**
(`\mathcal{R}_T = O(\sqrt{T}) ⇒ \mathcal{S}_T = \Theta(T)`). -/
theorem exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt {pol : BanditPolicy}
    {M σ Kbar C_R : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hCR : 0 < C_R)
    (hpol : IsRegularPolicy pol)
    (hreg : ∀ᶠ T : ℕ in atTop, policyWorstCaseRegret pol M σ Kbar T ≤ C_R * √(T : ℝ)) :
    ∃ c₁ > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      c₁ * (T : ℝ) ≤ policyWorstCaseVariability pol M σ Kbar T ∧
        policyWorstCaseVariability pol M σ Kbar T ≤ (T : ℝ) := by
  have hreg0 : ∀ᶠ T : ℕ in atTop,
      policyWorstCaseRegret pol M σ Kbar T ≤ C_R * √(T : ℝ) * (Real.log (T : ℝ)) ^ (0 : ℝ) := by
    filter_upwards [hreg] with T hT; simpa using hT
  obtain ⟨c₁, hc₁, _, _, hev⟩ :=
    exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow hM hσ hKbar hCR hpol
      hreg0
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [hev] with T hT
  exact ⟨by simpa using hT.1, policyWorstCaseVariability_le pol hM hσ hKbar T⟩

/-- **Price of learning over `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`**
(`\mathcal{S}_T = \omega(\sqrt{T})`): for any `0 < M, σ`, `2 ≤ Kbar`,
and regular active-learning policy `pol`, `\lim_{T → ∞} \mathcal{S}_T / √T = +∞`. -/
theorem tendsto_policyWorstCaseVariability_div_sqrt_atTop {pol : BanditPolicy} {M σ Kbar : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hpol : IsRegularPolicy pol)
    (hact : IsActiveLearningPolicy pol M σ Kbar) :
    Tendsto (fun T : ℕ ↦ policyWorstCaseVariability pol M σ Kbar T / √(T : ℝ)) atTop atTop := by
  have hK2 : ((2 : ℕ) : ℝ) ≤ Kbar := by exact_mod_cast hKbar
  refine tendsto_atTop_mono (fun T ↦ div_le_div_of_nonneg_right
    (worstCaseVariability_le_policyWorstCaseVariability pol hM hσ le_rfl hK2 T)
    (Real.sqrt_nonneg _)) ?_
  exact tendsto_worstCaseVariability_div_sqrt_atTop hM hσ (hpol 2 le_rfl)
    (hact.at_arms hM hσ le_rfl hK2)

/-- **Hard-instance localization on `σ`-scaled two-armed Gaussian instances** (`0 < M`, `0 <
σ`): if `\mathcal{R}_T ≤ C_R * T ^ (1 / 2 + α)` with `α ∈ [0, 1 / 2)`,
then `c' * T ^ (1 - α) ≤ \sup_{Δ ∈ [0, c * T ^ (α - 1 / 2)]} S_T(twoArmGaussianScaled σ Δ)`. -/
theorem exists_sSup_allocVariability_twoArmGaussianScaled_ge_of_regret_le_rpow
    {π : BanditAlgorithm 2} {M σ C_R α : ℝ} (hM : 0 < M) (hσ : 0 < σ)
    (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hπ : IsRegularAlgorithm π)
    (hreg : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      c' * (T : ℝ) ^ (1 - α) ≤
        sSup ((fun Δ : ℝ ↦ allocVariability π (twoArmGaussianScaled σ Δ) T) ''
          Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := by
  let B := min σ M; have hB : 0 < B := lt_min hσ hM
  have hBσ : B ≤ σ := min_le_left σ M; have hBM : B ≤ M := min_le_right σ M
  let CR := max C_R 1; have hCR_pos : 0 < CR := zero_lt_one.trans_le (le_max_right C_R 1)
  let c := 4 * CR + 2 * σ; let c' := cLoc * (B / (80 * CR))
  refine ⟨c, by positivity, c', by dsimp [c', cLoc]; positivity, ?_⟩
  have hpow_to_zero : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (α - (1 / 2 : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith [hα.2] : 0 < (1 / 2 : ℝ) - α)).comp
      tendsto_natCast_atTop_atTop).congr fun T ↦ by dsimp; congr 1; ring
  have hev_small : ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ (α - (1 / 2 : ℝ)) < B / (8 * CR) :=
    hpow_to_zero.eventually (gt_mem_nhds (by positivity))
  have hev_scale : ∀ᶠ T : ℕ in atTop, (4 * σ / B) ^ 2 ≤ (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hreg, hev_small, hev_scale, eventually_ge_atTop 2] with T hregT hsmall hT_scale
    hT2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge_one : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  have hregT_CR : worstCaseRegret π M σ T ≤ CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α) :=
    hregT.trans (mul_le_mul_of_nonneg_right (le_max_left C_R 1) (Real.rpow_nonneg hT_pos.le _))
  have hsup_le_wc : supRegretScaled π σ T B ≤ worstCaseRegret π M σ T :=
    supRegretScaled_le_worstCaseRegret π hM hσ hB.le hBM T
  have hrpow_sub : (T : ℝ) ^ ((1 / 2 : ℝ) + α) = (T : ℝ) * (T : ℝ) ^ (α - (1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' hT_pos.le (by linarith [hα.1])]; congr 1; ring
  have hreg_lt : supRegretScaled π σ T B < (B / 8) * (T : ℝ) := by
    calc supRegretScaled π σ T B ≤ CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := hsup_le_wc.trans hregT_CR
      _ = (T : ℝ) * (CR * (T : ℝ) ^ (α - (1 / 2 : ℝ))) := by rw [hrpow_sub]; ring
      _ < (T : ℝ) * (CR * (B / (8 * CR))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsmall hCR_pos) hT_pos
      _ = (B / 8) * (T : ℝ) := by field_simp [hCR_pos.ne']
  obtain ⟨Δ, hΔ, _, hg_ge, hprod⟩ :=
    exists_gap_step_scaled_of_lt_div_eight hπ hσ hB hBσ hT2 hT_scale hreg_lt
  let Δ' := Δ + σ / √(gScaled π σ T Δ)
  have hΔ_le : Δ ≤ 4 * CR * (T : ℝ) ^ (α - (1 / 2 : ℝ)) := by
    have hmul : ((T : ℝ) / 4) * Δ ≤ CR * ((T : ℝ) * (T : ℝ) ^ (α - (1 / 2 : ℝ))) :=
      (mul_le_mul_of_nonneg_right hg_ge hΔ.1).trans
        ((le_csSup (bddAbove_expectedPulls_twoArmGaussianScaled_mul π σ T (S := Set.Icc 0 B) hB.le
          fun _ hx ↦ hx.2) ⟨Δ, hΔ, rfl⟩).trans
          ((hsup_le_wc.trans hregT_CR).trans (by rw [hrpow_sub])))
    exact le_of_mul_le_mul_right (by linarith : Δ * (T : ℝ) ≤
      (4 * CR * (T : ℝ) ^ (α - (1 / 2 : ℝ))) * (T : ℝ)) hT_pos
  have hstep_le : σ / √(gScaled π σ T Δ) ≤ 2 * σ * (T : ℝ) ^ (α - (1 / 2 : ℝ)) := by
    have h4 : √((T : ℝ) / 4) = √(T : ℝ) / 2 := by
      rw [Real.sqrt_div hT_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_ge : √(T : ℝ) / 2 ≤ √(gScaled π σ T Δ) := h4 ▸ Real.sqrt_le_sqrt hg_ge
    calc σ / √(gScaled π σ T Δ) ≤ σ / (√(T : ℝ) / 2) :=
          div_le_div_of_nonneg_left hσ.le (half_pos (Real.sqrt_pos.mpr hT_pos)) hsqrt_ge
      _ = 2 * σ * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]; ring
      _ ≤ 2 * σ * (T : ℝ) ^ (α - (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hT_ge_one (by linarith [hα.1])) (by positivity)
  have hΔ'_mem : Δ' ∈ Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ))) :=
    ⟨add_nonneg hΔ.1 (by positivity), by dsimp [Δ', c]; linarith⟩
  have hΔ_mem : Δ ∈ Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ))) :=
    ⟨hΔ.1, (le_add_of_nonneg_right (by positivity : 0 ≤ σ / √(gScaled π σ T Δ))).trans hΔ'_mem.2⟩
  have hg_diff_ge : (B / (80 * CR)) * (T : ℝ) ^ (1 - α) ≤
      |gScaled π σ T Δ - gScaled π σ T Δ'| := by
    have hrpow_split : (T : ℝ) ^ ((3 : ℝ) / 2) =
        (T : ℝ) ^ ((1 / 2 : ℝ) + α) * (T : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hmul : ((B / (80 * CR)) * (T : ℝ) ^ (1 - α)) * (CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) ≤
        |gScaled π σ T Δ - gScaled π σ T Δ'| * (CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) := by
      calc ((B / (80 * CR)) * (T : ℝ) ^ (1 - α)) * (CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α))
          = (B / 80) * (T : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [hrpow_split]; field_simp [hCR_pos.ne']
        _ ≤ supRegretScaled π σ T B * |gScaled π σ T Δ - gScaled π σ T Δ'| := hprod
        _ ≤ |gScaled π σ T Δ - gScaled π σ T Δ'| * (CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) :=
            mul_comm (CR * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) _ ▸
              mul_le_mul_of_nonneg_right (hsup_le_wc.trans hregT_CR) (abs_nonneg _)
    exact le_of_mul_le_mul_right hmul (mul_pos hCR_pos (Real.rpow_pos_of_pos hT_pos _))
  have hloc := max_allocVariability_twoArmGaussianScaled_ge_local_step π hσ T Δ
    (lt_of_lt_of_le (by positivity) hg_ge)
  have hbdd_var : BddAbove ((fun x : ℝ ↦ allocVariability π (twoArmGaussianScaled σ x) T) ''
      Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) :=
    ⟨(T : ℝ), by rintro _ ⟨_, _, rfl⟩; exact allocVariability_le _ _ _⟩
  have hmax_le : max (allocVariability π (twoArmGaussianScaled σ Δ) T)
      (allocVariability π (twoArmGaussianScaled σ Δ') T) ≤
      sSup ((fun x : ℝ ↦ allocVariability π (twoArmGaussianScaled σ x) T) ''
        Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) :=
    max_le (le_csSup hbdd_var ⟨Δ, hΔ_mem, rfl⟩) (le_csSup hbdd_var ⟨Δ', hΔ'_mem, rfl⟩)
  calc c' * (T : ℝ) ^ (1 - α) = cLoc * ((B / (80 * CR)) * (T : ℝ) ^ (1 - α)) := by
        dsimp [c']; ring
    _ ≤ cLoc * |gScaled π σ T Δ - gScaled π σ T Δ'| :=
        mul_le_mul_of_nonneg_left hg_diff_ge (by dsimp [cLoc]; positivity)
    _ ≤ sSup ((fun x : ℝ ↦ allocVariability π (twoArmGaussianScaled σ x) T) ''
          Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := hloc.trans hmax_le

/-- **Hard-instance localization** (`1 ≤ σ`): if
`\mathcal{R}_T ≤ C_R * T ^ (1 / 2 + α)` with `α ∈ [0, 1 / 2)`, then
`c' * T ^ (1 - α) ≤ \sup_{Δ ∈ [0, c * T ^ (α - 1 / 2)]} S_T(Δ)`. -/
theorem exists_sSup_twoArmVariability_ge_of_regret_le_rpow {π : BanditAlgorithm 2} {M σ C_R α : ℝ}
    (hM : 0 < M) (hσ : 1 ≤ σ) (hα : α ∈ Set.Ico (0 : ℝ) (1 / 2)) (hπ : IsRegularAlgorithm π)
    (hreg : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + α)) :
    ∃ c > (0 : ℝ), ∃ c' > (0 : ℝ), ∀ᶠ T : ℕ in atTop,
      c' * (T : ℝ) ^ (1 - α) ≤
        sSup ((fun Δ : ℝ ↦ twoArmVariability π T Δ) ''
          Set.Icc 0 (c * (T : ℝ) ^ (α - (1 / 2 : ℝ)))) := by
  have hreg1 : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M 1 T ≤ C_R * (T : ℝ) ^ ((1 / 2 : ℝ) + α) := by
    filter_upwards [hreg] with T hT
    exact (worstCaseRegret_mono_sigma π le_rfl hM zero_lt_one hσ T).trans hT
  obtain ⟨c, hc, c', hc', hev⟩ :=
    exists_sSup_allocVariability_twoArmGaussianScaled_ge_of_regret_le_rpow hM zero_lt_one hα hπ
      hreg1
  refine ⟨c, hc, c', hc', ?_⟩
  filter_upwards [hev] with T hT
  simpa [twoArmVariability_def, twoArmGaussianScaled_one] using hT

/-! ### 5. Reward-Table Change of Measure and Uniform Minimax Interval Lower Bound -/
private noncomputable abbrev piVol (T : ℕ) : Measure (Fin T → ℝ) :=
  Measure.pi fun _ : Fin T ↦ (volume : Measure ℝ)
/-- The `T`-horizon two-armed Gaussian reward-table probability measure. -/
noncomputable def twoArmGaussianTableMeasure (T : ℕ) (Δ : ℝ) :
    Measure ((Fin T → ℝ) × (Fin T → ℝ)) :=
  (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin T ↦ gaussianReal (-Δ) 1)
theorem twoArmGaussianTableMeasure_def (T : ℕ) (Δ : ℝ) : twoArmGaussianTableMeasure T Δ =
    (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin T ↦ gaussianReal (-Δ) 1) := rfl
instance instIsProbabilityMeasureTwoArmGaussianTableMeasure (T : ℕ) (Δ : ℝ) :
    IsProbabilityMeasure (twoArmGaussianTableMeasure T Δ) := by
  unfold twoArmGaussianTableMeasure; infer_instance
/-- Joint probability density function `f_Δ(\mathbf{X})` of the two-armed Gaussian reward table. -/
noncomputable def twoArmGaussianTablePDF (T : ℕ) (Δ : ℝ) (X : (Fin T → ℝ) × (Fin T → ℝ)) : ℝ :=
  ∏ j : Fin T, (gaussianPDFReal 0 1 (X.1 j) * gaussianPDFReal (-Δ) 1 (X.2 j))
theorem twoArmGaussianTablePDF_def (T : ℕ) (Δ : ℝ) (X : (Fin T → ℝ) × (Fin T → ℝ)) :
    twoArmGaussianTablePDF T Δ X =
      ∏ j : Fin T, (gaussianPDFReal 0 1 (X.1 j) * gaussianPDFReal (-Δ) 1 (X.2 j)) := rfl
/-- Strict positivity of `twoArmGaussianTablePDF T Δ X`. -/
theorem twoArmGaussianTablePDF_pos (T : ℕ) (Δ : ℝ) (X : (Fin T → ℝ) × (Fin T → ℝ)) :
    0 < twoArmGaussianTablePDF T Δ X :=
  Finset.prod_pos fun j _ ↦ mul_pos (gaussianPDFReal_pos 0 1 (X.1 j) one_ne_zero)
    (gaussianPDFReal_pos (-Δ) 1 (X.2 j) one_ne_zero)
@[fun_prop] theorem measurable_twoArmGaussianTablePDF (T : ℕ) (Δ : ℝ) :
    Measurable (twoArmGaussianTablePDF T Δ) :=
  Finset.measurable_prod Finset.univ fun j _ ↦
    ((measurable_gaussianPDFReal 0 1).comp ((measurable_pi_apply j).comp measurable_fst)).mul
      ((measurable_gaussianPDFReal (-Δ) 1).comp ((measurable_pi_apply j).comp measurable_snd))
/-- Explicit likelihood-ratio formula `f_Δ(\mathbf{X}) / f_0(\mathbf{X}) =
\exp(-(Δ ^ 2 / 2) * T - Δ * ∑_j X^2_j)`. -/
theorem twoArmGaussianTablePDF_div_zero (T : ℕ) (Δ : ℝ) (X : (Fin T → ℝ) × (Fin T → ℝ)) :
    twoArmGaussianTablePDF T Δ X / twoArmGaussianTablePDF T 0 X = Real.exp (-(Δ ^ 2 / 2) * (T : ℝ)
    - Δ * ∑ j : Fin T, X.2 j) := by
  rw [twoArmGaussianTablePDF_def, twoArmGaussianTablePDF_def, ← Finset.prod_div_distrib]
  have hterm : ∀ j : Fin T, (gaussianPDFReal 0 1 (X.1 j) * gaussianPDFReal (-Δ) 1 (X.2 j)) /
    (gaussianPDFReal 0 1 (X.1 j) * gaussianPDFReal (-0) 1 (X.2 j)) = Real.exp (-(Δ ^ 2 / 2) - Δ *
    X.2 j) := fun j ↦ by
    have h0_ne := (gaussianPDFReal_pos 0 1 (X.1 j) one_ne_zero).ne'
    rw [mul_div_mul_left _ _ h0_ne, neg_zero, gaussianPDFReal_def, gaussianPDFReal_def,
      mul_div_mul_left _ _ (by positivity : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ ≠ 0), ← Real.exp_sub]
    congr 1; simp only [NNReal.coe_one]; ring
  simp_rw [hterm, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; congr 1; ring
private lemma lintegral_pi_prod_univ {d : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin d → Measure
    E) [∀ i, SigmaFinite (μ i)] {g : Fin d → E → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) : ∫⁻ u : Fin d
    → E, (∏ i : Fin d, g i (u i)) ∂Measure.pi μ = ∏ i : Fin d, ∫⁻ x, g i x ∂μ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    have hfun : (fun p : E × (Fin d → E) ↦ ∏ i : Fin (d + 1), g i ((MeasurableEquiv.piFinSuccAbove
      (fun _ ↦ E) 0).symm p i)) = fun p : E × (Fin d → E) ↦ g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j)
      := by
      ext ⟨x, w⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hm2 : Measurable fun w : Fin d → E ↦ ∏ j : Fin d, g j.succ (w j) := Finset.measurable_prod
      _ fun j _ ↦ (hg j.succ).comp (measurable_pi_apply j)
    rw [hfun, lintegral_prod_mul (hg 0).aemeasurable hm2.aemeasurable]
    simp only [Fin.zero_succAbove]; rw [ih _ fun j ↦ hg j.succ, Fin.prod_univ_succ]
private lemma pi_withDensity_eq {d : ℕ} {E : Type*} [MeasurableSpace E] (μ : Fin d → Measure E) [∀
    i, SigmaFinite (μ i)] {f : Fin d → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ
    i).withDensity (f i))] : Measure.pi (fun i : Fin d ↦ (μ i).withDensity (f i)) = (Measure.pi
    μ).withDensity (fun u : Fin d → E ↦ ∏ i : Fin d, f i (u i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi
    hs)]
  have hind : Set.indicator (Set.univ.pi s) (fun u : Fin d → E ↦ ∏ i, f i (u i)) = fun u : Fin d →
    E ↦ ∏ i, Set.indicator (s i) (f i) (u i) := by
    ext u; by_cases hu : u ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
    · obtain ⟨i, hi⟩ := not_forall.mp (by simpa using hu)
      rw [Set.indicator_of_notMem hu, Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi _)]
  rw [hind, lintegral_pi_prod_univ μ (fun i ↦ (hf i).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]
/-- `twoArmGaussianTableMeasure T Δ` as a density with respect to product Lebesgue measure. -/
theorem twoArmGaussianTableMeasure_eq_withDensity (T : ℕ) (Δ : ℝ) : twoArmGaussianTableMeasure T Δ
    = ((Measure.pi fun _ : Fin T ↦ (volume : Measure ℝ)).prod (Measure.pi fun _ : Fin T ↦ (volume :
    Measure ℝ))).withDensity (fun X ↦ ENNReal.ofReal (twoArmGaussianTablePDF T Δ X)) := by
  have hpi (m : ℝ) : Measure.pi (fun _ : Fin T ↦ gaussianReal m 1) = (piVol T).withDensity (fun u :
    Fin T → ℝ ↦ ∏ j : Fin T, gaussianPDF m 1 (u j)) := by
    have h1 : (fun _ : Fin T ↦ gaussianReal m 1) = fun _ : Fin T ↦ (volume : Measure ℝ).withDensity
      (gaussianPDF m 1) := funext fun _ ↦ gaussianReal_of_var_ne_zero m one_ne_zero
    have hsf : ∀ _ : Fin T, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF m 1)) := fun
      _ ↦ by rw [← gaussianReal_of_var_ne_zero m one_ne_zero]; infer_instance
    rw [h1]; exact @pi_withDensity_eq T ℝ _ (fun _ ↦ volume) _ _ (fun _ ↦ measurable_gaussianPDF m
      1) hsf
  have hm (m : ℝ) : Measurable (fun u : Fin T → ℝ ↦ ∏ j : Fin T, gaussianPDF m 1 (u j)) :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_gaussianPDF m 1).comp (measurable_pi_apply j)
  rw [twoArmGaussianTableMeasure_def, hpi 0, hpi (-Δ), prod_withDensity (μ := piVol T) (ν := piVol
    T) (hm 0) (hm (-Δ))]
  congr 1; ext X
  rw [twoArmGaussianTablePDF_def, Finset.prod_mul_distrib, ENNReal.ofReal_mul (Finset.prod_nonneg
    fun j _ ↦ gaussianPDFReal_nonneg 0 1 (X.1 j)), ENNReal.ofReal_prod_of_nonneg (fun j _ ↦
    gaussianPDFReal_nonneg 0 1 (X.1 j)), ENNReal.ofReal_prod_of_nonneg (fun j _ ↦
    gaussianPDFReal_nonneg (-Δ) 1 (X.2 j))]; rfl
/-- **Change-of-measure identity on Gaussian reward tables**: `𝔼_Δ[h(\mathbf{X})] =
𝔼_{Δ'}[h(\mathbf{X}) * (f_Δ(\mathbf{X}) / f_{Δ'}(\mathbf{X}))]`. -/
theorem integral_twoArmGaussianTableMeasure_change_of_measure (T : ℕ) (Δ Δ' : ℝ) (h : (Fin T → ℝ) ×
    (Fin T → ℝ) → ℝ) : ∫ X, h X ∂(twoArmGaussianTableMeasure T Δ) = ∫ X, h X *
    (twoArmGaussianTablePDF T Δ X / twoArmGaussianTablePDF T Δ' X) ∂(twoArmGaussianTableMeasure T
    Δ') := by
  rw [twoArmGaussianTableMeasure_eq_withDensity T Δ, twoArmGaussianTableMeasure_eq_withDensity T
    Δ', integral_withDensity_eq_integral_toReal_smul (measurable_twoArmGaussianTablePDF T
    Δ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (measurable_twoArmGaussianTablePDF T
    Δ').ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  have hpos := twoArmGaussianTablePDF_pos T Δ X; have hpos' := twoArmGaussianTablePDF_pos T Δ' X
  simp only [smul_eq_mul, ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal hpos'.le]
  field_simp [hpos'.ne']
private lemma exp_neg_div_le_measureReal_of_klDiv_le {Ω : Type*} [MeasurableSpace Ω] (P' P :
    Measure Ω) [IsProbabilityMeasure P'] [IsProbabilityMeasure P] {B : Set Ω} (hB : MeasurableSet
    B) {p₀ K : ℝ} (hp₀_pos : 0 < p₀) (hp₀ : p₀ ≤ P'.real B) (hK : 0 ≤ K) (hfin : klDiv P' P ≠ ∞)
    (hkl : (klDiv P' P).toReal ≤ K) : Real.exp (-(K + 2) / p₀) ≤ P.real B := by
  set p := P'.real B; set q := P.real B
  have hp_pos : 0 < p := hp₀_pos.trans_le hp₀; have hp_le_one : p ≤ 1 := measureReal_le_one
  have hq_nonneg : 0 ≤ q := measureReal_nonneg; have hq_le_one : q ≤ 1 := measureReal_le_one
  rcases hq_le_one.eq_or_lt with hq_eq_one | hq_lt_one
  · rw [hq_eq_one]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hp₀_pos.le)
  · have hbin := InformationTheory.binaryKL_measureReal_le_klDiv P' P hB
    have hq_pos : 0 < q := by
      refine lt_of_le_of_ne hq_nonneg fun hq0 ↦ hfin ?_
      have hq_zero : (⟨q, ⟨hq_nonneg, hq_le_one⟩⟩ : unitInterval) = 0 := Subtype.ext hq0.symm
      have hp_ne_zero : (⟨p, ⟨hp_pos.le, hp_le_one⟩⟩ : unitInterval) ≠ 0 := fun h0 ↦ hp_pos.ne'
        (congrArg Subtype.val h0)
      rw [hq_zero, InformationTheory.binaryKL_zero_right, ite_eq_right hp_ne_zero, top_le_iff]
        at hbin
      exact hbin
    rw [InformationTheory.binaryKL_of_pos_of_lt_one _ hq_pos hq_lt_one] at hbin
    have hbin_real : p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ K :=
      ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hbin).trans hkl
    have h1 : p - 1 - p * Real.log q ≤ p * Real.log (p / q) := by
      have hklp := klFun_nonneg hp_pos.le; rw [klFun_apply] at hklp
      rw [Real.log_div hp_pos.ne' hq_pos.ne', mul_sub]; linarith
    have h2 : q - p ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) := by
      have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
      have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le_one
      have hkl1 : 0 ≤ (1 - q) * klFun ((1 - p) / (1 - q)) := mul_nonneg h1q_pos.le (klFun_nonneg
        (div_nonneg h1p_nn h1q_pos.le))
      rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ (1 - p) h1q_pos.ne']
        at hkl1
      linarith
    have hlogq_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le_one
    have hmul_le : p₀ * (-Real.log q) ≤ K + 2 :=
      (mul_le_mul_of_nonneg_right hp₀ (neg_nonneg.mpr hlogq_nonpos)).trans (by linarith)
    have hlog_ge : -(K + 2) / p₀ ≤ Real.log q := by rw [div_le_iff₀ hp₀_pos]; linarith
    rw [← Real.exp_log hq_pos]; exact Real.exp_le_exp.mpr hlog_ge
private lemma mul_sqrt_measureReal_le_allocVariability_scaled (π : BanditAlgorithm 2) (σ : ℝ)
    (T : ℕ) (Δ : ℝ) {B : Set (History 2 T)} (hB : MeasurableSet B) {r : ℝ}
    (hr : ∀ h ∈ B, r ^ 2 ≤ ((pullCount 1 T h : ℝ) - gScaled π σ T Δ) ^ 2) :
    r * √((interactionMeasure π (twoArmGaussianScaled σ Δ) T).real B) ≤
      allocVariability π (twoArmGaussianScaled σ Δ) T := by
  let P := interactionMeasure π (twoArmGaussianScaled σ Δ) T
  let N : History 2 T → ℝ := fun h ↦ (pullCount 1 T h : ℝ)
  have hN : MemLp N 2 P := memLp_pullCount 1 T P 2
  have hsq_int : Integrable (fun h ↦ (N h - P[N]) ^ 2) P :=
    (hN.sub (memLp_const P[N])).integrable_sq
  have hind_int : Integrable (B.indicator fun _ ↦ r ^ 2) P :=
    (integrable_const (r ^ 2)).indicator hB
  have hle : ∫ h, B.indicator (fun _ ↦ r ^ 2) h ∂P ≤ Var[N; P] := by
    rw [variance_eq_integral hN.aemeasurable]; refine integral_mono hind_int hsq_int fun h ↦ ?_
    by_cases hh : h ∈ B
    · rw [Set.indicator_of_mem hh]; exact hr h hh
    · rw [Set.indicator_of_notMem hh]; exact sq_nonneg _
  rw [integral_indicator_const _ hB, smul_eq_mul, mul_comm] at hle
  have hsq : (r * √(P.real B)) ^ 2 ≤ Var[N; P] := by rwa [mul_pow, Real.sq_sqrt measureReal_nonneg]
  rw [allocVariability_two_eq_armPullStdDev_one, armPullStdDev_def]
  exact Real.le_sqrt_of_sq_le hsq
private lemma measureReal_ge_of_integral_ge {Ω : Type*} [MeasurableSpace Ω] (P' : Measure Ω)
    [IsProbabilityMeasure P'] {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P')
    {T_val c : ℝ} (hc_nn : 0 ≤ c) (hf_le : ∀ ω, f ω ≤ T_val) (hc : c + T_val / 24 ≤ ∫ ω, f ω ∂P')
    (hT_pos : 0 < T_val) : (1 / 24 : ℝ) ≤ P'.real {ω | c ≤ f ω} := by
  let B : Set Ω := {ω | c ≤ f ω}
  have hB : MeasurableSet B := measurableSet_le measurable_const hf_meas
  have hpt : ∀ ω : Ω, f ω ≤ c + T_val * B.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, mul_one]; linarith [hf_le ω]
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]; exact (not_le.mp hω).le
  have hint_rhs : Integrable (fun ω ↦ c + T_val * B.indicator (fun _ ↦ (1 : ℝ)) ω) P' :=
    (integrable_const c).add (((integrable_const (1 : ℝ)).indicator hB).const_mul T_val)
  have hint_le : ∫ ω, f ω ∂P' ≤ c + T_val * P'.real B := by
    calc ∫ ω, f ω ∂P' ≤ ∫ ω, (c + T_val * B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P' :=
          integral_mono hf_int hint_rhs hpt
      _ = (∫ _, c ∂P') + T_val * ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂P' := by
          rw [integral_add (integrable_const c) (((integrable_const (1 : ℝ)).indicator
            hB).const_mul T_val), integral_const_mul]
      _ = c + T_val * P'.real B := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hB, smul_eq_mul,
            mul_one]
  exact le_of_mul_le_mul_right (by linarith : (1 / 24 : ℝ) * T_val ≤ P'.real B * T_val) hT_pos
private lemma allocVariability_scaled_ge_of_abs_sub_ge (π : BanditAlgorithm 2) {σ : ℝ} (hσ : 0 < σ)
    {T : ℕ} (hT1 : 1 ≤ T) (Δ Δ' R : ℝ)
    (hg_diff : (T : ℝ) / 12 ≤ |gScaled π σ T Δ - gScaled π σ T Δ'|)
    (hgap : |Δ' - Δ| ≤ R / √(T : ℝ)) :
    (√(Real.exp (-24 * (R ^ 2 / (2 * σ ^ 2) + 2))) / 24) * (T : ℝ) ≤
      allocVariability π (twoArmGaussianScaled σ Δ) T := by
  let K := R ^ 2 / (2 * σ ^ 2); have hK : 0 ≤ K := by positivity
  let g := gScaled π σ T Δ; let g' := gScaled π σ T Δ'
  let P := interactionMeasure π (twoArmGaussianScaled σ Δ) T
  let P' := interactionMeasure π (twoArmGaussianScaled σ Δ') T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
  have hgap_sq : (Δ' - Δ) ^ 2 / (2 * σ ^ 2) ≤ K / (T : ℝ) := by
    calc (Δ' - Δ) ^ 2 / (2 * σ ^ 2) = |Δ' - Δ| ^ 2 / (2 * σ ^ 2) := by rw [sq_abs]
      _ ≤ (R / √(T : ℝ)) ^ 2 / (2 * σ ^ 2) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hgap 2) (by positivity)
      _ = K / (T : ℝ) := by
          dsimp [K]; rw [div_pow, Real.sq_sqrt hT_pos.le]; field_simp [hσ.ne', hT_pos.ne']
  have hkl_le : (klDiv P' P).toReal ≤ K := by
    rw [toReal_klDiv_interactionMeasure_twoArmGaussianScaled π hσ.ne' T Δ' Δ]
    calc g' * ((Δ' - Δ) ^ 2 / (2 * σ ^ 2))
        ≤ (T : ℝ) * (K / (T : ℝ)) :=
          mul_le_mul (expectedPulls_le π (twoArmGaussianScaled σ Δ') T 1) hgap_sq
            (div_nonneg (sq_nonneg _) (by positivity)) hT_pos.le
      _ = K := mul_div_cancel₀ K hT_pos.ne'
  obtain ⟨B, hB, hP'_ge, hr⟩ : ∃ B : Set (History 2 T), MeasurableSet B ∧ (1 / 24 : ℝ) ≤ P'.real B
      ∧ ∀ h ∈ B, ((T : ℝ) / 24) ^ 2 ≤ ((pullCount 1 T h : ℝ) - g) ^ 2 := by
    rcases le_total g g' with hle | hle
    · have hdiff : (T : ℝ) / 12 ≤ g' - g := by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hg_diff
      refine ⟨{h | (g + g') / 2 ≤ (pullCount 1 T h : ℝ)}, measurableSet_le measurable_const
        (measurable_coe_pullCount 1 T), ?_, fun h hh ↦ ?_⟩
      · refine measureReal_ge_of_integral_ge P' (measurable_coe_pullCount 1 T)
          (integrable_pullCount 1 T P')
          (div_nonneg (add_nonneg (expectedPulls_nonneg _ _ T 1) (expectedPulls_nonneg _ _ T 1))
            zero_le_two) (fun h ↦ Nat.cast_le.mpr (pullCount_le 1 T h)) ?_ hT_pos
        change (g + g') / 2 + (T : ℝ) / 24 ≤ g'; linarith
      · have hh' : (g + g') / 2 ≤ (pullCount 1 T h : ℝ) := hh; nlinarith
    · have hdiff : (T : ℝ) / 12 ≤ g - g' := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hg_diff
      let f : History 2 T → ℝ := fun h ↦ (T : ℝ) - (pullCount 1 T h : ℝ)
      let c := (T : ℝ) - (g + g') / 2
      have hf_meas : Measurable f := measurable_const.sub (measurable_coe_pullCount 1 T)
      have hf_int : Integrable f P' := (integrable_const (T : ℝ)).sub (integrable_pullCount 1 T P')
      refine ⟨{h | c ≤ f h}, measurableSet_le measurable_const hf_meas, ?_, fun h hh ↦ ?_⟩
      · have hint_f : ∫ h, f h ∂P' = (T : ℝ) - g' := by
          dsimp [f]; rw [integral_sub (integrable_const (T : ℝ)) (integrable_pullCount 1 T P'),
            integral_const, probReal_univ, one_smul]; rfl
        refine measureReal_ge_of_integral_ge P' hf_meas hf_int ?_ (fun h ↦ sub_le_self (T : ℝ)
          (Nat.cast_nonneg _)) ?_ hT_pos
        · have hgT := expectedPulls_le π (twoArmGaussianScaled σ Δ) T 1
          have hg'T := expectedPulls_le π (twoArmGaussianScaled σ Δ') T 1
          dsimp [c, g, g']; linarith
        · rw [hint_f]; dsimp [c]; linarith
      · have hh' : (T : ℝ) - (g + g') / 2 ≤ (T : ℝ) - (pullCount 1 T h : ℝ) := hh; nlinarith
  have hP_ge : Real.exp (-24 * (K + 2)) ≤ P.real B := by
    have h := exp_neg_div_le_measureReal_of_klDiv_le P' P hB (by norm_num : (0 : ℝ) < 1 / 24)
      hP'_ge hK (klDiv_interactionMeasure_twoArmGaussianScaled_ne_top π hσ.ne' T Δ' Δ) hkl_le
    convert h using 2; ring
  calc (√(Real.exp (-24 * (K + 2))) / 24) * (T : ℝ)
      = ((T : ℝ) / 24) * √(Real.exp (-24 * (K + 2))) := by ring
    _ ≤ ((T : ℝ) / 24) * √(P.real B) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hP_ge) (by positivity)
    _ ≤ allocVariability π (twoArmGaussianScaled σ Δ) T :=
        mul_sqrt_measureReal_le_allocVariability_scaled π σ T Δ hB hr

/-- **Uniform linear allocation-variability lower bound over `Δ ∈ [0, c₁ / √T]` on `σ`-scaled
two-armed Gaussian instances** (`0 < M`, `0 < σ`, `0 < c₀`, `0 < c₁`). -/
theorem exists_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc {M σ c₀ c₁ : ℝ}
    (hM : 0 < M) (hσ : 0 < σ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c₂ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
      (∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ c₀ * √(T : ℝ)) →
      ∀ᶠ T : ℕ in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (c₁ / √(T : ℝ)),
        c₂ * (T : ℝ) ≤ allocVariability π (twoArmGaussianScaled σ Δ) T := by
  let R := c₁ + 3 * c₀; have hR : 0 < R := add_pos hc₁ (by positivity)
  let c₂ := √(Real.exp (-24 * (R ^ 2 / (2 * σ ^ 2) + 2))) / 24
  refine ⟨c₂, by positivity, fun π hπ hreg ↦ ?_⟩
  have hev_M : ∀ᶠ T : ℕ in atTop, (3 * c₀ / M) ^ 2 ≤ (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hreg, hev_M, eventually_ge_atTop 1] with T hregT hTM hT1 Δ hΔ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT1)
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let Δ₀ := 3 * c₀ / √(T : ℝ); have hΔ₀_nn : 0 ≤ Δ₀ := by positivity
  have hΔ₀_le_M : Δ₀ ≤ M := by
    have hle_sqrt : 3 * c₀ / M ≤ √(T : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 3 * c₀ / M)) ▸ Real.sqrt_le_sqrt hTM
    rw [div_le_iff₀ hsqrtT_pos]; have hmul := mul_le_mul_of_nonneg_left hle_sqrt hM.le
    have hsimp : M * (3 * c₀ / M) = 3 * c₀ := mul_div_cancel₀ _ hM.ne'; linarith
  have hg₀_le : gScaled π σ T Δ₀ ≤ (T : ℝ) / 3 := by
    have hreg_Δ₀ : Δ₀ * gScaled π σ T Δ₀ ≤ c₀ * √(T : ℝ) :=
      (pseudoRegret_twoArmGaussianScaled_of_nonneg π σ T hΔ₀_nn).symm ▸
        (le_worstCaseRegret π
          (isSubgaussianInstance_twoArmGaussianScaled hM hσ hΔ₀_nn hΔ₀_le_M) T).trans hregT
    have hmul : (3 * c₀) * gScaled π σ T Δ₀ ≤ (3 * c₀) * ((T : ℝ) / 3) := by
      calc (3 * c₀) * gScaled π σ T Δ₀ = √(T : ℝ) * (Δ₀ * gScaled π σ T Δ₀) := by
            dsimp [Δ₀]; field_simp [hsqrtT_pos.ne']
        _ ≤ √(T : ℝ) * (c₀ * √(T : ℝ)) := mul_le_mul_of_nonneg_left hreg_Δ₀ hsqrtT_pos.le
        _ = (3 * c₀) * ((T : ℝ) / 3) := by
            rw [show √(T : ℝ) * (c₀ * √(T : ℝ)) = c₀ * (√(T : ℝ) * √(T : ℝ)) by ring,
              Real.mul_self_sqrt hT_pos.le]; ring
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hg_zero : gScaled π σ T 0 = (T : ℝ) / 2 := expectedPulls_twoArmGaussianScaled_zero hπ σ T
  have hdichot : (T : ℝ) / 12 ≤ |gScaled π σ T Δ - gScaled π σ T 0| ∨
      (T : ℝ) / 12 ≤ |gScaled π σ T Δ - gScaled π σ T Δ₀| := by
    have h1 := abs_sub_le (gScaled π σ T 0) (gScaled π σ T Δ) (gScaled π σ T Δ₀)
    rw [abs_sub_comm (gScaled π σ T 0) (gScaled π σ T Δ)] at h1
    have h2 := (le_abs_self (gScaled π σ T 0 - gScaled π σ T Δ₀)).trans h1
    by_contra! hnot; linarith
  rcases hdichot with h0 | hΔ₀
  · refine allocVariability_scaled_ge_of_abs_sub_ge π hσ hT1 Δ 0 R h0 ?_
    rw [zero_sub, abs_neg, abs_of_nonneg hΔ.1]
    exact hΔ.2.trans (div_le_div_of_nonneg_right (by dsimp [R]; linarith) hsqrtT_pos.le)
  · refine allocVariability_scaled_ge_of_abs_sub_ge π hσ hT1 Δ Δ₀ R hΔ₀ ?_
    rw [abs_le]; have hdiv_add : R / √(T : ℝ) = c₁ / √(T : ℝ) + Δ₀ := add_div _ _ _
    constructor <;> linarith [hΔ.1, hΔ.2, hR]

/-- **Uniform linear allocation-variability lower bound over `Δ ∈ [0, c₁ / √T]` for minimax
regret-optimal algorithms** (`1 ≤ σ`). -/
theorem exists_twoArmVariability_ge_of_minimax_regret_on_Icc {M σ c₀ c₁ : ℝ} (hM : 0 < M)
    (hσ : 1 ≤ σ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ c₂ > (0 : ℝ), ∀ (π : BanditAlgorithm 2), IsRegularAlgorithm π →
      (∀ᶠ T : ℕ in atTop, worstCaseRegret π M σ T ≤ c₀ * √(T : ℝ)) →
      ∀ᶠ T : ℕ in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (c₁ / √(T : ℝ)),
        c₂ * (T : ℝ) ≤ twoArmVariability π T Δ := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc hM zero_lt_one hc₀ hc₁
  refine ⟨c₂, hc₂_pos, fun π hπ hreg ↦ ?_⟩
  have hreg1 : ∀ᶠ T : ℕ in atTop, worstCaseRegret π M 1 T ≤ c₀ * √(T : ℝ) := by
    filter_upwards [hreg] with T hT
    exact (worstCaseRegret_mono_sigma π le_rfl hM zero_lt_one hσ T).trans hT
  filter_upwards [hc₂ π hπ hreg1] with T hT Δ hΔ
  simpa [twoArmVariability_def, twoArmGaussianScaled_one] using hT Δ hΔ

/-- **Uniform linear allocation-variability lower bound over `Δ ∈ [0, c₁ / √T]` for minimax
regret-optimal multi-arm policies** (`0 < M`, `0 < σ`, `2 ≤ Kbar`). -/
theorem exists_policy_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc
    {M σ Kbar c₀ c₁ : ℝ} (hM : 0 < M) (hσ : 0 < σ) (hKbar : 2 ≤ Kbar) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    ∃ c₂ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      (∀ᶠ T : ℕ in atTop, policyWorstCaseRegret pol M σ Kbar T ≤ c₀ * √(T : ℝ)) →
      ∀ᶠ T : ℕ in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (c₁ / √(T : ℝ)),
        c₂ * (T : ℝ) ≤ allocVariability (pol.alg 2) (twoArmGaussianScaled σ Δ) T := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc hM hσ hc₀ hc₁
  refine ⟨c₂, hc₂_pos, fun pol hpol hreg ↦ hc₂ (pol.alg 2) (hpol 2 le_rfl) ?_⟩
  filter_upwards [hreg] with T hT
  exact (worstCaseRegret_le_policyWorstCaseRegret pol hM hσ le_rfl (by exact_mod_cast hKbar)
    T).trans hT

/-- **Uniform linear allocation-variability lower bound over `Δ ∈ [0, c₁ / √T]` on unit-variance
two-armed Gaussian instances for minimax regret-optimal multi-arm policies** (`1 ≤ σ`, `2 ≤
Kbar`). -/
theorem exists_policy_twoArmVariability_ge_of_minimax_regret_on_Icc
    {M σ Kbar c₀ c₁ : ℝ} (hM : 0 < M) (hσ : 1 ≤ σ) (hKbar : 2 ≤ Kbar) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) :
    ∃ c₂ > (0 : ℝ), ∀ (pol : BanditPolicy), IsRegularPolicy pol →
      (∀ᶠ T : ℕ in atTop, policyWorstCaseRegret pol M σ Kbar T ≤ c₀ * √(T : ℝ)) →
      ∀ᶠ T : ℕ in atTop, ∀ Δ ∈ Set.Icc (0 : ℝ) (c₁ / √(T : ℝ)),
        c₂ * (T : ℝ) ≤ twoArmVariability (pol.alg 2) T Δ := by
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    exists_twoArmVariability_ge_of_minimax_regret_on_Icc hM hσ hc₀ hc₁
  refine ⟨c₂, hc₂_pos, fun pol hpol hreg ↦ hc₂ (pol.alg 2) (hpol 2 le_rfl) ?_⟩
  filter_upwards [hreg] with T hT
  exact (worstCaseRegret_le_policyWorstCaseRegret pol hM (zero_lt_one.trans_le hσ) le_rfl
    (by exact_mod_cast hKbar) T).trans hT

end Papers.arxiv_2602_07472
