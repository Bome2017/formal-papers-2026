module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import Mathlib.Probability.Martingale.Basic

import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Ville's Martingale Concentration Inequality

Finite-horizon maximal inequality for nonnegative supermartingales (Ville's inequality) over
`0 ≤ n ≤ N`, together with existential-horizon and unit-expectation specializations.

## Main declarations

* `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le`,
  `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le_inv`,
  `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le_of_ae_eq_one`: finite-horizon
  Ville maximal inequalities for `max_{0 ≤ n ≤ N} Z n`.
* `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le`,
  `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le_inv`,
  `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le_of_ae_eq_one`:
  existential-horizon corollaries for `∃ n ≤ N, y ≤ Z n`.

## Source correspondence

* `\label{lem:ville}`:
  `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le`,
  `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le_inv`,
  `Papers.arxiv_2605_26547.measureReal_max_supermartingale_ge_le_of_ae_eq_one`,
  `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le`,
  `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le_inv`,
  `Papers.arxiv_2605_26547.measureReal_exists_le_supermartingale_ge_le_of_ae_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open MeasureTheory

/-! ### Ville's maximal supermartingale inequality -/

section Ville

/-- Finite-horizon Ville maximal inequality on `{0, …, N}`: for any nonnegative supermartingale
`Z` on a finite measure space, `N : ℕ`, and `0 < y`,
`P.real {ω | y ≤ max_{0 ≤ n ≤ N} Z n ω} ≤ (∫ ω, Z 0 ω ∂P) / y`. -/
theorem measureReal_max_supermartingale_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | y ≤ (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)} ≤
      (∫ ω, Z 0 ω ∂P) / y := by
  let S : Set Ω := {ω | y ≤ (Finset.Icc 0 N).sup'
    (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)}
  let τ : Ω → WithTop ℕ := fun ω ↦ (hittingBtwn Z {r : ℝ | y ≤ r} 0 N ω : ℕ)
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_
    have hsup : (fun ω ↦ (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)) =
        (Finset.Icc 0 N).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) Z := by
      ext ω
      simp
    rw [hsup]
    exact Finset.measurable_sup' _ fun n _ ↦ (hZ.stronglyMeasurable n).measurable.le (ℱ.le n)
  have hτ_stop : IsStoppingTime ℱ τ :=
    hZ.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτ_bdd : ∀ ω, τ ω ≤ N := fun ω ↦ by
    dsimp only [τ]
    exact_mod_cast hittingBtwn_le (u := Z) (s := {r : ℝ | y ≤ r}) (n := 0) (m := N) ω
  have hsub : Submartingale (-Z) ℱ P := hZ.neg
  have hstop_le : ∫ ω, stoppedValue Z τ ω ∂P ≤ ∫ ω, Z 0 ω ∂P := by
    have hmono := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ_stop
      (fun _ ↦ WithTop.coe_le_coe.mpr (Nat.zero_le _)) hτ_bdd
    simp only [stoppedValue_const, Pi.neg_apply, integral_neg] at hmono
    have hτ_eq : ∫ ω, stoppedValue (-Z) τ ω ∂P = -∫ ω, stoppedValue Z τ ω ∂P := by
      simp [stoppedValue, integral_neg]
    linarith
  have hint_τ : Integrable (stoppedValue Z τ) P := by
    have h := hsub.integrable_stoppedValue hτ_stop hτ_bdd
    have heq : stoppedValue Z τ = -stoppedValue (-Z) τ := by
      ext ω; simp [stoppedValue]
    rw [heq]
    exact h.neg
  have hpt : S.indicator (fun _ ↦ y) ≤ᵐ[P] stoppedValue Z τ := by
    filter_upwards [ae_all_iff.mpr hZ_nonneg] with ω hω_nonneg
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hx : ∃ n ∈ Finset.Icc 0 N, y ≤ Z n ω :=
        (Finset.le_sup'_iff _).mp hω
      refine Set.mem_ofPred_eq.mp (stoppedValue_hittingBtwn_mem ?_)
      rcases hx with ⟨n, hn, hyn⟩
      exact ⟨n, Finset.mem_Icc.mp hn, hyn⟩
    · rw [Set.indicator_of_notMem hω]
      exact hω_nonneg (hittingBtwn Z {r : ℝ | y ≤ r} 0 N ω)
  have hmarkov : y * P.real S ≤ ∫ ω, Z 0 ω ∂P := by
    have hint_ind : Integrable (S.indicator (fun _ ↦ y)) P :=
      (integrable_const y).indicator hS_meas
    have hle := (integral_mono_ae hint_ind hint_τ hpt).trans hstop_le
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  exact (le_div_iff₀ hy).mpr (by linarith)

/-- Unit-expectation specialization of Ville's maximal inequality: when `∫ ω, Z 0 ω ∂P = 1`,
`P.real {ω | y ≤ max_{0 ≤ n ≤ N} Z n ω} ≤ 1 / y` and `(∫ ω, Z 0 ω ∂P) / y = 1 / y`. -/
theorem measureReal_max_supermartingale_ge_le_inv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZ0 : ∫ ω, Z 0 ω ∂P = 1) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | y ≤ (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)} ≤ 1 / y ∧
      (∫ ω, Z 0 ω ∂P) / y = 1 / y := by
  have h1 : (∫ ω, Z 0 ω ∂P) / y = 1 / y := by rw [hZ0]
  exact ⟨(measureReal_max_supermartingale_ge_le hZ hZ_nonneg N hy).trans_eq h1, h1⟩

/-- Almost-surely unit initial value specialization of Ville's maximal inequality on a probability
space: when `Z 0 =ᵐ[P] 1`, `P.real {ω | y ≤ max_{0 ≤ n ≤ N} Z n ω} ≤ 1 / y` and
`(∫ ω, Z 0 ω ∂P) / y = 1 / y`. -/
theorem measureReal_max_supermartingale_ge_le_of_ae_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZ0 : Z 0 =ᵐ[P] 1) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | y ≤ (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)} ≤ 1 / y ∧
      (∫ ω, Z 0 ω ∂P) / y = 1 / y := by
  have hint : ∫ ω, Z 0 ω ∂P = 1 := by
    rw [integral_congr_ae hZ0]
    simp
  exact measureReal_max_supermartingale_ge_le_inv hZ hZ_nonneg hint N hy

/-- Existential-horizon Ville inequality on `0 ≤ n ≤ N`: for any nonnegative supermartingale `Z`
on a finite measure space, `N : ℕ`, and `0 < y`,
`P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ (∫ ω, Z 0 ω ∂P) / y`. -/
theorem measureReal_exists_le_supermartingale_ge_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ (∫ ω, Z 0 ω ∂P) / y := by
  have hsub : {ω | ∃ n ≤ N, y ≤ Z n ω} ⊆
      {ω | y ≤ (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) (fun n ↦ Z n ω)} := by
    intro ω ⟨n, hn, hny⟩
    exact hny.trans (Finset.le_sup' (fun k ↦ Z k ω) (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn⟩))
  exact (measureReal_mono hsub).trans (measureReal_max_supermartingale_ge_le hZ hZ_nonneg N hy)

/-- Unit-expectation specialization of the existential-horizon Ville inequality: when
`∫ ω, Z 0 ω ∂P = 1`, `P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ 1 / y`. -/
theorem measureReal_exists_le_supermartingale_ge_le_inv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZ0 : ∫ ω, Z 0 ω ∂P = 1) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ 1 / y := by
  have h1 : (∫ ω, Z 0 ω ∂P) / y = 1 / y := by rw [hZ0]
  exact (measureReal_exists_le_supermartingale_ge_le hZ hZ_nonneg N hy).trans_eq h1

/-- Almost-surely unit initial value specialization of the existential-horizon Ville inequality on a
probability space: when `Z 0 =ᵐ[P] 1`, `P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ 1 / y`. -/
theorem measureReal_exists_le_supermartingale_ge_le_of_ae_eq_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : Supermartingale Z ℱ P) (hZ_nonneg : ∀ n, 0 ≤ᵐ[P] Z n)
    (hZ0 : Z 0 =ᵐ[P] 1) (N : ℕ) {y : ℝ} (hy : 0 < y) :
    P.real {ω | ∃ n ≤ N, y ≤ Z n ω} ≤ 1 / y := by
  have hint : ∫ ω, Z 0 ω ∂P = 1 := by
    rw [integral_congr_ae hZ0]
    simp
  exact measureReal_exists_le_supermartingale_ge_le_inv hZ hZ_nonneg hint N hy

end Ville

end Papers.arxiv_2605_26547

end
