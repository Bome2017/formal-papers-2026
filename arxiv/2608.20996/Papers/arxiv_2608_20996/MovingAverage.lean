module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blekanov I., Gubar E., Fan X., "Bridging
   Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with
   BERTopic", arXiv:2608.20996 (v1), https://arxiv.org/abs/2608.20996v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Sliding-Window Moving Average Smoothing and Trajectory Error Metrics

Formalization of the sliding-window Moving Average (MA) smoothing operator on finite discrete time
series and multi-topic population share trajectories, together with probability-simplex
preservation, outlier spike damping, dynamic-range contraction, and the trajectory RMSE and
range-normalized nRMSE evaluation theory from Blekanov, Gubar, and Fan (`arXiv:2608.20996v1`).

## Main declarations

* **Sliding-window Moving Average operator**: `Papers.arxiv_2608_20996.movingAverage`,
  `Papers.arxiv_2608_20996.movingAverage_def`,
  `Papers.arxiv_2608_20996.movingAverage_apply`,
  `Papers.arxiv_2608_20996.card_domain_movingAverage`,
  `Papers.arxiv_2608_20996.movingAverage_fin52_window4_apply`,
  `Papers.arxiv_2608_20996.movingAverage_fin52_window5_apply`,
  `Papers.arxiv_2608_20996.movingAverage_fin52_window7_apply`,
  `Papers.arxiv_2608_20996.movingAverage_fin52_window_cards`.
* **Linearity, order, and outlier spike damping**:
  `Papers.arxiv_2608_20996.movingAverage_zero`,
  `Papers.arxiv_2608_20996.movingAverage_add`,
  `Papers.arxiv_2608_20996.movingAverage_sub`,
  `Papers.arxiv_2608_20996.movingAverage_neg`,
  `Papers.arxiv_2608_20996.movingAverage_smul`,
  `Papers.arxiv_2608_20996.movingAverage_const_mul`,
  `Papers.arxiv_2608_20996.movingAverage_const`,
  `Papers.arxiv_2608_20996.movingAverage_add_const`,
  `Papers.arxiv_2608_20996.movingAverage_mono`,
  `Papers.arxiv_2608_20996.movingAverage_nonneg`,
  `Papers.arxiv_2608_20996.movingAverage_mem_Icc`,
  `Papers.arxiv_2608_20996.movingAverage_eq_of_single_outlier`,
  `Papers.arxiv_2608_20996.abs_movingAverage_sub_le_of_single_outlier`,
  `Papers.arxiv_2608_20996.abs_movingAverage_sub_lt_of_single_outlier`,
  `Papers.arxiv_2608_20996.outlier_bound_antitone_window`,
  `Papers.arxiv_2608_20996.abs_movingAverage_fin52_outlier_windows`.
* **Probability-simplex preservation on multi-topic share trajectories**:
  `Papers.arxiv_2608_20996.smoothedShareTrajectory`,
  `Papers.arxiv_2608_20996.smoothedShareTrajectory_def`,
  `Papers.arxiv_2608_20996.smoothedShareTrajectory_apply`,
  `Papers.arxiv_2608_20996.sum_smoothedShareTrajectory`,
  `Papers.arxiv_2608_20996.isProbDist_smoothedShareTrajectory`,
  `Papers.arxiv_2608_20996.smoothedShareTrajectory_mem_Icc`.
* **Dynamic-range contraction under Moving Average smoothing**:
  `Papers.arxiv_2608_20996.gridRange_movingAverage_le`,
  `Papers.arxiv_2608_20996.spikeSeries`,
  `Papers.arxiv_2608_20996.spikeSeries_def`,
  `Papers.arxiv_2608_20996.spikeSeries_self`,
  `Papers.arxiv_2608_20996.spikeSeries_of_ne`,
  `Papers.arxiv_2608_20996.movingAverage_spikeSeries`,
  `Papers.arxiv_2608_20996.gridRange_spikeSeries`,
  `Papers.arxiv_2608_20996.gridRange_movingAverage_spike_le`,
  `Papers.arxiv_2608_20996.gridRange_movingAverage_spike_eq`,
  `Papers.arxiv_2608_20996.gridRange_movingAverage_spike_eq_of_le`.
* **Multi-topic trajectory RMSE, nRMSE, and range-shrinkage divergence**:
  `Papers.arxiv_2608_20996.trajectoryRMSE`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_def`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_nonneg`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_self`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_comm`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_eq_zero_iff`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_pos_iff`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_triangle`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE_def`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE_nonneg`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE_self`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE_eq_zero_iff`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_eq_gridRange_mul_trajectoryNRMSE`,
  `Papers.arxiv_2608_20996.meanGridValue_uncurry_of_isProbDist`,
  `Papers.arxiv_2608_20996.meanGridValue_uncurry_fin3_of_isProbDist`,
  `Papers.arxiv_2608_20996.meanGridValue_uncurry_smoothedShareTrajectory`,
  `Papers.arxiv_2608_20996.gridRange_uncurry_le_one_of_isProbDist`,
  `Papers.arxiv_2608_20996.gridRange_uncurry_smoothedShareTrajectory_le`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_le_one_of_isProbDist`,
  `Papers.arxiv_2608_20996.trajectoryNRMSE_lt_iff_of_gridRange_pos`,
  `Papers.arxiv_2608_20996.trajectoryRMSE_lt_and_trajectoryNRMSE_gt_of_range_contraction`,
  `Papers.arxiv_2608_20996.exists_fin3_movingAverage_rmse_decrease_nrmse_increase`.

## Source correspondence

Source file: `cas-sc-template.tex`:

* Section 3.5 (`\label{Method}`, line 391, RMSE and nRMSE parameter calibration):
  `trajectoryRMSE`, `trajectoryNRMSE`, `trajectoryRMSE_self`, `trajectoryRMSE_comm`,
  `trajectoryRMSE_eq_zero_iff`, `trajectoryRMSE_triangle`, `trajectoryNRMSE_nonneg`,
  `trajectoryNRMSE_eq_zero_iff`, `trajectoryRMSE_eq_gridRange_mul_trajectoryNRMSE`,
  `meanGridValue_uncurry_of_isProbDist`, `meanGridValue_uncurry_fin3_of_isProbDist`,
  `gridRange_uncurry_le_one_of_isProbDist`, `trajectoryRMSE_le_one_of_isProbDist`.
* Section 4.2.1 (`\label{Experiments}`, lines 440–458, 52-point 12-hour series and Moving
  Average smoothing
  with window sizes `W ∈ {4, 5, 7}`): `movingAverage`, `card_domain_movingAverage`,
  `movingAverage_fin52_window4_apply`, `movingAverage_fin52_window5_apply`,
  `movingAverage_fin52_window7_apply`, `movingAverage_fin52_window_cards`,
  `movingAverage_eq_of_single_outlier`, `abs_movingAverage_sub_le_of_single_outlier`,
  `abs_movingAverage_sub_lt_of_single_outlier`, `outlier_bound_antitone_window`,
  `abs_movingAverage_fin52_outlier_windows`, `smoothedShareTrajectory`,
  `isProbDist_smoothedShareTrajectory`, `gridRange_movingAverage_le`, `spikeSeries`,
  `gridRange_movingAverage_spike_le`, `gridRange_movingAverage_spike_eq`,
  `gridRange_movingAverage_spike_eq_of_le`.
* Sections 4.2.2 & 4.3.2 (`\label{tab:prob_revision_comparison}`, lines 476–516 and 660–687, raw
  vs. smoothed RMSE and
  nRMSE behavior and range-contraction effect):
  `meanGridValue_uncurry_smoothedShareTrajectory`, `gridRange_uncurry_smoothedShareTrajectory_le`,
  `trajectoryNRMSE_lt_iff_of_gridRange_pos`,
  `trajectoryRMSE_lt_and_trajectoryNRMSE_gt_of_range_contraction`,
  `exists_fin3_movingAverage_rmse_decrease_nrmse_increase`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20996

section MovingAverageOperator

/-- Sliding-window Moving Average of width `W` on a finite time series `u : Fin (L + W) → ℝ`,
producing `L + 1` smoothed values indexed by `Fin (L + 1)`. -/
noncomputable def movingAverage (W : ℕ) {L : ℕ} (u : Fin (L + W) → ℝ) (t : Fin (L + 1)) : ℝ :=
  (∑ j : Fin W, u ⟨t.val + j.val, by omega⟩) / (W : ℝ)

/-- Function-level definitional expansion of `movingAverage`. -/
theorem movingAverage_def (W : ℕ) {L : ℕ} (u : Fin (L + W) → ℝ) :
    movingAverage W u =
      fun t : Fin (L + 1) ↦ (∑ j : Fin W, u ⟨t.val + j.val, by omega⟩) / (W : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `movingAverage`. -/
theorem movingAverage_apply (W : ℕ) {L : ℕ} (u : Fin (L + W) → ℝ) (t : Fin (L + 1)) :
    movingAverage W u t = (∑ j : Fin W, u ⟨t.val + j.val, by omega⟩) / (W : ℝ) :=
  rfl

/-- The output time grid of `movingAverage W u` on `Fin (L + W)` has cardinality `L + 1`, matching
`(L + W) + 1 - W`. -/
theorem card_domain_movingAverage (W L : ℕ) (u : Fin (L + W) → ℝ) :
    Fintype.card (Fin (L + 1)) = L + 1 ∧
      (∀ t : Fin (L + 1),
        movingAverage W u t = (∑ j : Fin W, u ⟨t.val + j.val, by omega⟩) / (W : ℝ)) ∧
      (L + W) + 1 - W = L + 1 :=
  ⟨Fintype.card_fin (L + 1), fun t ↦ movingAverage_apply W u t, by omega⟩

/-- Specialization of `movingAverage` with window width `4` to a `52`-point series (`48 + 4 = 52`),
yielding `49` smoothed windows. -/
theorem movingAverage_fin52_window4_apply (u : Fin 52 → ℝ) (t : Fin 49) :
    movingAverage 4 (L := 48) u t = (∑ j : Fin 4, u ⟨t.val + j.val, by omega⟩) / 4 := by
  simpa using movingAverage_apply 4 (L := 48) u t

/-- Specialization of `movingAverage` with window width `5` to a `52`-point series (`47 + 5 = 52`),
yielding `48` smoothed windows. -/
theorem movingAverage_fin52_window5_apply (u : Fin 52 → ℝ) (t : Fin 48) :
    movingAverage 5 (L := 47) u t = (∑ j : Fin 5, u ⟨t.val + j.val, by omega⟩) / 5 := by
  simpa using movingAverage_apply 5 (L := 47) u t

/-- Specialization of `movingAverage` with window width `7` to a `52`-point series (`45 + 7 = 52`),
yielding `46` smoothed windows. -/
theorem movingAverage_fin52_window7_apply (u : Fin 52 → ℝ) (t : Fin 46) :
    movingAverage 7 (L := 45) u t = (∑ j : Fin 7, u ⟨t.val + j.val, by omega⟩) / 7 := by
  simpa using movingAverage_apply 7 (L := 45) u t

/-- Output window counts `49`, `48`, and `46` and initial-window formulas for Moving Average
smoothing of a `52`-point series under window widths `4`, `5`, and `7`. -/
theorem movingAverage_fin52_window_cards (u : Fin 52 → ℝ) :
    Fintype.card (Fin (48 + 1)) = 49 ∧
      Fintype.card (Fin (47 + 1)) = 48 ∧
      Fintype.card (Fin (45 + 1)) = 46 ∧
      movingAverage 4 (L := 48) u 0 = (∑ j : Fin 4, u ⟨j.val, by omega⟩) / 4 ∧
      movingAverage 5 (L := 47) u 0 = (∑ j : Fin 5, u ⟨j.val, by omega⟩) / 5 ∧
      movingAverage 7 (L := 45) u 0 = (∑ j : Fin 7, u ⟨j.val, by omega⟩) / 7 := by
  simp [movingAverage_apply]

@[simp, grind =]
theorem movingAverage_zero (W : ℕ) {L : ℕ} :
    movingAverage W (0 : Fin (L + W) → ℝ) = 0 := by
  ext t
  simp [movingAverage_apply]

/-- Additivity of the sliding-window Moving Average operator. -/
@[simp, grind =]
theorem movingAverage_add (W : ℕ) {L : ℕ} (u v : Fin (L + W) → ℝ) :
    movingAverage W (u + v) = movingAverage W u + movingAverage W v := by
  ext t
  simp only [movingAverage_apply, Pi.add_apply, Finset.sum_add_distrib, add_div]

/-- Compatibility of `movingAverage` with subtraction of time series. -/
@[simp, grind =]
theorem movingAverage_sub (W : ℕ) {L : ℕ} (u v : Fin (L + W) → ℝ) :
    movingAverage W (u - v) = movingAverage W u - movingAverage W v := by
  ext t
  simp only [movingAverage_apply, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]

@[simp, grind =]
theorem movingAverage_neg (W : ℕ) {L : ℕ} (u : Fin (L + W) → ℝ) :
    movingAverage W (-u) = -movingAverage W u := by
  ext t
  simp only [movingAverage_apply, Pi.neg_apply, Finset.sum_neg_distrib, neg_div]

/-- Homogeneity of `movingAverage` under real scalar multiplication. -/
@[simp, grind =]
theorem movingAverage_smul (W : ℕ) {L : ℕ} (a : ℝ) (u : Fin (L + W) → ℝ) :
    movingAverage W (a • u) = a • movingAverage W u := by
  ext t
  simp only [movingAverage_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- Pointwise scalar-multiplication form of `movingAverage_smul`. -/
theorem movingAverage_const_mul (W : ℕ) {L : ℕ} (a : ℝ) (u : Fin (L + W) → ℝ) :
    movingAverage W (fun i ↦ a * u i) = fun t ↦ a * movingAverage W u t :=
  movingAverage_smul W a u

/-- Constant reproduction: for any positive window width `0 < W`, `movingAverage W` maps a constant
series to the same constant. -/
@[simp]
theorem movingAverage_const {W L : ℕ} (hW : 0 < W) (c : ℝ) :
    movingAverage W (fun _ : Fin (L + W) ↦ c) = fun _ : Fin (L + 1) ↦ c := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  ext t
  rw [movingAverage_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c hW_ne

/-- Translation equivariance of `movingAverage` for positive window width `0 < W`. -/
theorem movingAverage_add_const {W L : ℕ} (hW : 0 < W) (u : Fin (L + W) → ℝ) (c : ℝ) :
    movingAverage W (fun i ↦ u i + c) = fun t ↦ movingAverage W u t + c := by
  change movingAverage W (u + fun _ ↦ c) = _
  rw [movingAverage_add, movingAverage_const hW]
  rfl

/-- Pointwise monotonicity of `movingAverage`. -/
theorem movingAverage_mono (W : ℕ) {L : ℕ} {u v : Fin (L + W) → ℝ}
    (h : ∀ i, u i ≤ v i) (t : Fin (L + 1)) :
    movingAverage W u t ≤ movingAverage W v t := by
  rw [movingAverage_apply, movingAverage_apply]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ h _) (Nat.cast_nonneg W)

/-- Nonnegativity preservation of `movingAverage`. -/
theorem movingAverage_nonneg (W : ℕ) {L : ℕ} {u : Fin (L + W) → ℝ}
    (h : ∀ i, 0 ≤ u i) (t : Fin (L + 1)) :
    0 ≤ movingAverage W u t := by
  have h0 := movingAverage_mono W (u := 0) (v := u) h t
  simpa using h0

/-- Interval preservation: if `0 < W` and every entry of `u` belongs to `[a, b]`, then every
smoothed value `movingAverage W u t` belongs to `[a, b]`. -/
theorem movingAverage_mem_Icc {W L : ℕ} (hW : 0 < W) {a b : ℝ} {u : Fin (L + W) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc a b) (t : Fin (L + 1)) :
    movingAverage W u t ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · have hlow := movingAverage_mono W (u := fun _ ↦ a) (v := u) (fun i ↦ (hu i).1) t
    rwa [movingAverage_const hW] at hlow
  · have hhigh := movingAverage_mono W (u := u) (v := fun _ ↦ b) (fun i ↦ (hu i).2) t
    rwa [movingAverage_const hW] at hhigh

/-- Exact closed-form response of `movingAverage W` to a baseline series `c` perturbed at a single
outlier index `i₀`: windows covering `i₀` shift by `(u i₀ - c) / W`, and all other windows equal
`c`. -/
theorem movingAverage_eq_of_single_outlier {W L : ℕ} (hW : 0 < W)
    {u : Fin (L + W) → ℝ} {i₀ : Fin (L + W)} {c : ℝ}
    (hu : ∀ i, i ≠ i₀ → u i = c) (t : Fin (L + 1)) :
    movingAverage W u t =
      if t.val ≤ i₀.val ∧ i₀.val < t.val + W then c + (u i₀ - c) / (W : ℝ) else c := by
  have hdecomp : u = (fun _ ↦ c) + fun i ↦ u i - c := by
    ext i
    simp
  have hval := congrFun (movingAverage_add W (fun _ : Fin (L + W) ↦ c) (fun i ↦ u i - c)) t
  rw [← hdecomp, movingAverage_const hW] at hval
  rw [hval, Pi.add_apply, movingAverage_apply]
  split_ifs with hwin
  · congr 2
    let j₀ : Fin W := ⟨i₀.val - t.val, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : (⟨t.val + j₀.val, by omega⟩ : Fin (L + W)) = i₀ := by
        ext
        dsimp [j₀]
        omega
      rw [hj₀]
    · intro j _ hjne
      have hij : (⟨t.val + j.val, by omega⟩ : Fin (L + W)) ≠ i₀ := by
        intro heq
        apply hjne
        ext
        have hval_eq := congrArg Fin.val heq
        dsimp [j₀] at hval_eq ⊢
        omega
      rw [hu _ hij, sub_self]
    · intro hj₀_mem
      exact absurd (Finset.mem_univ j₀) hj₀_mem
  · have hzero : ∑ j : Fin W, (u ⟨t.val + j.val, by omega⟩ - c) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : (⟨t.val + j.val, by omega⟩ : Fin (L + W)) ≠ i₀ := by
        intro heq
        have hval_eq := congrArg Fin.val heq
        dsimp at hval_eq
        omega
      rw [hu _ hij, sub_self]
    rw [hzero, zero_div, add_zero]

/-- Single-spike outlier damping: if `u` equals baseline `c` outside a single outlier index `i₀`
where `|u i₀ - c| ≤ B`, then for `0 < W`, every smoothed window deviates from `c` by at most
`B / W`. -/
theorem abs_movingAverage_sub_le_of_single_outlier {W L : ℕ} (hW : 0 < W)
    {u : Fin (L + W) → ℝ} {i₀ : Fin (L + W)} {c B : ℝ}
    (hu : ∀ i, i ≠ i₀ → u i = c) (hB : |u i₀ - c| ≤ B) (t : Fin (L + 1)) :
    |movingAverage W u t - c| ≤ B / (W : ℝ) := by
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans hB
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  rw [movingAverage_eq_of_single_outlier hW hu t]
  split_ifs
  · rw [add_sub_cancel_left, abs_div, abs_of_pos hW_pos]
    exact div_le_div_of_nonneg_right hB hW_pos.le
  · rw [sub_self, abs_zero]
    exact div_nonneg hB_nonneg hW_pos.le

/-- Strict single-spike attenuation for window width `2 ≤ W` and positive spike bound `0 < B`:
every smoothed deviation `|movingAverage W u t - c|` is strictly smaller than `B`. -/
theorem abs_movingAverage_sub_lt_of_single_outlier {W L : ℕ} (hW : 2 ≤ W)
    {u : Fin (L + W) → ℝ} {i₀ : Fin (L + W)} {c B : ℝ}
    (hu : ∀ i, i ≠ i₀ → u i = c) (hB : |u i₀ - c| ≤ B) (hB_pos : 0 < B) (t : Fin (L + 1)) :
    |movingAverage W u t - c| < B := by
  have hW_pos : 0 < W := by omega
  have hW_gt_one : (1 : ℝ) < (W : ℝ) := by
    exact_mod_cast (show 1 < W by omega)
  exact (abs_movingAverage_sub_le_of_single_outlier hW_pos hu hB t).trans_lt
    (div_lt_self hB_pos hW_gt_one)

/-- Increasing the Moving Average window width from `W₁` to `W₂` (`0 < W₁ < W₂`) strictly reduces
the worst-case single-spike amplitude bound `B / W` whenever `0 < B`. -/
theorem outlier_bound_antitone_window {W₁ W₂ : ℕ} (hW₁ : 0 < W₁) (hW : W₁ < W₂)
    {B : ℝ} (hB : 0 < B) :
    B / (W₂ : ℝ) < B / (W₁ : ℝ) := by
  have hW₁_real : (0 : ℝ) < (W₁ : ℝ) := Nat.cast_pos.mpr hW₁
  have hW_real : (W₁ : ℝ) < (W₂ : ℝ) := Nat.cast_lt.mpr hW
  exact div_lt_div_of_pos_left hB hW₁_real hW_real

/-- On a `52`-point series with a single outlier bounded by `0 < B`, Moving Average smoothing at
window widths `4`, `5`, and `7` yields strictly decreasing uniform deviation bounds
`B / 7 < B / 5 < B / 4 < B`. -/
theorem abs_movingAverage_fin52_outlier_windows {u : Fin 52 → ℝ} {i₀ : Fin 52} {c B : ℝ}
    (hu : ∀ i, i ≠ i₀ → u i = c) (hB : |u i₀ - c| ≤ B) (hB_pos : 0 < B) :
    (∀ t : Fin 49, |movingAverage 4 (L := 48) u t - c| ≤ B / 4) ∧
      (∀ t : Fin 48, |movingAverage 5 (L := 47) u t - c| ≤ B / 5) ∧
      (∀ t : Fin 46, |movingAverage 7 (L := 45) u t - c| ≤ B / 7) ∧
      B / 7 < B / 5 ∧ B / 5 < B / 4 ∧ B / 4 < B := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_, ?_⟩
  · simpa using abs_movingAverage_sub_le_of_single_outlier (W := 4) (L := 48) (by omega) hu hB t
  · simpa using abs_movingAverage_sub_le_of_single_outlier (W := 5) (L := 47) (by omega) hu hB t
  · simpa using abs_movingAverage_sub_le_of_single_outlier (W := 7) (L := 45) (by omega) hu hB t
  · simpa using outlier_bound_antitone_window (W₁ := 5) (W₂ := 7) (by omega) (by omega) hB_pos
  · simpa using outlier_bound_antitone_window (W₁ := 4) (W₂ := 5) (by omega) (by omega) hB_pos
  · linarith

end MovingAverageOperator

section SimplexPreservation

/-- Componentwise Moving Average smoothing of a multi-topic share trajectory
`x : Fin (L + W) → S → ℝ` with window width `W`. -/
noncomputable def smoothedShareTrajectory (W : ℕ) {L : ℕ} {S : Type*}
    (x : Fin (L + W) → S → ℝ) (t : Fin (L + 1)) (s : S) : ℝ :=
  movingAverage W (fun i ↦ x i s) t

/-- Definitional expansion of `smoothedShareTrajectory`. -/
theorem smoothedShareTrajectory_def (W : ℕ) {L : ℕ} {S : Type*} (x : Fin (L + W) → S → ℝ) :
    smoothedShareTrajectory W x = fun t s ↦ movingAverage W (fun i ↦ x i s) t :=
  rfl

@[simp, grind =]
theorem smoothedShareTrajectory_apply (W : ℕ) {L : ℕ} {S : Type*}
    (x : Fin (L + W) → S → ℝ) (t : Fin (L + 1)) (s : S) :
    smoothedShareTrajectory W x t s = movingAverage W (fun i ↦ x i s) t :=
  rfl

/-- Conservation of total cross-topic mass under `smoothedShareTrajectory` for `0 < W`. -/
theorem sum_smoothedShareTrajectory {W L : ℕ} {S : Type*} [Fintype S] (hW : 0 < W)
    {x : Fin (L + W) → S → ℝ} {c : ℝ} (hsum : ∀ i, ∑ s, x i s = c) (t : Fin (L + 1)) :
    ∑ s, smoothedShareTrajectory W x t s = c := by
  have hW_ne : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  simp only [smoothedShareTrajectory_apply, movingAverage_apply]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∑ j : Fin W, ∑ s : S, x ⟨t.val + j.val, by omega⟩ s = (W : ℝ) * c := by
    calc ∑ j : Fin W, ∑ s : S, x ⟨t.val + j.val, by omega⟩ s
        = ∑ _j : Fin W, c := Finset.sum_congr rfl fun j _ ↦ hsum _
      _ = (W : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hinner]
  exact mul_div_cancel_left₀ c hW_ne

/-- Probability-simplex preservation: if `0 < W` and every raw slice `x i` is a finite probability
distribution on `S`, then every Moving Average slice `smoothedShareTrajectory W x t` is a finite
probability distribution on `S`. -/
theorem isProbDist_smoothedShareTrajectory {W L : ℕ} {S : Type*} [Fintype S] (hW : 0 < W)
    {x : Fin (L + W) → S → ℝ} (hx : ∀ i, ProbabilityTheory.IsProbDist (x i))
    (t : Fin (L + 1)) :
    ProbabilityTheory.IsProbDist (smoothedShareTrajectory W x t) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ ?_, sum_smoothedShareTrajectory hW (fun i ↦ (hx i).sum_eq_one) t⟩
  rw [smoothedShareTrajectory_apply]
  exact movingAverage_nonneg W (fun i ↦ (hx i).nonneg s) t

/-- Every coordinate of a smoothed probability-simplex trajectory lies in `[0, 1]`. -/
theorem smoothedShareTrajectory_mem_Icc {W L : ℕ} {S : Type*} [Fintype S] (hW : 0 < W)
    {x : Fin (L + W) → S → ℝ} (hx : ∀ i, ProbabilityTheory.IsProbDist (x i))
    (t : Fin (L + 1)) (s : S) :
    smoothedShareTrajectory W x t s ∈ Set.Icc 0 1 :=
  (isProbDist_smoothedShareTrajectory hW hx t).mem_Icc s

end SimplexPreservation

section DynamicRangeContraction

/-- Dynamic-range contraction: for any positive window width (`[NeZero W]`), Moving Average
smoothing never increases `NumericalAnalysis.gridRange`. -/
theorem gridRange_movingAverage_le {W L : ℕ} [NeZero W] (u : Fin (L + W) → ℝ) :
    NumericalAnalysis.gridRange (movingAverage W u) ≤ NumericalAnalysis.gridRange u := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (NeZero.pos W)
  refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun t₁ t₂ ↦ ?_
  rw [movingAverage_apply, movingAverage_apply, ← sub_div, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j : Fin W, (u ⟨t₁.val + j.val, by omega⟩ - u ⟨t₂.val + j.val, by omega⟩) ≤
        (W : ℝ) * NumericalAnalysis.gridRange u := by
    calc ∑ j : Fin W, (u ⟨t₁.val + j.val, by omega⟩ - u ⟨t₂.val + j.val, by omega⟩)
        ≤ ∑ _j : Fin W, NumericalAnalysis.gridRange u :=
          Finset.sum_le_sum fun j _ ↦ NumericalAnalysis.sub_le_gridRange u _ _
      _ = (W : ℝ) * NumericalAnalysis.gridRange u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_le_iff₀ hW_pos).mpr (by linarith)

/-- Unit single-spike series on `Fin (L + W)` taking value `1` at `i₀` and `0` elsewhere. -/
def spikeSeries (L W : ℕ) (i₀ : Fin (L + W)) (i : Fin (L + W)) : ℝ :=
  if i = i₀ then 1 else 0

/-- Definitional expansion of `spikeSeries`. -/
theorem spikeSeries_def (L W : ℕ) (i₀ : Fin (L + W)) :
    spikeSeries L W i₀ = fun i ↦ if i = i₀ then 1 else 0 :=
  rfl

@[simp, grind =]
theorem spikeSeries_self (L W : ℕ) (i₀ : Fin (L + W)) :
    spikeSeries L W i₀ i₀ = 1 := by
  simp [spikeSeries_def]

theorem spikeSeries_of_ne (L W : ℕ) {i₀ i : Fin (L + W)} (h : i ≠ i₀) :
    spikeSeries L W i₀ i = 0 := by
  simp [spikeSeries_def, h]

/-- Closed-form Moving Average of `spikeSeries L W i₀`: equal to `1 / W` on windows containing `i₀`
and `0` on windows missing `i₀`. -/
theorem movingAverage_spikeSeries {W L : ℕ} (hW : 0 < W) (i₀ : Fin (L + W)) (t : Fin (L + 1)) :
    movingAverage W (spikeSeries L W i₀) t =
      if t.val ≤ i₀.val ∧ i₀.val < t.val + W then 1 / (W : ℝ) else 0 := by
  rw [movingAverage_eq_of_single_outlier hW (c := 0) (fun i hi ↦ spikeSeries_of_ne L W hi) t,
    spikeSeries_self, zero_add, sub_zero]

/-- On any grid of length `2 ≤ L + W`, `spikeSeries L W i₀` has dynamic range equal to `1`. -/
theorem gridRange_spikeSeries {W L : ℕ} [NeZero W] (hW : 2 ≤ W) (i₀ : Fin (L + W)) :
    NumericalAnalysis.gridRange (spikeSeries L W i₀) = 1 := by
  apply le_antisymm
  · refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun i j ↦ ?_
    simp only [spikeSeries_def]
    split_ifs <;> norm_num
  · let i₁ : Fin (L + W) := ⟨if i₀.val = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hi₁ : i₁ ≠ i₀ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [i₁] at hval
      split_ifs at hval <;> omega
    have hsub := NumericalAnalysis.sub_le_gridRange (spikeSeries L W i₀) i₀ i₁
    rwa [spikeSeries_self, spikeSeries_of_ne L W hi₁, sub_zero] at hsub

/-- Universal dynamic-range contraction of `spikeSeries`: for `2 ≤ W`, the raw spike series has
range `1`, while its Moving Average has range at most `1 / W < 1`. -/
theorem gridRange_movingAverage_spike_le {W L : ℕ} [NeZero W] (hW : 2 ≤ W) (i₀ : Fin (L + W)) :
    NumericalAnalysis.gridRange (spikeSeries L W i₀) = 1 ∧
      NumericalAnalysis.gridRange (movingAverage W (spikeSeries L W i₀)) ≤ 1 / (W : ℝ) ∧
      1 / (W : ℝ) < 1 := by
  have hW_pos : 0 < W := by omega
  have hW_real_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos
  have hW_gt_one : (1 : ℝ) < (W : ℝ) := by exact_mod_cast (show 1 < W by omega)
  refine ⟨gridRange_spikeSeries hW i₀, ?_, div_lt_one hW_real_pos |>.mpr hW_gt_one⟩
  refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun t₁ t₂ ↦ ?_
  rw [movingAverage_spikeSeries hW_pos i₀ t₁, movingAverage_spikeSeries hW_pos i₀ t₂]
  split_ifs <;> linarith [div_nonneg zero_le_one hW_real_pos.le]

/-- Exact dynamic-range contraction of `spikeSeries` whenever at least one window misses `i₀`
(`i₀.val < L ∨ W ≤ i₀.val`): the raw spike series has range `1`, while its Moving Average has
exact range `1 / W < 1`. -/
theorem gridRange_movingAverage_spike_eq {W L : ℕ} [NeZero W] (hW : 2 ≤ W) (i₀ : Fin (L + W))
    (hmiss : i₀.val < L ∨ W ≤ i₀.val) :
    NumericalAnalysis.gridRange (spikeSeries L W i₀) = 1 ∧
      NumericalAnalysis.gridRange (movingAverage W (spikeSeries L W i₀)) = 1 / (W : ℝ) ∧
      1 / (W : ℝ) < 1 := by
  obtain ⟨hraw, hle, hlt⟩ := gridRange_movingAverage_spike_le hW i₀
  have hW_pos : 0 < W := by omega
  refine ⟨hraw, le_antisymm hle ?_, hlt⟩
  let tHit : Fin (L + 1) := ⟨min i₀.val L, by omega⟩
  have htHit : movingAverage W (spikeSeries L W i₀) tHit = 1 / (W : ℝ) := by
    rw [movingAverage_spikeSeries hW_pos i₀ tHit, ite_eq_left_iff]
    intro hnot
    exfalso
    apply hnot
    dsimp [tHit]
    omega
  rcases hmiss with hiL | hWi
  · let tMiss : Fin (L + 1) := ⟨L, by omega⟩
    have htMiss : movingAverage W (spikeSeries L W i₀) tMiss = 0 := by
      rw [movingAverage_spikeSeries hW_pos i₀ tMiss, ite_eq_right_iff]
      intro hcond
      exfalso
      dsimp [tMiss] at hcond
      omega
    have hsub :=
      NumericalAnalysis.sub_le_gridRange (movingAverage W (spikeSeries L W i₀)) tHit tMiss
    rwa [htHit, htMiss, sub_zero] at hsub
  · let tMiss : Fin (L + 1) := ⟨0, by omega⟩
    have htMiss : movingAverage W (spikeSeries L W i₀) tMiss = 0 := by
      rw [movingAverage_spikeSeries hW_pos i₀ tMiss, ite_eq_right_iff]
      intro hcond
      exfalso
      dsimp [tMiss] at hcond
      omega
    have hsub :=
      NumericalAnalysis.sub_le_gridRange (movingAverage W (spikeSeries L W i₀)) tHit tMiss
    rwa [htHit, htMiss, sub_zero] at hsub

/-- Whenever `W ≤ L` (including `52`-point series with `W ∈ {4, 5, 7}` and `L ∈ {48, 47, 45}`),
every outlier position `i₀` satisfies `gridRange (movingAverage W (spikeSeries L W i₀)) = 1 / W`. -/
theorem gridRange_movingAverage_spike_eq_of_le {W L : ℕ} [NeZero W] (hW : 2 ≤ W) (hWL : W ≤ L)
    (i₀ : Fin (L + W)) :
    NumericalAnalysis.gridRange (spikeSeries L W i₀) = 1 ∧
      NumericalAnalysis.gridRange (movingAverage W (spikeSeries L W i₀)) = 1 / (W : ℝ) ∧
      1 / (W : ℝ) < 1 :=
  gridRange_movingAverage_spike_eq hW i₀ (by omega)

end DynamicRangeContraction

section TrajectoryRMSE

variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- Multi-topic trajectory root mean square error on `ι × S`, defined as
`NumericalAnalysis.rootMeanSquareError` of the uncurried trajectories. -/
noncomputable def trajectoryRMSE (xHat x : ι → S → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError (Function.uncurry xHat) (Function.uncurry x)

/-- Definitional expansion of `trajectoryRMSE`. -/
theorem trajectoryRMSE_def (xHat x : ι → S → ℝ) :
    trajectoryRMSE xHat x =
      NumericalAnalysis.rootMeanSquareError (Function.uncurry xHat) (Function.uncurry x) :=
  rfl

/-- Nonnegativity of `trajectoryRMSE`. -/
theorem trajectoryRMSE_nonneg (xHat x : ι → S → ℝ) :
    0 ≤ trajectoryRMSE xHat x :=
  NumericalAnalysis.rootMeanSquareError_nonneg _ _

@[simp, grind =]
theorem trajectoryRMSE_self (x : ι → S → ℝ) :
    trajectoryRMSE x x = 0 :=
  NumericalAnalysis.rootMeanSquareError_self _

/-- Symmetry of `trajectoryRMSE`. -/
theorem trajectoryRMSE_comm (xHat x : ι → S → ℝ) :
    trajectoryRMSE xHat x = trajectoryRMSE x xHat :=
  NumericalAnalysis.rootMeanSquareError_comm _ _

/-- Definiteness of `trajectoryRMSE`: it vanishes if and only if the two trajectories are equal. -/
theorem trajectoryRMSE_eq_zero_iff (xHat x : ι → S → ℝ) :
    trajectoryRMSE xHat x = 0 ↔ xHat = x := by
  rw [trajectoryRMSE_def, NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
  exact Function.uncurry_injective.eq_iff

/-- Strict positivity of `trajectoryRMSE` holds if and only if the two trajectories differ. -/
theorem trajectoryRMSE_pos_iff (xHat x : ι → S → ℝ) :
    0 < trajectoryRMSE xHat x ↔ xHat ≠ x := by
  rw [trajectoryRMSE_def, NumericalAnalysis.rootMeanSquareError_pos_iff]
  exact Function.uncurry_injective.ne_iff

/-- Triangle inequality for `trajectoryRMSE`. -/
theorem trajectoryRMSE_triangle (x y z : ι → S → ℝ) :
    trajectoryRMSE x z ≤ trajectoryRMSE x y + trajectoryRMSE y z :=
  NumericalAnalysis.rootMeanSquareError_triangle _ _ _

/-- On probability-simplex trajectories (`∀ t, IsProbDist (xHat t)` and `∀ t, IsProbDist (x t)`),
`trajectoryRMSE xHat x` never exceeds `1`. -/
theorem trajectoryRMSE_le_one_of_isProbDist {xHat x : ι → S → ℝ}
    (hxHat : ∀ t, ProbabilityTheory.IsProbDist (xHat t))
    (hx : ∀ t, ProbabilityTheory.IsProbDist (x t)) :
    trajectoryRMSE xHat x ≤ 1 := by
  rw [trajectoryRMSE_def]
  refine NumericalAnalysis.rootMeanSquareError_le_of_forall_abs_sub_le zero_le_one fun p ↦ ?_
  rcases p with ⟨tp, sp⟩
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair]
  have h1 := (hxHat tp).mem_Icc sp
  have h2 := (hx tp).mem_Icc sp
  rw [Set.mem_Icc] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TrajectoryRMSE

section TrajectoryMean

/-- Every probability-simplex trajectory `x : ι → S → ℝ` over a nonempty finite time grid `ι` has
grid arithmetic mean `1 / |S|` on `ι × S`, independent of the temporal evolution of `x`. -/
theorem meanGridValue_uncurry_of_isProbDist {ι S : Type*} [Fintype ι] [Nonempty ι] [Fintype S]
    {x : ι → S → ℝ} (hx : ∀ t, ProbabilityTheory.IsProbDist (x t)) :
    NumericalAnalysis.meanGridValue (Function.uncurry x) = 1 / (Fintype.card S : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [NumericalAnalysis.meanGridValue_def, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  have hsum : ∑ t : ι, ∑ s : S, Function.uncurry x (t, s) = (Fintype.card ι : ℝ) * 1 := by
    calc ∑ t : ι, ∑ s : S, x t s
        = ∑ _t : ι, (1 : ℝ) := Finset.sum_congr rfl fun t _ ↦ (hx t).sum_eq_one
      _ = (Fintype.card ι : ℝ) * 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  exact mul_div_mul_left 1 (Fintype.card S : ℝ) hcard_pos.ne'

/-- Every 3-topic probability-simplex trajectory over a nonempty finite time grid has arithmetic
grid mean identically equal to `1 / 3`. -/
theorem meanGridValue_uncurry_fin3_of_isProbDist {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → Fin 3 → ℝ} (hx : ∀ t, ProbabilityTheory.IsProbDist (x t)) :
    NumericalAnalysis.meanGridValue (Function.uncurry x) = 1 / 3 := by
  rw [meanGridValue_uncurry_of_isProbDist hx, Fintype.card_fin]
  norm_num

/-- Moving Average smoothing preserves the global arithmetic grid mean `1 / |S|` of any
probability-simplex trajectory. -/
theorem meanGridValue_uncurry_smoothedShareTrajectory {W L : ℕ} [NeZero W] {S : Type*} [Fintype S]
    {x : Fin (L + W) → S → ℝ} (hx : ∀ i, ProbabilityTheory.IsProbDist (x i)) :
    NumericalAnalysis.meanGridValue (Function.uncurry (smoothedShareTrajectory W x)) =
      NumericalAnalysis.meanGridValue (Function.uncurry x) := by
  rw [meanGridValue_uncurry_of_isProbDist (isProbDist_smoothedShareTrajectory (NeZero.pos W) hx),
    meanGridValue_uncurry_of_isProbDist hx]

end TrajectoryMean

section TrajectoryNRMSE

variable {ι S : Type*} [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S]

/-- Multi-topic range-normalized trajectory root mean square error on `ι × S`, defined as
`NumericalAnalysis.normalizedRootMeanSquareError` of the uncurried trajectories. -/
noncomputable def trajectoryNRMSE (xHat x : ι → S → ℝ) : ℝ :=
  NumericalAnalysis.normalizedRootMeanSquareError (Function.uncurry xHat) (Function.uncurry x)

/-- Definitional expansion of `trajectoryNRMSE`. -/
theorem trajectoryNRMSE_def (xHat x : ι → S → ℝ) :
    trajectoryNRMSE xHat x =
      NumericalAnalysis.normalizedRootMeanSquareError
        (Function.uncurry xHat) (Function.uncurry x) :=
  rfl

/-- Nonnegativity of `trajectoryNRMSE`. -/
theorem trajectoryNRMSE_nonneg (xHat x : ι → S → ℝ) :
    0 ≤ trajectoryNRMSE xHat x :=
  NumericalAnalysis.normalizedRootMeanSquareError_nonneg _ _

@[simp, grind =]
theorem trajectoryNRMSE_self (x : ι → S → ℝ) :
    trajectoryNRMSE x x = 0 :=
  NumericalAnalysis.normalizedRootMeanSquareError_self _

/-- On a nonconstant reference trajectory (`0 < gridRange (Function.uncurry x)`),
`trajectoryNRMSE xHat x` vanishes if and only if `xHat = x`. -/
theorem trajectoryNRMSE_eq_zero_iff {xHat x : ι → S → ℝ}
    (hx : 0 < NumericalAnalysis.gridRange (Function.uncurry x)) :
    trajectoryNRMSE xHat x = 0 ↔ xHat = x := by
  rw [trajectoryNRMSE_def, NumericalAnalysis.normalizedRootMeanSquareError_eq_zero_iff hx]
  exact Function.uncurry_injective.eq_iff

/-- Exact recovery of `trajectoryRMSE` as `gridRange (Function.uncurry x) * trajectoryNRMSE xHat x`
when `0 < gridRange (Function.uncurry x)`. -/
theorem trajectoryRMSE_eq_gridRange_mul_trajectoryNRMSE {xHat x : ι → S → ℝ}
    (hx : 0 < NumericalAnalysis.gridRange (Function.uncurry x)) :
    trajectoryRMSE xHat x =
      NumericalAnalysis.gridRange (Function.uncurry x) * trajectoryNRMSE xHat x :=
  NumericalAnalysis.rootMeanSquareError_eq_gridRange_mul_normalizedRootMeanSquareError hx

/-- The global dynamic range `gridRange (Function.uncurry x)` of any probability-simplex trajectory
is bounded above by `1`. -/
theorem gridRange_uncurry_le_one_of_isProbDist {x : ι → S → ℝ}
    (hx : ∀ t, ProbabilityTheory.IsProbDist (x t)) :
    NumericalAnalysis.gridRange (Function.uncurry x) ≤ 1 := by
  refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun p q ↦ ?_
  have hp := (hx p.1).le_one p.2
  have hq := (hx q.1).nonneg q.2
  dsimp [Function.uncurry]
  linarith

end TrajectoryNRMSE

section RangeShrinkageDivergence

/-- Multi-topic dynamic-range contraction: componentwise Moving Average smoothing never increases
the joint time–topic dynamic range `gridRange (Function.uncurry x)`. -/
theorem gridRange_uncurry_smoothedShareTrajectory_le {W L : ℕ} [NeZero W] {S : Type*}
    [Fintype S] [Nonempty S] (x : Fin (L + W) → S → ℝ) :
    NumericalAnalysis.gridRange (Function.uncurry (smoothedShareTrajectory W x)) ≤
      NumericalAnalysis.gridRange (Function.uncurry x) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (NeZero.pos W)
  refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun p q ↦ ?_
  rcases p with ⟨tp, sp⟩
  rcases q with ⟨tq, sq⟩
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    smoothedShareTrajectory_apply, smoothedShareTrajectory_apply,
    movingAverage_apply, movingAverage_apply, ← sub_div, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ j : Fin W, (x ⟨tp.val + j.val, by omega⟩ sp - x ⟨tq.val + j.val, by omega⟩ sq) ≤
        (W : ℝ) * NumericalAnalysis.gridRange (Function.uncurry x) := by
    calc ∑ j : Fin W, (x ⟨tp.val + j.val, by omega⟩ sp - x ⟨tq.val + j.val, by omega⟩ sq)
        ≤ ∑ _j : Fin W, NumericalAnalysis.gridRange (Function.uncurry x) :=
          Finset.sum_le_sum fun j _ ↦ NumericalAnalysis.sub_le_gridRange (Function.uncurry x)
            (⟨tp.val + j.val, by omega⟩, sp) (⟨tq.val + j.val, by omega⟩, sq)
      _ = (W : ℝ) * NumericalAnalysis.gridRange (Function.uncurry x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_le_iff₀ hW_pos).mpr (by linarith)

/-- Exact cross-product criterion comparing `trajectoryNRMSE` across two pairs of nonconstant
reference trajectories. -/
theorem trajectoryNRMSE_lt_iff_of_gridRange_pos
    {ιRaw ιSmooth S : Type*} [Fintype ιRaw] [Nonempty ιRaw] [Fintype ιSmooth] [Nonempty ιSmooth]
    [Fintype S] [Nonempty S] {xHatRaw xRaw : ιRaw → S → ℝ} {xHatSmooth xSmooth : ιSmooth → S → ℝ}
    (hRraw : 0 < NumericalAnalysis.gridRange (Function.uncurry xRaw))
    (hRsmooth : 0 < NumericalAnalysis.gridRange (Function.uncurry xSmooth)) :
    trajectoryNRMSE xHatRaw xRaw < trajectoryNRMSE xHatSmooth xSmooth ↔
      NumericalAnalysis.gridRange (Function.uncurry xSmooth) * trajectoryRMSE xHatRaw xRaw <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) *
          trajectoryRMSE xHatSmooth xSmooth := by
  rw [trajectoryNRMSE_def, trajectoryNRMSE_def,
    NumericalAnalysis.normalizedRootMeanSquareError_def,
    NumericalAnalysis.normalizedRootMeanSquareError_def, ← trajectoryRMSE_def, ← trajectoryRMSE_def,
    div_lt_div_iff₀ hRraw hRsmooth]
  ring_nf

/-- Range-contraction nRMSE divergence theorem: if smoothing reduces `trajectoryRMSE`
(`trajectoryRMSE xHatSmooth xSmooth < trajectoryRMSE xHatRaw xRaw`) while contracting the reference
dynamic range sharply enough that
`gridRange (uncurry xSmooth) * trajectoryRMSE xHatRaw xRaw <
  gridRange (uncurry xRaw) * trajectoryRMSE xHatSmooth xSmooth` (with
`0 < gridRange (uncurry xSmooth)`), then `trajectoryRMSE` strictly decreases, `trajectoryNRMSE`
strictly increases, and the reference dynamic range strictly contracts. -/
theorem trajectoryRMSE_lt_and_trajectoryNRMSE_gt_of_range_contraction
    {ιRaw ιSmooth S : Type*} [Fintype ιRaw] [Nonempty ιRaw] [Fintype ιSmooth] [Nonempty ιSmooth]
    [Fintype S] [Nonempty S] {xHatRaw xRaw : ιRaw → S → ℝ} {xHatSmooth xSmooth : ιSmooth → S → ℝ}
    (hRsmooth : 0 < NumericalAnalysis.gridRange (Function.uncurry xSmooth))
    (hrmse : trajectoryRMSE xHatSmooth xSmooth < trajectoryRMSE xHatRaw xRaw)
    (hcross :
      NumericalAnalysis.gridRange (Function.uncurry xSmooth) * trajectoryRMSE xHatRaw xRaw <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) * trajectoryRMSE xHatSmooth xSmooth) :
    trajectoryRMSE xHatSmooth xSmooth < trajectoryRMSE xHatRaw xRaw ∧
      trajectoryNRMSE xHatRaw xRaw < trajectoryNRMSE xHatSmooth xSmooth ∧
      NumericalAnalysis.gridRange (Function.uncurry xSmooth) <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) := by
  have hEsmooth_nonneg : 0 ≤ trajectoryRMSE xHatSmooth xSmooth := trajectoryRMSE_nonneg _ _
  have hEraw_pos : 0 < trajectoryRMSE xHatRaw xRaw := hEsmooth_nonneg.trans_lt hrmse
  have hprod_pos :
      0 < NumericalAnalysis.gridRange (Function.uncurry xRaw) *
        trajectoryRMSE xHatSmooth xSmooth :=
    (mul_pos hRsmooth hEraw_pos).trans hcross
  have hRraw_nonneg : 0 ≤ NumericalAnalysis.gridRange (Function.uncurry xRaw) :=
    NumericalAnalysis.gridRange_nonneg _
  have hRraw_pos : 0 < NumericalAnalysis.gridRange (Function.uncurry xRaw) := by
    rcases eq_or_lt_of_le hRraw_nonneg with h0 | hpos
    · exfalso
      rw [← h0, zero_mul] at hprod_pos
      exact lt_irrefl 0 hprod_pos
    · exact hpos
  have hnrmse : trajectoryNRMSE xHatRaw xRaw < trajectoryNRMSE xHatSmooth xSmooth :=
    (trajectoryNRMSE_lt_iff_of_gridRange_pos hRraw_pos hRsmooth).mpr hcross
  have hrange_mul :
      NumericalAnalysis.gridRange (Function.uncurry xSmooth) * trajectoryRMSE xHatRaw xRaw <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) * trajectoryRMSE xHatRaw xRaw :=
    hcross.trans (mul_lt_mul_of_pos_left hrmse hRraw_pos)
  have hrange :
      NumericalAnalysis.gridRange (Function.uncurry xSmooth) <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) :=
    lt_of_mul_lt_mul_right hrange_mul hEraw_pos.le
  exact ⟨hrmse, hnrmse, hrange⟩

private noncomputable def witnessObsRaw (t : Fin (1 + 2)) (s : Fin 3) : ℝ :=
  if t = 0 then
    if s = 0 then 1 else 0
  else
    if s = 0 then 1 / 2 else 1 / 4

private noncomputable def witnessSimRaw (_t : Fin (1 + 2)) (s : Fin 3) : ℝ :=
  if s = 0 then 0 else 1 / 2

private lemma isProbDist_witnessObsRaw (t : Fin (1 + 2)) :
    ProbabilityTheory.IsProbDist (witnessObsRaw t) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · dsimp [witnessObsRaw]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    fin_cases t <;> norm_num [witnessObsRaw]

private lemma isProbDist_witnessSimRaw (t : Fin (1 + 2)) :
    ProbabilityTheory.IsProbDist (witnessSimRaw t) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · dsimp [witnessSimRaw]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    norm_num [witnessSimRaw]

private lemma gridRange_witnessObsRaw :
    NumericalAnalysis.gridRange (Function.uncurry witnessObsRaw) = 1 := by
  apply le_antisymm
  · exact gridRange_uncurry_le_one_of_isProbDist isProbDist_witnessObsRaw
  · have hsub := NumericalAnalysis.sub_le_gridRange (Function.uncurry witnessObsRaw) (0, 0) (0, 1)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair] at hsub
    norm_num [witnessObsRaw] at hsub
    exact hsub

private lemma smoothed_witnessObsRaw_eval (t : Fin 2) (s : Fin 3) :
    smoothedShareTrajectory 2 witnessObsRaw t s =
      if t = 0 then
        if s = 0 then 3 / 4 else 1 / 8
      else
        if s = 0 then 1 / 2 else 1 / 4 := by
  rw [smoothedShareTrajectory_apply, movingAverage_apply, Fin.sum_univ_two]
  fin_cases t <;> fin_cases s <;> norm_num [witnessObsRaw]

private lemma smoothed_witnessSimRaw_eval (t : Fin 2) (s : Fin 3) :
    smoothedShareTrajectory 2 witnessSimRaw t s = witnessSimRaw 0 s := by
  rw [smoothedShareTrajectory_apply, movingAverage_apply, Fin.sum_univ_two]
  fin_cases s <;> norm_num [witnessSimRaw]

private lemma gridRange_smoothed_witnessObsRaw :
    NumericalAnalysis.gridRange
      (Function.uncurry (smoothedShareTrajectory 2 witnessObsRaw)) = 5 / 8 := by
  apply le_antisymm
  · refine (NumericalAnalysis.gridRange_le_iff _ _).mpr fun p q ↦ ?_
    rcases p with ⟨tp, sp⟩
    rcases q with ⟨tq, sq⟩
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      smoothed_witnessObsRaw_eval, smoothed_witnessObsRaw_eval]
    fin_cases tp <;> fin_cases sp <;> fin_cases tq <;> fin_cases sq <;> norm_num
  · have hsub := NumericalAnalysis.sub_le_gridRange
      (Function.uncurry (smoothedShareTrajectory 2 witnessObsRaw)) (0, 0) (0, 1)
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      smoothed_witnessObsRaw_eval, smoothed_witnessObsRaw_eval] at hsub
    norm_num at hsub
    exact hsub

private lemma trajectoryRMSE_witness_raw :
    trajectoryRMSE witnessSimRaw witnessObsRaw = 1 / 2 := by
  have hnonneg : 0 ≤ trajectoryRMSE witnessSimRaw witnessObsRaw := trajectoryRMSE_nonneg _ _
  have hsq : trajectoryRMSE witnessSimRaw witnessObsRaw ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [trajectoryRMSE_def, NumericalAnalysis.rootMeanSquareError_sq,
      Fintype.sum_prod_type, Fintype.card_prod]
    simp only [Fintype.card_fin, Function.uncurry_apply_pair]
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num [witnessSimRaw, witnessObsRaw]
  nlinarith

private lemma trajectoryRMSE_witness_smooth_sq :
    trajectoryRMSE
        (smoothedShareTrajectory 2 witnessSimRaw)
        (smoothedShareTrajectory 2 witnessObsRaw) ^ 2 = 13 / 64 := by
  rw [trajectoryRMSE_def, NumericalAnalysis.rootMeanSquareError_sq,
    Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Fintype.card_fin, Function.uncurry_apply_pair,
    smoothed_witnessSimRaw_eval, smoothed_witnessObsRaw_eval]
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_three]
  norm_num [witnessSimRaw]

/-- Explicit 3-topic probability-simplex witness demonstrating that Moving Average smoothing can
simultaneously strictly decrease `trajectoryRMSE` and strictly increase `trajectoryNRMSE` due to
dynamic-range contraction of the observed trajectory. -/
theorem exists_fin3_movingAverage_rmse_decrease_nrmse_increase :
    ∃ xHatRaw xRaw : Fin (1 + 2) → Fin 3 → ℝ,
      (∀ t, ProbabilityTheory.IsProbDist (xHatRaw t)) ∧
      (∀ t, ProbabilityTheory.IsProbDist (xRaw t)) ∧
      0 < NumericalAnalysis.gridRange
        (Function.uncurry (smoothedShareTrajectory 2 xRaw)) ∧
      trajectoryRMSE
          (smoothedShareTrajectory 2 xHatRaw) (smoothedShareTrajectory 2 xRaw) <
        trajectoryRMSE xHatRaw xRaw ∧
      trajectoryNRMSE xHatRaw xRaw <
        trajectoryNRMSE
          (smoothedShareTrajectory 2 xHatRaw) (smoothedShareTrajectory 2 xRaw) ∧
      NumericalAnalysis.gridRange
          (Function.uncurry (smoothedShareTrajectory 2 xRaw)) <
        NumericalAnalysis.gridRange (Function.uncurry xRaw) := by
  refine ⟨witnessSimRaw, witnessObsRaw, isProbDist_witnessSimRaw, isProbDist_witnessObsRaw,
    ?_, ?_⟩
  · rw [gridRange_smoothed_witnessObsRaw]
    norm_num
  · have hRsmooth :
        0 < NumericalAnalysis.gridRange
          (Function.uncurry (smoothedShareTrajectory 2 witnessObsRaw)) := by
      rw [gridRange_smoothed_witnessObsRaw]
      norm_num
    have hEsmooth_nonneg :
        0 ≤ trajectoryRMSE
          (smoothedShareTrajectory 2 witnessSimRaw)
          (smoothedShareTrajectory 2 witnessObsRaw) :=
      trajectoryRMSE_nonneg _ _
    have hrmse :
        trajectoryRMSE
          (smoothedShareTrajectory 2 witnessSimRaw)
          (smoothedShareTrajectory 2 witnessObsRaw) <
          trajectoryRMSE witnessSimRaw witnessObsRaw := by
      rw [trajectoryRMSE_witness_raw]
      have hsq :
          trajectoryRMSE
            (smoothedShareTrajectory 2 witnessSimRaw)
            (smoothedShareTrajectory 2 witnessObsRaw) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [trajectoryRMSE_witness_smooth_sq]
        norm_num
      nlinarith
    have hcross :
        NumericalAnalysis.gridRange
            (Function.uncurry (smoothedShareTrajectory 2 witnessObsRaw)) *
          trajectoryRMSE witnessSimRaw witnessObsRaw <
        NumericalAnalysis.gridRange (Function.uncurry witnessObsRaw) *
          trajectoryRMSE
            (smoothedShareTrajectory 2 witnessSimRaw)
            (smoothedShareTrajectory 2 witnessObsRaw) := by
      rw [gridRange_smoothed_witnessObsRaw, trajectoryRMSE_witness_raw,
        gridRange_witnessObsRaw, one_mul]
      have hsq :
          (5 / 8 * (1 / 2) : ℝ) ^ 2 <
            trajectoryRMSE
              (smoothedShareTrajectory 2 witnessSimRaw)
              (smoothedShareTrajectory 2 witnessObsRaw) ^ 2 := by
        rw [trajectoryRMSE_witness_smooth_sq]
        norm_num
      nlinarith
    exact trajectoryRMSE_lt_and_trajectoryNRMSE_gt_of_range_contraction hRsmooth hrmse hcross

end RangeShrinkageDivergence

end Papers.arxiv_2608_20996
