module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José G. Llorente, Artur Nicolau, "The Law
   of the iterated logaritm for smooth functions", arXiv:2605.20018,
   https://arxiv.org/abs/2605.20018. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20018.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 2 Preliminary Estimates and Green Identity on Cubes

This module formalizes Section 2 (`main.tex`, lines 212–227, 293–299, 359–556) of
Llorente and Nicolau (*The Law of the Iterated Logarithm for smooth functions*,
`arXiv:2605.20018`), establishing:

* The dyadic doubling bound `(1.5)` (`hasDoublingBound_of_integralAverageBound`) from the
  integral average condition `(1.4)` and monotonicity `(1.2)`.
* Lemma 2.1 (`Psiprop`): lower logarithmic bound, blow-up as $y \to 0^+$, pointwise square bound,
  dyadic doubling of $\Psi$, and dyadic sum bound.
* Lemma 2.2 (`mainlem`): explicit coordinate Green's identity `(2.3)` and vertical variation
  estimate `(2.4)` for `cubeAvgT`.
* Corollary 2.1 (`cor2.1`): existence of the boundary limit `cubeLimitT` and additivity over
  dyadic subcubes.
* Corollary 2.2 (`corver`): oscillation bounds for `cubeAvgT` and `cubeLimitT` in terms of
  $\psi(l)$.
* Lemma 2.3 (`lemhor`): horizontal oscillation estimates for `operatorT` in
  $\mathcal{B}_{\psi,\varepsilon}$ and in $\mathcal{K}_{\psi,\eta}$ (Remark 1).
* Lemma 2.4 (`matlemcor`) and Corollary 2.3 (`corTQ`): combined space-scale comparison between
  cube averages/limits and `operatorT`, and adjacent-cube oscillation bounds.
-/

public section

namespace Papers.arxiv_2605_20018

open InnerProductSpace MeasureTheory Set Filter
open scoped InnerProductSpace Laplacian Topology Interval

/-! ### Doubling Estimate (1.5) and Square Function Properties (Lemma 2.1) -/

/-- Dyadic doubling estimate `(1.5)`: if $\psi : (0, 1] \to (0, \infty)$ is non-increasing and
satisfies $\frac{1}{y} \int_0^y \psi(t) \, dt \leq A \psi(y)$, then
$\psi(y / 2) \leq 2 A \psi(y)$ for all $y \in (0, 1]$. -/
theorem hasDoublingBound_of_integralAverageBound {ψ : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A) :
    HasDoublingBound ψ A := by
  rw [hasDoublingBound_iff]
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  rcases (hasIntegralAverageBound_iff ψ A).mp hA with ⟨_, hA_avg⟩
  intro y hy
  have hy0 : 0 < y := hy.1
  have hhy_mem : y / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
  have hint0y : IntervalIntegrable ψ volume 0 y := (hA_avg y hy).1
  have hhy_uIcc : y / 2 ∈ [[(0 : ℝ), y]] := by
    rw [uIcc_of_le hy0.le]
    exact ⟨by linarith, by linarith⟩
  have hint0h : IntervalIntegrable ψ volume 0 (y / 2) :=
    hint0y.mono_set (uIcc_subset_uIcc_left hhy_uIcc)
  have hint_half : IntervalIntegrable ψ volume (y / 2) y :=
    hint0y.mono_set (uIcc_subset_uIcc_right hhy_uIcc)
  have hmono : ∫ t in (0 : ℝ)..(y / 2), ψ (y / 2) ≤ ∫ t in (0 : ℝ)..(y / 2), ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hint0h.1 measurableSet_Ioc ?_
    intro t ht
    have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hy.2]⟩
    exact hψ_anti ht_mem hhy_mem ht.2
  have hconst : ∫ t in (0 : ℝ)..(y / 2), ψ (y / 2) = (y / 2) * ψ (y / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hnonneg : 0 ≤ ∫ t in (y / 2)..y, ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro t ht
    exact (hψ_pos t ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩).le
  have hsplit : ∫ t in (0 : ℝ)..y, ψ t =
      (∫ t in (0 : ℝ)..(y / 2), ψ t) + ∫ t in (y / 2)..y, ψ t :=
    (intervalIntegral.integral_add_adjacent_intervals hint0h hint_half).symm
  have havg : (1 / y) * ∫ t in (0 : ℝ)..y, ψ t ≤ A * ψ y := (hA_avg y hy).2
  have h_le : (y / 2) * ψ (y / 2) ≤ y * (A * ψ y) := by
    calc (y / 2) * ψ (y / 2)
        = ∫ t in (0 : ℝ)..(y / 2), ψ (y / 2) := hconst.symm
      _ ≤ ∫ t in (0 : ℝ)..(y / 2), ψ t := hmono
      _ ≤ (∫ t in (0 : ℝ)..(y / 2), ψ t) + ∫ t in (y / 2)..y, ψ t := le_add_of_nonneg_right hnonneg
      _ = ∫ t in (0 : ℝ)..y, ψ t := hsplit.symm
      _ = y * ((1 / y) * ∫ t in (0 : ℝ)..y, ψ t) := by field_simp
      _ ≤ y * (A * ψ y) := mul_le_mul_of_nonneg_left havg hy0.le
  nlinarith

private lemma intervalIntegrable_sq_div_self {ψ : ℝ → ℝ} (hψ : IsNonincreasingGauge ψ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume a b := by
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  have h1 : IntervalIntegrable (fun t ↦ ψ t ^ 2) volume a b := by
    refine AntitoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hx' : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hx.1, le_trans hx.2 hb⟩
    have hy' : y ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hy.1, le_trans hy.2 hb⟩
    exact pow_le_pow_left₀ (hψ_pos y hy').le (hψ_anti hx' hy' hxy) 2
  have h2 : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[a, b]] := by
    rw [uIcc_of_le hab]
    exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ha ht.1)
  simpa [div_eq_mul_inv, mul_comm] using h1.continuousOn_smul h2

/-- Lemma 2.1(a), first part: for non-increasing $\psi : (0, 1] \to (0, \infty)$ and
$0 < y \leq 1$, $\Psi(y) \geq \psi(1)^2 \log(1 / y)$. -/
theorem squareFunctionPsi_ge_mul_log {ψ : ℝ → ℝ} (hψ : IsNonincreasingGauge ψ)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    ψ 1 ^ 2 * Real.log (1 / y) ≤ squareFunctionPsi ψ y := by
  rw [squareFunctionPsi_def]
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hint_rhs : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume y 1 :=
    intervalIntegrable_sq_div_self hψ hy0 hy1 le_rfl
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ ψ 1 ^ 2 * t⁻¹) volume y 1 := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[y, 1]] := by
      rw [uIcc_of_le hy1]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hy0 ht.1)
    exact hinv.intervalIntegrable.const_mul (ψ 1 ^ 2)
  have hmono : ∫ t in y..1, ψ 1 ^ 2 * t⁻¹ ≤ ∫ t in y..1, ψ t ^ 2 / t := by
    refine intervalIntegral.integral_mono_on hy1 hint_lhs hint_rhs ?_
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hy0 ht.1, ht.2⟩
    have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hψ_le : ψ 1 ≤ ψ t := hψ_anti ht' h1 ht.2
    have hsq_le : ψ 1 ^ 2 ≤ ψ t ^ 2 := pow_le_pow_left₀ (hψ_pos 1 h1).le hψ_le 2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (lt_of_lt_of_le hy0 ht.1).le)
  have heval : ∫ t in y..1, ψ 1 ^ 2 * t⁻¹ = ψ 1 ^ 2 * Real.log (1 / y) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy0 zero_lt_one]
  exact heval ▸ hmono

/-- Lemma 2.1(a), second part: $\Psi(y) \to +\infty$ as $y \to 0^+$. -/
theorem tendsto_squareFunctionPsi_atTop {ψ : ℝ → ℝ} (hψ : IsNonincreasingGauge ψ) :
    Tendsto (squareFunctionPsi ψ) (𝓝[>] 0) atTop := by
  have hψ_pos := ((isNonincreasingGauge_iff ψ).mp hψ).1
  have hpos : 0 < ψ 1 ^ 2 := sq_pos_of_pos (hψ_pos 1 ⟨zero_lt_one, le_rfl⟩)
  have hlog : Tendsto (fun y : ℝ ↦ ψ 1 ^ 2 * Real.log (1 / y)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.log y⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun y : ℝ ↦ Real.log (1 / y)) (𝓝[>] 0) atTop := by
      simpa [one_div] using h1
    exact h2.const_mul_atTop hpos
  refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
  exact squareFunctionPsi_ge_mul_log hψ hy

/-- Lemma 2.1(b): if $\psi$ satisfies `(1.2)` and `(1.4)`, then
$\Psi(y) \geq \frac{\log 2}{4 A^2} \psi(y)^2$ for all $0 < y \leq 1/2$. -/
theorem squareFunctionPsi_ge_const_mul_sq {ψ : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    (Real.log 2 / (4 * A ^ 2)) * ψ y ^ 2 ≤ squareFunctionPsi ψ y := by
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  rcases (hasIntegralAverageBound_iff ψ A).mp hA with ⟨hA_pos, _⟩
  have hy0 : 0 < y := hy.1
  have hyhalf : y ≤ 1 / 2 := hy.2
  have h2y1 : 2 * y ≤ 1 := by linarith
  have h2y_mem : 2 * y ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, h2y1⟩
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, by linarith⟩
  have hint_y2y : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume y (2 * y) :=
    intervalIntegrable_sq_div_self hψ hy0 (by linarith) h2y1
  have hint_2y1 : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume (2 * y) 1 :=
    intervalIntegrable_sq_div_self hψ (by linarith) h2y1 le_rfl
  have hsplit : squareFunctionPsi ψ y =
      (∫ t in y..(2 * y), ψ t ^ 2 / t) + ∫ t in (2 * y)..1, ψ t ^ 2 / t := by
    rw [squareFunctionPsi_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_y2y hint_2y1).symm
  have hnonneg_tail : 0 ≤ ∫ t in (2 * y)..1, ψ t ^ 2 / t := by
    refine intervalIntegral.integral_nonneg h2y1 ?_
    intro t ht
    exact div_nonneg (sq_nonneg _) (lt_of_lt_of_le (by linarith) ht.1).le
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ ψ (2 * y) ^ 2 * t⁻¹) volume y (2 * y) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[y, 2 * y]] := by
      rw [uIcc_of_le (by linarith)]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hy0 ht.1)
    exact hinv.intervalIntegrable.const_mul (ψ (2 * y) ^ 2)
  have hmono : ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ ≤ ∫ t in y..(2 * y), ψ t ^ 2 / t := by
    refine intervalIntegral.integral_mono_on (by linarith) hinv_int hint_y2y ?_
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hy0 ht.1, le_trans ht.2 h2y1⟩
    have hψ_le : ψ (2 * y) ≤ ψ t := hψ_anti ht' h2y_mem ht.2
    have hsq_le : ψ (2 * y) ^ 2 ≤ ψ t ^ 2 :=
      pow_le_pow_left₀ (hψ_pos (2 * y) h2y_mem).le hψ_le 2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (lt_of_lt_of_le hy0 ht.1).le)
  have hlog2 : ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ = Real.log 2 * ψ (2 * y) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy0 (by linarith)]
    have hdiv : (2 * y) / y = 2 := by field_simp
    rw [hdiv, mul_comm]
  have hdoub : ψ y ≤ 2 * A * ψ (2 * y) := by
    have hd := (hasDoublingBound_iff ψ A).mp
      (hasDoublingBound_of_integralAverageBound hψ hA) (2 * y) h2y_mem
    have h2y_div : (2 * y) / 2 = y := by ring
    rwa [h2y_div] at hd
  have hsq_doub : ψ y ^ 2 ≤ 4 * A ^ 2 * ψ (2 * y) ^ 2 := by
    have h1 : ψ y ^ 2 ≤ (2 * A * ψ (2 * y)) ^ 2 :=
      pow_le_pow_left₀ (hψ_pos y hy_mem).le hdoub 2
    nlinarith
  have hA2_pos : 0 < 4 * A ^ 2 := by positivity
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  calc (Real.log 2 / (4 * A ^ 2)) * ψ y ^ 2
      ≤ (Real.log 2 / (4 * A ^ 2)) * (4 * A ^ 2 * ψ (2 * y) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq_doub (div_nonneg hlog2_pos hA2_pos.le)
    _ = Real.log 2 * ψ (2 * y) ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hA2_pos.ne']
    _ = ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ := hlog2.symm
    _ ≤ ∫ t in y..(2 * y), ψ t ^ 2 / t := hmono
    _ ≤ (∫ t in y..(2 * y), ψ t ^ 2 / t) + ∫ t in (2 * y)..1, ψ t ^ 2 / t :=
        le_add_of_nonneg_right hnonneg_tail
    _ = squareFunctionPsi ψ y := hsplit.symm

/-- Lemma 2.1(c): if $\psi$ satisfies `(1.2)` and `(1.4)`, then $\Psi$ satisfies the doubling
bound $\Psi(y / 2) \leq (1 + 16 A^4) \Psi(y)$ for all $0 < y \leq 1/2$. -/
theorem squareFunctionPsi_doubling {ψ : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    squareFunctionPsi ψ (y / 2) ≤ (1 + 16 * A ^ 4) * squareFunctionPsi ψ y := by
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  rcases (hasIntegralAverageBound_iff ψ A).mp hA with ⟨hA_pos, _⟩
  have hy0 : 0 < y := hy.1
  have hyhalf : y ≤ 1 / 2 := hy.2
  have h2y1 : 2 * y ≤ 1 := by linarith
  have hy_mem : y ∈ Ioc (0 : ℝ) 1 := ⟨hy0, by linarith⟩
  have h2y_mem : 2 * y ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, h2y1⟩
  have hyh_mem : y / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hint_hy : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume (y / 2) y :=
    intervalIntegrable_sq_div_self hψ (by linarith) (by linarith) hy_mem.2
  have hint_y1 : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume y 1 :=
    intervalIntegrable_sq_div_self hψ hy0 hy_mem.2 le_rfl
  have hsplit : squareFunctionPsi ψ (y / 2) =
      (∫ t in (y / 2)..y, ψ t ^ 2 / t) + squareFunctionPsi ψ y := by
    rw [squareFunctionPsi_def, squareFunctionPsi_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint_hy hint_y1).symm
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ ψ (y / 2) ^ 2 * t⁻¹) volume (y / 2) y := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[y / 2, y]] := by
      rw [uIcc_of_le (by linarith)]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le (by linarith) ht.1)
    exact hinv.intervalIntegrable.const_mul (ψ (y / 2) ^ 2)
  have hmono_hy : ∫ t in (y / 2)..y, ψ t ^ 2 / t ≤ ∫ t in (y / 2)..y, ψ (y / 2) ^ 2 * t⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_hy hinv_int ?_
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by linarith) ht.1, le_trans ht.2 hy_mem.2⟩
    have hψ_le : ψ t ≤ ψ (y / 2) := hψ_anti hyh_mem ht' ht.1
    have hsq_le : ψ t ^ 2 ≤ ψ (y / 2) ^ 2 := pow_le_pow_left₀ (hψ_pos t ht').le hψ_le 2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (lt_of_lt_of_le (by linarith) ht.1).le)
  have hlog2_hy : ∫ t in (y / 2)..y, ψ (y / 2) ^ 2 * t⁻¹ = Real.log 2 * ψ (y / 2) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) hy0]
    have hdiv : y / (y / 2) = 2 := by field_simp
    rw [hdiv, mul_comm]
  have hd_full := (hasDoublingBound_iff ψ A).mp (hasDoublingBound_of_integralAverageBound hψ hA)
  have hd1 : ψ (y / 2) ≤ 2 * A * ψ y := hd_full y hy_mem
  have hd2 : ψ y ≤ 2 * A * ψ (2 * y) := by
    have h := hd_full (2 * y) h2y_mem
    have h2y_div : (2 * y) / 2 = y := by ring
    rwa [h2y_div] at h
  have hdoub4 : ψ (y / 2) ≤ 4 * A ^ 2 * ψ (2 * y) := by
    calc ψ (y / 2)
        ≤ 2 * A * ψ y := hd1
      _ ≤ 2 * A * (2 * A * ψ (2 * y)) := mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = 4 * A ^ 2 * ψ (2 * y) := by ring
  have hsq4 : ψ (y / 2) ^ 2 ≤ 16 * A ^ 4 * ψ (2 * y) ^ 2 := by
    have h := pow_le_pow_left₀ (hψ_pos (y / 2) hyh_mem).le hdoub4 2
    nlinarith
  have hhint_y2y : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume y (2 * y) :=
    intervalIntegrable_sq_div_self hψ hy0 (by linarith) h2y1
  have hhint_2y1 : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume (2 * y) 1 :=
    intervalIntegrable_sq_div_self hψ (by linarith) h2y1 le_rfl
  have hinv_y2y : IntervalIntegrable (fun t : ℝ ↦ ψ (2 * y) ^ 2 * t⁻¹) volume y (2 * y) := by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[y, 2 * y]] := by
      rw [uIcc_of_le (by linarith)]
      exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le hy0 ht.1)
    exact hinv.intervalIntegrable.const_mul (ψ (2 * y) ^ 2)
  have hmono_y2y : ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ ≤ ∫ t in y..(2 * y), ψ t ^ 2 / t := by
    refine intervalIntegral.integral_mono_on (by linarith) hinv_y2y hhint_y2y ?_
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hy0 ht.1, le_trans ht.2 h2y1⟩
    have hψ_le : ψ (2 * y) ≤ ψ t := hψ_anti ht' h2y_mem ht.2
    have hsq_le : ψ (2 * y) ^ 2 ≤ ψ t ^ 2 :=
      pow_le_pow_left₀ (hψ_pos (2 * y) h2y_mem).le hψ_le 2
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (lt_of_lt_of_le hy0 ht.1).le)
  have hlog2_y2y : ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ = Real.log 2 * ψ (2 * y) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hy0 (by linarith)]
    have hdiv : (2 * y) / y = 2 := by field_simp
    rw [hdiv, mul_comm]
  have hnonneg_tail : 0 ≤ ∫ t in (2 * y)..1, ψ t ^ 2 / t := by
    refine intervalIntegral.integral_nonneg h2y1 ?_
    intro t ht
    exact div_nonneg (sq_nonneg _) (lt_of_lt_of_le (by linarith) ht.1).le
  have hPsi_y_eq : squareFunctionPsi ψ y =
      (∫ t in y..(2 * y), ψ t ^ 2 / t) + ∫ t in (2 * y)..1, ψ t ^ 2 / t := by
    rw [squareFunctionPsi_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hhint_y2y hhint_2y1).symm
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hfirst_le : ∫ t in (y / 2)..y, ψ t ^ 2 / t ≤ 16 * A ^ 4 * squareFunctionPsi ψ y := by
    calc ∫ t in (y / 2)..y, ψ t ^ 2 / t
        ≤ ∫ t in (y / 2)..y, ψ (y / 2) ^ 2 * t⁻¹ := hmono_hy
      _ = Real.log 2 * ψ (y / 2) ^ 2 := hlog2_hy
      _ ≤ Real.log 2 * (16 * A ^ 4 * ψ (2 * y) ^ 2) := mul_le_mul_of_nonneg_left hsq4 hlog2_pos
      _ = 16 * A ^ 4 * (Real.log 2 * ψ (2 * y) ^ 2) := by ring
      _ = 16 * A ^ 4 * ∫ t in y..(2 * y), ψ (2 * y) ^ 2 * t⁻¹ := by rw [hlog2_y2y]
      _ ≤ 16 * A ^ 4 * ∫ t in y..(2 * y), ψ t ^ 2 / t :=
          mul_le_mul_of_nonneg_left hmono_y2y (by positivity)
      _ ≤ 16 * A ^ 4 * ((∫ t in y..(2 * y), ψ t ^ 2 / t) + ∫ t in (2 * y)..1, ψ t ^ 2 / t) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg_tail) (by positivity)
      _ = 16 * A ^ 4 * squareFunctionPsi ψ y := by rw [hPsi_y_eq]
  linarith

/-- Dyadic sum estimate: for $n \geq 1$,
$\sum_{k=1}^n \psi(2^{-k})^2 \leq \frac{4 A^2}{\log 2} \Psi(2^{-n})$. -/
theorem sum_sq_dyadic_le_const_mul_squareFunctionPsi {ψ : ℝ → ℝ} {A : ℝ}
    (hψ : IsNonincreasingGauge ψ) (hA : HasIntegralAverageBound ψ A)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤
      (4 * A ^ 2 / Real.log 2) * squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ n) := by
  rcases (isNonincreasingGauge_iff ψ).mp hψ with ⟨hψ_pos, hψ_anti⟩
  rcases (hasIntegralAverageBound_iff ψ A).mp hA with ⟨hA_pos, _⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ψ ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤
        (4 * A ^ 2 / Real.log 2) * ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), ψ t ^ 2 / t := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    set a : ℝ := (2 : ℝ)⁻¹ ^ (m + 1)
    set b : ℝ := (2 : ℝ)⁻¹ ^ m
    have ha0 : 0 < a := by positivity
    have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hab : a ≤ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
    have hb_mem : b ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, hb1⟩
    have ha_mem : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, le_trans hab hb1⟩
    have hdoub : ψ a ≤ 2 * A * ψ b := by
      have hd := (hasDoublingBound_iff ψ A).mp
        (hasDoublingBound_of_integralAverageBound hψ hA) b hb_mem
      have hb_div : b / 2 = a := by
        simp only [a, b, pow_succ]
        ring
      rwa [hb_div] at hd
    have hsq_doub : ψ a ^ 2 ≤ 4 * A ^ 2 * ψ b ^ 2 := by
      have h := pow_le_pow_left₀ (hψ_pos a ha_mem).le hdoub 2
      nlinarith
    have hint : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume a b :=
      intervalIntegrable_sq_div_self hψ ha0 hab hb1
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ ψ b ^ 2 * t⁻¹) volume a b := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) [[a, b]] := by
        rw [uIcc_of_le hab]
        exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ha0 ht.1)
      exact hinv.intervalIntegrable.const_mul (ψ b ^ 2)
    have hmono : ∫ t in a..b, ψ b ^ 2 * t⁻¹ ≤ ∫ t in a..b, ψ t ^ 2 / t := by
      refine intervalIntegral.integral_mono_on hab hinv_int hint ?_
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 ht.1, le_trans ht.2 hb1⟩
      have hψ_le : ψ b ≤ ψ t := hψ_anti ht' hb_mem ht.2
      have hsq_le : ψ b ^ 2 ≤ ψ t ^ 2 := pow_le_pow_left₀ (hψ_pos b hb_mem).le hψ_le 2
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hsq_le (inv_nonneg.mpr (lt_of_lt_of_le ha0 ht.1).le)
    have hlog2 : ∫ t in a..b, ψ b ^ 2 * t⁻¹ = Real.log 2 * ψ b ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by positivity)]
      have hdiv : b / a = 2 := by
        simp only [a, b, pow_succ]
        field_simp
      rw [hdiv, mul_comm]
    calc ψ a ^ 2
        ≤ 4 * A ^ 2 * ψ b ^ 2 := hsq_doub
      _ = (4 * A ^ 2 / Real.log 2) * (Real.log 2 * ψ b ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne']
      _ = (4 * A ^ 2 / Real.log 2) * ∫ t in a..b, ψ b ^ 2 * t⁻¹ := by rw [hlog2]
      _ ≤ (4 * A ^ 2 / Real.log 2) * ∫ t in a..b, ψ t ^ 2 / t :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, ψ ((2 : ℝ)⁻¹ ^ k) ^ 2 ≤
      (4 * A ^ 2 / Real.log 2) *
        ∑ k ∈ Finset.Icc 1 n, ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), ψ t ^ 2 / t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htelescope : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, ∫ t in ((2 : ℝ)⁻¹ ^ k)..((2 : ℝ)⁻¹ ^ (k - 1)), ψ t ^ 2 / t =
        squareFunctionPsi ψ ((2 : ℝ)⁻¹ ^ m) := by
    intro m hm
    rw [squareFunctionPsi_def]
    induction m, hm using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
      simp only [Nat.succ_sub_one]
      have ha0 : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have hab : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      have hbk : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hint1 : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume
          ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) :=
        intervalIntegrable_sq_div_self hψ ha0 hab hbk
      have hint2 : IntervalIntegrable (fun t ↦ ψ t ^ 2 / t) volume ((2 : ℝ)⁻¹ ^ k) 1 :=
        intervalIntegrable_sq_div_self hψ (by positivity) hbk le_rfl
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  exact hsum_le.trans_eq (congrArg _ (htelescope n hn))

end Papers.arxiv_2605_20018
