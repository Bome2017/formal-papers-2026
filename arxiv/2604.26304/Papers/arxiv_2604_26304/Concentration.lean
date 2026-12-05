module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola and Oscar Peralta,
   "Optimization-Free Concentrated Matrix-Exponentials", arXiv:2604.26304 (v1),
   https://arxiv.org/abs/2604.26304. Original paper copyright (c) 2026 Maria Laura Battagliola
   and Oscar Peralta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.Distributions.MatrixExponential
public import Papers.arxiv_2604_26304.BaseCell
public import Papers.arxiv_2604_26304.Family
public import Papers.arxiv_2604_26304.GeometricDecomp

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Concentration Law and Erlang Comparison for PF-CME Distributions

This module combines the shifted base-cell moment estimates with the geometric cell decomposition
and minimal matrix-exponential order theorem to prove the main concentration law for the
powered-Fejér concentrated matrix-exponential (PF-CME) family `X_m ~ PF-CME_m`:

* Base-cell mean deviation `𝔼[Y_m] = 1 + O(log m / m²)` and variance `Var(Y_m) = Θ(log m / m²)`.
* Order scaling `n_m = Θ(m log m)`, logarithmic scaling `log n_m = Θ(log m)`, and equivalence
  `log m / m² = Θ((log n_m)³ / n_m²)`.
* Full-distribution concentration `𝔼[X_m] = 1 + O(log m / m²)`, `Var(X_m) = Θ(log m / m²)`, and
  `SCV(X_m) = Θ(log m / m²) = Θ((log n_m)³ / n_m²)`.
* Asymptotic superiority over the Erlang baseline `SCV(X_m) = o(1 / n_m)`, eventual strict
  inequality `SCV(X_m) < SCV(Erlang(n_m))`, boundedness of the scaling diagnostics
  `(m² / log m) SCV(X_m)` and `(n_m² / log³ n_m) SCV(X_m)` away from `0` and `∞`, and a
  non-degenerate witness at `m = 2`.

## Main declarations

* `baseCellMassInt_pos`, `pfBaseFirstMomentIntegral_div_pfBaseNormIntegral`,
  `pfBaseSecondMomentIntegral_div_pfBaseNormIntegral`,
  `integral_id_pfBaseCellMeasure_sub_one_eq_ratio`, `variance_id_pfBaseCellMeasure_eq_ratio`:
  algebraic identification of base-cell normalized moment ratios with `baseCellMassInt`,
  `baseCellMom1Int`, and `baseCellMom2Int`.
* `pfBaseCellMeasure_mean_sub_one_isBigO`, `pfBaseCellMeasure_variance_isTheta`: base-cell
  concentration theorem (`\label{thm:base_var}`).
* `pfOrder_isTheta_mul_log`, `log_pfOrder_isTheta_log`,
  `log_div_sq_isTheta_log_cube_div_pfOrder_sq`: asymptotic equivalences relating `m` and `n_m`.
* `pfMeasure_variance_isTheta`, `pfMeasure_mean_sub_one_isBigO`, `pfMeasure_mean_tendsto_one`,
  `scv_pfMeasure_isTheta_log_div_sq`, `scv_pfMeasure_isTheta_log_cube_div_order_sq`,
  `pfMeasure_concentration_law`: main PF-CME concentration law (`\label{thm:main}`).
* `scv_pfMeasure_isLittleO_erlang`, `eventually_scv_pfMeasure_lt_erlang`,
  `exists_scv_pfMeasure_diagnostic_bounds`: Erlang comparison and scaling diagnostics
  (`\label{cor:diagnostic}`).
* `pfMeasure_two_witness`: non-degenerate witness at `m = 2` (`n_2 = 3`).

## Source correspondence

`arXiv:2604.26304v1` (`CME_arxiv_FINAL.tex`):

* `\label{thm:base_var}` — `pfBaseFirstMomentIntegral_div_pfBaseNormIntegral`,
  `pfBaseSecondMomentIntegral_div_pfBaseNormIntegral`, `pfBaseCellMeasure_mean_sub_one_isBigO`,
  `pfBaseCellMeasure_variance_isTheta`.
* `\label{thm:main}` — `pfOrder_isTheta_mul_log`, `log_pfOrder_isTheta_log`,
  `log_div_sq_isTheta_log_cube_div_pfOrder_sq`, `pfMeasure_variance_isTheta`,
  `pfMeasure_mean_sub_one_isBigO`, `pfMeasure_mean_tendsto_one`,
  `scv_pfMeasure_isTheta_log_div_sq`, `scv_pfMeasure_isTheta_log_cube_div_order_sq`,
  `pfMeasure_concentration_law`.
* `\label{cor:diagnostic}` — `scv_pfMeasure_isLittleO_erlang`,
  `eventually_scv_pfMeasure_lt_erlang`, `exists_scv_pfMeasure_diagnostic_bounds`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2604_26304

/-! ### 1. Base-Cell Moment Ratio Identities and Theorem 5 -/

private lemma pfBaseNormIntegral_eq_mul_baseCellMassInt (m : ℕ) :
    pfBaseNormIntegral m = (Real.exp (-1) / pfFreq m) * baseCellMassInt m := by
  rw [baseCellMassInt_def]
  rfl

private lemma pfBaseFirstMomentIntegral_eq_mul_baseCellMom1Int (m : ℕ) :
    pfBaseFirstMomentIntegral m = (Real.exp (-1) / (pfFreq m) ^ 2) * baseCellMom1Int m := by
  rw [baseCellMom1Int_def]
  rfl

private lemma pfBaseSecondMomentIntegral_eq_mul_baseCellMom2Int (m : ℕ) :
    pfBaseSecondMomentIntegral m = (Real.exp (-1) / (pfFreq m) ^ 3) * baseCellMom2Int m := by
  rw [baseCellMom2Int_def]
  rfl

/-- Strict positivity `0 < baseCellMassInt m` for every `2 ≤ m`. -/
theorem baseCellMassInt_pos {m : ℕ} (hm : 2 ≤ m) : 0 < baseCellMassInt m := by
  have hA := pfBaseNormIntegral_pos hm
  rw [pfBaseNormIntegral_eq_mul_baseCellMassInt] at hA
  have hfac : 0 < Real.exp (-1) / pfFreq m := div_pos (Real.exp_pos _) (pfFreq_pos hm)
  exact pos_of_mul_pos_right hA hfac.le

/-- Ratio identity `N_{1,m} / A_m = baseCellMom1Int m / (ω_m * baseCellMassInt m)` for `2 ≤ m`. -/
theorem pfBaseFirstMomentIntegral_div_pfBaseNormIntegral {m : ℕ} (hm : 2 ≤ m) :
    pfBaseFirstMomentIntegral m / pfBaseNormIntegral m =
      baseCellMom1Int m / (pfFreq m * baseCellMassInt m) := by
  rw [pfBaseFirstMomentIntegral_eq_mul_baseCellMom1Int,
    pfBaseNormIntegral_eq_mul_baseCellMassInt]
  have hexp : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
  have hω : pfFreq m ≠ 0 := (pfFreq_pos hm).ne'
  have hmass : baseCellMassInt m ≠ 0 := (baseCellMassInt_pos hm).ne'
  field_simp [hexp, hω, hmass]

/-- Ratio identity `N_{2,m} / A_m = baseCellMom2Int m / (ω_m² * baseCellMassInt m)` for `2 ≤ m`. -/
theorem pfBaseSecondMomentIntegral_div_pfBaseNormIntegral {m : ℕ} (hm : 2 ≤ m) :
    pfBaseSecondMomentIntegral m / pfBaseNormIntegral m =
      baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) := by
  rw [pfBaseSecondMomentIntegral_eq_mul_baseCellMom2Int,
    pfBaseNormIntegral_eq_mul_baseCellMassInt]
  have hexp : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
  have hω : pfFreq m ≠ 0 := (pfFreq_pos hm).ne'
  have hmass : baseCellMassInt m ≠ 0 := (baseCellMassInt_pos hm).ne'
  field_simp [hexp, hω, hmass]

/-- Centered base-cell mean identity
`𝔼[Y_m] - 1 = baseCellMom1Int m / (ω_m * baseCellMassInt m)` for `2 ≤ m`. -/
theorem integral_id_pfBaseCellMeasure_sub_one_eq_ratio {m : ℕ} (hm : 2 ≤ m) :
    (∫ y, y ∂(pfBaseCellMeasure m)) - 1 =
      baseCellMom1Int m / (pfFreq m * baseCellMassInt m) := by
  rw [integral_id_pfBaseCellMeasure_sub_one hm,
    pfBaseFirstMomentIntegral_div_pfBaseNormIntegral hm]

/-- Base-cell variance identity in terms of shifted base-cell integrals for `2 ≤ m`. -/
theorem variance_id_pfBaseCellMeasure_eq_ratio {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.variance id (pfBaseCellMeasure m) =
      baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
        (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 := by
  rw [variance_id_pfBaseCellMeasure_eq hm,
    pfBaseSecondMomentIntegral_div_pfBaseNormIntegral hm,
    pfBaseFirstMomentIntegral_div_pfBaseNormIntegral hm]

/-- Base-cell mean concentration `𝔼[Y_m] - 1 = O(log m / m²)` (`\label{thm:base_var}`). -/
theorem pfBaseCellMeasure_mean_sub_one_isBigO :
    (fun m : ℕ ↦ (∫ y, y ∂(pfBaseCellMeasure m)) - 1) =O[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  obtain ⟨_, _, C, _, _, hC, hev⟩ := exists_baseCell_moment_ratio_bounds
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hev] with m hm2 ⟨_, hmean, _, _⟩
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by
    have hlog := log_nat_pos hm2
    positivity
  rw [integral_id_pfBaseCellMeasure_sub_one_eq_ratio hm2, Real.norm_eq_abs,
    Real.norm_of_nonneg hlog_nonneg]
  exact hmean

/-- Base-cell variance concentration `Var(Y_m) = Θ(log m / m²)` (`\label{thm:base_var}`). -/
theorem pfBaseCellMeasure_variance_isTheta :
    (fun m : ℕ ↦ ProbabilityTheory.variance id (pfBaseCellMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  obtain ⟨c₁, c₂, _, hc₁, _, _, hev⟩ := exists_baseCell_moment_ratio_bounds
  refine ⟨isBigO_iff.mpr ⟨c₂, ?_⟩, isBigO_iff.mpr ⟨c₁⁻¹, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 2, hev] with m hm2 ⟨_, _, hvar_lo, hvar_hi⟩
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by
      have hlog := log_nat_pos hm2
      positivity
    rw [variance_id_pfBaseCellMeasure_eq_ratio hm2]
    have hvar_nonneg : 0 ≤ baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
        (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 :=
      le_trans (mul_nonneg hc₁.le hlog_nonneg) hvar_lo
    rw [Real.norm_of_nonneg hvar_nonneg, Real.norm_of_nonneg hlog_nonneg]
    exact hvar_hi
  · filter_upwards [eventually_ge_atTop 2, hev] with m hm2 ⟨_, _, hvar_lo, _⟩
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by
      have hlog := log_nat_pos hm2
      positivity
    rw [variance_id_pfBaseCellMeasure_eq_ratio hm2]
    have hvar_nonneg : 0 ≤ baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
        (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2 :=
      le_trans (mul_nonneg hc₁.le hlog_nonneg) hvar_lo
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hvar_nonneg]
    calc
      Real.log (m : ℝ) / (m : ℝ) ^ 2 = c₁⁻¹ * (c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := by
        field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (baseCellMom2Int m / ((pfFreq m) ^ 2 * baseCellMassInt m) -
            (baseCellMom1Int m / (pfFreq m * baseCellMassInt m)) ^ 2) :=
        mul_le_mul_of_nonneg_left hvar_lo (inv_nonneg.mpr hc₁.le)

/-! ### 2. Order and Geometric Shift Asymptotics -/

private lemma one_lt_log_nat_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  linarith

private lemma pfOrder_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) ≤ (pfOrder m : ℝ) ∧
      (pfOrder m : ℝ) ≤ 5 * ((m : ℝ) * Real.log (m : ℝ)) := by
  have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_nat_of_three_le hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hr_lo : Real.log (m : ℝ) ≤ (pfPower m : ℝ) := by
    rw [pfPower_def]
    exact Nat.le_ceil _
  have hr_hi : (pfPower m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    rw [pfPower_def]
    linarith [Nat.ceil_lt_add_one (a := Real.log (m : ℝ)) (by linarith)]
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hord_cast : (pfOrder m : ℝ) = 2 * ((pfPower m : ℝ) * ((m : ℝ) - 1)) + 1 := by
    rw [pfOrder_def, pfDegree_def]
    push_cast
    rw [hm_sub]
  refine ⟨?_, ?_⟩
  · rw [hord_cast]
    have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
    have hmul1 : Real.log (m : ℝ) * ((m : ℝ) / 2) ≤ (pfPower m : ℝ) * ((m : ℝ) - 1) :=
      mul_le_mul hr_lo hm_half (by positivity) (by linarith)
    linarith [show 2 * (Real.log (m : ℝ) * ((m : ℝ) / 2)) = (m : ℝ) * Real.log (m : ℝ) by ring]
  · rw [hord_cast]
    have hm_le : (m : ℝ) - 1 ≤ (m : ℝ) := by linarith
    have hmul2 : (pfPower m : ℝ) * ((m : ℝ) - 1) ≤ (2 * Real.log (m : ℝ)) * (m : ℝ) :=
      mul_le_mul hr_hi hm_le (by linarith) (by positivity)
    have h1_le : (1 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := by nlinarith
    linarith

private lemma log_pfOrder_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    Real.log (m : ℝ) ≤ Real.log (pfOrder m : ℝ) ∧
      Real.log (pfOrder m : ℝ) ≤ 4 * Real.log (m : ℝ) := by
  obtain ⟨hord_lo, hord_hi⟩ := pfOrder_bounds_of_three_le hm
  have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_nat_of_three_le hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by
    have : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · have hm_le_ord : (m : ℝ) ≤ (pfOrder m : ℝ) := by nlinarith
    exact Real.log_le_log hm_pos hm_le_ord
  · have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    have h5_le_msq : (5 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hord_le_m4 : (pfOrder m : ℝ) ≤ (m : ℝ) ^ 4 := by
      calc
        (pfOrder m : ℝ) ≤ 5 * ((m : ℝ) * Real.log (m : ℝ)) := hord_hi
        _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ)) := by gcongr
        _ = (m : ℝ) ^ 4 := by ring
    calc
      Real.log (pfOrder m : ℝ) ≤ Real.log ((m : ℝ) ^ 4) := Real.log_le_log hord_pos hord_le_m4
      _ = 4 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num

/-- Minimal matrix-exponential order scaling `n_m = Θ(m log m)`. -/
theorem pfOrder_isTheta_mul_log :
    (fun m : ℕ ↦ (pfOrder m : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) * Real.log (m : ℝ)) := by
  refine ⟨isBigO_iff.mpr ⟨5, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hlo, hhi⟩ := pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmlog_pos : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hmlog_pos.le]
    exact hhi
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hlo, _⟩ := pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmlog_pos : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
    rw [Real.norm_of_nonneg hmlog_pos.le, Real.norm_of_nonneg (by linarith), one_mul]
    exact hlo

/-- Logarithmic order scaling `log n_m = Θ(log m)`. -/
theorem log_pfOrder_isTheta_log :
    (fun m : ℕ ↦ Real.log (pfOrder m : ℝ)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ)) := by
  refine ⟨isBigO_iff.mpr ⟨4, ?_⟩, isBigO_iff.mpr ⟨1, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hlo, hhi⟩ := log_pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    exact hhi
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hlo, _⟩ := log_pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith), one_mul]
    exact hlo

/-- Asymptotic equivalence `log m / m² = Θ((log n_m)³ / n_m²)`. -/
theorem log_div_sq_isTheta_log_cube_div_pfOrder_sq :
    (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2) := by
  refine ⟨isBigO_iff.mpr ⟨25, ?_⟩, isBigO_iff.mpr ⟨64, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hord_lo, hord_hi⟩ := pfOrder_bounds_of_three_le hm
    obtain ⟨hlog_lo, _⟩ := log_pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by
      have : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
      linarith
    have hlogn_pos : 0 < Real.log (pfOrder m : ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnum : (Real.log (m : ℝ)) ^ 3 ≤ (Real.log (pfOrder m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlog_pos.le hlog_lo 3
    have hden : (pfOrder m : ℝ) ^ 2 ≤ (5 * ((m : ℝ) * Real.log (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hord_pos.le hord_hi 2
    have hdiv :
        (Real.log (m : ℝ)) ^ 3 / (5 * ((m : ℝ) * Real.log (m : ℝ))) ^ 2 ≤
          (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2 :=
      div_le_div₀ (by positivity) hnum (sq_pos_of_pos hord_pos) hden
    have hid :
        Real.log (m : ℝ) / (m : ℝ) ^ 2 =
          25 * ((Real.log (m : ℝ)) ^ 3 / (5 * ((m : ℝ) * Real.log (m : ℝ))) ^ 2) := by
      field_simp [hm_pos.ne', hlog_pos.ne']; norm_num
    rw [hid]
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  · filter_upwards [eventually_ge_atTop 3] with m hm
    obtain ⟨hord_lo, _⟩ := pfOrder_bounds_of_three_le hm
    obtain ⟨hlog_lo, hlog_hi⟩ := log_pfOrder_bounds_of_three_le hm
    have hlog1 := one_lt_log_nat_of_three_le hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by
      have : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
      linarith
    have hlogn_pos : 0 < Real.log (pfOrder m : ℝ) := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnum : (Real.log (pfOrder m : ℝ)) ^ 3 ≤ (4 * Real.log (m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlogn_pos.le hlog_hi 3
    have hden : ((m : ℝ) * Real.log (m : ℝ)) ^ 2 ≤ (pfOrder m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hord_lo 2
    have hdiv :
        (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2 ≤
          (4 * Real.log (m : ℝ)) ^ 3 / ((m : ℝ) * Real.log (m : ℝ)) ^ 2 :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hid :
        (4 * Real.log (m : ℝ)) ^ 3 / ((m : ℝ) * Real.log (m : ℝ)) ^ 2 =
          64 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
      field_simp [hm_pos.ne', hlog_pos.ne']; norm_num
    linarith

private lemma geometric_shift_bounds_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    0 ≤ pfPeriod m * pfGeomParam m / (1 - pfGeomParam m) ∧
      pfPeriod m * pfGeomParam m / (1 - pfGeomParam m) ≤
        6 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ∧
    0 ≤ (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2 ∧
      (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2 ≤
        36 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_nat_of_three_le hm
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hlog1
  have hll_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  have hper_pos : 0 < pfPeriod m := pfPeriod_pos (by omega)
  have hper_hi : pfPeriod m ≤ 3 * Real.log (m : ℝ) := by
    rw [pfPeriod_def]
    linarith
  have hq_pos : 0 < pfGeomParam m := pfGeomParam_pos m
  have hq_eq : pfGeomParam m = 1 / ((m : ℝ) ^ 2 * Real.log (m : ℝ)) :=
    pfGeomParam_eq_inv (by omega)
  have hq_le_half : pfGeomParam m ≤ 1 / 2 := by
    rw [hq_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1q_ge_half : (1 / 2 : ℝ) ≤ 1 - pfGeomParam m := by linarith
  have h1q_pos : 0 < 1 - pfGeomParam m := by linarith
  have hprod1 : pfPeriod m * pfGeomParam m ≤ 3 / (m : ℝ) ^ 2 := by
    calc
      pfPeriod m * pfGeomParam m
          ≤ (3 * Real.log (m : ℝ)) * (1 / ((m : ℝ) ^ 2 * Real.log (m : ℝ))) := by
            rw [hq_eq]
            exact mul_le_mul_of_nonneg_right hper_hi (by positivity)
      _ = 3 / (m : ℝ) ^ 2 := by field_simp [hm_pos.ne', hlog_pos.ne']
  have hprod2 : (pfPeriod m) ^ 2 * pfGeomParam m ≤ 9 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
    calc
      (pfPeriod m) ^ 2 * pfGeomParam m
          ≤ (3 * Real.log (m : ℝ)) ^ 2 * (1 / ((m : ℝ) ^ 2 * Real.log (m : ℝ))) := by
            rw [hq_eq]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hper_pos.le hper_hi 2) (by positivity)
      _ = 9 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
            field_simp [hm_pos.ne', hlog_pos.ne']; norm_num
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · calc
      pfPeriod m * pfGeomParam m / (1 - pfGeomParam m)
          ≤ (3 / (m : ℝ) ^ 2) / (1 / 2) :=
            div_le_div₀ (by positivity) hprod1 (by norm_num) h1q_ge_half
      _ = 6 * (1 / (m : ℝ) ^ 2) := by ring
      _ ≤ 6 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
            have h1_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hlog1.le (by positivity)
            linarith
  · have h1q_sq : (1 / 4 : ℝ) ≤ (1 - pfGeomParam m) ^ 2 := by nlinarith
    calc
      (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2
          ≤ (9 * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) / (1 / 4) :=
            div_le_div₀ (by positivity) hprod2 (by norm_num) h1q_sq
      _ = 36 * (Real.log (m : ℝ) / (m : ℝ) ^ 2) := by ring

private lemma tendsto_log_div_sq_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, one_mul, add_zero, pow_one] at h1
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ) / (m : ℝ)) * (1 / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using h1.mul tendsto_one_div_atTop_nhds_zero_nat
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  ring

/-! ### 3. Main PF-CME Concentration Law (Theorem 6) -/

/-- Full PF-CME variance scaling `Var(X_m) = Θ(log m / m²)` (`\label{thm:main}`). -/
theorem pfMeasure_variance_isTheta :
    (fun m : ℕ ↦ ProbabilityTheory.variance id (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  obtain ⟨c₁, c₂, _, hc₁, _, _, hev⟩ := exists_baseCell_moment_ratio_bounds
  refine ⟨isBigO_iff.mpr ⟨c₂ + 36, ?_⟩, isBigO_iff.mpr ⟨c₁⁻¹, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 3, hev] with m hm3 ⟨_, _, hvar_lo, hvar_hi⟩
    have hm2 : 2 ≤ m := by omega
    have hlog1 := one_lt_log_nat_of_three_le hm3
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by positivity
    obtain ⟨_, _, hsh_nonneg, hsh_hi⟩ := geometric_shift_bounds_of_three_le hm3
    rw [Real.norm_of_nonneg (variance_nonneg id _), Real.norm_of_nonneg hlog_nonneg,
      variance_id_pfMeasure_eq hm2, variance_id_pfBaseCellMeasure_eq_ratio hm2]
    linarith
  · filter_upwards [eventually_ge_atTop 3, hev] with m hm3 ⟨_, _, hvar_lo, _⟩
    have hm2 : 2 ≤ m := by omega
    have hlog1 := one_lt_log_nat_of_three_le hm3
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by positivity
    obtain ⟨_, _, hsh_nonneg, _⟩ := geometric_shift_bounds_of_three_le hm3
    rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (variance_nonneg id _),
      variance_id_pfMeasure_eq hm2]
    have hlow : c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) ≤
        ProbabilityTheory.variance id (pfBaseCellMeasure m) +
          (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2 := by
      rw [variance_id_pfBaseCellMeasure_eq_ratio hm2]
      linarith
    calc
      Real.log (m : ℝ) / (m : ℝ) ^ 2 = c₁⁻¹ * (c₁ * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) := by
        field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (ProbabilityTheory.variance id (pfBaseCellMeasure m) +
            (pfPeriod m) ^ 2 * pfGeomParam m / (1 - pfGeomParam m) ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc₁.le)

/-- Full PF-CME mean concentration `𝔼[X_m] - 1 = O(log m / m²)` (`\label{thm:main}`). -/
theorem pfMeasure_mean_sub_one_isBigO :
    (fun m : ℕ ↦ (∫ x, x ∂(pfMeasure m)) - 1) =O[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  have hshift :
      (fun m : ℕ ↦ pfPeriod m * pfGeomParam m / (1 - pfGeomParam m)) =O[Filter.atTop]
        (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
    refine isBigO_iff.mpr ⟨6, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with m hm3
    have hlog1 := one_lt_log_nat_of_three_le hm3
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) / (m : ℝ) ^ 2 := by positivity
    obtain ⟨hsh_nonneg, hsh_hi, _, _⟩ := geometric_shift_bounds_of_three_le hm3
    rw [Real.norm_of_nonneg hsh_nonneg, Real.norm_of_nonneg hlog_nonneg]
    exact hsh_hi
  have hsum := pfBaseCellMeasure_mean_sub_one_isBigO.add hshift
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with m hm2
  rw [integral_id_pfMeasure_eq hm2]
  ring

/-- Convergence of the PF-CME mean `𝔼[X_m] → 1` as `m → ∞` (`\label{thm:main}`). -/
theorem pfMeasure_mean_tendsto_one :
    Filter.Tendsto (fun m : ℕ ↦ ∫ x, x ∂(pfMeasure m)) Filter.atTop (nhds 1) := by
  have hdiff :
      Filter.Tendsto (fun m : ℕ ↦ (∫ x, x ∂(pfMeasure m)) - 1) Filter.atTop (nhds 0) :=
    pfMeasure_mean_sub_one_isBigO.trans_tendsto tendsto_log_div_sq_atTop
  simpa using hdiff.add_const (1 : ℝ)

/-- Squared coefficient of variation scaling `SCV(X_m) = Θ(log m / m²)` (`\label{thm:main}`). -/
theorem scv_pfMeasure_isTheta_log_div_sq :
    (fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) := by
  have hscv_var :
      (fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ ProbabilityTheory.variance id (pfMeasure m)) := by
    have hev_lo :=
      pfMeasure_mean_tendsto_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hev_hi :=
      pfMeasure_mean_tendsto_one.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
    refine ⟨isBigO_iff.mpr ⟨4, ?_⟩, isBigO_iff.mpr ⟨9 / 4, ?_⟩⟩
    · filter_upwards [hev_lo] with m hm_lo
      have hvar_nonneg : 0 ≤ ProbabilityTheory.variance id (pfMeasure m) := variance_nonneg id _
      have hsq_lo : (1 / 4 : ℝ) ≤ (∫ x, x ∂(pfMeasure m)) ^ 2 := by nlinarith
      rw [ProbabilityTheory.scv_def, Real.norm_of_nonneg (div_nonneg hvar_nonneg (sq_nonneg _)),
        Real.norm_of_nonneg hvar_nonneg]
      calc
        ProbabilityTheory.variance id (pfMeasure m) / (∫ x, x ∂(pfMeasure m)) ^ 2
            ≤ ProbabilityTheory.variance id (pfMeasure m) / (1 / 4) :=
              div_le_div_of_nonneg_left hvar_nonneg (by norm_num) hsq_lo
        _ = 4 * ProbabilityTheory.variance id (pfMeasure m) := by ring
    · filter_upwards [hev_lo, hev_hi] with m hm_lo hm_hi
      have hvar_nonneg : 0 ≤ ProbabilityTheory.variance id (pfMeasure m) := variance_nonneg id _
      have hsq_pos : 0 < (∫ x, x ∂(pfMeasure m)) ^ 2 := by nlinarith
      have hsq_hi : (∫ x, x ∂(pfMeasure m)) ^ 2 ≤ 9 / 4 := by nlinarith
      rw [ProbabilityTheory.scv_def, Real.norm_of_nonneg hvar_nonneg,
        Real.norm_of_nonneg (div_nonneg hvar_nonneg hsq_pos.le)]
      calc
        ProbabilityTheory.variance id (pfMeasure m)
            = (∫ x, x ∂(pfMeasure m)) ^ 2 *
                (ProbabilityTheory.variance id (pfMeasure m) / (∫ x, x ∂(pfMeasure m)) ^ 2) := by
              field_simp [hsq_pos.ne']
        _ ≤ (9 / 4) *
              (ProbabilityTheory.variance id (pfMeasure m) / (∫ x, x ∂(pfMeasure m)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq_hi (div_nonneg hvar_nonneg hsq_pos.le)
  exact hscv_var.trans pfMeasure_variance_isTheta

/-- Squared coefficient of variation scaling in terms of minimal matrix-exponential order:
`SCV(X_m) = Θ((log n_m)³ / n_m²)` (`\label{thm:main}`). -/
theorem scv_pfMeasure_isTheta_log_cube_div_order_sq :
    (fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2) :=
  scv_pfMeasure_isTheta_log_div_sq.trans log_div_sq_isTheta_log_cube_div_pfOrder_sq

/-- Combined PF-CME concentration law (`\label{thm:main}`): exact minimal matrix-exponential order
`n_m = 2 r_m (m - 1) + 1` together with `Var(X_m) = Θ(log m / m²)`, `𝔼[X_m] = 1 + O(log m / m²)`,
and `SCV(X_m) = Θ(log m / m²) = Θ((log n_m)³ / n_m²)`. -/
theorem pfMeasure_concentration_law :
    (∀ m : ℕ, 2 ≤ m → ProbabilityTheory.minimalMEOrder (pfDensity m) = pfOrder m) ∧
    ((fun m : ℕ ↦ ProbabilityTheory.variance id (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2)) ∧
    ((fun m : ℕ ↦ (∫ x, x ∂(pfMeasure m)) - 1) =O[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2)) ∧
    ((fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2)) ∧
    ((fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =Θ[Filter.atTop]
      (fun m : ℕ ↦ (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2)) :=
  ⟨fun _ hm ↦ minimalMEOrder_pfDensity hm, pfMeasure_variance_isTheta,
    pfMeasure_mean_sub_one_isBigO, scv_pfMeasure_isTheta_log_div_sq,
    scv_pfMeasure_isTheta_log_cube_div_order_sq⟩

/-! ### 4. Erlang Comparison and Scaling Diagnostics (Corollary 7) -/

/-- Asymptotic superiority of PF-CME over the Erlang `1 / n_m` bound:
`SCV(X_m) = o(1 / n_m)` (`\label{cor:diagnostic}`). -/
theorem scv_pfMeasure_isLittleO_erlang :
    (fun m : ℕ ↦ ProbabilityTheory.scv (pfMeasure m)) =o[Filter.atTop]
      (fun m : ℕ ↦ 1 / (pfOrder m : ℝ)) := by
  have hlog_sq_div_m :
      Filter.Tendsto (fun m : ℕ ↦ 5 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simp only [Function.comp_def, one_mul, add_zero] at h1
    simpa using h1.const_mul 5
  have hrate :
      (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ) ^ 2) =o[Filter.atTop]
        (fun m : ℕ ↦ 1 / (pfOrder m : ℝ)) := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop 3, hlog_sq_div_m.eventually (gt_mem_nhds hc)] with m hm3 hsm
    obtain ⟨hord_lo, hord_hi⟩ := pfOrder_bounds_of_three_le hm3
    have hlog1 := one_lt_log_nat_of_three_le hm3
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
    have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by
      have : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hratio :
        (Real.log (m : ℝ) / (m : ℝ) ^ 2) * (pfOrder m : ℝ) ≤
          5 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by
      calc
        (Real.log (m : ℝ) / (m : ℝ) ^ 2) * (pfOrder m : ℝ)
            ≤ (Real.log (m : ℝ) / (m : ℝ) ^ 2) * (5 * ((m : ℝ) * Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hord_hi (by positivity)
        _ = 5 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ)) := by field_simp [hm_pos.ne']
    have hlt : (Real.log (m : ℝ) / (m : ℝ) ^ 2) * (pfOrder m : ℝ) ≤ c :=
      hratio.trans hsm.le
    calc
      Real.log (m : ℝ) / (m : ℝ) ^ 2
          = ((Real.log (m : ℝ) / (m : ℝ) ^ 2) * (pfOrder m : ℝ)) * (1 / (pfOrder m : ℝ)) := by
            field_simp [hord_pos.ne']
      _ ≤ c * (1 / (pfOrder m : ℝ)) :=
            mul_le_mul_of_nonneg_right hlt (by positivity)
  exact scv_pfMeasure_isTheta_log_div_sq.isBigO.trans_isLittleO hrate

/-- Eventual strict superiority over the unit-rate Erlang distribution of the same order:
`SCV(X_m) < SCV(Erlang(n_m, 1))` eventually (`\label{cor:diagnostic}`). -/
theorem eventually_scv_pfMeasure_lt_erlang :
    ∀ᶠ m : ℕ in Filter.atTop,
      ProbabilityTheory.scv (pfMeasure m) <
        ProbabilityTheory.scv (ProbabilityTheory.gammaMeasure (pfOrder m) 1) := by
  have hbound := scv_pfMeasure_isLittleO_erlang.bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_ge_atTop 2, hbound] with m hm2 hb
  have hord_ge1 : 1 ≤ pfOrder m := by
    rw [pfOrder_def]
    omega
  have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by exact_mod_cast (by omega : 0 < pfOrder m)
  rw [ProbabilityTheory.scv_gammaMeasure hord_ge1 zero_lt_one]
  rw [Real.norm_of_nonneg (ProbabilityTheory.scv_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hb
  have hinv_pos : 0 < 1 / (pfOrder m : ℝ) := by positivity
  linarith

/-- Boundedness of the two scaling diagnostics `(m² / log m) SCV(X_m)` and
`(n_m² / log³ n_m) SCV(X_m)` away from `0` and `∞` eventually (`\label{cor:diagnostic}`). -/
theorem exists_scv_pfMeasure_diagnostic_bounds :
    ∃ c₁ c₂ d₁ d₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      ∀ᶠ m : ℕ in Filter.atTop,
        c₁ ≤ ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ProbabilityTheory.scv (pfMeasure m) ∧
        ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ProbabilityTheory.scv (pfMeasure m) ≤ c₂ ∧
        d₁ ≤ ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
          ProbabilityTheory.scv (pfMeasure m) ∧
        ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
          ProbabilityTheory.scv (pfMeasure m) ≤ d₂ := by
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp scv_pfMeasure_isTheta_log_div_sq.isBigO
  obtain ⟨C₂, hC₂⟩ := isBigO_iff.mp scv_pfMeasure_isTheta_log_div_sq.isBigO_symm
  obtain ⟨D₁, hD₁⟩ := isBigO_iff.mp scv_pfMeasure_isTheta_log_cube_div_order_sq.isBigO
  obtain ⟨D₂, hD₂⟩ := isBigO_iff.mp scv_pfMeasure_isTheta_log_cube_div_order_sq.isBigO_symm
  let c₂ : ℝ := max C₁ 1
  let c₁ : ℝ := (max C₂ 1)⁻¹
  let d₂ : ℝ := max D₁ 1
  let d₁ : ℝ := (max D₂ 1)⁻¹
  have hc₂ : 0 < c₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc₁ : 0 < c₁ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hd₂ : 0 < d₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd₁ : 0 < d₁ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, ?_⟩
  filter_upwards [eventually_ge_atTop 3, hC₁, hC₂, hD₁, hD₂] with m hm3 h1 h2 h3 h4
  obtain ⟨hord_lo, _⟩ := pfOrder_bounds_of_three_le hm3
  obtain ⟨hlog_lo, _⟩ := log_pfOrder_bounds_of_three_le hm3
  have hlog1 := one_lt_log_nat_of_three_le hm3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hord_pos : (0 : ℝ) < (pfOrder m : ℝ) := by
    have : 0 < (m : ℝ) * Real.log (m : ℝ) := by positivity
    linarith
  have hlogn_pos : 0 < Real.log (pfOrder m : ℝ) := by linarith
  have hscv_nonneg : 0 ≤ ProbabilityTheory.scv (pfMeasure m) := ProbabilityTheory.scv_nonneg _
  rw [Real.norm_of_nonneg hscv_nonneg, Real.norm_of_nonneg (by positivity)] at h1 h2 h3 h4
  have hc₁_le : c₁ ≤ ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ProbabilityTheory.scv (pfMeasure m) := by
    have h2' : Real.log (m : ℝ) / (m : ℝ) ^ 2 ≤ (max C₂ 1) * ProbabilityTheory.scv (pfMeasure m) :=
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hscv_nonneg)
    have hmul := mul_le_mul_of_nonneg_left h2'
      (show 0 ≤ c₁ * ((m : ℝ) ^ 2 / Real.log (m : ℝ)) by positivity)
    have hlhs : c₁ * ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * (Real.log (m : ℝ) / (m : ℝ) ^ 2) = c₁ := by
      field_simp [hm_pos.ne', hlog_pos.ne']
    have hrhs :
        c₁ * ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ((max C₂ 1) * ProbabilityTheory.scv (pfMeasure m)) =
          ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ProbabilityTheory.scv (pfMeasure m) := by
      have hmax_ne : max C₂ 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
      dsimp only [c₁]
      field_simp [hmax_ne, hm_pos.ne', hlog_pos.ne']
    linarith
  have hc₂_le : ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * ProbabilityTheory.scv (pfMeasure m) ≤ c₂ := by
    have h1' : ProbabilityTheory.scv (pfMeasure m) ≤ c₂ * (Real.log (m : ℝ) / (m : ℝ) ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h1'
      (show 0 ≤ (m : ℝ) ^ 2 / Real.log (m : ℝ) by positivity)
    have hrhs :
        ((m : ℝ) ^ 2 / Real.log (m : ℝ)) * (c₂ * (Real.log (m : ℝ) / (m : ℝ) ^ 2)) = c₂ := by
      field_simp [hm_pos.ne', hlog_pos.ne']
    linarith
  have hd₁_le :
      d₁ ≤ ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
        ProbabilityTheory.scv (pfMeasure m) := by
    have h4' :
        (Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2 ≤
          (max D₂ 1) * ProbabilityTheory.scv (pfMeasure m) :=
      h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hscv_nonneg)
    have hmul := mul_le_mul_of_nonneg_left h4'
      (show 0 ≤ d₁ * ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) by positivity)
    have hlhs :
        d₁ * ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
          ((Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2) = d₁ := by
      field_simp [hord_pos.ne', hlogn_pos.ne']
    have hrhs :
        d₁ * ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
          ((max D₂ 1) * ProbabilityTheory.scv (pfMeasure m)) =
          ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
            ProbabilityTheory.scv (pfMeasure m) := by
      have hmax_ne : max D₂ 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
      dsimp only [d₁]
      field_simp [hmax_ne, hord_pos.ne', hlogn_pos.ne']
    linarith
  have hd₂_le :
      ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
        ProbabilityTheory.scv (pfMeasure m) ≤ d₂ := by
    have h3' :
        ProbabilityTheory.scv (pfMeasure m) ≤
          d₂ * ((Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2) :=
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left h3'
      (show 0 ≤ (pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3 by positivity)
    have hrhs :
        ((pfOrder m : ℝ) ^ 2 / (Real.log (pfOrder m : ℝ)) ^ 3) *
          (d₂ * ((Real.log (pfOrder m : ℝ)) ^ 3 / (pfOrder m : ℝ) ^ 2)) = d₂ := by
      field_simp [hord_pos.ne', hlogn_pos.ne']
    linarith
  exact ⟨hc₁_le, hc₂_le, hd₁_le, hd₂_le⟩

/-! ### 5. Non-Degenerate Intended-Domain Witness (m = 2) -/

/-- Non-degenerate intended-domain witness at `m = 2`: `pfMeasure 2` and `pfBaseCellMeasure 2`
are probability measures, `pfDensity 2` has exact minimal matrix-exponential order
`pfOrder 2 = 3`, and `pfMeasure 2` has strictly positive mean and squared coefficient of
variation. -/
theorem pfMeasure_two_witness :
    IsProbabilityMeasure (pfMeasure 2) ∧
    IsProbabilityMeasure (pfBaseCellMeasure 2) ∧
    pfOrder 2 = 3 ∧
    ProbabilityTheory.minimalMEOrder (pfDensity 2) = 3 ∧
    0 < ∫ x, x ∂(pfMeasure 2) ∧
    0 < ProbabilityTheory.scv (pfMeasure 2) := by
  have hm1 : 1 ≤ 2 := by norm_num
  have hm2 : 2 ≤ 2 := le_rfl
  have hprob : IsProbabilityMeasure (pfMeasure 2) := isProbabilityMeasure_pfMeasure hm1
  have hbase : IsProbabilityMeasure (pfBaseCellMeasure 2) :=
    isProbabilityMeasure_pfBaseCellMeasure hm2
  have hlog2_pos : 0 < Real.log (2 : ℝ) := log_nat_pos hm2
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      Real.log (2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) he
      _ = 1 := Real.log_exp 1
  have hpow2 : pfPower 2 = 1 := by
    rw [pfPower_def, Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
    norm_num
    exact ⟨hlog2_pos, hlog2_le⟩
  have hdeg2 : pfDegree 2 = 1 := by
    rw [pfDegree_def, hpow2]
  have hord2 : pfOrder 2 = 3 := by
    rw [pfOrder_def, hdeg2]
  have hmin2 : ProbabilityTheory.minimalMEOrder (pfDensity 2) = 3 := by
    rw [minimalMEOrder_pfDensity hm2, hord2]
  have hmean2 : 0 < ∫ x, x ∂(pfMeasure 2) := by
    rw [integral_id_pfMeasure_eq_momentSum hm2]
    exact div_pos (pfMomentSum_one_pos hm2) (pfMomentSum_zero_pos hm2)
  have hvar2 : 0 < ProbabilityTheory.variance id (pfMeasure 2) := by
    rw [variance_id_pfMeasure_eq hm2]
    have hv0 : 0 ≤ ProbabilityTheory.variance id (pfBaseCellMeasure 2) := variance_nonneg id _
    have hper : 0 < pfPeriod 2 := pfPeriod_pos hm2
    have hq : 0 < pfGeomParam 2 := pfGeomParam_pos 2
    have h1q : 0 < 1 - pfGeomParam 2 := sub_pos.mpr (pfGeomParam_lt_one hm2)
    have hsh : 0 < (pfPeriod 2) ^ 2 * pfGeomParam 2 / (1 - pfGeomParam 2) ^ 2 := by positivity
    linarith
  have hscv2 : 0 < ProbabilityTheory.scv (pfMeasure 2) := by
    rw [ProbabilityTheory.scv_def]
    exact div_pos hvar2 (sq_pos_of_pos hmean2)
  exact ⟨hprob, hbase, hord2, hmin2, hmean2, hscv2⟩

end Papers.arxiv_2604_26304
