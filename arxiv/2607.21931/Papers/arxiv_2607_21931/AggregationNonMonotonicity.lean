module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madison Carlton, Ross McVinish, "Lorenz and
   convex ordering of parasite burden distributions with density-dependent deaths",
   arXiv:2607.21931, https://arxiv.org/abs/2607.21931. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.Lorenz
public import Papers.arxiv_2607_21931.AggregationIndices
public import Papers.arxiv_2607_21931.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametric Non-Monotonicity of Gini and Pietra Indices in `ν` and `μ`

This module completes the formalization of the Section 2.3 contour-plot observations in Madison
Carlton and Ross McVinish, "Lorenz and convex ordering of parasite burden distributions with
density-dependent deaths" (`arXiv:2607.21931`):

1. **Fixed-`φ` large-`ν` limits of Conway–Maxwell–Poisson indices**:
   * `Papers.arxiv_2607_21931.tendsto_burdenMean_cmpRate_atTop`: for every fixed `φ > 0`,
     `burdenMean φ (cmpRate ν) → φ / (1 + φ)` as `ν → ∞`.
   * `Papers.arxiv_2607_21931.tendsto_pietraIndex_cmpRealMeasure_atTop` and
     `Papers.arxiv_2607_21931.tendsto_giniIndex_cmpRealMeasure_atTop`: for every fixed `φ > 0`,
     both `pietraIndex (cmpRealMeasure φ ν)` and `giniIndex (cmpRealMeasure φ ν)` converge to
     `1 / (1 + φ)` as `ν → ∞`.
2. **Fixed-`φ` non-monotonicity of CMP indices in `ν`**:
   * `Papers.arxiv_2607_21931.exists_cmpRealMeasure_indices_nonmonotone_in_dispersion`: at fixed
     `φ = 10`, both `pietraIndex (cmpRealMeasure 10 ν)` and `giniIndex (cmpRealMeasure 10 ν)`
     strictly increase from `ν = 1 / 32` to `ν = 1` (`Poisson(10)`) and strictly fall back
     below their `ν = 1` values for all sufficiently large `ν`.
3. **Non-monotonicity of the discrete Bessel Pietra index in `μ` near `(ν, μ) = (0, 2)`**:
   * `Papers.arxiv_2607_21931.exists_besselMeanRealMeasure_pietraIndex_nonmonotone_near_two`:
     at `ν = 0`, `pietraIndex (besselMeanRealMeasure μ 0)` strictly decreases from a point
     `μ₁ ∈ (1.96, 2)` to `μ = 2` and strictly increases again at a point `μ₃ ∈ (2, 2.2)`.

## Source correspondence

* Section 2.3 (CMP large-`ν` fixed-`φ` asymptotics and non-monotonicity in `ν` at fixed `φ`,
  Figure 1): `tendsto_burdenMean_cmpRate_atTop`, `tendsto_pietraIndex_cmpRealMeasure_atTop`,
  `tendsto_giniIndex_cmpRealMeasure_atTop`,
  `exists_cmpRealMeasure_indices_nonmonotone_in_dispersion`.
* Section 2.3 (discrete Bessel non-monotonicity in `μ` near `(ν, μ) = (0, 2)`, Figure 3):
  `exists_besselMeanRealMeasure_pietraIndex_nonmonotone_near_two`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2.1 mean upper bound at `Arxiv_version.tex`,
line 119).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators

namespace Papers.arxiv_2607_21931

/-! ### 1. Fixed-`φ` large-`ν` limits of Conway–Maxwell–Poisson indices -/

section FixedRateDispersionLimits

private lemma burdenWeight_cmpRate_two_add_le {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 ≤ ν) (j : ℕ) :
    burdenWeight φ (cmpRate ν) (j + 2) ≤ (φ ^ 2 / (2 : ℝ) ^ ν) * (φ / (2 : ℝ) ^ ν) ^ j := by
  have hfac : 2 * 2 ^ j ≤ (j + 2).factorial := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
      have h3 : 2 ≤ j + 3 := by omega
      nlinarith
  have hfac_real : (2 : ℝ) * (2 : ℝ) ^ j ≤ ((j + 2).factorial : ℝ) := by exact_mod_cast hfac
  have hpow_fac : ((2 : ℝ) ^ ν) * ((2 : ℝ) ^ ν) ^ j ≤ ((j + 2).factorial : ℝ) ^ ν := by
    have hr1 : (2 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1) := by ring
    have hr2 : ((2 : ℝ) ^ ν) * ((2 : ℝ) ^ ν) ^ j = ((2 : ℝ) ^ (j + 1)) ^ ν := by
      rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
        mul_comm ((j + 1 : ℕ) : ℝ) ν, Real.rpow_mul (by norm_num), Real.rpow_natCast, pow_succ']
    rw [hr2]
    refine Real.rpow_le_rpow (by positivity) ?_ hν
    linarith [hr1, hfac_real]
  rw [burdenWeight_cmpRate, pow_add, mul_comm (φ ^ j) (φ ^ 2), div_pow, div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_fac

private lemma tendsto_rpow_two_atTop : Tendsto (fun ν : ℝ ↦ (2 : ℝ) ^ ν) atTop atTop :=
  tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two

private lemma tendsto_tail_burdenWeight_cmpRate {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ ∑' j : ℕ, burdenWeight φ (cmpRate ν) (j + 2)) atTop (𝓝 0) := by
  have hev : ∀ᶠ ν : ℝ in atTop, 0 ≤ ν ∧ φ / (2 : ℝ) ^ ν ≤ 1 / 2 := by
    refine (eventually_ge_atTop (0 : ℝ)).and ?_
    have hdiv : Tendsto (fun ν : ℝ ↦ φ / (2 : ℝ) ^ ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_rpow_two_atTop
    exact hdiv.eventually (eventually_le_nhds (by norm_num))
  have hbound : Tendsto (fun ν : ℝ ↦ 2 * (φ ^ 2 / (2 : ℝ) ^ ν)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ν : ℝ ↦ φ ^ 2 / (2 : ℝ) ^ ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_rpow_two_atTop
    simpa only [mul_zero] using h1.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact tsum_nonneg fun j ↦ burdenWeight_nonneg hφ.le (isAdmissibleDeathRate_cmpRate hν) (j + 2)
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with ν ⟨hν0, hratio⟩ hν_pos
    have hσ := isAdmissibleDeathRate_cmpRate hν_pos
    have hs_lhs : Summable (fun j : ℕ ↦ burdenWeight φ (cmpRate ν) (j + 2)) :=
      (summable_nat_add_iff 2).mpr (summable_burdenWeight hφ.le hσ)
    have hs_geom : HasSum (fun j : ℕ ↦ (φ ^ 2 / (2 : ℝ) ^ ν) * (1 / 2 : ℝ) ^ j)
        (2 * (φ ^ 2 / (2 : ℝ) ^ ν)) := by
      simpa only [mul_comm (2 : ℝ)] using hasSum_geometric_two.mul_left (φ ^ 2 / (2 : ℝ) ^ ν)
    have hle_j : ∀ j : ℕ, burdenWeight φ (cmpRate ν) (j + 2) ≤
        (φ ^ 2 / (2 : ℝ) ^ ν) * (1 / 2 : ℝ) ^ j := fun j ↦
      (burdenWeight_cmpRate_two_add_le hφ hν0 j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio j) (by positivity))
    exact (hs_lhs.tsum_le_tsum hle_j hs_geom.summable).trans_eq hs_geom.tsum_eq

private lemma tendsto_tail_mul_burdenWeight_cmpRate {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ ν : ℝ in atTop, 0 ≤ ν ∧ φ / (2 : ℝ) ^ ν ≤ 1 / 2 := by
    refine (eventually_ge_atTop (0 : ℝ)).and ?_
    have hdiv : Tendsto (fun ν : ℝ ↦ φ / (2 : ℝ) ^ ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_rpow_two_atTop
    exact hdiv.eventually (eventually_le_nhds (by norm_num))
  have hbound : Tendsto (fun ν : ℝ ↦ 6 * (φ ^ 2 / (2 : ℝ) ^ ν)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ν : ℝ ↦ φ ^ 2 / (2 : ℝ) ^ ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_rpow_two_atTop
    simpa only [mul_zero] using h1.const_mul 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact tsum_nonneg fun j ↦
      mul_nonneg (Nat.cast_nonneg _)
        (burdenWeight_nonneg hφ.le (isAdmissibleDeathRate_cmpRate hν) (j + 2))
  · filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with ν ⟨hν0, hratio⟩ hν_pos
    have hσ := isAdmissibleDeathRate_cmpRate hν_pos
    have hs_lhs : Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2)) :=
      (summable_nat_add_iff 2).mpr (summable_natCast_mul_burdenWeight hφ.le hσ)
    have hs6 : HasSum (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) 6 := by
      have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      have h2 := hasSum_geometric_two.mul_left 2
      have hsum := h1.add h2
      have hval : ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2 + 2 * 2 : ℝ) = 6 := by norm_num
      rw [hval] at hsum
      refine hsum.congr_fun fun j ↦ ?_
      push_cast
      ring
    have hs_rhs := hs6.mul_left (φ ^ 2 / (2 : ℝ) ^ ν)
    have hle_j : ∀ j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2) ≤
        (φ ^ 2 / (2 : ℝ) ^ ν) * (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := fun j ↦ by
      have h1 := (burdenWeight_cmpRate_two_add_le hφ hν0 j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio j) (by positivity))
      calc ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2)
          ≤ ((j + 2 : ℕ) : ℝ) * ((φ ^ 2 / (2 : ℝ) ^ ν) * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (φ ^ 2 / (2 : ℝ) ^ ν) * (((j + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
    exact (hs_lhs.tsum_le_tsum hle_j hs_rhs.summable).trans_eq
      (hs_rhs.tsum_eq.trans (mul_comm _ 6))

private lemma tendsto_normConst_cmpRate_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ normConst φ (cmpRate ν)) atTop (𝓝 (1 + φ)) := by
  have heq : ∀ᶠ ν : ℝ in atTop,
      normConst φ (cmpRate ν) = 1 + φ + ∑' j : ℕ, burdenWeight φ (cmpRate ν) (j + 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hs := summable_burdenWeight hφ.le (isAdmissibleDeathRate_cmpRate hν)
    rw [normConst_def, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      burdenWeight_zero, burdenWeight_cmpRate, Nat.factorial_one, Nat.cast_one, Real.one_rpow,
      pow_one, div_one, add_assoc]
  have hsum : Tendsto (fun ν : ℝ ↦ 1 + φ + ∑' j : ℕ, burdenWeight φ (cmpRate ν) (j + 2))
      atTop (𝓝 (1 + φ + 0)) :=
    tendsto_const_nhds.add (tendsto_tail_burdenWeight_cmpRate hφ)
  rw [add_zero] at hsum
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm)

/-- For every fixed `φ > 0`, the Conway–Maxwell–Poisson mean burden `burdenMean φ (cmpRate ν)`
converges to `φ / (1 + φ)` as `ν → ∞`. -/
theorem tendsto_burdenMean_cmpRate_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ burdenMean φ (cmpRate ν)) atTop (𝓝 (φ / (1 + φ))) := by
  have hnum_eq : ∀ᶠ ν : ℝ in atTop,
      (∑' m : ℕ, (m : ℝ) * burdenWeight φ (cmpRate ν) m) =
        φ + ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hs := summable_natCast_mul_burdenWeight hφ.le (isAdmissibleDeathRate_cmpRate hν)
    rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero,
      zero_mul, zero_add, Nat.cast_one, one_mul, burdenWeight_cmpRate, pow_one,
      Nat.factorial_one, Nat.cast_one, Real.one_rpow, div_one]
  have hnum : Tendsto (fun ν : ℝ ↦ ∑' m : ℕ, (m : ℝ) * burdenWeight φ (cmpRate ν) m)
      atTop (𝓝 φ) := by
    have ht : Tendsto
        (fun ν : ℝ ↦ φ + ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2))
        atTop (𝓝 (φ + 0)) :=
      tendsto_const_nhds.add (tendsto_tail_mul_burdenWeight_cmpRate hφ)
    rw [add_zero] at ht
    exact ht.congr' (hnum_eq.mono fun _ h ↦ h.symm)
  have hdiv := hnum.div (tendsto_normConst_cmpRate_atTop hφ) (by linarith)
  exact hdiv.congr fun ν ↦ (burdenMean_eq_tsum_div φ (cmpRate ν)).symm

/-- For every fixed `φ > 0`, the Pietra index `pietraIndex (cmpRealMeasure φ ν)` converges to
`1 / (1 + φ)` as `ν → ∞`. -/
theorem tendsto_pietraIndex_cmpRealMeasure_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ pietraIndex (cmpRealMeasure φ ν)) atTop (𝓝 (1 / (1 + φ))) := by
  have hlt1 : φ / (1 + φ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hev_le1 : ∀ᶠ ν : ℝ in atTop, burdenMean φ (cmpRate ν) ≤ 1 :=
    (tendsto_burdenMean_cmpRate_atTop hφ).eventually (eventually_le_nhds hlt1)
  have heq : ∀ᶠ ν : ℝ in atTop,
      pietraIndex (cmpRealMeasure φ ν) = 1 / normConst φ (cmpRate ν) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_le1] with ν hν hmean
    rw [cmpRealMeasure_def]
    exact pietraIndex_burdenRealMeasure_of_mean_le_one_eq_one_div hφ
      (isAdmissibleDeathRate_cmpRate hν) hmean
  have hlim : Tendsto (fun ν : ℝ ↦ 1 / normConst φ (cmpRate ν)) atTop (𝓝 (1 / (1 + φ))) :=
    tendsto_const_nhds.div (tendsto_normConst_cmpRate_atTop hφ) (by linarith)
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

private lemma nat_abs_sub_le_split (m n : ℕ) :
    |(m : ℝ) - (n : ℝ)| ≤
      (if m = 0 ∧ n = 1 then 1 else 0) + (if m = 1 ∧ n = 0 then 1 else 0) +
        (if 2 ≤ m then (m : ℝ) else 0) + (if 2 ≤ n then (n : ℝ) else 0) := by
  by_cases hm2 : 2 ≤ m <;> by_cases hn2 : 2 ≤ n
  · have h1 : ¬(m = 0 ∧ n = 1) := by omega
    have h2 : ¬(m = 1 ∧ n = 0) := by omega
    simp only [h1, h2, hm2, hn2, ↓reduceIte, zero_add]
    calc |(m : ℝ) - (n : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := abs_sub _ _
      _ = (m : ℝ) + (n : ℝ) := by rw [Nat.abs_cast, Nat.abs_cast]
  · have h1 : ¬(m = 0 ∧ n = 1) := by omega
    have h2 : ¬(m = 1 ∧ n = 0) := by omega
    have hnm : (n : ℝ) ≤ (m : ℝ) := by norm_cast; omega
    simp only [h1, h2, hm2, hn2, ↓reduceIte, zero_add, add_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hnm)]
    linarith [n.cast_nonneg (α := ℝ)]
  · have h1 : ¬(m = 0 ∧ n = 1) := by omega
    have h2 : ¬(m = 1 ∧ n = 0) := by omega
    have hmn : (m : ℝ) ≤ (n : ℝ) := by norm_cast; omega
    simp only [h1, h2, hm2, hn2, ↓reduceIte, zero_add, add_zero]
    rw [abs_of_nonpos (sub_nonpos.mpr hmn), neg_sub]
    linarith [m.cast_nonneg (α := ℝ)]
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> norm_num

private lemma integrable_burdenMeasure_iff {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {f : ℕ → ℝ} :
    Integrable f (burdenMeasure φ σ) ↔
      Summable (fun m : ℕ ↦ burdenPMF φ σ m * ‖f m‖) := by
  rw [burdenMeasure_def, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun m : ℕ ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (burdenPMF_nonneg hφ hσ m)]

private lemma integral_burdenMeasure {φ : ℝ} (hφ : 0 ≤ φ) {σ : ℕ → ℝ}
    (hσ : IsAdmissibleDeathRate σ) {f : ℕ → ℝ} :
    ∫ m : ℕ, f m ∂(burdenMeasure φ σ) = ∑' m : ℕ, burdenPMF φ σ m * f m := by
  rw [burdenMeasure_def, integral_sum_dirac (by simp)]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.toReal_ofReal (burdenPMF_nonneg hφ hσ m), smul_eq_mul]

/-- For every fixed `φ > 0`, the Gini index `giniIndex (cmpRealMeasure φ ν)` converges to
`1 / (1 + φ)` as `ν → ∞`. -/
theorem tendsto_giniIndex_cmpRealMeasure_atTop {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ν : ℝ ↦ giniIndex (cmpRealMeasure φ ν)) atTop (𝓝 (1 / (1 + φ))) := by
  have hev_pietra : ∀ᶠ ν : ℝ in atTop,
      pietraIndex (cmpRealMeasure φ ν) ≤ giniIndex (cmpRealMeasure φ ν) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hσ := isAdmissibleDeathRate_cmpRate hν
    have hfm : HasFiniteFirstMoment (cmpRealMeasure φ ν) := by
      rw [cmpRealMeasure_def]
      exact hasFiniteFirstMoment_burdenRealMeasure hφ.le hσ
    have hmean_pos : 0 < ∫ x, x ∂(cmpRealMeasure φ ν) := by
      rw [cmpRealMeasure_def, integral_id_burdenRealMeasure hφ.le hσ]
      exact burdenMean_pos hφ hσ
    exact pietraIndex_le_giniIndex hfm hmean_pos
  have hgin_upper : Tendsto (fun ν : ℝ ↦
      (2 * burdenPMF φ (cmpRate ν) 0 * burdenPMF φ (cmpRate ν) 1 +
        2 * (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2))) /
      (2 * burdenMean φ (cmpRate ν))) atTop (𝓝 (1 / (1 + φ))) := by
    have hp0 : Tendsto (fun ν : ℝ ↦ burdenPMF φ (cmpRate ν) 0) atTop (𝓝 (1 / (1 + φ))) := by
      have h : Tendsto (fun ν : ℝ ↦ (1 : ℝ) / normConst φ (cmpRate ν))
          atTop (𝓝 (1 / (1 + φ))) :=
        tendsto_const_nhds.div (tendsto_normConst_cmpRate_atTop hφ) (by linarith)
      exact h.congr fun ν ↦ by rw [burdenPMF_zero]
    have hp1 : Tendsto (fun ν : ℝ ↦ burdenPMF φ (cmpRate ν) 1) atTop (𝓝 (φ / (1 + φ))) := by
      have h : Tendsto (fun ν : ℝ ↦ φ / normConst φ (cmpRate ν))
          atTop (𝓝 (φ / (1 + φ))) :=
        tendsto_const_nhds.div (tendsto_normConst_cmpRate_atTop hφ) (by linarith)
      exact h.congr fun ν ↦ by
        rw [burdenPMF_apply, burdenWeight_cmpRate, pow_one, Nat.factorial_one, Nat.cast_one,
          Real.one_rpow, div_one]
    have htail_pmf : Tendsto
        (fun ν : ℝ ↦ ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2))
        atTop (𝓝 0) := by
      have hdiv : Tendsto
          (fun ν : ℝ ↦ (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenWeight φ (cmpRate ν) (j + 2)) /
            normConst φ (cmpRate ν)) atTop (𝓝 (0 / (1 + φ))) :=
        (tendsto_tail_mul_burdenWeight_cmpRate hφ).div
          (tendsto_normConst_cmpRate_atTop hφ) (by linarith)
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν _
      rw [← tsum_div_const]
      refine tsum_congr fun j ↦ ?_
      rw [burdenPMF_apply, mul_div_assoc]
    have hnum := ((hp0.const_mul 2).mul hp1).add (htail_pmf.const_mul 2)
    have hden := (tendsto_burdenMean_cmpRate_atTop hφ).const_mul 2
    have hdiv := hnum.div hden (mul_ne_zero two_ne_zero (div_pos hφ (by linarith)).ne')
    have hlim : (2 * (1 / (1 + φ)) * (φ / (1 + φ)) + 2 * 0) / (2 * (φ / (1 + φ))) =
        1 / (1 + φ) := by
      have h1φ : (1 + φ : ℝ) ≠ 0 := by linarith
      field_simp [hφ.ne', h1φ]
      ring
    exact hlim ▸ hdiv.congr fun _ ↦ rfl
  have hev_le_upper : ∀ᶠ ν : ℝ in atTop,
      giniIndex (cmpRealMeasure φ ν) ≤
        (2 * burdenPMF φ (cmpRate ν) 0 * burdenPMF φ (cmpRate ν) 1 +
          2 * (∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2))) /
        (2 * burdenMean φ (cmpRate ν)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hσ := isAdmissibleDeathRate_cmpRate hν
    have hfm : HasFiniteFirstMoment (cmpRealMeasure φ ν) := by
      rw [cmpRealMeasure_def]
      exact hasFiniteFirstMoment_burdenRealMeasure hφ.le hσ
    have hmean_eq : ∫ x, x ∂(cmpRealMeasure φ ν) = burdenMean φ (cmpRate ν) := by
      rw [cmpRealMeasure_def, integral_id_burdenRealMeasure hφ.le hσ]
    have hmean_pos : 0 < burdenMean φ (cmpRate ν) := burdenMean_pos hφ hσ
    rw [giniIndex_eq_integral_abs_sub_prod hfm, hmean_eq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set μ := burdenMeasure φ (cmpRate ν)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_burdenMeasure hφ.le hσ
    have hmap : cmpRealMeasure φ ν = μ.map Nat.cast := by
      rw [cmpRealMeasure_def, burdenRealMeasure_def]
    have hid_μ : Integrable (fun n : ℕ ↦ (n : ℝ)) μ := by
      rw [integrable_burdenMeasure_iff hφ.le hσ]
      simpa only [Real.norm_eq_abs, Nat.abs_cast, mul_comm] using
        summable_natCast_mul_burdenPMF hφ.le hσ
    have habs_int : Integrable (fun q : ℕ × ℕ ↦ |(q.1 : ℝ) - (q.2 : ℝ)|) (μ.prod μ) :=
      ((hid_μ.comp_fst μ).sub (hid_μ.comp_snd μ)).abs
    have hprod_eq :
        ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((μ.map Nat.cast).prod (μ.map Nat.cast)) =
          ∫ q : ℕ × ℕ, |(q.1 : ℝ) - (q.2 : ℝ)| ∂(μ.prod μ) := by
      have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
      have hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
          ((μ.prod μ).map (Prod.map Nat.cast Nat.cast)) :=
        (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.aestronglyMeasurable
      rw [Measure.map_prod_map μ μ hm hm, integral_map (hm.prodMap hm).aemeasurable hf]
      rfl
    rw [hmap, hprod_eq]
    set f₁ : ℕ × ℕ → ℝ := fun q ↦ if q.1 = 0 ∧ q.2 = 1 then 1 else 0
    set f₂ : ℕ × ℕ → ℝ := fun q ↦ if q.1 = 1 ∧ q.2 = 0 then 1 else 0
    set g : ℕ → ℝ := fun n ↦ if 2 ≤ n then (n : ℝ) else 0
    set f₃ : ℕ × ℕ → ℝ := fun q ↦ g q.1
    set f₄ : ℕ × ℕ → ℝ := fun q ↦ g q.2
    have hf₁ : Integrable f₁ (μ.prod μ) :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (0, 1)) |>.congr
        (ae_of_all _ fun q ↦ by
          by_cases hq : q = (0, 1)
          · simp [f₁, hq]
          · have hq' : ¬(q.1 = 0 ∧ q.2 = 1) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
            simp [f₁, hq, hq'])
    have hf₂ : Integrable f₂ (μ.prod μ) :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (1, 0)) |>.congr
        (ae_of_all _ fun q ↦ by
          by_cases hq : q = (1, 0)
          · simp [f₂, hq]
          · have hq' : ¬(q.1 = 1 ∧ q.2 = 0) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
            simp [f₂, hq, hq'])
    have hg_int : Integrable g μ := by
      refine hid_μ.mono' (measurable_from_top.aestronglyMeasurable) (ae_of_all _ fun n ↦ ?_)
      dsimp only [g]
      split_ifs <;> simp
    have hf₃ : Integrable f₃ (μ.prod μ) := hg_int.comp_fst μ
    have hf₄ : Integrable f₄ (μ.prod μ) := hg_int.comp_snd μ
    have hpt : ∀ q : ℕ × ℕ, |(q.1 : ℝ) - (q.2 : ℝ)| ≤ f₁ q + f₂ q + f₃ q + f₄ q :=
      fun q ↦ nat_abs_sub_le_split q.1 q.2
    have hmono : ∫ q : ℕ × ℕ, |(q.1 : ℝ) - (q.2 : ℝ)| ∂(μ.prod μ) ≤
        ∫ q : ℕ × ℕ, (f₁ q + f₂ q + f₃ q + f₄ q) ∂(μ.prod μ) :=
      integral_mono habs_int (((hf₁.add hf₂).add hf₃).add hf₄) hpt
    have hsum_eq :
        ∫ q : ℕ × ℕ, (f₁ q + f₂ q + f₃ q + f₄ q) ∂(μ.prod μ) =
          (∫ q : ℕ × ℕ, f₁ q ∂(μ.prod μ)) + (∫ q : ℕ × ℕ, f₂ q ∂(μ.prod μ)) +
            (∫ q : ℕ × ℕ, f₃ q ∂(μ.prod μ)) + (∫ q : ℕ × ℕ, f₄ q ∂(μ.prod μ)) := by
      have h123 : ∫ q : ℕ × ℕ, ((f₁ q + f₂ q + f₃ q) + f₄ q) ∂(μ.prod μ) =
          (∫ q : ℕ × ℕ, (f₁ q + f₂ q + f₃ q) ∂(μ.prod μ)) +
            ∫ q : ℕ × ℕ, f₄ q ∂(μ.prod μ) := integral_add ((hf₁.add hf₂).add hf₃) hf₄
      have h12 : ∫ q : ℕ × ℕ, ((f₁ q + f₂ q) + f₃ q) ∂(μ.prod μ) =
          (∫ q : ℕ × ℕ, (f₁ q + f₂ q) ∂(μ.prod μ)) +
            ∫ q : ℕ × ℕ, f₃ q ∂(μ.prod μ) := integral_add (hf₁.add hf₂) hf₃
      have h1 : ∫ q : ℕ × ℕ, (f₁ q + f₂ q) ∂(μ.prod μ) =
          (∫ q : ℕ × ℕ, f₁ q ∂(μ.prod μ)) + ∫ q : ℕ × ℕ, f₂ q ∂(μ.prod μ) :=
        integral_add hf₁ hf₂
      linarith
    have hf₁_eq :
        ∫ q : ℕ × ℕ, f₁ q ∂(μ.prod μ) =
          burdenPMF φ (cmpRate ν) 0 * burdenPMF φ (cmpRate ν) 1 := by
      have hcon : f₁ = ({(0, 1)} : Set (ℕ × ℕ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext q
        by_cases hq : q = (0, 1)
        · simp [f₁, hq]
        · have hq' : ¬(q.1 = 0 ∧ q.2 = 1) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
          simp [f₁, hq, hq']
      rw [hcon, integral_indicator (measurableSet_singleton (0, 1)), setIntegral_const, smul_eq_mul,
        mul_one, show ({(0, 1)} : Set (ℕ × ℕ)) = {(0 : ℕ)} ×ˢ {(1 : ℕ)} from by ext ⟨a, b⟩; simp,
        measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, burdenMeasure_real_singleton hφ.le hσ 0,
        burdenMeasure_real_singleton hφ.le hσ 1]
    have hf₂_eq :
        ∫ q : ℕ × ℕ, f₂ q ∂(μ.prod μ) =
          burdenPMF φ (cmpRate ν) 1 * burdenPMF φ (cmpRate ν) 0 := by
      have hcon : f₂ = ({(1, 0)} : Set (ℕ × ℕ)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext q
        by_cases hq : q = (1, 0)
        · simp [f₂, hq]
        · have hq' : ¬(q.1 = 1 ∧ q.2 = 0) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
          simp [f₂, hq, hq']
      rw [hcon, integral_indicator (measurableSet_singleton (1, 0)), setIntegral_const, smul_eq_mul,
        mul_one, show ({(1, 0)} : Set (ℕ × ℕ)) = {(1 : ℕ)} ×ˢ {(0 : ℕ)} from by ext ⟨a, b⟩; simp,
        measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, burdenMeasure_real_singleton hφ.le hσ 1,
        burdenMeasure_real_singleton hφ.le hσ 0]
    have hg_eq : ∫ n : ℕ, g n ∂μ =
        ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2) := by
      rw [integral_burdenMeasure hφ.le hσ]
      have hs_g : Summable (fun n : ℕ ↦ burdenPMF φ (cmpRate ν) n * g n) := by
        have hs_norm : Summable (fun n : ℕ ↦ burdenPMF φ (cmpRate ν) n * ‖g n‖) :=
          (integrable_burdenMeasure_iff hφ.le hσ).mp hg_int
        refine hs_norm.congr fun n ↦ ?_
        dsimp only [g]
        split_ifs <;> simp
      rw [← hs_g.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
      have hg0 : g 0 = 0 := by simp [g]
      have hg1 : g 1 = 0 := by simp [g]
      rw [hg0, hg1, mul_zero, mul_zero, zero_add, zero_add]
      refine tsum_congr fun j ↦ ?_
      have hj : 2 ≤ j + 2 := by omega
      simp only [g, hj, ↓reduceIte]
      ring
    have hf₃_eq : ∫ q : ℕ × ℕ, f₃ q ∂(μ.prod μ) =
        ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2) := by
      rw [integral_prod _ hf₃]
      simp only [f₃, integral_const, probReal_univ, one_smul, hg_eq]
    have hf₄_eq : ∫ q : ℕ × ℕ, f₄ q ∂(μ.prod μ) =
        ∑' j : ℕ, ((j + 2 : ℕ) : ℝ) * burdenPMF φ (cmpRate ν) (j + 2) := by
      rw [integral_prod_symm _ hf₄]
      simp only [f₄, integral_const, probReal_univ, one_smul, hg_eq]
    rw [hsum_eq, hf₁_eq, hf₂_eq, hf₃_eq, hf₄_eq] at hmono
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_pietraIndex_cmpRealMeasure_atTop hφ)
    hgin_upper hev_pietra hev_le_upper

end FixedRateDispersionLimits

/-! ### 2. Fixed-`φ` non-monotonicity of Conway–Maxwell–Poisson indices in `ν` -/

section FixedRateDispersionNonMonotonicity

private lemma pow_inv_thirtyTwo (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 32)) ^ 32 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma ten_pow_thirtyTwo_rpow :
    (((10 ^ 32 : ℕ) : ℝ)) ^ ((1 : ℝ) / 32) = 10 := by
  have h1 : (((10 ^ 32 : ℕ) : ℝ)) = (10 : ℝ) ^ (32 : ℕ) := by norm_cast
  rw [h1, ← Real.rpow_natCast (10 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma four_pow_thirtyTwo_mul_cmpRate_lt_five :
    (((4 ^ 32 : ℕ) : ℝ)) * cmpRate (1 / 32) (4 ^ 32) < 10 / 2 := by
  have h1 : (((4 ^ 32 : ℕ) : ℝ)) = (4 : ℝ) ^ (32 : ℕ) := by norm_cast
  rw [cmpRate_apply, h1, ← Real.rpow_one_add' (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ 32)
    (by norm_num), show (1 : ℝ) + (1 / 32 - 1) = (1 : ℝ) / 32 by norm_num,
    ← Real.rpow_natCast (4 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma pietraIndex_cmpRealMeasure_ten_poisson :
    1 / 10 < pietraIndex (cmpRealMeasure 10 1) := by
  have hσ := isAdmissibleDeathRate_cmpRate zero_lt_one
  have hmean : burdenMean 10 (cmpRate 1) = 10 := burdenMean_cmpRate_one (by norm_num)
  rw [cmpRealMeasure_def, pietraIndex_burdenRealMeasure (by norm_num) hσ, hmean]
  set p : ℕ → ℝ := burdenPMF 10 (cmpRate 1)
  have hZ : normConst 10 (cmpRate 1) = Real.exp 10 := by
    rw [normConst_def, Real.exp_eq_exp_ℝ]
    exact (tsum_congr fun m ↦ by rw [burdenWeight_cmpRate, Real.rpow_one]).trans
      (NormedSpace.expSeries_div_hasSum_exp 10).tsum_eq
  have hp_eq (m : ℕ) : p m = (10 ^ m / (m.factorial : ℝ)) / Real.exp 10 := by
    dsimp only [p]
    rw [burdenPMF_apply, burdenWeight_cmpRate, Real.rpow_one, hZ]
  have hzero_sum : ∑' m : ℕ, ((m : ℝ) - 10) * p m = 0 := by
    have hs1 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
    have hs2 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10
    have hsub := hs1.tsum_sub hs2
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - 10) * p m) =
        fun m : ℕ ↦ (m : ℝ) * p m - 10 * p m := funext fun m ↦ by ring
    rw [hcongr, hsub, ← burdenMean_def, hmean, tsum_mul_left, tsum_burdenPMF (by norm_num) hσ]
    ring
  have hs_sub : Summable (fun m : ℕ ↦ ((m : ℝ) - 10) * p m) := by
    have hs1 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
    have hs2 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10
    simpa only [sub_mul] using hs1.sub hs2
  have hsplit := hs_sub.sum_add_tsum_nat_add 10
  rw [hzero_sum] at hsplit
  have htail : ∑' j : ℕ, (((j + 10 : ℕ) : ℝ) - 10) * p (j + 10) =
      ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m := by
    have hs_neg : ∑ m ∈ Finset.range 10, ((m : ℝ) - 10) * p m =
        -∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hs_neg] at hsplit
    linarith
  have hs_abs : Summable (fun m : ℕ ↦ |(m : ℝ) - 10| * p m) := by
    have hs1 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
    have hs2 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _)
      (burdenPMF_nonneg (by norm_num) hσ m)) (fun m ↦ ?_) (hs1.add hs2)
    calc |(m : ℝ) - 10| * p m ≤ (|(m : ℝ)| + |10|) * p m :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (burdenPMF_nonneg (by norm_num) hσ m)
      _ = (m : ℝ) * p m + 10 * p m := by rw [Nat.abs_cast, abs_of_pos (by norm_num), add_mul]
  have habs_split := (hs_abs.sum_add_tsum_nat_add 10).symm
  have hfin_abs : ∑ m ∈ Finset.range 10, |(m : ℝ) - 10| * p m =
      ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm10 : (m : ℝ) ≤ 10 := by exact_mod_cast (Finset.mem_range.mp hm).le
    rw [abs_of_nonpos (sub_nonpos.mpr hm10), neg_sub]
  have htail_abs : ∑' j : ℕ, |((j + 10 : ℕ) : ℝ) - 10| * p (j + 10) =
      ∑' j : ℕ, (((j + 10 : ℕ) : ℝ) - 10) * p (j + 10) := by
    refine tsum_congr fun j ↦ ?_
    have hj10 : (10 : ℝ) ≤ ((j + 10 : ℕ) : ℝ) := by norm_cast; omega
    rw [abs_of_nonneg (sub_nonneg.mpr hj10)]
  have hsum_abs_eq : ∑' m : ℕ, |(m : ℝ) - 10| * p m =
      2 * ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m := by
    rw [habs_split, hfin_abs, htail_abs, htail]
    ring
  have htelescoping : ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * (10 ^ m / (m.factorial : ℝ)) =
      (10 ^ 10 : ℝ) / ((9 : ℕ).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hfin_eq : ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m =
      ((10 ^ 10 : ℝ) / ((9 : ℕ).factorial : ℝ)) / Real.exp 10 := by
    have hcongr : ∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * p m =
        (∑ m ∈ Finset.range 10, (10 - (m : ℝ)) * (10 ^ m / (m.factorial : ℝ))) / Real.exp 10 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hp_eq m]
      ring
    rw [hcongr, htelescoping]
  rw [hsum_abs_eq, hfin_eq]
  have hexp_lt : Real.exp 10 < (272 / 100 : ℝ) ^ 10 := by
    have h1 : Real.exp 1 < (272 / 100 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
    have hpow : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    exact pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have hpietra_eq :
      (2 * (((10 ^ 10 : ℝ) / ((9 : ℕ).factorial : ℝ)) / Real.exp 10)) / (2 * 10) =
        ((10 ^ 9 : ℝ) / ((9 : ℕ).factorial : ℝ)) / Real.exp 10 := by
    have hexp_ne : Real.exp 10 ≠ 0 := (Real.exp_pos 10).ne'
    field_simp [hexp_ne]
  rw [hpietra_eq, lt_div_iff₀ (Real.exp_pos 10)]
  have hbound : (1 / 10 : ℝ) * (272 / 100 : ℝ) ^ 10 < (10 ^ 9 : ℝ) / ((9 : ℕ).factorial : ℝ) := by
    norm_num [Nat.factorial]
  exact (mul_lt_mul_of_pos_left hexp_lt (by norm_num)).trans hbound

private lemma pietraIndex_cmpRealMeasure_ten_inv32 :
    pietraIndex (cmpRealMeasure 10 (1 / 32)) < 1 / 20 := by
  have hν : (0 : ℝ) < 1 / 32 := by norm_num
  have hσ := isAdmissibleDeathRate_cmpRate hν
  set p : ℕ → ℝ := burdenPMF 10 (cmpRate (1 / 32))
  set μ : ℝ := burdenMean 10 (cmpRate (1 / 32))
  have hp_nn : ∀ m : ℕ, 0 ≤ p m := fun m ↦ burdenPMF_nonneg (by norm_num) hσ m
  have hp_succ (k : ℕ) : ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1) = 10 * p k := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hZ_ne : normConst 10 (cmpRate (1 / 32)) ≠ 0 := (normConst_pos (by norm_num) hσ).ne'
    have hk_fac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hrpow_mul : ((k + 1).factorial : ℝ) ^ ((1 : ℝ) / 32) =
        ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * (k.factorial : ℝ) ^ ((1 : ℝ) / 32) := by
      rw [hk_fac, Real.mul_rpow hk_pos.le hfac_pos.le]
    have hr1 : ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    have hr2 : (k.factorial : ℝ) ^ ((1 : ℝ) / 32) ≠ 0 := (Real.rpow_pos_of_pos hfac_pos _).ne'
    dsimp only [p]
    rw [burdenPMF_apply, burdenPMF_apply, burdenWeight_cmpRate, burdenWeight_cmpRate, pow_succ,
      hrpow_mul]
    field_simp [hZ_ne, hr1, hr2]
  have hs_rpow : Summable (fun m : ℕ ↦ (m : ℝ) ^ ((1 : ℝ) / 32) * p m) := by
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1)) :=
      ((summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10).congr fun k ↦
        (hp_succ k).symm
    exact (summable_nat_add_iff 1).mp hshift
  have hsum_rpow : ∑' m : ℕ, (m : ℝ) ^ ((1 : ℝ) / 32) * p m = 10 := by
    rw [hs_rpow.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_mul, zero_add]
    simp_rw [hp_succ, tsum_mul_left]
    dsimp only [p]
    rw [tsum_burdenPMF (by norm_num) hσ, mul_one]
  have hs_mul_rpow : Summable (fun m : ℕ ↦ (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 32) * p m) := by
    have hdom : Summable (fun k : ℕ ↦ 10 * ((k : ℝ) * p k + p k)) :=
      ((summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ).add
        (summable_burdenPMF (φ := 10) (by norm_num) hσ)).mul_left 10
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
        ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1)) := by
      refine hdom.congr fun k ↦ ?_
      calc 10 * ((k : ℝ) * p k + p k) = ((k + 1 : ℕ) : ℝ) * (10 * p k) := by
            push_cast; ring
        _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1)) := by
            rw [hp_succ k]
        _ = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1) := by ring
    exact (summable_nat_add_iff 1).mp hshift
  have hsum_mul_rpow : ∑' m : ℕ, (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 32) * p m = 10 * (μ + 1) := by
    rw [hs_mul_rpow.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add]
    have hcongr : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 32) * p (k + 1)) =
        fun k : ℕ ↦ 10 * ((k : ℝ) * p k) + 10 * p k := by
      ext k
      rw [mul_assoc, hp_succ k]
      push_cast
      ring
    rw [hcongr, ((summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10).tsum_add
      ((summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10), tsum_mul_left, tsum_mul_left,
      ← burdenMean_def, tsum_burdenPMF (by norm_num) hσ]
    change 10 * μ + 10 * 1 = 10 * (μ + 1)
    ring
  set c : ℝ := ((10 ^ 32 : ℕ) : ℝ)
  set N₀ : ℕ := 2 * 10 ^ 32
  have hc_pos : 0 < c := by positivity
  have hs_cov : Summable (fun m : ℕ ↦ ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m) := by
    have hs1 := hs_mul_rpow
    have hs2 := (summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10
    have hs3 := hs_rpow.mul_left c
    have hs4 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left (10 * c)
    refine (((hs1.sub hs2).sub hs3).add hs4).congr fun m ↦ by ring
  have hcov_nn : ∀ m : ℕ, 0 ≤ ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m := by
    intro m
    refine mul_nonneg ?_ (hp_nn m)
    rw [← ten_pow_thirtyTwo_rpow]
    rcases le_total (m : ℝ) c with hm | hm
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm)
        (sub_nonpos.mpr (Real.rpow_le_rpow (Nat.cast_nonneg m) hm (by norm_num)))
    · exact mul_nonneg (sub_nonneg.mpr hm)
        (sub_nonneg.mpr (Real.rpow_le_rpow hc_pos.le hm (by norm_num)))
  have hsum_cov : ∑' m : ℕ, ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m = 10 := by
    have hs1 := hs_mul_rpow
    have hs2 := (summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ).mul_left 10
    have hs3 := hs_rpow.mul_left c
    have hs4 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left (10 * c)
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m) =
        fun m : ℕ ↦ ((m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 32) * p m - 10 * ((m : ℝ) * p m)) -
          c * ((m : ℝ) ^ ((1 : ℝ) / 32) * p m) + 10 * c * p m := funext fun m ↦ by ring
    rw [hcongr, ((hs1.sub hs2).sub hs3).tsum_add hs4, (hs1.sub hs2).tsum_sub hs3,
      hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left, hsum_mul_rpow, hsum_rpow,
      ← burdenMean_def, tsum_burdenPMF (by norm_num) hσ]
    change (10 * (μ + 1) - 10 * μ) - c * 10 + 10 * c * 1 = 10
    ring
  have hfin_cov_le : ∑ m ∈ Finset.range (N₀ + 1),
      ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m ≤ 10 :=
    (hs_cov.sum_le_tsum (Finset.range (N₀ + 1)) (fun m _ ↦ hcov_nn m)).trans_eq hsum_cov
  have htail_cov_le : ∑' j : ℕ,
      (((j + (N₀ + 1) : ℕ) : ℝ) - c) * (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10) *
        p (j + (N₀ + 1)) ≤ 10 := by
    have hsplit := hs_cov.sum_add_tsum_nat_add (N₀ + 1)
    have hnn : 0 ≤ ∑ m ∈ Finset.range (N₀ + 1),
        ((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m :=
      Finset.sum_nonneg fun m _ ↦ hcov_nn m
    linarith
  have hs_abs_c : Summable (fun m : ℕ ↦ |(m : ℝ) - c| * p m) := by
    have hs1 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
    have hs2 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left c
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (hp_nn m)) (fun m ↦ ?_)
      (hs1.add hs2)
    calc |(m : ℝ) - c| * p m ≤ (|(m : ℝ)| + |c|) * p m :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (hp_nn m)
      _ = (m : ℝ) * p m + c * p m := by
          rw [Nat.abs_cast, abs_of_pos hc_pos, add_mul]
  have hhead_abs : ∑ m ∈ Finset.range (N₀ + 1), |(m : ℝ) - c| * p m ≤ 8 * (10 : ℝ) ^ 16 := by
    have hsq_le : ∀ m ∈ Finset.range (N₀ + 1),
        ((m : ℝ) - c) ^ 2 * p m ≤
          (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ 2 * c := by
        have hm' : m ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        dsimp only [c]
        push_cast
        exact_mod_cast (show m ≤ 2 * 10 ^ 32 from hm')
      set a : ℝ := (m : ℝ) ^ ((1 : ℝ) / 32)
      have ha_nn : 0 ≤ a := Real.rpow_nonneg (Nat.cast_nonneg m) _
      have ha_le : a ≤ (2 * c) ^ ((1 : ℝ) / 32) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by norm_num)
      have hc_le : (10 : ℝ) ≤ (2 * c) ^ ((1 : ℝ) / 32) := by
        rw [← ten_pow_thirtyTwo_rpow]
        exact Real.rpow_le_rpow hc_pos.le (by linarith) (by norm_num)
      have hgeom : (m : ℝ) - c = (a - 10) * ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i) := by
        have ha32 : a ^ 32 = (m : ℝ) := pow_inv_thirtyTwo (m : ℝ) (Nat.cast_nonneg m)
        have hb32 : (10 : ℝ) ^ 32 = c := by dsimp [c]; norm_cast
        rw [← ha32, ← hb32]
        simpa only [Nat.sub_add_cancel (by norm_num : 1 ≤ 32)] using
          (geom_sum₂_mul a 10 32).symm.trans (by ring)
      have hsum_le : ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i) ≤
          32 * ((2 * c) ^ ((1 : ℝ) / 32)) ^ 31 := by
        calc ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i)
            ≤ ∑ i ∈ Finset.range 32,
                ((2 * c) ^ ((1 : ℝ) / 32)) ^ i * ((2 * c) ^ ((1 : ℝ) / 32)) ^ (31 - i) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul (pow_le_pow_left₀ ha_nn ha_le i) (pow_le_pow_left₀ (by norm_num) hc_le _)
                  (by positivity) (by positivity)
          _ = ∑ _ ∈ Finset.range 32, ((2 * c) ^ ((1 : ℝ) / 32)) ^ 31 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
          _ = 32 * ((2 * c) ^ ((1 : ℝ) / 32)) ^ 31 := by simp
      have hbound_pow : ((2 * c) ^ ((1 : ℝ) / 32)) ^ 31 ≤ 2 * (10 : ℝ) ^ 31 := by
        rw [← Real.rpow_natCast ((2 * c) ^ ((1 : ℝ) / 32)) 31,
          ← Real.rpow_mul (by positivity)]
        have h2c : 2 * c = 2 * (10 : ℝ) ^ 32 := by dsimp [c]; norm_cast
        rw [h2c, Real.mul_rpow (by norm_num) (by positivity)]
        have h2_le : (2 : ℝ) ^ (((1 : ℝ) / 32) * (31 : ℕ)) ≤ 2 := by
          calc (2 : ℝ) ^ (((1 : ℝ) / 32) * (31 : ℕ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have h10_eq : ((10 : ℝ) ^ 32) ^ (((1 : ℝ) / 32) * (31 : ℕ)) = (10 : ℝ) ^ 31 := by
          rw [← Real.rpow_natCast (10 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h10_eq]
        exact mul_le_mul_of_nonneg_right h2_le (by positivity)
      have hcoef : ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i) ≤ 64 * (10 : ℝ) ^ 31 :=
        hsum_le.trans ((mul_le_mul_of_nonneg_left hbound_pow (by norm_num)).trans_eq (by ring))
      have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      have hmc_sq : ((m : ℝ) - c) ^ 2 ≤ (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * (a - 10)) := by
        rcases le_total (m : ℝ) c with hm_c | hm_c
        · have ha10 : a - 10 ≤ 0 := by
            rw [← ten_pow_thirtyTwo_rpow]
            exact sub_nonpos.mpr (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_c (by norm_num))
          have h1 : 0 ≤ -((m : ℝ) - c) := by linarith
          have h2 : -((m : ℝ) - c) =
              (-(a - 10)) * ∑ i ∈ Finset.range 32, a ^ i * (10 : ℝ) ^ (31 - i) := by
            rw [hgeom]; ring
          have h3 : -((m : ℝ) - c) ≤ (-(a - 10)) * (64 * (10 : ℝ) ^ 31) := by
            rw [h2]
            exact mul_le_mul_of_nonneg_left hcoef (neg_nonneg.mpr ha10)
          calc ((m : ℝ) - c) ^ 2 = (-((m : ℝ) - c)) * (-((m : ℝ) - c)) := by ring
            _ ≤ (-((m : ℝ) - c)) * ((-(a - 10)) * (64 * (10 : ℝ) ^ 31)) :=
              mul_le_mul_of_nonneg_left h3 h1
            _ = (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * (a - 10)) := by ring
        · have ha10 : 0 ≤ a - 10 := by
            rw [← ten_pow_thirtyTwo_rpow]
            exact sub_nonneg.mpr (Real.rpow_le_rpow hc_pos.le hm_c (by norm_num))
          have h1 : 0 ≤ (m : ℝ) - c := sub_nonneg.mpr hm_c
          have h2 : (m : ℝ) - c ≤ (a - 10) * (64 * (10 : ℝ) ^ 31) := by
            rw [hgeom]
            exact mul_le_mul_of_nonneg_left hcoef ha10
          calc ((m : ℝ) - c) ^ 2 = ((m : ℝ) - c) * ((m : ℝ) - c) := by ring
            _ ≤ ((m : ℝ) - c) * ((a - 10) * (64 * (10 : ℝ) ^ 31)) :=
              mul_le_mul_of_nonneg_left h2 h1
            _ = (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * (a - 10)) := by ring
      calc ((m : ℝ) - c) ^ 2 * p m
          ≤ (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * (a - 10)) * p m :=
            mul_le_mul_of_nonneg_right hmc_sq (hp_nn m)
        _ = (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * (a - 10) * p m) := by ring
    have hsum_sq : ∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) - c) ^ 2 * p m ≤
        64 * (10 : ℝ) ^ 32 := by
      have h1 : ∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) - c) ^ 2 * p m ≤
          ∑ m ∈ Finset.range (N₀ + 1),
            (64 * (10 : ℝ) ^ 31) * (((m : ℝ) - c) * ((m : ℝ) ^ ((1 : ℝ) / 32) - 10) * p m) :=
        Finset.sum_le_sum hsq_le
      rw [← Finset.mul_sum] at h1
      calc ∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) - c) ^ 2 * p m
          ≤ (64 * (10 : ℝ) ^ 31) * 10 :=
            h1.trans (mul_le_mul_of_nonneg_left hfin_cov_le (by positivity))
        _ = 64 * (10 : ℝ) ^ 32 := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N₀ + 1))
      (fun m ↦ |(m : ℝ) - c| * Real.sqrt (p m)) (fun m ↦ Real.sqrt (p m))
    have hcs1 : ∑ m ∈ Finset.range (N₀ + 1), (|(m : ℝ) - c| * Real.sqrt (p m)) * Real.sqrt (p m) =
        ∑ m ∈ Finset.range (N₀ + 1), |(m : ℝ) - c| * p m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, Real.mul_self_sqrt (hp_nn m)]
    have hcs2 : ∑ m ∈ Finset.range (N₀ + 1), (|(m : ℝ) - c| * Real.sqrt (p m)) ^ 2 =
        ∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) - c) ^ 2 * p m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn m)]
    have hcs3 : ∑ m ∈ Finset.range (N₀ + 1), (Real.sqrt (p m)) ^ 2 ≤ 1 := by
      have h3 : ∑ m ∈ Finset.range (N₀ + 1), (Real.sqrt (p m)) ^ 2 =
          ∑ m ∈ Finset.range (N₀ + 1), p m :=
        Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (hp_nn m)
      rw [h3]
      exact ((summable_burdenPMF (φ := 10) (by norm_num) hσ).sum_le_tsum (Finset.range (N₀ + 1))
        (fun m _ ↦ hp_nn m)).trans_eq (tsum_burdenPMF (by norm_num) hσ)
    rw [hcs1, hcs2] at hcs
    have hsq_head : (∑ m ∈ Finset.range (N₀ + 1), |(m : ℝ) - c| * p m) ^ 2 ≤
        (8 * (10 : ℝ) ^ 16) ^ 2 := by
      have hmul : (∑ m ∈ Finset.range (N₀ + 1), ((m : ℝ) - c) ^ 2 * p m) *
          (∑ m ∈ Finset.range (N₀ + 1), (Real.sqrt (p m)) ^ 2) ≤ (64 * (10 : ℝ) ^ 32) * 1 :=
        mul_le_mul hsum_sq hcs3 (Finset.sum_nonneg fun m _ ↦ by positivity) (by positivity)
      exact hcs.trans (hmul.trans_eq (by ring))
    have hnn_head : 0 ≤ ∑ m ∈ Finset.range (N₀ + 1), |(m : ℝ) - c| * p m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (hp_nn m)
    nlinarith
  have htail_abs : ∑' j : ℕ, |((j + (N₀ + 1) : ℕ) : ℝ) - c| * p (j + (N₀ + 1)) ≤ 64 := by
    have h2_gt : (65 / 64 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 32) := by
      have hpow : ((65 / 64 : ℝ)) ^ (32 : ℕ) < 2 := by norm_num
      have h1 : ((65 / 64 : ℝ)) = (((65 / 64 : ℝ)) ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) := by
        rw [← Real.rpow_natCast (65 / 64 : ℝ) 32, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1]
      exact Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    have hle_j : ∀ j : ℕ, |((j + (N₀ + 1) : ℕ) : ℝ) - c| * p (j + (N₀ + 1)) ≤
        (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) *
          (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10) * p (j + (N₀ + 1))) := by
      intro j
      have hm_gt : 2 * c < ((j + (N₀ + 1) : ℕ) : ℝ) := by
        have hj' : 2 * 10 ^ 32 < j + (N₀ + 1) := by omega
        dsimp only [c]
        push_cast
        exact_mod_cast (show 2 * 10 ^ 32 < j + (N₀ + 1) from hj')
      have hm_gt_c : c < ((j + (N₀ + 1) : ℕ) : ℝ) := by linarith
      rw [abs_of_pos (sub_pos.mpr hm_gt_c)]
      have hrpow_gt : (65 / 64 : ℝ) * 10 < ((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) := by
        have h1 : (2 * c) ^ ((1 : ℝ) / 32) < ((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) :=
          Real.rpow_lt_rpow (by positivity) hm_gt (by norm_num)
        rw [Real.mul_rpow (by norm_num) hc_pos.le, ten_pow_thirtyTwo_rpow] at h1
        exact (mul_lt_mul_of_pos_right h2_gt (by norm_num)).trans h1
      have hgap : (10 / 64 : ℝ) ≤ ((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10 := by linarith
      have h1 : ((j + (N₀ + 1) : ℕ) : ℝ) - c ≤
          (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) *
            (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10)) := by
        calc ((j + (N₀ + 1) : ℕ) : ℝ) - c
            = (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) * (10 / 64 : ℝ)) := by ring
          _ ≤ (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) *
              (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgap (sub_pos.mpr hm_gt_c).le) (by norm_num)
      calc (((j + (N₀ + 1) : ℕ) : ℝ) - c) * p (j + (N₀ + 1))
          ≤ (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) *
              (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10)) * p (j + (N₀ + 1)) :=
            mul_le_mul_of_nonneg_right h1 (hp_nn _)
        _ = (64 / 10 : ℝ) * ((((j + (N₀ + 1) : ℕ) : ℝ) - c) *
              (((j + (N₀ + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) - 10) * p (j + (N₀ + 1))) := by ring
    have hs_tail_cov := ((summable_nat_add_iff (N₀ + 1)).mpr hs_cov).mul_left (64 / 10 : ℝ)
    have hts := ((summable_nat_add_iff (N₀ + 1)).mpr hs_abs_c).tsum_le_tsum hle_j hs_tail_cov
    rw [tsum_mul_left] at hts
    exact hts.trans ((mul_le_mul_of_nonneg_left htail_cov_le (by norm_num)).trans_eq (by norm_num))
  have hsum_c : ∑' m : ℕ, |(m : ℝ) - c| * p m ≤ 9 * (10 : ℝ) ^ 16 := by
    rw [← hs_abs_c.sum_add_tsum_nat_add (N₀ + 1)]
    linarith
  have hsum_mu : ∑' m : ℕ, |(m : ℝ) - μ| * p m ≤ 2 * ∑' m : ℕ, |(m : ℝ) - c| * p m := by
    have hdiff : |c - μ| ≤ ∑' m : ℕ, |(m : ℝ) - c| * p m := by
      have hsumm_c : Summable (fun m : ℕ ↦ (c - (m : ℝ)) * p m) := by
        have h1 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left c
        have h2 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
        simpa only [sub_mul] using h1.sub h2
      have hsum_eq : ∑' m : ℕ, (c - (m : ℝ)) * p m = c - μ := by
        have h1 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left c
        have h2 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
        have hcongr : (fun m : ℕ ↦ (c - (m : ℝ)) * p m) = fun m ↦ c * p m - (m : ℝ) * p m :=
          funext fun m ↦ by ring
        dsimp only [p]
        rw [hcongr, h1.tsum_sub h2, tsum_mul_left, tsum_burdenPMF (by norm_num) hσ, mul_one,
          ← burdenMean_def]
      rw [← hsum_eq]
      have hle_abs : ∀ m : ℕ, ‖(c - (m : ℝ)) * p m‖ ≤ |(m : ℝ) - c| * p m := fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg (hp_nn m)]
      have hnorm := norm_tsum_le_tsum_norm hsumm_c.norm
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (hsumm_c.norm.tsum_le_tsum hle_abs hs_abs_c)
    have hs_mu : Summable (fun m : ℕ ↦ |(m : ℝ) - μ| * p m) := by
      have hs1 := summable_natCast_mul_burdenPMF (φ := 10) (by norm_num) hσ
      have hs2 := (summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left |μ|
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _) (hp_nn m)) (fun m ↦ ?_)
        (hs1.add hs2)
      calc |(m : ℝ) - μ| * p m ≤ (|(m : ℝ)| + |μ|) * p m :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (hp_nn m)
        _ = (m : ℝ) * p m + |μ| * p m := by rw [Nat.abs_cast, add_mul]
    have hdom : Summable (fun m : ℕ ↦ |(m : ℝ) - c| * p m + |c - μ| * p m) :=
      hs_abs_c.add ((summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left |c - μ|)
    have hpt : ∀ m : ℕ, |(m : ℝ) - μ| * p m ≤ |(m : ℝ) - c| * p m + |c - μ| * p m := fun m ↦ by
      have htri : |(m : ℝ) - μ| ≤ |(m : ℝ) - c| + |c - μ| := abs_sub_le (m : ℝ) c μ
      exact (mul_le_mul_of_nonneg_right htri (hp_nn m)).trans_eq (add_mul _ _ _)
    have hts := hs_mu.tsum_le_tsum hpt hdom
    rw [hs_abs_c.tsum_add ((summable_burdenPMF (φ := 10) (by norm_num) hσ).mul_left |c - μ|)]
      at hts
    rw [tsum_mul_left, tsum_burdenPMF (by norm_num) hσ, mul_one] at hts
    linarith
  have hμ_gt : (((4 ^ 32 : ℕ) : ℝ)) / 3 < μ :=
    div_three_lt_burdenMean (by norm_num) hσ four_pow_thirtyTwo_mul_cmpRate_lt_five
  have hμ_pos : 0 < μ := burdenMean_pos (by norm_num) hσ
  rw [cmpRealMeasure_def, pietraIndex_burdenRealMeasure (by norm_num) hσ]
  rw [div_lt_iff₀ (by positivity)]
  have hnum_le : ∑' m : ℕ, |(m : ℝ) - μ| * p m ≤ 18 * (10 : ℝ) ^ 16 := by linarith
  have hden_gt : (2 * (1 / 20 : ℝ)) * ((((4 ^ 32 : ℕ) : ℝ)) / 3) < (1 / 20 : ℝ) * (2 * μ) := by
    nlinarith
  have hgap : (18 * (10 : ℝ) ^ 16) < (2 * (1 / 20 : ℝ)) * ((((4 ^ 32 : ℕ) : ℝ)) / 3) := by
    norm_num
  exact hnum_le.trans_lt (hgap.trans hden_gt)

/-- Fixed-rate non-monotonicity in the dispersion parameter `ν` (Section 2.3, Figure 1): at fixed
infection rate `φ = 10`, both the Pietra and Gini indices of `cmpRealMeasure 10 ν` strictly
increase from `ν = 1 / 32` to `ν = 1` (`Poisson(10)`) and then strictly drop below their `ν = 1`
values for all sufficiently large `ν`. -/
theorem exists_cmpRealMeasure_indices_nonmonotone_in_dispersion :
    ∃ ν₀ : ℝ, 1 < ν₀ ∧ ∀ ν : ℝ, ν₀ ≤ ν →
      pietraIndex (cmpRealMeasure 10 (1 / 32)) < pietraIndex (cmpRealMeasure 10 1) ∧
      pietraIndex (cmpRealMeasure 10 ν) < pietraIndex (cmpRealMeasure 10 1) ∧
      giniIndex (cmpRealMeasure 10 (1 / 32)) < giniIndex (cmpRealMeasure 10 1) ∧
      giniIndex (cmpRealMeasure 10 ν) < giniIndex (cmpRealMeasure 10 1) := by
  have hp_lim := (tendsto_pietraIndex_cmpRealMeasure_atTop (φ := 10) (by norm_num)).eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) / (1 + 10) < 1 / 10))
  have hg_lim := (tendsto_giniIndex_cmpRealMeasure_atTop (φ := 10) (by norm_num)).eventually
    (eventually_lt_nhds (by norm_num : (1 : ℝ) / (1 + 10) < 1 / 10))
  have hev := (eventually_gt_atTop (1 : ℝ)).and (hp_lim.and hg_lim)
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.mp hev
  obtain ⟨hν₀_gt, _⟩ := hν₀ ν₀ le_rfl
  refine ⟨ν₀, hν₀_gt, fun ν hν ↦ ?_⟩
  obtain ⟨_, hp_lt, hg_lt⟩ := hν₀ ν hν
  have hp1 : 1 / 10 < pietraIndex (cmpRealMeasure 10 1) := pietraIndex_cmpRealMeasure_ten_poisson
  have hfm_inv32 : HasFiniteFirstMoment (cmpRealMeasure 10 (1 / 32)) := by
    rw [cmpRealMeasure_def]
    exact hasFiniteFirstMoment_burdenRealMeasure (by norm_num)
      (isAdmissibleDeathRate_cmpRate (by norm_num))
  have hgini_inv32_lt : giniIndex (cmpRealMeasure 10 (1 / 32)) < 1 / 10 := by
    have h2p := giniIndex_le_two_mul_pietraIndex hfm_inv32
    linarith [pietraIndex_cmpRealMeasure_ten_inv32]
  have hfm_1 : HasFiniteFirstMoment (cmpRealMeasure 10 1) := by
    rw [cmpRealMeasure_def]
    exact hasFiniteFirstMoment_burdenRealMeasure (by norm_num)
      (isAdmissibleDeathRate_cmpRate zero_lt_one)
  have hmean_1 : 0 < ∫ x, x ∂(cmpRealMeasure 10 1) := by
    rw [cmpRealMeasure_def, integral_id_burdenRealMeasure (by norm_num)
      (isAdmissibleDeathRate_cmpRate zero_lt_one), burdenMean_cmpRate_one (by norm_num)]
    norm_num
  have hg1 : 1 / 10 < giniIndex (cmpRealMeasure 10 1) :=
    hp1.trans_le (pietraIndex_le_giniIndex hfm_1 hmean_1)
  exact ⟨pietraIndex_cmpRealMeasure_ten_inv32.trans (by linarith), hp_lt.trans hp1,
    hgini_inv32_lt.trans hg1, hg_lt.trans hg1⟩

end FixedRateDispersionNonMonotonicity

/-! ### 3. Discrete Bessel Pietra non-monotonicity in `μ` near `(ν, μ) = (0, 2)` -/

section BesselMeanNonMonotonicity

private lemma besselZero_weight (φ : ℝ) (m : ℕ) :
    burdenWeight φ (besselRate 0) m = φ ^ m / ((m.factorial : ℝ) ^ 2) := by
  have hdp : deathProd (besselRate 0) m = (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [deathProd_succ, ih, besselRate_apply, zero_add, Nat.factorial_succ, Nat.cast_mul,
        mul_comm]
  rw [burdenWeight_apply, hdp, sq]

private lemma besselZero_tail_le {φ : ℝ} (hφ : 0 ≤ φ) (hφ_lt : φ < 64) :
    (∑' j : ℕ, burdenWeight φ (besselRate 0) (j + 7)) ≤
      (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2) / (1 - φ / 64) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hstep : ∀ j : ℕ,
      burdenWeight φ (besselRate 0) (j + 7) ≤
        (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2) * (φ / 64) ^ j := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, besselZero_weight]
      norm_num
    | succ j ih =>
      rw [show j + 1 + 7 = (j + 7) + 1 by omega, burdenWeight_succ, besselRate_apply, zero_add,
        pow_succ' (φ / 64) j]
      have hden : (64 : ℝ) ≤ ((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ) := by
        have hj8 : (8 : ℝ) ≤ ((j + 7 + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      have hratio : φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ)) ≤ φ / 64 :=
        div_le_div_of_nonneg_left hφ (by norm_num) hden
      calc burdenWeight φ (besselRate 0) (j + 7) *
            (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ)))
          ≤ ((φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2) * (φ / 64) ^ j) * (φ / 64) :=
            mul_le_mul ih hratio (by positivity) (by positivity)
        _ = (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2) * ((φ / 64) * (φ / 64) ^ j) := by ring
  have hgeom := (hasSum_geometric_of_lt_one (div_nonneg hφ (by norm_num))
    ((div_lt_one (by norm_num)).mpr hφ_lt)).mul_left (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)
  have hs := (summable_nat_add_iff 7).mpr (summable_burdenWeight hφ hσ)
  rw [← div_eq_mul_inv] at hgeom
  exact (hs.tsum_le_tsum hstep hgeom.summable).trans_eq hgeom.tsum_eq

private lemma besselZero_mul_tail_le {φ : ℝ} (hφ : 0 ≤ φ) (hφ_lt : φ < 56) :
    (∑' j : ℕ, ((j + 7 : ℕ) : ℝ) * burdenWeight φ (besselRate 0) (j + 7)) ≤
      (7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)) / (1 - φ / 56) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hstep : ∀ j : ℕ,
      ((j + 7 : ℕ) : ℝ) * burdenWeight φ (besselRate 0) (j + 7) ≤
        (7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)) * (φ / 56) ^ j := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, besselZero_weight]
      norm_num
    | succ j ih =>
      have hsucc_w : burdenWeight φ (besselRate 0) ((j + 7) + 1) =
          burdenWeight φ (besselRate 0) (j + 7) *
            (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ))) := by
        rw [burdenWeight_succ, besselRate_apply, zero_add]
      have hden : (56 : ℝ) ≤ ((j + 7 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ) := by
        have h1 : (7 : ℝ) ≤ ((j + 7 : ℕ) : ℝ) := by norm_cast; omega
        have h2 : (8 : ℝ) ≤ ((j + 7 + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      have hr : (((j + 1 + 7 : ℕ) : ℝ) * (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ)))) ≤
          ((j + 7 : ℕ) : ℝ) * (φ / 56) := by
        have hpos1 : (0 : ℝ) < ((j + 7 + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((j + 7 : ℕ) : ℝ) := by positivity
        have heq : ((j + 1 + 7 : ℕ) : ℝ) *
              (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ))) =
            ((j + 7 : ℕ) : ℝ) * (φ / (((j + 7 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ))) := by
          have heq1 : ((j + 1 + 7 : ℕ) : ℝ) = ((j + 7 + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [heq1]
          field_simp [hpos1.ne', hpos2.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hφ (by norm_num) hden) hpos2.le
      rw [show j + 1 + 7 = (j + 7) + 1 by omega, hsucc_w, pow_succ' (φ / 56) j]
      calc ((j + 7 + 1 : ℕ) : ℝ) * (burdenWeight φ (besselRate 0) (j + 7) *
            (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ))))
          = burdenWeight φ (besselRate 0) (j + 7) *
              (((j + 1 + 7 : ℕ) : ℝ) *
                (φ / (((j + 7 + 1 : ℕ) : ℝ) * ((j + 7 + 1 : ℕ) : ℝ)))) := by
              push_cast; ring
        _ ≤ burdenWeight φ (besselRate 0) (j + 7) * (((j + 7 : ℕ) : ℝ) * (φ / 56)) :=
            mul_le_mul_of_nonneg_left hr (burdenWeight_nonneg hφ hσ _)
        _ = (((j + 7 : ℕ) : ℝ) * burdenWeight φ (besselRate 0) (j + 7)) * (φ / 56) := by ring
        _ ≤ ((7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)) * (φ / 56) ^ j) * (φ / 56) :=
            mul_le_mul_of_nonneg_right ih (div_nonneg hφ (by norm_num))
        _ = (7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)) * ((φ / 56) * (φ / 56) ^ j) := by ring
  have hgeom := (hasSum_geometric_of_lt_one (div_nonneg hφ (by norm_num))
    ((div_lt_one (by norm_num)).mpr hφ_lt)).mul_left (7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2))
  have hs := (summable_nat_add_iff 7).mpr (summable_natCast_mul_burdenWeight hφ hσ)
  rw [← div_eq_mul_inv] at hgeom
  exact (hs.tsum_le_tsum hstep hgeom.summable).trans_eq hgeom.tsum_eq

private def besselZeroZPoly (φ : ℝ) : ℝ :=
  1 + φ + φ ^ 2 / 4 + φ ^ 3 / 36 + φ ^ 4 / 576 + φ ^ 5 / 14400 + φ ^ 6 / 518400

private def besselZeroMPoly (φ : ℝ) : ℝ :=
  φ + φ ^ 2 / 2 + φ ^ 3 / 12 + φ ^ 4 / 144 + φ ^ 5 / 2880 + φ ^ 6 / 86400

private lemma besselZero_bounds {φ : ℝ} (hφ : 0 ≤ φ) (hφ_lt : φ < 56) :
    besselZeroZPoly φ ≤ normConst φ (besselRate 0) ∧
    normConst φ (besselRate 0) ≤
      besselZeroZPoly φ + (φ ^ 7 / 25401600) / (1 - φ / 64) ∧
    besselZeroMPoly φ ≤
      (∑' m : ℕ, (m : ℝ) * burdenWeight φ (besselRate 0) m) ∧
    (∑' m : ℕ, (m : ℝ) * burdenWeight φ (besselRate 0) m) ≤
      besselZeroMPoly φ + (φ ^ 7 / 3628800) / (1 - φ / 56) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hw_summ := summable_burdenWeight hφ hσ
  have hmw_summ := summable_natCast_mul_burdenWeight hφ hσ
  have hZ_split := hw_summ.sum_add_tsum_nat_add 7
  have hM_split := hmw_summ.sum_add_tsum_nat_add 7
  have hZ_fin : ∑ m ∈ Finset.range 7, burdenWeight φ (besselRate 0) m = besselZeroZPoly φ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, besselZero_weight, besselZeroZPoly]
    norm_num [Nat.factorial]
  have hM_fin : ∑ m ∈ Finset.range 7, (m : ℝ) * burdenWeight φ (besselRate 0) m =
      besselZeroMPoly φ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, besselZero_weight, besselZeroMPoly]
    norm_num [Nat.factorial]
    ring
  have hZ_tail_nn : 0 ≤ ∑' j : ℕ, burdenWeight φ (besselRate 0) (j + 7) :=
    tsum_nonneg fun j ↦ burdenWeight_nonneg hφ hσ (j + 7)
  have hM_tail_nn : 0 ≤ ∑' j : ℕ, ((j + 7 : ℕ) : ℝ) * burdenWeight φ (besselRate 0) (j + 7) :=
    tsum_nonneg fun j ↦ mul_nonneg (Nat.cast_nonneg _) (burdenWeight_nonneg hφ hσ (j + 7))
  have hZ_tail := besselZero_tail_le hφ (hφ_lt.trans (by norm_num))
  have hM_tail := besselZero_mul_tail_le hφ hφ_lt
  have h7Z : (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2) / (1 - φ / 64) =
      (φ ^ 7 / 25401600) / (1 - φ / 64) := by
    norm_num [Nat.factorial]
  have h7M : (7 * (φ ^ 7 / ((7 : ℕ).factorial : ℝ) ^ 2)) / (1 - φ / 56) =
      (φ ^ 7 / 3628800) / (1 - φ / 56) := by
    norm_num [Nat.factorial]
    ring
  have hZ_lb : besselZeroZPoly φ ≤ normConst φ (besselRate 0) := by
    rw [normConst_def, ← hZ_split, hZ_fin]
    linarith
  have hZ_ub : normConst φ (besselRate 0) ≤
      besselZeroZPoly φ + (φ ^ 7 / 25401600) / (1 - φ / 64) := by
    rw [normConst_def, ← hZ_split, hZ_fin, ← h7Z]
    linarith
  have hM_lb : besselZeroMPoly φ ≤ ∑' m : ℕ, (m : ℝ) * burdenWeight φ (besselRate 0) m := by
    rw [← hM_split, hM_fin]
    linarith
  have hM_ub : ∑' m : ℕ, (m : ℝ) * burdenWeight φ (besselRate 0) m ≤
      besselZeroMPoly φ + (φ ^ 7 / 3628800) / (1 - φ / 56) := by
    rw [← hM_split, hM_fin, ← h7M]
    linarith
  exact ⟨hZ_lb, hZ_ub, hM_lb, hM_ub⟩

private lemma besselZero_pietra_formula {φ : ℝ} (hφ : 0 < φ) {k : ℕ}
    (hk1 : (k : ℝ) ≤ burdenMean φ (besselRate 0))
    (hk2 : burdenMean φ (besselRate 0) ≤ ((k + 1 : ℕ) : ℝ)) :
    pietraIndex (besselRealMeasure φ 0) =
      (∑ m ∈ Finset.range (k + 1), (1 - (m : ℝ) / burdenMean φ (besselRate 0)) *
        burdenWeight φ (besselRate 0) m) / normConst φ (besselRate 0) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  set p : ℕ → ℝ := burdenPMF φ (besselRate 0)
  set μ : ℝ := burdenMean φ (besselRate 0)
  have hμ_pos : 0 < μ := burdenMean_pos hφ hσ
  have hs_sub : Summable (fun m : ℕ ↦ ((m : ℝ) - μ) * p m) := by
    have h1 := summable_natCast_mul_burdenPMF hφ.le hσ
    have h2 := (summable_burdenPMF hφ.le hσ).mul_left μ
    simpa only [sub_mul] using h1.sub h2
  have hzero_sum : ∑' m : ℕ, ((m : ℝ) - μ) * p m = 0 := by
    have h1 := summable_natCast_mul_burdenPMF hφ.le hσ
    have h2 := (summable_burdenPMF hφ.le hσ).mul_left μ
    have hcongr : (fun m : ℕ ↦ ((m : ℝ) - μ) * p m) = fun m : ℕ ↦ (m : ℝ) * p m - μ * p m :=
      funext fun m ↦ by ring
    dsimp only [p]
    rw [hcongr, h1.tsum_sub h2, ← burdenMean_def, tsum_mul_left, tsum_burdenPMF hφ.le hσ, mul_one,
      sub_self]
  have htail_eq : ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) - μ) * p (j + (k + 1)) =
      ∑ m ∈ Finset.range (k + 1), (μ - (m : ℝ)) * p m := by
    have hsp := hs_sub.sum_add_tsum_nat_add (k + 1)
    rw [hzero_sum] at hsp
    have hneg : ∑ m ∈ Finset.range (k + 1), ((m : ℝ) - μ) * p m =
        -∑ m ∈ Finset.range (k + 1), (μ - (m : ℝ)) * p m := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hneg] at hsp
    linarith
  have hs_abs : Summable (fun m : ℕ ↦ |(m : ℝ) - μ| * p m) := by
    have h1 := summable_natCast_mul_burdenPMF hφ.le hσ
    have h2 := (summable_burdenPMF hφ.le hσ).mul_left μ
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (abs_nonneg _)
      (burdenPMF_nonneg hφ.le hσ m)) (fun m ↦ ?_) (h1.add h2)
    calc |(m : ℝ) - μ| * p m ≤ (|(m : ℝ)| + |μ|) * p m :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (burdenPMF_nonneg hφ.le hσ m)
      _ = (m : ℝ) * p m + μ * p m := by rw [Nat.abs_cast, abs_of_pos hμ_pos, add_mul]
  have habs_eq : ∑' m : ℕ, |(m : ℝ) - μ| * p m =
      2 * ∑ m ∈ Finset.range (k + 1), (μ - (m : ℝ)) * p m := by
    rw [← hs_abs.sum_add_tsum_nat_add (k + 1)]
    have hfin : ∑ m ∈ Finset.range (k + 1), |(m : ℝ) - μ| * p m =
        ∑ m ∈ Finset.range (k + 1), (μ - (m : ℝ)) * p m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_le : (m : ℝ) ≤ μ := (Nat.cast_le.mpr hm_le').trans hk1
      rw [abs_of_nonpos (sub_nonpos.mpr hm_le), neg_sub]
    have htail : ∑' j : ℕ, |((j + (k + 1) : ℕ) : ℝ) - μ| * p (j + (k + 1)) =
        ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) - μ) * p (j + (k + 1)) := by
      refine tsum_congr fun j ↦ ?_
      have hj_ge : μ ≤ ((j + (k + 1) : ℕ) : ℝ) := hk2.trans (by norm_cast; omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hj_ge)]
    rw [hfin, htail, htail_eq]
    ring
  rw [besselRealMeasure_def, pietraIndex_burdenRealMeasure hφ hσ, habs_eq]
  have hZ : 0 < normConst φ (besselRate 0) := normConst_pos hφ.le hσ
  calc (2 * ∑ m ∈ Finset.range (k + 1), (μ - (m : ℝ)) * p m) / (2 * μ)
      = ∑ m ∈ Finset.range (k + 1), ((μ - (m : ℝ)) / μ) * (burdenWeight φ (besselRate 0) m /
          normConst φ (besselRate 0)) := by
        rw [mul_div_mul_left _ _ two_ne_zero, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [p]
        rw [burdenPMF_apply]
        ring
    _ = (∑ m ∈ Finset.range (k + 1), (1 - (m : ℝ) / μ) * burdenWeight φ (besselRate 0) m) /
          normConst φ (besselRate 0) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have heq : (μ - (m : ℝ)) / μ = 1 - (m : ℝ) / μ := by
          field_simp [hμ_pos.ne']
        rw [heq]
        ring

private lemma besselZero_normConst_five_lt : normConst 5 (besselRate 0) < (1706 / 100 : ℝ) := by
  have hb := besselZero_bounds (φ := 5) (by norm_num) (by norm_num)
  have hev : besselZeroZPoly 5 + ((5 : ℝ) ^ 7 / 25401600) / (1 - (5 : ℝ) / 64) <
      (1706 / 100 : ℝ) := by
    dsimp only [besselZeroZPoly]
    norm_num
  exact hb.2.1.trans_lt hev

private lemma besselZero_normConst_257_50_gt : (18 : ℝ) < normConst (257 / 50) (besselRate 0) := by
  have hb := besselZero_bounds (φ := 257 / 50) (by norm_num) (by norm_num)
  have hev : (18 : ℝ) < besselZeroZPoly (257 / 50) := by
    dsimp only [besselZeroZPoly]
    norm_num
  exact hev.trans_le hb.1

private lemma besselZero_normConst_six_lt : normConst 6 (besselRate 0) < (24893 / 1000 : ℝ) := by
  have hb := besselZero_bounds (φ := 6) (by norm_num) (by norm_num)
  have hev : besselZeroZPoly 6 + ((6 : ℝ) ^ 7 / 25401600) / (1 - (6 : ℝ) / 64) <
      (24893 / 1000 : ℝ) := by
    dsimp only [besselZeroZPoly]
    norm_num
  exact hb.2.1.trans_lt hev

private lemma besselZero_mean_five_bounds :
    (1965 / 1000 : ℝ) < burdenMean 5 (besselRate 0) ∧
    burdenMean 5 (besselRate 0) < 197 / 100 := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hb := besselZero_bounds (φ := 5) (by norm_num) (by norm_num)
  have hZ_pos : 0 < normConst 5 (besselRate 0) := normConst_pos (by norm_num) hσ
  have hm : burdenMean 5 (besselRate 0) * normConst 5 (besselRate 0) =
      ∑' m : ℕ, (m : ℝ) * burdenWeight 5 (besselRate 0) m := by
    rw [burdenMean_eq_tsum_div, div_mul_cancel₀ _ hZ_pos.ne']
  have heval1 : (1965 / 1000 : ℝ) *
      (besselZeroZPoly 5 + ((5 : ℝ) ^ 7 / 25401600) / (1 - (5 : ℝ) / 64)) <
      besselZeroMPoly 5 := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  have heval2 : besselZeroMPoly 5 + ((5 : ℝ) ^ 7 / 3628800) / (1 - (5 : ℝ) / 56) <
      (197 / 100 : ℝ) * besselZeroZPoly 5 := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  refine ⟨?_, ?_⟩
  · have hlt : normConst 5 (besselRate 0) * (1965 / 1000 : ℝ) <
        normConst 5 (besselRate 0) * burdenMean 5 (besselRate 0) := by
      calc normConst 5 (besselRate 0) * (1965 / 1000 : ℝ)
          = (1965 / 1000 : ℝ) * normConst 5 (besselRate 0) := mul_comm _ _
        _ ≤ (1965 / 1000 : ℝ) *
              (besselZeroZPoly 5 + ((5 : ℝ) ^ 7 / 25401600) / (1 - (5 : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_left hb.2.1 (by norm_num)
        _ < besselZeroMPoly 5 := heval1
        _ ≤ ∑' m : ℕ, (m : ℝ) * burdenWeight 5 (besselRate 0) m := hb.2.2.1
        _ = normConst 5 (besselRate 0) * burdenMean 5 (besselRate 0) := by rw [← hm, mul_comm]
    exact lt_of_mul_lt_mul_left hlt hZ_pos.le
  · have hlt : normConst 5 (besselRate 0) * burdenMean 5 (besselRate 0) <
        normConst 5 (besselRate 0) * (197 / 100 : ℝ) := by
      calc normConst 5 (besselRate 0) * burdenMean 5 (besselRate 0)
          = ∑' m : ℕ, (m : ℝ) * burdenWeight 5 (besselRate 0) m := by rw [← hm, mul_comm]
        _ ≤ besselZeroMPoly 5 + ((5 : ℝ) ^ 7 / 3628800) / (1 - (5 : ℝ) / 56) := hb.2.2.2
        _ < (197 / 100 : ℝ) * besselZeroZPoly 5 := heval2
        _ ≤ (197 / 100 : ℝ) * normConst 5 (besselRate 0) :=
            mul_le_mul_of_nonneg_left hb.1 (by norm_num)
        _ = normConst 5 (besselRate 0) * (197 / 100 : ℝ) := mul_comm _ _
    exact lt_of_mul_lt_mul_left hlt hZ_pos.le

private lemma besselZero_mean_257_50_lt : burdenMean (257 / 50) (besselRate 0) < 2 := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hb := besselZero_bounds (φ := 257 / 50) (by norm_num) (by norm_num)
  have hZ_pos : 0 < normConst (257 / 50) (besselRate 0) := normConst_pos (by norm_num) hσ
  have hm : burdenMean (257 / 50) (besselRate 0) * normConst (257 / 50) (besselRate 0) =
      ∑' m : ℕ, (m : ℝ) * burdenWeight (257 / 50) (besselRate 0) m := by
    rw [burdenMean_eq_tsum_div, div_mul_cancel₀ _ hZ_pos.ne']
  have heval : besselZeroMPoly (257 / 50) +
      ((257 / 50 : ℝ) ^ 7 / 3628800) / (1 - (257 / 50 : ℝ) / 56) <
      2 * besselZeroZPoly (257 / 50) := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  have hlt : normConst (257 / 50) (besselRate 0) * burdenMean (257 / 50) (besselRate 0) <
      normConst (257 / 50) (besselRate 0) * 2 := by
    calc normConst (257 / 50) (besselRate 0) * burdenMean (257 / 50) (besselRate 0)
        = ∑' m : ℕ, (m : ℝ) * burdenWeight (257 / 50) (besselRate 0) m := by rw [← hm, mul_comm]
      _ ≤ besselZeroMPoly (257 / 50) +
            ((257 / 50 : ℝ) ^ 7 / 3628800) / (1 - (257 / 50 : ℝ) / 56) := hb.2.2.2
      _ < 2 * besselZeroZPoly (257 / 50) := heval
      _ ≤ 2 * normConst (257 / 50) (besselRate 0) := mul_le_mul_of_nonneg_left hb.1 (by norm_num)
      _ = normConst (257 / 50) (besselRate 0) * 2 := mul_comm _ _
  exact lt_of_mul_lt_mul_left hlt hZ_pos.le

private lemma besselZero_mean_129_25_gt : 2 < burdenMean (129 / 25) (besselRate 0) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hb := besselZero_bounds (φ := 129 / 25) (by norm_num) (by norm_num)
  have hZ_pos : 0 < normConst (129 / 25) (besselRate 0) := normConst_pos (by norm_num) hσ
  have hm : burdenMean (129 / 25) (besselRate 0) * normConst (129 / 25) (besselRate 0) =
      ∑' m : ℕ, (m : ℝ) * burdenWeight (129 / 25) (besselRate 0) m := by
    rw [burdenMean_eq_tsum_div, div_mul_cancel₀ _ hZ_pos.ne']
  have heval : 2 * (besselZeroZPoly (129 / 25) +
      ((129 / 25 : ℝ) ^ 7 / 25401600) / (1 - (129 / 25 : ℝ) / 64)) <
      besselZeroMPoly (129 / 25) := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  have hlt : normConst (129 / 25) (besselRate 0) * 2 <
      normConst (129 / 25) (besselRate 0) * burdenMean (129 / 25) (besselRate 0) := by
    calc normConst (129 / 25) (besselRate 0) * 2
        = 2 * normConst (129 / 25) (besselRate 0) := mul_comm _ _
      _ ≤ 2 * (besselZeroZPoly (129 / 25) +
            ((129 / 25 : ℝ) ^ 7 / 25401600) / (1 - (129 / 25 : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_left hb.2.1 (by norm_num)
      _ < besselZeroMPoly (129 / 25) := heval
      _ ≤ ∑' m : ℕ, (m : ℝ) * burdenWeight (129 / 25) (besselRate 0) m := hb.2.2.1
      _ = normConst (129 / 25) (besselRate 0) * burdenMean (129 / 25) (besselRate 0) := by
          rw [← hm, mul_comm]
  exact lt_of_mul_lt_mul_left hlt hZ_pos.le

private lemma besselZero_mean_six_bounds :
    (21785 / 10000 : ℝ) < burdenMean 6 (besselRate 0) ∧
    burdenMean 6 (besselRate 0) < 22 / 10 := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  have hb := besselZero_bounds (φ := 6) (by norm_num) (by norm_num)
  have hZ_pos : 0 < normConst 6 (besselRate 0) := normConst_pos (by norm_num) hσ
  have hm : burdenMean 6 (besselRate 0) * normConst 6 (besselRate 0) =
      ∑' m : ℕ, (m : ℝ) * burdenWeight 6 (besselRate 0) m := by
    rw [burdenMean_eq_tsum_div, div_mul_cancel₀ _ hZ_pos.ne']
  have heval1 : (21785 / 10000 : ℝ) *
      (besselZeroZPoly 6 + ((6 : ℝ) ^ 7 / 25401600) / (1 - (6 : ℝ) / 64)) <
      besselZeroMPoly 6 := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  have heval2 : besselZeroMPoly 6 + ((6 : ℝ) ^ 7 / 3628800) / (1 - (6 : ℝ) / 56) <
      (22 / 10 : ℝ) * besselZeroZPoly 6 := by
    dsimp only [besselZeroZPoly, besselZeroMPoly]
    norm_num
  refine ⟨?_, ?_⟩
  · have hlt : normConst 6 (besselRate 0) * (21785 / 10000 : ℝ) <
        normConst 6 (besselRate 0) * burdenMean 6 (besselRate 0) := by
      calc normConst 6 (besselRate 0) * (21785 / 10000 : ℝ)
          = (21785 / 10000 : ℝ) * normConst 6 (besselRate 0) := mul_comm _ _
        _ ≤ (21785 / 10000 : ℝ) *
              (besselZeroZPoly 6 + ((6 : ℝ) ^ 7 / 25401600) / (1 - (6 : ℝ) / 64)) :=
            mul_le_mul_of_nonneg_left hb.2.1 (by norm_num)
        _ < besselZeroMPoly 6 := heval1
        _ ≤ ∑' m : ℕ, (m : ℝ) * burdenWeight 6 (besselRate 0) m := hb.2.2.1
        _ = normConst 6 (besselRate 0) * burdenMean 6 (besselRate 0) := by rw [← hm, mul_comm]
    exact lt_of_mul_lt_mul_left hlt hZ_pos.le
  · have hlt : normConst 6 (besselRate 0) * burdenMean 6 (besselRate 0) <
        normConst 6 (besselRate 0) * (22 / 10 : ℝ) := by
      calc normConst 6 (besselRate 0) * burdenMean 6 (besselRate 0)
          = ∑' m : ℕ, (m : ℝ) * burdenWeight 6 (besselRate 0) m := by rw [← hm, mul_comm]
        _ ≤ besselZeroMPoly 6 + ((6 : ℝ) ^ 7 / 3628800) / (1 - (6 : ℝ) / 56) := hb.2.2.2
        _ < (22 / 10 : ℝ) * besselZeroZPoly 6 := heval2
        _ ≤ (22 / 10 : ℝ) * normConst 6 (besselRate 0) :=
            mul_le_mul_of_nonneg_left hb.1 (by norm_num)
        _ = normConst 6 (besselRate 0) * (22 / 10 : ℝ) := mul_comm _ _
    exact lt_of_mul_lt_mul_left hlt hZ_pos.le

/-- Non-monotonicity of the discrete Bessel Pietra index in `μ` near `(ν, μ) = (0, 2)`
(Section 2.3, Figure 3): for `ν = 0`, there exist `μ₁ ∈ (1, 2)` and `μ₃ ∈ (2, 3)` such that
`pietraIndex (besselMeanRealMeasure 2 0) < pietraIndex (besselMeanRealMeasure μ₁ 0)` and
`pietraIndex (besselMeanRealMeasure 2 0) < pietraIndex (besselMeanRealMeasure μ₃ 0)`. -/
theorem exists_besselMeanRealMeasure_pietraIndex_nonmonotone_near_two :
    ∃ μ₁ μ₃ : ℝ, 1 < μ₁ ∧ μ₁ < 2 ∧ 2 < μ₃ ∧ μ₃ < 3 ∧
      pietraIndex (besselMeanRealMeasure 2 0) < pietraIndex (besselMeanRealMeasure μ₁ 0) ∧
      pietraIndex (besselMeanRealMeasure 2 0) < pietraIndex (besselMeanRealMeasure μ₃ 0) := by
  have hσ := isAdmissibleDeathRate_besselRate (ν := 0) (by norm_num)
  set μ₁ : ℝ := burdenMean 5 (besselRate 0)
  set μ₃ : ℝ := burdenMean 6 (besselRate 0)
  have hμ5_bounds := besselZero_mean_five_bounds
  have hμ514_lt := besselZero_mean_257_50_lt
  have hμ516_gt := besselZero_mean_129_25_gt
  have hμ6_bounds := besselZero_mean_six_bounds
  have hZ5_pos : 0 < normConst 5 (besselRate 0) := normConst_pos (by norm_num) hσ
  have hZ6_pos : 0 < normConst 6 (besselRate 0) := normConst_pos (by norm_num) hσ
  set φ₂ : ℝ := invRate 2 (besselRate 0)
  have hφ₂_pos : 0 < φ₂ := invRate_pos (by norm_num) hσ
  have hmean_φ₂ : burdenMean φ₂ (besselRate 0) = 2 := burdenMean_invRate (by norm_num) hσ
  have hφ₂_bounds : (257 / 50 : ℝ) < φ₂ ∧ φ₂ < 129 / 25 := by
    constructor
    · by_contra hle
      push Not at hle
      have hm_le := (strictMonoOn_burdenMean hσ).monotoneOn hφ₂_pos (by norm_num) hle
      rw [hmean_φ₂] at hm_le
      linarith
    · by_contra hle
      push Not at hle
      have hm_le := (strictMonoOn_burdenMean hσ).monotoneOn (by norm_num) hφ₂_pos hle
      rw [hmean_φ₂] at hm_le
      linarith
  have hP5_lb : (1 / 5 : ℝ) < pietraIndex (besselRealMeasure 5 0) := by
    have hk1 : ((1 : ℕ) : ℝ) ≤ burdenMean 5 (besselRate 0) :=
      (by norm_num : ((1 : ℕ) : ℝ) ≤ 1965 / 1000).trans hμ5_bounds.1.le
    have hk2 : burdenMean 5 (besselRate 0) ≤ ((1 + 1 : ℕ) : ℝ) :=
      hμ5_bounds.2.le.trans (by norm_num)
    rw [besselZero_pietra_formula (by norm_num) (k := 1) hk1 hk2]
    have hnum_eq : ∑ m ∈ Finset.range 2, (1 - (m : ℝ) / μ₁) * burdenWeight 5 (besselRate 0) m =
        6 - 5 / μ₁ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, besselZero_weight, besselZero_weight]
      norm_num [Nat.factorial]
      ring
    rw [hnum_eq, lt_div_iff₀ hZ5_pos]
    have hZ5_ub := besselZero_normConst_five_lt
    have hdiv5 : 5 / μ₁ < 5 / (1965 / 1000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hμ5_bounds.1
    linarith
  have hP2_ub : pietraIndex (besselMeanRealMeasure 2 0) < 1 / 5 := by
    have hbm : besselMeanRealMeasure 2 0 = besselRealMeasure φ₂ 0 := by
      rw [besselMeanRealMeasure_def, burdenMeanRealMeasure_def, besselRealMeasure_def]
    have hk1 : ((2 : ℕ) : ℝ) ≤ burdenMean φ₂ (besselRate 0) := by
      rw [hmean_φ₂]
      norm_num
    have hk2 : burdenMean φ₂ (besselRate 0) ≤ ((2 + 1 : ℕ) : ℝ) := by
      rw [hmean_φ₂]
      norm_num
    rw [hbm, besselZero_pietra_formula hφ₂_pos (k := 2) hk1 hk2, hmean_φ₂]
    have hnum_eq : ∑ m ∈ Finset.range 3, (1 - (m : ℝ) / 2) * burdenWeight φ₂ (besselRate 0) m =
        1 + φ₂ / 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, besselZero_weight,
        besselZero_weight, besselZero_weight]
      norm_num [Nat.factorial]
      ring
    have hZφ₂_lb : (18 : ℝ) < normConst φ₂ (besselRate 0) := by
      have hZ_mono : normConst (257 / 50) (besselRate 0) ≤ normConst φ₂ (besselRate 0) :=
        (strictMonoOn_normConst hσ).monotoneOn (by norm_num) hφ₂_pos hφ₂_bounds.1.le
      exact besselZero_normConst_257_50_gt.trans_le hZ_mono
    rw [hnum_eq, div_lt_iff₀ (normConst_pos hφ₂_pos.le hσ)]
    linarith [hφ₂_bounds.2, hZφ₂_lb]
  have hP6_lb : (1 / 5 : ℝ) < pietraIndex (besselRealMeasure 6 0) := by
    have hk1 : ((2 : ℕ) : ℝ) ≤ burdenMean 6 (besselRate 0) :=
      (by norm_num : ((2 : ℕ) : ℝ) ≤ 21785 / 10000).trans hμ6_bounds.1.le
    have hk2 : burdenMean 6 (besselRate 0) ≤ ((2 + 1 : ℕ) : ℝ) :=
      hμ6_bounds.2.le.trans (by norm_num)
    rw [besselZero_pietra_formula (by norm_num) (k := 2) hk1 hk2]
    have hnum_eq : ∑ m ∈ Finset.range 3, (1 - (m : ℝ) / μ₃) * burdenWeight 6 (besselRate 0) m =
        16 - 24 / μ₃ := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, besselZero_weight,
        besselZero_weight, besselZero_weight]
      norm_num [Nat.factorial]
      ring
    rw [hnum_eq, lt_div_iff₀ hZ6_pos]
    have hZ6_ub := besselZero_normConst_six_lt
    have hdiv24 : 24 / μ₃ < 24 / (21785 / 10000 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hμ6_bounds.1
    linarith
  have hbm1 : besselMeanRealMeasure μ₁ 0 = besselRealMeasure 5 0 := by
    rw [besselMeanRealMeasure_def, burdenMeanRealMeasure_def, besselRealMeasure_def,
      invRate_burdenMean (by norm_num) hσ]
  have hbm3 : besselMeanRealMeasure μ₃ 0 = besselRealMeasure 6 0 := by
    rw [besselMeanRealMeasure_def, burdenMeanRealMeasure_def, besselRealMeasure_def,
      invRate_burdenMean (by norm_num) hσ]
  refine ⟨μ₁, μ₃, (by norm_num : (1 : ℝ) < 1965 / 1000).trans hμ5_bounds.1,
    hμ5_bounds.2.trans (by norm_num : (197 / 100 : ℝ) < 2),
    (by norm_num : (2 : ℝ) < 21785 / 10000).trans hμ6_bounds.1,
    hμ6_bounds.2.trans (by norm_num : (22 / 10 : ℝ) < 3), ?_, ?_⟩
  · rw [hbm1]
    exact hP2_ub.trans hP5_lb
  · rw [hbm3]
    exact hP2_ub.trans hP6_lb

end BesselMeanNonMonotonicity

end Papers.arxiv_2607_21931
