module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.RiemannAsymptotics
public import Papers.arxiv_2609_06727.TechnicalTrace

/-!
# Asymptotic Bias and Variance Approximations Across Fractional Regimes

This module proves Proposition 3.4 of Burman, Ding, and Shumway
(`arXiv:2609.06727v1`), establishing the asymptotic formulas for the normalized squared bias
`biasSqAvg` (`\mathcal{B}`) and normalized variance `varAvg` (`\mathcal{V}`) of the penalized
fractional-difference trend estimator across all three regimes `d > 1 / 2`, `d = 1 / 2`, and
`0 < d < 1 / 2` (together with the boundary scaled-sum asymptotics at `d = 1 / 2`), verified under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.propo_mainprop_bias_gt_half` and
  `Papers.arxiv_2609_06727.propo_mainprop_var_gt_half`: supercritical (`d > 1 / 2`)
  `(1 + o(1))` asymptotics for `biasSqAvg` and `varAvg`.
- `Papers.arxiv_2609_06727.propo_mainprop_bias_half` and
  `Papers.arxiv_2609_06727.propo_mainprop_var_half`: boundary (`d = 1 / 2`) uniform finite-sample
  spectral-sum approximations with `O(ν / (n log n))` and `O(n⁻¹)` remainders.
- `Papers.arxiv_2609_06727.propo_mainprop_bias_half_asymp` and
  `Papers.arxiv_2609_06727.propo_mainprop_var_half_asymp`: boundary (`d = 1 / 2`) leading-order
  `(1 + o(1))` limits `(τ² / π) (log ν / log n)` and `(f(0) / π) ν⁻¹`.
- `Papers.arxiv_2609_06727.propo_mainprop_bias_lt_half` and
  `Papers.arxiv_2609_06727.propo_mainprop_var_lt_half`: subcritical (`0 < d < 1 / 2`, `ν asymp 1`)
  `(1 + o(1))` integral asymptotics for `biasSqAvg` and `varAvg`.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 3.2, Proposition 3.4 (`\label{propo_mainprop}`, lines 778--800).
- Appendix A.2 (`\label{appendxi_mainprop}`, lines 1458--1601).

## Formalization Notes

None in Proposition 3.4; see `README.md#formalization-notes` for separate notes on Appendices
A.3 and B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Real Topology

/-! ### 1. Asymptotic Equivalence Helper -/

private lemma tendsto_div_one_of_sub_div_tendsto_zero {a s b : ℕ → ℝ}
    (hb : ∀ᶠ n : ℕ in atTop, b n ≠ 0)
    (hs : Tendsto (fun n : ℕ ↦ s n / b n) atTop (nhds 1))
    (herr : Tendsto (fun n : ℕ ↦ (a n - s n) / b n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ a n / b n) atTop (nhds 1) := by
  have h1 := herr.add hs
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hb] with n hbn
  field_simp [hbn]; ring

/-! ### 2. Supercritical Regime (`d > 1 / 2`) -/

/-- Proposition 3.4(1), supercritical regime (`d > 1 / 2`):
under `AssumptionMain`, if `ν_n → ∞` and `ν_n^{1/(2d)} / n → 0`, then
`biasSqAvg / (constC2 τ d * (ν_n^{1/(2d)} / n)^{2d - 1}) → 1`. -/
theorem propo_mainprop_bias_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hd : 1 / 2 < d) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          (constC2 τ d * ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1)))
      atTop (nhds 1) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hd_pos : 0 < d := (assumptionMain_iff.mp hA).1
  have hc2_pos : 0 < constC2 τ d := constC2_pos hτ hd
  let β_int : ℝ := (1 / (2 * d * Real.pi)) *
    ProbabilityTheory.beta (1 - 1 / (2 * d)) (1 + 1 / (2 * d))
  have hβ_eq : τ ^ 2 * (2 * d - 1) * β_int = constC2 τ d := by
    rw [constC2_def]; dsimp [β_int]; ring
  have hβ_pos : 0 < β_int := by
    have hfac : 0 < τ ^ 2 * (2 * d - 1) := mul_pos (sq_pos_of_pos hτ) (by linarith)
    nlinarith
  obtain ⟨C, _, hbias_err⟩ := biasSqAvg_sub_spectralSum_le hA
  let S : ℕ → ℝ := fun n ↦
    (sigmaGammaSq d τ n * ν n / (n : ℝ)) *
      ∑ j : Fin n, (ν n * symbolS (gridPoint n j) ^ d) /
        (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2
  let target : ℕ → ℝ := fun n ↦
    constC2 τ d * ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1)
  have hsigma := tendsto_sigmaGammaSq_div_of_half_lt hd hτ
  have hsum := tendsto_scaled_bias_sum_gt_half hd hν hνn
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (ν n) ^ (1 / (2 * d)) := Real.rpow_pos_of_pos hνn_pos _
    exact (mul_pos hc2_pos (Real.rpow_pos_of_pos (div_pos hpow_pos hn_pos) _)).ne'
  have hS_lim : Tendsto (fun n : ℕ ↦ S n / target n) atTop (nhds 1) := by
    have hprod := hsigma.mul (hsum.div_const β_int)
    rw [div_self hβ_pos.ne', mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_nu : ((ν n) ^ (1 / (2 * d))) ^ (2 * d - 1) =
        ν n * ((ν n) ^ (1 / (2 * d)))⁻¹ := by
      rw [← Real.rpow_mul hνn_pos.le,
        show (1 / (2 * d)) * (2 * d - 1) = 1 - 1 / (2 * d) by field_simp [hd_pos.ne'],
        Real.rpow_sub hνn_pos, Real.rpow_one, div_eq_mul_inv]
    have hdiv_rpow : ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1) =
        (ν n * ((ν n) ^ (1 / (2 * d)))⁻¹) * (n : ℝ) ^ (-(2 * d - 1)) := by
      rw [Real.div_rpow (Real.rpow_nonneg hνn_pos.le _) hn_pos.le, hr_nu,
        Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    dsimp only [S, target]
    rw [← hβ_eq, hdiv_rpow]
    have hpow_ne : (ν n) ^ (1 / (2 * d)) ≠ 0 := (Real.rpow_pos_of_pos hνn_pos _).ne'
    have hn_rpow_ne : (n : ℝ) ^ (-(2 * d - 1)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h2d_ne : 2 * d - 1 ≠ 0 := by linarith
    field_simp [hτ.ne', h2d_ne, hβ_pos.ne', hn_pos.ne', hνn_pos.ne', hpow_ne, hn_rpow_ne]
  have herr_lim : Tendsto (fun n : ℕ ↦
      (biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - S n) / target n)
      atTop (nhds 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦
        (C / β_int) *
          (sigmaGammaSq d τ n / (τ ^ 2 * (2 * d - 1) * (n : ℝ) ^ (-(2 * d - 1)))) *
          ((ν n) ^ (1 / (2 * d)) / (n : ℝ))) atTop (nhds 0) := by
      simpa using (hsigma.const_mul (C / β_int)).mul hνn
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (ν n) ^ (1 / (2 * d)) := Real.rpow_pos_of_pos hνn_pos _
    have htarget_pos : 0 < target n :=
      mul_pos hc2_pos (Real.rpow_pos_of_pos (div_pos hpow_pos hn_pos) _)
    have hr_nu : ((ν n) ^ (1 / (2 * d))) ^ (2 * d - 1) =
        ν n * ((ν n) ^ (1 / (2 * d)))⁻¹ := by
      rw [← Real.rpow_mul hνn_pos.le,
        show (1 / (2 * d)) * (2 * d - 1) = 1 - 1 / (2 * d) by field_simp [hd_pos.ne'],
        Real.rpow_sub hνn_pos, Real.rpow_one, div_eq_mul_inv]
    have hdiv_rpow : ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1) =
        (ν n * ((ν n) ^ (1 / (2 * d)))⁻¹) * (n : ℝ) ^ (-(2 * d - 1)) := by
      rw [Real.div_rpow hpow_pos.le hn_pos.le, hr_nu, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    have hbnd := div_le_div_of_nonneg_right (hbias_err hn hνn_pos) htarget_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    refine hbnd.trans_eq ?_
    dsimp only [target]
    rw [← hβ_eq, hdiv_rpow]
    have hn_rpow_ne : (n : ℝ) ^ (-(2 * d - 1)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h2d_ne : 2 * d - 1 ≠ 0 := by linarith
    field_simp [hτ.ne', h2d_ne, hβ_pos.ne', hn_pos.ne', hνn_pos.ne', hpow_pos.ne', hn_rpow_ne]
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hS_lim herr_lim

/-- Proposition 3.4(2), supercritical regime (`d > 1 / 2`):
under `AssumptionMain` and `0 < spectralDensity ε P 0`, if `ν_n → ∞` and `ν_n^{1/(2d)} / n → 0`,
then `varAvg / (constC1 (spectralDensity ε P 0) d * ν_n^{-1/(2d)}) → 1`. -/
theorem propo_mainprop_var_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    (hd : 1 / 2 < d) {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          (constC1 (spectralDensity ε P 0) d * (ν n) ^ (-(1 / (2 * d)))))
      atTop (nhds 1) := by
  have hc1_pos : 0 < constC1 (spectralDensity ε P 0) d := constC1_pos hf0 hd.le
  obtain ⟨C, _, hvar_err⟩ := varAvg_sub_spectralSum_le hA
  let S : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ j : Fin n,
      spectralDensity ε P (gridPoint n j) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2
  let target : ℕ → ℝ := fun n ↦ constC1 (spectralDensity ε P 0) d * (ν n) ^ (-(1 / (2 * d)))
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [hν.eventually_gt_atTop 0] with n hνn_pos
    exact (mul_pos hc1_pos (Real.rpow_pos_of_pos hνn_pos _)).ne'
  have hS_lim : Tendsto (fun n : ℕ ↦ S n / target n) atTop (nhds 1) :=
    tendsto_scaled_var_sum_gt_half_mul hd
      (contDiff_one_spectralDensity_of_assumptionMain hA).contDiffOn hf0 hν hνn
  have herr_lim : Tendsto (fun n : ℕ ↦
      (varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - S n) / target n)
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (C / constC1 (spectralDensity ε P 0) d) *
        ((ν n) ^ (1 / (2 * d)) / (n : ℝ))) ?_
      (by simpa using hνn.const_mul (C / constC1 (spectralDensity ε P 0) d))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (ν n) ^ (1 / (2 * d)) := Real.rpow_pos_of_pos hνn_pos _
    have htarget_pos : 0 < target n := mul_pos hc1_pos (Real.rpow_pos_of_pos hνn_pos _)
    have hbnd := div_le_div_of_nonneg_right (hvar_err hn hνn_pos) htarget_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    refine hbnd.trans_eq ?_
    dsimp only [target]
    rw [Real.rpow_neg hνn_pos.le]
    field_simp [hc1_pos.ne', hn_pos.ne', hpow_pos.ne']
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hS_lim herr_lim

/-! ### 3. Boundary Regime (`d = 1 / 2`): Finite-Sample and Leading-Order Approximations -/

/-- Proposition 3.4(1), boundary regime (`d = 1 / 2`):
under `AssumptionMain` at `d = 1 / 2`, there exists `C > 0` independent of `n` and `ν > 0` such
that `|biasSqAvg - (τ² ν² / (n log n)) ∑_j √s(x_j) / (1 + ν √s(x_j))²| ≤ C * (ν / (n log n))`
for all `n ≥ 2` and `ν > 0`. -/
theorem propo_mainprop_bias_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          (τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n)) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2| ≤
        C * (ν / ((n : ℝ) * Real.log n)) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := biasSqAvg_sub_spectralSum_le hA
  refine ⟨C₀ * τ ^ 2, by positivity, fun n hn ν hν ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hb := hC₀ hn hν
  rw [sigmaGammaSq_half] at hb
  have hsum_eq :
      (τ ^ 2 / Real.log n * ν / (n : ℝ)) *
          (∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) /
            (1 + ν * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) ^ 2) =
        (τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n)) *
          ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
            (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 := by
    have h1 : (∑ j : Fin n, (ν * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) /
          (1 + ν * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) ^ 2) =
        ν * ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
          (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Real.sqrt_eq_rpow, mul_div_assoc]
    rw [h1]; field_simp [hn_pos.ne', hlog_pos.ne']
  have hrhs_eq : C₀ * (τ ^ 2 / Real.log n * ν / (n : ℝ)) =
      (C₀ * τ ^ 2) * (ν / ((n : ℝ) * Real.log n)) := by
    field_simp [hn_pos.ne', hlog_pos.ne']
  rwa [hsum_eq, hrhs_eq] at hb

/-- Proposition 3.4(2), boundary regime (`d = 1 / 2`):
under `AssumptionMain` at `d = 1 / 2`, there exists `C > 0` independent of `n` and `ν > 0` such
that `|varAvg - (1 / n) ∑_j f(x_j) / (1 + ν √s(x_j))²| ≤ C / n` for all `n ≥ 2` and `ν > 0`. -/
theorem propo_mainprop_var_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          (1 / (n : ℝ)) * ∑ j : Fin n,
            spectralDensity ε P (gridPoint n j) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := varAvg_sub_spectralSum_le hA
  refine ⟨C, hC_pos, fun n hn ν hν ↦ ?_⟩
  have hsum_eq :
      (∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
          (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2) =
        ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
          (1 + ν * symbolS (gridPoint n j) ^ (1 / 2 : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Real.sqrt_eq_rpow]
  rw [hsum_eq]
  exact hC hn hν

/-- Leading-order boundary bias asymptotic (`d = 1 / 2`, `ν_n → ∞`, `ν_n / n → 0`):
`biasSqAvg / ((τ² / π) * (log ν_n / log n)) → 1`. -/
theorem propo_mainprop_bias_half_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) {ν : ℕ → ℝ}
    (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
          ((τ ^ 2 / Real.pi) * (Real.log (ν n) / Real.log n)))
      atTop (nhds 1) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  obtain ⟨C, _, hbias_err⟩ := propo_mainprop_bias_half hA
  let S : ℕ → ℝ := fun n ↦
    (τ ^ 2 * (ν n) ^ 2 / ((n : ℝ) * Real.log n)) *
      ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
        (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2
  let target : ℕ → ℝ := fun n ↦ (τ ^ 2 / Real.pi) * (Real.log (ν n) / Real.log n)
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlognu : 0 < Real.log (ν n) := Real.log_pos hν1
    exact (mul_pos (div_pos (sq_pos_of_pos hτ) Real.pi_pos) (div_pos hlognu hlogn)).ne'
  have hS_lim : Tendsto (fun n : ℕ ↦ S n / target n) atTop (nhds 1) := by
    refine (tendsto_boundary_bias_sum hν hνn).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlognu : 0 < Real.log (ν n) := Real.log_pos hν1
    dsimp only [S, target]
    field_simp [hτ.ne', hn_pos.ne', hlogn.ne', hlognu.ne', Real.pi_pos.ne']
  have herr_lim : Tendsto (fun n : ℕ ↦
      (biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) - S n) /
        target n) atTop (nhds 0) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (ν n))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hν)
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (C * Real.pi / τ ^ 2) * ((ν n / (n : ℝ)) * (Real.log (ν n))⁻¹)) ?_
      (by simpa using (hνn.mul hlog_inv).const_mul (C * Real.pi / τ ^ 2))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hν_pos : 0 < ν n := zero_lt_one.trans hν1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlognu : 0 < Real.log (ν n) := Real.log_pos hν1
    have htarget_pos : 0 < target n :=
      mul_pos (div_pos (sq_pos_of_pos hτ) Real.pi_pos) (div_pos hlognu hlogn)
    have hbnd := div_le_div_of_nonneg_right (hbias_err hn hν_pos) htarget_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    refine hbnd.trans_eq ?_
    dsimp only [target]
    field_simp [hτ.ne', hn_pos.ne', hlogn.ne', hlognu.ne', Real.pi_pos.ne']
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hS_lim herr_lim

/-- Leading-order boundary variance asymptotic (`d = 1 / 2`, `0 < f(0)`, `ν_n → ∞`, `ν_n / n → 0`):
`varAvg / ((f(0) / π) * ν_n⁻¹) → 1`. -/
theorem propo_mainprop_var_half_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
          ((spectralDensity ε P 0 / Real.pi) * (ν n)⁻¹))
      atTop (nhds 1) := by
  obtain ⟨C, _, hvar_err⟩ := propo_mainprop_var_half hA
  let S : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∑ j : Fin n,
      spectralDensity ε P (gridPoint n j) /
        (1 + ν n * Real.sqrt (symbolS (gridPoint n j))) ^ 2
  let target : ℕ → ℝ := fun n ↦ (spectralDensity ε P 0 / Real.pi) * (ν n)⁻¹
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [hν.eventually_gt_atTop 0] with n hν_pos
    exact (mul_pos (div_pos hf0 Real.pi_pos) (inv_pos.mpr hν_pos)).ne'
  have hS_lim : Tendsto (fun n : ℕ ↦ S n / target n) atTop (nhds 1) := by
    refine (tendsto_boundary_var_sum_mul
      (contDiff_one_spectralDensity_of_assumptionMain hA).contDiffOn hf0 hν hνn).congr' ?_
    filter_upwards [hν.eventually_gt_atTop 0] with n hν_pos
    dsimp only [S, target]
    field_simp [hf0.ne', Real.pi_pos.ne', hν_pos.ne']
  have herr_lim : Tendsto (fun n : ℕ ↦
      (varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) - S n) /
        target n) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ (C * Real.pi / spectralDensity ε P 0) * (ν n / (n : ℝ))) ?_
      (by simpa using hνn.const_mul (C * Real.pi / spectralDensity ε P 0))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hν_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htarget_pos : 0 < target n := mul_pos (div_pos hf0 Real.pi_pos) (inv_pos.mpr hν_pos)
    have hbnd := div_le_div_of_nonneg_right (hvar_err hn hν_pos) htarget_pos.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    refine hbnd.trans_eq ?_
    dsimp only [target]
    field_simp [hf0.ne', Real.pi_pos.ne', hν_pos.ne', hn_pos.ne']
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hS_lim herr_lim

/-! ### 4. Subcritical Regime (`0 < d < 1 / 2` and `ν asymp 1`) -/

/-- Proposition 3.4(1), subcritical regime (`0 < d < 1 / 2`, `ν_n ∈ [c₁, c₂]` eventually):
`biasSqAvg / ((τ² (1 - 2d) ν_n² / π) ∫_0^π s(u)^d / (1 + ν_n s(u)^d)² du) → 1`. -/
theorem propo_mainprop_bias_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hd : d < 1 / 2) {ν : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hν_bounds : ∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) :
    Tendsto (fun n : ℕ ↦
        biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          ((τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 / Real.pi) *
            ∫ u in (0 : ℝ)..Real.pi,
              symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2))
      atTop (nhds 1) := by
  have hd_pos : 0 < d := (assumptionMain_iff.mp hA).1
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have h12d : 0 < 1 - 2 * d := by linarith
  have hc₂_pos : 0 < c₂ := by
    obtain ⟨n₀, hn₀⟩ := hν_bounds.exists
    linarith [hn₀.1, hn₀.2]
  obtain ⟨C_tr, _, htr⟩ := biasSqAvg_sub_spectralSum_le hA
  obtain ⟨C_rm, _, hrm⟩ := riemannApprox_bias_sum_le hd_pos
  obtain ⟨m_int, hm_pos, hm_lb⟩ := exists_pos_le_bias_integral_Icc hd_pos hc₁ hc₂_pos
  let c₀ : ℝ := τ ^ 2 * (1 - 2 * d)
  have hc₀_pos : 0 < c₀ := mul_pos (sq_pos_of_pos hτ) h12d
  let J : ℕ → ℝ := fun n ↦
    (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi,
      (ν n * symbolS u ^ d) / (1 + ν n * symbolS u ^ d) ^ 2
  let target : ℕ → ℝ := fun n ↦
    (τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 / Real.pi) *
      ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2
  have htarget_eq : ∀ n : ℕ, target n = c₀ * ν n * J n := fun n ↦ by
    dsimp only [target, J, c₀]
    have hint_mul :
        (∫ u in (0 : ℝ)..Real.pi, (ν n * symbolS u ^ d) / (1 + ν n * symbolS u ^ d) ^ 2) =
          ν n * ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ mul_div_assoc _ _ _
    rw [hint_mul]; ring
  have htarget_lb : ∀ᶠ n : ℕ in atTop, c₀ * c₁ * m_int ≤ target n := by
    filter_upwards [hν_bounds] with n hνn
    rw [htarget_eq n]
    calc c₀ * c₁ * m_int
        ≤ c₀ * ν n * m_int := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hνn.1 hc₀_pos.le) hm_pos.le
      _ ≤ c₀ * ν n * J n := mul_le_mul_of_nonneg_left (hm_lb (ν n) hνn)
            (mul_nonneg hc₀_pos.le (hc₁.le.trans hνn.1))
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [htarget_lb] with n hlb
    have hpos : 0 < c₀ * c₁ * m_int := by positivity
    linarith
  let mid : ℕ → ℝ := fun n ↦ sigmaGammaSq d τ n * ν n * J n
  have hmid_lim : Tendsto (fun n : ℕ ↦ mid n / target n) atTop (nhds 1) := by
    have hsig := (tendsto_sigmaGammaSq_of_lt_half hd τ).div_const c₀
    rw [show τ ^ 2 * (1 - 2 * d) / c₀ = 1 from div_self hc₀_pos.ne'] at hsig
    refine hsig.congr' ?_
    filter_upwards [hν_bounds, htarget_lb] with n hνn _
    have hν_pos : 0 < ν n := hc₁.trans_le hνn.1
    have hJ_pos : 0 < J n := hm_pos.trans_le (hm_lb (ν n) hνn)
    dsimp only [mid]
    rw [htarget_eq n]
    field_simp [hc₀_pos.ne', hν_pos.ne', hJ_pos.ne']
  have herr_lim : Tendsto (fun n : ℕ ↦
      (biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - mid n) / target n)
      atTop (nhds 0) := by
    let K : ℝ := (C_tr + C_rm) * c₂ / (c₀ * c₁ * m_int)
    have hinv_n : Tendsto (fun n : ℕ ↦ sigmaGammaSq d τ n * (K / (n : ℝ))) atTop (nhds 0) := by
      have h1 := (tendsto_sigmaGammaSq_of_lt_half hd τ).mul
        (tendsto_const_div_atTop_nhds_zero_nat K)
      simpa using h1
    refine squeeze_zero_norm' ?_ hinv_n
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν_bounds, htarget_lb] with n hn hνn hlb
    have hν_pos : 0 < ν n := hc₁.trans_le hνn.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hσ_pos : 0 < sigmaGammaSq d τ n := sigmaGammaSq_pos d hτ hn
    have hlb_pos : 0 < c₀ * c₁ * m_int := by positivity
    have htarget_pos : 0 < target n := hlb_pos.trans_le hlb
    let S_sum : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n,
      (ν n * symbolS (gridPoint n j) ^ d) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2
    have he1 : |biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d -
        sigmaGammaSq d τ n * ν n * S_sum| ≤ C_tr * (sigmaGammaSq d τ n * ν n / (n : ℝ)) := by
      simpa [S_sum, mul_assoc, div_eq_mul_inv] using htr hn hν_pos
    have he2 : |sigmaGammaSq d τ n * ν n * S_sum - mid n| ≤
        C_rm * (sigmaGammaSq d τ n * ν n / (n : ℝ)) := by
      dsimp only [mid]
      rw [← mul_sub, abs_mul, abs_of_pos (mul_pos hσ_pos hν_pos)]
      have hr := hrm n (by omega) (ν n) hν_pos
      calc sigmaGammaSq d τ n * ν n * |S_sum - J n|
          ≤ sigmaGammaSq d τ n * ν n * (C_rm / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hr (mul_pos hσ_pos hν_pos).le
        _ = C_rm * (sigmaGammaSq d τ n * ν n / (n : ℝ)) := by ring
    have htot : |biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - mid n| ≤
        (C_tr + C_rm) * c₂ * sigmaGammaSq d τ n / (n : ℝ) := by
      have htri := (abs_sub_le
        (biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d)
        (sigmaGammaSq d τ n * ν n * S_sum) (mid n)).trans (add_le_add he1 he2)
      have hnu_le : (C_tr + C_rm) * (sigmaGammaSq d τ n * ν n / (n : ℝ)) ≤
          (C_tr + C_rm) * c₂ * sigmaGammaSq d τ n / (n : ℝ) := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have h1 : 0 ≤ (C_tr + C_rm) * sigmaGammaSq d τ n := by positivity
        nlinarith [hνn.2]
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    calc |biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - mid n| / target n
        ≤ ((C_tr + C_rm) * c₂ * sigmaGammaSq d τ n / (n : ℝ)) / (c₀ * c₁ * m_int) :=
          div_le_div₀ (by positivity) htot hlb_pos hlb
      _ = sigmaGammaSq d τ n * (K / (n : ℝ)) := by dsimp [K]; ring
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hmid_lim herr_lim

/-- Proposition 3.4(2), subcritical regime (`0 < d < 1 / 2`, `0 < f(0)`, `ν_n ∈ [c₁, c₂]`
eventually):
`varAvg / ((1 / π) ∫_0^π f(u) / (1 + ν_n s(u)^d)² du) → 1`. -/
theorem propo_mainprop_var_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0) {ν : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hν_bounds : ∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) :
    Tendsto (fun n : ℕ ↦
        varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          ((1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi,
            spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2))
      atTop (nhds 1) := by
  have hd_pos : 0 < d := (assumptionMain_iff.mp hA).1
  have hc₂_pos : 0 < c₂ := by
    obtain ⟨n₀, hn₀⟩ := hν_bounds.exists
    linarith [hn₀.1, hn₀.2]
  obtain ⟨C_tr, _, htr⟩ := varAvg_sub_spectralSum_le hA
  obtain ⟨C_rm, _, hrm⟩ := riemannApprox_var_sum_le hd_pos
    (boundedVariationOn_spectralDensity_of_assumptionMain hA)
  obtain ⟨m_int, hm_pos, hm_lb⟩ := exists_pos_le_var_integral_Icc hd_pos hc₁ hc₂_pos
    (contDiff_one_spectralDensity_of_assumptionMain hA).continuous.continuousOn
    (fun u _ ↦ spectralDensity_nonneg hA u) hf0
  let target : ℕ → ℝ := fun n ↦
    (1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi,
      spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2
  have htarget_lb : ∀ᶠ n : ℕ in atTop, m_int ≤ target n := by
    filter_upwards [hν_bounds] with n hνn
    exact hm_lb (ν n) hνn
  have htarget_ne : ∀ᶠ n : ℕ in atTop, target n ≠ 0 := by
    filter_upwards [htarget_lb] with n hlb
    linarith
  have hS_lim : Tendsto (fun n : ℕ ↦ target n / target n) atTop (nhds 1) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [htarget_ne] with n hne
    exact (div_self hne).symm
  have herr_lim : Tendsto (fun n : ℕ ↦
      (varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - target n) / target n)
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun n : ℕ ↦ ((C_tr + C_rm) / m_int) / (n : ℝ)) ?_
      (tendsto_const_div_atTop_nhds_zero_nat ((C_tr + C_rm) / m_int))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν_bounds, htarget_lb] with n hn hνn hlb
    have hν_pos : 0 < ν n := hc₁.trans_le hνn.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htarget_pos : 0 < target n := hm_pos.trans_le hlb
    let S_sum : ℝ := (1 / (n : ℝ)) * ∑ j : Fin n,
      spectralDensity ε P (gridPoint n j) / (1 + ν n * symbolS (gridPoint n j) ^ d) ^ 2
    have he1 : |varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - S_sum| ≤
        C_tr / (n : ℝ) := htr hn hν_pos
    have he2 : |S_sum - target n| ≤ C_rm / (n : ℝ) := hrm n (by omega) (ν n) hν_pos
    have htot : |varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - target n| ≤
        (C_tr + C_rm) / (n : ℝ) := by
      have htri := (abs_sub_le
        (varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d)
        S_sum (target n)).trans (add_le_add he1 he2)
      linarith [add_div C_tr C_rm (n : ℝ)]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htarget_pos]
    calc |varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d - target n| / target n
        ≤ ((C_tr + C_rm) / (n : ℝ)) / m_int := div_le_div₀ (by positivity) htot hm_pos hlb
      _ = ((C_tr + C_rm) / m_int) / (n : ℝ) := by ring
  exact tendsto_div_one_of_sub_div_tendsto_zero htarget_ne hS_lim herr_lim

end Papers.arxiv_2609_06727

end

end
