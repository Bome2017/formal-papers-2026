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

public import Papers.arxiv_2609_06727.MainProp

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Phase-Transition Theorems, Optimal Rates, and Weighted MSE Equivalence

This module proves Theorem 3.1 of Burman, Ding, and Shumway
(`arXiv:2609.06727v1`) across all three fractional-differencing regimes (`d > 1 / 2`, `d = 1 / 2`,
and `0 < d < 1 / 2`), derives the balanced optimal convergence rate for `d > 1 / 2`, the
`O(log log n / log n)` rate under `ν = ρ(0) / σ_γ²` at `d = 1 / 2`, and non-vanishing
inconsistency for `0 < d < 1 / 2`, establishes Remark 2.1
spectral eigenvalue bounds and two-sided weighted MSE equivalence for Toeplitz error covariance
matrices `T_n(f)`, and provides joint intended-domain moving-average non-vacuity witnesses across
all three regimes, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.thm_mainthm_gt_half`, `thm_mainthm_half_refined`,
  `thm_mainthm_half_log`, `thm_mainthm_lt_half`, `thm_mainthm`: the three phase-transition
  MSE regimes of Theorem 3.1.
- `Papers.arxiv_2609_06727.thm_mainthm_optimal_rate_gt_half`,
  `thm_mainthm_model_penalty_half`, `thm_mainthm_inconsistent_lt_half`: balanced optimal rate
  `O(n^{-(2d - 1)/(2d)})` for `d > 1 / 2`, `O(log log n / log n)` model-penalty consistency for
  `d = 1 / 2`, and positive lower-bound inconsistency for `0 < d < 1 / 2`.
- `Papers.arxiv_2609_06727.realToeplitzSymbol_posDef_and_eigenvalues_mem_Icc`,
  `rmk_tecnihcalwls_weightedMSE_equiv`: spectral positive-definiteness and two-sided weighted
  Euclidean MSE equivalence.
- `Papers.arxiv_2609_06727.exists_thm_mainthm_maOne_witnesses`: joint intended-domain
  non-vacuity witnesses for all three phase-transition regimes using `MA(1)` errors.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`):
- Section 3.1, Theorem 3.1 (`\label{thm_mainthm}`, lines 516--566) and proof (lines 803--911).
- Section 3.2, Remarks after Theorem 3.1 (lines 934--972).

## Formalization Notes

None in Theorem 3.1 or its corollaries; see `README.md#formalization-notes` for separate
notes on Appendices A.3 and B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Filter Finset MeasureTheory Matrix ProbabilityTheory
open scoped Real Topology

/-! ### 1. Asymptotic Combination Helper -/

private lemma tendsto_add_div_add_one {v v0 b b0 : ℕ → ℝ}
    (hv0 : ∀ᶠ n : ℕ in atTop, 0 < v0 n) (hb0 : ∀ᶠ n : ℕ in atTop, 0 < b0 n)
    (hv : Tendsto (fun n : ℕ ↦ v n / v0 n) atTop (nhds 1))
    (hb : Tendsto (fun n : ℕ ↦ b n / b0 n) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (v n + b n) / (v0 n + b0 n)) atTop (nhds 1) := by
  have hv_err : Tendsto (fun n : ℕ ↦ v n / v0 n - 1) atTop (nhds 0) := by
    simpa only [sub_self] using hv.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hb_err : Tendsto (fun n : ℕ ↦ b n / b0 n - 1) atTop (nhds 0) := by
    simpa only [sub_self] using hb.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiff : Tendsto (fun n : ℕ ↦ (v n + b n) / (v0 n + b0 n) - 1) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ |v n / v0 n - 1| + |b n / b0 n - 1|) ?_ ?_
    · filter_upwards [hv0, hb0] with n hvpos hbpos
      have hdenn : 0 < v0 n + b0 n := add_pos hvpos hbpos
      have h1 : (v n + b n) / (v0 n + b0 n) - 1 =
          (v0 n / (v0 n + b0 n)) * (v n / v0 n - 1) +
            (b0 n / (v0 n + b0 n)) * (b n / b0 n - 1) := by
        field_simp [hvpos.ne', hbpos.ne', hdenn.ne']; ring
      have hv_le : v0 n / (v0 n + b0 n) ≤ 1 := (div_le_one hdenn).mpr (by linarith)
      have hb_le : b0 n / (v0 n + b0 n) ≤ 1 := (div_le_one hdenn).mpr (by linarith)
      have hv_nn : 0 ≤ v0 n / (v0 n + b0 n) := div_nonneg hvpos.le hdenn.le
      have hb_nn : 0 ≤ b0 n / (v0 n + b0 n) := div_nonneg hbpos.le hdenn.le
      rw [Real.norm_eq_abs, h1]
      calc |(v0 n / (v0 n + b0 n)) * (v n / v0 n - 1) +
            (b0 n / (v0 n + b0 n)) * (b n / b0 n - 1)|
          ≤ |(v0 n / (v0 n + b0 n)) * (v n / v0 n - 1)| +
            |(b0 n / (v0 n + b0 n)) * (b n / b0 n - 1)| := abs_add_le _ _
        _ = (v0 n / (v0 n + b0 n)) * |v n / v0 n - 1| +
            (b0 n / (v0 n + b0 n)) * |b n / b0 n - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hv_nn, abs_of_nonneg hb_nn]
        _ ≤ 1 * |v n / v0 n - 1| + 1 * |b n / b0 n - 1| := by
            gcongr
        _ = |v n / v0 n - 1| + |b n / b0 n - 1| := by ring
    · have hadd : Tendsto (fun n : ℕ ↦ ‖v n / v0 n - 1‖ + ‖b n / b0 n - 1‖) atTop (nhds 0) := by
        simpa only [zero_add, norm_zero] using hv_err.norm.add hb_err.norm
      exact hadd.congr fun n ↦ by simp only [Real.norm_eq_abs]
  have h1 := hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at h1
  exact h1.congr fun n ↦ sub_add_cancel _ 1

/-! ### 2. Theorem 3.1 Across All Three Fractional Regimes -/

/-- Theorem 3.1(1), supercritical regime (`d > 1 / 2`):
under `AssumptionMain` and `0 < f(0)`, if `ν_n → ∞` and `ν_n^{1/(2d)} / n → 0`, then
`mseAvg / (constC1 (f 0) d * ν_n^{-1/(2d)} + constC2 τ d * (ν_n^{1/(2d)} / n)^{2d - 1}) → 1`.
-/
theorem thm_mainthm_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    (hd : 1 / 2 < d) {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          (constC1 (spectralDensity ε P 0) d * (ν n) ^ (-(1 / (2 * d))) +
            constC2 τ d * ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1)))
      atTop (nhds 1) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hc1_pos : 0 < constC1 (spectralDensity ε P 0) d := constC1_pos hf0 hd.le
  have hc2_pos : 0 < constC2 τ d := constC2_pos hτ hd
  let v0 : ℕ → ℝ := fun n ↦ constC1 (spectralDensity ε P 0) d * (ν n) ^ (-(1 / (2 * d)))
  let b0 : ℕ → ℝ := fun n ↦ constC2 τ d * ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1)
  have hv0 : ∀ᶠ n : ℕ in atTop, 0 < v0 n := by
    filter_upwards [hν.eventually_gt_atTop 0] with n hνn_pos
    exact mul_pos hc1_pos (Real.rpow_pos_of_pos hνn_pos _)
  have hb0 : ∀ᶠ n : ℕ in atTop, 0 < b0 n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 0] with n hn hνn_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos hc2_pos
      (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hνn_pos _) hn_pos) _)
  have hcomb := tendsto_add_div_add_one hv0 hb0
    (propo_mainprop_var_gt_half hA hf0 hd hν hνn) (propo_mainprop_bias_gt_half hA hd hν hνn)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [mseAvg_eq_biasSqAvg_add_varAvg hA hn (ν n), add_comm]

/-- Theorem 3.1(2), refined finite-sample boundary approximation (`d = 1 / 2`):
under `AssumptionMain` at `d = 1 / 2`, there exists `C > 0` independent of `n ≥ 2` and `ν > 0`
such that `|mseAvg - refinedApprox (spectralDensity ε P) τ n ν| ≤ C * (n⁻¹ + ν / (n * log n))`.
-/
theorem thm_mainthm_half_refined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) :
    ∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
      |mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          refinedApprox (spectralDensity ε P) τ n ν| ≤
        C * ((n : ℝ)⁻¹ + ν / ((n : ℝ) * Real.log n)) := by
  obtain ⟨C₁, hC₁_pos, hB⟩ := propo_mainprop_bias_half hA
  obtain ⟨C₂, hC₂_pos, hV⟩ := propo_mainprop_var_half hA
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun n hn ν hν ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h1 : (n : ℝ)⁻¹ ≥ 0 := by positivity
  have h2 : ν / ((n : ℝ) * Real.log n) ≥ 0 := by positivity
  rw [mseAvg_eq_biasSqAvg_add_varAvg hA hn ν, refinedApprox_def]
  have hsplit :
      (biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) +
          varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2)) -
        (τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2 +
          (1 / (n : ℝ)) *
            ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2) =
      (biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2) +
        (varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          (1 / (n : ℝ)) *
            ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2) := by ring
  rw [hsplit]
  have htri := abs_add_le
    (biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
      τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
        ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
          (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2)
    (varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
      (1 / (n : ℝ)) *
        ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
          (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2)
  have hb :
      |biasSqAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          τ ^ 2 * ν ^ 2 / ((n : ℝ) * Real.log n) *
            ∑ j : Fin n, Real.sqrt (symbolS (gridPoint n j)) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2| ≤
        max C₁ C₂ * (ν / ((n : ℝ) * Real.log n)) :=
    (hB hn hν).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) h2)
  have hv :
      |varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n ν (1 / 2) -
          (1 / (n : ℝ)) *
            ∑ j : Fin n, spectralDensity ε P (gridPoint n j) /
              (1 + ν * Real.sqrt (symbolS (gridPoint n j))) ^ 2| ≤
        max C₁ C₂ * (n : ℝ)⁻¹ := by
    have hV' := hV hn hν
    exact hV'.trans
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) h1)
  linarith [mul_add (max C₁ C₂) (n : ℝ)⁻¹ (ν / ((n : ℝ) * Real.log n))]

/-- Theorem 3.1(2), leading-order logarithmic boundary asymptotic (`d = 1 / 2`):
under `AssumptionMain` at `d = 1 / 2` and `0 < f(0)`, if `ν_n → ∞`, `ν_n / n → 0`, and
`log n / (ν_n log ν_n) → 0`, then `mseAvg / ((τ² / π) * (log ν_n / log n)) → 1`. -/
theorem thm_mainthm_half_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hνn : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0))
    (hlog : Tendsto (fun n : ℕ ↦ Real.log n / (ν n * Real.log (ν n))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦
        mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
          ((τ ^ 2 / Real.pi) * (Real.log (ν n) / Real.log n)))
      atTop (nhds 1) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hB := propo_mainprop_bias_half_asymp hA hν hνn
  have hV := propo_mainprop_var_half_asymp hA hf0 hν hνn
  have hV_ratio : Tendsto (fun n : ℕ ↦
      varAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
        ((τ ^ 2 / Real.pi) * (Real.log (ν n) / Real.log n)))
      atTop (nhds 0) := by
    have hprod := (hV.const_mul (spectralDensity ε P 0 / τ ^ 2)).mul hlog
    rw [mul_one, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν.eventually_gt_atTop 1] with n hn hν1
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlognu : 0 < Real.log (ν n) := Real.log_pos hν1
    have hν_pos : 0 < ν n := zero_lt_one.trans hν1
    field_simp [hτ.ne', hf0.ne', Real.pi_pos.ne', hν_pos.ne', hlogn.ne', hlognu.ne']
  have hsum := hB.add hV_ratio
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [mseAvg_eq_biasSqAvg_add_varAvg hA hn (ν n), add_div]

/-- Theorem 3.1(3), subcritical regime (`0 < d < 1 / 2`):
under `AssumptionMain` with `d < 1 / 2`, `0 < f(0)`, and `ν_n ∈ [c₁, c₂]` eventually (`0 < c₁`),
`mseAvg / ((τ² (1 - 2d) ν_n² / π) ∫_0^π s(u)^d / (1 + ν_n s(u)^d)² du +
  (1 / π) ∫_0^π f(u) / (1 + ν_n s(u)^d)² du) → 1`. -/
theorem thm_mainthm_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0)
    (hd : d < 1 / 2) {ν : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hν_bounds : ∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) :
    Tendsto (fun n : ℕ ↦
        mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
          ((τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 / Real.pi) *
              (∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2) +
            (1 / Real.pi) *
              (∫ u in (0 : ℝ)..Real.pi,
                spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2)))
      atTop (nhds 1) := by
  have hd_pos : 0 < d := (assumptionMain_iff.mp hA).1
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hc₂_pos : 0 < c₂ := by
    obtain ⟨n₀, hn₀⟩ := hν_bounds.exists
    linarith [hn₀.1, hn₀.2]
  obtain ⟨m_b, hm_b_pos, hm_b⟩ := exists_pos_le_bias_integral_Icc hd_pos hc₁ hc₂_pos
  obtain ⟨m_v, hm_v_pos, hm_v⟩ := exists_pos_le_var_integral_Icc hd_pos hc₁ hc₂_pos
    (contDiff_one_spectralDensity_of_assumptionMain hA).continuous.continuousOn
    (fun u _ ↦ spectralDensity_nonneg hA u) hf0
  let b0 : ℕ → ℝ := fun n ↦
    (τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 / Real.pi) *
      (∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2)
  let v0 : ℕ → ℝ := fun n ↦
    (1 / Real.pi) *
      (∫ u in (0 : ℝ)..Real.pi, spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2)
  have hb0_pos : ∀ᶠ n : ℕ in atTop, 0 < b0 n := by
    filter_upwards [hν_bounds] with n hνn
    have hν_pos : 0 < ν n := hc₁.trans_le hνn.1
    have hint_mul :
        (∫ u in (0 : ℝ)..Real.pi, (ν n * symbolS u ^ d) / (1 + ν n * symbolS u ^ d) ^ 2) =
          ν n * ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ mul_div_assoc _ _ _
    have hJ : 0 < (1 / Real.pi) *
        ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2 := by
      have hm := hm_b_pos.trans_le (hm_b (ν n) hνn)
      rw [hint_mul] at hm
      have hmul : 0 < ν n * ((1 / Real.pi) *
          ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2) := by
        linarith
      exact pos_of_mul_pos_right hmul hν_pos.le
    have hc₀ : 0 < τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 := by
      have : 0 < 1 - 2 * d := by linarith
      positivity
    have heq : b0 n = (τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2) *
        ((1 / Real.pi) * ∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2) :=
      by dsimp only [b0]; ring
    rw [heq]; exact mul_pos hc₀ hJ
  have hv0_pos : ∀ᶠ n : ℕ in atTop, 0 < v0 n := by
    filter_upwards [hν_bounds] with n hνn
    exact hm_v_pos.trans_le (hm_v (ν n) hνn)
  have hcomb := tendsto_add_div_add_one hb0_pos hv0_pos
    (propo_mainprop_bias_lt_half hA hd hc₁ hν_bounds)
    (propo_mainprop_var_lt_half hA hf0 hc₁ hν_bounds)
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [mseAvg_eq_biasSqAvg_add_varAvg hA hn (ν n)]

/-- Combined Theorem 3.1: under `AssumptionMain` and `0 < f(0)`,
bundles the supercritical (`d > 1 / 2`), boundary (`d = 1 / 2`, refined and logarithmic), and
subcritical (`0 < d < 1 / 2`) MSE phase transitions. -/
theorem thm_mainthm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℤ → Ω → ℝ} {d τ : ℝ} {γ : (n : ℕ) → Fin n → Ω → ℝ}
    {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0) :
    (1 / 2 < d → ∀ {ν : ℕ → ℝ}, Tendsto ν atTop atTop →
      Tendsto (fun n : ℕ ↦ (ν n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
            (constC1 (spectralDensity ε P 0) d * (ν n) ^ (-(1 / (2 * d))) +
              constC2 τ d * ((ν n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1)))
        atTop (nhds 1)) ∧
    (d = 1 / 2 →
      (∃ C > 0, ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ ⦃ν : ℝ⦄, 0 < ν →
        |mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n ν d -
            refinedApprox (spectralDensity ε P) τ n ν| ≤
          C * ((n : ℝ)⁻¹ + ν / ((n : ℝ) * Real.log n))) ∧
      (∀ {ν : ℕ → ℝ}, Tendsto ν atTop atTop →
        Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦ Real.log n / (ν n * Real.log (ν n))) atTop (nhds 0) →
        Tendsto (fun n : ℕ ↦
            mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
              ((τ ^ 2 / Real.pi) * (Real.log (ν n) / Real.log n)))
          atTop (nhds 1))) ∧
    (d < 1 / 2 → ∀ {ν : ℕ → ℝ} {c₁ c₂ : ℝ}, 0 < c₁ →
      (∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) →
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d /
            ((τ ^ 2 * (1 - 2 * d) * (ν n) ^ 2 / Real.pi) *
                (∫ u in (0 : ℝ)..Real.pi, symbolS u ^ d / (1 + ν n * symbolS u ^ d) ^ 2) +
              (1 / Real.pi) *
                (∫ u in (0 : ℝ)..Real.pi,
                  spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2)))
        atTop (nhds 1)) := by
  refine ⟨fun hd _ hν hνn ↦ thm_mainthm_gt_half hA hf0 hd hν hνn, fun hhalf ↦ ?_,
    fun hd _ _ _ hc₁ hν_bounds ↦ thm_mainthm_lt_half hA hf0 hd hc₁ hν_bounds⟩
  subst hhalf
  exact ⟨thm_mainthm_half_refined hA,
    fun hν hνn hlog ↦ thm_mainthm_half_log hA hf0 hν hνn hlog⟩

/-! ### 3. Balanced Rate (`d > 1/2`), Model Penalty (`d = 1/2`), and Inconsistency (`d < 1/2`) -/

/-- Optimal balanced rate corollary (`d > 1 / 2`, `manu.tex` lines 561--565):
choosing `ν*(n) = (constC1 (f 0) d / ((2d - 1) * constC2 τ d)) * n^{2d - 1}` yields
`ν*(n) → ∞`, `(ν*(n))^{1/(2d)} / n → 0`, and
`mseAvg / (c₃ * n^{-(2d - 1)/(2d)}) → 1` with `c₃ > 0`, matching the nonparametric smoothness
rate `p = d - 1 / 2`. -/
theorem thm_mainthm_optimal_rate_gt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0) (hd : 1 / 2 < d) :
    let c1 : ℝ := constC1 (spectralDensity ε P 0) d
    let c2 : ℝ := constC2 τ d
    let νStar : ℕ → ℝ := fun n ↦ (c1 / ((2 * d - 1) * c2)) * (n : ℝ) ^ (2 * d - 1)
    let c3 : ℝ := c1 * (c2 / c1) ^ (1 / (2 * d)) * (2 * d) * (2 * d - 1) ^ (1 / (2 * d) - 1)
    0 < c3 ∧
      Tendsto νStar atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (νStar n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (νStar n) d /
            (c3 * (n : ℝ) ^ (-((2 * d - 1) / (2 * d)))))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (νStar n) d)
        atTop (nhds 0) := by
  have hd_pos : 0 < d := by linarith
  have h2d1_pos : 0 < 2 * d - 1 := by linarith
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  let c1 : ℝ := constC1 (spectralDensity ε P 0) d
  let c2 : ℝ := constC2 τ d
  have hc1_pos : 0 < c1 := constC1_pos hf0 hd.le
  have hc2_pos : 0 < c2 := constC2_pos hτ hd
  let k : ℝ := c1 / ((2 * d - 1) * c2)
  have hk_pos : 0 < k := div_pos hc1_pos (mul_pos h2d1_pos hc2_pos)
  let νStar : ℕ → ℝ := fun n ↦ k * (n : ℝ) ^ (2 * d - 1)
  let c3 : ℝ := c1 * (c2 / c1) ^ (1 / (2 * d)) * (2 * d) * (2 * d - 1) ^ (1 / (2 * d) - 1)
  have hc3_pos : 0 < c3 := by
    have h1 : 0 < (c2 / c1) ^ (1 / (2 * d)) := Real.rpow_pos_of_pos (div_pos hc2_pos hc1_pos) _
    have h2 : 0 < (2 * d - 1) ^ (1 / (2 * d) - 1) := Real.rpow_pos_of_pos h2d1_pos _
    positivity
  have hν_top : Tendsto νStar atTop atTop :=
    ((tendsto_rpow_atTop h2d1_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hk_pos
  have hνn_zero : Tendsto (fun n : ℕ ↦ (νStar n) ^ (1 / (2 * d)) / (n : ℝ)) atTop (nhds 0) := by
    have hexp_neg : 0 < 1 / (2 * d) := by positivity
    have hbase : Tendsto (fun n : ℕ ↦ k ^ (1 / (2 * d)) * (n : ℝ) ^ (-(1 / (2 * d))))
        atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp_neg).comp
        tendsto_natCast_atTop_atTop).const_mul (k ^ (1 / (2 * d)))
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_eq : (2 * d - 1) * (1 / (2 * d)) - 1 = -(1 / (2 * d)) := by
      field_simp [hd_pos.ne']; ring
    dsimp only [νStar]
    rw [Real.mul_rpow hk_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne', hexp_eq]
  have hmain := thm_mainthm_gt_half hA hf0 hd hν_top hνn_zero
  have hid : ∀ n : ℕ, 1 ≤ n →
      c1 * (νStar n) ^ (-(1 / (2 * d))) + c2 * ((νStar n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1) =
        c3 * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hνn_pos : 0 < νStar n := mul_pos hk_pos (Real.rpow_pos_of_pos hn_pos _)
    have hpow_n : ∀ a : ℝ, ((n : ℝ) ^ (-(1 / (2 * d)))) ^ (2 * d - 1) =
        (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) := fun _ ↦ by
      rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
    have hnu1 : (νStar n) ^ (-(1 / (2 * d))) =
        k ^ (-(1 / (2 * d))) * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) := by
      dsimp only [νStar]
      rw [Real.mul_rpow hk_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hnu2 : ((νStar n) ^ (1 / (2 * d)) / (n : ℝ)) ^ (2 * d - 1) =
        (k ^ (1 / (2 * d))) ^ (2 * d - 1) * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) := by
      have harg : (νStar n) ^ (1 / (2 * d)) / (n : ℝ) =
          k ^ (1 / (2 * d)) * (n : ℝ) ^ (-(1 / (2 * d))) := by
        dsimp only [νStar]
        rw [Real.mul_rpow hk_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
          mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']
        congr 2; field_simp [hd_pos.ne']; ring
      rw [harg, Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hn_pos.le _),
        hpow_n 0]
    have hk_pow2 : (k ^ (1 / (2 * d))) ^ (2 * d - 1) = k ^ (1 - 1 / (2 * d)) := by
      rw [← Real.rpow_mul hk_pos.le]; congr 1; field_simp [hd_pos.ne']
    have hc3_alg : c1 * k ^ (-(1 / (2 * d))) + c2 * k ^ (1 - 1 / (2 * d)) = c3 := by
      have hk1 : k ^ (1 - 1 / (2 * d)) = k * k ^ (-(1 / (2 * d))) := by
        rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_one]
      have hk_neg : k ^ (-(1 / (2 * d))) =
          (c2 / c1) ^ (1 / (2 * d)) * (2 * d - 1) ^ (1 / (2 * d)) := by
        rw [← Real.mul_rpow (div_pos hc2_pos hc1_pos).le h2d1_pos.le, Real.rpow_neg hk_pos.le,
          ← Real.inv_rpow hk_pos.le]
        congr 1; dsimp only [k]; field_simp [hc1_pos.ne', hc2_pos.ne', h2d1_pos.ne']
      have hfac : c1 * k ^ (-(1 / (2 * d))) + c2 * k ^ (1 - 1 / (2 * d)) =
          c1 * k ^ (-(1 / (2 * d))) * (1 + (2 * d - 1)⁻¹) := by
        rw [hk1]
        have hc2k : c2 * k = c1 * (2 * d - 1)⁻¹ := by
          dsimp only [k]; field_simp [hc2_pos.ne', h2d1_pos.ne']
        linear_combination (k ^ (-(1 / (2 * d)))) * hc2k
      rw [hfac, hk_neg]
      have h2d_eq : (2 * d - 1) ^ (1 / (2 * d)) * (1 + (2 * d - 1)⁻¹) =
          (2 * d) * (2 * d - 1) ^ (1 / (2 * d) - 1) := by
        rw [show (1 + (2 * d - 1)⁻¹ : ℝ) = (2 * d) * (2 * d - 1)⁻¹ by
          field_simp [h2d1_pos.ne']; ring,
          ← mul_assoc, mul_comm ((2 * d - 1) ^ (1 / (2 * d))) (2 * d), mul_assoc,
          ← Real.rpow_neg_one, ← Real.rpow_add h2d1_pos, ← sub_eq_add_neg]
      dsimp only [c3]
      calc c1 * ((c2 / c1) ^ (1 / (2 * d)) * (2 * d - 1) ^ (1 / (2 * d))) *
              (1 + (2 * d - 1)⁻¹)
          = c1 * (c2 / c1) ^ (1 / (2 * d)) *
              ((2 * d - 1) ^ (1 / (2 * d)) * (1 + (2 * d - 1)⁻¹)) := by ring
        _ = c1 * (c2 / c1) ^ (1 / (2 * d)) *
              ((2 * d) * (2 * d - 1) ^ (1 / (2 * d) - 1)) := by rw [h2d_eq]
        _ = c1 * (c2 / c1) ^ (1 / (2 * d)) * (2 * d) * (2 * d - 1) ^ (1 / (2 * d) - 1) := by
            ring
    rw [hnu1, hnu2, hk_pow2]
    linear_combination (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) * hc3_alg
  have hrate : Tendsto (fun n : ℕ ↦
      mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (νStar n) d /
        (c3 * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))))) atTop (nhds 1) := by
    refine hmain.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [hid n hn]
  have hcons : Tendsto (fun n : ℕ ↦
      mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (νStar n) d) atTop (nhds 0) := by
    have hexp : 0 < (2 * d - 1) / (2 * d) := div_pos h2d1_pos (by linarith)
    have hrhs0 : Tendsto (fun n : ℕ ↦ c3 * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))))
        atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul c3
    have hprod := hrate.mul hrhs0
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_ne : c3 * (n : ℝ) ^ (-((2 * d - 1) / (2 * d))) ≠ 0 :=
      (mul_pos hc3_pos (Real.rpow_pos_of_pos hn_pos _)).ne'
    exact div_mul_cancel₀ _ hden_ne
  exact ⟨hc3_pos, hν_top, hνn_zero, hrate, hcons⟩

/-- Boundary-regime model-penalty consistency (`d = 1 / 2`, `manu.tex` lines 565--566):
under `AssumptionMain` at `d = 1 / 2` and `0 < f(0)`, the model penalty
`ν(n) = ρ(0) / σ_γ²(1/2, n) = (ρ(0) / τ²) * log n` satisfies `ν → ∞`, `ν / n → 0`,
`log n / (ν log ν) → 0`, and yields the consistent convergence rate
`mseAvg / ((τ² / π) * (log (log n) / log n)) → 1`, hence `mseAvg → 0`. -/
theorem thm_mainthm_model_penalty_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ}
    (hA : AssumptionMain P ε (1 / 2) τ γ β) (hf0 : 0 < spectralDensity ε P 0) :
    let ν : ℕ → ℝ := fun n ↦ autocovariance ε P 0 / sigmaGammaSq (1 / 2) τ n
    Tendsto ν atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ Real.log n / (ν n * Real.log (ν n))) atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
            ((τ ^ 2 / Real.pi) * (Real.log (Real.log n) / Real.log n)))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2))
        atTop (nhds 0) := by
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hρ0 : 0 < autocovariance ε P 0 := (assumptionMain_iff.mp hA).2.2.2.2.2.1
  let c : ℝ := autocovariance ε P 0 / τ ^ 2
  have hc_pos : 0 < c := div_pos hρ0 (sq_pos_of_pos hτ)
  let ν : ℕ → ℝ := fun n ↦ autocovariance ε P 0 / sigmaGammaSq (1 / 2) τ n
  have hν_eq : ∀ n : ℕ, ν n = c * Real.log n := fun n ↦ by
    dsimp only [ν, c]
    rw [sigmaGammaSq_half, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hν_top : Tendsto ν atTop atTop := by
    have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos
    exact h.congr fun n ↦ (hν_eq n).symm
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hνn_zero : Tendsto (fun n : ℕ ↦ ν n / (n : ℝ)) atTop (nhds 0) := by
    have h := (hlog_div.comp tendsto_natCast_atTop_atTop).const_mul c
    rw [mul_zero] at h
    exact h.congr fun n ↦ by
      dsimp only [Function.comp_def]
      rw [hν_eq n, mul_div_assoc]
  have hlog_cond : Tendsto (fun n : ℕ ↦ Real.log n / (ν n * Real.log (ν n))) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (c * Real.log (c * Real.log n))⁻¹) atTop (nhds 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      exact ((Real.tendsto_log_atTop.comp
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos)
        ).const_mul_atTop hc_pos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [hν_eq n, mul_comm c (Real.log n), mul_assoc, div_mul_eq_div_div, div_self hlog_pos.ne',
      one_div]
  have hmain := thm_mainthm_half_log hA hf0 hν_top hνn_zero hlog_cond
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 1 < Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  have hratio_log : Tendsto (fun n : ℕ ↦
      Real.log (ν n) / Real.log (Real.log n)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦
        Real.log c / Real.log (Real.log n) + 1) atTop (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
          tendsto_natCast_atTop_atTop))).add tendsto_const_nhds
    rw [zero_add] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hlog_ev] with n hlog_gt1
    have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt1
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt1
    rw [hν_eq n, Real.log_mul hc_pos.ne' hlog_pos.ne', add_div, div_self hll_pos.ne']
  have hrate : Tendsto (fun n : ℕ ↦
      mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
        ((τ ^ 2 / Real.pi) * (Real.log (Real.log n) / Real.log n))) atTop (nhds 1) := by
    have hprod := hmain.mul hratio_log
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hlog_ev, hν_top.eventually_gt_atTop 1] with n hlog_gt1 hν1
    have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt1
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt1
    have hlogν_ne : Real.log (ν n) ≠ 0 := (Real.log_pos hν1).ne'
    field_simp [hτ.ne', Real.pi_pos.ne', hlog_pos.ne', hll_pos.ne', hlogν_ne]
  have hcons : Tendsto (fun n : ℕ ↦
      mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2))
      atTop (nhds 0) := by
    have hr_ll : Tendsto (fun n : ℕ ↦
        (τ ^ 2 / Real.pi) * (Real.log (Real.log n) / Real.log n)) atTop (nhds 0) := by
      have h_log_rat : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x)
          atTop (nhds 0) := hlog_div.comp Real.tendsto_log_atTop
      simpa using (h_log_rat.comp tendsto_natCast_atTop_atTop).const_mul (τ ^ 2 / Real.pi)
    have hprod := hrate.mul hr_ll
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hlog_ev] with n hlog_gt1
    have hll_pos : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt1
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt1
    have hden_ne : (τ ^ 2 / Real.pi) * (Real.log (Real.log n) / Real.log n) ≠ 0 :=
      (mul_pos (div_pos (sq_pos_of_pos hτ) Real.pi_pos) (div_pos hll_pos hlog_pos)).ne'
    exact div_mul_cancel₀ _ hden_ne
  exact ⟨hν_top, hνn_zero, hlog_cond, hrate, hcons⟩

/-- Subcritical-regime inconsistency (`0 < d < 1 / 2`, `manu.tex` lines 566 and 934--936):
under `AssumptionMain` with `d < 1 / 2` and `0 < f(0)`, for both any `ν_n ∈ [c₁, c₂]` (`0 < c₁`)
and specifically the model penalty `ν(n) = ρ(0) / σ_γ²(d, n) → ρ(0) / (τ² (1 - 2d)) > 0`,
`mseAvg` stays bounded away from zero by a positive constant `m > 0`, so consistent trend
recovery fails (`¬ Tendsto (fun n ↦ mseAvg ...) atTop (nhds 0)`). -/
theorem thm_mainthm_inconsistent_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) (hf0 : 0 < spectralDensity ε P 0) (hd : d < 1 / 2) :
    (∀ {ν : ℕ → ℝ} {c₁ c₂ : ℝ}, 0 < c₁ →
      (∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) →
      ∃ m > 0, ∀ᶠ n : ℕ in atTop,
        m ≤ mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d) ∧
    (let νModel : ℕ → ℝ := fun n ↦ autocovariance ε P 0 / sigmaGammaSq d τ n
     Tendsto νModel atTop (nhds (autocovariance ε P 0 / (τ ^ 2 * (1 - 2 * d)))) ∧
       ∃ m > 0, ∀ᶠ n : ℕ in atTop,
         m ≤ mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (νModel n) d) := by
  have hd_pos : 0 < d := (assumptionMain_iff.mp hA).1
  have hτ : 0 < τ := (assumptionMain_iff.mp hA).2.1
  have hρ0 : 0 < autocovariance ε P 0 := (assumptionMain_iff.mp hA).2.2.2.2.2.1
  have h12d : 0 < 1 - 2 * d := by linarith
  have hgen : ∀ {ν : ℕ → ℝ} {c₁ c₂ : ℝ}, 0 < c₁ →
      (∀ᶠ n : ℕ in atTop, c₁ ≤ ν n ∧ ν n ≤ c₂) →
      ∃ m > 0, ∀ᶠ n : ℕ in atTop,
        m ≤ mseAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d := by
    intro ν c₁ c₂ hc₁ hν_bounds
    have hc₂_pos : 0 < c₂ := by
      obtain ⟨n₀, hn₀⟩ := hν_bounds.exists
      linarith [hn₀.1, hn₀.2]
    obtain ⟨mv, hmv_pos, hmv⟩ := exists_pos_le_var_integral_Icc hd_pos hc₁ hc₂_pos
      (contDiff_one_spectralDensity_of_assumptionMain hA).continuous.continuousOn
      (fun u _ ↦ spectralDensity_nonneg hA u) hf0
    have hV := propo_mainprop_var_lt_half hA hf0 hc₁ hν_bounds
    refine ⟨mv / 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℕ), hν_bounds,
      hV.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hνn hVgt
    have htarget_ge : mv ≤ (1 / Real.pi) *
        ∫ u in (0 : ℝ)..Real.pi, spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2 :=
      hmv (ν n) hνn
    have htarget_pos : 0 < (1 / Real.pi) *
        ∫ u in (0 : ℝ)..Real.pi, spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2 :=
      hmv_pos.trans_le htarget_ge
    have hvar_ge : mv / 2 ≤
        varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d := by
      have h1 : (1 / 2 : ℝ) * ((1 / Real.pi) *
          ∫ u in (0 : ℝ)..Real.pi, spectralDensity ε P u / (1 + ν n * symbolS u ^ d) ^ 2) ≤
          varAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d :=
        (lt_div_iff₀ htarget_pos).mp hVgt |>.le
      nlinarith
    have hbias_nn : 0 ≤
        biasSqAvg P (trendVec d γ β) (obsVec ε (trendVec d γ β)) n (ν n) d := by
      rw [biasSqAvg_def]
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
    rw [mseAvg_eq_biasSqAvg_add_varAvg hA hn (ν n)]
    linarith
  let L : ℝ := autocovariance ε P 0 / (τ ^ 2 * (1 - 2 * d))
  have hL_pos : 0 < L := div_pos hρ0 (mul_pos (sq_pos_of_pos hτ) h12d)
  let νModel : ℕ → ℝ := fun n ↦ autocovariance ε P 0 / sigmaGammaSq d τ n
  have hν_lim : Tendsto νModel atTop (nhds L) :=
    tendsto_const_nhds.div (tendsto_sigmaGammaSq_of_lt_half hd τ)
      (mul_pos (sq_pos_of_pos hτ) h12d).ne'
  have hν_bounds : ∀ᶠ n : ℕ in atTop, L / 2 ≤ νModel n ∧ νModel n ≤ 3 * L / 2 :=
    hν_lim.eventually (Icc_mem_nhds (by linarith) (by linarith))
  exact ⟨@hgen, hν_lim, hgen (by positivity : 0 < L / 2) hν_bounds⟩

/-! ### 4. Remark 2.1: Toeplitz Eigenvalues & Weighted MSE -/

/-- Spectral bounds for the Toeplitz error covariance matrix `T_n(f)` (Remark 2.1):
under `AssumptionMain`, if `0 < c₁ ≤ f(u) ≤ c₂` on `[0, π]`, then `T_n(f)` is positive definite
and every eigenvalue of `T_n(f)` lies in `[c₁, c₂]`. -/
theorem realToeplitzSymbol_posDef_and_eigenvalues_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hf_bnd : ∀ u ∈ Set.Icc 0 Real.pi, c₁ ≤ spectralDensity ε P u ∧ spectralDensity ε P u ≤ c₂)
    (n : ℕ) :
    ∃ (hPD : (Matrix.realToeplitzSymbol n (spectralDensity ε P)).PosDef),
      ∀ i : Fin n,
        c₁ ≤ hPD.isHermitian.eigenvalues i ∧ hPD.isHermitian.eigenvalues i ≤ c₂ := by
  have hstat := (assumptionMain_iff.mp hA).2.2.1
  have hf_cont : Continuous (spectralDensity ε P) :=
    (contDiff_one_spectralDensity_of_assumptionMain hA).continuous
  have hf_int : IntervalIntegrable (spectralDensity ε P) volume (-Real.pi) Real.pi :=
    hf_cont.intervalIntegrable _ _
  have hf_Icc : ∀ u ∈ Set.Icc (-Real.pi) Real.pi,
      c₁ ≤ spectralDensity ε P u ∧ spectralDensity ε P u ≤ c₂ := fun u hu ↦ by
    rcases le_total 0 u with hu0 | hu0
    · exact hf_bnd u ⟨hu0, hu.2⟩
    · rw [← spectralDensity_even hstat u]
      exact hf_bnd (-u) ⟨by linarith, by linarith [hu.1]⟩
  have hPD : (Matrix.realToeplitzSymbol n (spectralDensity ε P)).PosDef :=
    Matrix.posDef_realToeplitzSymbol_of_nonneg_of_continuous_pos
      hf_cont.continuousOn (fun u hu ↦ hc₁.le.trans (hf_Icc u hu).1)
      ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
        hc₁.trans_le (hf_bnd 0 ⟨le_rfl, Real.pi_pos.le⟩).1⟩
  refine ⟨hPD, fun i ↦ ?_⟩
  rcases n with _ | m
  · exact i.elim0
  · have hmin : c₁ ≤ (Matrix.isHermitian_realToeplitzSymbol (m + 1)
        (spectralDensity ε P)).minEigenvalue :=
      Matrix.le_minEigenvalue_realToeplitzSymbol hf_int fun u hu ↦ (hf_Icc u hu).1
    have hmax : (Matrix.isHermitian_realToeplitzSymbol (m + 1)
        (spectralDensity ε P)).maxEigenvalue ≤ c₂ :=
      Matrix.maxEigenvalue_realToeplitzSymbol_le hf_int fun u hu ↦ (hf_Icc u hu).2
    exact ⟨hmin.trans (hPD.isHermitian.minEigenvalue_le_eigenvalues i),
      (hPD.isHermitian.eigenvalues_le_maxEigenvalue i).trans hmax⟩

/-- Remark 2.1: if the error spectral density `f` satisfies
`0 < c₁ ≤ f(u) ≤ c₂` on `[0, π]`, then the covariance matrix `R_ε = T_n(f)` is positive definite
and the weighted MSE quadratic form `(μ̂ - μ)ᵀ R_ε⁻¹ (μ̂ - μ)` is sandwiched between
`c₂⁻¹ ‖μ̂ - μ‖₂²` and `c₁⁻¹ ‖μ̂ - μ‖₂²` uniformly in `n`, `ν`, and `ω`. -/
theorem rmk_tecnihcalwls_weightedMSE_equiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} {d τ : ℝ}
    {γ : (n : ℕ) → Fin n → Ω → ℝ} {β : (n : ℕ) → Fin (Nat.ceil d) → Ω → ℝ}
    (hA : AssumptionMain P ε d τ γ β) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hf_bnd : ∀ u ∈ Set.Icc 0 Real.pi, c₁ ≤ spectralDensity ε P u ∧ spectralDensity ε P u ≤ c₂)
    (n : ℕ) (ν : ℝ) (ω : Ω) :
    let Rε : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j : Fin n ↦ autocovariance ε P ((i : ℤ) - j)
    let err : EuclideanSpace ℝ (Fin n) :=
      trendEst n ν d (obsVec ε (trendVec d γ β) n ω) - trendVec d γ β n ω
    Rε.PosDef ∧
      c₂⁻¹ * ‖err‖ ^ 2 ≤ dotProduct err.ofLp (Rε⁻¹ *ᵥ err.ofLp) ∧
      dotProduct err.ofLp (Rε⁻¹ *ᵥ err.ofLp) ≤ c₁⁻¹ * ‖err‖ ^ 2 := by
  obtain ⟨hPD, heig⟩ := realToeplitzSymbol_posDef_and_eigenvalues_mem_Icc hA hc₁ hf_bnd n
  have hR_eq : Matrix.of (fun i j : Fin n ↦ autocovariance ε P ((i : ℤ) - j)) =
      Matrix.realToeplitzSymbol n (spectralDensity ε P) :=
    (realToeplitzSymbol_spectralDensity_eq hA n).symm
  have hPD_R : (Matrix.of (fun i j : Fin n ↦ autocovariance ε P ((i : ℤ) - j))).PosDef := by
    rw [hR_eq]; exact hPD
  refine ⟨hPD_R, ?_⟩
  have hbounds := weightedMSE_bounds_of_posDef hPD hc₁
    (fun i ↦ (heig i).1) (fun i ↦ (heig i).2)
    (trendEst n ν d (obsVec ε (trendVec d γ β) n ω) - trendVec d γ β n ω)
  simpa only [← hR_eq] using hbounds

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses Across All Three Regimes -/

/-- Joint intended-domain non-vacuity witness across all three phase-transition regimes
(`d = 1 > 1 / 2`, `d = 1 / 2`, and `d = 1 / 4 < 1 / 2`): for each regime, there exists a
nontrivial probability space with non-white-noise `MA(1)` errors (`f(0) = 4 > 0`), i.i.d.
innovations `γ`, and nonzero initial trend coefficients `β` jointly satisfying `AssumptionMain`
and every asymptotic hypothesis of the corresponding Theorem 3.1 / corollary statement. -/
theorem exists_thm_mainthm_maOne_witnesses :
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ)
      (β : (n : ℕ) → Fin (Nat.ceil (1 : ℝ)) → Ω → ℝ) (ν : ℕ → ℝ) (c3 : ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧ (∀ σSq : ℝ, ¬ IsWhiteNoise ε σSq P) ∧
      AssumptionMain P ε 1 1 γ β ∧ 0 < spectralDensity ε P 0 ∧ 0 < c3 ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec 1 γ β) (obsVec ε (trendVec 1 γ β)) n (ν n) 1 /
            (c3 * (n : ℝ) ^ (-((2 * (1 : ℝ) - 1) / (2 * (1 : ℝ))))))
        atTop (nhds 1)) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ)
      (β : (n : ℕ) → Fin (Nat.ceil (1 / 2 : ℝ)) → Ω → ℝ) (ν : ℕ → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧ (∀ σSq : ℝ, ¬ IsWhiteNoise ε σSq P) ∧
      AssumptionMain P ε (1 / 2) 1 γ β ∧ 0 < spectralDensity ε P 0 ∧
      Tendsto (fun n : ℕ ↦
          mseAvg P (trendVec (1 / 2) γ β) (obsVec ε (trendVec (1 / 2) γ β)) n (ν n) (1 / 2) /
            ((1 ^ 2 / Real.pi) * (Real.log (Real.log n) / Real.log n)))
        atTop (nhds 1)) ∧
    (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (γ : (n : ℕ) → Fin n → Ω → ℝ)
      (β : (n : ℕ) → Fin (Nat.ceil (1 / 4 : ℝ)) → Ω → ℝ) (ν : ℕ → ℝ) (m : ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧ (∀ σSq : ℝ, ¬ IsWhiteNoise ε σSq P) ∧
      AssumptionMain P ε (1 / 4) 1 γ β ∧ 0 < spectralDensity ε P 0 ∧ 0 < m ∧
      ∀ᶠ n : ℕ in atTop,
        m ≤ mseAvg P (trendVec (1 / 4) γ β) (obsVec ε (trendVec (1 / 4) γ β)) n (ν n) (1 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Ω, mΩ, P, ε, γ, β, _, hnot_wn, _, hA, _, hf0⟩ :=
      exists_assumptionMain_maOne_witness (d := 1) (τ := 1) one_pos one_pos
    obtain ⟨hc3_pos, _, _, hrate, _⟩ :=
      thm_mainthm_optimal_rate_gt_half hA hf0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨Ω, mΩ, P, ε, γ, β, _, _, inferInstance, hnot_wn, hA, hf0, hc3_pos, hrate⟩
  · obtain ⟨Ω, mΩ, P, ε, γ, β, _, hnot_wn, _, hA, _, hf0⟩ :=
      exists_assumptionMain_maOne_witness (d := 1 / 2) (τ := 1) (by norm_num) one_pos
    obtain ⟨_, _, _, hrate, _⟩ := thm_mainthm_model_penalty_half hA hf0
    exact ⟨Ω, mΩ, P, ε, γ, β, _, inferInstance, hnot_wn, hA, hf0, hrate⟩
  · obtain ⟨Ω, mΩ, P, ε, γ, β, _, hnot_wn, _, hA, _, hf0⟩ :=
      exists_assumptionMain_maOne_witness (d := 1 / 4) (τ := 1) (by norm_num) one_pos
    obtain ⟨_, _, m, hm_pos, hm⟩ :=
      thm_mainthm_inconsistent_lt_half hA hf0 (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    exact ⟨Ω, mΩ, P, ε, γ, β, _, m, inferInstance, hnot_wn, hA, hf0, hm_pos, hm⟩

end Papers.arxiv_2609_06727

end

end
