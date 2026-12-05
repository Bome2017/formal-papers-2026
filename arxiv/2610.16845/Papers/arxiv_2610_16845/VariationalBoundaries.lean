module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.VariationalRates
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variational Allocation Boundaries and Signal-Strength Slope Bounds

Lipschitz signal-slope bounds for `L_U` and `L_S`, the unique signal-allocation crossing
`θ_* ∈ (0, 1)` (`cor:oracle-allocation`), the fixed-`r` common-signal boundary
`s_* ∈ (0, 4r(e^τ-1)]`, and their variational supremum formulas for `arXiv:2610.16845v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.limitingOracleRisk_unscaled_slope_bounds` /
  `limitingOracleRisk_standardized_slope_bounds`: uniform signal-strength slope bounds in
  `[e^{-τ}/2, 1/2]` for `L_U` in `r` and `[e^{-τ}/8, 1/8]` for `L_S` in `s`.
* `Papers.arxiv_2610_16845.cor_oracle_allocation` /
  `oracle_allocation_crossing_eq_sSup`: unique signal-allocation crossing `θ_* ∈ (0, 1)` along
  `θ ↦ (4(1 - θ)v, θv)` (`cor:oracle-allocation`) and its variational maximum characterization.
* `Papers.arxiv_2610_16845.existsUnique_common_signal_boundary` /
  `common_signal_boundary_eq_sSup`: unique fixed-`r` common-signal boundary `s_* > 0`, its bracket
  `s_* ≤ 4r(e^τ - 1)`, and its variational maximum characterization.

## Source correspondence

* Section 3 (`cor:oracle-allocation`, `main.tex` lines 552–582) and Appendix C, Subsection C.2
  (`sec:oracle-variational`, `main.tex` lines 1429–1464) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter
open scoped Topology

/-! ### Signal-Strength Slope Bounds (`main.tex:1441`, `1447`) -/

/-- `limitingOracleRisk .unscaled` is independent of the common signal strength `s`. -/
theorem limitingOracleRisk_unscaled_indep_s (s₁ s₂ r ν τ : ℝ) :
    limitingOracleRisk .unscaled s₁ r ν τ = limitingOracleRisk .unscaled s₂ r ν τ := by
  have heq : limitingObjective .unscaled s₁ r ν τ = limitingObjective .unscaled s₂ r ν τ := by
    ext α
    simp [limitingObjective_unscaled]
  simp only [limitingOracleRisk_def, heq]

private lemma limitingDecayFactor_bounds {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-τ) ≤ limitingDecayFactor τ α ∧ limitingDecayFactor τ α ≤ 1 := by
  rw [limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
  have hd0 : 0 ≤ α * (2 - α) := mul_nonneg hα.1 (by linarith [hα.2])
  have hd1 : α * (2 - α) ≤ 1 := by nlinarith [sq_nonneg (α - 1)]
  refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hd1 hτ]
  · exact neg_nonpos.mpr (mul_nonneg hτ hd0)

/-- Uniform slope bounds for `L_U` with respect to rare signal strength `r` (`main.tex:1441`):
`(exp(-τ) / 2) * (r₂ - r₁) ≤ L_U(r₂) - L_U(r₁) ≤ (1 / 2) * (r₂ - r₁)`. -/
theorem limitingOracleRisk_unscaled_slope_bounds {s r₁ r₂ ν τ : ℝ}
    (hr : r₁ ≤ r₂) (hτ : 0 ≤ τ) :
    Real.exp (-τ) / 2 * (r₂ - r₁) ≤
        limitingOracleRisk .unscaled s r₂ ν τ - limitingOracleRisk .unscaled s r₁ ν τ ∧
      limitingOracleRisk .unscaled s r₂ ν τ - limitingOracleRisk .unscaled s r₁ ν τ ≤
        (1 / 2 : ℝ) * (r₂ - r₁) := by
  obtain ⟨α₁, hα₁, heq₁, -⟩ := exists_mem_Icc_limitingObjective_eq .unscaled s r₁ ν τ
  obtain ⟨α₂, hα₂, heq₂, -⟩ := exists_mem_Icc_limitingObjective_eq .unscaled s r₂ ν τ
  have hdiff : ∀ α, limitingObjective .unscaled s r₂ ν τ α -
      limitingObjective .unscaled s r₁ ν τ α = (r₂ - r₁) * limitingDecayFactor τ α / 2 := by
    intro α
    simp only [limitingObjective_unscaled]
    ring
  have hle_diff : Real.exp (-τ) / 2 * (r₂ - r₁) ≤
      limitingObjective .unscaled s r₂ ν τ α₂ - limitingObjective .unscaled s r₁ ν τ α₂ := by
    rw [hdiff α₂]
    have hz := (limitingDecayFactor_bounds hτ hα₂).1
    have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr)
    linarith
  have hge_diff : limitingObjective .unscaled s r₂ ν τ α₁ -
      limitingObjective .unscaled s r₁ ν τ α₁ ≤ (1 / 2 : ℝ) * (r₂ - r₁) := by
    rw [hdiff α₁]
    have hz := (limitingDecayFactor_bounds hτ hα₁).2
    have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hr)
    linarith
  have h1 := limitingOracleRisk_le .unscaled s r₁ ν τ hα₂
  have h2 := limitingOracleRisk_le .unscaled s r₂ ν τ hα₁
  exact ⟨by linarith [hle_diff, h1, heq₂], by linarith [hge_diff, h2, heq₁]⟩

/-- Uniform slope bounds for `L_S` with respect to common signal strength `s` (`main.tex:1447`):
`(exp(-τ) / 8) * (s₂ - s₁) ≤ L_S(s₂) - L_S(s₁) ≤ (1 / 8) * (s₂ - s₁)`. -/
theorem limitingOracleRisk_standardized_slope_bounds {s₁ s₂ r ν τ : ℝ}
    (hs : s₁ ≤ s₂) (hτ : 0 ≤ τ) :
    Real.exp (-τ) / 8 * (s₂ - s₁) ≤
        limitingOracleRisk .standardized s₂ r ν τ - limitingOracleRisk .standardized s₁ r ν τ ∧
      limitingOracleRisk .standardized s₂ r ν τ - limitingOracleRisk .standardized s₁ r ν τ ≤
        (1 / 8 : ℝ) * (s₂ - s₁) := by
  obtain ⟨α₁, hα₁, heq₁, -⟩ := exists_mem_Icc_limitingObjective_eq .standardized s₁ r ν τ
  obtain ⟨α₂, hα₂, heq₂, -⟩ := exists_mem_Icc_limitingObjective_eq .standardized s₂ r ν τ
  have hdiff : ∀ α, limitingObjective .standardized s₂ r ν τ α -
      limitingObjective .standardized s₁ r ν τ α = (s₂ - s₁) * limitingDecayFactor τ α / 8 := by
    intro α
    simp only [limitingObjective_standardized, initialSubgroupSignal_def]
    ring
  have hle_diff : Real.exp (-τ) / 8 * (s₂ - s₁) ≤
      limitingObjective .standardized s₂ r ν τ α₂ -
        limitingObjective .standardized s₁ r ν τ α₂ := by
    rw [hdiff α₂]
    have hz := (limitingDecayFactor_bounds hτ hα₂).1
    have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs)
    linarith
  have hge_diff : limitingObjective .standardized s₂ r ν τ α₁ -
      limitingObjective .standardized s₁ r ν τ α₁ ≤ (1 / 8 : ℝ) * (s₂ - s₁) := by
    rw [hdiff α₁]
    have hz := (limitingDecayFactor_bounds hτ hα₁).2
    have hmul := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs)
    linarith
  have h1 := limitingOracleRisk_le .standardized s₁ r ν τ hα₂
  have h2 := limitingOracleRisk_le .standardized s₂ r ν τ hα₁
  exact ⟨by linarith [hle_diff, h1, heq₂], by linarith [hge_diff, h2, heq₁]⟩

/-- `L_U` is strictly increasing in the rare signal strength `r` for `τ ≥ 0`. -/
theorem strictMono_limitingOracleRisk_unscaled_rare (s ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictMono (fun r ↦ limitingOracleRisk .unscaled s r ν τ) := by
  intro r₁ r₂ hr
  have hslope := (limitingOracleRisk_unscaled_slope_bounds hr.le hτ (s := s) (ν := ν)).1
  have hpos : 0 < Real.exp (-τ) / 2 * (r₂ - r₁) :=
    mul_pos (div_pos (Real.exp_pos _) zero_lt_two) (sub_pos.mpr hr)
  linarith

/-- `L_U` is continuous in the rare signal strength `r` for `τ ≥ 0`. -/
theorem continuous_limitingOracleRisk_unscaled_rare (s ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun r ↦ limitingOracleRisk .unscaled s r ν τ) := by
  refine Metric.continuous_iff.mpr fun r₀ ε hε ↦ ⟨2 * ε, by positivity, fun r hr ↦ ?_⟩
  rw [Real.dist_eq] at hr ⊢
  rcases le_total r₀ r with hle | hle
  · have h := limitingOracleRisk_unscaled_slope_bounds (s := s) (ν := ν) hle hτ
    have hnn : 0 ≤ limitingOracleRisk .unscaled s r ν τ -
        limitingOracleRisk .unscaled s r₀ ν τ := by
      have : 0 ≤ Real.exp (-τ) / 2 * (r - r₀) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le zero_le_two) (sub_nonneg.mpr hle)
      linarith
    rw [abs_of_nonneg hnn]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hr
    linarith
  · have h := limitingOracleRisk_unscaled_slope_bounds (s := s) (ν := ν) hle hτ
    have hnn : 0 ≤ limitingOracleRisk .unscaled s r₀ ν τ -
        limitingOracleRisk .unscaled s r ν τ := by
      have : 0 ≤ Real.exp (-τ) / 2 * (r₀ - r) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le zero_le_two) (sub_nonneg.mpr hle)
      linarith
    rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hr
    linarith

/-- `L_S` is strictly increasing in the common signal strength `s` for `τ ≥ 0`. -/
theorem strictMono_limitingOracleRisk_standardized_common (r ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    StrictMono (fun s ↦ limitingOracleRisk .standardized s r ν τ) := by
  intro s₁ s₂ hs
  have hslope := (limitingOracleRisk_standardized_slope_bounds hs.le hτ (r := r) (ν := ν)).1
  have hpos : 0 < Real.exp (-τ) / 8 * (s₂ - s₁) :=
    mul_pos (div_pos (Real.exp_pos _) (by norm_num)) (sub_pos.mpr hs)
  linarith

/-- `L_S` is continuous in the common signal strength `s` for `τ ≥ 0`. -/
theorem continuous_limitingOracleRisk_standardized_common (r ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun s ↦ limitingOracleRisk .standardized s r ν τ) := by
  refine Metric.continuous_iff.mpr fun s₀ ε hε ↦ ⟨8 * ε, by positivity, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  rcases le_total s₀ s with hle | hle
  · have h := limitingOracleRisk_standardized_slope_bounds (r := r) (ν := ν) hle hτ
    have hnn : 0 ≤ limitingOracleRisk .standardized s r ν τ -
        limitingOracleRisk .standardized s₀ r ν τ := by
      have : 0 ≤ Real.exp (-τ) / 8 * (s - s₀) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) (sub_nonneg.mpr hle)
      linarith
    rw [abs_of_nonneg hnn]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs
    linarith
  · have h := limitingOracleRisk_standardized_slope_bounds (r := r) (ν := ν) hle hτ
    have hnn : 0 ≤ limitingOracleRisk .standardized s₀ r ν τ -
        limitingOracleRisk .standardized s r ν τ := by
      have : 0 ≤ Real.exp (-τ) / 8 * (s₀ - s) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le (by norm_num)) (sub_nonneg.mpr hle)
      linarith
    rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hs
    linarith

/-! ### Signal-Allocation Crossing (`cor:oracle-allocation`, `main.tex:552-582`, `1431-1438`) -/

lemma initialSubgroupSignal_alloc (v θ : ℝ) :
    initialSubgroupSignal (4 * (1 - θ) * v) (θ * v) = v := by
  rw [initialSubgroupSignal_def]
  ring

/-- Along the allocation path `(4(1 - θ)v, θv)`, `L_S` is constant in `θ`. -/
theorem limitingOracleRisk_standardized_alloc (v ν τ θ : ℝ) :
    limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ =
      limitingOracleRisk .standardized (4 * v) 0 ν τ := by
  have heq : limitingObjective .standardized (4 * (1 - θ) * v) (θ * v) ν τ =
      limitingObjective .standardized (4 * v) 0 ν τ := by
    ext α
    simp only [limitingObjective_standardized, initialSubgroupSignal_def]
    ring_nf
  simp only [limitingOracleRisk_def, heq]

/-- Slope bounds along the allocation path: `(v e^{-τ}/2)(θ₂ - θ₁) ≤ L_U(θ₂) - L_U(θ₁) ≤
(v/2)(θ₂ - θ₁)`. -/
theorem limitingOracleRisk_unscaled_alloc_slope_bounds {v ν τ θ₁ θ₂ : ℝ}
    (hv : 0 ≤ v) (hτ : 0 ≤ τ) (hθ : θ₁ ≤ θ₂) :
    v * Real.exp (-τ) / 2 * (θ₂ - θ₁) ≤
        limitingOracleRisk .unscaled (4 * (1 - θ₂) * v) (θ₂ * v) ν τ -
          limitingOracleRisk .unscaled (4 * (1 - θ₁) * v) (θ₁ * v) ν τ ∧
      limitingOracleRisk .unscaled (4 * (1 - θ₂) * v) (θ₂ * v) ν τ -
        limitingOracleRisk .unscaled (4 * (1 - θ₁) * v) (θ₁ * v) ν τ ≤
          (v / 2) * (θ₂ - θ₁) := by
  rw [limitingOracleRisk_unscaled_indep_s (4 * (1 - θ₂) * v) (4 * (1 - θ₁) * v)]
  have hr : θ₁ * v ≤ θ₂ * v := mul_le_mul_of_nonneg_right hθ hv
  have h := limitingOracleRisk_unscaled_slope_bounds
    (s := 4 * (1 - θ₁) * v) (ν := ν) hr hτ
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ h.1
    nlinarith
  · refine le_trans h.2 ?_
    nlinarith

/-- At zero rare signal `r = 0`, `ν ≥ 0`, and `τ ≥ 0`, `L_U = 0`. -/
theorem limitingOracleRisk_unscaled_zero_signal {s ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    limitingOracleRisk .unscaled s 0 ν τ = 0 := by
  apply le_antisymm
  · simpa [limitingObjective_unscaled, unscaledCommonNoise_def, limitingDecayFactor_def,
      limitingDecayRate_def] using
      limitingOracleRisk_le .unscaled s 0 ν τ ⟨le_rfl, zero_le_one⟩
  · refine le_limitingOracleRisk .unscaled s 0 ν τ fun α hα ↦ ?_
    rw [limitingObjective_unscaled, unscaledCommonNoise_def, zero_mul, add_zero,
      limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
    have hg : 0 ≤ ν * α / (8 - α) := div_nonneg (mul_nonneg hν hα.1) (by linarith [hα.2])
    have hz1 : 0 ≤ 1 - Real.exp (-(τ * (α * (2 - α)))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hτ (mul_nonneg hα.1 (by linarith [hα.2])))))
    have hp : 0 ≤ α * (ν + ν * α / (8 - α)) / (2 - α) :=
      div_nonneg (mul_nonneg hα.1 (add_nonneg hν hg)) (by linarith [hα.2])
    exact div_nonneg (add_nonneg hg (mul_nonneg hp hz1)) zero_le_two

/-- Along the allocation path `(4(1 - θ)v, θv)`, `L_U` is strictly increasing in `θ` when `v > 0`
and `τ ≥ 0`. -/
theorem strictMono_limitingOracleRisk_unscaled_alloc {v ν τ : ℝ} (hv : 0 < v) (hτ : 0 ≤ τ) :
    StrictMono (fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) := by
  intro θ₁ θ₂ hθ
  have hslope := (limitingOracleRisk_unscaled_alloc_slope_bounds (v := v) (ν := ν) hv.le hτ
    hθ.le).1
  have hpos : 0 < v * Real.exp (-τ) / 2 * (θ₂ - θ₁) :=
    mul_pos (div_pos (mul_pos hv (Real.exp_pos _)) zero_lt_two) (sub_pos.mpr hθ)
  linarith

/-- Along the allocation path `(4(1 - θ)v, θv)`, `L_U` is continuous in `θ` for `τ ≥ 0`. -/
theorem continuous_limitingOracleRisk_unscaled_alloc (v ν : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    Continuous (fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) := by
  have hcont_r := continuous_limitingOracleRisk_unscaled_rare (4 * v) ν hτ
  have heq : (fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) =
      fun θ ↦ limitingOracleRisk .unscaled (4 * v) (θ * v) ν τ := by
    ext θ; exact limitingOracleRisk_unscaled_indep_s _ _ (θ * v) ν τ
  rw [heq]
  exact hcont_r.comp (continuous_id.mul continuous_const)

/-- For `v > 0`, `ν ≥ 0`, and `τ ≥ 0`, `L_S > 0`. -/
theorem limitingOracleRisk_standardized_pos {s r ν τ : ℝ}
    (hv : 0 < initialSubgroupSignal s r) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    0 < limitingOracleRisk .standardized s r ν τ := by
  obtain ⟨α, hα, heq, -⟩ := exists_mem_Icc_limitingObjective_eq .standardized s r ν τ
  rw [← heq, limitingObjective_standardized, limitingDecayFactor_def, limitingDecayRate_def,
    neg_mul]
  have hz_pos : 0 < Real.exp (-(τ * (α * (2 - α)))) := Real.exp_pos _
  have hz1 : 0 ≤ 1 - Real.exp (-(τ * (α * (2 - α)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hτ (mul_nonneg hα.1 (by linarith [hα.2])))))
  have hp : 0 ≤ ν * α / (2 - α) := div_nonneg (mul_nonneg hν hα.1) (by linarith [hα.2])
  linarith [mul_pos hv hz_pos, mul_nonneg hp hz1]

/-- At zero common signal (`s = 0`) with `r, ν, τ > 0`, standardized training strictly beats
unscaled training: `L_S(0, r, ν, τ) < L_U(0, r, ν, τ)`. -/
theorem limitingOracleRisk_standardized_lt_unscaled_of_common_zero {r ν τ : ℝ}
    (hr : 0 < r) (hν : 0 < ν) (hτ : 0 < τ) :
    limitingOracleRisk .standardized 0 r ν τ < limitingOracleRisk .unscaled 0 r ν τ := by
  obtain ⟨αU, hαU, heqU, -⟩ := exists_mem_Icc_limitingObjective_eq .unscaled 0 r ν τ
  rcases eq_or_lt_of_le hαU.1 with rfl | hαU_pos
  · have hU_eq : limitingOracleRisk .unscaled 0 r ν τ = r / 2 := by
      rw [← heqU]; simp [limitingObjective_unscaled, unscaledCommonNoise_def,
        limitingDecayFactor_def, limitingDecayRate_def]
    have hv : initialSubgroupSignal 0 r = r := by rw [initialSubgroupSignal_def]; ring
    have hS_lt := limitingOracleRisk_standardized_lt_init (s := 0) (r := r)
      (by rw [hv]; exact hr) hν hτ
    linarith [hU_eq, hv, hS_lt]
  · have hS_le := limitingOracleRisk_le .standardized 0 r ν τ hαU
    have hg_pos : 0 < unscaledCommonNoise ν αU := by
      rw [unscaledCommonNoise_def]; exact div_pos (mul_pos hν hαU_pos) (by linarith [hαU.2])
    have hz1 : 0 ≤ 1 - limitingDecayFactor τ αU := by
      rw [limitingDecayFactor_def, limitingDecayRate_def, neg_mul]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hτ.le (mul_nonneg hαU.1 (by linarith [hαU.2])))))
    have hrem_nn : 0 ≤ (αU * unscaledCommonNoise ν αU / (2 - αU)) *
        (1 - limitingDecayFactor τ αU) :=
      mul_nonneg (div_nonneg (mul_nonneg hαU.1 hg_pos.le) (by linarith [hαU.2])) hz1
    have hdiff : limitingObjective .unscaled 0 r ν τ αU -
        limitingObjective .standardized 0 r ν τ αU =
        (unscaledCommonNoise ν αU +
          (αU * unscaledCommonNoise ν αU / (2 - αU)) * (1 - limitingDecayFactor τ αU)) / 2 := by
      simp only [limitingObjective_unscaled, limitingObjective_standardized,
        initialSubgroupSignal_def]
      ring
    linarith [hS_le, heqU, hdiff, hg_pos, hrem_nn]

/-- Corollary 3.3 (`cor:oracle-allocation`, `main.tex:560-577`):
For fixed `v, ν, τ > 0` along `(s, r) = (4(1 - θ)v, θv)`: `L_S` is constant, `L_U` is strictly
increasing and continuous, `L_U < L_S` at `θ = 0`, `L_S < L_U` at `θ = 1`, and there is a unique
crossing `θ_* ∈ (0, 1)` with `L_U < L_S` for `θ < θ_*` and `L_S < L_U` for `θ > θ_*`. -/
theorem cor_oracle_allocation {v ν τ : ℝ} (hv : 0 < v) (hν : 0 < ν) (hτ : 0 < τ) :
    (∀ θ, limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ =
        limitingOracleRisk .standardized (4 * v) 0 ν τ) ∧
      StrictMono (fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) ∧
      Continuous (fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) ∧
      limitingOracleRisk .unscaled (4 * v) 0 ν τ <
        limitingOracleRisk .standardized (4 * v) 0 ν τ ∧
      limitingOracleRisk .standardized 0 v ν τ < limitingOracleRisk .unscaled 0 v ν τ ∧
      ∃ θStar ∈ Set.Ioo (0 : ℝ) 1,
        limitingOracleRisk .unscaled (4 * (1 - θStar) * v) (θStar * v) ν τ =
            limitingOracleRisk .standardized (4 * (1 - θStar) * v) (θStar * v) ν τ ∧
          (∀ θ, θ < θStar →
            limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ <
              limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ) ∧
          (∀ θ, θStar < θ →
            limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ <
              limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ) ∧
          (∀ θ, limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ =
            limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ → θ = θStar) := by
  have hS_const : ∀ θ, limitingOracleRisk .standardized (4 * (1 - θ) * v) (θ * v) ν τ =
      limitingOracleRisk .standardized (4 * v) 0 ν τ :=
    limitingOracleRisk_standardized_alloc v ν τ
  have hU_mono := strictMono_limitingOracleRisk_unscaled_alloc (ν := ν) (τ := τ) hv hτ.le
  have hU_cont := continuous_limitingOracleRisk_unscaled_alloc v ν hτ.le
  have h0 : limitingOracleRisk .unscaled (4 * v) 0 ν τ <
      limitingOracleRisk .standardized (4 * v) 0 ν τ := by
    rw [limitingOracleRisk_unscaled_zero_signal hν.le hτ.le]
    exact limitingOracleRisk_standardized_pos (by rw [initialSubgroupSignal_def]; linarith)
      hν.le hτ.le
  have h1 : limitingOracleRisk .standardized 0 v ν τ < limitingOracleRisk .unscaled 0 v ν τ :=
    limitingOracleRisk_standardized_lt_unscaled_of_common_zero hv hν hτ
  let fU : ℝ → ℝ := fun θ ↦ limitingOracleRisk .unscaled (4 * (1 - θ) * v) (θ * v) ν τ
  have hfU0 : fU 0 < limitingOracleRisk .standardized (4 * v) 0 ν τ := by
    simpa [fU] using h0
  have hfU1 : limitingOracleRisk .standardized (4 * v) 0 ν τ < fU 1 := by
    have hS1 : limitingOracleRisk .standardized (4 * v) 0 ν τ =
        limitingOracleRisk .standardized 0 v ν τ := by
      simpa using (hS_const 1).symm
    have hU1 : fU 1 = limitingOracleRisk .unscaled 0 v ν τ := by simp [fU]
    linarith
  have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hU_cont.continuousOn
  obtain ⟨θStar, hθmem, hθeq⟩ := hivt ⟨hfU0.le, hfU1.le⟩
  have hθ0 : 0 < θStar := lt_of_le_of_ne hθmem.1 (by rintro rfl; linarith)
  have hθ1 : θStar < 1 := lt_of_le_of_ne hθmem.2 (by rintro rfl; linarith)
  have hθeq' : fU θStar = limitingOracleRisk .standardized (4 * (1 - θStar) * v) (θStar * v) ν τ :=
    hθeq.trans (hS_const θStar).symm
  refine ⟨hS_const, hU_mono, hU_cont, h0, h1, θStar, ⟨hθ0, hθ1⟩, hθeq', ?_, ?_, ?_⟩
  · intro θ hlt
    rw [hS_const θ, ← hθeq]
    exact hU_mono hlt
  · intro θ hlt
    rw [hS_const θ, ← hθeq]
    exact hU_mono hlt
  · intro θ heq
    rw [hS_const θ, ← hθeq] at heq
    exact hU_mono.injective heq

/-- Existence and uniqueness formulation of the allocation crossing `θ_* ∈ [0, 1]`
(`cor:oracle-allocation`). -/
theorem existsUnique_oracle_allocation_crossing {v ν τ : ℝ} (hv : 0 < v) (hν : 0 < ν)
    (hτ : 0 < τ) :
    ∃! θStar, θStar ∈ Set.Icc (0 : ℝ) 1 ∧
      limitingOracleRisk .unscaled (4 * (1 - θStar) * v) (θStar * v) ν τ =
        limitingOracleRisk .standardized (4 * (1 - θStar) * v) (θStar * v) ν τ := by
  obtain ⟨-, -, -, -, -, θStar, hθ01, heq, -, -, huniq⟩ := cor_oracle_allocation hv hν hτ
  exact ⟨θStar, ⟨⟨hθ01.1.le, hθ01.2.le⟩, heq⟩, fun θ ⟨_, hθ⟩ ↦ huniq θ hθ⟩

private lemma exp_tau_decay_mul_factor (τ α : ℝ) :
    Real.exp (τ * limitingDecayRate α) * limitingDecayFactor τ α = 1 := by
  rw [limitingDecayFactor_def, ← Real.exp_add]
  simp [add_neg_cancel]

/-- Variational supremum characterization of the signal-allocation crossing (`main.tex:1434`):
`θ_* = (1/x) max_{α ∈ [0, 1]} [ (J_S(x, τ) - h(α) - P(α)(1 - z_τ(α))) e^{τ d(α)} ]`
with `x = v / ν`, together with attainment on `[0, 1]`. -/
theorem oracle_allocation_crossing_eq_sSup {v ν θStar : ℝ} (τ : ℝ)
    (hv : 0 < v) (hν : 0 < ν)
    (hcross : limitingOracleRisk .unscaled (4 * (1 - θStar) * v) (θStar * v) ν τ =
      limitingOracleRisk .standardized (4 * (1 - θStar) * v) (θStar * v) ν τ) :
    let x := v / ν
    let φ : ℝ → ℝ := fun α ↦
      (dimOracleRiskS x τ - dimCommonNoiseCoeff α -
        dimNoiseCoeffU α * (1 - limitingDecayFactor τ α)) *
        Real.exp (τ * limitingDecayRate α) / x
    θStar = sSup (φ '' Set.Icc 0 1) ∧
      ∃ αStar ∈ Set.Icc (0 : ℝ) 1, φ αStar = θStar ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1, φ α ≤ θStar := by
  intro x φ
  have hx : 0 < x := div_pos hv hν
  have hJU_eq : dimOracleRiskU (θStar * x) τ = dimOracleRiskS x τ := by
    have hU :=
      limitingOracleRisk_unscaled_eq_dimOracleRiskU (4 * (1 - θStar) * v) (θStar * v) hν τ
    have hS :=
      limitingOracleRisk_standardized_eq_dimOracleRiskS (4 * (1 - θStar) * v) (θStar * v) hν τ
    rw [initialSubgroupSignal_alloc] at hS
    rw [hU, hS] at hcross
    have hdiv : θStar * v / ν = θStar * x := by dsimp [x]; ring
    rw [hdiv] at hcross
    exact le_antisymm
      (le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity))
      (le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity))
  have hid : ∀ α, φ α ≤ θStar ↔ dimOracleRiskS x τ ≤ dimObjectiveU (θStar * x) τ α := fun α ↦ by
    have hexp_pos : 0 < Real.exp (τ * limitingDecayRate α) := Real.exp_pos _
    have hz_pos : 0 < Real.exp (-τ * limitingDecayRate α) := Real.exp_pos _
    dsimp [φ]
    rw [div_le_iff₀ hx, dimObjectiveU_def]
    constructor
    · intro h
      have h1 := mul_le_mul_of_nonneg_right h hz_pos.le
      have h2 : (dimOracleRiskS x τ - dimCommonNoiseCoeff α -
          dimNoiseCoeffU α * (1 - limitingDecayFactor τ α)) *
          Real.exp (τ * limitingDecayRate α) * Real.exp (-τ * limitingDecayRate α) =
          dimOracleRiskS x τ - dimCommonNoiseCoeff α -
            dimNoiseCoeffU α * (1 - limitingDecayFactor τ α) := by
        rw [mul_assoc, ← limitingDecayFactor_def, exp_tau_decay_mul_factor, mul_one]
      have h3 : θStar * x * Real.exp (-τ * limitingDecayRate α) =
          θStar * x * limitingDecayFactor τ α := by
        rw [limitingDecayFactor_def]
      linarith [h1, h2, h3]
    · intro h
      have h1 : dimOracleRiskS x τ - dimCommonNoiseCoeff α -
          dimNoiseCoeffU α * (1 - limitingDecayFactor τ α) ≤
          θStar * x * limitingDecayFactor τ α := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      rwa [mul_assoc, mul_comm (limitingDecayFactor τ α), exp_tau_decay_mul_factor, mul_one] at h2
  have hle : ∀ α ∈ Set.Icc (0 : ℝ) 1, φ α ≤ θStar := fun α hα ↦ by
    rw [hid α, ← hJU_eq]
    exact dimOracleRiskU_le (θStar * x) τ hα
  obtain ⟨αStar, hαStar, heqStar, -⟩ := exists_mem_Icc_dimObjectiveU_eq (θStar * x) τ
  have hφ_eq : φ αStar = θStar := by
    dsimp [φ]
    rw [← hJU_eq, ← heqStar, dimObjectiveU_def]
    have hmul : (θStar * x * limitingDecayFactor τ αStar) * Real.exp (τ * limitingDecayRate αStar) =
        θStar * x := by
      rw [mul_assoc, mul_comm (limitingDecayFactor τ αStar), exp_tau_decay_mul_factor, mul_one]
    rw [show θStar * x * limitingDecayFactor τ αStar + dimCommonNoiseCoeff αStar +
        dimNoiseCoeffU αStar * (1 - limitingDecayFactor τ αStar) - dimCommonNoiseCoeff αStar -
        dimNoiseCoeffU αStar * (1 - limitingDecayFactor τ αStar) =
        θStar * x * limitingDecayFactor τ αStar by ring, hmul, mul_div_cancel_right₀ _ hx.ne']
  refine ⟨le_antisymm ?_ ?_, αStar, hαStar, hφ_eq, hle⟩
  · exact le_csSup ⟨θStar, by rintro _ ⟨α, hα, rfl⟩; exact hle α hα⟩ ⟨αStar, hαStar, hφ_eq⟩
  · exact csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image φ)
      (by rintro _ ⟨α, hα, rfl⟩; exact hle α hα)

/-! ### Fixed-`r` Common-Signal Boundary (`main.tex:1444-1460`) -/

private lemma limitingOracleRisk_standardized_ge_init_exp {s r ν τ : ℝ}
    (hv : 0 ≤ initialSubgroupSignal s r) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    initialSubgroupSignal s r * Real.exp (-τ) / 2 ≤ limitingOracleRisk .standardized s r ν τ := by
  refine le_limitingOracleRisk .standardized s r ν τ fun α hα ↦ ?_
  rw [limitingObjective_standardized]
  have hz := (limitingDecayFactor_bounds hτ hα).1
  have hz1 : 0 ≤ 1 - limitingDecayFactor τ α := sub_nonneg.mpr (limitingDecayFactor_bounds hτ hα).2
  have hp : 0 ≤ ν * α / (2 - α) := div_nonneg (mul_nonneg hν hα.1) (by linarith [hα.2])
  linarith [mul_le_mul_of_nonneg_left hz hv, mul_nonneg hp hz1]

/-- Unique fixed-`r` common-signal boundary (`main.tex:1449-1458`): for fixed `r, ν, τ > 0`,
there exists a unique `s_* > 0` where `L_S(s_*, r, ν, τ) = L_U(s_*, r, ν, τ)`, satisfying
`0 < s_* ≤ 4r(e^τ - 1)` with `L_S < L_U` for `s < s_*` and `L_U < L_S` for `s > s_*`. -/
theorem existsUnique_common_signal_boundary {r ν τ : ℝ} (hr : 0 < r) (hν : 0 < ν) (hτ : 0 < τ) :
    ∃ sStar > 0,
      sStar ≤ 4 * r * (Real.exp τ - 1) ∧
        limitingOracleRisk .standardized sStar r ν τ = limitingOracleRisk .unscaled sStar r ν τ ∧
        (∀ s, s < sStar →
          limitingOracleRisk .standardized s r ν τ < limitingOracleRisk .unscaled s r ν τ) ∧
        (∀ s, sStar < s →
          limitingOracleRisk .unscaled s r ν τ < limitingOracleRisk .standardized s r ν τ) ∧
        (∀ s, limitingOracleRisk .standardized s r ν τ =
          limitingOracleRisk .unscaled s r ν τ → s = sStar) := by
  have hS_mono := strictMono_limitingOracleRisk_standardized_common r ν hτ.le
  have hS_cont := continuous_limitingOracleRisk_standardized_common r ν hτ.le
  let L_U := limitingOracleRisk .unscaled 0 r ν τ
  have hU_const : ∀ s, limitingOracleRisk .unscaled s r ν τ = L_U :=
    fun s ↦ limitingOracleRisk_unscaled_indep_s s 0 r ν τ
  have h0 : limitingOracleRisk .standardized 0 r ν τ < L_U :=
    limitingOracleRisk_standardized_lt_unscaled_of_common_zero hr hν hτ
  let s₁ := 4 * r * (Real.exp τ - 1)
  have hs₁_pos : 0 < s₁ :=
    mul_pos (mul_pos (by norm_num) hr) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ))
  have hU_le : L_U ≤ r / 2 := by
    simpa [L_U, limitingObjective_unscaled, unscaledCommonNoise_def, limitingDecayFactor_def,
      limitingDecayRate_def] using limitingOracleRisk_le .unscaled 0 r ν τ ⟨le_rfl, zero_le_one⟩
  have hS_s1 : r / 2 ≤ limitingOracleRisk .standardized s₁ r ν τ := by
    have hv1 : initialSubgroupSignal s₁ r = r * Real.exp τ := by
      dsimp [s₁]; rw [initialSubgroupSignal_def]; ring
    have hge := limitingOracleRisk_standardized_ge_init_exp (s := s₁) (r := r)
      (by rw [hv1]; exact mul_pos hr (Real.exp_pos τ) |>.le) hν.le hτ.le
    rw [hv1] at hge
    have hexp : r * Real.exp τ * Real.exp (-τ) = r := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith [hge, hexp]
  have hs1 : L_U ≤ limitingOracleRisk .standardized s₁ r ν τ := hU_le.trans hS_s1
  have hivt := intermediate_value_Icc hs₁_pos.le hS_cont.continuousOn
  obtain ⟨sStar, hsmem, hseq⟩ := hivt ⟨h0.le, hs1⟩
  have hs_pos : 0 < sStar := lt_of_le_of_ne hsmem.1 (by rintro rfl; linarith)
  refine ⟨sStar, hs_pos, hsmem.2, hseq.trans (hU_const sStar).symm, ?_, ?_, ?_⟩
  · intro s hlt
    rw [hU_const s, ← hseq]
    exact hS_mono hlt
  · intro s hlt
    rw [hU_const s, ← hseq]
    exact hS_mono hlt
  · intro s heq
    rw [hU_const s, ← hseq] at heq
    exact hS_mono.injective heq

/-- Variational supremum characterization of the fixed-`r` common-signal boundary
(`main.tex:1455`): `s_* = 4ν max_{α ∈ [0, 1]} [ (J_U(ρ, τ) - p(α)) e^{τ d(α)} + p(α) - ρ ]`
with `ρ = r / ν`, together with attainment on `[0, 1]`. -/
theorem common_signal_boundary_eq_sSup (r : ℝ) {ν : ℝ} (τ sStar : ℝ) (hν : 0 < ν)
    (hcross : limitingOracleRisk .standardized sStar r ν τ =
      limitingOracleRisk .unscaled sStar r ν τ) :
    let ρ := r / ν
    let ψ : ℝ → ℝ := fun α ↦
      4 * ν * ((dimOracleRiskU ρ τ - dimNoiseCoeffS α) * Real.exp (τ * limitingDecayRate α) +
        dimNoiseCoeffS α - ρ)
    sStar = sSup (ψ '' Set.Icc 0 1) ∧
      ∃ αStar ∈ Set.Icc (0 : ℝ) 1, ψ αStar = sStar ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1, ψ α ≤ sStar := by
  intro ρ ψ
  let xStar := initialSubgroupSignal sStar r / ν
  have hxStar_eq : xStar = sStar / (4 * ν) + ρ := by
    dsimp [xStar, ρ]; rw [initialSubgroupSignal_def]; field_simp [hν.ne']
  have hJS_eq : dimOracleRiskS xStar τ = dimOracleRiskU ρ τ := by
    have hS := limitingOracleRisk_standardized_eq_dimOracleRiskS sStar r hν τ
    have hU := limitingOracleRisk_unscaled_eq_dimOracleRiskU sStar r hν τ
    rw [hS, hU] at hcross
    exact le_antisymm
      (le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity))
      (le_of_mul_le_mul_left (by linarith : (ν / 2) * _ ≤ (ν / 2) * _) (by positivity))
  have hid : ∀ α, ψ α ≤ sStar ↔ dimOracleRiskU ρ τ ≤ dimObjectiveS xStar τ α := fun α ↦ by
    have hexp_pos : 0 < Real.exp (τ * limitingDecayRate α) := Real.exp_pos _
    have hz_pos : 0 < Real.exp (-τ * limitingDecayRate α) := Real.exp_pos _
    have hxs : ψ α ≤ sStar ↔ (dimOracleRiskU ρ τ - dimNoiseCoeffS α) *
        Real.exp (τ * limitingDecayRate α) + dimNoiseCoeffS α ≤ xStar := by
      have h4ν : 0 < 4 * ν := by positivity
      dsimp [ψ]
      rw [hxStar_eq]
      calc 4 * ν * ((dimOracleRiskU ρ τ - dimNoiseCoeffS α) *
              Real.exp (τ * limitingDecayRate α) + dimNoiseCoeffS α - ρ) ≤ sStar ↔
            (dimOracleRiskU ρ τ - dimNoiseCoeffS α) *
              Real.exp (τ * limitingDecayRate α) + dimNoiseCoeffS α - ρ ≤ sStar / (4 * ν) :=
          ⟨fun h ↦ (le_div_iff₀' h4ν).mpr h, fun h ↦ (le_div_iff₀' h4ν).mp h⟩
        _ ↔ (dimOracleRiskU ρ τ - dimNoiseCoeffS α) *
              Real.exp (τ * limitingDecayRate α) + dimNoiseCoeffS α ≤ sStar / (4 * ν) + ρ :=
          sub_le_iff_le_add
    rw [hxs, dimObjectiveS_def]
    constructor
    · intro h
      have h1 : (dimOracleRiskU ρ τ - dimNoiseCoeffS α) * Real.exp (τ * limitingDecayRate α) ≤
          xStar - dimNoiseCoeffS α := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hz_pos.le
      have h3 : (dimOracleRiskU ρ τ - dimNoiseCoeffS α) * Real.exp (τ * limitingDecayRate α) *
          Real.exp (-τ * limitingDecayRate α) = dimOracleRiskU ρ τ - dimNoiseCoeffS α := by
        rw [mul_assoc, ← limitingDecayFactor_def, exp_tau_decay_mul_factor, mul_one]
      have h4 : (xStar - dimNoiseCoeffS α) * Real.exp (-τ * limitingDecayRate α) =
          (xStar - dimNoiseCoeffS α) * limitingDecayFactor τ α := by
        rw [limitingDecayFactor_def]
      linarith [h2, h3, h4]
    · intro h
      have h1 : dimOracleRiskU ρ τ - dimNoiseCoeffS α ≤
          (xStar - dimNoiseCoeffS α) * limitingDecayFactor τ α := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hexp_pos.le
      have h3 : (xStar - dimNoiseCoeffS α) * limitingDecayFactor τ α *
          Real.exp (τ * limitingDecayRate α) = xStar - dimNoiseCoeffS α := by
        rw [mul_assoc, mul_comm (limitingDecayFactor τ α), exp_tau_decay_mul_factor, mul_one]
      linarith [h2, h3]
  have hle : ∀ α ∈ Set.Icc (0 : ℝ) 1, ψ α ≤ sStar := fun α hα ↦ by
    rw [hid α, ← hJS_eq]
    exact dimOracleRiskS_le xStar τ hα
  obtain ⟨αStar, hαStar, heqStar, -⟩ := exists_mem_Icc_dimObjectiveS_eq xStar τ
  have hψ_eq : ψ αStar = sStar := by
    dsimp [ψ]
    rw [← hJS_eq, ← heqStar, dimObjectiveS_def]
    have hmul : (xStar - dimNoiseCoeffS αStar) * limitingDecayFactor τ αStar *
        Real.exp (τ * limitingDecayRate αStar) = xStar - dimNoiseCoeffS αStar := by
      rw [mul_assoc, mul_comm (limitingDecayFactor τ αStar), exp_tau_decay_mul_factor, mul_one]
    have hsub : xStar * limitingDecayFactor τ αStar +
        dimNoiseCoeffS αStar * (1 - limitingDecayFactor τ αStar) - dimNoiseCoeffS αStar =
        (xStar - dimNoiseCoeffS αStar) * limitingDecayFactor τ αStar := by ring
    rw [hsub, hmul, sub_add_cancel, hxStar_eq]
    field_simp [hν.ne']; ring
  refine ⟨le_antisymm ?_ ?_, αStar, hαStar, hψ_eq, hle⟩
  · exact le_csSup ⟨sStar, by rintro _ ⟨α, hα, rfl⟩; exact hle α hα⟩ ⟨αStar, hαStar, hψ_eq⟩
  · exact csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image ψ)
      (by rintro _ ⟨α, hα, rfl⟩; exact hle α hα)

end Papers.arxiv_2610_16845
