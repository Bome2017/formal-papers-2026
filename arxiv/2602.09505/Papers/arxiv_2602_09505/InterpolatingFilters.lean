module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.Bounds.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Spectral Filter Family Interpolating Between Tikhonov and Spectral Cutoff

This module formalizes under standard Lean axioms the spectral filter family `(q_τ)_{τ ≥ 0}`
interpolating between Tikhonov regularization (`τ = 0`) and spectral cutoff (`τ → ∞`), together
with Borel measurability, continuity, steepness monotonicity around the threshold `√α`, endpoint
limits at `τ = 0` and `τ → ∞`, and spectral regularization filter bounds.

## Main declarations

* `Papers.arxiv_2602_09505.tikhonovFilter`, `Papers.arxiv_2602_09505.cutoffFilter`,
  `Papers.arxiv_2602_09505.interpFilter`: the Tikhonov filter `q_0`, the spectral cutoff filter
  `q_∞`, and the interpolating family `q_τ(α, σ) = (1 + (√α / σ)^(2 + τ))⁻¹` (guarded to `0` for
  `σ ≤ 0`).
* `Papers.arxiv_2602_09505.interpFilter_zero`,
  `Papers.arxiv_2602_09505.tendsto_interpFilter_atTop`: exact agreement with Tikhonov
  regularization at `τ = 0` and pointwise convergence to the spectral cutoff filter as `τ → ∞`.
* `Papers.arxiv_2602_09505.strictAntiOn_interpFilter_of_lt_sqrt`,
  `Papers.arxiv_2602_09505.strictMonoOn_interpFilter_of_sqrt_lt`,
  `Papers.arxiv_2602_09505.strictMonoOn_interpFilter_sigma`: monotonicity in `τ` below and above
  the transition singular value `√α` and strict monotonicity in `σ` on `[0, ∞)`.
* `Papers.arxiv_2602_09505.interpFilter_le_inv_sqrt_mul`,
  `Papers.arxiv_2602_09505.tendsto_interpFilter_nhdsGT_zero`: uniform linear singular-value
  bound and small-parameter limit `α ↓ 0`.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 615–660):
* Section 2.2: `tikhonovFilter`,
  `cutoffFilter`, `interpFilter`, `interpFilter_zero`, `tendsto_interpFilter_atTop`,
  `strictAntiOn_interpFilter_of_lt_sqrt`, `strictMonoOn_interpFilter_of_sqrt_lt`,
  `strictMonoOn_interpFilter_sigma`, `interpFilter_le_inv_sqrt_mul`,
  `tendsto_interpFilter_nhdsGT_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology
open scoped ENNReal

namespace Papers.arxiv_2602_09505

/-! ### Tikhonov, spectral cutoff, and interpolating filter functions -/

section FilterFunctions

/-- The Tikhonov spectral filter `q_0(α, σ) = σ² / (α + σ²)`. -/
def tikhonovFilter (α σ : ℝ) : ℝ :=
  σ ^ 2 / (α + σ ^ 2)

/-- Definitional formula for `tikhonovFilter`. -/
theorem tikhonovFilter_def (α σ : ℝ) :
    tikhonovFilter α σ = σ ^ 2 / (α + σ ^ 2) :=
  rfl

@[simp, grind =]
theorem tikhonovFilter_zero_right (α : ℝ) :
    tikhonovFilter α 0 = 0 := by
  simp [tikhonovFilter]

/-- For `0 < α`, `tikhonovFilter α σ` is nonnegative for all `σ : ℝ`. -/
theorem tikhonovFilter_nonneg {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    0 ≤ tikhonovFilter α σ := by
  rw [tikhonovFilter]
  exact div_nonneg (sq_nonneg σ) (by positivity)

/-- For `0 < α`, `tikhonovFilter α σ ≤ 1` for all `σ : ℝ`. -/
theorem tikhonovFilter_le_one {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    tikhonovFilter α σ ≤ 1 := by
  rw [tikhonovFilter, div_le_one (by positivity)]
  linarith

/-- Uniform amplitude bound `|tikhonovFilter α σ| ≤ 1` for `0 < α`. -/
theorem abs_tikhonovFilter_le_one {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    |tikhonovFilter α σ| ≤ 1 := by
  rw [abs_of_nonneg (tikhonovFilter_nonneg hα σ)]
  exact tikhonovFilter_le_one hα σ

/-- Continuity of `σ ↦ tikhonovFilter α σ` for `0 < α`. -/
theorem continuous_tikhonovFilter {α : ℝ} (hα : 0 < α) :
    Continuous (tikhonovFilter α) := by
  unfold tikhonovFilter
  exact (continuous_id.pow 2).div (continuous_const.add (continuous_id.pow 2))
    fun σ ↦ by positivity

/-- Borel measurability of `σ ↦ tikhonovFilter α σ` for every `α : ℝ`. -/
theorem measurable_tikhonovFilter (α : ℝ) :
    Measurable (tikhonovFilter α) := by
  unfold tikhonovFilter
  exact (measurable_id.pow_const 2).div (measurable_const.add (measurable_id.pow_const 2))

/-- Value `tikhonovFilter α (√α) = 1 / 2` at the transition singular value `σ = √α`. -/
theorem tikhonovFilter_sqrt {α : ℝ} (hα : 0 < α) :
    tikhonovFilter α (Real.sqrt α) = 1 / 2 := by
  rw [tikhonovFilter, Real.sq_sqrt hα.le]
  field_simp [hα.ne']
  ring

/-- Sharp linear singular-value bound `|tikhonovFilter α σ| ≤ (1 / (2 √α)) σ` for `0 < α` and
`0 ≤ σ`. -/
theorem tikhonovFilter_le_inv_two_sqrt_mul {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) :
    |tikhonovFilter α σ| ≤ 1 / (2 * Real.sqrt α) * σ := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [abs_of_nonneg (tikhonovFilter_nonneg hα σ), tikhonovFilter, one_div_mul_eq_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hnonneg : 0 ≤ σ * (Real.sqrt α - σ) ^ 2 := mul_nonneg hσ (sq_nonneg _)
  nlinarith

/-- Right-hand small-parameter limit `\lim_{α ↓ 0} tikhonovFilter α σ = 1` for `0 < σ`. -/
theorem tendsto_tikhonovFilter_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α ↦ tikhonovFilter α σ) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun α : ℝ ↦ σ ^ 2 / (α + σ ^ 2)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by positivity)
  have hval : σ ^ 2 / ((0 : ℝ) + σ ^ 2) = 1 := by
    rw [zero_add, div_self (pow_ne_zero 2 hσ.ne')]
  exact tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hcont.tendsto)

/-- The spectral cutoff (truncated singular value) filter `q_∞(α, σ)`, equal to `1` for `√α < σ`,
`1 / 2` for `σ = √α`, and `0` for `σ < √α`. -/
def cutoffFilter (α σ : ℝ) : ℝ :=
  if Real.sqrt α < σ then 1 else if σ = Real.sqrt α then 1 / 2 else 0

/-- Definitional formula for `cutoffFilter`. -/
theorem cutoffFilter_def (α σ : ℝ) :
    cutoffFilter α σ = if Real.sqrt α < σ then 1 else if σ = Real.sqrt α then 1 / 2 else 0 :=
  rfl

/-- Above the threshold `√α < σ`, `cutoffFilter α σ = 1`. -/
theorem cutoffFilter_of_gt {α σ : ℝ} (h : Real.sqrt α < σ) :
    cutoffFilter α σ = 1 := by
  unfold cutoffFilter
  split_ifs
  rfl

/-- At the threshold `σ = √α`, `cutoffFilter α σ = 1 / 2`. -/
theorem cutoffFilter_of_eq {α σ : ℝ} (h : σ = Real.sqrt α) :
    cutoffFilter α σ = 1 / 2 := by
  unfold cutoffFilter
  split_ifs with h1
  · linarith
  · rfl

@[simp, grind =]
theorem cutoffFilter_sqrt (α : ℝ) :
    cutoffFilter α (Real.sqrt α) = 1 / 2 :=
  cutoffFilter_of_eq rfl

/-- Below the threshold `σ < √α`, `cutoffFilter α σ = 0`. -/
theorem cutoffFilter_of_lt {α σ : ℝ} (h : σ < Real.sqrt α) :
    cutoffFilter α σ = 0 := by
  unfold cutoffFilter
  split_ifs with h1 h2 <;> linarith

/-- Borel measurability of `σ ↦ cutoffFilter α σ` for every `α : ℝ`. -/
theorem measurable_cutoffFilter (α : ℝ) :
    Measurable (cutoffFilter α) := by
  unfold cutoffFilter
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const)

/-- Nonnegativity `0 ≤ cutoffFilter α σ` for all `α, σ : ℝ`. -/
theorem cutoffFilter_nonneg (α σ : ℝ) :
    0 ≤ cutoffFilter α σ := by
  unfold cutoffFilter
  split_ifs <;> norm_num

/-- Upper bound `cutoffFilter α σ ≤ 1` for all `α, σ : ℝ`. -/
theorem cutoffFilter_le_one (α σ : ℝ) :
    cutoffFilter α σ ≤ 1 := by
  unfold cutoffFilter
  split_ifs <;> norm_num

/-- Uniform amplitude bound `|cutoffFilter α σ| ≤ 1`. -/
theorem abs_cutoffFilter_le_one (α σ : ℝ) :
    |cutoffFilter α σ| ≤ 1 := by
  rw [abs_of_nonneg (cutoffFilter_nonneg α σ)]
  exact cutoffFilter_le_one α σ

/-- Linear singular-value bound `|cutoffFilter α σ| ≤ (1 / √α) σ` for `0 < α` and `0 ≤ σ`. -/
theorem cutoffFilter_le_inv_sqrt_mul {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) :
    |cutoffFilter α σ| ≤ 1 / Real.sqrt α * σ := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [abs_of_nonneg (cutoffFilter_nonneg α σ)]
  unfold cutoffFilter
  split_ifs with h1 h2
  · rw [one_div_mul_eq_div, one_le_div hsqrt]
    exact h1.le
  · rw [h2, one_div_mul_cancel hsqrt.ne']
    norm_num
  · exact mul_nonneg (by positivity) hσ

/-- Right-hand small-parameter limit `\lim_{α ↓ 0} cutoffFilter α σ = 1` for `0 < σ`. -/
theorem tendsto_cutoffFilter_nhdsGT_zero {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun α ↦ cutoffFilter α σ) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos hσ)] with α hα
  have hlt : Real.sqrt α < σ :=
    (Real.sqrt_lt_sqrt hα.1.le hα.2).trans_eq (Real.sqrt_sq hσ.le)
  exact (cutoffFilter_of_gt hlt).symm

/-- The interpolating spectral filter family `q_τ(α, σ) = (1 + (√α / σ)^(2 + τ))⁻¹` for `0 < σ`,
guarded to `0` on `σ ≤ 0` so that division by zero at `σ = 0` does not produce a spurious nonzero
value. -/
def interpFilter (τ α σ : ℝ) : ℝ :=
  if σ ≤ 0 then 0 else (1 + (Real.sqrt α / σ) ^ (2 + τ))⁻¹

/-- Definitional formula for `interpFilter`. -/
theorem interpFilter_def (τ α σ : ℝ) :
    interpFilter τ α σ = if σ ≤ 0 then 0 else (1 + (Real.sqrt α / σ) ^ (2 + τ))⁻¹ :=
  rfl

/-- On strictly positive singular values `0 < σ`, `interpFilter τ α σ` is given by
`1 / (1 + (√α / σ)^(2 + τ))`. -/
theorem interpFilter_of_pos (τ α : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    interpFilter τ α σ = 1 / (1 + (Real.sqrt α / σ) ^ (2 + τ)) := by
  rw [interpFilter]
  split_ifs with h
  · linarith
  · rw [one_div]

/-- For `σ ≤ 0`, `interpFilter τ α σ = 0`. -/
theorem interpFilter_of_nonpos (τ α : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    interpFilter τ α σ = 0 := by
  rw [interpFilter]
  split_ifs
  rfl

@[simp, grind =]
theorem interpFilter_zero_right (τ α : ℝ) :
    interpFilter τ α 0 = 0 :=
  interpFilter_of_nonpos τ α le_rfl

/-- Nonnegativity `0 ≤ interpFilter τ α σ` for all `τ, α, σ : ℝ`. -/
theorem interpFilter_nonneg (τ α σ : ℝ) :
    0 ≤ interpFilter τ α σ := by
  rw [interpFilter]
  split_ifs with h
  · exact le_rfl
  · have hσ : 0 < σ := not_le.mp h
    have hr : 0 ≤ (Real.sqrt α / σ) ^ (2 + τ) :=
      Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg α) hσ.le) _
    positivity

/-- Upper bound `interpFilter τ α σ ≤ 1` for all `τ, α, σ : ℝ`. -/
theorem interpFilter_le_one (τ α σ : ℝ) :
    interpFilter τ α σ ≤ 1 := by
  rw [interpFilter]
  split_ifs with h
  · exact zero_le_one
  · have hσ : 0 < σ := not_le.mp h
    have hr : 0 ≤ (Real.sqrt α / σ) ^ (2 + τ) :=
      Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg α) hσ.le) _
    exact inv_le_one_of_one_le₀ (by linarith)

/-- Uniform amplitude bound `|interpFilter τ α σ| ≤ 1` for all `τ, α, σ : ℝ`. -/
theorem abs_interpFilter_le_one (τ α σ : ℝ) :
    |interpFilter τ α σ| ≤ 1 := by
  rw [abs_of_nonneg (interpFilter_nonneg τ α σ)]
  exact interpFilter_le_one τ α σ

/-- Rational real-power representation `interpFilter τ α σ = σ^(2 + τ) / (σ^(2 + τ) + √α^(2 + τ))`
valid for all `0 ≤ τ`, `α : ℝ`, and `0 ≤ σ` (including `σ = 0`). -/
theorem interpFilter_eq_rpow_div {τ α σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    interpFilter τ α σ = σ ^ (2 + τ) / (σ ^ (2 + τ) + Real.sqrt α ^ (2 + τ)) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [interpFilter_zero_right, Real.zero_rpow (by linarith), zero_div]
  · rw [interpFilter_of_pos τ α hσ_pos, Real.div_rpow (Real.sqrt_nonneg α) hσ_pos.le]
    have hpow : 0 < σ ^ (2 + τ) := Real.rpow_pos_of_pos hσ_pos _
    field_simp [hpow.ne']

/-- Factored denominator representation
`interpFilter τ α σ = σ^(2 + τ) / (σ^(2 + τ) + α * √α ^ τ)` for `0 ≤ τ`, `0 < α`, and `0 ≤ σ`. -/
theorem interpFilter_eq_rpow_div_mul_sqrt {τ α σ : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) (hσ : 0 ≤ σ) :
    interpFilter τ α σ = σ ^ (2 + τ) / (σ ^ (2 + τ) + α * Real.sqrt α ^ τ) := by
  rw [interpFilter_eq_rpow_div hτ hσ]
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [Real.rpow_add hsqrt_pos 2 τ, Real.rpow_two, Real.sq_sqrt hα.le]

/-- Continuity of `σ ↦ interpFilter τ α σ` on `[0, ∞)` for `0 ≤ τ` and `0 < α`. -/
theorem continuousOn_interpFilter {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    ContinuousOn (interpFilter τ α) (Set.Ici 0) := by
  have hpow_cont : Continuous (fun σ : ℝ ↦ σ ^ (2 + τ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hsqrt_pow_pos : 0 < Real.sqrt α ^ (2 + τ) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _
  have hcont_rhs :
      ContinuousOn (fun σ : ℝ ↦ σ ^ (2 + τ) / (σ ^ (2 + τ) + Real.sqrt α ^ (2 + τ)))
        (Set.Ici 0) := by
    refine hpow_cont.continuousOn.div (hpow_cont.continuousOn.add continuousOn_const) ?_
    intro σ hσ
    have hσ_pow : 0 ≤ σ ^ (2 + τ) := Real.rpow_nonneg hσ _
    linarith
  exact hcont_rhs.congr fun σ hσ ↦ interpFilter_eq_rpow_div hτ hσ

/-- Borel measurability of `σ ↦ interpFilter τ α σ` for all `τ, α : ℝ`. -/
theorem measurable_interpFilter (τ α : ℝ) :
    Measurable (interpFilter τ α) := by
  unfold interpFilter
  exact Measurable.ite measurableSet_Iic measurable_const
    ((measurable_const.add ((measurable_const.div measurable_id).pow_const (2 + τ))).inv)

/-- At `τ = 0`, `interpFilter 0 α σ` coincides with the Tikhonov filter `tikhonovFilter α σ` for
`0 < α` and `0 ≤ σ`. -/
theorem interpFilter_zero {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) :
    interpFilter 0 α σ = tikhonovFilter α σ := by
  rw [interpFilter_eq_rpow_div le_rfl hσ, add_zero, Real.rpow_two, Real.rpow_two,
    Real.sq_sqrt hα.le, add_comm, tikhonovFilter]

/-- Fixed-point value `interpFilter τ α (√α) = 1 / 2` at the transition threshold `σ = √α` for
every `τ : ℝ` and `0 < α`. -/
theorem interpFilter_sqrt (τ : ℝ) {α : ℝ} (hα : 0 < α) :
    interpFilter τ α (Real.sqrt α) = 1 / 2 := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [interpFilter_of_pos τ α hsqrt, div_self hsqrt.ne', Real.one_rpow]
  norm_num

/-- As `τ → ∞`, `interpFilter τ α σ` converges pointwise to the spectral cutoff filter
`cutoffFilter α σ` for all `0 < α` and `0 ≤ σ`. -/
theorem tendsto_interpFilter_atTop {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) :
    Tendsto (fun τ : ℝ ↦ interpFilter τ α σ) atTop (𝓝 (cutoffFilter α σ)) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [cutoffFilter_of_lt hsqrt]
    simp only [interpFilter_zero_right]
    exact tendsto_const_nhds
  · have hexp : Tendsto (fun τ : ℝ ↦ 2 + τ) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    rcases lt_trichotomy σ (Real.sqrt α) with hlt | rfl | hgt
    · rw [cutoffFilter_of_lt hlt]
      have hr : 1 < Real.sqrt α / σ := (one_lt_div hσ_pos).mpr hlt
      have hrpow : Tendsto (fun τ : ℝ ↦ (Real.sqrt α / σ) ^ (2 + τ)) atTop atTop :=
        (tendsto_rpow_atTop_of_base_gt_one _ hr).comp hexp
      have hdenom : Tendsto (fun τ : ℝ ↦ 1 + (Real.sqrt α / σ) ^ (2 + τ)) atTop atTop :=
        tendsto_const_nhds.add_atTop hrpow
      have hinv := tendsto_inv_atTop_zero.comp hdenom
      refine hinv.congr fun τ ↦ ?_
      rw [Function.comp_apply, interpFilter_of_pos τ α hσ_pos, one_div]
    · rw [cutoffFilter_sqrt]
      simp_rw [interpFilter_sqrt _ hα]
      exact tendsto_const_nhds
    · rw [cutoffFilter_of_gt hgt]
      have hr0 : 0 < Real.sqrt α / σ := div_pos hsqrt hσ_pos
      have hr1 : Real.sqrt α / σ < 1 := (div_lt_one hσ_pos).mpr hgt
      have hrpow : Tendsto (fun τ : ℝ ↦ (Real.sqrt α / σ) ^ (2 + τ)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hr1).comp hexp
      have hdenom : Tendsto (fun τ : ℝ ↦ 1 + (Real.sqrt α / σ) ^ (2 + τ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hrpow
      rw [add_zero] at hdenom
      have hinv : Tendsto (fun τ : ℝ ↦ (1 + (Real.sqrt α / σ) ^ (2 + τ))⁻¹) atTop (𝓝 1⁻¹) :=
        hdenom.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr fun τ ↦ ?_
      rw [interpFilter_of_pos τ α hσ_pos, one_div]

/-- Below the threshold `0 < σ < √α`, `τ ↦ interpFilter τ α σ` is strictly decreasing on `[0, ∞)`,
making the suppression below `√α` steeper as `τ` increases. -/
theorem strictAntiOn_interpFilter_of_lt_sqrt {α σ : ℝ} (hσ : 0 < σ) (hlt : σ < Real.sqrt α) :
    StrictAntiOn (fun τ ↦ interpFilter τ α σ) (Set.Ici 0) := by
  intro τ₁ _ τ₂ _ hτ
  dsimp only
  rw [interpFilter_of_pos τ₁ α hσ, interpFilter_of_pos τ₂ α hσ, one_div, one_div]
  have hr : 1 < Real.sqrt α / σ := (one_lt_div hσ).mpr hlt
  have hpow_lt : (Real.sqrt α / σ) ^ (2 + τ₁) < (Real.sqrt α / σ) ^ (2 + τ₂) :=
    Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)
  have hpos₁ : 0 < 1 + (Real.sqrt α / σ) ^ (2 + τ₁) := by
    have := Real.rpow_pos_of_pos (zero_lt_one.trans hr) (2 + τ₁)
    linarith
  exact inv_strictAnti₀ hpos₁ (by linarith)

/-- Above the threshold `√α < σ` (with `0 < α`), `τ ↦ interpFilter τ α σ` is strictly increasing
on `[0, ∞)`, making the passband transition above `√α` steeper as `τ` increases. -/
theorem strictMonoOn_interpFilter_of_sqrt_lt {α σ : ℝ} (hα : 0 < α) (hlt : Real.sqrt α < σ) :
    StrictMonoOn (fun τ ↦ interpFilter τ α σ) (Set.Ici 0) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hσ : 0 < σ := hsqrt.trans hlt
  intro τ₁ _ τ₂ _ hτ
  dsimp only
  rw [interpFilter_of_pos τ₁ α hσ, interpFilter_of_pos τ₂ α hσ, one_div, one_div]
  have hr0 : 0 < Real.sqrt α / σ := div_pos hsqrt hσ
  have hr1 : Real.sqrt α / σ < 1 := (div_lt_one hσ).mpr hlt
  have hpow_gt : (Real.sqrt α / σ) ^ (2 + τ₂) < (Real.sqrt α / σ) ^ (2 + τ₁) :=
    Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 (by linarith)
  have hpos₂ : 0 < 1 + (Real.sqrt α / σ) ^ (2 + τ₂) := by
    have := Real.rpow_pos_of_pos hr0 (2 + τ₂)
    linarith
  exact inv_strictAnti₀ hpos₂ (by linarith)

/-- For fixed `0 ≤ τ` and `0 < α`, `σ ↦ interpFilter τ α σ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_interpFilter_sigma {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) :
    StrictMonoOn (interpFilter τ α) (Set.Ici 0) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  intro σ₁ hσ₁ σ₂ _ hlt
  have hσ₂_pos : 0 < σ₂ := lt_of_le_of_lt hσ₁ hlt
  rcases eq_or_lt_of_le hσ₁ with rfl | hσ₁_pos
  · rw [interpFilter_zero_right, interpFilter_of_pos τ α hσ₂_pos]
    have hr : 0 ≤ (Real.sqrt α / σ₂) ^ (2 + τ) :=
      Real.rpow_nonneg (div_nonneg hsqrt.le hσ₂_pos.le) _
    positivity
  · rw [interpFilter_of_pos τ α hσ₁_pos, interpFilter_of_pos τ α hσ₂_pos, one_div, one_div]
    have hdiv_lt : Real.sqrt α / σ₂ < Real.sqrt α / σ₁ :=
      div_lt_div_of_pos_left hsqrt hσ₁_pos hlt
    have hpow_lt : (Real.sqrt α / σ₂) ^ (2 + τ) < (Real.sqrt α / σ₁) ^ (2 + τ) :=
      Real.rpow_lt_rpow (div_nonneg hsqrt.le hσ₂_pos.le) hdiv_lt (by linarith)
    have hpos₂ : 0 < 1 + (Real.sqrt α / σ₂) ^ (2 + τ) := by
      have := Real.rpow_nonneg (div_nonneg hsqrt.le hσ₂_pos.le) (2 + τ)
      linarith
    exact inv_strictAnti₀ hpos₂ (by linarith)

/-- Uniform linear singular-value bound `|interpFilter τ α σ| ≤ (1 / √α) σ` for all `0 ≤ τ`,
`0 < α`, and `0 ≤ σ`. -/
theorem interpFilter_le_inv_sqrt_mul {τ α σ : ℝ} (hτ : 0 ≤ τ) (hα : 0 < α) (hσ : 0 ≤ σ) :
    |interpFilter τ α σ| ≤ 1 / Real.sqrt α * σ := by
  rw [abs_of_nonneg (interpFilter_nonneg τ α σ)]
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    let t : ℝ := σ / Real.sqrt α
    have ht : 0 < t := div_pos hσ_pos hs
    have ht_pow : 0 < t ^ (2 + τ) := Real.rpow_pos_of_pos ht _
    have hinv_eq : Real.sqrt α / σ = t⁻¹ := by dsimp only [t]; rw [inv_div]
    have hval : interpFilter τ α σ = t ^ (2 + τ) / (t ^ (2 + τ) + 1) := by
      rw [interpFilter_of_pos τ α hσ_pos, hinv_eq, Real.inv_rpow ht.le]
      field_simp [ht_pow.ne']
    have hrhs : 1 / Real.sqrt α * σ = t := one_div_mul_eq_div (Real.sqrt α) σ
    rw [hval, hrhs, div_le_iff₀ (by positivity)]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle : t ^ (2 + τ) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
      rw [Real.rpow_one] at hle
      nlinarith [mul_nonneg ht.le ht_pow.le]
    · nlinarith [ht, ht_pow]

/-- Right-hand small-parameter limit `\lim_{α ↓ 0} interpFilter τ α σ = 1` for `0 ≤ τ` and
`0 < σ`. -/
theorem tendsto_interpFilter_nhdsGT_zero {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ) :
    Tendsto (fun α ↦ interpFilter τ α σ) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun α : ℝ ↦ Real.sqrt α / σ) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).div_const σ
    rwa [Real.sqrt_zero, zero_div] at h
  have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ (2 + τ)) 0 :=
    Real.continuousAt_rpow_const 0 (2 + τ) (Or.inr (by linarith))
  have hrpow : Tendsto (fun α : ℝ ↦ (Real.sqrt α / σ) ^ (2 + τ)) (𝓝 0) (𝓝 0) := by
    have h := hrpow_cont.tendsto.comp hdiv
    rwa [Real.zero_rpow (by linarith)] at h
  have hdenom : Tendsto (fun α : ℝ ↦ 1 + (Real.sqrt α / σ) ^ (2 + τ)) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hrpow
  have hinv : Tendsto (fun α : ℝ ↦ (1 + (Real.sqrt α / σ) ^ (2 + τ))⁻¹) (𝓝 0) (𝓝 1) := by
    simpa using hdenom.inv₀ one_ne_zero
  refine (tendsto_nhdsWithin_of_tendsto_nhds hinv).congr fun α ↦ ?_
  rw [interpFilter_of_pos τ α hσ, one_div]

end FilterFunctions

end Papers.arxiv_2602_09505
