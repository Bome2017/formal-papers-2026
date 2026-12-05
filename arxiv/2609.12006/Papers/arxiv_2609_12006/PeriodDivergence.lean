module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Papers.arxiv_2609_12006.RealOrbitPeriod

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Double-Root Period Divergence and Coalescing Turning Points

Logarithmic divergence and non-integrability of the real traveling-wave period integral
`2 ∫_α^β dU / √R(U)` when one or both turning points coalesce into double roots:

* Truncated period `T_ε(α, β) = 2 ∫_{α + ε}^β dU / √R(U)` and explicit logarithmic lower bound
  `(2 / √M) log((β - α) / ε) ≤ T_ε(α, β)` at a double root `α`, implying `T_ε(α, β) → +∞` as
  `ε → 0⁺`.
* Non-integrability of `U ↦ (√(R(U)))⁻¹` on `α..β` at a single double root (homoclinic solitary
  limit) and on both half-intervals `α..((α + β) / 2)` and `((α + β) / 2)..β` when `α < β` are
  both double roots (heteroclinic kink/antikink limit).
* Divergence `realOrbitPeriod (R_δ) α β → +∞` as `δ → 0⁺` for a family
  `R_δ(U) = (U - (α - δ))(U - α)(β - U) Q(U)` whose simple turning points `α - δ` and `α` coalesce
  into a double root.

## Main declarations

* `Papers.arxiv_2609_12006.truncatedPeriod`,
  `Papers.arxiv_2609_12006.truncatedPeriod_def`: truncated real-orbit period integral
  `2 ∫_{α + ε}^β dU / √R(U)` approaching a left turning point `α`.
* `Papers.arxiv_2609_12006.truncatedPeriod_ge_log_of_double_root`,
  `Papers.arxiv_2609_12006.tendsto_truncatedPeriod_nhdsGT_zero_of_double_root`: explicit
  logarithmic lower bound `(2 / √M) log((β - α) / ε)` and `ε → 0⁺` divergence at a double root.
* `Papers.arxiv_2609_12006.not_intervalIntegrable_inv_sqrt_of_double_root`,
  `Papers.arxiv_2609_12006.not_intervalIntegrable_inv_sqrt_of_two_double_roots`: failure of
  interval integrability in the homoclinic single-double-root and heteroclinic two-double-root
  regimes.
* `Papers.arxiv_2609_12006.tendsto_realOrbitPeriod_coalescing_roots`: divergence of
  `realOrbitPeriod` to `+∞` as two simple roots coalesce (`δ → 0⁺`).

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6.1: `truncatedPeriod`,
    `truncatedPeriod_ge_log_of_double_root`,
    `tendsto_truncatedPeriod_nhdsGT_zero_of_double_root`,
    `not_intervalIntegrable_inv_sqrt_of_double_root`,
    `not_intervalIntegrable_inv_sqrt_of_two_double_roots`,
    `tendsto_realOrbitPeriod_coalescing_roots`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2609_12006

/-! ### 1. Truncated Period and Double-Root Logarithmic Lower Bound -/

section TruncatedLogBound

/-- Truncated real-orbit period `T_ε(α, β) = 2 ∫_{α + ε}^β dU / √R(U)` approaching a left
turning point `α`. -/
def truncatedPeriod (R : Polynomial ℝ) (α β ε : ℝ) : ℝ :=
  2 * ∫ U in (α + ε)..β, (√(R.eval U))⁻¹

/-- Definitional expansion of `truncatedPeriod`. -/
theorem truncatedPeriod_def (R : Polynomial ℝ) (α β ε : ℝ) :
    truncatedPeriod R α β ε = 2 * ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ := by rfl

private lemma aestronglyMeasurable_inv_sqrt (R : Polynomial ℝ) :
    AEStronglyMeasurable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume :=
  R.continuous.sqrt.measurable.inv.aestronglyMeasurable

private lemma polynomial_factor_double_root {R : Polynomial ℝ} {α : ℝ}
    (hRα : R.eval α = 0) (hdα : R.derivative.eval α = 0) :
    ∃ Q : Polynomial ℝ, ∀ U : ℝ, R.eval U = (U - α) ^ 2 * Q.eval U := by
  obtain ⟨R₁, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hRα
  have hR₁α : R₁.eval α = 0 := by
    simpa [derivative_mul] using hdα
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hR₁α
  refine ⟨Q, fun U ↦ ?_⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

private lemma deriv_factor_two_roots_left {R Q : Polynomial ℝ} {α β : ℝ}
    (hQ : ∀ U : ℝ, R.eval U = (U - α) * (β - U) * Q.eval U) :
    R.derivative.eval α = (β - α) * Q.eval α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x))
      (1 * (β - α) + (α - α) * (-1)) α :=
    ((hasDerivAt_id α).sub_const α).mul ((hasDerivAt_id α).const_sub β)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x) * Q.eval x)
      ((1 * (β - α) + (α - α) * (-1)) * Q.eval α + (α - α) * (β - α) * Q.derivative.eval α) α :=
    h1.mul (Q.hasDerivAt α)
  have hR : HasDerivAt (fun x : ℝ ↦ R.eval x) ((β - α) * Q.eval α) α := by
    convert h2.congr_of_eventuallyEq (Eventually.of_forall hQ) using 1
    ring
  exact (R.hasDerivAt α).unique hR

private lemma deriv_factor_two_roots_right {R Q : Polynomial ℝ} {α β : ℝ}
    (hQ : ∀ U : ℝ, R.eval U = (U - α) * (β - U) * Q.eval U) :
    R.derivative.eval β = -(β - α) * Q.eval β := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x))
      (1 * (β - β) + (β - α) * (-1)) β :=
    ((hasDerivAt_id β).sub_const α).mul ((hasDerivAt_id β).const_sub β)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - α) * (β - x) * Q.eval x)
      ((1 * (β - β) + (β - α) * (-1)) * Q.eval β + (β - α) * (β - β) * Q.derivative.eval β) β :=
    h1.mul (Q.hasDerivAt β)
  have hR : HasDerivAt (fun x : ℝ ↦ R.eval x) (-(β - α) * Q.eval β) β := by
    convert h2.congr_of_eventuallyEq (Eventually.of_forall hQ) using 1
    ring
  exact (R.hasDerivAt β).unique hR

private lemma intervalIntegrable_inv_sqrt_right_root {R : Polynomial ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hbound : ∀ U ∈ Ioo a b, m * (b - U) ≤ R.eval U) :
    IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume a b := by
  have hrpow : IntervalIntegrable (fun U : ℝ ↦ (b - U) ^ (-(1 / 2 : ℝ))) volume a b := by
    have h0 := ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := b - a) (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left b).symm
    simpa [sub_sub_cancel, sub_zero] using h0
  refine (hrpow.const_mul (√m)⁻¹).mono_fun'
    (aestronglyMeasurable_inv_sqrt R).restrict ?_
  change ∀ᵐ x ∂volume.restrict (uIoc a b),
    ‖(√(R.eval x))⁻¹‖ ≤ (√m)⁻¹ * (b - x) ^ (-(1 / 2 : ℝ))
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
  filter_upwards [Ioo_ae_eq_Ioc] with U hUIoo hU
  obtain ⟨hUa, hUb⟩ := hUIoo.mpr hU
  have hsub : 0 < b - U := sub_pos.mpr hUb
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Real.rpow_neg hsub.le, ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hm.le]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hm hsub))
    (Real.sqrt_le_sqrt (hbound U ⟨hUa, hUb⟩))

private lemma intervalIntegrable_inv_sqrt_on_truncated {R : Polynomial ℝ} {α β ε : ℝ}
    (hαβ : α < β) (hε : 0 < ε) (hαεβ : α + ε ≤ β)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U)
    (hβ : R.eval β ≠ 0 ∨ (R.eval β = 0 ∧ R.derivative.eval β ≠ 0)) :
    IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume (α + ε) β := by
  rcases hβ with hβ_ne | ⟨hRβ, hdβ⟩
  · have hβ_pos : 0 < R.eval β := by
      have hge : 0 ≤ R.eval β := ContinuousWithinAt.closure_le (s := Ioo α β) (x := β)
        (by rw [closure_Ioo hαβ.ne]; exact right_mem_Icc.mpr hαβ.le)
        continuousWithinAt_const R.continuous.continuousWithinAt fun y hy ↦ (hpos y hy).le
      exact lt_of_le_of_ne hge hβ_ne.symm
    have hcont : ContinuousOn (fun U : ℝ ↦ (√(R.eval U))⁻¹) (Icc (α + ε) β) := by
      intro U hU
      have hRU : 0 < R.eval U := by
        rcases eq_or_lt_of_le hU.2 with rfl | hUβ
        · exact hβ_pos
        · exact hpos U ⟨by linarith [hU.1, hε], hUβ⟩
      exact (R.continuous.continuousAt.sqrt.inv₀
        (Real.sqrt_pos.mpr hRU).ne').continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hαεβ
  · obtain ⟨R₁, hR₁⟩ := Polynomial.dvd_iff_isRoot.mpr hRβ
    have hR₁_eq : ∀ U : ℝ, R.eval U = (β - U) * (-R₁.eval U) := fun U ↦ by
      rw [hR₁]
      simp only [eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hd_right : R.derivative.eval β = -(-R₁.eval β) := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (β - x) * (-R₁.eval x))
          ((-1) * (-R₁.eval β) + (β - β) * (-R₁.derivative.eval β)) β :=
        ((hasDerivAt_id β).const_sub β).mul (R₁.hasDerivAt β).neg
      have hR : HasDerivAt (fun x : ℝ ↦ R.eval x) (-(-R₁.eval β)) β := by
        convert h1.congr_of_eventuallyEq (Eventually.of_forall hR₁_eq) using 1
        ring
      exact (R.hasDerivAt β).unique hR
    have hnegR₁_oo : ∀ U ∈ Ioo α β, 0 < -R₁.eval U := fun U hU ↦ by
      have hR := hpos U hU
      rw [hR₁_eq U] at hR
      exact (mul_pos_iff_of_pos_left (sub_pos.mpr hU.2)).mp hR
    have hnegR₁_cc : ∀ U ∈ Icc (α + ε) β, 0 < -R₁.eval U := by
      intro U hU
      rcases eq_or_lt_of_le hU.2 with hUβ | hUb
      · subst hUβ
        have hge : 0 ≤ -R₁.eval U := ContinuousWithinAt.closure_le (s := Ioo α U) (x := U)
          (by rw [closure_Ioo hαβ.ne]; exact right_mem_Icc.mpr hαβ.le)
          continuousWithinAt_const R₁.continuous.neg.continuousWithinAt
          fun y hy ↦ (hnegR₁_oo y hy).le
        have hne : -R₁.eval U ≠ 0 := fun h0 ↦ by
          rw [h0, neg_zero] at hd_right
          exact hdβ hd_right
        exact lt_of_le_of_ne hge hne.symm
      · exact hnegR₁_oo U ⟨by linarith [hU.1, hε], hUb⟩
    obtain ⟨U₀, hU₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨α + ε, left_mem_Icc.mpr hαεβ⟩
        R₁.continuous.neg.continuousOn
    refine intervalIntegrable_inv_sqrt_right_root hαεβ (hnegR₁_cc U₀ hU₀) fun U hU ↦ ?_
    rw [hR₁_eq U]
    have hle : -R₁.eval U₀ ≤ -R₁.eval U := hmin ⟨hU.1.le, hU.2.le⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hU.2.le)

private lemma log_le_integral_inv_sqrt_of_sq_bound {R : Polynomial ℝ} {α β ε M : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hε_lt : ε < β - α)
    (hint : IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume (α + ε) β)
    (hpos : ∀ U ∈ Ioo (α + ε) β, 0 < R.eval U)
    (hle : ∀ U ∈ Ioo (α + ε) β, R.eval U ≤ M * (U - α) ^ 2) :
    (√M)⁻¹ * Real.log ((β - α) / ε) ≤ ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ := by
  have hαβ : α < β := by linarith
  have hαεβ : α + ε ≤ β := by linarith
  have hint_inv : IntervalIntegrable (fun U : ℝ ↦ (√M)⁻¹ * (U - α)⁻¹) volume (α + ε) β := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc ε (β - α)) :=
      continuousOn_id.inv₀ fun x hx ↦ (hε.trans_le hx.1).ne'
    have h1 : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume ε (β - α) :=
      hcont.intervalIntegrable_of_Icc hε_lt.le
    have h2 : IntervalIntegrable (fun U : ℝ ↦ (U - α)⁻¹) volume (α + ε) β := by
      have h := h1.comp_sub_right α
      rwa [add_comm ε α, sub_add_cancel] at h
    exact h2.const_mul (√M)⁻¹
  have hlog_eq : ∫ U in (α + ε)..β, (√M)⁻¹ * (U - α)⁻¹ =
      (√M)⁻¹ * Real.log ((β - α) / ε) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∫ U in (α + ε)..β, (U - α)⁻¹ = ∫ x in ε..(β - α), x⁻¹ := by
      have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x⁻¹) α
        (a := α + ε) (b := β)
      simp only [add_sub_cancel_left] at h
      exact h
    rw [hsub, integral_inv_of_pos hε (sub_pos.mpr hαβ)]
  rw [← hlog_eq, intervalIntegral.integral_of_le hαεβ, intervalIntegral.integral_of_le hαεβ]
  refine setIntegral_mono_ae_restrict hint_inv.1 hint.1 ?_
  change ∀ᵐ U ∂volume.restrict (Ioc (α + ε) β),
    (√M)⁻¹ * (U - α)⁻¹ ≤ (√(R.eval U))⁻¹
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [Ioo_ae_eq_Ioc] with U hUIoo hU
  have hUI : U ∈ Ioo (α + ε) β := hUIoo.mpr hU
  have hUα : 0 < U - α := by linarith [hUI.1]
  have hsqrt_le : √(R.eval U) ≤ √M * (U - α) := by
    calc √(R.eval U) ≤ √(M * (U - α) ^ 2) := Real.sqrt_le_sqrt (hle U hUI)
      _ = √M * √((U - α) ^ 2) := Real.sqrt_mul hM.le _
      _ = √M * (U - α) := by rw [Real.sqrt_sq hUα.le]
  calc (√M)⁻¹ * (U - α)⁻¹ = (√M * (U - α))⁻¹ := by rw [mul_inv, mul_comm]
    _ ≤ (√(R.eval U))⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr (hpos U hUI)) hsqrt_le

/-- **Logarithmic lower bound at a double root**: if `α` is a double root of `R` (`R(α) = 0`,
`R'(α) = 0`) with `R(U) > 0` on `(α, β)` and `β` is not a double root (`R(β) ≠ 0` or
`R(β) = 0 ∧ R'(β) ≠ 0`), then there exists `M > 0` such that for every `0 < ε < β - α`,
`(2 / √M) * log((β - α) / ε) ≤ truncatedPeriod R α β ε`. -/
theorem truncatedPeriod_ge_log_of_double_root
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hdα : R.derivative.eval α = 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U)
    (hβ : R.eval β ≠ 0 ∨ (R.eval β = 0 ∧ R.derivative.eval β ≠ 0)) :
    ∃ M > 0, ∀ ε : ℝ, 0 < ε → ε < β - α →
      (2 / √M) * Real.log ((β - α) / ε) ≤ truncatedPeriod R α β ε := by
  obtain ⟨Q, hQ⟩ := polynomial_factor_double_root hRα hdα
  obtain ⟨U₁, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, left_mem_Icc.mpr hαβ.le⟩ Q.continuous.continuousOn
  set M := max (Q.eval U₁) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM, fun ε hε hε_lt ↦ ?_⟩
  have hαεβ : α + ε ≤ β := by linarith
  have hint_R := intervalIntegrable_inv_sqrt_on_truncated hαβ hε hαεβ hpos hβ
  have hmono : (√M)⁻¹ * Real.log ((β - α) / ε) ≤ ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ := by
    refine log_le_integral_inv_sqrt_of_sq_bound hM hε hε_lt hint_R
      (fun U hU ↦ hpos U ⟨by linarith [hU.1], hU.2⟩) fun U hU ↦ ?_
    have hQM : Q.eval U ≤ M := (hmax ⟨by linarith [hU.1], hU.2.le⟩).trans (le_max_left _ _)
    rw [hQ U, mul_comm]
    exact mul_le_mul_of_nonneg_right hQM (sq_nonneg _)
  rw [truncatedPeriod_def]
  calc (2 / √M) * Real.log ((β - α) / ε) =
      2 * ((√M)⁻¹ * Real.log ((β - α) / ε)) := by ring
    _ ≤ 2 * ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ := by gcongr

/-- **Logarithmic period divergence at a double root**: as `ε → 0⁺`,
`truncatedPeriod R α β ε → +∞`. -/
theorem tendsto_truncatedPeriod_nhdsGT_zero_of_double_root
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hdα : R.derivative.eval α = 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U)
    (hβ : R.eval β ≠ 0 ∨ (R.eval β = 0 ∧ R.derivative.eval β ≠ 0)) :
    Tendsto (truncatedPeriod R α β) (𝓝[>] 0) atTop := by
  obtain ⟨M, hM, hge⟩ := truncatedPeriod_ge_log_of_double_root hαβ hRα hdα hpos hβ
  have hdiv : Tendsto (fun ε : ℝ ↦ (β - α) / ε) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hαβ) tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun ε : ℝ ↦ (2 / √M) * Real.log ((β - α) / ε)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hdiv)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
  have hmem1 : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hmem2 : Iio (β - α) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hαβ))
  filter_upwards [hmem1, hmem2] with ε hε1 hε2
  exact hge ε hε1 hε2

end TruncatedLogBound

/-! ### 2. Non-Integrability and Coalescing Turning-Point Divergence -/

section NonIntegrabilityAndCoalescence

/-- **Non-integrability at a double root**: if `α` is a double root of `R` (`R(α) = 0`, `R'(α) = 0`)
and `R(U) > 0` on `(α, β)`, then `U ↦ (√(R(U)))⁻¹` is not interval integrable on `α..β`. -/
theorem not_intervalIntegrable_inv_sqrt_of_double_root
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hdα : R.derivative.eval α = 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U) :
    ¬ IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume α β := by
  intro hint
  obtain ⟨Q, hQ⟩ := polynomial_factor_double_root hRα hdα
  obtain ⟨U₁, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, left_mem_Icc.mpr hαβ.le⟩ Q.continuous.continuousOn
  set M := max (Q.eval U₁) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C := ∫ U in α..β, (√(R.eval U))⁻¹
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < β - α ∧ C < (√M)⁻¹ * Real.log ((β - α) / ε) := by
    have hdiv : Tendsto (fun ε : ℝ ↦ (β - α) / ε) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hαβ) tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun ε : ℝ ↦ (√M)⁻¹ * Real.log ((β - α) / ε)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hdiv)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε < β - α ∧ C < (√M)⁻¹ * Real.log ((β - α) / ε) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hαβ)),
        hlog (Ioi_mem_atTop C)] with ε h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact hev.exists
  obtain ⟨ε, hε, hε_lt, hC_lt⟩ := hε_ex
  have hαεβ : α + ε ≤ β := by linarith
  have hint_ioc : IntegrableOn (fun U : ℝ ↦ (√(R.eval U))⁻¹) (Ioc α β) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mp hint
  have hsub_ioc : Ioc (α + ε) β ⊆ Ioc α β :=
    Ioc_subset_Ioc (by linarith) le_rfl
  have hint_sub : IntervalIntegrable (fun U : ℝ ↦ (√(R.eval U))⁻¹) volume (α + ε) β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαεβ).mpr (hint_ioc.mono_set hsub_ioc)
  have hle_full : ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ ≤ C := by
    rw [intervalIntegral.integral_of_le hαεβ,
      show C = ∫ U in Ioc α β, (√(R.eval U))⁻¹ from intervalIntegral.integral_of_le hαβ.le]
    exact setIntegral_mono_set hint_ioc
      (Eventually.of_forall fun U ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Eventually.of_forall fun _ h ↦ hsub_ioc h)
  have hmono : (√M)⁻¹ * Real.log ((β - α) / ε) ≤ ∫ U in (α + ε)..β, (√(R.eval U))⁻¹ := by
    refine log_le_integral_inv_sqrt_of_sq_bound hM hε hε_lt hint_sub
      (fun U hU ↦ hpos U ⟨by linarith [hU.1], hU.2⟩) fun U hU ↦ ?_
    have hQM : Q.eval U ≤ M := (hmax ⟨by linarith [hU.1], hU.2.le⟩).trans (le_max_left _ _)
    rw [hQ U, mul_comm]
    exact mul_le_mul_of_nonneg_right hQM (sq_nonneg _)
  linarith

/-- **Heteroclinic two-double-root non-integrability**: if `α < β` are both double roots of `R`
(`R(α) = R'(α) = R(β) = R'(β) = 0`) with `R(U) > 0` on `(α, β)`, then `U ↦ (√(R(U)))⁻¹` fails to
be interval integrable on both half-intervals `α..((α + β) / 2)` and `((α + β) / 2)..β`. -/
theorem not_intervalIntegrable_inv_sqrt_of_two_double_roots
    {R : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hRα : R.eval α = 0) (hdα : R.derivative.eval α = 0)
    (hRβ : R.eval β = 0) (hdβ : R.derivative.eval β = 0)
    (hpos : ∀ U ∈ Ioo α β, 0 < R.eval U) :
    ¬ IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume α ((α + β) / 2) ∧
      ¬ IntervalIntegrable (fun U ↦ (√(R.eval U))⁻¹) volume ((α + β) / 2) β := by
  set c := (α + β) / 2
  have hαc : α < c := by dsimp [c]; linarith
  have hcβ : c < β := by dsimp [c]; linarith
  refine ⟨not_intervalIntegrable_inv_sqrt_of_double_root hαc hRα hdα
    (fun U hU ↦ hpos U ⟨hU.1, hU.2.trans hcβ⟩), ?_⟩
  let Rrev : Polynomial ℝ := R.comp (C (α + β) - X)
  have hRrev_eval : ∀ U : ℝ, Rrev.eval U = R.eval (α + β - U) := fun U ↦ by
    simp [Rrev]
  have hRrev_α : Rrev.eval α = 0 := by
    rw [hRrev_eval, show α + β - α = β by ring, hRβ]
  have hRrev_deriv : Rrev.derivative.eval α = 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ R.eval (α + β - x))
        (R.derivative.eval (α + β - α) * (-1)) α :=
      (R.hasDerivAt (α + β - α)).comp α ((hasDerivAt_id α).const_sub (α + β))
    have h2 : HasDerivAt (fun x : ℝ ↦ Rrev.eval x) (-R.derivative.eval β) α := by
      have heq : (fun x : ℝ ↦ R.eval (α + β - x)) = fun x : ℝ ↦ Rrev.eval x :=
        funext fun x ↦ (hRrev_eval x).symm
      rw [heq, show α + β - α = β by ring, mul_neg_one] at h1
      exact h1
    rw [(Rrev.hasDerivAt α).unique h2, hdβ, neg_zero]
  have hRrev_pos : ∀ U ∈ Ioo α c, 0 < Rrev.eval U := fun U hU ↦ by
    rw [hRrev_eval]
    have hcU : U < (α + β) / 2 := hU.2
    exact hpos _ ⟨by linarith, by linarith [hU.1]⟩
  have hnot := not_intervalIntegrable_inv_sqrt_of_double_root hαc hRrev_α hRrev_deriv hRrev_pos
  intro hint
  apply hnot
  have hcomp := hint.comp_sub_left (α + β)
  rw [show α + β - β = α by ring, show α + β - c = c by dsimp [c]; ring] at hcomp
  simpa [Rrev] using hcomp.symm

/-- **Coalescing turning-point period divergence**: for any polynomial `Q` strictly positive on
`[α, β]` (`α < β`), consider the family `R_δ(U) = (U - (α - δ)) * (U - α) * (β - U) * Q(U)`.
For every `δ > 0`, `α` and `β` are simple turning points with `R_δ > 0` on `(α, β)`, and as
`δ → 0⁺` (coalescing the turning points `α - δ` and `α` into a double root),
`realOrbitPeriod (R_δ) α β → +∞`. -/
theorem tendsto_realOrbitPeriod_coalescing_roots
    {Q : Polynomial ℝ} {α β : ℝ} (hαβ : α < β)
    (hQpos : ∀ U ∈ Icc α β, 0 < Q.eval U) :
    let Rfam : ℝ → Polynomial ℝ :=
      fun δ ↦ (X - C (α - δ)) * (X - C α) * (C β - X) * Q
    (∀ δ > 0, (Rfam δ).eval α = 0 ∧ (Rfam δ).eval β = 0 ∧
      (Rfam δ).derivative.eval α ≠ 0 ∧ (Rfam δ).derivative.eval β ≠ 0 ∧
      ∀ U ∈ Ioo α β, 0 < (Rfam δ).eval U) ∧
    Tendsto (fun δ ↦ realOrbitPeriod (Rfam δ) α β) (𝓝[>] 0) atTop := by
  intro Rfam
  have hRfam_eval : ∀ δ U : ℝ,
      (Rfam δ).eval U = (U - (α - δ)) * (U - α) * (β - U) * Q.eval U := fun δ U ↦ by
    simp only [Rfam, eval_mul, eval_sub, eval_X, eval_C]
  have hsimple : ∀ δ > 0, (Rfam δ).eval α = 0 ∧ (Rfam δ).eval β = 0 ∧
      (Rfam δ).derivative.eval α ≠ 0 ∧ (Rfam δ).derivative.eval β ≠ 0 ∧
      ∀ U ∈ Ioo α β, 0 < (Rfam δ).eval U := by
    intro δ hδ
    have hQ_fac : ∀ U : ℝ,
        (Rfam δ).eval U = (U - α) * (β - U) * ((U - (α - δ)) * Q.eval U) := fun U ↦ by
      rw [hRfam_eval]
      ring
    refine ⟨by simp [hRfam_eval], by simp [hRfam_eval], ?_, ?_, fun U hU ↦ ?_⟩
    · have hd := deriv_factor_two_roots_left (Q := (X - C (α - δ)) * Q) (fun U ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C]; exact hQ_fac U)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
      rw [hd]
      exact mul_ne_zero (sub_ne_zero.mpr hαβ.ne')
        (mul_ne_zero (by linarith) (hQpos α (left_mem_Icc.mpr hαβ.le)).ne')
    · have hd := deriv_factor_two_roots_right (Q := (X - C (α - δ)) * Q) (fun U ↦ by
        simp only [eval_mul, eval_sub, eval_X, eval_C]; exact hQ_fac U)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hd
      rw [hd]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hαβ.ne'))
        (mul_ne_zero (by linarith) (hQpos β (right_mem_Icc.mpr hαβ.le)).ne')
    · rw [hRfam_eval]
      have h1 : 0 < U - (α - δ) := by linarith [hU.1]
      have h2 : 0 < U - α := sub_pos.mpr hU.1
      have h3 : 0 < β - U := sub_pos.mpr hU.2
      have h4 : 0 < Q.eval U := hQpos U ⟨hU.1.le, hU.2.le⟩
      positivity
  refine ⟨hsimple, ?_⟩
  obtain ⟨U₁, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, left_mem_Icc.mpr hαβ.le⟩ Q.continuous.continuousOn
  set M := max (Q.eval U₁) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K := 2 * (β - α) * M
  have hK : 0 < K := by positivity [sub_pos.mpr hαβ]
  have hdiv : Tendsto (fun δ : ℝ ↦ (β - α) / δ) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hαβ) tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun δ : ℝ ↦ (2 / √K) * Real.log ((β - α) / δ)) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hdiv)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hαβ))] with δ hδ hδ_lt
  rw [mem_Ioi] at hδ
  rw [mem_Iio] at hδ_lt
  obtain ⟨hRα, hRβ, hdα, hdβ, hpos⟩ := hsimple δ hδ
  have hint_full := intervalIntegrable_inv_sqrt_of_simple_roots hαβ hRα hRβ hdα hdβ hpos
  have hint_ioc : IntegrableOn (fun U : ℝ ↦ (√((Rfam δ).eval U))⁻¹) (Ioc α β) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ.le).mp hint_full
  have hαδβ : α + δ ≤ β := by linarith
  have hsub_ioc : Ioc (α + δ) β ⊆ Ioc α β := Ioc_subset_Ioc (by linarith) le_rfl
  have hint_sub : IntervalIntegrable (fun U : ℝ ↦ (√((Rfam δ).eval U))⁻¹) volume (α + δ) β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαδβ).mpr (hint_ioc.mono_set hsub_ioc)
  have hle_full : ∫ U in (α + δ)..β, (√((Rfam δ).eval U))⁻¹ ≤
      ∫ U in α..β, (√((Rfam δ).eval U))⁻¹ := by
    rw [intervalIntegral.integral_of_le hαδβ, intervalIntegral.integral_of_le hαβ.le]
    exact setIntegral_mono_set hint_ioc
      (Eventually.of_forall fun U ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Eventually.of_forall fun _ h ↦ hsub_ioc h)
  have hmono : (√K)⁻¹ * Real.log ((β - α) / δ) ≤
      ∫ U in (α + δ)..β, (√((Rfam δ).eval U))⁻¹ := by
    refine log_le_integral_inv_sqrt_of_sq_bound hK hδ hδ_lt hint_sub
      (fun U hU ↦ hpos U ⟨by linarith [hU.1], hU.2⟩) fun U hU ↦ ?_
    have hUα : 0 < U - α := by linarith [hU.1]
    have hβU : 0 < β - U := sub_pos.mpr hU.2
    have h1 : U - (α - δ) ≤ 2 * (U - α) := by linarith [hU.1]
    have h2 : β - U ≤ β - α := by linarith [hU.1]
    have h3 : Q.eval U ≤ M := (hmax ⟨by linarith [hU.1], hU.2.le⟩).trans (le_max_left _ _)
    rw [hRfam_eval]
    calc (U - (α - δ)) * (U - α) * (β - U) * Q.eval U
        ≤ (2 * (U - α)) * (U - α) * (β - α) * M := by
          gcongr
          exact (hQpos U ⟨by linarith [hU.1], hU.2.le⟩).le
      _ = K * (U - α) ^ 2 := by simp only [K]; ring
  rw [realOrbitPeriod_def]
  calc (2 / √K) * Real.log ((β - α) / δ) =
      2 * ((√K)⁻¹ * Real.log ((β - α) / δ)) := by ring
    _ ≤ 2 * ∫ U in (α + δ)..β, (√((Rfam δ).eval U))⁻¹ := by gcongr
    _ ≤ 2 * ∫ U in α..β, (√((Rfam δ).eval U))⁻¹ := by gcongr

end NonIntegrabilityAndCoalescence

end Papers.arxiv_2609_12006
