module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.CuspFlowEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Counterexamples for Marginal Score, Forcing, and Tilting-Rate Lipschitz Regularity

This module formalizes in Lean with standard Lean axioms genuine intended-domain counterexamples
on `closedUnitBall d` (`0 < d`) under `cuspTransferAssumptions d hd` showing that spatial `C²`
regularity of `(u_t, v_t)` alone (`TransferAssumptions d`) does not imply spatial or `L^∞`
temporal Lipschitz continuity of the marginal score `∇ log μ_t`, the continuity forcing term `ζ_t`,
or the canonical entropic optimal transport tilting rate `a_t`. The unnormalized discrete
covariance-update counterexample is formalized in `CovarianceCounterexample.lean`.

## Main declarations

- `Papers.«arxiv-2605.11944».not_score_spatially_lipschitz_cusp`,
  `Papers.«arxiv-2605.11944».not_score_time_lipschitz_cusp`,
  `Papers.«arxiv-2605.11944».not_forcing_spatially_lipschitz_cusp`,
  `Papers.«arxiv-2605.11944».not_forcing_time_lipschitz_cusp`,
  `Papers.«arxiv-2605.11944».not_forcing_regularity_cusp`,
  `Papers.«arxiv-2605.11944».not_tiltingRate_time_lipschitz_cusp`,
  `Papers.«arxiv-2605.11944».not_tiltingRate_spatially_lipschitz_cusp`.

## Source correspondence

- `main.tex`: Appendix B (`\label{ass:compact_X}`--
  `\label{ass:initial_regularity}`), Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`), and Appendix F.2 (`\label{lem:forcing_regularity}`,
  `\label{prop:ab_stability}`, `\label{cor:F_regularity}`).

## Formalization notes

- `main.tex`, Appendix C (`\label{lem:density_bounds}`,
  `\label{lem:score_time_lip}`) and Appendix F.2 (`\label{lem:forcing_regularity}`,
  `\label{prop:ab_stability}`, `\label{cor:F_regularity}`): spatial and temporal Lipschitzness of
  `∇ log μ_t`, `ζ_t`, and `(a_t, b_t)` require `HasLipschitzDivGrad` beyond `C²` spatial
  regularity of `(u_t, v_t)` (see `Papers/arxiv-2605.11944/README.md`).
-/

public section
noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_11944

private abbrev eVec0 {d : ℕ} (hd : 0 < d) : Euclid d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

private lemma norm_eVec0 {d : ℕ} (hd : 0 < d) : ‖eVec0 hd‖ = 1 := by
  simp [eVec0, EuclideanSpace.single, PiLp.norm_single]

private lemma integral_switchPhi2_le {a b : ℝ} (hab : a ≤ b) :
    ∫ r in a..b, switchPhi2 r ≤ b - a := by
  have hle := intervalIntegral.integral_mono_on hab
    (contDiff_switchPhi2.continuous.intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume)) fun r _ ↦ switchPhi2_le_one r
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
  exact hle

/-- Failure of spatial Lipschitz continuity for `∇ log μ_t` at `t = 1 / 2` under
`cuspTransferAssumptions d hd`. -/
theorem not_score_spatially_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ (cuspTransferAssumptions d hd).Ω.carrier,
      ∀ y ∈ (cuspTransferAssumptions d hd).Ω.carrier,
        ‖gradient (logμDensity (cuspTransferAssumptions d hd) t) x -
          gradient (logμDensity (cuspTransferAssumptions d hd) t) y‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL0, hlip⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (23 / 48 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  set s : ℝ := min (1 / 64 : ℝ) (1 / (600 * (L + 1) ^ 2))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le : s ≤ 1 / 64 := min_le_left _ _
  have hs_ub : s ≤ 1 / (600 * (L + 1) ^ 2) := min_le_right _ _
  have hgs : logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + s) • eVec0 hd) ≤
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        (1 / 12 : ℝ) * s * Real.sqrt ((1 / 2 : ℝ) * s) := by
    have h := logμDensity_cusp_axis_le_of_pos hd hhalf' ⟨by linarith, hs_le⟩
      (by rw [intervalIntegral.integral_same, add_zero]; exact hs_pos)
    simpa only [intervalIntegral.integral_same, add_zero] using h
  have hg0 : logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + 0) • eVec0 hd) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) :=
    logμDensity_cusp_axis_eq_const_of_nonpos hd hhalf' ⟨by norm_num, by norm_num⟩
      (by rw [intervalIntegral.integral_same, add_zero])
  obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_slope
    (fun r ↦ logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + r) • eVec0 hd))
    (cuspAxisDeriv d hd (1 / 2)) hs_pos
    (fun r _ ↦ (hasDerivAt_logμDensity_cusp_axis hd hhalf r).continuousAt.continuousWithinAt)
    (fun r _ ↦ hasDerivAt_logμDensity_cusp_axis hd hhalf r)
  have hslope_le : cuspAxisDeriv d hd (1 / 2) ξ ≤ -(1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) := by
    rw [hξ_deriv, sub_zero, div_le_iff₀ hs_pos]
    linarith
  have hd0 : cuspAxisDeriv d hd (1 / 2) 0 = 0 :=
    cuspAxisDeriv_half_eq_zero hd ⟨by norm_num, le_rfl⟩
  have hsq : (L * s) ^ 2 < ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s)) ^ 2 := by
    have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
    have h1 : (L * s) ^ 2 ≤ (1 / 600 : ℝ) * s := by
      calc (L * s) ^ 2 = L ^ 2 * s * s := by ring
        _ ≤ (L + 1) ^ 2 * (1 / (600 * (L + 1) ^ 2)) * s := by gcongr
        _ = (1 / 600 : ℝ) * s := by field_simp
    have h2 : ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s)) ^ 2 = (1 / 288 : ℝ) * s := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [show (1 / 600 : ℝ) * s < (1 / 288 : ℝ) * s by linarith]
  have hLs_lt : L * s < (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) :=
    (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  set xξ := (cuspShift + ξ) • eVec0 hd
  set x₀ := (cuspShift + 0) • eVec0 hd
  have hxξ_mem := cusp_axis_mem_carrier hd (s := ξ) ⟨by linarith [hξ.1], hξ.2.le.trans hs_le⟩
  have hx₀_mem := cusp_axis_mem_carrier hd (s := 0) ⟨by norm_num, by norm_num⟩
  have hnorm_diff : ‖xξ - x₀‖ = ξ := by
    have hsub : xξ - x₀ = ξ • eVec0 hd := by dsimp only [xξ, x₀]; rw [← sub_smul]; ring_nf
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1, norm_eVec0 hd, mul_one]
  have hcs : |cuspAxisDeriv d hd (1 / 2) ξ| ≤
      ‖gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) xξ -
        gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) x₀‖ := by
    have hin : ⟪gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) xξ -
        gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) x₀, eVec0 hd⟫_ℝ =
        cuspAxisDeriv d hd (1 / 2) ξ := by
      dsimp only [xξ, x₀, eVec0]
      rw [inner_sub_left, ← cuspAxisDeriv_def, ← cuspAxisDeriv_def, hd0, sub_zero]
    rw [← hin]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eVec0 hd, mul_one])
  have habs_lb : (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) ≤ |cuspAxisDeriv d hd (1 / 2) ξ| := by
    rw [abs_of_nonpos
      (by linarith [show 0 ≤ (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) by positivity])]
    linarith
  have hbound := hlip (1 / 2) hhalf xξ hxξ_mem x₀ hx₀_mem
  rw [hnorm_diff] at hbound
  nlinarith [hξ.2]

/-- Failure of `L^∞` temporal Lipschitz continuity for `∇ log μ_t` across `t = 1 / 2` under
`cuspTransferAssumptions d hd`. -/
theorem not_score_time_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supNormOn (cuspTransferAssumptions d hd).Ω.carrier
        (fun x ↦ gradient (logμDensity (cuspTransferAssumptions d hd) r) x -
          gradient (logμDensity (cuspTransferAssumptions d hd) t) x) ≤ L * |r - t| := by
  rintro ⟨L, hL0, hlip⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set c₀ := Real.smoothTransition (1 / 2)
  have hc₀_pos : 0 < c₀ := Real.smoothTransition.pos_of_pos (by norm_num)
  have hc₀_le : c₀ ≤ 1 := Real.smoothTransition.le_one _
  set δ : ℝ := min (1 / 64 : ℝ) (c₀ ^ 3 / (600 * (L + 1) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 64 := min_le_left _ _
  have hδ_ub : δ ≤ c₀ ^ 3 / (600 * (L + 1) ^ 2) := min_le_right _ _
  set r : ℝ := 1 / 2 - δ
  have hr_sub : r ∈ Icc (23 / 48 : ℝ) (1 / 2) :=
    ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hr_01 : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr_sub.1], by linarith [hr_sub.2]⟩
  set Δ : ℝ := ∫ τ in r..(1 / 2), switchPhi2 τ
  have hΔ_lb : c₀ * δ ≤ Δ := by
    have hle := intervalIntegral.integral_mono_on (a := r) (b := 1 / 2)
      (by dsimp only [r]; linarith) (intervalIntegrable_const (μ := volume))
      (contDiff_switchPhi2.continuous.intervalIntegrable r (1 / 2))
      fun τ hτ ↦ switchPhi2_ge_half_val (by linarith [hτ.1, hr_sub.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (by dsimp only [r]; ring : c₀ * δ = (1 / 2 - r) * c₀).trans_le hle
  have hΔ_ub : Δ ≤ δ := (integral_switchPhi2_le (by linarith [hr_sub.2])).trans_eq
    (by dsimp only [r]; ring)
  have hΔ_pos : 0 < Δ := (mul_pos hc₀_pos hδ_pos).trans_le hΔ_lb
  have hgr_neg : logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + (-Δ)) • eVec0 hd) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) :=
    logμDensity_cusp_axis_eq_const_of_nonpos hd hr_sub ⟨by linarith, by linarith⟩
      (by dsimp only [Δ]; linarith)
  have hgr_zero : logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + 0) • eVec0 hd) ≤
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        (1 / 12 : ℝ) * Δ * Real.sqrt ((1 / 2 : ℝ) * Δ) := by
    have h := logμDensity_cusp_axis_le_of_pos hd hr_sub (s := 0) ⟨by norm_num, by norm_num⟩
      (by rw [zero_add]; exact hΔ_pos)
    simpa only [zero_add] using h
  obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + s) • eVec0 hd))
    (cuspAxisDeriv d hd r) (a := -Δ) (b := 0) (by linarith)
    (fun s _ ↦ (hasDerivAt_logμDensity_cusp_axis hd hr_01 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_logμDensity_cusp_axis hd hr_01 s)
  have hslope_le : cuspAxisDeriv d hd r ξ ≤ -(1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * Δ) := by
    rw [hξ_deriv, sub_neg_eq_add, zero_add, div_le_iff₀ hΔ_pos]
    linarith
  have hd_half : cuspAxisDeriv d hd (1 / 2) ξ = 0 :=
    cuspAxisDeriv_half_eq_zero hd ⟨by linarith [hξ.1], hξ.2.le⟩
  have hsq : (L * δ) ^ 2 < ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ))) ^ 2 := by
    have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
    have h1 : (L * δ) ^ 2 ≤ (c₀ ^ 3 / 600) * δ := by
      calc (L * δ) ^ 2 = L ^ 2 * δ * δ := by ring
        _ ≤ (L + 1) ^ 2 * (c₀ ^ 3 / (600 * (L + 1) ^ 2)) * δ := by gcongr
        _ = (c₀ ^ 3 / 600) * δ := by field_simp
    have h2 : ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ))) ^ 2 = (c₀ * δ) / 288 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hc3 : c₀ ^ 3 ≤ c₀ := by nlinarith [sq_nonneg c₀]
    have h3 : (c₀ ^ 3 / 600) * δ ≤ (c₀ * δ) / 600 := by
      calc (c₀ ^ 3 / 600) * δ = (c₀ ^ 3 * δ) / 600 := by ring
        _ ≤ (c₀ * δ) / 600 := by gcongr
    linarith [show (c₀ * δ) / 600 < (c₀ * δ) / 288 by
      have : 0 < c₀ * δ := mul_pos hc₀_pos hδ_pos; linarith]
  have hLδ_lt : L * δ < (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ)) :=
    (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ)) ≤ Real.sqrt ((1 / 2 : ℝ) * Δ) :=
    Real.sqrt_le_sqrt (by linarith)
  set xξ := (cuspShift + ξ) • eVec0 hd
  have hxξ_mem := cusp_axis_mem_carrier hd (s := ξ) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hcont : ContinuousOn (fun x ↦
      gradient (logμDensity (cuspTransferAssumptions d hd) r) x -
        gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) x)
      (cuspTransferAssumptions d hd).Ω.carrier :=
    (((InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
      ((contDiff_one_logμDensity (cuspTransferAssumptions d hd) hr_01).continuous_fderiv
        one_ne_zero)).sub
      ((InnerProductSpace.toDual ℝ (Euclid d)).symm.continuous.comp
        ((contDiff_one_logμDensity (cuspTransferAssumptions d hd) hhalf).continuous_fderiv
          one_ne_zero))).continuousOn
  have hsup := (norm_le_supNormOn_of_continuousOn
    (cuspTransferAssumptions d hd).Ω.isCompact hcont hxξ_mem).trans (hlip r hr_01 (1 / 2) hhalf)
  have hcs : |cuspAxisDeriv d hd r ξ| ≤
      ‖gradient (logμDensity (cuspTransferAssumptions d hd) r) xξ -
        gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) xξ‖ := by
    have hin : ⟪gradient (logμDensity (cuspTransferAssumptions d hd) r) xξ -
        gradient (logμDensity (cuspTransferAssumptions d hd) (1 / 2)) xξ, eVec0 hd⟫_ℝ =
        cuspAxisDeriv d hd r ξ := by
      dsimp only [xξ, eVec0]
      rw [inner_sub_left, ← cuspAxisDeriv_def, ← cuspAxisDeriv_def, hd_half, sub_zero]
    rw [← hin]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eVec0 hd, mul_one])
  have habs_lb : (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * Δ) ≤ |cuspAxisDeriv d hd r ξ| := by
    rw [abs_of_nonpos
      (by linarith [show 0 ≤ (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * Δ) by positivity])]
    linarith
  have hr_dist : |r - 1 / 2| = δ := by dsimp only [r]; rw [abs_of_nonpos (by linarith)]; ring
  rw [hr_dist] at hsup
  nlinarith

/-- Failure of spatial Lipschitz continuity for the continuity-equation forcing `ζ_t` at
`t = 1 / 2` under `cuspTransferAssumptions d hd`. -/
theorem not_forcing_spatially_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ (cuspTransferAssumptions d hd).Ω.carrier,
      ∀ y ∈ (cuspTransferAssumptions d hd).Ω.carrier,
        |forcingZeta (cuspTransferAssumptions d hd) t x -
          forcingZeta (cuspTransferAssumptions d hd) t y| ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL0, hlip⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (23 / 48 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  set s : ℝ := min (1 / 64 : ℝ) (1 / (600 * (L + 1) ^ 2))
  have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
  have hs_le : s ≤ 1 / 64 := min_le_left _ _
  have hs_ub : s ≤ 1 / (600 * (L + 1) ^ 2) := min_le_right _ _
  have hg0 : logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + 0) • eVec0 hd) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) :=
    logμDensity_cusp_axis_eq_const_of_nonpos hd hhalf' ⟨by norm_num, by norm_num⟩
      (by rw [intervalIntegral.integral_same, add_zero])
  have hgs : logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + s) • eVec0 hd) ≤
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        (1 / 12 : ℝ) * s * Real.sqrt ((1 / 2 : ℝ) * s) := by
    have h := logμDensity_cusp_axis_le_of_pos hd hhalf' ⟨by linarith, hs_le⟩
      (by rw [intervalIntegral.integral_same, add_zero]; exact hs_pos)
    simpa only [intervalIntegral.integral_same, add_zero] using h
  obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_slope
    (fun r ↦ logμDensity (cuspTransferAssumptions d hd) (1 / 2) ((cuspShift + r) • eVec0 hd))
    (cuspAxisDeriv d hd (1 / 2)) hs_pos
    (fun r _ ↦ (hasDerivAt_logμDensity_cusp_axis hd hhalf r).continuousAt.continuousWithinAt)
    (fun r _ ↦ hasDerivAt_logμDensity_cusp_axis hd hhalf r)
  have hslope_le : cuspAxisDeriv d hd (1 / 2) ξ ≤ -(1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) := by
    rw [hξ_deriv, sub_zero, div_le_iff₀ hs_pos]
    linarith
  have hd0 : cuspAxisDeriv d hd (1 / 2) 0 = 0 :=
    cuspAxisDeriv_half_eq_zero hd ⟨by norm_num, le_rfl⟩
  have hsq : (L * s) ^ 2 < ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s)) ^ 2 := by
    have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
    have h1 : (L * s) ^ 2 ≤ (1 / 600 : ℝ) * s := by
      calc (L * s) ^ 2 = L ^ 2 * s * s := by ring
        _ ≤ (L + 1) ^ 2 * (1 / (600 * (L + 1) ^ 2)) * s := by gcongr
        _ = (1 / 600 : ℝ) * s := by field_simp
    have h2 : ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s)) ^ 2 = (1 / 288 : ℝ) * s := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith [show (1 / 600 : ℝ) * s < (1 / 288 : ℝ) * s by linarith]
  have hLs_lt : L * s < (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) :=
    (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  set xξ := (cuspShift + ξ) • eVec0 hd
  set x₀ := (cuspShift + 0) • eVec0 hd
  have hxξ_mem := cusp_axis_mem_carrier hd (s := ξ) ⟨by linarith [hξ.1], hξ.2.le.trans hs_le⟩
  have hx₀_mem := cusp_axis_mem_carrier hd (s := 0) ⟨by norm_num, by norm_num⟩
  have hnorm_diff : ‖xξ - x₀‖ = ξ := by
    have hsub : xξ - x₀ = ξ • eVec0 hd := by dsimp only [xξ, x₀]; rw [← sub_smul]; ring_nf
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1, norm_eVec0 hd, mul_one]
  have hζ_ξ : forcingZeta (cuspTransferAssumptions d hd) (1 / 2) xξ =
      -cuspAxisDeriv d hd (1 / 2) ξ := by
    rw [forcingZeta_cusp_axis_eq hd hhalf' ⟨by linarith [hξ.1], hξ.2.le.trans hs_le⟩,
      switchPhi2_eq_one le_rfl]; ring
  have hζ_0 : forcingZeta (cuspTransferAssumptions d hd) (1 / 2) x₀ = 0 := by
    rw [forcingZeta_cusp_axis_eq hd hhalf' ⟨by norm_num, by norm_num⟩, hd0, mul_zero]
  have hbound := hlip (1 / 2) hhalf xξ hxξ_mem x₀ hx₀_mem
  rw [hζ_ξ, hζ_0, sub_zero, abs_neg, hnorm_diff,
    abs_of_nonpos
      (by linarith [show 0 ≤ (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * s) by positivity])] at hbound
  nlinarith [hξ.2]

/-- Failure of `L^∞` temporal Lipschitz continuity for the continuity-equation forcing `ζ_t` across
`t = 1 / 2` under `cuspTransferAssumptions d hd`. -/
theorem not_forcing_time_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supNormOn (cuspTransferAssumptions d hd).Ω.carrier
        (fun x ↦ forcingZeta (cuspTransferAssumptions d hd) r x -
          forcingZeta (cuspTransferAssumptions d hd) t x) ≤ L * |r - t| := by
  rintro ⟨L, hL0, hlip⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf' : (1 / 2 : ℝ) ∈ Icc (23 / 48 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  set c₀ := Real.smoothTransition (1 / 2)
  have hc₀_pos : 0 < c₀ := Real.smoothTransition.pos_of_pos (by norm_num)
  have hc₀_le : c₀ ≤ 1 := Real.smoothTransition.le_one _
  set δ : ℝ := min (1 / 64 : ℝ) (c₀ ^ 3 / (600 * (L + 1) ^ 2))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 64 := min_le_left _ _
  have hδ_ub : δ ≤ c₀ ^ 3 / (600 * (L + 1) ^ 2) := min_le_right _ _
  set r : ℝ := 1 / 2 - δ
  have hr_sub : r ∈ Icc (23 / 48 : ℝ) (1 / 2) :=
    ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  have hr_01 : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr_sub.1], by linarith [hr_sub.2]⟩
  set Δ : ℝ := ∫ τ in r..(1 / 2), switchPhi2 τ
  have hΔ_lb : c₀ * δ ≤ Δ := by
    have hle := intervalIntegral.integral_mono_on (a := r) (b := 1 / 2)
      (by dsimp only [r]; linarith) (intervalIntegrable_const (μ := volume))
      (contDiff_switchPhi2.continuous.intervalIntegrable r (1 / 2))
      fun τ hτ ↦ switchPhi2_ge_half_val (by linarith [hτ.1, hr_sub.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact (by dsimp only [r]; ring : c₀ * δ = (1 / 2 - r) * c₀).trans_le hle
  have hΔ_ub : Δ ≤ δ := (integral_switchPhi2_le (by linarith [hr_sub.2])).trans_eq
    (by dsimp only [r]; ring)
  have hΔ_pos : 0 < Δ := (mul_pos hc₀_pos hδ_pos).trans_le hΔ_lb
  have hgr_neg : logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + (-Δ)) • eVec0 hd) =
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) :=
    logμDensity_cusp_axis_eq_const_of_nonpos hd hr_sub ⟨by linarith, by linarith⟩
      (by dsimp only [Δ]; linarith)
  have hgr_zero : logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + 0) • eVec0 hd) ≤
      Real.log (((closedUnitBall d).vol.real Set.univ)⁻¹) -
        (1 / 12 : ℝ) * Δ * Real.sqrt ((1 / 2 : ℝ) * Δ) := by
    have h := logμDensity_cusp_axis_le_of_pos hd hr_sub (s := 0) ⟨by norm_num, by norm_num⟩
      (by rw [zero_add]; exact hΔ_pos)
    simpa only [zero_add] using h
  obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ logμDensity (cuspTransferAssumptions d hd) r ((cuspShift + s) • eVec0 hd))
    (cuspAxisDeriv d hd r) (a := -Δ) (b := 0) (by linarith)
    (fun s _ ↦ (hasDerivAt_logμDensity_cusp_axis hd hr_01 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_logμDensity_cusp_axis hd hr_01 s)
  have hslope_le : cuspAxisDeriv d hd r ξ ≤ -(1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * Δ) := by
    rw [hξ_deriv, sub_neg_eq_add, zero_add, div_le_iff₀ hΔ_pos]
    linarith
  have hd_half : cuspAxisDeriv d hd (1 / 2) ξ = 0 :=
    cuspAxisDeriv_half_eq_zero hd ⟨by linarith [hξ.1], hξ.2.le⟩
  have hsq : (L * δ) ^ 2 < (c₀ * ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ)))) ^ 2 := by
    have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
    have h1 : (L * δ) ^ 2 ≤ (c₀ ^ 3 / 600) * δ := by
      calc (L * δ) ^ 2 = L ^ 2 * δ * δ := by ring
        _ ≤ (L + 1) ^ 2 * (c₀ ^ 3 / (600 * (L + 1) ^ 2)) * δ := by gcongr
        _ = (c₀ ^ 3 / 600) * δ := by field_simp
    have h2 : (c₀ * ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ)))) ^ 2 =
        (c₀ ^ 3 / 288) * δ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hlt : (c₀ ^ 3 / 600) * δ < (c₀ ^ 3 / 288) * δ := by
      have hpos : 0 < c₀ ^ 3 * δ := by positivity
      calc (c₀ ^ 3 / 600) * δ = (c₀ ^ 3 * δ) / 600 := by ring
        _ < (c₀ ^ 3 * δ) / 288 := by linarith
        _ = (c₀ ^ 3 / 288) * δ := by ring
    linarith
  have hLδ_lt : L * δ < c₀ * ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ))) :=
    (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ)) ≤ Real.sqrt ((1 / 2 : ℝ) * Δ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hφ2_r : c₀ ≤ switchPhi2 r := switchPhi2_ge_half_val (by linarith [hr_sub.1])
  set xξ := (cuspShift + ξ) • eVec0 hd
  have hxξ_mem := cusp_axis_mem_carrier hd (s := ξ) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hcont : ContinuousOn (fun x ↦
      forcingZeta (cuspTransferAssumptions d hd) r x -
        forcingZeta (cuspTransferAssumptions d hd) (1 / 2) x)
      (cuspTransferAssumptions d hd).Ω.carrier :=
    ((continuous_forcingZeta_cusp hd hr_01).sub
      (continuous_forcingZeta_cusp hd hhalf)).continuousOn
  have hsup := (norm_le_supNormOn_of_continuousOn
    (cuspTransferAssumptions d hd).Ω.isCompact hcont hxξ_mem).trans (hlip r hr_01 (1 / 2) hhalf)
  have hζ_r : forcingZeta (cuspTransferAssumptions d hd) r xξ =
      -switchPhi2 r * cuspAxisDeriv d hd r ξ :=
    forcingZeta_cusp_axis_eq hd hr_sub ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hζ_half : forcingZeta (cuspTransferAssumptions d hd) (1 / 2) xξ = 0 := by
    rw [forcingZeta_cusp_axis_eq hd hhalf' ⟨by linarith [hξ.1], by linarith [hξ.2]⟩,
      hd_half, mul_zero]
  rw [hζ_r, hζ_half, sub_zero, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (switchPhi2_nonneg r),
    abs_of_nonpos (by linarith [show 0 ≤ (1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * Δ) by positivity])]
    at hsup
  have hr_dist : |r - 1 / 2| = δ := by dsimp only [r]; rw [abs_of_nonpos (by linarith)]; ring
  rw [hr_dist] at hsup
  have hprod : c₀ * ((1 / 12 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * (c₀ * δ))) ≤
      switchPhi2 r * (-cuspAxisDeriv d hd r ξ) :=
    mul_le_mul hφ2_r
      (by linarith [mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 1 / 12)])
      (by positivity) (switchPhi2_nonneg r)
  linarith

/-- Direct refutation of the combined spatial-and-temporal forcing regularity conclusion for
`cuspTransferAssumptions d hd` without `HasLipschitzDivGrad`. -/
theorem not_forcing_regularity_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ C_force L_force : ℝ, 0 ≤ C_force ∧ 0 ≤ L_force ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        supNormOn (cuspTransferAssumptions d hd).Ω.carrier
            (forcingZeta (cuspTransferAssumptions d hd) t) +
          supNormOn (cuspTransferAssumptions d hd).Ω.carrier
            (forcingEta (cuspTransferAssumptions d hd) t) +
          lipConstOn (cuspTransferAssumptions d hd).Ω.carrier
            (forcingZeta (cuspTransferAssumptions d hd) t) +
          lipConstOn (cuspTransferAssumptions d hd).Ω.carrier
            (forcingEta (cuspTransferAssumptions d hd) t) ≤ C_force) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        supNormOn (cuspTransferAssumptions d hd).Ω.carrier
            (fun x ↦ forcingZeta (cuspTransferAssumptions d hd) r x -
              forcingZeta (cuspTransferAssumptions d hd) t x) +
          supNormOn (cuspTransferAssumptions d hd).Ω.carrier
            (fun y ↦ forcingEta (cuspTransferAssumptions d hd) r y -
              forcingEta (cuspTransferAssumptions d hd) t y) ≤ L_force * |r - t| := by
  rintro ⟨_, L_force, _, hL0, _, htime⟩
  refine not_forcing_time_lipschitz_cusp hd ⟨L_force, hL0, fun r hr t ht ↦ ?_⟩
  linarith [htime r hr t ht,
    supNormOn_nonneg (cuspTransferAssumptions d hd).Ω.carrier
      (fun y ↦ forcingEta (cuspTransferAssumptions d hd) r y -
        forcingEta (cuspTransferAssumptions d hd) t y)]

/-- Failure of `L^∞` temporal Lipschitz continuity for the canonical variational tilting rate `a_t`
across `t = 1 / 2` under `cuspTransferAssumptions d hd`. -/
theorem not_tiltingRate_time_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      supNormOn (closedUnitBall d).carrier
        (fun x ↦ canonicalRateA (cuspPositiveCoupling hd r hr)
            (forcingZeta (cuspTransferAssumptions d hd) r)
            (forcingEta (cuspTransferAssumptions d hd) r) x -
          canonicalRateA (cuspPositiveCoupling hd t ht)
            (forcingZeta (cuspTransferAssumptions d hd) t)
            (forcingEta (cuspTransferAssumptions d hd) t) x) ≤ L * |r - t| := by
  rintro ⟨L, hL0, hlip⟩
  refine not_forcing_time_lipschitz_cusp hd ⟨L, hL0, fun r hr t ht ↦ ?_⟩
  rw [cuspTransferAssumptions_Omega d hd]
  have hle := hlip r hr t ht
  refine (supNormOn_le_of_forall_le (supNormOn_nonneg _ _) fun x hx ↦ ?_).trans hle
  rw [← canonicalRateA_cusp_eq_forcingZeta hd hr hx, ← canonicalRateA_cusp_eq_forcingZeta hd ht hx]
  exact norm_le_supNormOn_of_continuousOn (closedUnitBall d).isCompact
    ((continuous_canonicalRateA (cuspPositiveCoupling hd r hr)
        (η := forcingEta (cuspTransferAssumptions d hd) r)
        (continuous_forcingZeta_cusp hd hr).continuousOn).continuousOn.sub
      (continuous_canonicalRateA (cuspPositiveCoupling hd t ht)
        (η := forcingEta (cuspTransferAssumptions d hd) t)
        (continuous_forcingZeta_cusp hd ht).continuousOn).continuousOn) hx

/-- Failure of spatial Lipschitz continuity for the canonical variational tilting rate `a_t` at
`t = 1 / 2` under `cuspTransferAssumptions d hd`. -/
theorem not_tiltingRate_spatially_lipschitz_cusp {d : ℕ} (hd : 0 < d) :
    ¬ ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      ∀ x ∈ (closedUnitBall d).carrier, ∀ y ∈ (closedUnitBall d).carrier,
        |canonicalRateA (cuspPositiveCoupling hd t ht)
            (forcingZeta (cuspTransferAssumptions d hd) t)
            (forcingEta (cuspTransferAssumptions d hd) t) x -
          canonicalRateA (cuspPositiveCoupling hd t ht)
            (forcingZeta (cuspTransferAssumptions d hd) t)
            (forcingEta (cuspTransferAssumptions d hd) t) y| ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL0, hlip⟩
  refine not_forcing_spatially_lipschitz_cusp hd ⟨L, hL0, fun t ht x hx y hy ↦ ?_⟩
  rw [cuspTransferAssumptions_Omega d hd] at hx hy
  rw [← canonicalRateA_cusp_eq_forcingZeta hd ht hx, ← canonicalRateA_cusp_eq_forcingZeta hd ht hy]
  exact hlip t ht x hx y hy

end Papers.arxiv_2605_11944
