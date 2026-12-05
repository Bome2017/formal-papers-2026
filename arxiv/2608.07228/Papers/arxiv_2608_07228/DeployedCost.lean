module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Deployed Cost Under High-Gain Feedback

This module formalizes Section 5 (`\label{sec:cost}`), Theorem 3 (`\label{thm:cost}`), Corollary 2
(`\label{cor:cost-at-fp}`), and Appendix B (`\label{app:cost}`, Steps 1–4 and Appendix B.1) of
Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean axioms.

At deployment (`s_e = 0`), a zero-order-hold static output-feedback policy with gain `k = κ / h`
(`κ ∈ (0, 2)`) acting on `dv / dt = ζ_t + u` reduces on the sampling grid to the exact linear
recursion `v_{n+1} = (1 - κ) v_n + h \bar{ζ}_n`. For any stationary, mean-square-continuous
disturbance with autocovariance `C : ℝ → ℝ`, the unique stationary `L²` filter solution
`v_n = h ∑_{j ≥ 0} (1 - κ)^j \bar{ζ}_{n - 1 - j}` in `Lp ℝ 2 P` has second moment
`m₂(h) = ‖v_n‖² = h^2 ∑_{m ∈ ℤ} w_m(κ) \bar{R}_h(m)` with `w_m = (1 - κ)^{|m|} / (1 - (1 - κ)^2)`.

Continuous-time disturbance processes, the intra-interval state trajectory, and the unconditional
Ornstein–Uhlenbeck witness live in `Papers.«arxiv-2608.07228».ContinuousDeployedCost`.

## Main declarations

* `continuous_of_msContinuous_bound`, `intervalAvgAutocov`, `intervalAvgAutocov_neg`,
  `abs_intervalAvgAutocov_le`, `tendsto_intervalAvgAutocov_zero`,
  `abs_intervalAvgAutocov_sub_zero_le_of_lipschitz`.
* `latticeWeight`, `summable_latticeWeight`, `summable_abs_latticeWeight`, `tsum_latticeWeight`,
  `latticeCovSum`, `deployedSecondMoment`, `tendsto_latticeCovSum_of_tendsto`,
  `tendsto_latticeCovSum`, `tendsto_deployedSecondMoment_div_sq`.
* `deployedControlPower`, `deployedDiscreteStateCost`, `deployedCost`, `deployedTrackingResidual`,
  `tendsto_deployedControlPower_of_tendsto`, `tendsto_deployedControlPower`,
  `tendsto_deployedSecondMoment_of_tendsto`, `tendsto_deployedDiscreteStateCost`,
  `tendsto_deployedCost`, `tendsto_deployedTrackingResidual`,
  `tendsto_deployedCost_at_fixedPoint`, `exists_abs_deployedCost_at_fixedPoint_sub_le_mul`.
* `deployedFilterState`, `summable_deployedFilterTerm`, `deployedFilterState_recurrence`,
  `deployedFilterState_norm_sq_eq`, `deployedFilterState_trackingResidual_sq_eq`.
* `isMSContinuousAutocov_expAutocov`, `expIntervalVarZero`, `expPhiFactor`, `expIntervalCovPos`,
  `expIntervalCov`, `intervalAvgAutocov_expAutocov_eq`, `expClosedSecondMoment`, `expClosedCost`,
  `tsum_expIntervalCov_eq_expClosedSecondMoment`, `latticeCovSum_expAutocov_eq`,
  `deployedSecondMoment_expAutocov_eq`, `deployedCost_expAutocov_eq`,
  `tendsto_expClosedCost_firstOrder_correction`, `expClosedCost_firstOrder_coeff_eq_paper_iff`.

## Source correspondence

* `\label{sec:cost}`, `\label{thm:cost}`, `\label{app:cost}` (Steps 1–4):
  `intervalAvgAutocov`, `abs_intervalAvgAutocov_le`, `tendsto_intervalAvgAutocov_zero`,
  `latticeWeight`, `tsum_latticeWeight`, `deployedFilterState`, `deployedFilterState_recurrence`,
  `deployedFilterState_norm_sq_eq`, `deployedFilterState_trackingResidual_sq_eq`,
  `tendsto_latticeCovSum`, `tendsto_deployedControlPower`, `tendsto_deployedDiscreteStateCost`,
  `tendsto_deployedCost`, `tendsto_deployedTrackingResidual`.
* `\label{cor:cost-at-fp}`: `tendsto_deployedCost_at_fixedPoint`,
  `abs_intervalAvgAutocov_sub_zero_le_of_lipschitz`,
  `exists_abs_deployedCost_at_fixedPoint_sub_le_mul`.
* `\eqref{eq:m2closed}`, `\eqref{eq:Jcorrection}` (Appendix B.1):
  `intervalAvgAutocov_expAutocov_eq`, `expClosedSecondMoment`, `expClosedCost`,
  `tsum_expIntervalCov_eq_expClosedSecondMoment`, `latticeCovSum_expAutocov_eq`,
  `deployedSecondMoment_expAutocov_eq`, `deployedCost_expAutocov_eq`,
  `tendsto_expClosedCost_firstOrder_correction`, `expClosedCost_firstOrder_coeff_eq_paper_iff`.

## Formalization Notes

See `## Formalization Notes` in `Papers/arxiv-2608.07228/README.md` for the first-order
coefficient in `\eqref{eq:Jcorrection}` (`tendsto_expClosedCost_firstOrder_correction`,
`expClosedCost_firstOrder_coeff_eq_paper_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

private lemma abs_one_sub_loopGain_lt_one_iff {κ : ℝ} : |1 - κ| < 1 ↔ κ ∈ Set.Ioo 0 2 := by
  rw [abs_lt, Set.mem_Ioo]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-! ### 1. Stationary Mean-Square-Continuous Disturbance Autocovariance -/

/-- For any function `C : ℝ → ℝ` satisfying `(C τ - C τ')^2 ≤ 2 C 0 (C 0 - C (τ - τ'))` with
`0 ≤ C 0`, continuity at `0` implies continuity everywhere on `ℝ`. -/
theorem continuous_of_msContinuous_bound {C : ℝ → ℝ} (h0 : 0 ≤ C 0)
    (hdiff : ∀ τ τ' : ℝ, (C τ - C τ') ^ 2 ≤ 2 * C 0 * (C 0 - C (τ - τ')))
    (hcont0 : ContinuousAt C 0) : Continuous C := by
  rw [continuous_iff_continuousAt]
  intro τ'
  have hsub : Tendsto (fun τ : ℝ ↦ τ - τ') (𝓝 τ') (𝓝 0) := by
    simpa [sub_self] using (tendsto_id.sub tendsto_const_nhds : Tendsto _ (𝓝 τ') (𝓝 (τ' - τ')))
  have hCsub : Tendsto (fun τ : ℝ ↦ C (τ - τ')) (𝓝 τ') (𝓝 (C 0)) := hcont0.tendsto.comp hsub
  have hrhs : Tendsto (fun τ : ℝ ↦ 2 * C 0 * |C 0 - C (τ - τ')|) (𝓝 τ') (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds.mul (tendsto_const_nhds.sub hCsub).abs :
      Tendsto _ (𝓝 τ') (𝓝 (2 * C 0 * |C 0 - C 0|)))
  have hbound : ∀ τ : ℝ, (C τ - C τ') ^ 2 ≤ 2 * C 0 * |C 0 - C (τ - τ')| := fun τ ↦
    (hdiff τ τ').trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith [h0]))
  have hsq : Tendsto (fun τ : ℝ ↦ (C τ - C τ') ^ 2) (𝓝 τ') (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hbound hrhs
  have habs : Tendsto (fun τ : ℝ ↦ |C τ - C τ'|) (𝓝 τ') (𝓝 0) := by
    have hcomp : Tendsto (fun τ : ℝ ↦ √((C τ - C τ') ^ 2)) (𝓝 τ') (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Real.sqrt_sq_eq_abs] using hcomp
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp habs) ε hε)
  refine ⟨δ, hδ_pos, fun {τ} hτ ↦ ?_⟩
  simpa [Real.dist_eq] using hδ hτ

/-- Interval-average autocovariance `\bar{R}_h(m) = E[\bar{ζ}_0 \bar{ζ}_m]` at discrete lag
`m : ℤ` and sampling step `h : ℝ`, given by `h⁻² ∫₀^h ∫₀^h C(m h + s - s') ds' ds`. -/
noncomputable def intervalAvgAutocov (C : ℝ → ℝ) (h : ℝ) (m : ℤ) : ℝ :=
  h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, C ((m : ℝ) * h + s - s')

theorem intervalAvgAutocov_def (C : ℝ → ℝ) (h : ℝ) (m : ℤ) :
    intervalAvgAutocov C h m =
      h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, C ((m : ℝ) * h + s - s') := rfl

@[simp]
theorem intervalAvgAutocov_zero_step (C : ℝ → ℝ) (m : ℤ) :
    intervalAvgAutocov C 0 m = 0 := by simp [intervalAvgAutocov_def]

/-- Evenness `\bar{R}_h(-m) = \bar{R}_h(m)` for any even autocovariance function `C`. -/
theorem intervalAvgAutocov_neg {C : ℝ → ℝ} (hC_even : ∀ τ : ℝ, C (-τ) = C τ) (h : ℝ) (m : ℤ) :
    intervalAvgAutocov C h (-m) = intervalAvgAutocov C h m := by
  rw [intervalAvgAutocov_def, intervalAvgAutocov_def]
  congr 1
  have h_arg : ∀ s s' : ℝ,
      C (((-m : ℤ) : ℝ) * h + s - s') = C ((m : ℝ) * h + (h - s) - (h - s')) := fun s s' ↦ by
    rw [show ((-m : ℤ) : ℝ) * h + s - s' = -((m : ℝ) * h + (h - s) - (h - s')) by
      push_cast; ring, hC_even]
  simp_rw [h_arg]
  have h_inner : ∀ s : ℝ,
      (∫ s' in (0 : ℝ)..h, C ((m : ℝ) * h + (h - s) - (h - s'))) =
        ∫ u' in (0 : ℝ)..h, C ((m : ℝ) * h + (h - s) - u') := fun s ↦ by
    simpa [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left
        (fun u' : ℝ ↦ C ((m : ℝ) * h + (h - s) - u')) h (a := (0 : ℝ)) (b := h)
  simp_rw [h_inner]
  simpa [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ ∫ u' in (0 : ℝ)..h, C ((m : ℝ) * h + u - u')) h (a := (0 : ℝ)) (b := h)

private lemma continuous_inner_intervalAvg {C : ℝ → ℝ} (hC : Continuous C) (h : ℝ) (m : ℤ) :
    Continuous (fun s : ℝ ↦ ∫ s' in (0 : ℝ)..h, C ((m : ℝ) * h + s - s')) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ C ((m : ℝ) * h + p.1 - p.2)) :=
    hC.comp ((continuous_const.add continuous_fst).sub continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s s' : ℝ ↦ C ((m : ℝ) * h + s - s')) hcont continuous_const

private lemma intervalAvgAutocov_sub_zero_lag {C : ℝ → ℝ} (hC : Continuous C) {h : ℝ}
    (hh : 0 < h) (m : ℤ) :
    intervalAvgAutocov C h m - C 0 =
      h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, (C ((m : ℝ) * h + s - s') - C 0) := by
  have h_inner : ∀ s : ℝ,
      (∫ s' in (0 : ℝ)..h, (C ((m : ℝ) * h + s - s') - C 0)) =
        (∫ s' in (0 : ℝ)..h, C ((m : ℝ) * h + s - s')) - h * C 0 := fun s ↦ by
    have hint1 : IntervalIntegrable (fun s' : ℝ ↦ C ((m : ℝ) * h + s - s')) volume 0 h :=
      (hC.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 h
    rw [intervalIntegral.integral_sub hint1 (continuous_const.intervalIntegrable 0 h),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [h_inner]
  rw [intervalIntegral.integral_sub
      ((continuous_inner_intervalAvg hC h m).intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalAvgAutocov_def]
  field_simp [hh.ne']

private lemma abs_lag_shift_le {h s s' : ℝ} (hh : 0 < h)
    (hs : s ∈ Set.uIoc (0 : ℝ) h) (hs' : s' ∈ Set.uIoc (0 : ℝ) h) (m : ℤ) :
    |(m : ℝ) * h + s - s'| ≤ h * (|(m : ℝ)| + 1) := by
  rw [Set.uIoc_of_le hh.le, Set.mem_Ioc] at hs hs'
  have hss' : |s - s'| ≤ h := abs_le.mpr ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
  calc
    |(m : ℝ) * h + s - s'| = |(m : ℝ) * h + (s - s')| := by ring_nf
    _ ≤ |(m : ℝ) * h| + |s - s'| := abs_add_le _ _
    _ = |(m : ℝ)| * h + |s - s'| := by rw [abs_mul, abs_of_pos hh]
    _ ≤ h * (|(m : ℝ)| + 1) := by linarith

private lemma abs_mul_double_integral_le {f : ℝ → ℝ → ℝ} {h B : ℝ} (hh : 0 < h)
    (hf : ∀ s ∈ Set.uIoc (0 : ℝ) h, ∀ s' ∈ Set.uIoc (0 : ℝ) h, |f s s'| ≤ B) :
    |h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s'| ≤ B := by
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) 2)]
  have h_inner : ∀ s ∈ Set.uIoc (0 : ℝ) h, ‖∫ s' in (0 : ℝ)..h, f s s'‖ ≤ B * h := fun s hs ↦ by
    simpa [sub_zero, abs_of_pos hh] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h) (C := B)
        (f := f s) (fun s' hs' ↦ by simpa [Real.norm_eq_abs] using hf s hs s' hs')
  have h_outer : ‖∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s'‖ ≤ (B * h) * h := by
    simpa [sub_zero, abs_of_pos hh] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h) (C := B * h)
        (f := fun s ↦ ∫ s' in (0 : ℝ)..h, f s s') h_inner
  rw [← Real.norm_eq_abs]
  calc
    h⁻¹ ^ 2 * ‖∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s'‖
      ≤ h⁻¹ ^ 2 * ((B * h) * h) := mul_le_mul_of_nonneg_left h_outer (by positivity)
    _ = B := by field_simp [hh.ne']

private lemma abs_intervalAvgAutocov_sub_zero_le_of_bound {C : ℝ → ℝ} (hC : Continuous C)
    {h B : ℝ} (hh : 0 < h) (m : ℤ)
    (hB : ∀ s ∈ Set.uIoc (0 : ℝ) h, ∀ s' ∈ Set.uIoc (0 : ℝ) h,
      |C ((m : ℝ) * h + s - s') - C 0| ≤ B) :
    |intervalAvgAutocov C h m - C 0| ≤ B := by
  rw [intervalAvgAutocov_sub_zero_lag hC hh m]
  exact abs_mul_double_integral_le hh hB

/-- Cauchy–Schwarz bound: for every `h > 0` and `m : ℤ`, `|intervalAvgAutocov C h m| ≤ C 0`. -/
theorem abs_intervalAvgAutocov_le {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {h : ℝ}
    (hh : 0 < h) (m : ℤ) : |intervalAvgAutocov C h m| ≤ C 0 := by
  rw [intervalAvgAutocov_def]
  exact abs_mul_double_integral_le hh fun s _ s' _ ↦ hC.abs_le_zero _

/-- For each fixed lag `m : ℤ`, `intervalAvgAutocov C h m → C 0` as `h → 0⁺`. -/
theorem tendsto_intervalAvgAutocov_zero {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) (m : ℤ) :
    Tendsto (fun h ↦ intervalAvgAutocov C h m) (𝓝[>] 0) (𝓝 (C 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hC.continuous_autocov.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  have hm_pos : 0 < |(m : ℝ)| + 1 := by positivity
  refine ⟨δ / (|(m : ℝ)| + 1), div_pos hδ_pos hm_pos, fun h hh_pos hh_dist ↦ ?_⟩
  have hh0 : 0 < h := hh_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hh0, lt_div_iff₀ hm_pos] at hh_dist
  rw [Real.dist_eq]
  refine (abs_intervalAvgAutocov_sub_zero_le_of_bound hC.continuous_autocov hh0 m fun s hs s' hs' ↦
    ?_).trans_lt (half_lt_self hε)
  have h_arg : |(m : ℝ) * h + s - s'| < δ := (abs_lag_shift_le hh0 hs hs' m).trans_lt hh_dist
  simpa [Real.dist_eq] using (hδ (by simpa [Real.dist_eq] using h_arg)).le

/-- Quantitative Lipschitz rate for `intervalAvgAutocov` when `|C τ - C 0| ≤ L * |τ|`. -/
theorem abs_intervalAvgAutocov_sub_zero_le_of_lipschitz {C : ℝ → ℝ} (hC : Continuous C)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ τ : ℝ, |C τ - C 0| ≤ L * |τ|)
    {h : ℝ} (hh : 0 < h) (m : ℤ) :
    |intervalAvgAutocov C h m - C 0| ≤ L * h * (|(m : ℝ)| + 1) := by
  refine abs_intervalAvgAutocov_sub_zero_le_of_bound hC hh m fun s hs s' hs' ↦ ?_
  calc
    |C ((m : ℝ) * h + s - s') - C 0| ≤ L * |(m : ℝ) * h + s - s'| := hLip _
    _ ≤ L * (h * (|(m : ℝ)| + 1)) := mul_le_mul_of_nonneg_left (abs_lag_shift_le hh hs hs' m) hL
    _ = L * h * (|(m : ℝ)| + 1) := by ring

/-! ### 2. Lattice Sum Second Moment and Dominated Convergence -/

/-- Geometric lattice weight `w_m = (1 - κ)^{|m|} / (1 - (1 - κ)^2)`. -/
noncomputable def latticeWeight (κ : ℝ) (m : ℤ) : ℝ :=
  (1 - κ) ^ m.natAbs / (1 - (1 - κ) ^ 2)

theorem latticeWeight_def (κ : ℝ) (m : ℤ) :
    latticeWeight κ m = (1 - κ) ^ m.natAbs / (1 - (1 - κ) ^ 2) := rfl

@[simp]
theorem latticeWeight_zero (κ : ℝ) : latticeWeight κ 0 = 1 / (1 - (1 - κ) ^ 2) := by
  simp [latticeWeight_def]

@[simp]
theorem latticeWeight_neg (κ : ℝ) (m : ℤ) : latticeWeight κ (-m) = latticeWeight κ m := by
  simp [latticeWeight_def]

private lemma one_sub_one_sub_sq_pos {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    0 < 1 - (1 - κ) ^ 2 := by
  rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
  exact mul_pos hκ.1 (sub_pos.mpr hκ.2)

private lemma hasSum_latticeWeight_nat {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    HasSum (fun n : ℕ ↦ latticeWeight κ (n : ℤ)) (κ⁻¹ / (1 - (1 - κ) ^ 2)) := by
  have hgeom : HasSum (fun n : ℕ ↦ (1 - κ) ^ n) κ⁻¹ := by
    simpa [sub_sub_cancel] using
      hasSum_geometric_of_abs_lt_one (abs_one_sub_loopGain_lt_one_iff.mpr hκ)
  simpa [latticeWeight_def] using hgeom.div_const (1 - (1 - κ) ^ 2)

/-- For `κ ∈ (0, 2)`, `m ↦ latticeWeight κ m` is summable over `ℤ`. -/
theorem summable_latticeWeight {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Summable (latticeWeight κ) := by
  have hnat := (hasSum_latticeWeight_nat hκ).summable
  exact Summable.of_nat_of_neg hnat (by simpa [latticeWeight_neg] using hnat)

/-- For `κ ∈ (0, 2)`, `m ↦ |latticeWeight κ m|` is summable over `ℤ`. -/
theorem summable_abs_latticeWeight {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Summable (fun m : ℤ ↦ |latticeWeight κ m|) := by
  have hgeom : Summable (fun n : ℕ ↦ |1 - κ| ^ n / (1 - (1 - κ) ^ 2)) :=
    (summable_geometric_of_lt_one (abs_nonneg _)
      (abs_one_sub_loopGain_lt_one_iff.mpr hκ)).div_const _
  have hd : 0 < 1 - (1 - κ) ^ 2 := one_sub_one_sub_sq_pos hκ
  have hnat : Summable (fun n : ℕ ↦ |latticeWeight κ (n : ℤ)|) := hgeom.congr fun n ↦ by
    rw [latticeWeight_def, Int.natAbs_natCast, abs_div, abs_pow, abs_of_pos hd]
  exact Summable.of_nat_of_neg hnat (by simpa [latticeWeight_neg] using hnat)

/-- For `κ ∈ (0, 2)`, the two-sided lattice weights sum to `1 / κ^2`. -/
theorem tsum_latticeWeight {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    (∑' m : ℤ, latticeWeight κ m) = 1 / κ ^ 2 := by
  have hnat := hasSum_latticeWeight_nat hκ
  have hneg : HasSum (fun n : ℕ ↦ latticeWeight κ (-(n : ℤ))) (κ⁻¹ / (1 - (1 - κ) ^ 2)) := by
    simpa [latticeWeight_neg] using hnat
  rw [(HasSum.of_nat_of_neg hnat hneg).tsum_eq, latticeWeight_zero,
    show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]
  have h2_ne : 2 - κ ≠ 0 := (sub_pos.mpr hκ.2).ne'
  field_simp [hκ.1.ne', h2_ne]
  ring

/-- Normalized lattice covariance sum `\sum_{m ∈ ℤ} w_m(κ) \bar{R}_h(m)`. -/
noncomputable def latticeCovSum (C : ℝ → ℝ) (κ h : ℝ) : ℝ :=
  ∑' m : ℤ, latticeWeight κ m * intervalAvgAutocov C h m

theorem latticeCovSum_def (C : ℝ → ℝ) (κ h : ℝ) :
    latticeCovSum C κ h = ∑' m : ℤ, latticeWeight κ m * intervalAvgAutocov C h m := rfl

/-- Stationary second moment `m₂(h) = h^2 \sum_{m ∈ ℤ} w_m(κ) \bar{R}_h(m)`. -/
noncomputable def deployedSecondMoment (C : ℝ → ℝ) (κ h : ℝ) : ℝ :=
  h ^ 2 * latticeCovSum C κ h

theorem deployedSecondMoment_def (C : ℝ → ℝ) (κ h : ℝ) :
    deployedSecondMoment C κ h = h ^ 2 * latticeCovSum C κ h := rfl

private lemma eventually_abs_latticeWeight_le {κ_fn : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2)
    (hκ : Tendsto κ_fn (𝓝[>] 0) (𝓝 χ)) :
    ∃ r₀ d₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ 0 < d₀ ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℤ, |latticeWeight (κ_fn h) m| ≤ r₀ ^ m.natAbs / d₀ := by
  let r₀ : ℝ := (1 + |1 - χ|) / 2
  let d₀ : ℝ := (1 - (1 - χ) ^ 2) / 2
  have hr_abs : |1 - χ| < 1 := abs_one_sub_loopGain_lt_one_iff.mpr hχ
  have hd_chi : 0 < 1 - (1 - χ) ^ 2 := one_sub_one_sub_sq_pos hχ
  have hr₀_nonneg : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hd₀_pos : 0 < d₀ := half_pos hd_chi
  refine ⟨r₀, d₀, hr₀_nonneg, by dsimp [r₀]; linarith, hd₀_pos, ?_⟩
  have h_ev_r : ∀ᶠ h in 𝓝[>] (0 : ℝ), |1 - κ_fn h| < r₀ :=
    ((continuous_abs.comp (continuous_const.sub continuous_id)).tendsto χ).comp hκ
      (Iio_mem_nhds (by dsimp [r₀]; linarith))
  have h_ev_d : ∀ᶠ h in 𝓝[>] (0 : ℝ), d₀ < 1 - (1 - κ_fn h) ^ 2 :=
    ((continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).tendsto χ).comp hκ
      (Ioi_mem_nhds (half_lt_self hd_chi))
  filter_upwards [h_ev_r, h_ev_d] with h hr hd m
  rw [latticeWeight_def, abs_div, abs_pow, abs_of_pos (lt_trans hd₀_pos hd)]
  exact div_le_div₀ (pow_nonneg hr₀_nonneg _)
    (pow_le_pow_left₀ (abs_nonneg _) hr.le m.natAbs) hd₀_pos hd.le

/-- General dominated-convergence limit for `latticeCovSum` along `κ_fn h → χ ∈ (0, 2)`. -/
theorem tendsto_latticeCovSum_of_tendsto {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C)
    {κ_fn : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2) (hκ : Tendsto κ_fn (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun h ↦ latticeCovSum C (κ_fn h) h) (𝓝[>] 0) (𝓝 (C 0 / χ ^ 2)) := by
  obtain ⟨r₀, d₀, hr₀_nonneg, hr₀_lt_one, hd₀_pos, h_ev_w⟩ :=
    eventually_abs_latticeWeight_le hχ hκ
  have h_geom := summable_geometric_of_lt_one hr₀_nonneg hr₀_lt_one
  have h_int : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs) :=
    Summable.of_nat_of_neg (by simpa using h_geom) (by simpa using h_geom)
  have h_bound_sum : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs / d₀ * C 0) :=
    (h_int.div_const d₀).mul_right (C 0)
  have h_pointwise : ∀ m : ℤ,
      Tendsto (fun h ↦ latticeWeight (κ_fn h) m * intervalAvgAutocov C h m) (𝓝[>] 0)
        (𝓝 (latticeWeight χ m * C 0)) := fun m ↦ by
    have hc_w : ContinuousAt (fun x : ℝ ↦ latticeWeight x m) χ := by
      have hfun : (fun x : ℝ ↦ latticeWeight x m) =
          fun x : ℝ ↦ (1 - x) ^ m.natAbs / (1 - (1 - x) ^ 2) := funext fun x ↦ latticeWeight_def x m
      rw [hfun]
      exact ((continuous_const.sub continuous_id).pow m.natAbs).continuousAt.div
        (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)).continuousAt
        (one_sub_one_sub_sq_pos hχ).ne'
    exact (hc_w.tendsto.comp hκ).mul (tendsto_intervalAvgAutocov_zero hC m)
  have h_dom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ m : ℤ,
      ‖latticeWeight (κ_fn h) m * intervalAvgAutocov C h m‖ ≤ r₀ ^ m.natAbs / d₀ * C 0 := by
    filter_upwards [self_mem_nhdsWithin, h_ev_w] with h hh hw m
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hw m) (abs_intervalAvgAutocov_le hC hh m) (abs_nonneg _)
      (div_nonneg (pow_nonneg hr₀_nonneg _) hd₀_pos.le)
  have h_tsum := tendsto_tsum_of_dominated_convergence h_bound_sum h_pointwise h_dom
  have h_lim_eq : (∑' m : ℤ, latticeWeight χ m * C 0) = C 0 / χ ^ 2 := by
    rw [tsum_mul_right, tsum_latticeWeight hχ]; ring
  rw [h_lim_eq] at h_tsum
  exact h_tsum.congr fun h ↦ (latticeCovSum_def C (κ_fn h) h).symm

/-- For fixed `κ ∈ (0, 2)`, `latticeCovSum C κ h → C 0 / κ^2` as `h → 0⁺`. -/
theorem tendsto_latticeCovSum {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ latticeCovSum C κ h) (𝓝[>] 0) (𝓝 (C 0 / κ ^ 2)) :=
  tendsto_latticeCovSum_of_tendsto hC hκ tendsto_const_nhds

/-- For fixed `κ ∈ (0, 2)`, `deployedSecondMoment C κ h / h^2 → C 0 / κ^2` as `h → 0⁺`. -/
theorem tendsto_deployedSecondMoment_div_sq {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedSecondMoment C κ h / h ^ 2) (𝓝[>] 0) (𝓝 (C 0 / κ ^ 2)) := by
  refine (tendsto_latticeCovSum hC hκ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp [deployedSecondMoment_def, pow_ne_zero 2 hh.ne']

/-! ### 3. Deployed Cost, Disturbance Rejection, and Cost at the Learning Fixed Point -/

/-- Stationary control power `E[u_n^2] = (κ / h)^2 m₂(h)` at gain `k = κ / h`. -/
noncomputable def deployedControlPower (C : ℝ → ℝ) (κ h : ℝ) : ℝ :=
  (κ / h) ^ 2 * deployedSecondMoment C κ h

theorem deployedControlPower_def (C : ℝ → ℝ) (κ h : ℝ) :
    deployedControlPower C κ h = (κ / h) ^ 2 * deployedSecondMoment C κ h := rfl

/-- Discrete-time state penalty `q E[v_n^2] = q m₂(h)` at gain `k = κ / h`. -/
noncomputable def deployedDiscreteStateCost (C : ℝ → ℝ) (q κ h : ℝ) : ℝ :=
  q * deployedSecondMoment C κ h

theorem deployedDiscreteStateCost_def (C : ℝ → ℝ) (q κ h : ℝ) :
    deployedDiscreteStateCost C q κ h = q * deployedSecondMoment C κ h := rfl

/-- Closed-form deployed quadratic cost proxy
`J(κ / h; h) = q (m₂(h) (1 - κ + κ^2 / 3) + C 0 h^2 / 3) + r E[u_n^2]` (cf. `\eqref{eq:m2closed}`,
ignoring the `O(h²)` intra-interval cross term quantified in Section 6). -/
noncomputable def deployedCost (C : ℝ → ℝ) (q r κ h : ℝ) : ℝ :=
  q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) +
    r * deployedControlPower C κ h

theorem deployedCost_def (C : ℝ → ℝ) (q r κ h : ℝ) :
    deployedCost C q r κ h =
      q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) +
        r * deployedControlPower C κ h := rfl

/-- Mean-square disturbance-rejection tracking residual `E[(u_n + \bar{ζ}_n)^2]`. -/
noncomputable def deployedTrackingResidual (C : ℝ → ℝ) (κ h : ℝ) : ℝ :=
  deployedControlPower C κ h -
    2 * κ * (∑' j : ℕ, (1 - κ) ^ j * intervalAvgAutocov C h (j + 1)) +
    intervalAvgAutocov C h 0

theorem deployedTrackingResidual_def (C : ℝ → ℝ) (κ h : ℝ) :
    deployedTrackingResidual C κ h =
      deployedControlPower C κ h -
        2 * κ * (∑' j : ℕ, (1 - κ) ^ j * intervalAvgAutocov C h (j + 1)) +
        intervalAvgAutocov C h 0 := rfl

private lemma tendsto_sq_zero_right :
    Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2 :
    Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)))

private lemma tendsto_const_mul_zero_right (c : ℝ) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
    Tendsto (fun h : ℝ ↦ c * h) (𝓝[>] 0) (𝓝 (c * (0 : ℝ))))

/-- Along any gain curve `κ_fn h → χ ∈ (0, 2)`, `deployedControlPower` converges to `C 0`. -/
theorem tendsto_deployedControlPower_of_tendsto {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C)
    {κ_fn : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2) (hκ : Tendsto κ_fn (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun h ↦ deployedControlPower C (κ_fn h) h) (𝓝[>] 0) (𝓝 (C 0)) := by
  have h_prod :
      Tendsto (fun h ↦ κ_fn h ^ 2 * latticeCovSum C (κ_fn h) h) (𝓝[>] 0)
        (𝓝 (χ ^ 2 * (C 0 / χ ^ 2))) :=
    (hκ.pow 2).mul (tendsto_latticeCovSum_of_tendsto hC hχ hκ)
  rw [show χ ^ 2 * (C 0 / χ ^ 2) = C 0 by field_simp [hχ.1.ne']] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [deployedControlPower_def, deployedSecondMoment_def]
  field_simp [hh.ne']

/-- For fixed `κ ∈ (0, 2)`, `deployedControlPower C κ h → C 0` as `h → 0⁺`. -/
theorem tendsto_deployedControlPower {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedControlPower C κ h) (𝓝[>] 0) (𝓝 (C 0)) :=
  tendsto_deployedControlPower_of_tendsto hC hκ tendsto_const_nhds

/-- Along any gain curve `κ_fn h → χ ∈ (0, 2)`, `deployedSecondMoment C (κ_fn h) h → 0`. -/
theorem tendsto_deployedSecondMoment_of_tendsto {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C)
    {κ_fn : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2) (hκ : Tendsto κ_fn (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun h ↦ deployedSecondMoment C (κ_fn h) h) (𝓝[>] 0) (𝓝 0) := by
  simpa [deployedSecondMoment_def] using
    tendsto_sq_zero_right.mul (tendsto_latticeCovSum_of_tendsto hC hχ hκ)

/-- For fixed `κ ∈ (0, 2)` and `q : ℝ`, `deployedDiscreteStateCost C q κ h → 0`. -/
theorem tendsto_deployedDiscreteStateCost {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) (q : ℝ)
    {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedDiscreteStateCost C q κ h) (𝓝[>] 0) (𝓝 0) := by
  simpa [deployedDiscreteStateCost_def] using
    tendsto_const_nhds.mul (tendsto_deployedSecondMoment_of_tendsto hC hκ tendsto_const_nhds)

/-- For fixed `κ ∈ (0, 2)`, `deployedCost C q r κ h → r * C 0` as `h → 0⁺`. -/
theorem tendsto_deployedCost {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) (q r : ℝ) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedCost C q r κ h) (𝓝[>] 0) (𝓝 (r * C 0)) := by
  have hm2 := tendsto_deployedSecondMoment_of_tendsto hC hκ tendsto_const_nhds
  have hstate :
      Tendsto (fun h ↦ q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((hm2.mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul tendsto_sq_zero_right).div_const 3))
  simpa [deployedCost_def] using
    hstate.add (tendsto_const_nhds.mul (tendsto_deployedControlPower hC hκ))

/-- For fixed `κ ∈ (0, 2)`, `deployedTrackingResidual C κ h → 0` as `h → 0⁺`. -/
theorem tendsto_deployedTrackingResidual {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {κ : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ deployedTrackingResidual C κ h) (𝓝[>] 0) (𝓝 0) := by
  have h_bound : Summable (fun j : ℕ ↦ |1 - κ| ^ j * C 0) :=
    (summable_geometric_of_lt_one (abs_nonneg _)
      (abs_one_sub_loopGain_lt_one_iff.mpr hκ)).mul_right (C 0)
  have h_pt : ∀ j : ℕ,
      Tendsto (fun h ↦ (1 - κ) ^ j * intervalAvgAutocov C h (j + 1)) (𝓝[>] 0)
        (𝓝 ((1 - κ) ^ j * C 0)) :=
    fun j ↦ tendsto_const_nhds.mul (tendsto_intervalAvgAutocov_zero hC (j + 1))
  have h_dom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j : ℕ,
      ‖(1 - κ) ^ j * intervalAvgAutocov C h (j + 1)‖ ≤ |1 - κ| ^ j * C 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh j
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (abs_intervalAvgAutocov_le hC hh (j + 1)) (by positivity)
  have h_cross_sum := tendsto_tsum_of_dominated_convergence h_bound h_pt h_dom
  have h_geom : (∑' j : ℕ, (1 - κ) ^ j * C 0) = κ⁻¹ * C 0 := by
    rw [tsum_mul_right]
    have hg := hasSum_geometric_of_abs_lt_one (abs_one_sub_loopGain_lt_one_iff.mpr hκ)
    rw [sub_sub_cancel] at hg
    rw [hg.tsum_eq]
  rw [h_geom] at h_cross_sum
  have h2 :
      Tendsto (fun h ↦ 2 * κ * (∑' j : ℕ, (1 - κ) ^ j * intervalAvgAutocov C h (j + 1)))
        (𝓝[>] 0) (𝓝 (2 * C 0)) := by
    simpa [show 2 * κ * (κ⁻¹ * C 0) = 2 * C 0 by field_simp [hκ.1.ne']] using
      (tendsto_const_nhds (x := 2 * κ)).mul h_cross_sum
  have h_comb := ((tendsto_deployedControlPower hC hκ).sub h2).add
    (tendsto_intervalAvgAutocov_zero hC 0)
  rw [show C 0 - 2 * C 0 + C 0 = 0 by ring] at h_comb
  simpa [deployedTrackingResidual_def] using h_comb

/-- **Cost at the learning fixed point**: along `k_eq h * h → χ ∈ (0, 2)`,
`deployedCost C q r (k_eq h * h) h → r * C 0`. -/
theorem tendsto_deployedCost_at_fixedPoint {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) (q r : ℝ)
    {k_eq : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2)
    (hk : Tendsto (fun h ↦ k_eq h * h) (𝓝[>] 0) (𝓝 χ)) :
    Tendsto (fun h ↦ deployedCost C q r (k_eq h * h) h) (𝓝[>] 0) (𝓝 (r * C 0)) := by
  have hm2 := tendsto_deployedSecondMoment_of_tendsto hC hχ hk
  have hpoly := ((tendsto_const_nhds (x := (1 : ℝ))).sub hk).add ((hk.pow 2).div_const 3)
  have hstate :
      Tendsto
        (fun h ↦ q * (deployedSecondMoment C (k_eq h * h) h *
          (1 - k_eq h * h + (k_eq h * h) ^ 2 / 3) + C 0 * h ^ 2 / 3))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((hm2.mul hpoly).add ((tendsto_const_nhds.mul tendsto_sq_zero_right).div_const 3))
  simpa [deployedCost_def] using
    hstate.add (tendsto_const_nhds.mul (tendsto_deployedControlPower_of_tendsto hC hχ hk))

/-- **`O(h)` deployed-cost rate at the learning fixed point** under Lipschitz continuity at `0`. -/
theorem exists_abs_deployedCost_at_fixedPoint_sub_le_mul {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ τ : ℝ, |C τ - C 0| ≤ L * |τ|) (q r : ℝ)
    {k_eq : ℝ → ℝ} {χ : ℝ} (hχ : χ ∈ Set.Ioo 0 2)
    (hk : Tendsto (fun h ↦ k_eq h * h) (𝓝[>] 0) (𝓝 χ)) :
    ∃ M ≥ 0, ∀ᶠ h in 𝓝[>] 0, |deployedCost C q r (k_eq h * h) h - r * C 0| ≤ M * h := by
  obtain ⟨r₀, d₀, hr₀_nonneg, hr₀_lt_one, hd₀_pos, h_ev_w⟩ :=
    eventually_abs_latticeWeight_le hχ hk
  have hsum_nat_geom := summable_geometric_of_lt_one hr₀_nonneg hr₀_lt_one
  have hsum_nat_lin : Summable (fun n : ℕ ↦ r₀ ^ n * ((n : ℝ) + 1)) := by
    have hr₀_norm : ‖r₀‖ < 1 := by
      rw [Real.norm_of_nonneg hr₀_nonneg]
      exact hr₀_lt_one
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (r := r₀) 1 hr₀_norm
    exact (h1.add hsum_nat_geom).congr fun n ↦ by ring
  have hsum_int_lin : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs * (|(m : ℝ)| + 1)) :=
    Summable.of_nat_of_neg
      (hsum_nat_lin.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
      (hsum_nat_lin.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)])
  have hsum_int_geom : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs) :=
    Summable.of_nat_of_neg (by simpa using hsum_nat_geom) (by simpa using hsum_nat_geom)
  let S₀ : ℝ := (∑' m : ℤ, r₀ ^ m.natAbs) / d₀ * C 0
  let S₁ : ℝ := (∑' m : ℤ, r₀ ^ m.natAbs * (|(m : ℝ)| + 1)) / d₀
  have hC0 : 0 ≤ C 0 := hC.nonneg_zero
  have hS₀_nonneg : 0 ≤ S₀ :=
    mul_nonneg (div_nonneg (tsum_nonneg fun _ ↦ pow_nonneg hr₀_nonneg _) hd₀_pos.le) hC0
  have hS₁_nonneg : 0 ≤ S₁ :=
    div_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hr₀_nonneg _) (by positivity)) hd₀_pos.le
  refine ⟨|q| * (5 * S₀ + C 0) + |r| * (4 * L * S₁), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    hk (isOpen_Ioo.mem_nhds hχ), h_ev_w] with h hh hh1 hκ_mem hw_le
  set κ := k_eq h * h
  have hs_dom0 : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs / d₀ * C 0) :=
    (hsum_int_geom.div_const d₀).mul_right (C 0)
  have h_pt0 : ∀ m : ℤ,
      ‖latticeWeight κ m * intervalAvgAutocov C h m‖ ≤ r₀ ^ m.natAbs / d₀ * C 0 := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hw_le m) (abs_intervalAvgAutocov_le hC hh m) (abs_nonneg _)
      (div_nonneg (pow_nonneg hr₀_nonneg _) hd₀_pos.le)
  have h_s1 := Summable.of_norm_bounded hs_dom0 h_pt0
  have hcov_sum_bound : |latticeCovSum C κ h| ≤ S₀ := by
    rw [latticeCovSum_def, ← Real.norm_eq_abs]
    calc
      ‖∑' m : ℤ, latticeWeight κ m * intervalAvgAutocov C h m‖
        ≤ ∑' m : ℤ, ‖latticeWeight κ m * intervalAvgAutocov C h m‖ :=
          norm_tsum_le_tsum_norm h_s1.norm
      _ ≤ ∑' m : ℤ, r₀ ^ m.natAbs / d₀ * C 0 := Summable.tsum_le_tsum h_pt0 h_s1.norm hs_dom0
      _ = S₀ := by dsimp [S₀]; rw [tsum_mul_right, tsum_div_const]
  have hctrl_bound : |deployedControlPower C κ h - C 0| ≤ 4 * L * S₁ * h := by
    have h_s2 : Summable (fun m : ℤ ↦ latticeWeight κ m * C 0) :=
      (summable_latticeWeight hκ_mem).mul_right (C 0)
    have h_diff_eq :
        deployedControlPower C κ h - C 0 =
          κ ^ 2 * ∑' m : ℤ, latticeWeight κ m * (intervalAvgAutocov C h m - C 0) := by
      have hk_ne : k_eq h ≠ 0 := left_ne_zero_of_mul hκ_mem.1.ne'
      have h_cancel : κ ^ 2 * (∑' m : ℤ, latticeWeight κ m * C 0) = C 0 := by
        rw [tsum_mul_right, tsum_latticeWeight hκ_mem]
        dsimp [κ]
        field_simp [hk_ne, hh.ne']
      have h_cp : deployedControlPower C κ h = κ ^ 2 * latticeCovSum C κ h := by
        rw [deployedControlPower_def, deployedSecondMoment_def]; field_simp [hh.ne']
      rw [h_cp, latticeCovSum_def]
      conv_lhs => rw [← h_cancel]
      rw [← mul_sub, ← h_s1.tsum_sub h_s2]
      congr 1; exact tsum_congr fun m ↦ by ring
    have h_dom_sum : Summable (fun m : ℤ ↦ r₀ ^ m.natAbs / d₀ * (L * h * (|(m : ℝ)| + 1))) :=
      ((hsum_int_lin.div_const d₀).mul_right (L * h)).congr fun m ↦ by ring
    have h_pt_bound : ∀ m : ℤ,
        ‖latticeWeight κ m * (intervalAvgAutocov C h m - C 0)‖ ≤
          r₀ ^ m.natAbs / d₀ * (L * h * (|(m : ℝ)| + 1)) := fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw_le m)
        (abs_intervalAvgAutocov_sub_zero_le_of_lipschitz hC.continuous_autocov hL hLip hh m)
        (abs_nonneg _) (div_nonneg (pow_nonneg hr₀_nonneg _) hd₀_pos.le)
    have h_sdiff := Summable.of_norm_bounded h_dom_sum h_pt_bound
    have h_tsum_le :
        |∑' m : ℤ, latticeWeight κ m * (intervalAvgAutocov C h m - C 0)| ≤ L * S₁ * h := by
      rw [← Real.norm_eq_abs]
      calc
        ‖∑' m : ℤ, latticeWeight κ m * (intervalAvgAutocov C h m - C 0)‖
          ≤ ∑' m : ℤ, ‖latticeWeight κ m * (intervalAvgAutocov C h m - C 0)‖ :=
            norm_tsum_le_tsum_norm h_sdiff.norm
        _ ≤ ∑' m : ℤ, r₀ ^ m.natAbs / d₀ * (L * h * (|(m : ℝ)| + 1)) :=
            Summable.tsum_le_tsum h_pt_bound h_sdiff.norm h_dom_sum
        _ = L * S₁ * h := by
            have heq :
                (fun m : ℤ ↦ r₀ ^ m.natAbs / d₀ * (L * h * (|(m : ℝ)| + 1))) =
                  fun m : ℤ ↦ (r₀ ^ m.natAbs * (|(m : ℝ)| + 1)) / d₀ * (L * h) := by
              ext m; ring
            rw [heq, tsum_mul_right, tsum_div_const]; dsimp [S₁]; ring
    rw [h_diff_eq, abs_mul, abs_of_nonneg (sq_nonneg κ)]
    calc
      κ ^ 2 * |∑' m : ℤ, latticeWeight κ m * (intervalAvgAutocov C h m - C 0)|
        ≤ 4 * (L * S₁ * h) :=
          mul_le_mul (by nlinarith [hκ_mem.1, hκ_mem.2]) h_tsum_le (abs_nonneg _) (by positivity)
      _ = 4 * L * S₁ * h := by ring
  have hstate_bound :
      |q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3)| ≤
        |q| * (5 * S₀ + C 0) * h := by
    have hpoly : |1 - κ + κ ^ 2 / 3| ≤ 5 :=
      abs_le.mpr ⟨by nlinarith [hκ_mem.1, hκ_mem.2], by nlinarith [hκ_mem.1, hκ_mem.2]⟩
    have hh_sq : h ^ 2 ≤ h := by nlinarith [hh1.1, hh1.2]
    rw [abs_mul, deployedSecondMoment_def]
    calc
      |q| * |h ^ 2 * latticeCovSum C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3|
        ≤ |q| * (|h ^ 2 * latticeCovSum C κ h * (1 - κ + κ ^ 2 / 3)| + |C 0 * h ^ 2 / 3|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ |q| * (h * S₀ * 5 + C 0 * h) := by
          gcongr
          · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
            exact mul_le_mul (mul_le_mul hh_sq hcov_sum_bound (abs_nonneg _) hh1.1.le)
              hpoly (abs_nonneg _) (mul_nonneg hh1.1.le hS₀_nonneg)
          · rw [abs_div, abs_mul, abs_of_nonneg hC0, abs_of_nonneg (sq_nonneg h),
              abs_of_pos (by positivity : (0 : ℝ) < 3)]
            nlinarith [hC0, hh_sq]
      _ = |q| * (5 * S₀ + C 0) * h := by ring
  rw [show deployedCost C q r κ h - r * C 0 =
      q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) +
        r * (deployedControlPower C κ h - C 0) by rw [deployedCost_def]; ring]
  calc
    |q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3) +
        r * (deployedControlPower C κ h - C 0)|
      ≤ |q * (deployedSecondMoment C κ h * (1 - κ + κ ^ 2 / 3) + C 0 * h ^ 2 / 3)| +
          |r * (deployedControlPower C κ h - C 0)| := abs_add_le _ _
    _ ≤ |q| * (5 * S₀ + C 0) * h + |r| * (4 * L * S₁ * h) := by
        rw [abs_mul r]
        exact add_le_add hstate_bound (mul_le_mul_of_nonneg_left hctrl_bound (abs_nonneg r))
    _ = (|q| * (5 * S₀ + C 0) + |r| * (4 * L * S₁)) * h := by ring

/-! ### 4. Step 1 of Appendix B: Stationary Hilbert-Space Linear Filter in `Lp ℝ 2 P` -/

/-- Stationary `L²` linear-filter state `v_n = h ∑_{j ≥ 0} (1 - κ)^j \bar{ζ}_{n - 1 - j}` in
`Lp ℝ 2 P` solving `v_{n+1} = (1 - κ) v_n + h \bar{ζ}_n`. -/
noncomputable def deployedFilterState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζbar : ℤ → Lp ℝ 2 P) (κ h : ℝ) (n : ℤ) : Lp ℝ 2 P :=
  h • ∑' j : ℕ, (1 - κ) ^ j • ζbar (n - 1 - j)

theorem deployedFilterState_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζbar : ℤ → Lp ℝ 2 P) (κ h : ℝ) (n : ℤ) :
    deployedFilterState ζbar κ h n = h • ∑' j : ℕ, (1 - κ) ^ j • ζbar (n - 1 - j) := rfl

/-- Absolute summability in `Lp ℝ 2 P` of the causal filter series for `κ ∈ (0, 2)` and `h > 0`. -/
theorem summable_deployedFilterTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {ζbar : ℤ → Lp ℝ 2 P} {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h)
    (hcov : ∀ m n : ℤ, @inner ℝ _ _ (ζbar m) (ζbar n) = intervalAvgAutocov C h (m - n))
    (n : ℤ) :
    Summable (fun j : ℕ ↦ (1 - κ) ^ j • ζbar (n - 1 - j)) := by
  have hnorm_le : ∀ k : ℤ, ‖ζbar k‖ ≤ Real.sqrt (C 0) := fun k ↦ by
    have hsq : ‖ζbar k‖ ^ 2 ≤ C 0 := by
      rw [← real_inner_self_eq_norm_sq, hcov k k, sub_self]
      exact (le_abs_self _).trans (abs_intervalAvgAutocov_le hC hh 0)
    simpa [Real.sqrt_sq (norm_nonneg (ζbar k))] using Real.sqrt_le_sqrt hsq
  have hgeom : Summable (fun j : ℕ ↦ |1 - κ| ^ j * Real.sqrt (C 0)) :=
    (summable_geometric_of_lt_one (abs_nonneg _)
      (abs_one_sub_loopGain_lt_one_iff.mpr hκ)).mul_right (Real.sqrt (C 0))
  refine Summable.of_norm_bounded hgeom fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hnorm_le _) (pow_nonneg (abs_nonneg _) j)

/-- `deployedFilterState` satisfies `v_{n+1} = (1 - κ) • v_n + h • \bar{ζ}_n` in `Lp ℝ 2 P`. -/
theorem deployedFilterState_recurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {ζbar : ℤ → Lp ℝ 2 P} {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h)
    (hcov : ∀ m n : ℤ, @inner ℝ _ _ (ζbar m) (ζbar n) = intervalAvgAutocov C h (m - n))
    (n : ℤ) :
    deployedFilterState ζbar κ h (n + 1) =
      (1 - κ) • deployedFilterState ζbar κ h n + h • ζbar n := by
  have hs := summable_deployedFilterTerm hC hκ hh hcov (n + 1)
  have hsn := summable_deployedFilterTerm hC hκ hh hcov n
  rw [deployedFilterState_def, deployedFilterState_def, hs.tsum_eq_zero_add]
  have h0 : (1 - κ) ^ (0 : ℕ) • ζbar (n + 1 - 1 - (0 : ℕ)) = ζbar n := by simp
  have hshift :
      (∑' j : ℕ, (1 - κ) ^ (j + 1) • ζbar (n + 1 - 1 - ((j + 1 : ℕ) : ℤ))) =
        (1 - κ) • ∑' j : ℕ, (1 - κ) ^ j • ζbar (n - 1 - j) := by
    have hcongr :
        (fun j : ℕ ↦ (1 - κ) ^ (j + 1) • ζbar (n + 1 - 1 - ((j + 1 : ℕ) : ℤ))) =
          fun j : ℕ ↦ (1 - κ) • ((1 - κ) ^ j • ζbar (n - 1 - j)) := by
      ext j
      rw [show n + 1 - 1 - ((j + 1 : ℕ) : ℤ) = n - 1 - (j : ℤ) by push_cast; ring,
        pow_succ', mul_smul]
    rw [hcongr]
    exact (hsn.hasSum.const_smul (1 - κ)).tsum_eq
  rw [h0, hshift, smul_add, smul_comm h (1 - κ), add_comm]

private def diagEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun
    | (Int.ofNat d, k) => (d + k, k)
    | (Int.negSucc d, k) => (k, d + 1 + k)
  invFun p := ((p.1 : ℤ) - (p.2 : ℤ), min p.1 p.2)
  left_inv
    | (Int.ofNat d, k) => by ext <;> dsimp <;> omega
    | (Int.negSucc d, k) => by ext <;> dsimp <;> omega
  right_inv
    | (j, l) => by
        by_cases h : l ≤ j
        · have heq : (j : ℤ) - (l : ℤ) = Int.ofNat (j - l) := by
            rw [Int.ofNat_eq_natCast, Nat.cast_sub h]
          dsimp; rw [heq]; ext <;> dsimp <;> omega
        · have heq : (j : ℤ) - (l : ℤ) = Int.negSucc (l - j - 1) := by rw [Int.negSucc_eq]; omega
          dsimp; rw [heq]; ext <;> dsimp <;> omega

private lemma diagEquiv_add (q : ℤ × ℕ) :
    (diagEquiv q).1 + (diagEquiv q).2 = q.1.natAbs + 2 * q.2 := by
  rcases q with ⟨m, k⟩; cases m <;> dsimp [diagEquiv] <;> omega

private lemma diagEquiv_sub (q : ℤ × ℕ) :
    ((diagEquiv q).1 : ℤ) - ((diagEquiv q).2 : ℤ) = q.1 := by
  rcases q with ⟨m, k⟩; cases m <;> dsimp [diagEquiv] <;> omega

private lemma hasSum_inner_left_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Lp ℝ 2 P} {s : Lp ℝ 2 P} (hs : HasSum f s) (y : Lp ℝ 2 P) :
    HasSum (fun j : ℕ ↦ @inner ℝ _ _ (f j) y) (@inner ℝ _ _ s y) :=
  hs.map
    ({ toFun := fun x ↦ @inner ℝ _ _ x y
       map_zero' := inner_zero_left y
       map_add' := fun a b ↦ inner_add_left a b y } : Lp ℝ 2 P →+ ℝ)
    (continuous_id.inner continuous_const)

/-- Exact stationary `L²` second moment:
`‖deployedFilterState ζbar κ h n‖ ^ 2 = deployedSecondMoment C κ h`. -/
theorem deployedFilterState_norm_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {ζbar : ℤ → Lp ℝ 2 P} {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h)
    (hcov : ∀ m n : ℤ, @inner ℝ _ _ (ζbar m) (ζbar n) = intervalAvgAutocov C h (m - n))
    (n : ℤ) :
    ‖deployedFilterState ζbar κ h n‖ ^ 2 = deployedSecondMoment C κ h := by
  let f : ℕ → Lp ℝ 2 P := fun j ↦ (1 - κ) ^ j • ζbar (n - 1 - j)
  let S : Lp ℝ 2 P := ∑' j : ℕ, f j
  have hS : HasSum f S := (summable_deployedFilterTerm hC hκ hh hcov n).hasSum
  rw [deployedFilterState_def, deployedSecondMoment_def, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, ← real_inner_self_eq_norm_sq]
  congr 1
  have h_outer : @inner ℝ _ _ S S = ∑' j : ℕ, @inner ℝ _ _ (f j) S :=
    (hasSum_inner_left_lp hS S).tsum_eq.symm
  have h_inner : ∀ j : ℕ, @inner ℝ _ _ (f j) S =
      ∑' l : ℕ, (1 - κ) ^ (j + l) * intervalAvgAutocov C h ((j : ℤ) - (l : ℤ)) := fun j ↦ by
    rw [real_inner_comm S (f j), ← (hasSum_inner_left_lp hS (f j)).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    dsimp [f]
    rw [inner_smul_left, inner_smul_right, hcov,
      show (n - 1 - (l : ℤ)) - (n - 1 - (j : ℤ)) = (j : ℤ) - (l : ℤ) by ring, pow_add]
    simp [mul_assoc, mul_left_comm]
  let g : ℕ × ℕ → ℝ := fun p ↦
    (1 - κ) ^ (p.1 + p.2) * intervalAvgAutocov C h ((p.1 : ℤ) - (p.2 : ℤ))
  have hg_summable : Summable g := by
    have h1 := summable_geometric_of_lt_one (abs_nonneg _) (abs_one_sub_loopGain_lt_one_iff.mpr hκ)
    have hprod :=
      (h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right (C 0)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    change |g p| ≤ _; dsimp [g]
    rw [abs_mul, abs_pow, pow_add]
    exact mul_le_mul_of_nonneg_left (abs_intervalAvgAutocov_le hC hh _) (by positivity)
  have hge_summable := hg_summable.comp_injective diagEquiv.injective
  have h_geom_sq : (∑' k : ℕ, ((1 - κ) ^ 2) ^ k) = (1 - (1 - κ) ^ 2)⁻¹ := by
    have ha : |(1 - κ) ^ 2| < 1 := by
      rw [abs_pow]
      have h1 : |1 - κ| < 1 := abs_one_sub_loopGain_lt_one_iff.mpr hκ
      nlinarith [abs_nonneg (1 - κ)]
    exact (hasSum_geometric_of_abs_lt_one ha).tsum_eq
  calc
    @inner ℝ _ _ S S = ∑' j : ℕ, ∑' l : ℕ, g (j, l) := by rw [h_outer]; exact tsum_congr h_inner
    _ = ∑' p : ℕ × ℕ, g p := (hg_summable.tsum_prod).symm
    _ = ∑' q : ℤ × ℕ, g (diagEquiv q) := (Equiv.tsum_eq diagEquiv g).symm
    _ = ∑' m : ℤ, ∑' k : ℕ, g (diagEquiv (m, k)) := hge_summable.tsum_prod
    _ = latticeCovSum C κ h := by
        rw [latticeCovSum_def]
        refine tsum_congr fun m ↦ ?_
        have hterm :
            (fun k : ℕ ↦ g (diagEquiv (m, k))) =
              fun k : ℕ ↦ ((1 - κ) ^ m.natAbs * intervalAvgAutocov C h m) * ((1 - κ) ^ 2) ^ k := by
          ext k; dsimp [g]
          rw [diagEquiv_add (m, k), diagEquiv_sub (m, k), pow_add, pow_mul]; ring
        rw [hterm, tsum_mul_left, h_geom_sq, latticeWeight_def]; ring

/-- Exact `L²` tracking residual:
`‖(-(κ / h)) • deployedFilterState ζbar κ h n + ζbar n‖ ^ 2 = deployedTrackingResidual C κ h`. -/
theorem deployedFilterState_trackingResidual_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ → ℝ} (hC : IsMSContinuousAutocov C) {ζbar : ℤ → Lp ℝ 2 P} {κ h : ℝ}
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h)
    (hcov : ∀ m n : ℤ, @inner ℝ _ _ (ζbar m) (ζbar n) = intervalAvgAutocov C h (m - n))
    (n : ℤ) :
    ‖(-(κ / h)) • deployedFilterState ζbar κ h n + ζbar n‖ ^ 2 =
      deployedTrackingResidual C κ h := by
  let f : ℕ → Lp ℝ 2 P := fun j ↦ (1 - κ) ^ j • ζbar (n - 1 - j)
  let S : Lp ℝ 2 P := ∑' j : ℕ, f j
  have hS : HasSum f S := (summable_deployedFilterTerm hC hκ hh hcov n).hasSum
  rw [norm_add_sq_real, deployedTrackingResidual_def]
  have h1 : ‖(-(κ / h)) • deployedFilterState ζbar κ h n‖ ^ 2 = deployedControlPower C κ h := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
      deployedFilterState_norm_sq_eq hC hκ hh hcov n, deployedControlPower_def]
  have h3 : ‖ζbar n‖ ^ 2 = intervalAvgAutocov C h 0 := by
    rw [← real_inner_self_eq_norm_sq, hcov n n, sub_self]
  have h2 :
      @inner ℝ _ _ ((-(κ / h)) • deployedFilterState ζbar κ h n) (ζbar n) =
        -κ * ∑' j : ℕ, (1 - κ) ^ j * intervalAvgAutocov C h (j + 1) := by
    rw [deployedFilterState_def, inner_smul_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    rw [← mul_assoc, show -(κ / h) * h = -κ by field_simp [hh.ne']]
    congr 1
    rw [← (hasSum_inner_left_lp hS (ζbar n)).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    dsimp [f]
    rw [inner_smul_left, hcov, show n - 1 - (j : ℤ) - n = -((j : ℤ) + 1) by ring,
      intervalAvgAutocov_neg hC.even]
    simp
  rw [h1, h2, h3]; ring

/-! ### 5. Exact Finite-`h` Formula and First-Order Expansion for Exponential Autocovariance -/

/-- For `0 ≤ C₀` and `0 ≤ γ`, `expAutocov C₀ γ` satisfies `IsMSContinuousAutocov`. -/
theorem isMSContinuousAutocov_expAutocov {C₀ γ : ℝ} (hC₀ : 0 ≤ C₀) (hγ : 0 ≤ γ) :
    IsMSContinuousAutocov (expAutocov C₀ γ) where
  nonneg_zero := by simpa using hC₀
  even := expAutocov_neg C₀ γ
  abs_le_zero τ := by
    rw [expAutocov_zero, expAutocov_def, abs_mul, abs_of_nonneg hC₀, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right hC₀
      (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hγ (abs_nonneg τ)]))
  continuous_autocov := by
    rw [show expAutocov C₀ γ = fun τ : ℝ ↦ C₀ * Real.exp (-γ * |τ|) by
      ext τ; exact expAutocov_def C₀ γ τ]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))

/-- Zero-lag interval-average variance `\bar{R}(0) = C₀ · 2(γh - 1 + e^{-γh}) / (γh)^2`. -/
noncomputable def expIntervalVarZero (C₀ γ h : ℝ) : ℝ :=
  C₀ * (2 * (γ * h - 1 + Real.exp (-γ * h))) / (γ * h) ^ 2

theorem expIntervalVarZero_def (C₀ γ h : ℝ) :
    expIntervalVarZero C₀ γ h = C₀ * (2 * (γ * h - 1 + Real.exp (-γ * h))) / (γ * h) ^ 2 := rfl

/-- Shape factor `φ(γh) = (2 cosh(γh) - 2) / (γh)^2`. -/
noncomputable def expPhiFactor (γ h : ℝ) : ℝ := (2 * Real.cosh (γ * h) - 2) / (γ * h) ^ 2

theorem expPhiFactor_def (γ h : ℝ) :
    expPhiFactor γ h = (2 * Real.cosh (γ * h) - 2) / (γ * h) ^ 2 := rfl

/-- Positive-lag interval-average covariance `\bar{R}(m) = C₀ φ(γh) e^{-m γh}` (`m ≥ 1`). -/
noncomputable def expIntervalCovPos (C₀ γ h : ℝ) (m : ℕ) : ℝ :=
  C₀ * expPhiFactor γ h * (Real.exp (-γ * h)) ^ m

theorem expIntervalCovPos_def (C₀ γ h : ℝ) (m : ℕ) :
    expIntervalCovPos C₀ γ h m = C₀ * expPhiFactor γ h * (Real.exp (-γ * h)) ^ m := rfl

/-- Two-sided interval-average covariance sequence `\bar{R}(m)` (`m : ℤ`) for `expAutocov`. -/
noncomputable def expIntervalCov (C₀ γ h : ℝ) (m : ℤ) : ℝ :=
  if m = 0 then expIntervalVarZero C₀ γ h else expIntervalCovPos C₀ γ h m.natAbs

theorem expIntervalCov_def (C₀ γ h : ℝ) (m : ℤ) :
    expIntervalCov C₀ γ h m =
      if m = 0 then expIntervalVarZero C₀ γ h else expIntervalCovPos C₀ γ h m.natAbs := rfl

@[simp]
theorem expIntervalCov_zero (C₀ γ h : ℝ) :
    expIntervalCov C₀ γ h 0 = expIntervalVarZero C₀ γ h := by simp [expIntervalCov_def]

@[simp]
theorem expIntervalCov_neg (C₀ γ h : ℝ) (m : ℤ) :
    expIntervalCov C₀ γ h (-m) = expIntervalCov C₀ γ h m := by simp [expIntervalCov_def]

private lemma integral_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ x in a..b, Real.exp (c * x)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (c * t) / c) (Real.exp (c * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using h1.exp.div_const c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b),
      sub_div]

private lemma intervalAvgAutocov_expAutocov_zero (C₀ : ℝ) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    intervalAvgAutocov (expAutocov C₀ γ) h 0 = expIntervalVarZero C₀ γ h := by
  rw [intervalAvgAutocov_def, expIntervalVarZero_def]
  have hγ_ne := hγ.ne'
  have hh_ne := hh.ne'
  have h_inner : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      (∫ s' in (0 : ℝ)..h, expAutocov C₀ γ ((0 : ℤ) * h + s - s')) =
        C₀ / γ * (2 - Real.exp (-γ * s) - Real.exp (-γ * h) * Real.exp (γ * s)) := by
    intro s hs
    rw [Set.uIcc_of_le hh.le, Set.mem_Icc] at hs
    have hcont : Continuous (fun s' : ℝ ↦ expAutocov C₀ γ ((0 : ℤ) * h + s - s')) := by
      simp_rw [expAutocov_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id))))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s h)]
    have h_left :
        (∫ s' in (0 : ℝ)..s, expAutocov C₀ γ ((0 : ℤ) * h + s - s')) =
          (C₀ * Real.exp (-γ * s)) * ((Real.exp (γ * s) - 1) / γ) := by
      have hcongr :
          (∫ s' in (0 : ℝ)..s, expAutocov C₀ γ ((0 : ℤ) * h + s - s')) =
            ∫ s' in (0 : ℝ)..s, (C₀ * Real.exp (-γ * s)) * Real.exp (γ * s') :=
        intervalIntegral.integral_congr fun s' hs' ↦ by
          rw [Set.uIcc_of_le hs.1, Set.mem_Icc] at hs'
          rw [expAutocov_def, show |((0 : ℤ) : ℝ) * h + s - s'| = s - s' by
              simp only [Int.cast_zero, zero_mul,
                zero_add]; exact abs_of_nonneg (by linarith [hs'.2]),
            show -γ * (s - s') = -γ * s + γ * s' by ring, Real.exp_add, mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_mul hγ_ne 0 s, mul_zero,
        Real.exp_zero]
    have h_right :
        (∫ s' in s..h, expAutocov C₀ γ ((0 : ℤ) * h + s - s')) =
          (C₀ * Real.exp (γ * s)) * ((Real.exp (-γ * h) - Real.exp (-γ * s)) / (-γ)) := by
      have hcongr :
          (∫ s' in s..h, expAutocov C₀ γ ((0 : ℤ) * h + s - s')) =
            ∫ s' in s..h, (C₀ * Real.exp (γ * s)) * Real.exp (-γ * s') :=
        intervalIntegral.integral_congr fun s' hs' ↦ by
          rw [Set.uIcc_of_le hs.2, Set.mem_Icc] at hs'
          rw [expAutocov_def, show |((0 : ℤ) : ℝ) * h + s - s'| = s' - s by
              simp only [Int.cast_zero, zero_mul, zero_add]
              rw [abs_of_nonpos (by linarith [hs'.1])]; ring,
            show -γ * (s' - s) = γ * s + -γ * s' by ring, Real.exp_add, mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_exp_mul (neg_ne_zero.mpr hγ_ne) s h]
    rw [h_left, h_right, show -γ * s = -(γ * s) by ring]
    have hc1 : Real.exp (-(γ * s)) * Real.exp (γ * s) = 1 := by rw [← Real.exp_add]; simp
    field_simp [hγ_ne]
    linear_combination 2 * C₀ * hc1
  rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const_mul]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hint_e1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-γ * s)) volume 0 h :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 h
  have hint_e2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-γ * h) * Real.exp (γ * s)) volume 0 h :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 h
  rw [intervalIntegral.integral_sub (hint_c.sub hint_e1) hint_e2,
    intervalIntegral.integral_sub hint_c hint_e1, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul (neg_ne_zero.mpr hγ_ne) 0 h, integral_exp_mul hγ_ne 0 h]
  simp only [mul_zero, Real.exp_zero]
  have hexp_cancel' : Real.exp (-(h * γ)) * Real.exp (h * γ) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hγ_ne, hh_ne]
  linear_combination -C₀ * hexp_cancel'

private lemma intervalAvgAutocov_expAutocov_succ (C₀ : ℝ) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (k : ℕ) :
    intervalAvgAutocov (expAutocov C₀ γ) h ((k + 1 : ℕ) : ℤ) =
      expIntervalCovPos C₀ γ h (k + 1) := by
  rw [intervalAvgAutocov_def, expIntervalCovPos_def, expPhiFactor_def]
  have hγ_ne := hγ.ne'
  have hh_ne := hh.ne'
  have h_inner : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      (∫ s' in (0 : ℝ)..h, expAutocov C₀ γ ((((k + 1 : ℕ) : ℤ) : ℝ) * h + s - s')) =
        (C₀ * Real.exp (-γ * (((k + 1 : ℕ) : ℝ) * h)) * ((Real.exp (γ * h) - 1) / γ)) *
          Real.exp (-γ * s) := fun s hs ↦ by
    rw [Set.uIcc_of_le hh.le, Set.mem_Icc] at hs
    have hcongr :
        (∫ s' in (0 : ℝ)..h, expAutocov C₀ γ ((((k + 1 : ℕ) : ℤ) : ℝ) * h + s - s')) =
          ∫ s' in (0 : ℝ)..h,
            (C₀ * Real.exp (-γ * (((k + 1 : ℕ) : ℝ) * h)) * Real.exp (-γ * s)) *
              Real.exp (γ * s') :=
      intervalIntegral.integral_congr fun s' hs' ↦ by
        rw [Set.uIcc_of_le hh.le, Set.mem_Icc] at hs'
        have hnonneg : 0 ≤ (((k + 1 : ℕ) : ℤ) : ℝ) * h + s - s' := by
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hmh : h ≤ (((k + 1 : ℕ) : ℤ) : ℝ) * h := by
            simpa using mul_le_mul_of_nonneg_right hk hh.le
          linarith [hs.1, hs'.2]
        rw [expAutocov_def, abs_of_nonneg hnonneg,
          show -γ * ((((k + 1 : ℕ) : ℤ) : ℝ) * h + s - s') =
              (-γ * (((k + 1 : ℕ) : ℝ) * h) + -γ * s) + γ * s' by push_cast; ring,
          Real.exp_add, Real.exp_add]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_mul hγ_ne 0 h, mul_zero,
      Real.exp_zero]
    ring
  rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const_mul,
    integral_exp_mul (neg_ne_zero.mpr hγ_ne) 0 h, mul_zero, Real.exp_zero]
  have hpow : Real.exp (-γ * (((k + 1 : ℕ) : ℝ) * h)) = (Real.exp (-γ * h)) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_cancel : Real.exp (h * γ) * Real.exp (-(h * γ)) = 1 := by rw [← Real.exp_add]; simp
  rw [hpow, Real.cosh_eq]
  field_simp [hγ_ne, hh_ne]
  linear_combination -C₀ * hexp_cancel

/-- Exact evaluation of `intervalAvgAutocov (expAutocov C₀ γ) h m` for `γ > 0`, `h > 0`. -/
theorem intervalAvgAutocov_expAutocov_eq (C₀ : ℝ) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) (m : ℤ) :
    intervalAvgAutocov (expAutocov C₀ γ) h m = expIntervalCov C₀ γ h m := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · cases n with
    | zero => simpa using intervalAvgAutocov_expAutocov_zero C₀ hγ hh
    | succ k =>
      rw [expIntervalCov_def, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast]
      exact intervalAvgAutocov_expAutocov_succ C₀ hγ hh k
  · rw [intervalAvgAutocov_neg (expAutocov_neg C₀ γ), expIntervalCov_neg]
    cases n with
    | zero => simpa using intervalAvgAutocov_expAutocov_zero C₀ hγ hh
    | succ k =>
      rw [expIntervalCov_def, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast]
      exact intervalAvgAutocov_expAutocov_succ C₀ hγ hh k

/-- Closed-form stationary second moment `m₂(h)` for `expAutocov` (`\eqref{eq:m2closed}`). -/
noncomputable def expClosedSecondMoment (C₀ γ κ h : ℝ) : ℝ :=
  h ^ 2 *
    (expIntervalVarZero C₀ γ h / (1 - (1 - κ) ^ 2) +
      2 * expPhiFactor γ h * C₀ * (1 - κ) * Real.exp (-γ * h) /
        ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h))))

theorem expClosedSecondMoment_def (C₀ γ κ h : ℝ) :
    expClosedSecondMoment C₀ γ κ h =
      h ^ 2 *
        (expIntervalVarZero C₀ γ h / (1 - (1 - κ) ^ 2) +
          2 * expPhiFactor γ h * C₀ * (1 - κ) * Real.exp (-γ * h) /
            ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-γ * h)))) := rfl

/-- Closed-form deployed cost `J(κ / h; h)` for `expAutocov` (`\eqref{eq:m2closed}`). -/
noncomputable def expClosedCost (C₀ γ q r κ h : ℝ) : ℝ :=
  q * (expClosedSecondMoment C₀ γ κ h * (1 - κ + κ ^ 2 / 3) + C₀ * h ^ 2 / 3) +
    r * (κ / h) ^ 2 * expClosedSecondMoment C₀ γ κ h

theorem expClosedCost_def (C₀ γ q r κ h : ℝ) :
    expClosedCost C₀ γ q r κ h =
      q * (expClosedSecondMoment C₀ γ κ h * (1 - κ + κ ^ 2 / 3) + C₀ * h ^ 2 / 3) +
        r * (κ / h) ^ 2 * expClosedSecondMoment C₀ γ κ h := rfl

/-- Exact summation `\sum_{m ∈ ℤ} w_m(κ) expIntervalCov C₀ γ h m = expClosedSecondMoment / h^2`. -/
theorem tsum_expIntervalCov_eq_expClosedSecondMoment (C₀ : ℝ) {γ κ h : ℝ} (hγ : 0 < γ)
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h) :
    (∑' m : ℤ, latticeWeight κ m * expIntervalCov C₀ γ h m) =
      expClosedSecondMoment C₀ γ κ h / h ^ 2 := by
  let a : ℝ := 1 - κ
  let b : ℝ := Real.exp (-γ * h)
  have ha := abs_one_sub_loopGain_lt_one_iff.mpr hκ
  have hb_lt : b < 1 := by dsimp [b]; rw [Real.exp_lt_one_iff]; linarith [mul_pos hγ hh]
  have hab : |a * b| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hb_lt.le (abs_nonneg a)).trans_lt (by simpa using ha)
  let c : ℝ := expPhiFactor γ h * C₀ * a * b / (1 - a ^ 2)
  have h_pos_eq :
      (fun n : ℕ ↦ latticeWeight κ ((n : ℤ) + 1) * expIntervalCov C₀ γ h ((n : ℤ) + 1)) =
        (fun n : ℕ ↦ c * (a * b) ^ n) := by
    ext n
    have hne : ((n : ℤ) + 1) ≠ 0 := by omega
    have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [latticeWeight_def, expIntervalCov_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne),
      habs, expIntervalCovPos_def]
    dsimp [c, a, b]
    rw [pow_succ', pow_succ', mul_pow]
    ring
  have h_pos_hasSum :
      HasSum (fun n : ℕ ↦ latticeWeight κ ((n : ℤ) + 1) * expIntervalCov C₀ γ h ((n : ℤ) + 1))
        (c * (1 - a * b)⁻¹) := by
    rw [h_pos_eq]; exact (hasSum_geometric_of_abs_lt_one hab).mul_left c
  have h_neg_hasSum :
      HasSum (fun n : ℕ ↦ latticeWeight κ (-((n : ℤ) + 1)) * expIntervalCov C₀ γ h (-((n : ℤ) + 1)))
        (c * (1 - a * b)⁻¹) := by
    simpa only [latticeWeight_neg, expIntervalCov_neg] using h_pos_hasSum
  have h_total := HasSum.of_add_one_of_neg_add_one
    (f := fun m : ℤ ↦ latticeWeight κ m * expIntervalCov C₀ γ h m) h_pos_hasSum h_neg_hasSum
  rw [h_total.tsum_eq, expClosedSecondMoment_def, mul_div_cancel_left₀ _ (pow_ne_zero 2 hh.ne'),
    latticeWeight_zero, expIntervalCov_zero]
  dsimp [c, a, b]; rw [← div_eq_mul_inv, div_div]; ring

/-- Exact closed-form evaluation of `latticeCovSum` for `expAutocov`. -/
theorem latticeCovSum_expAutocov_eq (C₀ : ℝ) {γ κ h : ℝ} (hγ : 0 < γ)
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h) :
    latticeCovSum (expAutocov C₀ γ) κ h = expClosedSecondMoment C₀ γ κ h / h ^ 2 := by
  simp_rw [latticeCovSum_def, intervalAvgAutocov_expAutocov_eq C₀ hγ hh]
  exact tsum_expIntervalCov_eq_expClosedSecondMoment C₀ hγ hκ hh

/-- Exact closed-form evaluation of `deployedSecondMoment` for `expAutocov`
(`\eqref{eq:m2closed}`). -/
theorem deployedSecondMoment_expAutocov_eq (C₀ : ℝ) {γ κ h : ℝ} (hγ : 0 < γ)
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h) :
    deployedSecondMoment (expAutocov C₀ γ) κ h = expClosedSecondMoment C₀ γ κ h := by
  rw [deployedSecondMoment_def, latticeCovSum_expAutocov_eq C₀ hγ hκ hh]; field_simp [hh.ne']

/-- Exact closed-form evaluation of `deployedCost` for `expAutocov` (`\eqref{eq:m2closed}`). -/
theorem deployedCost_expAutocov_eq (C₀ : ℝ) {γ : ℝ} (q r : ℝ) {κ h : ℝ} (hγ : 0 < γ)
    (hκ : κ ∈ Set.Ioo 0 2) (hh : 0 < h) :
    deployedCost (expAutocov C₀ γ) q r κ h = expClosedCost C₀ γ q r κ h := by
  rw [deployedCost_def, deployedControlPower_def,
    deployedSecondMoment_expAutocov_eq C₀ hγ hκ hh, expAutocov_zero, expClosedCost_def]
  ring

private lemma abs_exp_sub_cubic_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)| ≤ |x| ^ 4 := by
  have hb := Real.exp_bound hx (n := 4) (by decide)
  rw [show (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  have hcoeff : ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤ 1 := by
    norm_num [Nat.factorial]
  have hmul : |x| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤ |x| ^ 4 * 1 :=
    mul_le_mul_of_nonneg_left hcoeff (by positivity)
  simpa using hb.trans hmul

private lemma tendsto_exp_neg_zero_right :
    Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] 0) (𝓝 1) := by
  have hcomp : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝 (0 : ℝ)) (𝓝 (Real.exp (-0))) :=
    Real.continuous_exp.continuousAt.tendsto.comp continuous_neg.continuousAt.tendsto
  simpa using hcomp.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_mul_exp_neg (κ : ℝ) :
    Tendsto (fun u : ℝ ↦ 1 - (1 - κ) * Real.exp (-u)) (𝓝[>] 0) (𝓝 κ) := by
  have hsub :
      Tendsto (fun u : ℝ ↦ (1 : ℝ) - (1 - κ) * Real.exp (-u)) (𝓝[>] 0)
        (𝓝 (1 - (1 - κ) * 1)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_exp_neg_zero_right)
  simpa [sub_sub_cancel] using hsub

private lemma tendsto_one_of_slope {f : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun u : ℝ ↦ (f u - 1) / u) (𝓝[>] 0) (𝓝 L)) :
    Tendsto f (𝓝[>] 0) (𝓝 1) := by
  have h_add :
      Tendsto (fun u : ℝ ↦ (f u - 1) / u * u + 1) (𝓝[>] 0) (𝓝 (L * 0 + 1)) :=
    (hf.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
  simp only [mul_zero, zero_add] at h_add
  refine h_add.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  field_simp [hu.ne']; ring

private lemma tendsto_exp_zero_lag_slope :
    Tendsto (fun u : ℝ ↦ (2 * (u - 1 + Real.exp (-u)) / u ^ 2 - 1) / u)
      (𝓝[>] 0) (𝓝 (-1 / 3)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_const_mul_zero_right 2)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u _ hu
  have hu_pos := hu.1
  have h_exp := abs_exp_sub_cubic_le (x := -u) (by rw [abs_neg, abs_of_pos hu_pos]; exact hu.2.le)
  rw [abs_neg, abs_of_pos hu_pos] at h_exp
  have h_alg :
      (2 * (u - 1 + Real.exp (-u)) / u ^ 2 - 1) / u - (-1 / 3) =
        2 * (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6)) / u ^ 3 := by
    field_simp [hu_pos.ne']; ring
  rw [Real.norm_eq_abs, h_alg, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos (pow_pos hu_pos 3)]
  calc
    2 * |Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2 + (-u) ^ 3 / 6)| / u ^ 3 ≤ 2 * u ^ 4 / u ^ 3 := by
      gcongr
    _ = 2 * u := by field_simp [hu_pos.ne']

private lemma tendsto_cosh_phi_slope :
    Tendsto (fun u : ℝ ↦ ((2 * Real.cosh u - 2) / u ^ 2 - 1) / u) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_mul_zero_right 2)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u _ hu
  have hu_pos := hu.1
  have hu_abs : |u| ≤ 1 := by rw [abs_of_pos hu_pos]; exact hu.2.le
  have h_pos := abs_exp_sub_cubic_le hu_abs
  have h_neg := abs_exp_sub_cubic_le (x := -u) (by simpa using hu_abs)
  rw [abs_neg] at h_neg; rw [abs_of_pos hu_pos] at h_pos h_neg
  have h_alg :
      ((2 * Real.cosh u - 2) / u ^ 2 - 1) / u =
        ((Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) +
          (Real.exp (-u) - (1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6))) / u ^ 3 := by
    rw [Real.cosh_eq]; field_simp [hu_pos.ne']; ring
  rw [Real.norm_eq_abs, h_alg, abs_div, abs_of_pos (pow_pos hu_pos 3)]
  calc
    |(Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) +
        (Real.exp (-u) - (1 + -u + (-u) ^ 2 / 2 + (-u) ^ 3 / 6))| / u ^ 3
      ≤ (u ^ 4 + u ^ 4) / u ^ 3 :=
        div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h_pos h_neg)) (by positivity)
    _ = 2 * u := by field_simp [hu_pos.ne']; ring

private lemma tendsto_exp_neg_slope :
    Tendsto (fun u : ℝ ↦ (Real.exp (-u) - 1) / u) (𝓝[>] 0) (𝓝 (-1)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u _ hu
  have hu_pos := hu.1
  have hb := Real.abs_exp_sub_one_sub_id_le (x :=
    -u) (by rw [abs_neg, abs_of_pos hu_pos]; exact hu.2.le)
  rw [Real.norm_eq_abs, show (Real.exp (-u) - 1) / u - (-1) = (Real.exp (-u) - 1 - (-u)) / u by
      field_simp [hu_pos.ne'], abs_div, abs_of_pos hu_pos]
  calc
    |Real.exp (-u) - 1 - -u| / u ≤ (-u) ^ 2 / u := div_le_div_of_nonneg_right hb hu_pos.le
    _ = u := by field_simp [hu_pos.ne']

private lemma exp_ctrl_slope_decomp {F P B u κ : ℝ} (hu : u ≠ 0) (hκ : κ ≠ 0)
    (h2κ : 2 - κ ≠ 0) (hden : 1 - (1 - κ) * B ≠ 0) :
    (κ ^ 2 * (F / (1 - (1 - κ) ^ 2) +
        2 * P * (1 - κ) * B / ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * B))) - 1) / u =
      (κ / (2 - κ)) * ((F - 1) / u + 2 * (1 - κ) * B / (1 - (1 - κ) * B) * ((P - 1) / u) +
        2 * (1 - κ) * ((B - 1) / u) / ((1 - (1 - κ) * B) * κ)) := by
  rw [show 1 - (1 - κ) ^ 2 = κ * (2 - κ) by ring]; field_simp [hu, hκ, h2κ, hden]; ring

private lemma tendsto_exp_ctrl_slope_unit {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto
      (fun u : ℝ ↦
        (κ ^ 2 *
            ((2 * (u - 1 + Real.exp (-u)) / u ^ 2) / (1 - (1 - κ) ^ 2) +
              2 * ((2 * Real.cosh u - 2) / u ^ 2) * (1 - κ) * Real.exp (-u) /
                ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-u)))) - 1) / u)
      (𝓝[>] 0) (𝓝 (-(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ)))) := by
  have hκ_pos := hκ.1
  have h2κ_pos : 0 < 2 - κ := sub_pos.mpr hκ.2
  have h_denom_b := tendsto_one_sub_mul_exp_neg κ
  have h_rhs :
      Tendsto
        (fun u : ℝ ↦
          (κ / (2 - κ)) *
            (((2 * (u - 1 + Real.exp (-u)) / u ^ 2) - 1) / u +
              2 * (1 - κ) * Real.exp (-u) / (1 - (1 - κ) * Real.exp (-u)) *
                (((2 * Real.cosh u - 2) / u ^ 2 - 1) / u) +
              2 * (1 - κ) * ((Real.exp (-u) - 1) / u) / ((1 - (1 - κ) * Real.exp (-u)) * κ)))
        (𝓝[>] 0)
        (𝓝 ((κ / (2 - κ)) * (-1 / 3 + 2 * (1 - κ) * 1 / κ * 0 +
          2 * (1 - κ) * (-1) / (κ * κ)))) := by
    refine tendsto_const_nhds.mul ((tendsto_exp_zero_lag_slope.add ?_).add ?_)
    · exact ((tendsto_const_nhds.mul tendsto_exp_neg_zero_right).div h_denom_b hκ_pos.ne').mul
        tendsto_cosh_phi_slope
    · exact (tendsto_const_nhds.mul tendsto_exp_neg_slope).div (h_denom_b.mul tendsto_const_nhds)
        (mul_ne_zero hκ_pos.ne' hκ_pos.ne')
  rw [show (κ / (2 - κ)) * (-1 / 3 + 2 * (1 - κ) * 1 / κ * 0 + 2 * (1 - κ) * (-1) / (κ * κ)) =
      -(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ)) by
    field_simp [hκ_pos.ne', h2κ_pos.ne']; ring] at h_rhs
  refine h_rhs.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h_denom_b.eventually_ne hκ_pos.ne'] with u hu hden
  exact (exp_ctrl_slope_decomp hu.ne' hκ_pos.ne' h2κ_pos.ne' hden).symm

/-- Exact first-order `γ h` expansion of `expClosedCost`
(`\eqref{eq:m2closed}`, `\eqref{eq:Jcorrection}`). -/
theorem tendsto_expClosedCost_firstOrder_correction {C₀ γ r : ℝ} (hC₀ : 0 < C₀) (hγ : 0 < γ)
    (hr : 0 < r) (q : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ (expClosedCost C₀ γ q r κ h / (r * C₀) - 1) / (γ * h)) (𝓝[>] 0)
      (𝓝 (-(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ)))) := by
  have hu_tendsto : Tendsto (fun h : ℝ ↦ γ * h) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_mul_zero_right γ,
      by filter_upwards [self_mem_nhdsWithin] with h hh; exact mul_pos hγ hh⟩
  have hκ_pos := hκ.1
  have hd_pos := one_sub_one_sub_sq_pos hκ
  have h_ctrl := (tendsto_exp_ctrl_slope_unit hκ).comp hu_tendsto
  let cov : ℝ → ℝ := fun u ↦
    (2 * (u - 1 + Real.exp (-u)) / u ^ 2) / (1 - (1 - κ) ^ 2) +
      2 * ((2 * Real.cosh u - 2) / u ^ 2) * (1 - κ) * Real.exp (-u) /
        ((1 - (1 - κ) ^ 2) * (1 - (1 - κ) * Real.exp (-u)))
  let cov₀ : ℝ := 1 / (1 - (1 - κ) ^ 2) + 2 * 1 * (1 - κ) * 1 / ((1 - (1 - κ) ^ 2) * κ)
  have h_cov_unit : Tendsto cov (𝓝[>] 0) (𝓝 cov₀) :=
    ((tendsto_one_of_slope tendsto_exp_zero_lag_slope).div_const _).add
      ((((tendsto_const_nhds.mul (tendsto_one_of_slope tendsto_cosh_phi_slope)).mul
        tendsto_const_nhds).mul tendsto_exp_neg_zero_right).div
        (tendsto_const_nhds.mul (tendsto_one_sub_mul_exp_neg κ))
          (mul_ne_zero hd_pos.ne' hκ_pos.ne'))
  have h_state :
      Tendsto (fun h : ℝ ↦ h * (q / (r * γ)) * (cov (γ * h) * (1 - κ + κ ^ 2 / 3) + 1 / 3))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).mul
      (((h_cov_unit.comp hu_tendsto).mul tendsto_const_nhds).add tendsto_const_nhds)
  have h_sum := h_state.add h_ctrl
  rw [zero_add] at h_sum
  refine h_sum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  dsimp [Function.comp, cov]
  rw [expClosedCost_def, expClosedSecondMoment_def, expIntervalVarZero_def, expPhiFactor_def,
    show -γ * h = -(γ * h) by ring]
  field_simp [hh.ne', hγ.ne', hr.ne', hC₀.ne']; ring

/-- The exact first-order `γ h` coefficient agrees with `\eqref{eq:Jcorrection}` iff `κ = 1`. -/
theorem expClosedCost_firstOrder_coeff_eq_paper_iff {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    -(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ)) =
        -(2 * (1 - κ) / (κ * (2 - κ))) - 1 / 3 ↔ κ = 1 := by
  have h2κ : 2 - κ ≠ 0 := (sub_pos.mpr hκ.2).ne'
  constructor
  · intro h
    have h1 : κ / (3 * (2 - κ)) = 1 / 3 := by linarith
    have h3 := (div_eq_div_iff (mul_ne_zero three_ne_zero h2κ) three_ne_zero).mp h1
    linarith
  · rintro rfl; norm_num

end Papers.arxiv_2608_07228
