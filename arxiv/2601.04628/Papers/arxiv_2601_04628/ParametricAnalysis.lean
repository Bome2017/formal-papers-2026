module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah,
"An HHT-alpha-based finite element framework for wave propagation in constitutively
nonlinear elastic materials", arXiv:2601.04628v1 (2026), https://arxiv.org/abs/2601.04628.
Original paper copyright (c) 2026 S. M. Mallikarjunaiah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.SemidiscreteWave
public import Papers.arxiv_2601_04628.ScalarConstitutive

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive $hp$-Refinement, Kinematic Reconstruction, Convergence, and Parametric Wave Dynamics

This module formalizes the computational adaptivity logic, post-processing kinematic reconstruction,
method-of-manufactured-solutions (MMS) spatial and temporal second-order accuracy analysis, and
parametric nonlinear wave propagation study from Section 4 of `arXiv:2601.04628v1`:

* **Adaptive $hp$-refinement polynomial degree distribution**
  (`adaptivePolyDegree`): symmetric three-zone polynomial order map assigning
  cubic elements ($Q_3$) in the central shock region $|x - L / 2| < L / 5$, quadratic elements
  ($Q_2$) in the transition zones $L / 5 \le |x - L / 2| < 2 L / 5$, and linear elements ($Q_1$) in
  the far-field boundary zones, with symmetry, radial antitonicity, and unit-interval zone lemmas.
* **Post-processing kinematic reconstruction and composite-trapezoidal convergence**
  (`reconstructedDisplacement`, `reconstructedVelocity`,
  `trapezoidalProfile`): spatial recovery of displacement and particle velocity
  from stress and stress rate, spatial and Leibniz temporal compatibility, momentum-balance
  consistency $\rho \partial_{tt} u_{\mathrm{rec}}(x, t) = \partial_x \sigma(x, t)$ under zero left
  stress gradient, exact affine reproduction, and quantitative $O(\Delta x^2)$ quadrature accuracy.
* **Method of manufactured solutions and second-order spatial/temporal accuracy**
  (`manufacturedStress`, `manufacturedForcing`,
  `hhtTruncationDefect`, `hhtShiftedTruncationDefect`): exact
  strong-form nonlinear PDE identities at $(\rho, a, b) = (1, 2, 1)$, uniform-mesh $O(h^2)$ $P_1$
  interpolation, orthogonal projection, and semidiscrete wave propagator bounds, and $O(\Delta t^2)$
  local truncation consistency of the repaired three-step HHT-$\alpha$ integrator on $[-1/3, 0]$.
* **Parametric wave-speed steepening and exponent threshold filtering**
  (`dAlembertStress`): d'Alembert linear-baseline ($b = 0$) wave propagation and leftward
  pulse translation, strict amplitude and $b$-monotonicity, genuine nonlinearity $c'(\sigma) > 0$
  for $\sigma > 0$, power-law strain and compliance deviation bounds, sub-threshold
  ($b |\sigma| < 1$) asymptotic linearization as $a \to \infty$, and small-strain
  ($\sigma = 1 / 50$) benchmark chains.

## Main declarations

* `adaptivePolyDegree`, `adaptivePolyDegree_def`,
  `adaptivePolyDegree_apply`, `one_le_adaptivePolyDegree`,
  `adaptivePolyDegree_le_three`, `adaptivePolyDegree_symm`,
  `adaptivePolyDegree_antitone_dist`,
  `adaptivePolyDegree_unit_shock`,
  `adaptivePolyDegree_unit_transition`,
  `adaptivePolyDegree_unit_farField`
* `reconstructedDisplacement`, `reconstructedDisplacement_def`,
  `reconstructedDisplacement_apply`,
  `reconstructedDisplacement_zero`,
  `reconstructedVelocity`, `reconstructedVelocity_def`,
  `reconstructedVelocity_apply`, `reconstructedVelocity_zero`,
  `hasDerivAt_reconstructedDisplacement`,
  `hasDerivAt_reconstructedVelocity`,
  `hasDerivAt_time_reconstructedDisplacement`,
  `reconstructedDisplacement_momentum_balance`,
  `trapezoidalProfile`, `trapezoidalProfile_zero`,
  `trapezoidalProfile_succ`, `trapezoidalProfile_eq_sum`,
  `trapezoidalProfile_affine`, `trapezoidalProfile_affine_mesh`,
  `abs_trapezoidalProfile_sub_integral_le`
* `manufacturedStress`, `manufacturedStress_def`,
  `manufacturedStress_apply`, `manufacturedStress_zero_left`,
  `manufacturedStress_one_left`, `contDiff_manufacturedStress`,
  `manufacturedForcing`, `manufacturedForcing_def`,
  `manufacturedForcing_apply`,
  `manufacturedStress_strong_form_expanded`,
  `manufacturedStress_strong_form`,
  `sqrt_intervalIntegral_manufacturedStress_sub_globalP1Interp_sq_le`,
  `norm_manufacturedStress_sub_unitP1Proj_le`,
  `norm_unitP1_discreteSin_sub_spectralSin_hsq`,
  `norm_unitP1_manufacturedMode_wave_le`,
  `hhtShiftedTruncationDefect`,
  `hhtShiftedTruncationDefect_def`,
  `hhtShiftedTruncationDefect_apply`,
  `hhtTruncationDefect`, `hhtTruncationDefect_def`,
  `hhtTruncationDefect_apply`,
  `abs_hhtShiftedTruncationDefect_le`,
  `abs_hhtTruncationDefect_le`,
  `abs_hhtTruncationDefect_benchmark_le`
* `dAlembertStress`, `dAlembertStress_def`,
  `dAlembertStress_apply`, `dAlembertStress_solves_linear_wave`,
  `stressWaveSpeed_linear_benchmark`, `dAlembertStress_leftward_translation`,
  `stressWaveSpeed_lt_of_abs_lt`, `stressWaveSpeed_strictMonoOn_nonneg`,
  `hasDerivAt_stressWaveSpeed_pos`, `deriv_stressWaveSpeed_pos`,
  `stressWaveSpeed_lt_of_b_lt`, `stressWaveSpeed_benchmark_chain_b`,
  `abs_strainLimiting1D_sub_self_le`, `one_sub_tangentCompliance1D_bounds`,
  `tendsto_strainLimiting1D_atTop_a`, `tendsto_tangentCompliance1D_atTop_a`,
  `tendsto_stressWaveSpeed_atTop_a`,
  `stressWaveSpeed_lt_of_a_gt_subthreshold`,
  `stressWaveSpeed_small_strain_filter_benchmark`

## Source correspondence

* `WaveSLM-draft.tex` (`arXiv:2601.04628v1`):
  * Section 4.1 (`\label{sec:results}`, lines 540–615):
    `adaptivePolyDegree` and unit-domain $Q_1$/$Q_2$/$Q_3$ zone theorems.
  * Section 4.2 (`\label{alg:fem_solver}`, lines 617–674):
    `reconstructedDisplacement`, `reconstructedVelocity`,
    `reconstructedDisplacement_momentum_balance`,
    `trapezoidalProfile`, and
    `abs_trapezoidalProfile_sub_integral_le`.
  * Section 4.3 (`\label{tab:spatial}`, lines 676–734, with
    `\label{strong_form_general}`, and `\label{residual}`):
    `manufacturedStress`, `manufacturedForcing`, spatial $P_1$
    convergence bounds, and HHT-$\alpha$ second-order consistency bounds.
  * Sections 4.4–4.8 and Section 5 (`\label{fig:speed_lin}`, lines 737–1045):
    `dAlembertStress`, wave-speed steepening, and exponent threshold filter theorems.

## Formalization Notes

* **Sign convention in the HHT-$\alpha$ stiffness shift** (`\label{residual}`, Eq. (39), line 493,
  and Eqs. (38), (41), (44), lines 489, 504, and 521): with $\alpha \in [-1/3, 0]$,
  $\beta = (1 - \alpha)^2 / 4$, and $\gamma = 1 / 2 - \alpha$ in Eq. (38) (line 489), second-order
  $O(\Delta t^2)$ temporal consistency requires the standard Hilber–Hughes–Taylor stiffness shift
  $(1 + \alpha)\mathbf{K}\boldsymbol{\Sigma}_{n+1} - \alpha \mathbf{K}\boldsymbol{\Sigma}_n$
  (matching $t_{n+1} + \alpha \Delta t$), rather than
  $(1 - \alpha)\mathbf{K}\boldsymbol{\Sigma}_{n+1} + \alpha \mathbf{K}\boldsymbol{\Sigma}_n$ (which
  corresponds to $\alpha_f = -\alpha \in [0, 1/3]$ with $\gamma = 1/2 + \alpha_f$). Section 4.3.2
  (`\label{tab:temporal}`, $\alpha = -0.05$) is formalized using the consistent $(1 + \alpha)$
  weighting so that the first-order $\Delta t$ truncation moment cancels identically.
-/

public section

namespace Papers.arxiv_2601_04628

open NumericalAnalysis

/-! ### 1. Adaptive $hp$-Refinement Polynomial Degree Distribution -/

/-- Spatially adaptive finite element polynomial degree distribution on `[0, L]` based on distance
from the midpoint `L / 2`: cubic order `3` where `|x - L / 2| < (1 / 5) * L`, quadratic order `2`
where `(1 / 5) * L ≤ |x - L / 2| < (2 / 5) * L`, and linear order `1` otherwise. -/
noncomputable def adaptivePolyDegree (L x : ℝ) : ℕ :=
  if |x - L / 2| < (1 / 5 : ℝ) * L then 3
  else if |x - L / 2| < (2 / 5 : ℝ) * L then 2
  else 1

/-- Function-level unfolding of `adaptivePolyDegree`. -/
theorem adaptivePolyDegree_def (L : ℝ) :
    adaptivePolyDegree L = fun x ↦
      if |x - L / 2| < (1 / 5 : ℝ) * L then 3
      else if |x - L / 2| < (2 / 5 : ℝ) * L then 2 else 1 := by rfl

/-- Pointwise evaluation formula for `adaptivePolyDegree`. -/
@[grind =]
theorem adaptivePolyDegree_apply (L x : ℝ) :
    adaptivePolyDegree L x =
      if |x - L / 2| < (1 / 5 : ℝ) * L then 3
      else if |x - L / 2| < (2 / 5 : ℝ) * L then 2 else 1 := by rfl

/-- Every point receives polynomial degree at least `1`. -/
theorem one_le_adaptivePolyDegree (L x : ℝ) : 1 ≤ adaptivePolyDegree L x := by
  rw [adaptivePolyDegree_apply]; split_ifs <;> omega

/-- Every point receives polynomial degree at most `3`. -/
theorem adaptivePolyDegree_le_three (L x : ℝ) : adaptivePolyDegree L x ≤ 3 := by
  rw [adaptivePolyDegree_apply]; split_ifs <;> omega

/-- Reflection symmetry of `adaptivePolyDegree L` across the midpoint `L / 2`. -/
theorem adaptivePolyDegree_symm (L x : ℝ) :
    adaptivePolyDegree L (L - x) = adaptivePolyDegree L x := by
  rw [adaptivePolyDegree_apply, adaptivePolyDegree_apply,
    show L - x - L / 2 = -(x - L / 2) by ring, abs_neg]

/-- Radial antitonicity of `adaptivePolyDegree L`: points farther from the midpoint `L / 2` receive
no higher polynomial order than points closer to `L / 2`. -/
theorem adaptivePolyDegree_antitone_dist {L x₁ x₂ : ℝ} (h : |x₁ - L / 2| ≤ |x₂ - L / 2|) :
    adaptivePolyDegree L x₂ ≤ adaptivePolyDegree L x₁ := by
  rw [adaptivePolyDegree_apply, adaptivePolyDegree_apply]
  split_ifs <;> first | omega | linarith

/-- On the unit interval `L = 1`, the central shock region `(3 / 10, 7 / 10)` receives cubic degree
`3`. -/
theorem adaptivePolyDegree_unit_shock {x : ℝ} (hx : x ∈ Set.Ioo (3 / 10 : ℝ) (7 / 10)) :
    adaptivePolyDegree 1 x = 3 := by
  have hlt : |x - 1 / 2| < (1 / 5 : ℝ) * 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [adaptivePolyDegree_apply]
  split_ifs; rfl

/-- On the unit interval `L = 1`, the symmetric transition zones `(1 / 10, 3 / 10]` and
`[7 / 10, 9 / 10)` receive quadratic degree `2`. -/
theorem adaptivePolyDegree_unit_transition {x : ℝ}
    (hx : x ∈ Set.Ioc (1 / 10 : ℝ) (3 / 10) ∪ Set.Ico (7 / 10) (9 / 10)) :
    adaptivePolyDegree 1 x = 2 := by
  have hbounds : (1 / 5 : ℝ) * 1 ≤ |x - 1 / 2| ∧ |x - 1 / 2| < (2 / 5 : ℝ) * 1 := by
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  rw [adaptivePolyDegree_apply]
  split_ifs <;> linarith

/-- On the unit interval `L = 1`, the far-field boundary zones `[0, 1 / 10]` and `[9 / 10, 1]`
receive linear degree `1`. -/
theorem adaptivePolyDegree_unit_farField {x : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 10 : ℝ) ∪ Set.Icc (9 / 10) 1) :
    adaptivePolyDegree 1 x = 1 := by
  have hge : (2 / 5 : ℝ) * 1 ≤ |x - 1 / 2| := by
    rcases hx with ⟨_, hx2⟩ | ⟨hx1, _⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [adaptivePolyDegree_apply]
  split_ifs <;> linarith

/-! ### 2. Post-Processing Kinematic Reconstruction and Trapezoidal Quadrature -/

/-- Reconstructed displacement field `∫_{0}^{x} strainLimiting1D a b (σ y t) dy` obtained by spatial
integration of the constitutive strain along `[0, x]` with zero left-boundary displacement. -/
noncomputable def reconstructedDisplacement (a b : ℝ) (σ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, strainLimiting1D a b (σ y t)

/-- Function-level unfolding of `reconstructedDisplacement`. -/
theorem reconstructedDisplacement_def (a b : ℝ) (σ : ℝ → ℝ → ℝ) :
    reconstructedDisplacement a b σ =
      fun x t ↦ ∫ y in (0 : ℝ)..x, strainLimiting1D a b (σ y t) := by rfl

@[simp, grind =]
theorem reconstructedDisplacement_apply (a b : ℝ) (σ : ℝ → ℝ → ℝ) (x t : ℝ) :
    reconstructedDisplacement a b σ x t =
      ∫ y in (0 : ℝ)..x, strainLimiting1D a b (σ y t) := by rfl

/-- At the left endpoint `x = 0`, the reconstructed displacement vanishes identically. -/
@[grind =]
theorem reconstructedDisplacement_zero (a b : ℝ) (σ : ℝ → ℝ → ℝ) (t : ℝ) :
    reconstructedDisplacement a b σ 0 t = 0 := by simp

/-- Reconstructed particle velocity field `∫_{0}^{x} tangentCompliance1D a b (σ y t) * dσ y t dy`
obtained by spatial integration of the constitutive strain rate along `[0, x]`. -/
noncomputable def reconstructedVelocity (a b : ℝ) (σ dσ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, tangentCompliance1D a b (σ y t) * dσ y t

/-- Function-level unfolding of `reconstructedVelocity`. -/
theorem reconstructedVelocity_def (a b : ℝ) (σ dσ : ℝ → ℝ → ℝ) :
    reconstructedVelocity a b σ dσ =
      fun x t ↦ ∫ y in (0 : ℝ)..x, tangentCompliance1D a b (σ y t) * dσ y t := by rfl

@[simp, grind =]
theorem reconstructedVelocity_apply (a b : ℝ) (σ dσ : ℝ → ℝ → ℝ) (x t : ℝ) :
    reconstructedVelocity a b σ dσ x t =
      ∫ y in (0 : ℝ)..x, tangentCompliance1D a b (σ y t) * dσ y t := by rfl

/-- At the left endpoint `x = 0`, the reconstructed particle velocity vanishes identically. -/
@[grind =]
theorem reconstructedVelocity_zero (a b : ℝ) (σ dσ : ℝ → ℝ → ℝ) (t : ℝ) :
    reconstructedVelocity a b σ dσ 0 t = 0 := by simp

/-- Spatial kinematic compatibility of `reconstructedDisplacement`: for `0 < a`, `0 ≤ b`, and
continuous `y ↦ σ y t`, the spatial derivative of `reconstructedDisplacement a b σ · t` at `x`
recovers the constitutive strain `strainLimiting1D a b (σ x t)`. -/
theorem hasDerivAt_reconstructedDisplacement {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {σ : ℝ → ℝ → ℝ} {t : ℝ} (hσ : Continuous (fun y ↦ σ y t)) (x : ℝ) :
    HasDerivAt (fun z ↦ reconstructedDisplacement a b σ z t)
      (strainLimiting1D a b (σ x t)) x := by
  have hcont : Continuous (fun y ↦ strainLimiting1D a b (σ y t)) :=
    (contDiff_one_strainLimiting1D ha hb).continuous.comp hσ
  simpa only [reconstructedDisplacement_apply] using
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hcont.continuousAt

/-- Spatial kinematic compatibility of `reconstructedVelocity`: for `0 < a`, `0 ≤ b`, and continuous
`y ↦ σ y t` and `y ↦ dσ y t`, the spatial derivative of `reconstructedVelocity a b σ dσ · t` at `x`
recovers the strain rate `tangentCompliance1D a b (σ x t) * dσ x t`. -/
theorem hasDerivAt_reconstructedVelocity {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {σ dσ : ℝ → ℝ → ℝ} {t : ℝ} (hσ : Continuous (fun y ↦ σ y t))
    (hdσ : Continuous (fun y ↦ dσ y t)) (x : ℝ) :
    HasDerivAt (fun z ↦ reconstructedVelocity a b σ dσ z t)
      (tangentCompliance1D a b (σ x t) * dσ x t) x := by
  have hcont : Continuous (fun y ↦ tangentCompliance1D a b (σ y t) * dσ y t) :=
    ((continuous_tangentCompliance1D ha hb).comp hσ).mul hdσ
  simpa only [reconstructedVelocity_apply] using
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hcont.continuousAt

private lemma hasDerivAt_snd_of_contDiff_one {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y s : ℝ) :
    HasDerivAt (fun τ ↦ G (y, τ)) (fderiv ℝ G (y, s) (0, 1)) s :=
  (hG.differentiable one_ne_zero (y, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))

private lemma deriv_snd_eq_fderiv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y s : ℝ) :
    deriv (fun τ ↦ G (y, τ)) s = fderiv ℝ G (y, s) (0, 1) :=
  (hasDerivAt_snd_of_contDiff_one hG y s).deriv

private lemma hasDerivAt_intervalIntegral_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (x t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..x, G (y, s))
      (∫ y in (0 : ℝ)..x, deriv (fun s ↦ G (y, s)) t) t := by
  let sSet : Set ℝ := Set.Icc (t - 1) (t + 1)
  have hs : sSet ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  let G' : ℝ → ℝ → ℝ := fun s y ↦ deriv (fun τ ↦ G (y, τ)) s
  have hG'_eq : ∀ s y, G' s y = fderiv ℝ G (y, s) (0, 1) := fun s y ↦ deriv_snd_eq_fderiv hG y s
  have hG'_cont : Continuous (fun p : ℝ × ℝ ↦ G' p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ G' p.1 p.2) = fun p ↦ (fderiv ℝ G (p.2, p.1)) (0, 1) from
      funext fun p ↦ hG'_eq p.1 p.2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
      ((hG.continuous_fderiv one_ne_zero).comp continuous_swap)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t - 1) (b := t + 1) |>.prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := x))).exists_bound_of_continuousOn hG'_cont.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.of_forall fun s ↦
      (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hG.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 x)
    (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y hy s hs_mem ↦
      hM (s, y) ⟨hs_mem, Set.uIoc_subset_uIcc hy⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ s _ ↦ by
      rw [show G' s y = fderiv ℝ G (y, s) (0, 1) from hG'_eq s y]
      exact hasDerivAt_snd_of_contDiff_one hG y s)).2

/-- Temporal kinematic compatibility of `reconstructedDisplacement`: for `0 < a`, `0 ≤ b`, and a
jointly `C^1` stress field `σ`, differentiating `reconstructedDisplacement a b σ x` in time yields
`reconstructedVelocity a b σ (fun y s ↦ deriv (σ y) s) x t`. -/
theorem hasDerivAt_time_reconstructedDisplacement {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {σ : ℝ → ℝ → ℝ} (hσ : ContDiff ℝ 1 (Function.uncurry σ)) (x t : ℝ) :
    HasDerivAt (fun s ↦ reconstructedDisplacement a b σ x s)
      (reconstructedVelocity a b σ (fun y s ↦ deriv (σ y) s) x t) t := by
  let G : ℝ × ℝ → ℝ := fun p ↦ strainLimiting1D a b (σ p.1 p.2)
  have hG : ContDiff ℝ 1 G := (contDiff_one_strainLimiting1D ha hb).comp hσ
  have hd := hasDerivAt_intervalIntegral_snd hG x t
  have hchain : ∀ y : ℝ, deriv (fun s ↦ G (y, s)) t =
      tangentCompliance1D a b (σ y t) * deriv (σ y) t := fun y ↦ by
    have hc : ContDiff ℝ 1 (σ y) := hσ.comp (contDiff_const.prodMk contDiff_id)
    exact ((hasDerivAt_strainLimiting1D ha hb (σ y t)).comp t
      (hc.differentiable one_ne_zero t).hasDerivAt).deriv
  simpa only [reconstructedDisplacement_apply, reconstructedVelocity_apply, hchain] using hd

/-- Momentum-balance consistency of post-processing kinematic reconstruction: if `1 < a`, `0 ≤ b`,
`σ` is jointly `C^2`, `0 ≤ x`, `σ` satisfies the one-dimensional nonlinear stress wave equation
`∂_{xx} σ(y, t) = ρ * ∂_{tt} [strainLimiting1D a b (σ(y, t))]` on `[0, x]`, and `∂_x σ(0, t) = 0`,
then `ρ * ∂_{tt} u_rec(x, t) = ∂_x σ(x, t)`. -/
theorem reconstructedDisplacement_momentum_balance {ρ a b x t : ℝ} {σ : ℝ → ℝ → ℝ}
    (ha : 1 < a) (hb : 0 ≤ b) (hσ : ContDiff ℝ 2 (Function.uncurry σ)) (hx : 0 ≤ x)
    (hpde : ∀ y ∈ Set.Icc 0 x,
      deriv (deriv (fun z ↦ σ z t)) y =
        ρ * deriv (deriv (fun s ↦ strainLimiting1D a b (σ y s))) t)
    (hbc : deriv (fun z ↦ σ z t) 0 = 0) :
    ρ * deriv (deriv (fun s ↦ reconstructedDisplacement a b σ x s)) t =
      deriv (fun z ↦ σ z t) x := by
  let G : ℝ × ℝ → ℝ := fun p ↦ strainLimiting1D a b (σ p.1 p.2)
  have hG2 : ContDiff ℝ 2 G := (contDiff_two_strainLimiting1D ha hb).comp hσ
  have hG1 : ContDiff ℝ 1 G := hG2.of_le one_le_two
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ G (p.1, τ)) p.2
  have hG₁_c1 : ContDiff ℝ 1 G₁ := by
    rw [show G₁ = fun p ↦ (fderiv ℝ G p) (0, 1) from funext fun p ↦ deriv_snd_eq_fderiv hG1 p.1 p.2]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hG2.fderiv_right (m := 1) le_rfl)
  have hd1 : deriv (fun s ↦ reconstructedDisplacement a b σ x s) =
      fun s ↦ ∫ y in (0 : ℝ)..x, G₁ (y, s) :=
    funext fun s ↦ (hasDerivAt_intervalIntegral_snd hG1 x s).deriv
  have hd2 : deriv (deriv (fun s ↦ reconstructedDisplacement a b σ x s)) t =
      ∫ y in (0 : ℝ)..x, deriv (fun s ↦ G₁ (y, s)) t := by
    rw [hd1]; exact (hasDerivAt_intervalIntegral_snd hG₁_c1 x t).deriv
  have hσ_x : ContDiff ℝ 2 (fun z ↦ σ z t) := hσ.comp (contDiff_id.prodMk contDiff_const)
  have hftc : ∫ y in (0 : ℝ)..x, deriv (deriv (fun z ↦ σ z t)) y =
      deriv (fun z ↦ σ z t) x - deriv (fun z ↦ σ z t) 0 :=
    intervalIntegral.integral_deriv_eq_sub' (deriv (fun z ↦ σ z t)) rfl
      (fun y _ ↦ hσ_x.deriv'.differentiable one_ne_zero y)
      hσ_x.deriv'.continuous_deriv_one.continuousOn
  rw [hd2, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr fun y hy ↦ (hpde y (Set.uIcc_of_le hx ▸ hy)).symm,
    hftc, hbc, sub_zero]

/-- Discrete recursive composite-trapezoidal profile `u_0 = 0`,
`u_{i + 1} = u_i + (1 / 2) * (ε (i + 1) + ε i) * dx` integrating nodal samples across `dx`. -/
noncomputable def trapezoidalProfile (dx : ℝ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => trapezoidalProfile dx ε i + (1 / 2 : ℝ) * (ε (i + 1) + ε i) * dx

@[simp, grind =]
theorem trapezoidalProfile_zero (dx : ℝ) (ε : ℕ → ℝ) : trapezoidalProfile dx ε 0 = 0 := by rfl

@[simp, grind =]
theorem trapezoidalProfile_succ (dx : ℝ) (ε : ℕ → ℝ) (i : ℕ) :
    trapezoidalProfile dx ε (i + 1) =
      trapezoidalProfile dx ε i + (1 / 2 : ℝ) * (ε (i + 1) + ε i) * dx := by rfl

/-- Closed-form panel sum representation of `trapezoidalProfile`. -/
theorem trapezoidalProfile_eq_sum (dx : ℝ) (ε : ℕ → ℝ) (M : ℕ) :
    trapezoidalProfile dx ε M =
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * (ε (k + 1) + ε k) * dx := by
  induction M with
  | zero => simp
  | succ m ih => rw [trapezoidalProfile_succ, Finset.sum_range_succ, ih]

/-- Exactness of `trapezoidalProfile` on any affine profile `x ↦ c₀ + c₁ * x` sampled at
`i * dx`. -/
theorem trapezoidalProfile_affine (dx c₀ c₁ : ℝ) (M : ℕ) :
    trapezoidalProfile dx (fun i ↦ c₀ + c₁ * ((i : ℝ) * dx)) M =
      ∫ x in (0 : ℝ)..((M : ℝ) * dx), (c₀ + c₁ * x) := by
  have hprim : ∀ x : ℝ, HasDerivAt (fun t ↦ c₀ * t + (1 / 2 : ℝ) * c₁ * t ^ 2)
      (c₀ + c₁ * x) x := fun x ↦
    (((hasDerivAt_id' x).const_mul c₀).fun_add
      ((hasDerivAt_pow 2 x).const_mul ((1 / 2 : ℝ) * c₁))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  induction M with
  | zero => simp
  | succ m ih => rw [trapezoidalProfile_succ, ih]; push_cast; ring

/-- On a uniform partition of `[0, L]` with `0 < M` and `dx = L / M`, `trapezoidalProfile`
integrates every affine function `x ↦ c₀ + c₁ * x` exactly over `[0, L]`. -/
theorem trapezoidalProfile_affine_mesh {L : ℝ} {M : ℕ} (hM : 0 < M) (c₀ c₁ : ℝ) :
    trapezoidalProfile (L / M) (fun i ↦ c₀ + c₁ * ((i : ℝ) * (L / M))) M =
      ∫ x in (0 : ℝ)..L, (c₀ + c₁ * x) := by
  rw [trapezoidalProfile_affine, mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hM.ne')]

private lemma single_panel_trapezoidal_error_eq {p q : ℝ} {e : ℝ → ℝ} (he : ContDiff ℝ 2 e) :
    (1 / 2 : ℝ) * (e q + e p) * (q - p) - ∫ x in p..q, e x =
      (1 / 2 : ℝ) * ∫ x in p..q, (q - x) * (x - p) * deriv (deriv e) x := by
  let F : ℝ → ℝ := fun x ↦ (x - p) * (x - q) * deriv e x - (2 * x - p - q) * e x
  have he1 : ContDiff ℝ 1 e := he.of_le one_le_two
  have hF_deriv : ∀ x : ℝ,
      HasDerivAt F ((x - p) * (x - q) * deriv (deriv e) x - 2 * e x) x := fun x ↦ by
    have hpoly := ((hasDerivAt_id' x).sub_const p).fun_mul ((hasDerivAt_id' x).sub_const q)
    have hlin := (((hasDerivAt_id' x).const_mul 2).sub_const p).sub_const q
    have hde := (he.deriv'.differentiable one_ne_zero x).hasDerivAt
    have he_at := (he1.differentiable one_ne_zero x).hasDerivAt
    exact ((hpoly.fun_mul hde).fun_sub (hlin.fun_mul he_at)).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun x ↦ (x - p) * (x - q) * deriv (deriv e) x)
      MeasureTheory.volume p q :=
    (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).mul
      he.deriv'.continuous_deriv_one).intervalIntegrable p q
  have hint2 : IntervalIntegrable (fun x ↦ 2 * e x) MeasureTheory.volume p q :=
    (continuous_const.mul he.continuous).intervalIntegrable p q
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
    (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hFq : F q = -(q - p) * e q := by simp [F]; ring
  have hFp : F p = (q - p) * e p := by simp [F]; ring
  have hneg : ∫ x in p..q, (q - x) * (x - p) * deriv (deriv e) x =
      -(∫ x in p..q, (x - p) * (x - q) * deriv (deriv e) x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hFq, hFp] at hftc
  linarith

private lemma intervalIntegral_quad_bubble {p q : ℝ} :
    ∫ x in p..q, (q - x) * (x - p) = (q - p) ^ 3 / 6 := by
  have hprim : ∀ x : ℝ, HasDerivAt
      (fun t ↦ (q - p) * (t - p) ^ 2 / 2 - (t - p) ^ 3 / 3)
      ((q - x) * (x - p)) x := fun x ↦ by
    have h1 := ((((hasDerivAt_id' x).sub_const p).pow 2).const_mul (q - p)).div_const 2
    have h2 := (((hasDerivAt_id' x).sub_const p).pow 3).div_const 3
    exact (h1.fun_sub h2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprim x)
    (((continuous_const.sub continuous_id).mul
      (continuous_id.sub continuous_const)).intervalIntegrable p q)]
  ring

private lemma single_panel_trapezoidal_error_le {p q C₂ : ℝ} {e : ℝ → ℝ}
    (hpq : p ≤ q) (he : ContDiff ℝ 2 e) (hC₂ : ∀ x ∈ Set.Icc p q, |deriv (deriv e) x| ≤ C₂) :
    |(1 / 2 : ℝ) * (e q + e p) * (q - p) - ∫ x in p..q, e x| ≤ (C₂ / 12) * (q - p) ^ 3 := by
  rw [single_panel_trapezoidal_error_eq he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint_abs : IntervalIntegrable (fun x ↦ |(q - x) * (x - p) * deriv (deriv e) x|)
      MeasureTheory.volume p q :=
    ((((continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const)).mul
      he.deriv'.continuous_deriv_one).abs).intervalIntegrable p q
  have hint_maj : IntervalIntegrable (fun x ↦ C₂ * ((q - x) * (x - p)))
      MeasureTheory.volume p q :=
    (continuous_const.mul ((continuous_const.sub continuous_id).mul
      (continuous_id.sub continuous_const))).intervalIntegrable p q
  have hle1 : |∫ x in p..q, (q - x) * (x - p) * deriv (deriv e) x| ≤
      ∫ x in p..q, |(q - x) * (x - p) * deriv (deriv e) x| :=
    intervalIntegral.abs_integral_le_integral_abs hpq
  have hle2 : ∫ x in p..q, |(q - x) * (x - p) * deriv (deriv e) x| ≤
      ∫ x in p..q, C₂ * ((q - x) * (x - p)) := by
    refine intervalIntegral.integral_mono_on hpq hint_abs hint_maj fun x hx ↦ ?_
    have hbubble_nn : 0 ≤ (q - x) * (x - p) :=
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
    rw [abs_mul, abs_of_nonneg hbubble_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₂ x hx) hbubble_nn
  rw [intervalIntegral.integral_const_mul, intervalIntegral_quad_bubble] at hle2
  linarith [hle1.trans hle2]

/-- Quantitative second-order $O(\Delta x^2)$ convergence of `trapezoidalProfile`: for `0 < L`,
`0 < M`, and `e ∈ C^2(ℝ)` with `|e''(x)| ≤ C₂` on `[0, L]`, the cumulative quadrature error at node
`M` (`dx = L / M`) is bounded by `(L * C₂ / 12) * (L / M) ^ 2`. -/
theorem abs_trapezoidalProfile_sub_integral_le {L C₂ : ℝ} {M : ℕ} {e : ℝ → ℝ}
    (hL : 0 < L) (hM : 0 < M) (he : ContDiff ℝ 2 e)
    (hC₂ : ∀ x ∈ Set.Icc 0 L, |deriv (deriv e) x| ≤ C₂) :
    |trapezoidalProfile (L / M) (fun i ↦ e ((i : ℝ) * (L / M))) M -
        ∫ x in (0 : ℝ)..L, e x| ≤
      (L * C₂ / 12) * (L / M) ^ 2 := by
  set dx : ℝ := L / M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdx_pos : 0 < dx := div_pos hL hM_pos
  have hL_eq : (M : ℝ) * dx = L := mul_div_cancel₀ L hM_pos.ne'
  have hsplit_int : ∫ x in (0 : ℝ)..L, e x =
      ∑ k ∈ Finset.range M, ∫ x in ((k : ℝ) * dx)..(((k + 1 : ℕ) : ℝ) * dx), e x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun k : ℕ ↦ (k : ℝ) * dx) (n := M) fun k _ ↦ he.continuous.intervalIntegrable _ _
    simpa only [Nat.cast_zero, zero_mul, hL_eq] using hadj.symm
  rw [trapezoidalProfile_eq_sum, hsplit_int, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ (C₂ / 12) * dx ^ 3) fun k hk ↦ ?_)).trans_eq ?_
  · rw [Finset.mem_range] at hk
    let p : ℝ := (k : ℝ) * dx
    let q : ℝ := ((k + 1 : ℕ) : ℝ) * dx
    have hp_nn : 0 ≤ p := mul_nonneg (Nat.cast_nonneg k) hdx_pos.le
    have hq_le : q ≤ L := by
      rw [← hL_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) hdx_pos.le
    have hpanel := single_panel_trapezoidal_error_le (p := p) (q := q)
      (by dsimp [p, q]; push_cast; linarith) he
      (fun x hx ↦ hC₂ x ⟨hp_nn.trans hx.1, hx.2.trans hq_le⟩)
    simpa only [p, q, show ((k + 1 : ℕ) : ℝ) * dx - (k : ℝ) * dx = dx by push_cast; ring] using
      hpanel
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (M : ℝ) * ((C₂ / 12) * dx ^ 3) = (((M : ℝ) * dx) * C₂ / 12) * dx ^ 2 by ring, hL_eq]

/-! ### 3. Method of Manufactured Solutions and Second-Order Spatial/Temporal Accuracy -/

/-- Exact manufactured stress field `sin(π * x) * sin(t)` on `[0, 1] × ℝ` used to verify spatial and
temporal convergence orders. -/
noncomputable def manufacturedStress (x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin t

/-- Function-level unfolding of `manufacturedStress`. -/
theorem manufacturedStress_def :
    manufacturedStress = fun x t ↦ Real.sin (Real.pi * x) * Real.sin t := by rfl

@[simp, grind =]
theorem manufacturedStress_apply (x t : ℝ) :
    manufacturedStress x t = Real.sin (Real.pi * x) * Real.sin t := by rfl

/-- Homogeneous Dirichlet boundary condition at `x = 0` for `manufacturedStress`. -/
@[grind =]
theorem manufacturedStress_zero_left (t : ℝ) : manufacturedStress 0 t = 0 := by simp

/-- Homogeneous Dirichlet boundary condition at `x = 1` for `manufacturedStress`. -/
@[grind =]
theorem manufacturedStress_one_left (t : ℝ) : manufacturedStress 1 t = 0 := by simp

/-- Joint smoothness (`C^n` for every `n`) of `manufacturedStress` on `ℝ × ℝ`. -/
theorem contDiff_manufacturedStress {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry manufacturedStress) := by
  rw [show Function.uncurry manufacturedStress =
      fun p : ℝ × ℝ ↦ Real.sin (Real.pi * p.1) * Real.sin p.2 from rfl]
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp contDiff_snd)

/-- Exact manufactured body-force residual matching `manufacturedStress` in the nonlinear stress
wave equation with parameters `ρ = 1`, `a = 2`, and `b = 1`. -/
noncomputable def manufacturedForcing (x t : ℝ) : ℝ :=
  tangentCompliance1D 2 1 (manufacturedStress x t) * (-manufacturedStress x t) +
    secondCompliance1D 2 1 (manufacturedStress x t) *
      (Real.sin (Real.pi * x) * Real.cos t) ^ 2 +
    Real.pi ^ 2 * manufacturedStress x t

/-- Function-level unfolding of `manufacturedForcing`. -/
theorem manufacturedForcing_def :
    manufacturedForcing = fun x t ↦
      tangentCompliance1D 2 1 (manufacturedStress x t) * (-manufacturedStress x t) +
        secondCompliance1D 2 1 (manufacturedStress x t) *
          (Real.sin (Real.pi * x) * Real.cos t) ^ 2 +
        Real.pi ^ 2 * manufacturedStress x t := by rfl

@[simp, grind =]
theorem manufacturedForcing_apply (x t : ℝ) :
    manufacturedForcing x t =
      tangentCompliance1D 2 1 (manufacturedStress x t) * (-manufacturedStress x t) +
        secondCompliance1D 2 1 (manufacturedStress x t) *
          (Real.sin (Real.pi * x) * Real.cos t) ^ 2 +
        Real.pi ^ 2 * manufacturedStress x t := by rfl

private lemma hasDerivAt_manufacturedStress_time (x t : ℝ) :
    HasDerivAt (manufacturedStress x) (Real.sin (Real.pi * x) * Real.cos t) t := by
  rw [show manufacturedStress x = fun s ↦ Real.sin (Real.pi * x) * Real.sin s from
    funext (manufacturedStress_apply x)]
  exact (Real.hasDerivAt_sin t).const_mul (Real.sin (Real.pi * x))

private lemma deriv_manufacturedStress_time (x t : ℝ) :
    deriv (manufacturedStress x) t = Real.sin (Real.pi * x) * Real.cos t :=
  (hasDerivAt_manufacturedStress_time x t).deriv

private lemma deriv_two_manufacturedStress_time (x t : ℝ) :
    deriv (deriv (manufacturedStress x)) t = -manufacturedStress x t := by
  rw [show deriv (manufacturedStress x) = fun s ↦ Real.sin (Real.pi * x) * Real.cos s from
    funext (deriv_manufacturedStress_time x)]
  exact (((Real.hasDerivAt_cos t).const_mul (Real.sin (Real.pi * x))).congr_deriv
    (by rw [manufacturedStress_apply]; ring)).deriv

private lemma deriv_two_manufacturedStress_space (x t : ℝ) :
    deriv (deriv (fun y ↦ manufacturedStress y t)) x =
      -(Real.pi ^ 2 * manufacturedStress x t) := by
  have hd1 : deriv (fun y ↦ manufacturedStress y t) =
      fun y ↦ (Real.pi * Real.sin t) * Real.cos (Real.pi * y) := by
    ext y
    have h1 : HasDerivAt (fun z ↦ Real.sin (Real.pi * z) * Real.sin t)
        ((Real.pi * Real.sin t) * Real.cos (Real.pi * y)) y :=
      ((((hasDerivAt_id' y).const_mul Real.pi).sin).mul_const (Real.sin t)).congr_deriv (by ring)
    simpa only [manufacturedStress_apply] using h1.deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ (Real.pi * Real.sin t) * Real.cos (Real.pi * y))
      (-(Real.pi ^ 2 * manufacturedStress x t)) x :=
    ((((hasDerivAt_id' x).const_mul Real.pi).cos).const_mul (Real.pi * Real.sin t)).congr_deriv
      (by rw [manufacturedStress_apply]; ring)
  exact hd2.deriv

/-- Exact expanded strong-form PDE identity for `manufacturedStress` at `ρ = 1`, `a = 2`, `b = 1`:
`1 * (f'(σ) * ∂_{tt} σ + f''(σ) * (∂_t σ)^2) - ∂_{xx} σ = manufacturedForcing`. -/
theorem manufacturedStress_strong_form_expanded (x t : ℝ) :
    1 * (tangentCompliance1D 2 1 (manufacturedStress x t) *
          deriv (deriv (manufacturedStress x)) t +
        secondCompliance1D 2 1 (manufacturedStress x t) *
          (deriv (manufacturedStress x) t) ^ 2) -
      deriv (deriv (fun y ↦ manufacturedStress y t)) x =
      manufacturedForcing x t := by
  rw [deriv_manufacturedStress_time, deriv_two_manufacturedStress_time,
    deriv_two_manufacturedStress_space, manufacturedForcing_apply]
  ring

/-- Exact conservative strong-form PDE identity `1 * ∂_{tt}[f(σ)] - ∂_{xx} σ = manufacturedForcing`
for `manufacturedStress` at `ρ = 1`, `a = 2`, and `b = 1`. -/
theorem manufacturedStress_strong_form (x t : ℝ) :
    1 * deriv (deriv (fun s ↦ strainLimiting1D 2 1 (manufacturedStress x s))) t -
      deriv (deriv (fun y ↦ manufacturedStress y t)) x =
      manufacturedForcing x t := by
  have ha0 : (0 : ℝ) < 2 := by norm_num
  have ha1 : (1 : ℝ) < 2 := by norm_num
  have hb0 : (0 : ℝ) ≤ 1 := by norm_num
  have hd_at : ∀ s, HasDerivAt (manufacturedStress x) (deriv (manufacturedStress x) s) s := fun s ↦
    (hasDerivAt_manufacturedStress_time x s).congr_deriv (deriv_manufacturedStress_time x s).symm
  have hd1 : deriv (fun s ↦ strainLimiting1D 2 1 (manufacturedStress x s)) =
      fun s ↦ tangentCompliance1D 2 1 (manufacturedStress x s) *
        deriv (manufacturedStress x) s :=
    funext fun s ↦ ((hasDerivAt_strainLimiting1D ha0 hb0 (manufacturedStress x s)).comp s
      (hd_at s)).deriv
  have hc : ContDiff ℝ 2 (manufacturedStress x) :=
    contDiff_manufacturedStress.comp (contDiff_const.prodMk contDiff_id)
  have htan : HasDerivAt (fun s ↦ tangentCompliance1D 2 1 (manufacturedStress x s))
      (secondCompliance1D 2 1 (manufacturedStress x t) *
        deriv (manufacturedStress x) t) t :=
    (hasDerivAt_tangentCompliance1D ha1 hb0 (manufacturedStress x t)).comp t (hd_at t)
  have hd2 := htan.fun_mul (hc.deriv'.differentiable one_ne_zero t).hasDerivAt
  rw [hd1, hd2.deriv, ← manufacturedStress_strong_form_expanded x t]
  ring

private lemma intervalIntegral_deriv_two_manufacturedStress_sq (t : ℝ) :
    ∫ x in (0 : ℝ)..1, (deriv (deriv (fun y ↦ manufacturedStress y t)) x) ^ 2 =
      (Real.pi ^ 4 * (Real.sin t) ^ 2) / 2 := by
  have hnorm := MeasureTheory.inner_dirichletSineL2 0 0
  simp only [↓reduceIte] at hnorm
  rw [MeasureTheory.dirichletSineL2_def, MeasureTheory.inner_toLp_unitInterval] at hnorm
  have hsin_sq : ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi * x)) ^ 2 = 1 / 2 := by
    have heq : (fun x : ℝ ↦ MeasureTheory.dirichletSineFun 0 x *
          MeasureTheory.dirichletSineFun 0 x) =
        fun x : ℝ ↦ 2 * (Real.sin (Real.pi * x)) ^ 2 := by
      ext x
      rw [MeasureTheory.dirichletSineFun_def, Nat.cast_zero, zero_add, one_mul]
      linear_combination (Real.sin (Real.pi * x)) ^ 2 * Real.mul_self_sqrt zero_le_two
    rw [heq, intervalIntegral.integral_const_mul] at hnorm
    linarith
  have hint_eq : (fun x : ℝ ↦ (deriv (deriv (fun y ↦ manufacturedStress y t)) x) ^ 2) =
      fun x : ℝ ↦ (Real.pi ^ 4 * (Real.sin t) ^ 2) * (Real.sin (Real.pi * x)) ^ 2 := by
    ext x; rw [deriv_two_manufacturedStress_space, manufacturedStress_apply]; ring
  rw [hint_eq, intervalIntegral.integral_const_mul, hsin_sq]
  ring

private lemma sqrt_deriv_two_manufacturedStress_sq (t : ℝ) :
    Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv (fun y ↦ manufacturedStress y t)) x) ^ 2) =
      (Real.pi ^ 2 / Real.sqrt 2) * |Real.sin t| := by
  rw [intervalIntegral_deriv_two_manufacturedStress_sq,
    show (Real.pi ^ 4 * (Real.sin t) ^ 2) / 2 =
      ((Real.pi ^ 2 / Real.sqrt 2) * |Real.sin t|) ^ 2 by
      rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt zero_le_two]; ring,
    Real.sqrt_sq (by positivity)]

/-- Second-order $O(h^2)$ spatial $L^2$ interpolation error bound for `manufacturedStress` on a
uniform `(N + 1)`-cell mesh (`h = 1 / (N + 1)`) of `[0, 1]` via `Real.globalP1Interp`. -/
theorem sqrt_intervalIntegral_manufacturedStress_sub_globalP1Interp_sq_le (N : ℕ) (t : ℝ) :
    Real.sqrt (∫ x in (0 : ℝ)..1,
        (manufacturedStress x t -
          Real.globalP1Interp 0 1 (N + 1) (fun y ↦ manufacturedStress y t) x) ^ 2) ≤
      ((Real.pi ^ 2 / Real.sqrt 2) * |Real.sin t|) * (1 / ((N : ℝ) + 1)) ^ 2 := by
  have hu : ContDiff ℝ 2 (fun y ↦ manufacturedStress y t) :=
    contDiff_manufacturedStress.comp (contDiff_id.prodMk contDiff_const)
  have hbh := Real.intervalIntegral_sub_globalP1Interp_sq_le zero_lt_one (by omega : 1 ≤ N + 1) hu
    (manufacturedStress_zero_left t) (manufacturedStress_one_left t)
  rw [Real.uniformMeshStep_def, sub_zero, Nat.cast_add, Nat.cast_one] at hbh
  rw [← Real.sqrt_sq (by positivity :
    0 ≤ ((Real.pi ^ 2 / Real.sqrt 2) * |Real.sin t|) * (1 / ((N : ℝ) + 1)) ^ 2)]
  refine Real.sqrt_le_sqrt (hbh.trans_eq ?_)
  rw [intervalIntegral_deriv_two_manufacturedStress_sq]
  simp only [mul_pow, div_pow, sq_abs, Real.sq_sqrt zero_le_two]
  ring

/-- Second-order $O(h^2)$ spatial `UnitIntervalL2` orthogonal projection bound for
`manufacturedStress` onto the uniform-mesh $P_1$ finite element space `unitP1Submodule N`. -/
theorem norm_manufacturedStress_sub_unitP1Proj_le (N : ℕ) (t : ℝ) :
    let u : ℝ → ℝ := fun y ↦ manufacturedStress y t
    let hu : ContDiff ℝ 2 u :=
      contDiff_manufacturedStress.comp (contDiff_id.prodMk contDiff_const)
    let uL2 : MeasureTheory.UnitIntervalL2 :=
      (MeasureTheory.memLp_unitInterval_of_continuousOn hu.continuous.continuousOn).toLp u
    ‖uL2 - (MeasureTheory.unitP1Proj N uL2 : MeasureTheory.UnitIntervalL2)‖ ≤
      ((Real.pi ^ 2 / Real.sqrt 2) * |Real.sin t|) * (1 / ((N : ℝ) + 1)) ^ 2 := by
  intro u hu uL2
  have hproj := MeasureTheory.norm_sub_unitP1Proj_le_of_contDiff N hu
    (manufacturedStress_zero_left t) (manufacturedStress_one_left t)
  dsimp only at hproj
  exact hproj.trans_eq (by rw [sqrt_deriv_two_manufacturedStress_sq t, mul_comm])

/-- Second-order $O(h^2)$ semidiscrete $P_1$ linear wave propagator error bound on
`MeasureTheory.UnitIntervalL2` for smooth initial velocities `v ∈ H^2` (`β = 3`), obtained by
specializing `NumericalAnalysis.norm_unitP1_discreteSin_sub_spectralSin_le`. -/
theorem norm_unitP1_discreteSin_sub_spectralSin_hsq (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {v : MeasureTheory.UnitIntervalL2}
    (hv : MeasureTheory.dirichletSineBasis.InSpectralSpace MeasureTheory.dirichletEigenvalue 2 v) :
    ‖(discreteSin (MeasureTheory.unitP1Laplacian N) (MeasureTheory.isSymmetric_unitP1Laplacian N)
        t (MeasureTheory.unitP1Proj N v) : MeasureTheory.UnitIntervalL2) -
      MeasureTheory.dirichletSineBasis.spectralSin MeasureTheory.dirichletEigenvalue t v‖ ≤
      (2 + (2 / Real.pi + t)) * (1 / ((N : ℝ) + 1)) ^ 2 *
        MeasureTheory.dirichletSineBasis.spectralNorm MeasureTheory.dirichletEigenvalue 2 v := by
  have hv' : MeasureTheory.dirichletSineBasis.InSpectralSpace MeasureTheory.dirichletEigenvalue
      ((3 : ℝ) - 1) v := by rwa [show (3 : ℝ) - 1 = 2 by norm_num]
  have h := norm_unitP1_discreteSin_sub_spectralSin_le N ht (by norm_num) le_rfl hv'
  rwa [show (2 : ℝ) * 3 / 3 = (2 : ℕ) by norm_num, Real.rpow_natCast,
    show (3 : ℝ) - 1 = 2 by norm_num] at h

/-- Concrete semidiscrete $P_1$ wave propagator $O(h^2)$ bound for the fundamental spatial mode
`x ↦ sin(π * x) = (√2)⁻¹ * dirichletSineFun 0 x` of `manufacturedStress` on `UnitIntervalL2`. -/
theorem norm_unitP1_manufacturedMode_wave_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let v0 : MeasureTheory.UnitIntervalL2 := (Real.sqrt 2)⁻¹ • MeasureTheory.dirichletSineL2 0
    ‖(discreteSin (MeasureTheory.unitP1Laplacian N) (MeasureTheory.isSymmetric_unitP1Laplacian N)
        t (MeasureTheory.unitP1Proj N v0) : MeasureTheory.UnitIntervalL2) -
      MeasureTheory.dirichletSineBasis.spectralSin MeasureTheory.dirichletEigenvalue t v0‖ ≤
      (2 + (2 / Real.pi + t)) * (Real.pi ^ 2 / Real.sqrt 2) * (1 / ((N : ℝ) + 1)) ^ 2 := by
  intro v0
  have he0 : MeasureTheory.dirichletSineL2 0 = MeasureTheory.dirichletSineBasis 0 :=
    (MeasureTheory.dirichletSineBasis_apply 0).symm
  have hv0_mem : MeasureTheory.dirichletSineBasis.InSpectralSpace
      MeasureTheory.dirichletEigenvalue 2 v0 := by
    dsimp only [v0]; rw [he0]
    exact MeasureTheory.dirichletSineBasis.inSpectralSpace_smul MeasureTheory.dirichletEigenvalue
      2 (Real.sqrt 2)⁻¹ (MeasureTheory.dirichletSineBasis.inSpectralSpace_basis
        MeasureTheory.dirichletEigenvalue 2 0)
  have hbound := norm_unitP1_discreteSin_sub_spectralSin_hsq N ht hv0_mem
  have hnorm : MeasureTheory.dirichletSineBasis.spectralNorm
      MeasureTheory.dirichletEigenvalue 2 v0 = Real.pi ^ 2 / Real.sqrt 2 := by
    dsimp only [v0]
    rw [he0, MeasureTheory.dirichletSineBasis.spectralNorm_smul,
      MeasureTheory.dirichletSineBasis.spectralNorm_basis MeasureTheory.dirichletEigenvalue 2
        (MeasureTheory.dirichletEigenvalue_pos 0),
      MeasureTheory.dirichletEigenvalue_def, Nat.cast_zero, zero_add, one_mul,
      abs_inv, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two),
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  exact (hnorm ▸ hbound).trans_eq (by ring)

/-- Continuous time-shifted HHT-$\alpha$ three-step local truncation defect at `t_n` with Newmark
parameters `β = (1 - α)^2 / 4` and `γ = 1 / 2 - α`. -/
noncomputable def hhtShiftedTruncationDefect (α dt : ℝ) (y : ℝ → ℝ) (t_n : ℝ) : ℝ :=
  let β := (1 - α) ^ 2 / 4
  let γ := (1 / 2 : ℝ) - α
  (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
    (β * deriv (deriv y) (t_n + dt + α * dt) +
      ((1 / 2 : ℝ) - 2 * β + γ) * deriv (deriv y) (t_n + α * dt) +
      ((1 / 2 : ℝ) + β - γ) * deriv (deriv y) (t_n - dt + α * dt))

/-- Function-level unfolding of `hhtShiftedTruncationDefect`. -/
theorem hhtShiftedTruncationDefect_def (α dt : ℝ) (y : ℝ → ℝ) :
    hhtShiftedTruncationDefect α dt y = fun t_n ↦
      let β := (1 - α) ^ 2 / 4
      let γ := (1 / 2 : ℝ) - α
      (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
        (β * deriv (deriv y) (t_n + dt + α * dt) +
          ((1 / 2 : ℝ) - 2 * β + γ) * deriv (deriv y) (t_n + α * dt) +
          ((1 / 2 : ℝ) + β - γ) * deriv (deriv y) (t_n - dt + α * dt)) := by rfl

@[simp, grind =]
theorem hhtShiftedTruncationDefect_apply (α dt : ℝ) (y : ℝ → ℝ) (t_n : ℝ) :
    hhtShiftedTruncationDefect α dt y t_n =
      (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
        ((1 - α) ^ 2 / 4 * deriv (deriv y) (t_n + dt + α * dt) +
          ((1 / 2 : ℝ) - 2 * ((1 - α) ^ 2 / 4) + ((1 / 2 : ℝ) - α)) *
            deriv (deriv y) (t_n + α * dt) +
          ((1 / 2 : ℝ) + (1 - α) ^ 2 / 4 - ((1 / 2 : ℝ) - α)) *
            deriv (deriv y) (t_n - dt + α * dt)) := by rfl

/-- Repaired three-step HHT-$\alpha$ discrete local truncation defect at `t_n`, combining the
Newmark three-step kinematic stencil with the stiffness weighting
`(1 + α) * y''(t_k) - α * y''(t_{k - 1})` for `β = (1 - α)^2 / 4` and `γ = 1 / 2 - α`. -/
noncomputable def hhtTruncationDefect (α dt : ℝ) (y : ℝ → ℝ) (t_n : ℝ) : ℝ :=
  let β := (1 - α) ^ 2 / 4
  let γ := (1 / 2 : ℝ) - α
  (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
    (β * ((1 + α) * deriv (deriv y) (t_n + dt) - α * deriv (deriv y) t_n) +
      ((1 / 2 : ℝ) - 2 * β + γ) *
        ((1 + α) * deriv (deriv y) t_n - α * deriv (deriv y) (t_n - dt)) +
      ((1 / 2 : ℝ) + β - γ) *
        ((1 + α) * deriv (deriv y) (t_n - dt) - α * deriv (deriv y) (t_n - 2 * dt)))

/-- Function-level unfolding of `hhtTruncationDefect`. -/
theorem hhtTruncationDefect_def (α dt : ℝ) (y : ℝ → ℝ) :
    hhtTruncationDefect α dt y = fun t_n ↦
      let β := (1 - α) ^ 2 / 4
      let γ := (1 / 2 : ℝ) - α
      (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
        (β * ((1 + α) * deriv (deriv y) (t_n + dt) - α * deriv (deriv y) t_n) +
          ((1 / 2 : ℝ) - 2 * β + γ) *
            ((1 + α) * deriv (deriv y) t_n - α * deriv (deriv y) (t_n - dt)) +
          ((1 / 2 : ℝ) + β - γ) *
            ((1 + α) * deriv (deriv y) (t_n - dt) - α * deriv (deriv y) (t_n - 2 * dt))) := by rfl

@[simp, grind =]
theorem hhtTruncationDefect_apply (α dt : ℝ) (y : ℝ → ℝ) (t_n : ℝ) :
    hhtTruncationDefect α dt y t_n =
      (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 -
        ((1 - α) ^ 2 / 4 * ((1 + α) * deriv (deriv y) (t_n + dt) - α * deriv (deriv y) t_n) +
          ((1 / 2 : ℝ) - 2 * ((1 - α) ^ 2 / 4) + ((1 / 2 : ℝ) - α)) *
            ((1 + α) * deriv (deriv y) t_n - α * deriv (deriv y) (t_n - dt)) +
          ((1 / 2 : ℝ) + (1 - α) ^ 2 / 4 - ((1 / 2 : ℝ) - α)) *
            ((1 + α) * deriv (deriv y) (t_n - dt) - α * deriv (deriv y) (t_n - 2 * dt))) := by rfl

private lemma abs_intervalIntegral_monomial_mul_le {t₀ x M : ℝ} (n : ℕ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hM : ∀ s ∈ Set.uIcc t₀ x, |f s| ≤ M) :
    |∫ s in t₀..x, (x - s) ^ n * f s| ≤ M * |x - t₀| ^ (n + 1) / (n + 1 : ℝ) := by
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rcases le_total t₀ x with hle | hge
  · have hprim : ∀ s : ℝ, HasDerivAt
        (fun τ ↦ -((x - τ) ^ (n + 1) / ((n : ℝ) + 1))) ((x - s) ^ n) s := fun s ↦
      (((((hasDerivAt_id' s).const_sub x).pow (n + 1)).div_const ((n : ℝ) + 1)).neg).congr_deriv
        (by push_cast; field_simp [hn1_ne])
    have h1 : |∫ s in t₀..x, (x - s) ^ n * f s| ≤ ∫ s in t₀..x, |(x - s) ^ n * f s| :=
      intervalIntegral.abs_integral_le_integral_abs hle
    have h2 : ∫ s in t₀..x, |(x - s) ^ n * f s| ≤ ∫ s in t₀..x, M * (x - s) ^ n := by
      refine intervalIntegral.integral_mono_on hle
        (((((continuous_const.sub continuous_id).pow n).mul hf_cont).abs).intervalIntegrable t₀ x)
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).intervalIntegrable
          t₀ x) fun s hs ↦ ?_
      have hp : 0 ≤ (x - s) ^ n := pow_nonneg (sub_nonneg.mpr hs.2) n
      rw [abs_mul, abs_of_nonneg hp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s (Set.uIcc_of_le hle ▸ hs)) hp
    refine (h1.trans h2).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
        (((continuous_const.sub continuous_id).pow n).intervalIntegrable t₀ x),
      sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, neg_zero, zero_sub, neg_neg,
      abs_of_nonneg (sub_nonneg.mpr hle), mul_div_assoc]
  · have hprim : ∀ s : ℝ, HasDerivAt
        (fun τ ↦ (τ - x) ^ (n + 1) / ((n : ℝ) + 1)) ((s - x) ^ n) s := fun s ↦
      ((((hasDerivAt_id' s).sub_const x).pow (n + 1)).div_const ((n : ℝ) + 1)).congr_deriv
        (by push_cast; field_simp [hn1_ne])
    rw [intervalIntegral.integral_symm x t₀, abs_neg]
    have h1 : |∫ s in x..t₀, (x - s) ^ n * f s| ≤ ∫ s in x..t₀, |(x - s) ^ n * f s| :=
      intervalIntegral.abs_integral_le_integral_abs hge
    have h2 : ∫ s in x..t₀, |(x - s) ^ n * f s| ≤ ∫ s in x..t₀, M * (s - x) ^ n := by
      refine intervalIntegral.integral_mono_on hge
        (((((continuous_const.sub continuous_id).pow n).mul hf_cont).abs).intervalIntegrable x t₀)
        ((continuous_const.mul ((continuous_id.sub continuous_const).pow n)).intervalIntegrable
          x t₀) fun s hs ↦ ?_
      have hsx : 0 ≤ s - x := sub_nonneg.mpr hs.1
      rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg hsx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s (Set.uIcc_of_ge hge ▸ hs)) (pow_nonneg hsx n)
    refine (h1.trans h2).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
        (((continuous_id.sub continuous_const).pow n).intervalIntegrable x t₀),
      sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hge), mul_div_assoc]

private lemma abs_taylor_one_shift_le {y : ℝ → ℝ} {t_n dt M₄ c : ℝ} (hdt : 0 < dt)
    (hy : ContDiff ℝ 4 y) (hM₄ : ∀ s ∈ Set.Icc (t_n - 2 * dt) (t_n + dt), |(deriv^[4] y) s| ≤ M₄)
    (hc1 : -2 ≤ c) (hc2 : c ≤ 1) :
    |deriv (deriv y) (t_n + c * dt) - deriv (deriv y) t_n -
        c * dt * deriv (deriv (deriv y)) t_n| ≤
      (1 / 2 : ℝ) * M₄ * (c * dt) ^ 2 := by
  let g := deriv (deriv y)
  have hg2 : ContDiff ℝ 2 g := hy.deriv'.deriv'
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  let x := t_n + c * dt
  let Φ : ℝ → ℝ := fun s ↦ g s + (x - s) * deriv g s
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ ((x - s) * deriv (deriv g) s) s := fun s ↦
    ((hg1.differentiable one_ne_zero s).hasDerivAt.fun_add
      (((hasDerivAt_id' s).const_sub x).fun_mul
        (hg2.deriv'.differentiable one_ne_zero s).hasDerivAt)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ_deriv s)
    (((continuous_const.sub continuous_id).mul hg2.deriv'.continuous_deriv_one).intervalIntegrable
      t_n x)
  have hrem : g x - g t_n - c * dt * deriv g t_n =
      ∫ s in t_n..x, (x - s) ^ 1 * deriv (deriv g) s := by
    dsimp only [Φ, x] at hftc ⊢
    simp only [pow_one]
    linarith [show t_n + c * dt - (t_n + c * dt) = 0 by ring]
  have hsub : Set.uIcc t_n x ⊆ Set.Icc (t_n - 2 * dt) (t_n + dt) :=
    Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by dsimp [x]; nlinarith, by dsimp [x]; nlinarith⟩
  rw [show deriv (deriv y) (t_n + c * dt) - deriv (deriv y) t_n -
      c * dt * deriv (deriv (deriv y)) t_n = g x - g t_n - c * dt * deriv g t_n from rfl, hrem]
  have hbd := abs_intervalIntegral_monomial_mul_le 1 hg2.deriv'.continuous_deriv_one
    fun s hs ↦ hM₄ s (hsub hs)
  exact hbd.trans_eq (by dsimp [x]; rw [add_sub_cancel_left, sq_abs]; norm_num; ring)

private lemma abs_central_diff_sub_second_deriv_le {y : ℝ → ℝ} {t_n dt M₄ : ℝ}
    (hdt : 0 < dt) (hy : ContDiff ℝ 4 y)
    (hM₄ : ∀ s ∈ Set.Icc (t_n - dt) (t_n + dt), |(deriv^[4] y) s| ≤ M₄) :
    |(y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 - deriv (deriv y) t_n| ≤
      (1 / 12 : ℝ) * M₄ * dt ^ 2 := by
  have hy3 : ContDiff ℝ 3 (deriv y) := hy.deriv'
  have hy2 : ContDiff ℝ 2 (deriv (deriv y)) := hy3.deriv'
  have hy1 : ContDiff ℝ 1 (deriv (deriv (deriv y))) := hy2.deriv'
  have hy0 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have htaylor3 : ∀ x ∈ Set.Icc (t_n - dt) (t_n + dt),
      |y x - (y t_n + (x - t_n) * deriv y t_n + (1 / 2 : ℝ) * (x - t_n) ^ 2 * deriv (deriv y) t_n +
          (1 / 6 : ℝ) * (x - t_n) ^ 3 * deriv (deriv (deriv y)) t_n)| ≤
        (1 / 24 : ℝ) * M₄ * |x - t_n| ^ 4 := fun x hx ↦ by
    let Ψ : ℝ → ℝ := fun s ↦
      y s + (x - s) * deriv y s + (1 / 2 : ℝ) * (x - s) ^ 2 * deriv (deriv y) s +
        (1 / 6 : ℝ) * (x - s) ^ 3 * deriv (deriv (deriv y)) s
    have hΨ_deriv : ∀ s : ℝ, HasDerivAt Ψ ((1 / 6 : ℝ) * ((x - s) ^ 3 * (deriv^[4] y) s)) s :=
      fun s ↦ by
        have hd0 := (hy0.differentiable one_ne_zero s).hasDerivAt
        have hd1 := ((hy3.of_le (by norm_num)).differentiable one_ne_zero s).hasDerivAt
        have hd2 := ((hy2.of_le one_le_two).differentiable one_ne_zero s).hasDerivAt
        have hd3 := (hy1.differentiable one_ne_zero s).hasDerivAt
        have hlin : HasDerivAt (fun τ ↦ x - τ) (-1) s := (hasDerivAt_id' s).const_sub x
        refine (((hd0.fun_add (hlin.fun_mul hd1)).fun_add
          (((hlin.pow 2).const_mul (1 / 2 : ℝ)).fun_mul hd2)).fun_add
          (((hlin.pow 3).const_mul (1 / 6 : ℝ)).fun_mul hd3)).congr_deriv ?_
        change _ = (1 / 6 : ℝ) * ((x - s) ^ 3 * deriv (deriv (deriv (deriv y))) s)
        simp only [Pi.pow_apply]
        ring
    have hcont4 : Continuous (deriv^[4] y) := hy1.continuous_deriv_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΨ_deriv s)
      ((continuous_const.mul (((continuous_const.sub continuous_id).pow 3).mul
        hcont4)).intervalIntegrable t_n x)
    rw [intervalIntegral.integral_const_mul] at hftc
    have hΨx : Ψ x = y x := by simp [Ψ]
    have hrem : y x - (y t_n + (x - t_n) * deriv y t_n +
        (1 / 2 : ℝ) * (x - t_n) ^ 2 * deriv (deriv y) t_n +
        (1 / 6 : ℝ) * (x - t_n) ^ 3 * deriv (deriv (deriv y)) t_n) =
        (1 / 6 : ℝ) * ∫ s in t_n..x, (x - s) ^ 3 * (deriv^[4] y) s := by
      rw [hΨx] at hftc; dsimp only [Ψ] at hftc; linarith
    have hsub : Set.uIcc t_n x ⊆ Set.Icc (t_n - dt) (t_n + dt) :=
      Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx
    rw [hrem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have hbd := abs_intervalIntegral_monomial_mul_le 3 hcont4 fun s hs ↦ hM₄ s (hsub hs)
    linarith [show (1 / 6 : ℝ) * (M₄ * |x - t_n| ^ (3 + 1) / (3 + 1 : ℝ)) =
      (1 / 24 : ℝ) * M₄ * |x - t_n| ^ 4 by norm_num; ring]
  have hp := htaylor3 (t_n + dt) ⟨by linarith, le_rfl⟩
  have hm := htaylor3 (t_n - dt) ⟨le_rfl, by linarith⟩
  rw [show t_n + dt - t_n = dt by ring, abs_of_pos hdt] at hp
  rw [show t_n - dt - t_n = -dt by ring, abs_neg, abs_of_pos hdt] at hm
  set R_p := y (t_n + dt) - (y t_n + dt * deriv y t_n +
    (1 / 2 : ℝ) * dt ^ 2 * deriv (deriv y) t_n + (1 / 6 : ℝ) * dt ^ 3 * deriv (deriv (deriv y)) t_n)
  set R_m := y (t_n - dt) - (y t_n + (-dt) * deriv y t_n +
    (1 / 2 : ℝ) * (-dt) ^ 2 * deriv (deriv y) t_n +
    (1 / 6 : ℝ) * (-dt) ^ 3 * deriv (deriv (deriv y)) t_n)
  have hsum_abs : |(y (t_n + dt) - 2 * y t_n + y (t_n - dt)) - dt ^ 2 * deriv (deriv y) t_n| ≤
      (1 / 12 : ℝ) * M₄ * dt ^ 4 := by
    rw [show (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) - dt ^ 2 * deriv (deriv y) t_n =
      R_p + R_m by dsimp [R_p, R_m]; ring]
    exact (abs_add_le R_p R_m).trans (by linarith)
  rw [show (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 - deriv (deriv y) t_n =
      ((y (t_n + dt) - 2 * y t_n + y (t_n - dt)) - dt ^ 2 * deriv (deriv y) t_n) / dt ^ 2 by
      field_simp [hdt.ne'],
    abs_div, abs_of_pos (sq_pos_of_pos hdt), div_le_iff₀ (sq_pos_of_pos hdt)]
  linarith [show (1 / 12 : ℝ) * M₄ * dt ^ 2 * dt ^ 2 = (1 / 12 : ℝ) * M₄ * dt ^ 4 by ring]

private lemma abs_nonneg_three_comb {w₁ w₂ w₃ r₁ r₂ r₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) :
    |w₁ * r₁ + w₂ * r₂ + w₃ * r₃| ≤ w₁ * |r₁| + w₂ * |r₂| + w₃ * |r₃| := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_of_nonneg hw₁, abs_mul, abs_of_nonneg hw₂]
  · rw [abs_mul, abs_of_nonneg hw₃]

/-- Second-order $O(\Delta t^2)$ consistency of the continuous $\alpha$-shifted HHT-$\alpha$
three-step operator for all `α ∈ [-1 / 3, 0]`: if `y ∈ C^4(ℝ)` satisfies `|y''''(s)| ≤ M₄` on
`[t_n - 2 * dt, t_n + dt]` with `0 < dt`, then
`|hhtShiftedTruncationDefect α dt y t_n| ≤ (1 / 3) * M₄ * dt ^ 2`. -/
theorem abs_hhtShiftedTruncationDefect_le {α dt t_n M₄ : ℝ} {y : ℝ → ℝ}
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) (hdt : 0 < dt) (hy : ContDiff ℝ 4 y)
    (hM₄ : ∀ s ∈ Set.Icc (t_n - 2 * dt) (t_n + dt), |(deriv^[4] y) s| ≤ M₄) :
    |hhtShiftedTruncationDefect α dt y t_n| ≤ (1 / 3 : ℝ) * M₄ * dt ^ 2 := by
  have hM_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ t_n ⟨by linarith, by linarith⟩)
  have hcd := abs_central_diff_sub_second_deriv_le hdt hy fun s hs ↦
    hM₄ s ⟨by linarith [hs.1], hs.2⟩
  have hR1 := abs_taylor_one_shift_le hdt hy hM₄ (c := 1 + α) (by linarith [hα.1])
    (by linarith [hα.2])
  have hR0 := abs_taylor_one_shift_le hdt hy hM₄ (c := α) (by linarith [hα.1]) (by linarith [hα.2])
  have hRm1 := abs_taylor_one_shift_le hdt hy hM₄ (c := α - 1) (by linarith [hα.1])
    (by linarith [hα.2])
  let g := deriv (deriv y)
  set E_cd := (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 - g t_n
  set R₁ := g (t_n + (1 + α) * dt) - g t_n - (1 + α) * dt * deriv g t_n
  set R₀ := g (t_n + α * dt) - g t_n - α * dt * deriv g t_n
  set R_m1 := g (t_n + (α - 1) * dt) - g t_n - (α - 1) * dt * deriv g t_n
  have hident : hhtShiftedTruncationDefect α dt y t_n =
      E_cd - ((1 - α) ^ 2 / 4 * R₁ + (1 - α ^ 2) / 2 * R₀ + (1 + α) ^ 2 / 4 * R_m1) := by
    rw [hhtShiftedTruncationDefect_apply, show t_n + dt + α * dt = t_n + (1 + α) * dt by ring,
      show t_n - dt + α * dt = t_n + (α - 1) * dt by ring]
    dsimp only [E_cd, R₁, R₀, R_m1, g]; ring
  have hw1_nn : 0 ≤ (1 - α) ^ 2 / 4 := by positivity
  have hw0_nn : 0 ≤ (1 - α ^ 2) / 2 := by nlinarith [hα.1, hα.2]
  have hwm1_nn : 0 ≤ (1 + α) ^ 2 / 4 := by positivity
  have hsum := (abs_nonneg_three_comb hw1_nn hw0_nn hwm1_nn).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hR1 hw1_nn)
      (mul_le_mul_of_nonneg_left hR0 hw0_nn)) (mul_le_mul_of_nonneg_left hRm1 hwm1_nn))
  have hsimp : (1 - α) ^ 2 / 4 * ((1 / 2 : ℝ) * M₄ * ((1 + α) * dt) ^ 2) +
      (1 - α ^ 2) / 2 * ((1 / 2 : ℝ) * M₄ * (α * dt) ^ 2) +
      (1 + α) ^ 2 / 4 * ((1 / 2 : ℝ) * M₄ * ((α - 1) * dt) ^ 2) =
      ((1 - α ^ 2) / 4) * (M₄ * dt ^ 2) := by ring
  have hα_le : (1 - α ^ 2) / 4 ≤ 1 / 4 := by nlinarith [sq_nonneg α]
  have hw_le : |(1 - α) ^ 2 / 4 * R₁ + (1 - α ^ 2) / 2 * R₀ + (1 + α) ^ 2 / 4 * R_m1| ≤
      (1 / 4 : ℝ) * M₄ * dt ^ 2 :=
    (hsum.trans_eq hsimp).trans (by nlinarith [mul_nonneg hM_nn (sq_nonneg dt)])
  rw [hident]
  exact (abs_sub _ _).trans (by linarith)

/-- Second-order $O(\Delta t^2)$ consistency of the repaired three-step HHT-$\alpha$ discrete
truncation defect for all `α ∈ [-1 / 3, 0]`: the `y''(t_n)` and `dt * y'''(t_n)` Taylor moments
cancel identically, yielding `|hhtTruncationDefect α dt y t_n| ≤ (5 / 12) * M₄ * dt ^ 2`. -/
theorem abs_hhtTruncationDefect_le {α dt t_n M₄ : ℝ} {y : ℝ → ℝ}
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) 0) (hdt : 0 < dt) (hy : ContDiff ℝ 4 y)
    (hM₄ : ∀ s ∈ Set.Icc (t_n - 2 * dt) (t_n + dt), |(deriv^[4] y) s| ≤ M₄) :
    |hhtTruncationDefect α dt y t_n| ≤ (5 / 12 : ℝ) * M₄ * dt ^ 2 := by
  have hM_nn : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄ t_n ⟨by linarith, by linarith⟩)
  have hcd := abs_central_diff_sub_second_deriv_le hdt hy fun s hs ↦
    hM₄ s ⟨by linarith [hs.1], hs.2⟩
  have hR1 := abs_taylor_one_shift_le hdt hy hM₄ (c := 1) (by norm_num) le_rfl
  have hRm1 := abs_taylor_one_shift_le hdt hy hM₄ (c := -1) (by norm_num) (by norm_num)
  have hRm2 := abs_taylor_one_shift_le hdt hy hM₄ (c := -2) le_rfl (by norm_num)
  rw [one_mul] at hR1
  rw [show t_n + (-1 : ℝ) * dt = t_n - dt by ring] at hRm1
  rw [show t_n + (-2 : ℝ) * dt = t_n - 2 * dt by ring] at hRm2
  let g := deriv (deriv y)
  set E_cd := (y (t_n + dt) - 2 * y t_n + y (t_n - dt)) / dt ^ 2 - g t_n
  set D₁ := g (t_n + dt) - g t_n - dt * deriv g t_n
  set D_m1 := g (t_n - dt) - g t_n - (-1 : ℝ) * dt * deriv g t_n
  set D_m2 := g (t_n - 2 * dt) - g t_n - (-2 : ℝ) * dt * deriv g t_n
  let c₁ := (1 - α) ^ 2 * (1 + α) / 4
  let c_m1 := ((1 - α ^ 2) / 2) * (-α) + ((1 + α) ^ 2 / 4) * (1 + α)
  let c_m2 := ((1 + α) ^ 2 / 4) * (-α)
  have hident : hhtTruncationDefect α dt y t_n = E_cd - (c₁ * D₁ + c_m1 * D_m1 + c_m2 * D_m2) := by
    rw [hhtTruncationDefect_apply]; dsimp only [E_cd, D₁, D_m1, D_m2, c₁, c_m1, c_m2, g]; ring
  have hc1_nn : 0 ≤ c₁ := by dsimp only [c₁]; nlinarith [sq_nonneg (1 - α), hα.1]
  have hcm1_nn : 0 ≤ c_m1 := by
    dsimp only [c_m1]
    have h1 : 0 ≤ 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
    have h2 : 0 ≤ 1 + α := by linarith [hα.1]
    have h3 : 0 ≤ -α := by linarith [hα.2]
    positivity
  have hcm2_nn : 0 ≤ c_m2 := mul_nonneg (by positivity) (by linarith [hα.2])
  have hsum := (abs_nonneg_three_comb hc1_nn hcm1_nn hcm2_nn).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hR1 hc1_nn)
      (mul_le_mul_of_nonneg_left hRm1 hcm1_nn)) (mul_le_mul_of_nonneg_left hRm2 hcm2_nn))
  have hsimp : c₁ * ((1 / 2 : ℝ) * M₄ * dt ^ 2) +
      c_m1 * ((1 / 2 : ℝ) * M₄ * ((-1 : ℝ) * dt) ^ 2) +
      c_m2 * ((1 / 2 : ℝ) * M₄ * ((-2 : ℝ) * dt) ^ 2) =
      ((1 - 2 * α - 3 * α ^ 2) / 4) * (M₄ * dt ^ 2) := by dsimp only [c₁, c_m1, c_m2]; ring
  have hpoly : (1 - 2 * α - 3 * α ^ 2) / 4 ≤ 1 / 3 := by nlinarith [sq_nonneg (3 * α + 1)]
  have hw_le : |c₁ * D₁ + c_m1 * D_m1 + c_m2 * D_m2| ≤ (1 / 3 : ℝ) * M₄ * dt ^ 2 :=
    (hsum.trans_eq hsimp).trans (by nlinarith [mul_nonneg hM_nn (sq_nonneg dt)])
  rw [hident]
  exact (abs_sub _ _).trans (by linarith)

/-- Concrete specialization of `abs_hhtTruncationDefect_le` to the damping parameter
`α = -1 / 20` (`-0.05`). -/
theorem abs_hhtTruncationDefect_benchmark_le {dt t_n M₄ : ℝ} {y : ℝ → ℝ}
    (hdt : 0 < dt) (hy : ContDiff ℝ 4 y)
    (hM₄ : ∀ s ∈ Set.Icc (t_n - 2 * dt) (t_n + dt), |(deriv^[4] y) s| ≤ M₄) :
    |hhtTruncationDefect (-1 / 20) dt y t_n| ≤ (5 / 12 : ℝ) * M₄ * dt ^ 2 :=
  abs_hhtTruncationDefect_le ⟨by norm_num, by norm_num⟩ hdt hy hM₄

/-! ### 4. Parametric Wave-Speed Steepening and Nonlinearity Threshold Filter -/

/-- Traveling-wave d'Alembert stress superposition `gLeft (x + t / √ρ) + gRight (x - t / √ρ)` for a
linear-baseline (`b = 0`) medium of mass density `ρ`. -/
noncomputable def dAlembertStress (ρ : ℝ) (gLeft gRight : ℝ → ℝ) (x t : ℝ) : ℝ :=
  gLeft (x + t / Real.sqrt ρ) + gRight (x - t / Real.sqrt ρ)

/-- Function-level unfolding of `dAlembertStress`. -/
theorem dAlembertStress_def (ρ : ℝ) (gLeft gRight : ℝ → ℝ) :
    dAlembertStress ρ gLeft gRight =
      fun x t ↦ gLeft (x + t / Real.sqrt ρ) + gRight (x - t / Real.sqrt ρ) := by rfl

@[simp, grind =]
theorem dAlembertStress_apply (ρ : ℝ) (gLeft gRight : ℝ → ℝ) (x t : ℝ) :
    dAlembertStress ρ gLeft gRight x t =
      gLeft (x + t / Real.sqrt ρ) + gRight (x - t / Real.sqrt ρ) := by rfl

/-- In the linear elastic baseline `b = 0` with `0 < ρ` and `0 < a`, any `C^2(ℝ)` leftward and
rightward pulse profiles `gLeft, gRight` define an exact solution `dAlembertStress ρ gLeft gRight`
to the one-dimensional stress wave equation `∂_{xx} σ = ρ * ∂_{tt} [strainLimiting1D a 0 σ]`. -/
theorem dAlembertStress_solves_linear_wave {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    {gLeft gRight : ℝ → ℝ} (hgL : ContDiff ℝ 2 gLeft) (hgR : ContDiff ℝ 2 gRight) (x t : ℝ) :
    deriv (deriv (fun y ↦ dAlembertStress ρ gLeft gRight y t)) x =
      ρ * deriv (deriv (fun s ↦ strainLimiting1D a 0 (dAlembertStress ρ gLeft gRight x s))) t := by
  have hgL1 : ContDiff ℝ 1 gLeft := hgL.of_le one_le_two
  have hgR1 : ContDiff ℝ 1 gRight := hgR.of_le one_le_two
  rw [show (fun s ↦ strainLimiting1D a 0 (dAlembertStress ρ gLeft gRight x s)) =
      fun s ↦ dAlembertStress ρ gLeft gRight x s from funext fun _ ↦ strainLimiting1D_zero_b ha _]
  set c : ℝ := 1 / Real.sqrt ρ
  have hx1 : deriv (fun y ↦ dAlembertStress ρ gLeft gRight y t) =
      fun y ↦ deriv gLeft (y + t / Real.sqrt ρ) + deriv gRight (y - t / Real.sqrt ρ) := by
    ext y
    have hL : HasDerivAt (fun z ↦ gLeft (z + t / Real.sqrt ρ))
        (deriv gLeft (y + t / Real.sqrt ρ) * 1) y :=
      (hgL1.differentiable one_ne_zero _).hasDerivAt.comp y
        ((hasDerivAt_id' y).add_const (t / Real.sqrt ρ))
    have hR : HasDerivAt (fun z ↦ gRight (z - t / Real.sqrt ρ))
        (deriv gRight (y - t / Real.sqrt ρ) * 1) y :=
      (hgR1.differentiable one_ne_zero _).hasDerivAt.comp y
        ((hasDerivAt_id' y).sub_const (t / Real.sqrt ρ))
    simpa only [dAlembertStress_apply, mul_one] using (hL.fun_add hR).deriv
  have hx2 : deriv (deriv (fun y ↦ dAlembertStress ρ gLeft gRight y t)) x =
      deriv (deriv gLeft) (x + t / Real.sqrt ρ) + deriv (deriv gRight) (x - t / Real.sqrt ρ) := by
    rw [hx1]
    have hL : HasDerivAt (fun z ↦ deriv gLeft (z + t / Real.sqrt ρ))
        (deriv (deriv gLeft) (x + t / Real.sqrt ρ) * 1) x :=
      (hgL.deriv'.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const (t / Real.sqrt ρ))
    have hR : HasDerivAt (fun z ↦ deriv gRight (z - t / Real.sqrt ρ))
        (deriv (deriv gRight) (x - t / Real.sqrt ρ) * 1) x :=
      (hgR.deriv'.differentiable one_ne_zero _).hasDerivAt.comp x
        ((hasDerivAt_id' x).sub_const (t / Real.sqrt ρ))
    simpa only [mul_one] using (hL.fun_add hR).deriv
  have h_affL : ∀ τ, HasDerivAt (fun r ↦ x + r / Real.sqrt ρ) c τ := fun τ ↦
    (((hasDerivAt_id' τ).div_const (Real.sqrt ρ)).const_add x).congr_deriv (by ring)
  have h_affR : ∀ τ, HasDerivAt (fun r ↦ x - r / Real.sqrt ρ) (-c) τ := fun τ ↦
    ((hasDerivAt_const τ x).fun_sub ((hasDerivAt_id' τ).div_const (Real.sqrt ρ))).congr_deriv
      (by dsimp [c]; ring)
  have ht1 : deriv (fun s ↦ dAlembertStress ρ gLeft gRight x s) =
      fun s ↦ c * deriv gLeft (x + s / Real.sqrt ρ) - c * deriv gRight (x - s / Real.sqrt ρ) := by
    ext s
    have hL := (hgL1.differentiable one_ne_zero _).hasDerivAt.comp s (h_affL s)
    have hR := (hgR1.differentiable one_ne_zero _).hasDerivAt.comp s (h_affR s)
    exact ((hL.fun_add hR).congr_deriv (by ring)).deriv
  have ht2 : deriv (deriv (fun s ↦ dAlembertStress ρ gLeft gRight x s)) t =
      c ^ 2 * (deriv (deriv gLeft) (x + t / Real.sqrt ρ) +
        deriv (deriv gRight) (x - t / Real.sqrt ρ)) := by
    rw [ht1]
    have hL := ((hgL.deriv'.differentiable one_ne_zero _).hasDerivAt.comp t (h_affL t)).const_mul c
    have hR := ((hgR.deriv'.differentiable one_ne_zero _).hasDerivAt.comp t (h_affR t)).const_mul c
    exact ((hL.fun_sub hR).congr_deriv (by ring)).deriv
  have hρc : ρ * c ^ 2 = 1 := by
    dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt hρ.le, mul_div_cancel₀ 1 hρ.ne']
  rw [hx2, ht2, ← mul_assoc, hρc, one_mul]

/-- Constant unit stress-wave speed `stressWaveSpeed 1 (3 / 2) 0 σ = 1` in the linear benchmark
`ρ = 1`, `a = 3 / 2`, `b = 0`. -/
theorem stressWaveSpeed_linear_benchmark (σ : ℝ) :
    stressWaveSpeed 1 (3 / 2) 0 σ = 1 := by
  rw [stressWaveSpeed_zero_b zero_lt_one (by norm_num : (0 : ℝ) < 3 / 2), Real.sqrt_one, div_one]

/-- Exact distortion-free leftward pulse translation at unit density `ρ = 1`: a pure leftward
d'Alembert stress wave `dAlembertStress 1 gLeft 0` satisfies `σ(x - t, t) = gLeft x`. -/
theorem dAlembertStress_leftward_translation (gLeft : ℝ → ℝ) (x t : ℝ) :
    dAlembertStress 1 gLeft 0 (x - t) t = gLeft x := by
  rw [dAlembertStress_apply, Real.sqrt_one, div_one, sub_add_cancel, Pi.zero_apply, add_zero]

/-- Strict stress-amplitude monotonicity of `stressWaveSpeed`: for `0 < ρ`, `0 < a`, and `0 < b`,
`|σ₁| < |σ₂| → c(σ₁) < c(σ₂)`, causing nonlinear wavefront steepening. -/
theorem stressWaveSpeed_lt_of_abs_lt {ρ a b σ₁ σ₂ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hσ : |σ₁| < |σ₂|) :
    stressWaveSpeed ρ a b σ₁ < stressWaveSpeed ρ a b σ₂ := by
  rw [stressWaveSpeed_eq_rpow hρ ha hb.le σ₁, stressWaveSpeed_eq_rpow hρ ha hb.le σ₂]
  have hpow : (b * |σ₁|) ^ a < (b * |σ₂|) ^ a :=
    Real.rpow_lt_rpow (mul_nonneg hb.le (abs_nonneg σ₁)) (mul_lt_mul_of_pos_left hσ hb) ha
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity))
    (one_div_pos.mpr (Real.sqrt_pos_of_pos hρ))

/-- Strict monotonicity of `stressWaveSpeed ρ a b` on `[0, ∞)` for `0 < ρ`, `0 < a`, and `0 < b`. -/
theorem stressWaveSpeed_strictMonoOn_nonneg {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (stressWaveSpeed ρ a b) (Set.Ici 0) :=
  fun _σ₁ h₁ _σ₂ h₂ hlt ↦
    stressWaveSpeed_lt_of_abs_lt hρ ha hb ((abs_of_nonneg h₁).symm ▸ (abs_of_nonneg h₂).symm ▸ hlt)

/-- Exact stress derivative of `stressWaveSpeed ρ a b` at any positive stress `0 < σ` for `0 < ρ`,
`0 < a`, and `0 < b`. -/
theorem hasDerivAt_stressWaveSpeed_pos {ρ a b σ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 < σ) :
    HasDerivAt (stressWaveSpeed ρ a b)
      (((a + 1) / (2 * Real.sqrt ρ)) * b * (b * σ) ^ (a - 1) *
        (1 + (b * σ) ^ a) ^ ((1 - a) / (2 * a))) σ := by
  have hbs : 0 < b * σ := mul_pos hb hσ
  have hu_pos : 0 < 1 + (b * σ) ^ a := by positivity
  have h_u : HasDerivAt (fun x : ℝ ↦ 1 + (b * x) ^ a) (b * a * (b * σ) ^ (a - 1)) σ :=
    ((((hasDerivAt_id' σ).const_mul b).rpow_const (Or.inl hbs.ne')).const_add 1).congr_deriv
      (by ring)
  have h_rpow : HasDerivAt
      (fun x : ℝ ↦ (1 / Real.sqrt ρ) * (1 + (b * x) ^ a) ^ ((a + 1) / (2 * a)))
      ((1 / Real.sqrt ρ) * ((b * a * (b * σ) ^ (a - 1)) * ((a + 1) / (2 * a)) *
        (1 + (b * σ) ^ a) ^ ((a + 1) / (2 * a) - 1))) σ :=
    (h_u.rpow_const (Or.inl hu_pos.ne')).const_mul (1 / Real.sqrt ρ)
  have heq : (fun x : ℝ ↦ (1 / Real.sqrt ρ) * (1 + (b * x) ^ a) ^ ((a + 1) / (2 * a))) =ᶠ[nhds σ]
      stressWaveSpeed ρ a b := by
    filter_upwards [Ioi_mem_nhds hσ] with x hx
    rw [stressWaveSpeed_eq_rpow hρ ha hb.le x, abs_of_pos hx]
  refine (h_rpow.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hexp : (a + 1) / (2 * a) - 1 = (1 - a) / (2 * a) := by field_simp [ha.ne']; ring
  have hcoef : (1 / Real.sqrt ρ) * ((b * a * (b * σ) ^ (a - 1)) * ((a + 1) / (2 * a))) =
      ((a + 1) / (2 * Real.sqrt ρ)) * b * (b * σ) ^ (a - 1) := by
    field_simp [ha.ne', (Real.sqrt_pos_of_pos hρ).ne']
  rw [hexp, ← mul_assoc, hcoef]

/-- Genuine nonlinearity of the stress wave equation on `(0, ∞)`: for `0 < ρ`, `0 < a`, `0 < b`,
and `0 < σ`, `0 < deriv (stressWaveSpeed ρ a b) σ`. -/
theorem deriv_stressWaveSpeed_pos {ρ a b σ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 < σ) :
    0 < deriv (stressWaveSpeed ρ a b) σ := by
  rw [(hasDerivAt_stressWaveSpeed_pos hρ ha hb hσ).deriv]
  have hbs : 0 < b * σ := mul_pos hb hσ
  positivity

/-- Strict monotonicity of `stressWaveSpeed ρ a b σ` in `b` for `0 < ρ`, `0 < a`, `σ ≠ 0`, and
`0 ≤ b₁ < b₂`. -/
theorem stressWaveSpeed_lt_of_b_lt {ρ a b₁ b₂ σ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hσ : σ ≠ 0)
    (hb₁ : 0 ≤ b₁) (hbb : b₁ < b₂) :
    stressWaveSpeed ρ a b₁ σ < stressWaveSpeed ρ a b₂ σ := by
  rw [stressWaveSpeed_eq_rpow hρ ha hb₁ σ, stressWaveSpeed_eq_rpow hρ ha (hb₁.trans hbb.le) σ]
  have hpow : (b₁ * |σ|) ^ a < (b₂ * |σ|) ^ a :=
    Real.rpow_lt_rpow (mul_nonneg hb₁ (abs_nonneg σ))
      (mul_lt_mul_of_pos_right hbb (abs_pos.mpr hσ)) ha
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity))
    (one_div_pos.mpr (Real.sqrt_pos_of_pos hρ))

/-- Parametric benchmark ordering across `b = 0, 1, 5, 10` at `ρ = 1`, `a = 3 / 2`, and `σ ≠ 0`. -/
theorem stressWaveSpeed_benchmark_chain_b {σ : ℝ} (hσ : σ ≠ 0) :
    stressWaveSpeed 1 (3 / 2) 0 σ = 1 ∧
      stressWaveSpeed 1 (3 / 2) 0 σ < stressWaveSpeed 1 (3 / 2) 1 σ ∧
      stressWaveSpeed 1 (3 / 2) 1 σ < stressWaveSpeed 1 (3 / 2) 5 σ ∧
      stressWaveSpeed 1 (3 / 2) 5 σ < stressWaveSpeed 1 (3 / 2) 10 σ := by
  have ha : (0 : ℝ) < 3 / 2 := by norm_num
  exact ⟨stressWaveSpeed_linear_benchmark σ,
    stressWaveSpeed_lt_of_b_lt zero_lt_one ha hσ le_rfl zero_lt_one,
    stressWaveSpeed_lt_of_b_lt zero_lt_one ha hσ zero_le_one (by norm_num),
    stressWaveSpeed_lt_of_b_lt zero_lt_one ha hσ (by norm_num) (by norm_num)⟩

private lemma one_sub_one_add_rpow_neg_le {p u : ℝ} (hp : 0 < p) (hu : 0 ≤ u) :
    1 - (1 + u) ^ (-p) ≤ p * u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · have hderiv : ∀ t ∈ Set.Ioo 0 u,
        HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-p)) (-p * (1 + t) ^ (-p - 1)) t := fun t ht ↦
      (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl (by linarith [ht.1]))).congr_deriv
        (by ring)
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-p)) (Set.Icc 0 u) :=
      ((continuous_const.add continuous_id).continuousOn).rpow_const fun s hs ↦
        Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hs.1])
    obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ (1 + s) ^ (-p))
      (fun t ↦ -p * (1 + t) ^ (-p - 1)) hu_pos hcont hderiv
    rw [add_zero, Real.one_rpow, sub_zero, eq_div_iff hu_pos.ne'] at hmvt
    have hrpow_le : (1 + c) ^ (-p - 1) ≤ 1 := by
      rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg (by linarith [hc.1])]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [hc.1]) (by positivity))
    have hprod_le : p * (1 + c) ^ (-p - 1) * u ≤ p * u :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hrpow_le) hu_pos.le
    linarith

/-- Quantitative power-law bound on the constitutive strain deviation from linearity: for `0 < a`
and `0 ≤ b`, `|strainLimiting1D a b σ - σ| ≤ (|σ| / a) * (b * |σ|) ^ a`. -/
theorem abs_strainLimiting1D_sub_self_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    |strainLimiting1D a b σ - σ| ≤ (|σ| / a) * (b * |σ|) ^ a := by
  set u : ℝ := (b * |σ|) ^ a
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (mul_nonneg hb (abs_nonneg σ)) a
  have h1u_pos : 0 < 1 + u := by linarith
  have hrew : strainLimiting1D a b σ - σ = σ * ((1 + u) ^ (-(1 / a)) - 1) := by
    rw [strainLimiting1D_apply, Real.rpow_neg h1u_pos.le, div_eq_mul_inv]; ring
  have hrpow_le : (1 + u) ^ (-(1 / a)) ≤ 1 := by
    rw [Real.rpow_neg h1u_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by positivity))
  rw [hrew, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrpow_le)]
  exact (mul_le_mul_of_nonneg_left (one_sub_one_add_rpow_neg_le (one_div_pos.mpr ha) hu_nn)
    (abs_nonneg σ)).trans_eq (by ring)

/-- Quantitative two-sided power-law bounds on the tangent compliance deviation from unity: for
`0 < a` and `0 ≤ b`, `0 ≤ 1 - tangentCompliance1D a b σ ≤ ((a + 1) / a) * (b * |σ|) ^ a`. -/
theorem one_sub_tangentCompliance1D_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (σ : ℝ) :
    0 ≤ 1 - tangentCompliance1D a b σ ∧
      1 - tangentCompliance1D a b σ ≤ ((a + 1) / a) * (b * |σ|) ^ a := by
  refine ⟨sub_nonneg.mpr (tangentCompliance1D_le_one ha hb σ), ?_⟩
  rw [tangentCompliance1D_apply, show 1 + 1 / a = (a + 1) / a by field_simp [ha.ne']]
  exact one_sub_one_add_rpow_neg_le (by positivity)
    (Real.rpow_nonneg (mul_nonneg hb (abs_nonneg σ)) a)

private lemma tendsto_rpow_atTop_zero_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun a : ℝ ↦ r ^ a) Filter.atTop (nhds 0) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
    exact (Real.zero_rpow ha.ne').symm
  · exact (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (Real.log_neg hr_pos hr1) Filter.tendsto_id)).congr
      fun a ↦ (Real.rpow_def_of_pos hr_pos a).symm

/-- Sub-threshold asymptotic strain linearization: whenever `0 ≤ b` and `b * |σ| < 1`,
`strainLimiting1D a b σ → σ` as `a → +∞`. -/
theorem tendsto_strainLimiting1D_atTop_a {b σ : ℝ} (hb : 0 ≤ b) (hσ : b * |σ| < 1) :
    Filter.Tendsto (fun a ↦ strainLimiting1D a b σ) Filter.atTop (nhds σ) := by
  have hr0 : 0 ≤ b * |σ| := mul_nonneg hb (abs_nonneg σ)
  have hzero : Filter.Tendsto (fun a : ℝ ↦ |σ| * (b * |σ|) ^ a) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_atTop_zero_of_lt_one hr0 hσ).const_mul |σ|
  have hdiff : Filter.Tendsto (fun a : ℝ ↦ strainLimiting1D a b σ - σ) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha
    rw [Real.norm_eq_abs]
    exact (abs_strainLimiting1D_sub_self_le (zero_lt_one.trans_le ha) hb σ).trans
      (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg σ) ha) (Real.rpow_nonneg hr0 a))
  have hsum := (tendsto_const_nhds (x := σ)).add hdiff
  rw [add_zero] at hsum
  exact hsum.congr fun a ↦ by ring

/-- Sub-threshold asymptotic compliance linearization: whenever `0 ≤ b` and `b * |σ| < 1`,
`tangentCompliance1D a b σ → 1` as `a → +∞`. -/
theorem tendsto_tangentCompliance1D_atTop_a {b σ : ℝ} (hb : 0 ≤ b) (hσ : b * |σ| < 1) :
    Filter.Tendsto (fun a ↦ tangentCompliance1D a b σ) Filter.atTop (nhds 1) := by
  have hr0 : 0 ≤ b * |σ| := mul_nonneg hb (abs_nonneg σ)
  have hzero : Filter.Tendsto (fun a : ℝ ↦ 2 * (b * |σ|) ^ a) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_atTop_zero_of_lt_one hr0 hσ).const_mul 2
  have hdiff :
      Filter.Tendsto (fun a : ℝ ↦ 1 - tangentCompliance1D a b σ) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with a ha
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    have hbds := one_sub_tangentCompliance1D_bounds ha_pos hb σ
    rw [Real.norm_eq_abs, abs_of_nonneg hbds.1]
    exact hbds.2.trans (mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ ha_pos]; linarith)
      (Real.rpow_nonneg hr0 a))
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  rw [sub_zero] at hsub
  exact hsub.congr fun a ↦ by ring

/-- Sub-threshold asymptotic wave-speed linearization: whenever `0 < ρ`, `0 ≤ b`, and
`b * |σ| < 1`, `stressWaveSpeed ρ a b σ → 1 / √ρ` as `a → +∞`. -/
theorem tendsto_stressWaveSpeed_atTop_a {ρ b σ : ℝ} (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hσ : b * |σ| < 1) :
    Filter.Tendsto (fun a ↦ stressWaveSpeed ρ a b σ) Filter.atTop (nhds (1 / Real.sqrt ρ)) := by
  have hmul : Filter.Tendsto (fun a ↦ ρ * tangentCompliance1D a b σ) Filter.atTop (nhds ρ) := by
    simpa only [mul_one] using (tendsto_tangentCompliance1D_atTop_a hb hσ).const_mul ρ
  have hsqrt := (Real.continuous_sqrt.continuousAt (x := 1 / ρ)).tendsto.comp
    (tendsto_const_nhds.div hmul hρ.ne')
  rw [Real.sqrt_div zero_le_one ρ, Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun a ↦ (stressWaveSpeed_apply ρ a b σ).symm

/-- Strict exponent antitonicity in the sub-threshold regime `0 < b * |σ| < 1`: for `0 < ρ`,
`0 < b`, `σ ≠ 0`, `b * |σ| < 1`, and `0 < a₂ < a₁`,
`stressWaveSpeed ρ a₁ b σ < stressWaveSpeed ρ a₂ b σ`. -/
theorem stressWaveSpeed_lt_of_a_gt_subthreshold {ρ a₁ a₂ b σ : ℝ} (hρ : 0 < ρ) (hb : 0 < b)
    (hσ0 : σ ≠ 0) (hσ1 : b * |σ| < 1) (ha₂ : 0 < a₂) (haa : a₂ < a₁) :
    stressWaveSpeed ρ a₁ b σ < stressWaveSpeed ρ a₂ b σ := by
  have ha₁ : 0 < a₁ := ha₂.trans haa
  rw [stressWaveSpeed_eq_rpow hρ ha₁ hb.le σ, stressWaveSpeed_eq_rpow hρ ha₂ hb.le σ]
  set r : ℝ := b * |σ|
  have hr_pos : 0 < r := mul_pos hb (abs_pos.mpr hσ0)
  have hrpow_base : r ^ a₁ < r ^ a₂ := Real.rpow_lt_rpow_of_exponent_gt hr_pos hσ1 haa
  have h1_lt : 1 < 1 + r ^ a₂ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hr_pos a₂)
  have hexp_lt : (a₁ + 1) / (2 * a₁) < (a₂ + 1) / (2 * a₂) := by
    have h1 : (a₁ + 1) / (2 * a₁) = (1 / 2 : ℝ) + 1 / (2 * a₁) := by field_simp [ha₁.ne']
    have h2 : (a₂ + 1) / (2 * a₂) = (1 / 2 : ℝ) + 1 / (2 * a₂) := by field_simp [ha₂.ne']
    rw [h1, h2]
    exact add_lt_add_right
      (one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < 2 * a₂)
        (by linarith : 2 * a₂ < 2 * a₁)) _
  exact mul_lt_mul_of_pos_left
    ((Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)).trans
      (Real.rpow_lt_rpow_of_exponent_lt h1_lt hexp_lt))
    (one_div_pos.mpr (Real.sqrt_pos_of_pos hρ))

/-- Concrete small-strain (`σ = 1 / 50`) threshold-filter benchmark at `ρ = 1` and `b = 1` across
exponents `a = 3, 5, 10`: `1 < c(a = 10) < c(a = 5) < c(a = 3) < 1 + 1 / 100000`. -/
theorem stressWaveSpeed_small_strain_filter_benchmark :
    0 < stressWaveSpeed 1 10 1 (1 / 50) - 1 ∧
      stressWaveSpeed 1 10 1 (1 / 50) < stressWaveSpeed 1 5 1 (1 / 50) ∧
      stressWaveSpeed 1 5 1 (1 / 50) < stressWaveSpeed 1 3 1 (1 / 50) ∧
      stressWaveSpeed 1 3 1 (1 / 50) - 1 < 1 / 100000 := by
  have hσ0 : (1 / 50 : ℝ) ≠ 0 := by norm_num
  have hσ1 : (1 : ℝ) * |(1 / 50 : ℝ)| < 1 := by norm_num
  refine ⟨?_,
    stressWaveSpeed_lt_of_a_gt_subthreshold zero_lt_one zero_lt_one hσ0 hσ1 (by norm_num)
      (by norm_num),
    stressWaveSpeed_lt_of_a_gt_subthreshold zero_lt_one zero_lt_one hσ0 hσ1 (by norm_num)
      (by norm_num), ?_⟩
  · have hlt := lt_stressWaveSpeed zero_lt_one (by norm_num : (0 : ℝ) < 10) zero_lt_one hσ0
    rw [Real.sqrt_one, div_one] at hlt; linarith
  · rw [stressWaveSpeed_eq_rpow zero_lt_one (by norm_num : (0 : ℝ) < 3) zero_le_one (1 / 50),
      Real.sqrt_one, div_one, one_mul, show (1 : ℝ) * |(1 / 50 : ℝ)| = 1 / 50 by norm_num,
      show (1 / 50 : ℝ) ^ (3 : ℝ) = 1 / 125000 by norm_num,
      show ((3 : ℝ) + 1) / (2 * 3) = 2 / 3 by norm_num]
    have hlt1 : (1 + (1 / 125000 : ℝ)) ^ (2 / 3 : ℝ) < (1 + (1 / 125000 : ℝ)) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    rw [Real.rpow_one] at hlt1; linarith

end Papers.arxiv_2601_04628
