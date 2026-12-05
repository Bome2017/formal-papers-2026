module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.GradientFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gradient-Flow Solution Benchmarks and Truncated Fourier Modes

This module constructs concrete non-degenerate `GradientFlowTrajectory` solutions — a
strictly-positive-parameter coupled equilibrium circle and the strictly dissipative non-stationary
expanding Willmore circle $R(t) = (R_0^4 + 2t)^{1/4}$ — and formalizes the truncated Fourier series
representation on the periodic material domain $[0, 2\pi)$ from H. Wang, R. Adhikari, and M. E.
Cates, *Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».coupledCircleEquilibriumTrajectory`,
  `Papers.«arxiv-2602.22977».coupledCircleEquilibriumTrajectory_properties`: non-degenerate
  strictly-positive-parameter coupled circle equilibrium with $m = 1$, $C = 1/2$, and
  $\mathcal{E} = \pi / 2$.
* `Papers.«arxiv-2602.22977».willmoreRadius`,
  `Papers.«arxiv-2602.22977».willmoreExpandingCircleCurve`,
  `Papers.«arxiv-2602.22977».willmoreExpandingCircleTrajectory`,
  `Papers.«arxiv-2602.22977».willmoreExpandingCircleTrajectory_strict_dissipation`: non-stationary
  expanding Willmore circle solving $dR/dt = 1/(2R^3)$ with strict dissipation
  $d\mathcal{E}/dt = -\pi / (2R^5) < 0$.
* `Papers.«arxiv-2602.22977».fourierTruncated`,
  `Papers.«arxiv-2602.22977».fourierTruncated_apply`,
  `Papers.«arxiv-2602.22977».fourierTruncated_periodic`,
  `Papers.«arxiv-2602.22977».contDiff_fourierTruncated`,
  `Papers.«arxiv-2602.22977».integral_deriv_fourierTruncated_eq_zero`,
  `Papers.«arxiv-2602.22977».integral_fourierTruncated_eq`: truncated Fourier series on $[0, 2\pi)$,
  evaluation, $2\pi$-periodicity, smoothness, zero-mode annihilation of $\partial_\sigma F$, and
  zero-mode loop-integral identity.

## Source correspondence

* Section II.E (`sec: nondim`, lines 409–441; `eq:evolution_gkc`, `eq:vt_vn`) and Section V.C
  (line 750): coupled gradient-flow benchmarks and monotonic free-energy dissipation.
* Section IV.A (`sec: trust_region`, lines 591–598): truncated Fourier series representation
  $F(\sigma) = a_0 + \sum_{n=1}^{N_{\mathrm{mode}}} (a_n \cos(n\sigma) + b_n \sin(n\sigma))$ on
  $\sigma \in [0, 2\pi)$.
* Appendix D.1 (`secapp: numerical`, lines 1369–1372): spectral zero-mode adjustment to match the
  prescribed total coverage $C$ while preserving higher Fourier modes ($n \ge 1$).
* Appendix D.2 (`secapp: numerical`, lines 1385–1420; lines 1394–1396): zero-mode annihilation
  $\widehat{(\partial_\sigma F)}_0 = 0$ in Fourier pseudo-spectral discretization on $S^1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Filter Topology Set Function
open scoped RealInnerProductSpace

/-! ### Section 1: Concrete Non-Degenerate Gradient-Flow Trajectories -/

/-- Non-degenerate strictly-positive-parameter coupled equilibrium trajectory: unit circle
($R = 1$, $m = 1$, $h_0 \equiv 1$) with interior uniform composition $c \equiv 1/2$, coupling
$\kappa_0 = 3$, $\alpha = 8$, and arbitrary stretching stiffness $\beta$, interface width
$\varepsilon$, and mobility $M$, where bending mismatch and chemical stress balance exactly. -/
noncomputable def coupledCircleEquilibriumTrajectory (β ε M : ℝ) :
    GradientFlowTrajectory {t : ℝ | 0 < (1 : ℝ) + 0 * t} 8 β ε 3 M (fun _ ↦ 1) where
  curve := expandingCircleCurve 1 0 0
  conc _ _ := 1 / 2
  contDiffOn_conc := contDiffOn_const
  contDiffOn_curvature := (contDiffOn_const (c := (1 : ℝ))).congr fun ⟨t, _⟩ _ ↦ by
    simp only [uncurry_apply_pair, expandingCircleCurve_curvature, zero_mul, add_zero, inv_one]
  contDiff_h₀ := contDiff_const
  contDiff_curvature_space _ _ := by
    rw [expandingCircleCurve_curvature]; exact contDiff_const
  contDiff_conc_space _ _ := contDiff_const
  contDiff_chemPotential_space _ _ := by
    simp only [expandingCircleCurve_stretch, expandingCircleCurve_curvature, zero_mul, add_zero,
      inv_one]
    rw [chemPotential_const]
    exact contDiff_const
  stretch_pos _ _ _ := by simp
  periodic_h₀ _ := rfl
  periodic_stretch _ _ _ := by simp
  periodic_curvature _ _ _ := by simp
  periodic_conc _ _ _ := rfl
  periodic_velT _ _ _ := by simp
  periodic_velN _ _ _ := by simp
  velT_eq _ _ σ := by
    simp only [expandingCircleCurve_velT, expandingCircleCurve_stretch,
      expandingCircleCurve_curvature, zero_mul, add_zero, inv_one, overdampedVelT_const]
  velN_eq _ _ σ := by
    simp only [expandingCircleCurve_velN, expandingCircleCurve_stretch,
      expandingCircleCurve_curvature, zero_mul, add_zero, inv_one, overdampedVelN_const,
      doubleWellDeriv_half, doubleWell_half]
    ring
  deriv_conc_eq _ _ σ := by
    simp only [deriv_const, expandingCircleCurve_stretch, expandingCircleCurve_curvature,
      expandingCircleCurve_velT, expandingCircleCurve_velN, zero_mul, add_zero, inv_one,
      neg_zero, chemPotential_const, concentrationEvolutionRate_const_zero]

/-- Curve component evaluation of `coupledCircleEquilibriumTrajectory`. -/
@[simp, grind =]
theorem coupledCircleEquilibriumTrajectory_curve (β ε M : ℝ) :
    (coupledCircleEquilibriumTrajectory β ε M).curve = expandingCircleCurve 1 0 0 := by rfl

/-- Concentration field evaluation of `coupledCircleEquilibriumTrajectory`. -/
@[simp, grind =]
theorem coupledCircleEquilibriumTrajectory_conc (β ε M : ℝ) :
    (coupledCircleEquilibriumTrajectory β ε M).conc = fun _ _ ↦ 1 / 2 := by rfl

/-- Evaluation of the positive-parameter coupled circle equilibrium: it is closed with turning
number $m = 1$, dimensionless coverage $C = 1/2$, and strictly positive total energy
$\mathcal{E} = \pi / 2$. -/
theorem coupledCircleEquilibriumTrajectory_properties (β ε M t : ℝ) :
    IsClosedLoop ((coupledCircleEquilibriumTrajectory β ε M).curve.stretch t)
        ((coupledCircleEquilibriumTrajectory β ε M).curve.angle t) ∧
      HasTurningNumber ((coupledCircleEquilibriumTrajectory β ε M).curve.stretch t)
        ((coupledCircleEquilibriumTrajectory β ε M).curve.curvature t) 1 ∧
      dimensionlessCoverage (fun _ ↦ 1)
        ((coupledCircleEquilibriumTrajectory β ε M).curve.stretch t)
        ((coupledCircleEquilibriumTrajectory β ε M).conc t) = 1 / 2 ∧
      ndTotalEnergy 8 β ε 3 (fun _ ↦ 1)
        ((coupledCircleEquilibriumTrajectory β ε M).curve.stretch t)
        ((coupledCircleEquilibriumTrajectory β ε M).curve.curvature t)
        ((coupledCircleEquilibriumTrajectory β ε M).conc t) = π / 2 := by
  have hcl := expandingCircleCurve_closed_and_turning 1 0 0 (t := t) (by norm_num)
  rw [coupledCircleEquilibriumTrajectory_curve, coupledCircleEquilibriumTrajectory_conc]
  refine ⟨hcl.1, hcl.2, ?_, ?_⟩
  · simp only [expandingCircleCurve_stretch, zero_mul, add_zero, dimensionlessCoverage_const_one,
      totalConcentration_const_left, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  · simp only [expandingCircleCurve_stretch, expandingCircleCurve_curvature, zero_mul, add_zero,
      inv_one]
    have hE := ndTotalEnergy_uniform (α := 8) (β := β) (ε := ε) (κ₀ := 3) (m := 1)
      (C := 1 / 2) (h_c := 1) one_ne_zero
    simp only [div_one] at hE
    rw [hE, doubleWell_half]
    ring

/-- Expanding Willmore circular radius $R(t) = (R_0^4 + 2t)^{1/4}$ solving
$\frac{dR}{dt} = \frac{1}{2 R(t)^3}$. -/
noncomputable def willmoreRadius (R₀ t : ℝ) : ℝ := (R₀ ^ 4 + 2 * t) ^ ((1 : ℝ) / 4)

private theorem willmoreRadius_pos {R₀ t : ℝ} (ht : 0 < R₀ ^ 4 + 2 * t) :
    0 < willmoreRadius R₀ t := rpow_pos_of_pos ht _

private theorem hasDerivAt_willmoreRadius {R₀ t : ℝ} (ht : 0 < R₀ ^ 4 + 2 * t) :
    HasDerivAt (willmoreRadius R₀) ((1 / 2 : ℝ) * (willmoreRadius R₀ t)⁻¹ ^ 3) t := by
  have hlin : HasDerivAt (fun s ↦ R₀ ^ 4 + 2 * s) 2 t := by
    convert (hasDerivAt_const t (R₀ ^ 4)).add ((hasDerivAt_id' t).const_mul 2) using 1
    ring
  have hrp := (hasDerivAt_rpow_const (p := (1 : ℝ) / 4) (Or.inl ht.ne')).comp t hlin
  have hfn : (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) ∘ (fun s ↦ R₀ ^ 4 + 2 * s) = willmoreRadius R₀ :=
    rfl
  rw [hfn] at hrp
  convert hrp using 1
  unfold willmoreRadius
  rw [← rpow_neg_one, ← rpow_mul ht.le, ← rpow_natCast, ← rpow_mul ht.le]
  have hexp : (1 : ℝ) / 4 * -1 * ((3 : ℕ) : ℝ) = (1 : ℝ) / 4 - 1 := by norm_num
  rw [hexp]; ring

private theorem contDiffOn_willmoreRadius (R₀ : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ willmoreRadius R₀ p.1)
      ({t : ℝ | 0 < R₀ ^ 4 + 2 * t} ×ˢ univ) := by
  have hlin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ R₀ ^ 4 + 2 * p.1) :=
    contDiff_const.add (contDiff_const.mul contDiff_fst)
  refine fun p hp ↦ ?_
  have hne : R₀ ^ 4 + 2 * p.1 ≠ 0 := ne_of_gt hp.1
  exact ((contDiffAt_rpow_const (n := 2) (Or.inl hne)).comp p hlin.contDiffAt).contDiffWithinAt

/-- Non-stationary expanding Willmore circular curve $R(t) = (R_0^4 + 2t)^{1/4}$ on the open time
domain $\{t \in \mathbb{R} \mid 0 < R_0^4 + 2t\}$, satisfying the pure Willmore gradient flow with
$v_n = -\frac{1}{2}\kappa^3$. -/
noncomputable def willmoreExpandingCircleCurve (R₀ : ℝ) :
    EvolvingPlanarCurve {t : ℝ | 0 < R₀ ^ 4 + 2 * t} where
  pos t σ := -willmoreRadius R₀ t • unitNormalVec σ
  stretch t _ := willmoreRadius R₀ t
  angle _ σ := σ
  curvature t _ := (willmoreRadius R₀ t)⁻¹
  velT _ _ := 0
  velN t _ := -(1 / 2 : ℝ) * (willmoreRadius R₀ t)⁻¹ ^ 3
  isOpen_domain :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id'))
  contDiffOn_pos :=
    (contDiffOn_willmoreRadius R₀).neg.smul
      (contDiff_unitNormalVec.comp contDiff_snd).contDiffOn
  contDiffOn_stretch := contDiffOn_willmoreRadius R₀
  contDiffOn_angle := contDiff_snd.contDiffOn
  contDiffOn_velT := contDiffOn_const
  contDiffOn_velN :=
    contDiffOn_const.mul (((contDiffOn_willmoreRadius R₀).inv fun _ hp ↦
      (willmoreRadius_pos hp.1).ne').pow 3)
  deriv_pos_σ t _ σ := by
    have hsmul : HasDerivAt (fun s ↦ -willmoreRadius R₀ t • unitNormalVec s)
        (-willmoreRadius R₀ t • (-unitTangentVec σ)) σ :=
      (hasDerivAt_unitNormalVec σ).const_smul (-willmoreRadius R₀ t)
    rw [hsmul.deriv, smul_neg, neg_smul, neg_neg]
  deriv_pos_t t ht σ := by
    have hsmul : HasDerivAt (fun t' ↦ -willmoreRadius R₀ t' • unitNormalVec σ)
        (-((1 / 2 : ℝ) * (willmoreRadius R₀ t)⁻¹ ^ 3) • unitNormalVec σ) t :=
      (hasDerivAt_willmoreRadius ht).neg.smul_const (unitNormalVec σ)
    rw [hsmul.deriv, curveVelocity_zero_left, neg_mul]
  curvature_eq t _ σ := (arcDeriv_id (fun _ ↦ willmoreRadius R₀ t) σ).symm
  stretch_ne_zero _ ht _ := (willmoreRadius_pos ht).ne'

/-- Position evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_pos (R₀ t σ : ℝ) :
    (willmoreExpandingCircleCurve R₀).pos t σ = -willmoreRadius R₀ t • unitNormalVec σ := by rfl

/-- Stretch evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_stretch (R₀ t : ℝ) :
    (willmoreExpandingCircleCurve R₀).stretch t = fun _ ↦ willmoreRadius R₀ t := by rfl

/-- Tangent-angle evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_angle (R₀ t : ℝ) :
    (willmoreExpandingCircleCurve R₀).angle t = fun σ ↦ σ := by rfl

/-- Curvature evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_curvature (R₀ t : ℝ) :
    (willmoreExpandingCircleCurve R₀).curvature t = fun _ ↦ (willmoreRadius R₀ t)⁻¹ := by rfl

/-- Tangential velocity evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_velT (R₀ t : ℝ) :
    (willmoreExpandingCircleCurve R₀).velT t = fun _ ↦ 0 := by rfl

/-- Normal velocity evaluation of `willmoreExpandingCircleCurve`. -/
@[simp, grind =]
theorem willmoreExpandingCircleCurve_velN (R₀ t : ℝ) :
    (willmoreExpandingCircleCurve R₀).velN t = fun _ ↦ -(1 / 2 : ℝ) * (willmoreRadius R₀ t)⁻¹ ^ 3 :=
  by rfl

/-- Non-stationary strictly dissipative `GradientFlowTrajectory` for the expanding Willmore circle
$R(t) = (R_0^4 + 2t)^{1/4}$ with $c \equiv 0$, $\alpha = \beta = 0$, and arbitrary
$(\varepsilon, \kappa_0, M)$. -/
noncomputable def willmoreExpandingCircleTrajectory (R₀ ε κ₀ M : ℝ) :
    GradientFlowTrajectory {t : ℝ | 0 < R₀ ^ 4 + 2 * t} 0 0 ε κ₀ M (fun _ ↦ 1) where
  curve := willmoreExpandingCircleCurve R₀
  conc _ _ := 0
  contDiffOn_conc := contDiffOn_const
  contDiffOn_curvature :=
    ((contDiffOn_willmoreRadius R₀).inv fun _ hp ↦ (willmoreRadius_pos hp.1).ne').of_le
      (by norm_num)
  contDiff_h₀ := contDiff_const
  contDiff_curvature_space _ _ := contDiff_const
  contDiff_conc_space _ _ := contDiff_const
  contDiff_chemPotential_space t _ := by
    simp only [willmoreExpandingCircleCurve_stretch, willmoreExpandingCircleCurve_curvature]
    rw [chemPotential_const]
    exact contDiff_const
  stretch_pos _ ht _ := willmoreRadius_pos ht
  periodic_h₀ _ := rfl
  periodic_stretch _ _ _ := by simp
  periodic_curvature _ _ _ := by simp
  periodic_conc _ _ _ := rfl
  periodic_velT _ _ _ := by simp
  periodic_velN _ _ _ := by simp
  velT_eq _ _ σ := by
    simp only [willmoreExpandingCircleCurve_velT, willmoreExpandingCircleCurve_stretch,
      willmoreExpandingCircleCurve_curvature, overdampedVelT_const]
  velN_eq t _ σ := by
    simp only [willmoreExpandingCircleCurve_velN, willmoreExpandingCircleCurve_stretch,
      willmoreExpandingCircleCurve_curvature, overdampedVelN_const, doubleWellDeriv_zero,
      doubleWell_zero]
    ring
  deriv_conc_eq t _ σ := by
    simp only [deriv_const, willmoreExpandingCircleCurve_stretch,
      willmoreExpandingCircleCurve_curvature, chemPotential_const,
      concentrationEvolutionRate_zero_conc_const_mu]

/-- Curve component evaluation of `willmoreExpandingCircleTrajectory`. -/
@[simp, grind =]
theorem willmoreExpandingCircleTrajectory_curve (R₀ ε κ₀ M : ℝ) :
    (willmoreExpandingCircleTrajectory R₀ ε κ₀ M).curve = willmoreExpandingCircleCurve R₀ := by rfl

/-- Concentration field evaluation of `willmoreExpandingCircleTrajectory`. -/
@[simp, grind =]
theorem willmoreExpandingCircleTrajectory_conc (R₀ ε κ₀ M : ℝ) :
    (willmoreExpandingCircleTrajectory R₀ ε κ₀ M).conc = fun _ _ ↦ 0 := by rfl

/-- Strict free-energy dissipation on the non-stationary expanding Willmore circle: at every
$t$ with $R_0^4 + 2t > 0$, $\mathcal{E}(t) = \pi / R(t)$ and
$\frac{d}{dt}\mathcal{E}(t) = -\pi / (2 R(t)^5) < 0$. -/
theorem willmoreExpandingCircleTrajectory_strict_dissipation (R₀ ε κ₀ M : ℝ) {t : ℝ}
    (ht : 0 < R₀ ^ 4 + 2 * t) :
    let G := willmoreExpandingCircleTrajectory R₀ ε κ₀ M
    let R := willmoreRadius R₀ t
    ndTotalEnergy 0 0 ε κ₀ (fun _ ↦ 1) (G.curve.stretch t) (G.curve.curvature t) (G.conc t) =
        π / R ∧
      HasDerivAt
        (fun s ↦ ndTotalEnergy 0 0 ε κ₀ (fun _ ↦ 1) (G.curve.stretch s) (G.curve.curvature s)
          (G.conc s))
        (-(π / (2 * R ^ 5))) t ∧
      -(π / (2 * R ^ 5)) < 0 := by
  intro G R
  have hR_pos : 0 < R := willmoreRadius_pos ht
  have hE : ndTotalEnergy 0 0 ε κ₀ (fun _ ↦ 1) (G.curve.stretch t) (G.curve.curvature t)
      (G.conc t) = π / R := by
    simp only [G, willmoreExpandingCircleTrajectory_curve, willmoreExpandingCircleTrajectory_conc,
      willmoreExpandingCircleCurve_stretch, willmoreExpandingCircleCurve_curvature,
      ndTotalEnergy_zero_alpha_beta, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change (1 / 2 : ℝ) * (2 * π * (R⁻¹ ^ 2 * R)) = π / R
    rw [sq, mul_assoc R⁻¹ R⁻¹ R, inv_mul_cancel₀ hR_pos.ne', mul_one, div_eq_mul_inv]
    ring
  have hd := G.hasDerivAt_ndTotalEnergy ht
  have hconst : chemPotential 0 ε κ₀ (G.curve.stretch t) (G.curve.curvature t) (G.conc t) =
      fun _ ↦ -κ₀ * R⁻¹ := by
    simp only [G, R, willmoreExpandingCircleTrajectory_curve,
      willmoreExpandingCircleTrajectory_conc, willmoreExpandingCircleCurve_stretch,
      willmoreExpandingCircleCurve_curvature, chemPotential_const]
    ext _; ring
  have hrate : (-∫ σ in (0 : ℝ)..(2 * π),
      ((G.curve.velT t σ) ^ 2 + (G.curve.velN t σ) ^ 2 +
        M * (arcDeriv (G.curve.stretch t)
          (chemPotential 0 ε κ₀ (G.curve.stretch t) (G.curve.curvature t) (G.conc t)) σ) ^ 2) *
        G.curve.stretch t σ) = -(π / (2 * R ^ 5)) := by
    rw [hconst]
    simp only [G, willmoreExpandingCircleTrajectory_curve, willmoreExpandingCircleCurve_velT,
      willmoreExpandingCircleCurve_velN, willmoreExpandingCircleCurve_stretch,
      arcDeriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change -(2 * π * ((-(1 / 2 : ℝ) * R⁻¹ ^ 3) ^ 2 * R)) = -(π / (2 * R ^ 5))
    field_simp [hR_pos.ne']
  exact ⟨hE, by rwa [hrate] at hd, neg_lt_zero.mpr (div_pos pi_pos (by positivity))⟩

/-! ### Section 2: Truncated Fourier Series Representation -/

/-- Truncated Fourier series $F(\sigma) = a_0 + \sum_{n=1}^{N_{\mathrm{mode}}} (a_n \cos(n\sigma) +
b_n \sin(n\sigma))$ on the periodic material domain $\sigma \in [0, 2\pi)$. -/
noncomputable def fourierTruncated (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (σ : ℝ) : ℝ :=
  a₀ + ∑ n ∈ Finset.Icc 1 N_mode,
    (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ))

/-- Evaluation of `fourierTruncated`. -/
theorem fourierTruncated_apply (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (σ : ℝ) :
    fourierTruncated N_mode a₀ a b σ =
      a₀ + ∑ n ∈ Finset.Icc 1 N_mode,
        (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ)) := by rfl

/-- Every truncated Fourier series is $2\pi$-periodic. -/
theorem fourierTruncated_periodic (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    Periodic (fourierTruncated N_mode a₀ a b) (2 * π) := by
  intro σ
  unfold fourierTruncated
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hmul : (n : ℝ) * (σ + 2 * π) = (n : ℝ) * σ + n * (2 * π) := by ring
  rw [hmul, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Every truncated Fourier series is smooth ($C^\infty$) on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_fourierTruncated (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fourierTruncated N_mode a₀ a b) := by
  unfold fourierTruncated
  refine contDiff_const.add (ContDiff.sum fun n _ ↦ ?_)
  have hlin : ContDiff ℝ ⊤ (fun σ : ℝ ↦ (n : ℝ) * σ) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).add
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

/-- The zero mode (loop integral over $[0, 2\pi]$) of the material derivative $\partial_\sigma F$
of any truncated Fourier series vanishes identically. -/
theorem integral_deriv_fourierTruncated_eq_zero (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    (∫ σ in (0 : ℝ)..(2 * π), deriv (fourierTruncated N_mode a₀ a b) σ) = 0 := by
  have hsmooth := contDiff_fourierTruncated N_mode a₀ a b
  have hdiff : Differentiable ℝ (fourierTruncated N_mode a₀ a b) :=
    hsmooth.differentiable (by simp)
  have hcont_deriv : Continuous (deriv (fourierTruncated N_mode a₀ a b)) :=
    hsmooth.continuous_deriv (by simp)
  have hper : fourierTruncated N_mode a₀ a b (2 * π) = fourierTruncated N_mode a₀ a b 0 := by
    simpa using fourierTruncated_periodic N_mode a₀ a b 0
  exact integral_deriv_eq_zero_of_two_pi_eq (fun σ _ ↦ hdiff σ)
    (hcont_deriv.intervalIntegrable _ _) hper

private theorem integral_cos_nat_mul_two_pi {n : ℕ} (hn : n ≠ 0) :
    (∫ σ in (0 : ℝ)..(2 * π), Real.cos ((n : ℝ) * σ)) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ (n : ℝ)⁻¹ * Real.sin ((n : ℝ) * s)) (Real.cos ((n : ℝ) * σ)) σ := by
    intro σ _
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) ((n : ℝ) * 1) σ :=
      (hasDerivAt_id σ).const_mul (n : ℝ)
    have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * σ)).comp σ h1).const_mul (n : ℝ)⁻¹
    have hval : (n : ℝ)⁻¹ * (Real.cos ((n : ℝ) * σ) * ((n : ℝ) * 1)) =
        Real.cos ((n : ℝ) * σ) := by field_simp
    exact hval ▸ h2
  have hcont : Continuous (fun σ : ℝ ↦ Real.cos ((n : ℝ) * σ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin ((n : ℝ) * (2 * π)) = Real.sin 0 := by
    have h0 : (n : ℝ) * (2 * π) = 0 + n * (2 * π) := by ring
    rw [h0, Real.sin_add_nat_mul_two_pi]
  simp [hsin]

private theorem integral_sin_nat_mul_two_pi {n : ℕ} (hn : n ≠ 0) :
    (∫ σ in (0 : ℝ)..(2 * π), Real.sin ((n : ℝ) * σ)) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun s ↦ -(n : ℝ)⁻¹ * Real.cos ((n : ℝ) * s)) (Real.sin ((n : ℝ) * σ)) σ := by
    intro σ _
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s) ((n : ℝ) * 1) σ :=
      (hasDerivAt_id σ).const_mul (n : ℝ)
    have h2 := ((Real.hasDerivAt_cos ((n : ℝ) * σ)).comp σ h1).const_mul (-(n : ℝ)⁻¹)
    have hval : -(n : ℝ)⁻¹ * (-Real.sin ((n : ℝ) * σ) * ((n : ℝ) * 1)) =
        Real.sin ((n : ℝ) * σ) := by field_simp
    exact hval ▸ h2
  have hcont : Continuous (fun σ : ℝ ↦ Real.sin ((n : ℝ) * σ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hcos : Real.cos ((n : ℝ) * (2 * π)) = Real.cos 0 := by
    have h0 : (n : ℝ) * (2 * π) = 0 + n * (2 * π) := by ring
    rw [h0, Real.cos_add_nat_mul_two_pi]
  simp [hcos]

private theorem integral_mode_sum_eq_zero (a b : ℕ → ℝ) :
    ∀ s : Finset ℕ, (∀ n ∈ s, n ≠ 0) →
      Continuous (fun σ : ℝ ↦ ∑ n ∈ s,
        (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ))) ∧
      (∫ σ in (0 : ℝ)..(2 * π), ∑ n ∈ s,
        (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ))) = 0 := by
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert m s hms ih =>
    intro hne
    have hm : m ≠ 0 := hne m (Finset.mem_insert_self m s)
    obtain ⟨hcont_s, hint_s⟩ := ih fun n hn ↦ hne n (Finset.mem_insert_of_mem hn)
    have hcos_cont : Continuous (fun σ : ℝ ↦ a m * Real.cos ((m : ℝ) * σ)) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hsin_cont : Continuous (fun σ : ℝ ↦ b m * Real.sin ((m : ℝ) * σ)) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hcont_m : Continuous
        (fun σ : ℝ ↦ a m * Real.cos ((m : ℝ) * σ) + b m * Real.sin ((m : ℝ) * σ)) :=
      hcos_cont.add hsin_cont
    have hfn : (fun σ : ℝ ↦ ∑ n ∈ insert m s,
        (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ))) =
      fun σ : ℝ ↦ (a m * Real.cos ((m : ℝ) * σ) + b m * Real.sin ((m : ℝ) * σ)) +
        ∑ n ∈ s, (a n * Real.cos ((n : ℝ) * σ) + b n * Real.sin ((n : ℝ) * σ)) := by
      ext σ; exact Finset.sum_insert hms
    rw [hfn]
    refine ⟨hcont_m.add hcont_s, ?_⟩
    rw [intervalIntegral.integral_add (hcont_m.intervalIntegrable _ _)
      (hcont_s.intervalIntegrable _ _), hint_s, add_zero,
      intervalIntegral.integral_add (hcos_cont.intervalIntegrable _ _)
        (hsin_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_two_pi hm, integral_sin_nat_mul_two_pi hm]
    ring

/-- The loop integral of a truncated Fourier series over $[0, 2\pi]$ depends solely on its zero
mode $a_0$: $\int_0^{2\pi} F(\sigma)\,d\sigma = 2\pi a_0$, so higher modes ($n \ge 1$) have
vanishing loop integral and adjusting $a_0$ directly sets the loop mean. -/
theorem integral_fourierTruncated_eq (N_mode : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) :
    (∫ σ in (0 : ℝ)..(2 * π), fourierTruncated N_mode a₀ a b σ) = 2 * π * a₀ := by
  unfold fourierTruncated
  obtain ⟨hcont_sum, hint_sum⟩ := integral_mode_sum_eq_zero a b (Finset.Icc 1 N_mode)
    fun n hn ↦ by have h1 := (Finset.mem_Icc.mp hn).1; omega
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hcont_sum.intervalIntegrable _ _), hint_sum, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end Papers.arxiv_2602_22977
