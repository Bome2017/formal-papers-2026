module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Constructions.Pi

/-!
# Core Definitions, Kernels, and Chain Carriers for Compositional Gaussian Processes

This module defines the basic mathematical objects for Mark Kozdoba and Shie Mannor's paper
*How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs*
(`arXiv:2606.08218v1`), stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers inside `namespace Papers.arxiv_2606_08218`.

## Main declarations

* `rbfCorrelation`, `rbfKernel`, `rbfStepVariance`, `logDriftFn`: RBF kernel
  `φ(t) = exp (-t ^ 2 / (2 * r ^ 2))`, step variance `F(u) = 2 * (1 - exp (-u / (2 * r ^ 2)))`,
  and log-drift `H(L) = log (F(exp L) / exp L)`.
* `criticalRadius`, `criticalRadiusOne`, `criticalRate`: threshold
  `r_c(d) = √2 * exp (ψ(d / 2) / 2)` and Lyapunov exponent `ρ_d = ψ(d / 2) + log 2 - 2 * log r`.
* `PosReal`, `NonnegReal`, `scalarChainKernel`, `scalarNonnegKernel`, `logChainKernel`:
  transition kernels for the scalar squared-distance chain `u_{i+1} = F(u_i) * X_i` on
  `(0, ∞)` and `[0, ∞)` and in log-coordinates on `ℝ`.
* `PairIdx`, `DistinctConfig`, `pairwiseSqDist`, `RealizableSqDist`: strictly increasing index
  pairs `s < t`, injective point tuples in `(ℝ^d)^n`, and the realizable pairwise
  squared-distance state space `U_{n,d} ⊂ (0, ∞)^{C(n,2)}`.
* `corrMatrix`, `jointCovMatrix`, `gpConfigEquiv`, `gpStepLaw`, `gpPositionKernel`,
  `jointDistKernel`, `IsGPCompositionChain`: RBF correlation matrix `R(u)`, Kronecker covariance
  `R(u) ⊗ I_d`, multi-point GP step law on `(ℝ^d)^n`, induced Markov chains, and single-step
  vector GP law.
* `alphaRatio`, `alphaParam`, `lStar`, `alphaLambda`: subcritical Jensen bound parameters from
  `eq:sync_L_star`.

## Source correspondence

* `main.tex`:
  - Section 3: Kronecker product and `χ²_d` notation.
  - Section 4: RBF kernel `φ`, `eq:base_chain_equation`,
    `eq:kernel_corr_converegnce_d`, `eq:rho_d_def`, `thm:sync_v_convergence_d`,
    `thm:sync_Z_convergence`, `cor:sync_log_stationary` (`eq:sync_L_star`),
    `cor:sync_subcrit_d_scaling`.
  - Section 7: `F(u)`, `H(L)`, `r_c = 1 / (√2 * exp (γ / 2))`.

## Formalization Notes

* See `README.md#formalization-notes` and `JointChain.lean` for the realizability restriction of the
  pairwise
  squared-distance state space in `thm:sync_Z_convergence` (`main.tex:272-280, 644`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

/-! ### 1. RBF Kernel, Step Variance, Log-Drift, and Critical Threshold -/

/-- Radial correlation profile `φ(t) = exp (-t ^ 2 / (2 * r ^ 2))` of the RBF kernel with
bandwidth `r`. -/
def rbfCorrelation (r t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / (2 * r ^ 2))

theorem rbfCorrelation_def (r t : ℝ) :
    rbfCorrelation r t = Real.exp (-t ^ 2 / (2 * r ^ 2)) :=
  rfl

@[simp]
theorem rbfCorrelation_apply (r t : ℝ) :
    rbfCorrelation r t = Real.exp (-t ^ 2 / (2 * r ^ 2)) :=
  rfl

theorem rbfCorrelation_zero (r : ℝ) : rbfCorrelation r 0 = 1 := by
  simp [rbfCorrelation]

/-- Identification of `rbfCorrelation r ‖x - y‖` with `RKHS.gaussianKernel (√2 * r) x y` for
`0 < r`. -/
theorem rbfCorrelation_norm_eq_gaussianKernel {r : ℝ} (_hr : 0 < r) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    rbfCorrelation r ‖x - y‖ = RKHS.gaussianKernel (Real.sqrt 2 * r) x y := by
  rw [rbfCorrelation_def, RKHS.gaussianKernel_def]
  have hsq : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  congr 1
  ring

/-- The rotation-invariant RBF kernel `k(x, y) = φ(‖x - y‖) = exp (-‖x - y‖ ^ 2 / (2 * r ^ 2))`
on `ℝ^d`. -/
def rbfKernel (r : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rbfCorrelation r ‖x - y‖

theorem rbfKernel_def (r : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel r x y = rbfCorrelation r ‖x - y‖ :=
  rfl

@[simp]
theorem rbfKernel_apply (r : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel r x y = Real.exp (-‖x - y‖ ^ 2 / (2 * r ^ 2)) :=
  rfl

theorem rbfKernel_self (r : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rbfKernel r x x = 1 := by
  simp [rbfKernel]

theorem rbfKernel_symm (r : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel r x y = rbfKernel r y x := by
  simp [rbfKernel, norm_sub_rev]

theorem rbfKernel_eq_gaussianKernel {r : ℝ} (hr : 0 < r) (d : ℕ) :
    (rbfKernel r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) =
      RKHS.gaussianKernel (Real.sqrt 2 * r) := by
  funext x y
  exact rbfCorrelation_norm_eq_gaussianKernel hr x y

/-- Strict positive-definiteness of the RBF kernel on `ℝ^d` for `0 < r`, via
`RKHS.isStrictPdKernel_gaussianKernel`. -/
theorem isStrictPdKernel_rbfKernel {r : ℝ} (hr : 0 < r) (d : ℕ) :
    RKHS.IsStrictPdKernel (rbfKernel r (d := d)) := by
  rw [rbfKernel_eq_gaussianKernel hr d]
  exact RKHS.isStrictPdKernel_gaussianKernel (by positivity)

/-- Covariance-kernel property of `rbfKernel r` on `ℝ^d` for `0 < r`. -/
theorem isCovarianceKernel_rbfKernel {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ProbabilityTheory.IsCovarianceKernel (rbfKernel r (d := d)) := by
  intro I
  have hpsd := (isStrictPdKernel_rbfKernel hr d).isPsdKernel.posSemidef_gramMatrix
    (fun i : I ↦ i.1)
  simpa [RKHS.gramMatrix_def] using hpsd

/-- Conditional scalar step variance `F(u) = 2 * (1 - exp (-u / (2 * r ^ 2)))` in terms of
squared distance `u = v ^ 2`. -/
def rbfStepVariance (r u : ℝ) : ℝ :=
  2 * (1 - Real.exp (-u / (2 * r ^ 2)))

theorem rbfStepVariance_def (r u : ℝ) :
    rbfStepVariance r u = 2 * (1 - Real.exp (-u / (2 * r ^ 2))) :=
  rfl

@[simp]
theorem rbfStepVariance_zero (r : ℝ) : rbfStepVariance r 0 = 0 := by
  simp [rbfStepVariance]

theorem rbfStepVariance_pos {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    0 < rbfStepVariance r u := by
  rw [rbfStepVariance_def]
  have hlt : -u / (2 * r ^ 2) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) (by positivity)
  linarith [Real.exp_lt_one_iff.mpr hlt]

theorem rbfStepVariance_nonneg {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    0 ≤ rbfStepVariance r u := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · exact (rbfStepVariance_pos hr hpos).le

theorem rbfStepVariance_lt_two (r u : ℝ) : rbfStepVariance r u < 2 := by
  rw [rbfStepVariance_def]
  linarith [Real.exp_pos (-u / (2 * r ^ 2))]

theorem rbfStepVariance_le_div_sq {r u : ℝ} (hr : 0 < r) :
    rbfStepVariance r u ≤ u / r ^ 2 := by
  rw [rbfStepVariance_def]
  have hexp := Real.add_one_le_exp (-u / (2 * r ^ 2))
  have hneg : -u / (2 * r ^ 2) = -(u / (2 * r ^ 2)) := by ring
  have hdiv : 2 * (u / (2 * r ^ 2)) = u / r ^ 2 := by field_simp [hr.ne']
  linarith

theorem rbfStepVariance_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMono (rbfStepVariance r) := by
  intro a b hab
  rw [rbfStepVariance_def, rbfStepVariance_def]
  have hr2 : (0 : ℝ) < 2 * r ^ 2 := by positivity
  have hexp : Real.exp (-b / (2 * r ^ 2)) < Real.exp (-a / (2 * r ^ 2)) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hab) hr2)
  linarith

theorem rbfStepVariance_ge_one_sub_sq {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    u / r ^ 2 * (1 - u / (4 * r ^ 2)) ≤ rbfStepVariance r u := by
  rw [rbfStepVariance_def]
  set x : ℝ := u / (2 * r ^ 2)
  have hx : 0 ≤ x := div_nonneg hu (by positivity)
  have key : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
    let g : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - (t - t ^ 2 / 2)
    have hg0 : g 0 = 0 := by simp [g]
    have hmono : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub
          (continuous_id.sub ((continuous_pow 2).div_const 2))).continuousOn
      · intro t _
        exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t).neg.exp).sub
          ((hasDerivAt_id t).sub
            ((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt
      · intro t _
        have hd : HasDerivAt g (Real.exp (-t) - (1 - t)) t := by
          have hd0 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t).neg.exp).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2))
          refine hd0.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg, mul_one,
            zero_sub, neg_neg]
          change rexp (-t) - (1 - 2 * t / 2) = rexp (-t) - (1 - t)
          ring
        rw [hd.deriv]
        have := Real.add_one_le_exp (-t)
        linarith
    have hle := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    rw [hg0] at hle
    dsimp [g] at hle
    linarith
  have hxneg : -u / (2 * r ^ 2) = -x := by ring
  rw [hxneg]
  have hid : u / r ^ 2 * (1 - u / (4 * r ^ 2)) = 2 * (x - x ^ 2 / 2) := by
    dsimp [x]
    field_simp [hr.ne']
    ring
  rw [hid]
  linarith

theorem continuous_rbfStepVariance (r : ℝ) : Continuous (rbfStepVariance r) := by
  unfold rbfStepVariance
  fun_prop

theorem measurable_rbfStepVariance (r : ℝ) : Measurable (rbfStepVariance r) :=
  (continuous_rbfStepVariance r).measurable

theorem rbfCorrelation_sq_eq_rbfStepVariance (r t : ℝ) :
    2 * (1 - rbfCorrelation r t) = rbfStepVariance r (t ^ 2) :=
  rfl

/-- Additive drift function in log-coordinates: `H(L) = log (F(exp L) / exp L)`. -/
def logDriftFn (r L : ℝ) : ℝ :=
  Real.log (rbfStepVariance r (Real.exp L) / Real.exp L)

theorem logDriftFn_def (r L : ℝ) :
    logDriftFn r L = Real.log (rbfStepVariance r (Real.exp L) / Real.exp L) :=
  rfl

theorem logDriftFn_eq_log_sub {r : ℝ} (hr : 0 < r) (L : ℝ) :
    logDriftFn r L = Real.log (rbfStepVariance r (Real.exp L)) - L := by
  rw [logDriftFn_def, Real.log_div (rbfStepVariance_pos hr (Real.exp_pos L)).ne'
    (Real.exp_pos L).ne', Real.log_exp]

theorem continuous_logDriftFn {r : ℝ} (hr : 0 < r) : Continuous (logDriftFn r) := by
  unfold logDriftFn
  refine Continuous.log (Continuous.div ((continuous_rbfStepVariance r).comp Real.continuous_exp)
    Real.continuous_exp fun L ↦ (Real.exp_pos L).ne') fun L ↦ ?_
  exact (div_pos (rbfStepVariance_pos hr (Real.exp_pos L)) (Real.exp_pos L)).ne'

theorem measurable_logDriftFn {r : ℝ} (hr : 0 < r) : Measurable (logDriftFn r) :=
  (continuous_logDriftFn hr).measurable

theorem logDriftFn_le {r : ℝ} (hr : 0 < r) (L : ℝ) :
    logDriftFn r L ≤ -2 * Real.log r := by
  rw [logDriftFn_def]
  have hpos : 0 < rbfStepVariance r (Real.exp L) / Real.exp L :=
    div_pos (rbfStepVariance_pos hr (Real.exp_pos L)) (Real.exp_pos L)
  have hle : rbfStepVariance r (Real.exp L) / Real.exp L ≤ r ^ (-(2 : ℝ)) := by
    rw [div_le_iff₀ (Real.exp_pos L)]
    refine (rbfStepVariance_le_div_sq hr).trans_eq ?_
    rw [div_eq_mul_inv, Real.rpow_neg hr.le, Real.rpow_two, mul_comm]
  refine (Real.log_le_log hpos hle).trans_eq ?_
  rw [Real.log_rpow hr]

theorem tendsto_logDriftFn_atBot {r : ℝ} (hr : 0 < r) :
    Tendsto (logDriftFn r) atBot (𝓝 (-2 * Real.log r)) := by
  have hlim_ratio : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u / (2 * r ^ 2))) / u) (𝓝[>] 0)
      (𝓝 (1 / (2 * r ^ 2))) := by
    have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u / (2 * r ^ 2)))
        (1 / (2 * r ^ 2)) 0 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u / (2 * r ^ 2)) (-(1 / (2 * r ^ 2))) 0 := by
        simpa [neg_div] using
          (((hasDerivAt_id (0 : ℝ)).neg).div_const (2 * r ^ 2)).congr_deriv (by ring)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
      refine h2.congr_deriv ?_
      change 0 - rexp (-0 / (2 * r ^ 2)) * -(1 / (2 * r ^ 2)) = 1 / (2 * r ^ 2)
      simp
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hmono : Tendsto (slope (fun u : ℝ ↦ 1 - Real.exp (-u / (2 * r ^ 2))) 0) (𝓝[>] 0)
        (𝓝 (1 / (2 * r ^ 2))) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    refine hmono.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field, sub_zero]
  have hF_ratio : Tendsto (fun u : ℝ ↦ rbfStepVariance r u / u) (𝓝[>] 0)
      (𝓝 (r ^ (-(2 : ℝ)))) := by
    have heq : (fun u : ℝ ↦ rbfStepVariance r u / u) =
        fun u ↦ 2 * ((1 - Real.exp (-u / (2 * r ^ 2))) / u) := by
      funext u; rw [rbfStepVariance_def]; ring
    rw [heq]
    have h2 : 2 * (1 / (2 * r ^ 2)) = r ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hr.le, Real.rpow_two]; field_simp [hr.ne']
    rw [← h2]
    exact hlim_ratio.const_mul 2
  have hexp_nhds : Tendsto Real.exp atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
      (Eventually.of_forall Real.exp_pos)
  have hcomp := (Real.continuousAt_log (Real.rpow_pos_of_pos hr (-2)).ne').tendsto.comp
    (hF_ratio.comp hexp_nhds)
  have hval : Real.log (r ^ (-(2 : ℝ))) = -2 * Real.log r := by
    rw [Real.log_rpow hr]
  rw [hval] at hcomp
  exact hcomp

/-- Critical bandwidth threshold `r_c(d) = √2 * exp (ψ(d / 2) / 2)`. -/
def criticalRadius (d : ℕ) : ℝ :=
  Real.sqrt 2 * Real.exp (Real.digamma ((d : ℝ) / 2) / 2)

theorem criticalRadius_def (d : ℕ) :
    criticalRadius d = Real.sqrt 2 * Real.exp (Real.digamma ((d : ℝ) / 2) / 2) :=
  rfl

theorem criticalRadius_pos (d : ℕ) : 0 < criticalRadius d := by
  rw [criticalRadius_def]
  positivity

theorem criticalRadius_sq (d : ℕ) :
    criticalRadius d ^ 2 = 2 * Real.exp (Real.digamma ((d : ℝ) / 2)) := by
  rw [criticalRadius_def, mul_pow, Real.sq_sqrt (by norm_num), sq, ← Real.exp_add]
  congr 2
  ring

theorem log_criticalRadius (d : ℕ) :
    Real.log (criticalRadius d) = (Real.log 2 + Real.digamma ((d : ℝ) / 2)) / 2 := by
  rw [criticalRadius_def, Real.log_mul (Real.sqrt_pos.mpr zero_lt_two).ne'
    (Real.exp_pos _).ne', Real.log_sqrt zero_le_two, Real.log_exp]
  ring

/-- The one-dimensional critical radius `r_c(1) = 1 / (√2 * exp (γ / 2))`. -/
def criticalRadiusOne : ℝ :=
  1 / (Real.sqrt 2 * Real.exp (Real.eulerMascheroniConstant / 2))

theorem criticalRadiusOne_def :
    criticalRadiusOne = 1 / (Real.sqrt 2 * Real.exp (Real.eulerMascheroniConstant / 2)) :=
  rfl

theorem criticalRadiusOne_pos : 0 < criticalRadiusOne := by
  rw [criticalRadiusOne_def]
  positivity

theorem real_digamma_one_half :
    Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  have h := congrArg Complex.re Complex.digamma_one_half
  have hof := congrArg Complex.re (Complex.digamma_ofReal (x := (1 / 2 : ℝ)))
  have hcast : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  rw [hcast] at hof
  rw [hof] at h
  simp only [Complex.ofReal_re] at h
  have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by
    simpa using Complex.log_ofReal_re 2
  have h2 : ((-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)).re) =
      -2 * Real.log 2 - Real.eulerMascheroniConstant := by
    simp [hlog2]
  rw [h2] at h
  linarith

theorem criticalRadius_one_eq : criticalRadius 1 = criticalRadiusOne := by
  rw [criticalRadius_def, criticalRadiusOne_def]
  have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h1, real_digamma_one_half]
  have hexp : (-Real.eulerMascheroniConstant - 2 * Real.log 2) / 2 =
      (-Real.log 2) + (-(Real.eulerMascheroniConstant / 2)) := by ring
  rw [hexp, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two, Real.exp_neg]
  have hsq : Real.sqrt 2 * (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ := by
    have h2eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc
      Real.sqrt 2 * (2 : ℝ)⁻¹ = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by rw [← h2eq]
      _ = (Real.sqrt 2)⁻¹ := by field_simp [hpos]
  calc
    Real.sqrt 2 * ((2 : ℝ)⁻¹ * (Real.exp (Real.eulerMascheroniConstant / 2))⁻¹)
        = (Real.sqrt 2 * (2 : ℝ)⁻¹) * (Real.exp (Real.eulerMascheroniConstant / 2))⁻¹ := by ring
    _ = (Real.sqrt 2)⁻¹ * (Real.exp (Real.eulerMascheroniConstant / 2))⁻¹ := by rw [hsq]
    _ = 1 / (Real.sqrt 2 * Real.exp (Real.eulerMascheroniConstant / 2)) := by ring

/-- Asymptotic exponential log-rate `ρ_d = ψ(d / 2) + log 2 - 2 * log r`. -/
def criticalRate (r : ℝ) (d : ℕ) : ℝ :=
  Real.digamma ((d : ℝ) / 2) + Real.log 2 - 2 * Real.log r

theorem criticalRate_def (r : ℝ) (d : ℕ) :
    criticalRate r d = Real.digamma ((d : ℝ) / 2) + Real.log 2 - 2 * Real.log r :=
  rfl

theorem criticalRate_eq_two_mul_log_div {r : ℝ} (hr : 0 < r) (d : ℕ) :
    criticalRate r d = 2 * Real.log (criticalRadius d / r) := by
  rw [criticalRate_def, Real.log_div (criticalRadius_pos d).ne' hr.ne', log_criticalRadius]
  ring

theorem criticalRate_lt_zero_iff {r : ℝ} (hr : 0 < r) (d : ℕ) :
    criticalRate r d < 0 ↔ criticalRadius d < r := by
  rw [criticalRate_eq_two_mul_log_div hr d]
  have hlog : Real.log (criticalRadius d / r) < 0 ↔ criticalRadius d / r < 1 :=
    Real.log_neg_iff (div_pos (criticalRadius_pos d) hr)
  constructor
  · intro h
    have h1 : Real.log (criticalRadius d / r) < 0 := by linarith
    exact (div_lt_one hr).mp (hlog.mp h1)
  · intro h
    have h1 : Real.log (criticalRadius d / r) < 0 := hlog.mpr ((div_lt_one hr).mpr h)
    linarith

theorem criticalRate_pos_iff {r : ℝ} (hr : 0 < r) (d : ℕ) :
    0 < criticalRate r d ↔ r < criticalRadius d := by
  rw [criticalRate_eq_two_mul_log_div hr d]
  have hlog : 0 < Real.log (criticalRadius d / r) ↔ 1 < criticalRadius d / r :=
    Real.log_pos_iff (div_pos (criticalRadius_pos d) hr).le
  constructor
  · intro h
    have h1 : 0 < Real.log (criticalRadius d / r) := by linarith
    exact (one_lt_div hr).mp (hlog.mp h1)
  · intro h
    have h1 : 0 < Real.log (criticalRadius d / r) := hlog.mpr ((one_lt_div hr).mpr h)
    linarith

/-! ### 2. Scalar Pairwise-Distance and Log-Coordinate Markov Kernels -/

/-- Canonical carrier for the positive real half-line `(0, ∞)`. -/
abbrev PosReal : Type := {u : ℝ // 0 < u}

/-- Canonical carrier for the nonnegative real half-line `[0, ∞)`. -/
abbrev NonnegReal : Type := {u : ℝ // 0 ≤ u}

/-- The exponential homeomorphism `ℝ ≃ₜ PosReal` given by `L ↦ exp L` and `u ↦ log u`. -/
def expPosRealHomeomorph : ℝ ≃ₜ PosReal where
  toFun L := ⟨Real.exp L, Real.exp_pos L⟩
  invFun u := Real.log u.1
  left_inv L := Real.log_exp L
  right_inv u := Subtype.ext (Real.exp_log u.2)
  continuous_toFun := Real.continuous_exp.subtype_mk _
  continuous_invFun := Continuous.log continuous_subtype_val fun u ↦ u.2.ne'

@[simp]
theorem expPosRealHomeomorph_apply (L : ℝ) : (expPosRealHomeomorph L).1 = Real.exp L :=
  rfl

@[simp]
theorem expPosRealHomeomorph_symm_apply (u : PosReal) :
    expPosRealHomeomorph.symm u = Real.log u.1 :=
  rfl

/-- Measurable equivalence `ℝ ≃ᵐ PosReal` underlying the change of variables `u = exp L`. -/
def expPosRealMeasurableEquiv : ℝ ≃ᵐ PosReal :=
  expPosRealHomeomorph.toMeasurableEquiv

@[simp]
theorem expPosRealMeasurableEquiv_apply (L : ℝ) :
    (expPosRealMeasurableEquiv L).1 = Real.exp L :=
  rfl

@[simp]
theorem expPosRealMeasurableEquiv_symm_apply (u : PosReal) :
    expPosRealMeasurableEquiv.symm u = Real.log u.1 :=
  rfl

/-- Positive chi-squared measure pushed down to `PosReal`. -/
def chiSquaredPosMeasure (d : ℕ) : Measure PosReal :=
  (TauCeti.Probability.chiSquaredMeasure d).comap Subtype.val

theorem chiSquaredPosMeasure_def (d : ℕ) :
    chiSquaredPosMeasure d = (TauCeti.Probability.chiSquaredMeasure d).comap Subtype.val :=
  rfl

theorem measurableEmbedding_posReal :
    MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

theorem isProbabilityMeasure_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (chiSquaredPosMeasure d) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd0.le
  refine measurableEmbedding_posReal.isProbabilityMeasure_comap ?_
  have hae := TauCeti.Probability.ae_pos_chiSquaredMeasure hd0
  simpa [Subtype.range_coe] using hae

theorem map_coe_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    (chiSquaredPosMeasure d).map Subtype.val = TauCeti.Probability.chiSquaredMeasure d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [chiSquaredPosMeasure_def, measurableEmbedding_posReal.map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  simpa [Subtype.range_coe] using TauCeti.Probability.ae_pos_chiSquaredMeasure hd0

private theorem sfinite_chiSquaredMeasure (d : ℕ) :
    SFinite (TauCeti.Probability.chiSquaredMeasure d) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  infer_instance

private theorem sfinite_chiSquaredPosMeasure (d : ℕ) :
    SFinite (chiSquaredPosMeasure d) := by
  by_cases hd1 : 1 ≤ d
  · have _ := isProbabilityMeasure_chiSquaredPosMeasure hd1
    infer_instance
  · have hd0 : d = 0 := by omega
    subst hd0
    have h0 : chiSquaredPosMeasure 0 = 0 := by
      ext s hs
      have hcz : TauCeti.Probability.chiSquaredMeasure ((0 : ℕ) : ℝ) = Measure.dirac 0 := by
        simp
      rw [chiSquaredPosMeasure_def, measurableEmbedding_posReal.comap_apply,
        hcz, Measure.dirac_apply' _
          (measurableEmbedding_posReal.measurableSet_image.mpr hs)]
      have hnot : (0 : ℝ) ∉ (Subtype.val '' s) := by
        rintro ⟨x, _, hx⟩
        linarith [x.2]
      simp [hnot]
    rw [h0]
    infer_instance

private theorem measurable_scalarNonnegStep (r : ℝ) :
    Measurable (fun (ux : NonnegReal × ℝ) ↦
      (⟨max 0 (rbfStepVariance r ux.1.1 * ux.2), le_max_left _ _⟩ : NonnegReal)) :=
  ((continuous_const.max (((continuous_rbfStepVariance r).comp
    (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)).subtype_mk _).measurable

/-- The Markov transition kernel on `[0, ∞)` for `u_{i+1} = F(u_i) * X_i` (`X_i ~ χ²_d`). -/
def scalarNonnegKernel (r : ℝ) (d : ℕ) : Kernel NonnegReal NonnegReal :=
  Kernel.mk
    (fun u ↦ (TauCeti.Probability.chiSquaredMeasure d).map
      (fun x : ℝ ↦ (⟨max 0 (rbfStepVariance r u.1 * x), le_max_left _ _⟩ : NonnegReal)))
    (by
      have _ := sfinite_chiSquaredMeasure d
      rw [Measure.measurable_measure]
      intro s hs
      have hm := measurable_scalarNonnegStep r
      have hpre := measurable_measure_prodMk_left (ν := TauCeti.Probability.chiSquaredMeasure d)
        (hs.preimage hm)
      have heq : (fun u : NonnegReal ↦
          (TauCeti.Probability.chiSquaredMeasure d).map
            (fun x : ℝ ↦ (⟨max 0 (rbfStepVariance r u.1 * x), le_max_left _ _⟩ : NonnegReal))
            s) =
          fun u : NonnegReal ↦
            (TauCeti.Probability.chiSquaredMeasure d)
              (Prod.mk u ⁻¹'
                ((fun ux : NonnegReal × ℝ ↦
                  (⟨max 0 (rbfStepVariance r ux.1.1 * ux.2), le_max_left _ _⟩ : NonnegReal)) ⁻¹'
                s)) := by
        funext u
        exact Measure.map_apply (hm.comp measurable_prodMk_left) hs
      change Measurable fun u : NonnegReal ↦
        (TauCeti.Probability.chiSquaredMeasure d).map
          (fun x : ℝ ↦ (⟨max 0 (rbfStepVariance r u.1 * x), le_max_left _ _⟩ : NonnegReal)) s
      rw [heq]
      exact hpre)

theorem scalarNonnegKernel_apply (r : ℝ) (d : ℕ) (u : NonnegReal) :
    scalarNonnegKernel r d u =
      (TauCeti.Probability.chiSquaredMeasure d).map
        (fun x : ℝ ↦ (⟨max 0 (rbfStepVariance r u.1 * x), le_max_left _ _⟩ : NonnegReal)) :=
  rfl

theorem isMarkovKernel_scalarNonnegKernel (r : ℝ) (d : ℕ) :
    IsMarkovKernel (scalarNonnegKernel r d) := by
  refine ⟨fun u ↦ ?_⟩
  rw [scalarNonnegKernel_apply]
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem scalarNonnegKernel_apply_val {r : ℝ} (hr : 0 < r) (d : ℕ) (u : NonnegReal) :
    (scalarNonnegKernel r d u).map Subtype.val =
      (TauCeti.Probability.chiSquaredMeasure d).map (fun x : ℝ ↦ rbfStepVariance r u.1 * x) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  rw [scalarNonnegKernel_apply, Measure.map_map measurable_subtype_coe (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [TauCeti.Probability.ae_nonneg_chiSquaredMeasure d] with x hx
  simp [max_eq_right (mul_nonneg (rbfStepVariance_nonneg hr u.2) hx)]

/-- Measurable step function for `scalarChainKernel` on `PosReal × PosReal`. -/
def scalarChainStep (r : ℝ) (ux : PosReal × PosReal) : PosReal :=
  let _ := Classical.propDecidable
  if h : 0 < rbfStepVariance r ux.1.1 then
    ⟨rbfStepVariance r ux.1.1 * ux.2.1, mul_pos h ux.2.2⟩
  else ux.2

theorem scalarChainStep_pos {r : ℝ} {u x : PosReal} (hr : 0 < rbfStepVariance r u.1) :
    scalarChainStep r (u, x) = ⟨rbfStepVariance r u.1 * x.1, mul_pos hr x.2⟩ := by
  let _ := Classical.propDecidable
  dsimp only [scalarChainStep]
  split_ifs
  rfl

private theorem measurable_scalarChainStep (r : ℝ) : Measurable (scalarChainStep r) := by
  let _ := Classical.propDecidable
  have hm1 : Measurable (fun ux : PosReal × PosReal ↦ rbfStepVariance r ux.1.1) :=
    (measurable_rbfStepVariance r).comp (measurable_subtype_coe.comp measurable_fst)
  have hset : MeasurableSet {ux : PosReal × PosReal | 0 < rbfStepVariance r ux.1.1} :=
    measurableSet_lt measurable_const hm1
  have hval : Measurable (fun ux : PosReal × PosReal ↦ (scalarChainStep r ux).1) := by
    have hfun : (fun ux : PosReal × PosReal ↦ (scalarChainStep r ux).1) =
        fun ux ↦ if 0 < rbfStepVariance r ux.1.1 then rbfStepVariance r ux.1.1 * ux.2.1
          else ux.2.1 := by
      funext ux
      dsimp only [scalarChainStep]
      split_ifs <;> rfl
    rw [hfun]
    exact Measurable.piecewise hset (hm1.mul (measurable_subtype_coe.comp measurable_snd))
      (measurable_subtype_coe.comp measurable_snd)
  exact hval.subtype_mk

/-- The Markov transition kernel on `PosReal = (0, ∞)` for `u_{i+1} = F(u_i) * X_i` when `r > 0`
and `d ≥ 1`. -/
def scalarChainKernel (r : ℝ) (d : ℕ) : Kernel PosReal PosReal :=
  Kernel.mk
    (fun u ↦ (chiSquaredPosMeasure d).map (fun x : PosReal ↦ scalarChainStep r (u, x)))
    (by
      have _ := sfinite_chiSquaredPosMeasure d
      rw [Measure.measurable_measure]
      intro s hs
      have hm := measurable_scalarChainStep r
      have hpre := measurable_measure_prodMk_left (ν := chiSquaredPosMeasure d) (hs.preimage hm)
      have heq : (fun u : PosReal ↦
          ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ scalarChainStep r (u, x))) s) =
          fun u : PosReal ↦
            (chiSquaredPosMeasure d) (Prod.mk u ⁻¹' (scalarChainStep r ⁻¹' s)) := by
        funext u
        exact Measure.map_apply (hm.comp measurable_prodMk_left) hs
      change Measurable fun u : PosReal ↦
        (chiSquaredPosMeasure d).map (fun x : PosReal ↦ scalarChainStep r (u, x)) s
      rw [heq]
      exact hpre)

theorem scalarChainKernel_apply {r : ℝ} (hr : 0 < r) (d : ℕ) (u : PosReal) :
    scalarChainKernel r d u =
      (chiSquaredPosMeasure d).map
        (fun x : PosReal ↦ ⟨rbfStepVariance r u.1 * x.1,
          mul_pos (rbfStepVariance_pos hr u.2) x.2⟩) := by
  dsimp only [scalarChainKernel]
  rw [Kernel.coe_mk]
  refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
  exact scalarChainStep_pos (rbfStepVariance_pos hr u.2)

theorem scalarChainKernel_apply_val {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (u : PosReal) :
    (scalarChainKernel r d u).map Subtype.val =
      (TauCeti.Probability.chiSquaredMeasure d).map (fun x : ℝ ↦ rbfStepVariance r u.1 * x) := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  rw [scalarChainKernel_apply hr d u, Measure.map_map measurable_subtype_coe (by fun_prop),
    ← map_coe_chiSquaredPosMeasure hd, Measure.map_map (by fun_prop) measurable_subtype_coe]
  rfl

theorem isMarkovKernel_scalarChainKernel {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    IsMarkovKernel (scalarChainKernel r d) := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  refine ⟨fun u ↦ ?_⟩
  dsimp only [scalarChainKernel]
  rw [Kernel.coe_mk]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_scalarChainStep r).comp measurable_prodMk_left).aemeasurable).mpr inferInstance

/-- The scalar transition kernel in log-coordinates `L_{i+1} = L_i + H(L_i) + log X_i` on `ℝ`. -/
def logChainKernel (r : ℝ) (d : ℕ) : Kernel ℝ ℝ :=
  Kernel.mk
    (fun L ↦ (chiSquaredPosMeasure d).map (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1))
    (by
      have _ := sfinite_chiSquaredPosMeasure d
      rw [Measure.measurable_measure]
      intro s hs
      have hm : Measurable (fun Lx : ℝ × PosReal ↦
          Lx.1 + logDriftFn r Lx.1 + Real.log Lx.2.1) :=
        (measurable_fst.add
          (((continuous_rbfStepVariance r).comp Real.continuous_exp |>.div
              Real.continuous_exp (fun L ↦ (Real.exp_pos L).ne')).measurable.log.comp
            measurable_fst)).add
          (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_snd))
      have hpre := measurable_measure_prodMk_left (ν := chiSquaredPosMeasure d) (hs.preimage hm)
      have heq : (fun L : ℝ ↦
          ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1))
            s) =
          fun L : ℝ ↦
            (chiSquaredPosMeasure d)
              (Prod.mk L ⁻¹'
                ((fun Lx : ℝ × PosReal ↦ Lx.1 + logDriftFn r Lx.1 + Real.log Lx.2.1) ⁻¹' s)) := by
        funext L
        exact Measure.map_apply (hm.comp measurable_prodMk_left) hs
      change Measurable fun L : ℝ ↦
        (chiSquaredPosMeasure d).map (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1) s
      rw [heq]
      exact hpre)

theorem logChainKernel_apply (r : ℝ) (d : ℕ) (L : ℝ) :
    logChainKernel r d L =
      (chiSquaredPosMeasure d).map (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1) :=
  rfl

theorem isMarkovKernel_logChainKernel {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    IsMarkovKernel (logChainKernel r d) := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  refine ⟨fun L ↦ ?_⟩
  rw [logChainKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem scalarChainKernel_map_log {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (L : ℝ) :
    (scalarChainKernel r d (expPosRealHomeomorph L)).map (fun u : PosReal ↦ Real.log u.1) =
      logChainKernel r d L := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  rw [scalarChainKernel_apply hr d _, logChainKernel_apply]
  have hm_step : Measurable (fun x : PosReal ↦
      (⟨rbfStepVariance r (expPosRealHomeomorph L).1 * x.1,
        mul_pos (rbfStepVariance_pos hr (expPosRealHomeomorph L).2) x.2⟩ : PosReal)) :=
    (measurable_const.mul measurable_subtype_coe).subtype_mk
  have hm_log : Measurable (fun u : PosReal ↦ Real.log u.1) :=
    Real.measurable_log.comp measurable_subtype_coe
  rw [Measure.map_map hm_log hm_step]
  refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, expPosRealHomeomorph_apply]
  rw [Real.log_mul (rbfStepVariance_pos hr (Real.exp_pos L)).ne' x.2.ne',
    logDriftFn_eq_log_sub hr L]
  ring

theorem logChainKernel_map_exp {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (u : PosReal) :
    (logChainKernel r d (Real.log u.1)).map expPosRealHomeomorph = scalarChainKernel r d u := by
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  rw [logChainKernel_apply, scalarChainKernel_apply hr d u,
    Measure.map_map expPosRealHomeomorph.continuous.measurable (by fun_prop)]
  refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
  ext
  dsimp only [Function.comp_apply, expPosRealHomeomorph_apply]
  rw [logDriftFn_eq_log_sub hr (Real.log u.1), Real.exp_log u.2]
  have hsum : Real.log u.1 + (Real.log (rbfStepVariance r u.1) - Real.log u.1) + Real.log x.1 =
      Real.log (rbfStepVariance r u.1) + Real.log x.1 := by ring
  rw [hsum, Real.exp_add, Real.exp_log (rbfStepVariance_pos hr u.2), Real.exp_log x.2]

/-! ### 3. Multi-Point Configurations, Correlation Matrices, and GP Chain Kernels -/

/-- Canonical index type `{p : Fin n × Fin n // p.1 < p.2}` for unordered pairs of distinct
trajectories `s < t`. -/
abbrev PairIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Configurations of `n` pairwise distinct points in `ℝ^d`. -/
abbrev DistinctConfig (n d : ℕ) : Type :=
  {z : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective z}

/-- Pairwise squared distances `(‖z s - z t‖ ^ 2)_{s < t}` of a configuration `z : Fin n → ℝ^d`. -/
def pairwiseSqDist {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) (p : PairIdx n) : ℝ :=
  ‖z p.1.1 - z p.1.2‖ ^ 2

theorem pairwiseSqDist_def {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) (p : PairIdx n) :
    pairwiseSqDist z p = ‖z p.1.1 - z p.1.2‖ ^ 2 :=
  rfl

@[simp]
theorem pairwiseSqDist_apply {n d : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin d)) (p : PairIdx n) :
    pairwiseSqDist z p = ‖z p.1.1 - z p.1.2‖ ^ 2 :=
  rfl

theorem continuous_pairwiseSqDist (n d : ℕ) :
    Continuous (pairwiseSqDist (n := n) (d := d)) := by
  refine continuous_pi fun p ↦ ?_
  exact (((continuous_apply p.1.1).sub (continuous_apply p.1.2)).norm).pow 2

theorem measurable_pairwiseSqDist (n d : ℕ) :
    Measurable (pairwiseSqDist (n := n) (d := d)) :=
  (continuous_pairwiseSqDist n d).measurable

theorem pairwiseSqDist_pos_of_injective {n d : ℕ} {z : Fin n → EuclideanSpace ℝ (Fin d)}
    (hz : Function.Injective z) (p : PairIdx n) :
    0 < pairwiseSqDist z p := by
  rw [pairwiseSqDist_def]
  have hne : z p.1.1 - z p.1.2 ≠ 0 := sub_ne_zero.mpr (hz.ne p.2.ne)
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Pairwise squared-distance vectors realizable by `n` pairwise distinct points in `ℝ^d`. -/
abbrev RealizableSqDist (n d : ℕ) : Type :=
  {u : PairIdx n → ℝ // u ∈ Set.range (fun z : DistinctConfig n d ↦ pairwiseSqDist z.1)}

/-- Canonical map sending a pairwise-distinct point configuration `z : DistinctConfig n d` to
its realizable pairwise squared-distance vector in `RealizableSqDist n d`. -/
def toRealizableSqDist {n d : ℕ} (z : DistinctConfig n d) : RealizableSqDist n d :=
  ⟨pairwiseSqDist z.1, ⟨z, rfl⟩⟩

theorem toRealizableSqDist_def {n d : ℕ} (z : DistinctConfig n d) :
    toRealizableSqDist z = ⟨pairwiseSqDist z.1, ⟨z, rfl⟩⟩ :=
  rfl

@[simp]
theorem toRealizableSqDist_val {n d : ℕ} (z : DistinctConfig n d) :
    (toRealizableSqDist z).1 = pairwiseSqDist z.1 :=
  rfl

theorem continuous_toRealizableSqDist (n d : ℕ) :
    Continuous (toRealizableSqDist (n := n) (d := d)) :=
  (continuous_pairwiseSqDist n d).comp continuous_subtype_val |>.subtype_mk _

theorem measurable_toRealizableSqDist (n d : ℕ) :
    Measurable (toRealizableSqDist (n := n) (d := d)) :=
  (continuous_toRealizableSqDist n d).measurable

theorem realizableSqDist_pos {n d : ℕ} (u : RealizableSqDist n d) (p : PairIdx n) :
    0 < u.1 p := by
  obtain ⟨z, hz⟩ := u.2
  simpa [← hz] using pairwiseSqDist_pos_of_injective z.2 p

/-- Nonemptiness of `DistinctConfig n d` when `1 ≤ d` (for `n ≤ 1`, or via scalar multiples of the
first standard basis vector for `n ≥ 2`). -/
theorem nonempty_distinctConfig {n d : ℕ} (hd : 1 ≤ d) :
    Nonempty (DistinctConfig n d) := by
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨⟨fun k ↦ (k : ℝ) • EuclideanSpace.single i0 (1 : ℝ), ?_⟩⟩
  intro a b hab
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i0) hab
  simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true,
    smul_eq_mul, mul_one, Nat.cast_inj] at hcoord
  exact Fin.ext hcoord

theorem nonempty_realizableSqDist {n d : ℕ} (hd : 1 ≤ d) :
    Nonempty (RealizableSqDist n d) :=
  let ⟨z⟩ := nonempty_distinctConfig (n := n) hd
  ⟨toRealizableSqDist z⟩

/-- The `n × n` RBF correlation matrix `R(u)` with `R(u)_{ss} = 1` and
`R(u)_{st} = exp (-u_{min(s,t), max(s,t)} / (2 * r ^ 2))`. -/
def corrMatrix (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s t ↦
    if hlt : s < t then Real.exp (-u ⟨(s, t), hlt⟩ / (2 * r ^ 2))
    else if hgt : t < s then Real.exp (-u ⟨(t, s), hgt⟩ / (2 * r ^ 2))
    else 1

theorem corrMatrix_def (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) :
    corrMatrix r u = Matrix.of fun s t ↦
      if hlt : s < t then Real.exp (-u ⟨(s, t), hlt⟩ / (2 * r ^ 2))
      else if hgt : t < s then Real.exp (-u ⟨(t, s), hgt⟩ / (2 * r ^ 2))
      else 1 :=
  rfl

@[simp]
theorem corrMatrix_diag (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) (s : Fin n) :
    corrMatrix r u s s = 1 := by
  simp [corrMatrix]

theorem corrMatrix_lt (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) {s t : Fin n} (hst : s < t) :
    corrMatrix r u s t = Real.exp (-u ⟨(s, t), hst⟩ / (2 * r ^ 2)) := by
  simp [corrMatrix, hst]

theorem corrMatrix_gt (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) {s t : Fin n} (hts : t < s) :
    corrMatrix r u s t = Real.exp (-u ⟨(t, s), hts⟩ / (2 * r ^ 2)) := by
  simp [corrMatrix, not_lt.mpr hts.le, hts]

theorem corrMatrix_symm (r : ℝ) {n : ℕ} (u : PairIdx n → ℝ) (s t : Fin n) :
    corrMatrix r u s t = corrMatrix r u t s := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [corrMatrix_lt r u hlt, corrMatrix_gt r u hlt]
  · rfl
  · rw [corrMatrix_gt r u hgt, corrMatrix_lt r u hgt]

theorem continuous_corrMatrix (r : ℝ) (n : ℕ) :
    Continuous (corrMatrix r (n := n)) := by
  refine continuous_matrix fun s t ↦ ?_
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simp_rw [corrMatrix_lt r _ hlt]
    exact Real.continuous_exp.comp
      (((continuous_apply (⟨(s, t), hlt⟩ : PairIdx n)).neg).div_const _)
  · simp_rw [corrMatrix_diag]
    exact continuous_const
  · simp_rw [corrMatrix_gt r _ hgt]
    exact Real.continuous_exp.comp
      (((continuous_apply (⟨(t, s), hgt⟩ : PairIdx n)).neg).div_const _)

theorem corrMatrix_pairwiseSqDist_eq_gramMatrix (r : ℝ) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    corrMatrix r (pairwiseSqDist z) = RKHS.gramMatrix (rbfKernel r) z := by
  ext s t
  rw [RKHS.gramMatrix_apply, rbfKernel_apply]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [corrMatrix_lt _ _ hlt, pairwiseSqDist_apply]
  · simp
  · rw [corrMatrix_gt _ _ hgt, pairwiseSqDist_apply, norm_sub_rev]

theorem posDef_corrMatrix_of_distinct {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : DistinctConfig n d) :
    (corrMatrix r (pairwiseSqDist z.1)).PosDef := by
  rw [corrMatrix_pairwiseSqDist_eq_gramMatrix]
  exact (isStrictPdKernel_rbfKernel hr d).posDef_gramMatrix z.2

theorem posDef_corrMatrix_of_realizable {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) :
    (corrMatrix r u.1).PosDef := by
  obtain ⟨z, hz⟩ := u.2
  simpa [← hz] using posDef_corrMatrix_of_distinct hr z

/-- The Kronecker covariance matrix `R(u) ⊗ I_d` on `Fin n × Fin d`. -/
def jointCovMatrix (r : ℝ) {n : ℕ} (d : ℕ) (u : PairIdx n → ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  corrMatrix r u ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem jointCovMatrix_def (r : ℝ) {n : ℕ} (d : ℕ) (u : PairIdx n → ℝ) :
    jointCovMatrix r d u = corrMatrix r u ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

@[simp]
theorem jointCovMatrix_apply (r : ℝ) {n : ℕ} (d : ℕ) (u : PairIdx n → ℝ)
    (i j : Fin n × Fin d) :
    jointCovMatrix r d u i j =
      corrMatrix r u i.1 j.1 * (1 : Matrix (Fin d) (Fin d) ℝ) i.2 j.2 :=
  rfl

theorem continuous_jointCovMatrix (r : ℝ) (n d : ℕ) :
    Continuous (jointCovMatrix r (n := n) d) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [jointCovMatrix_apply]
  exact ((continuous_apply_apply i.1 j.1).comp (continuous_corrMatrix r n)).mul continuous_const

theorem posDef_jointCovMatrix_of_distinct {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : DistinctConfig n d) :
    (jointCovMatrix r d (pairwiseSqDist z.1)).PosDef :=
  (posDef_corrMatrix_of_distinct hr z).kronecker Matrix.PosDef.one

theorem posDef_jointCovMatrix_of_realizable {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) :
    (jointCovMatrix r d u.1).PosDef :=
  (posDef_corrMatrix_of_realizable hr u).kronecker Matrix.PosDef.one

theorem posSemidef_jointCovMatrix_of_realizable {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) :
    (jointCovMatrix r d u.1).PosSemidef :=
  (posDef_jointCovMatrix_of_realizable hr u).posSemidef

/-- Homeomorphism identifying `EuclideanSpace ℝ (Fin n × Fin d)` with
`Fin n → EuclideanSpace ℝ (Fin d)` via uncurrying/currying coordinates. -/
def gpConfigHomeomorph (n d : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) ≃ₜ (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun x s := WithLp.toLp 2 fun k ↦ x (s, k)
  invFun z := WithLp.toLp 2 fun sk ↦ z sk.1 sk.2
  left_inv x := by
    ext ⟨s, k⟩
    rfl
  right_inv z := by
    ext s k
    rfl
  continuous_toFun := by
    refine continuous_pi fun s ↦ ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    exact (PiLp.continuous_apply 2 _ (s, k))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun sk ↦ ?_)
    exact (PiLp.continuous_apply 2 _ sk.2).comp (continuous_apply sk.1)

@[simp]
theorem gpConfigHomeomorph_apply (n d : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (s : Fin n) (k : Fin d) :
    gpConfigHomeomorph n d x s k = x (s, k) :=
  rfl

@[simp]
theorem gpConfigHomeomorph_symm_apply (n d : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Fin n) (k : Fin d) :
    (gpConfigHomeomorph n d).symm z (s, k) = z s k :=
  rfl

/-- Measurable equivalence `EuclideanSpace ℝ (Fin n × Fin d) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d))`.
-/
def gpConfigEquiv (n d : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin d) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (gpConfigHomeomorph n d).toMeasurableEquiv

@[simp]
theorem gpConfigEquiv_apply (n d : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin d))
    (s : Fin n) (k : Fin d) :
    gpConfigEquiv n d x s k = x (s, k) :=
  rfl

@[simp]
theorem gpConfigEquiv_symm_apply (n d : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d))
    (s : Fin n) (k : Fin d) :
    (gpConfigEquiv n d).symm z (s, k) = z s k :=
  rfl

/-- The centred multi-point GP conditional step law `N(0, R(u) ⊗ I_d)` on `(ℝ^d)^n`. -/
def gpStepLaw (r : ℝ) {n d : ℕ} (u : PairIdx n → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0 (jointCovMatrix r d u)).map (gpConfigEquiv n d)

theorem gpStepLaw_def (r : ℝ) {n d : ℕ} (u : PairIdx n → ℝ) :
    gpStepLaw r u = (multivariateGaussian 0 (jointCovMatrix r d u)).map (gpConfigEquiv n d) :=
  rfl

instance instIsProbabilityMeasure_gpStepLaw (r : ℝ) (n d : ℕ) (u : PairIdx n → ℝ) :
    IsProbabilityMeasure (gpStepLaw r (n := n) (d := d) u) := by
  rw [gpStepLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (gpConfigEquiv n d).measurable.aemeasurable).mpr
    inferInstance

theorem measurable_gpStepLaw (r : ℝ) (n d : ℕ) :
    Measurable (gpStepLaw r (n := n) (d := d)) := by
  have h1 : Measurable (fun u : PairIdx n → ℝ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d)) (jointCovMatrix r d u)) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk
      (continuous_jointCovMatrix r n d).measurable)
  exact (Measure.measurable_map _ (gpConfigEquiv n d).measurable).comp h1

/-- Markov transition kernel of the full `n`-point compositional GP chain `Z_{i+1} = G_i(Z_i)`
on `(ℝ^d)^n`. -/
def gpPositionKernel (r : ℝ) (n d : ℕ) :
    Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Kernel.mk (fun z ↦ gpStepLaw r (pairwiseSqDist z))
    ((measurable_gpStepLaw r n d).comp (measurable_pairwiseSqDist n d))

theorem gpPositionKernel_apply (r : ℝ) (n d : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    gpPositionKernel r n d z = gpStepLaw r (pairwiseSqDist z) :=
  rfl

instance instIsMarkovKernel_gpPositionKernel (r : ℝ) (n d : ℕ) :
    IsMarkovKernel (gpPositionKernel r n d) where
  isProbabilityMeasure _ := instIsProbabilityMeasure_gpStepLaw r n d _

/-- Induced vector Gaussian process law on `ℝ^d → ℝ^d` with `d` i.i.d. scalar RBF-kernel GP
coordinates (`gaussianProcessLaw 0 (rbfKernel r)`). -/
def vectorGPLaw {r : ℝ} (hr : 0 < r) (d : ℕ) :
    Measure (Fin d → (EuclideanSpace ℝ (Fin d) → ℝ)) :=
  Measure.pi fun _ : Fin d ↦
    gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
      (isCovarianceKernel_rbfKernel hr d)

theorem vectorGPLaw_def {r : ℝ} (hr : 0 < r) (d : ℕ) :
    vectorGPLaw hr d = Measure.pi fun _ : Fin d ↦
      gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
        (isCovarianceKernel_rbfKernel hr d) :=
  rfl

instance instIsProbabilityMeasure_vectorGPLaw {r : ℝ} (hr : 0 < r) (d : ℕ) :
    IsProbabilityMeasure (vectorGPLaw hr d) := by
  rw [vectorGPLaw_def]
  infer_instance

/-- Evaluation map of a vector GP sample `G = (G^{(1)}, ..., G^{(d)})` at `n` points `z`. -/
def evalVectorGP {n d : ℕ} (G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ G k (z s)

theorem evalVectorGP_def {n d : ℕ} (G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin n) :
    evalVectorGP G z s = WithLp.toLp 2 fun k ↦ G k (z s) :=
  rfl

@[simp]
theorem evalVectorGP_apply {n d : ℕ} (G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin n) (k : Fin d) :
    evalVectorGP G z s k = G k (z s) :=
  rfl

/-- Specification of the compositional GP Markov chain `{Z_i}` on `(ℝ^d)^n` driven by
`gpPositionKernel r n d` with initial law `ν`. -/
def IsGPCompositionChain (r : ℝ) (n d : ℕ)
    (ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))) : Prop :=
  HasLaw (fun ω i ↦ Z i ω) (TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d)) P

theorem isGPCompositionChain_def (r : ℝ) (n d : ℕ)
    (ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))) :
    IsGPCompositionChain r n d ν P Z =
      HasLaw (fun ω i ↦ Z i ω) (TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d))
        P :=
  rfl

@[simp]
theorem isGPCompositionChain_iff (r : ℝ) (n d : ℕ)
    (ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))) :
    IsGPCompositionChain r n d ν P Z ↔
      HasLaw (fun ω i ↦ Z i ω) (TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d))
        P :=
  Iff.rfl

private theorem ae_pairwise_ne_subspace {n d : ℕ} (hd : 1 ≤ d) (s t : Fin n) (hst : s ≠ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin n × Fin d)))
      {x : EuclideanSpace ℝ (Fin n × Fin d) |
        (gpConfigEquiv n d x) s = (gpConfigEquiv n d x) t} = 0 := by
  let L : EuclideanSpace ℝ (Fin n × Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ gpConfigEquiv n d x s - gpConfigEquiv n d x t
      map_add' := fun x y ↦ by ext k; simp; ring
      map_smul' := fun c x ↦ by ext k; simp; ring }
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin d)) := LinearMap.ker L
  have hset : {x : EuclideanSpace ℝ (Fin n × Fin d) |
      (gpConfigEquiv n d x) s = (gpConfigEquiv n d x) t} = (S : Set _) := by
    ext x
    simp [S, L, sub_eq_zero]
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    let i0 : Fin d := ⟨0, hd⟩
    let e : EuclideanSpace ℝ (Fin n × Fin d) := EuclideanSpace.single (s, i0) (1 : ℝ)
    have he : e ∈ S := htop ▸ Submodule.mem_top
    have hL0 : L e = 0 := LinearMap.mem_ker.mp he
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i0) hL0
    simp [L, e, hst, PiLp.sub_apply, gpConfigEquiv_apply, EuclideanSpace.single] at hcoord
  rw [hset]
  exact Measure.addHaar_submodule volume S hS_ne_top

theorem gpStepLaw_ae_injective {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) :
    ∀ᵐ z ∂(gpStepLaw r (n := n) (d := d) u.1), Function.Injective z := by
  have hcov_pd : (jointCovMatrix r d u.1).PosDef := posDef_jointCovMatrix_of_realizable hr u
  have hg_ac :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n × Fin d)) (jointCovMatrix r d u.1) ≪
        volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hcov_pd]
    exact withDensity_absolutelyContinuous _ _
  have hzero_pair : ∀ s t : Fin n, s ≠ t →
      (gpStepLaw r u.1) {z : Fin n → EuclideanSpace ℝ (Fin d) | z s = z t} = 0 := by
    intro s t hst
    rw [gpStepLaw_def, Measure.map_apply (gpConfigEquiv n d).measurable
      (measurableSet_eq_fun (measurable_pi_apply s) (measurable_pi_apply t))]
    exact hg_ac (ae_pairwise_ne_subspace hd s t hst)
  have hcompl :
      {z : Fin n → EuclideanSpace ℝ (Fin d) | ¬Function.Injective z} =
        ⋃ (s : Fin n) (t : Fin n) (_ : s ≠ t),
          {z : Fin n → EuclideanSpace ℝ (Fin d) | z s = z t} := by
    ext z
    simp [Function.Injective, not_forall, and_comm]
  rw [ae_iff, hcompl, measure_iUnion_null_iff]
  intro s
  rw [measure_iUnion_null_iff]
  intro t
  rw [measure_iUnion_null_iff]
  intro hst
  exact hzero_pair s t hst

theorem gpStepLaw_ae_mem_realizable {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) :
    ∀ᵐ z ∂(gpStepLaw r (n := n) (d := d) u.1),
      pairwiseSqDist z ∈ Set.range (fun z' : DistinctConfig n d ↦ pairwiseSqDist z'.1) :=
  (gpStepLaw_ae_injective hr hd u).mono fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩

/-- Map sending a configuration `z` to `toRealizableSqDist ⟨z, h⟩` when injective, falling back
to `u` on the null non-injective set. -/
def stepDistMap (n d : ℕ) (u : RealizableSqDist n d)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) : RealizableSqDist n d :=
  let _ := Classical.propDecidable
  if h : Function.Injective z then toRealizableSqDist ⟨z, h⟩ else u

theorem stepDistMap_def (n d : ℕ) (u : RealizableSqDist n d)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    stepDistMap n d u z =
      let _ := Classical.propDecidable
      if h : Function.Injective z then toRealizableSqDist ⟨z, h⟩ else u :=
  rfl

theorem stepDistMap_of_injective {n d : ℕ} (u : RealizableSqDist n d)
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (hz : Function.Injective z) :
    stepDistMap n d u z = toRealizableSqDist ⟨z, hz⟩ := by
  let _ := Classical.propDecidable
  dsimp only [stepDistMap]
  split_ifs
  rfl

theorem stepDistMap_of_not_injective {n d : ℕ} (u : RealizableSqDist n d)
    {z : Fin n → EuclideanSpace ℝ (Fin d)} (hz : ¬ Function.Injective z) :
    stepDistMap n d u z = u := by
  let _ := Classical.propDecidable
  dsimp only [stepDistMap]
  rw [dite_eq_right hz]

private lemma measurable_stepDistPair (n d : ℕ) :
    Measurable (fun uz : RealizableSqDist n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      stepDistMap n d uz.1 uz.2) := by
  let _ := Classical.propDecidable
  have hset : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective z} :=
    (TauCeti.isOpen_setOf_injective (X := EuclideanSpace ℝ (Fin d)) (κ := Fin n)).measurableSet
  have hval : Measurable (fun uz : RealizableSqDist n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      (stepDistMap n d uz.1 uz.2).1) := by
    have hfun : (fun uz : RealizableSqDist n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (stepDistMap n d uz.1 uz.2).1) =
        fun uz ↦ if Function.Injective uz.2 then pairwiseSqDist uz.2 else uz.1.1 := by
      funext uz
      dsimp only [stepDistMap]
      split_ifs <;> rfl
    rw [hfun]
    exact Measurable.piecewise (hset.preimage measurable_snd)
      ((measurable_pairwiseSqDist n d).comp measurable_snd)
      (measurable_subtype_coe.comp measurable_fst)
  exact hval.subtype_mk

theorem measurable_stepDistMap (n d : ℕ) (u : RealizableSqDist n d) :
    Measurable (stepDistMap n d u) :=
  (measurable_stepDistPair n d).comp measurable_prodMk_left

/-- Induced Markov transition kernel on the realizable pairwise squared-distance space
`RealizableSqDist n d` when `0 < r` and `1 ≤ d`: push forward `gpStepLaw r u.1` along the
measurable map sending distinct `z` to `toRealizableSqDist z` (with a deterministic fallback on the
measure-zero non-injective set). -/
def jointDistKernel (r : ℝ) (n d : ℕ) :
    Kernel (RealizableSqDist n d) (RealizableSqDist n d) :=
  Kernel.mk
    (fun u ↦ (gpStepLaw r u.1).map (stepDistMap n d u))
    (by
      rw [Measure.measurable_measure]
      intro s hs
      have hm := measurable_stepDistPair n d
      let hker : Kernel (RealizableSqDist n d) (Fin n → EuclideanSpace ℝ (Fin d)) :=
        Kernel.mk (fun u : RealizableSqDist n d ↦ gpStepLaw r (n := n) (d := d) u.1)
          ((measurable_gpStepLaw r n d).comp measurable_subtype_coe)
      have _ : IsMarkovKernel hker := ⟨fun u ↦ instIsProbabilityMeasure_gpStepLaw r n d u.1⟩
      let hdet : Kernel (RealizableSqDist n d × (Fin n → EuclideanSpace ℝ (Fin d)))
          (RealizableSqDist n d) :=
        Kernel.deterministic (fun uz ↦ stepDistMap n d uz.1 uz.2) hm
      have hcomp : (fun u : RealizableSqDist n d ↦ (hdet ∘ₖ (Kernel.id ×ₖ hker)) u s) =
          fun u ↦ ((gpStepLaw r (n := n) (d := d) u.1).map (stepDistMap n d u)) s := by
        funext u
        rw [Kernel.comp_apply' _ _ u hs, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
        rw [lintegral_map _ measurable_prodMk_left]
        · have heq : (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
              hdet (u, z) s) = (stepDistMap n d u ⁻¹' s).indicator 1 := by
            funext z
            dsimp only [hdet]
            rw [Kernel.deterministic_apply' hm _ hs]
            rfl
          rw [heq, lintegral_indicator_one (hs.preimage (measurable_stepDistMap n d u)),
            ← Measure.map_apply (measurable_stepDistMap n d u) hs]
          rfl
        · exact Kernel.measurable_coe hdet hs
      rw [← hcomp]
      exact Kernel.measurable_coe (hdet ∘ₖ (Kernel.id ×ₖ hker)) hs)

theorem jointDistKernel_apply (r : ℝ) (n d : ℕ) (u : RealizableSqDist n d) :
    jointDistKernel r n d u = (gpStepLaw r u.1).map (stepDistMap n d u) :=
  rfl

instance instIsMarkovKernel_jointDistKernel (r : ℝ) (n d : ℕ) :
    IsMarkovKernel (jointDistKernel r n d) := by
  refine ⟨fun u ↦ ?_⟩
  rw [jointDistKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_stepDistMap n d u).aemeasurable).mpr inferInstance

theorem jointDistKernel_apply_val {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) :
    (jointDistKernel r n d u).map Subtype.val =
      (gpStepLaw r (n := n) (d := d) u.1).map pairwiseSqDist := by
  rw [jointDistKernel_apply,
    Measure.map_map measurable_subtype_coe (measurable_stepDistMap n d u)]
  refine Measure.map_congr ?_
  filter_upwards [gpStepLaw_ae_injective hr hd u] with z hz
  simp [stepDistMap_of_injective u hz]

/-! ### 4. Subcritical Jensen Parameters -/

/-- Auxiliary function `g(α) = (1 - exp (-α)) / α` appearing in `eq:sync_L_star`. -/
def alphaRatio (α : ℝ) : ℝ :=
  (1 - Real.exp (-α)) / α

theorem alphaRatio_def (α : ℝ) : alphaRatio α = (1 - Real.exp (-α)) / α :=
  rfl

@[simp]
theorem alphaRatio_apply (α : ℝ) : alphaRatio α = (1 - Real.exp (-α)) / α :=
  rfl

theorem continuousOn_alphaRatio_Ioi : ContinuousOn alphaRatio (Ioi 0) := by
  unfold alphaRatio
  refine ContinuousOn.div
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
    continuousOn_id fun α hα ↦ ne_of_gt hα

theorem alphaRatio_pos {α : ℝ} (hα : 0 < α) : 0 < alphaRatio α := by
  rw [alphaRatio_def]
  have h1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  exact div_pos (sub_pos.mpr h1) hα

theorem alphaRatio_lt_one {α : ℝ} (hα : 0 < α) : alphaRatio α < 1 := by
  rw [alphaRatio_def, div_lt_one hα]
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hα.ne')
  linarith

theorem strictAntiOn_alphaRatio_Ioi : StrictAntiOn alphaRatio (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_alphaRatio_Ioi fun α hα ↦ ?_
  rw [interior_Ioi] at hα
  have hpos : 0 < α := hα
  have hderiv : HasDerivAt alphaRatio
      ((Real.exp (-α) * α - (1 - Real.exp (-α)) * 1) / α ^ 2) α := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-α)) α := by
      have h := (hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α).neg.exp
      refine h.congr_deriv ?_
      change 0 - rexp (-α) * -1 = rexp (-α)
      ring
    exact hnum.div (hasDerivAt_id α) hpos.ne'
  rw [hderiv.deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hpos)
  have hexp : 1 + α < Real.exp α := by
    simpa [add_comm] using Real.add_one_lt_exp hpos.ne'
  have hmul : (1 + α) * Real.exp (-α) < Real.exp α * Real.exp (-α) :=
    mul_lt_mul_of_pos_right hexp (Real.exp_pos (-α))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

theorem tendsto_alphaRatio_nhdsWithin_zero :
    Tendsto alphaRatio (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)).neg.exp
    refine h.congr_deriv ?_
    change 0 - rexp (-0) * -1 = 1
    simp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hmono : Tendsto (slope (fun t : ℝ ↦ 1 - Real.exp (-t)) 0) (𝓝[>] 0) (𝓝 1) :=
    hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  refine hmono.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [alphaRatio, slope_def_field, sub_zero]

theorem tendsto_alphaRatio_atTop :
    Tendsto alphaRatio atTop (𝓝 0) := by
  have h1 : Tendsto (fun α : ℝ ↦ 1 - Real.exp (-α)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have h2 : Tendsto (fun α : ℝ ↦ (α : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  refine hmul.congr ?_
  intro α
  simp [alphaRatio, div_eq_mul_inv]

theorem existsUnique_alphaRatio_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃! α : ℝ, 0 < α ∧ alphaRatio α = y := by
  obtain ⟨b, hb0, hby⟩ : ∃ b : ℝ, 0 < b ∧ alphaRatio b < y := by
    have hev := tendsto_alphaRatio_atTop.eventually (eventually_lt_nhds hy0)
    obtain ⟨B, hB⟩ := eventually_atTop.mp hev
    exact ⟨max B 1, by positivity, hB (max B 1) (le_max_left B 1)⟩
  obtain ⟨a, ha0, hay⟩ : ∃ a : ℝ, 0 < a ∧ y < alphaRatio a := by
    have hev := tendsto_alphaRatio_nhdsWithin_zero.eventually (eventually_gt_nhds hy1)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨ε / 2, half_pos hε, hball ?_ (half_pos hε)⟩
    simpa [Real.dist_eq, abs_of_pos hε, abs_of_pos (half_pos hε)] using half_lt_self hε
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have := strictAntiOn_alphaRatio_Ioi hb0 ha0 hlt
    linarith
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha0 hx.1
  obtain ⟨α, hαmem, hαeq⟩ :=
    intermediate_value_Icc' hab (continuousOn_alphaRatio_Ioi.mono hsub) ⟨hby.le, hay.le⟩
  refine ⟨α, ⟨lt_of_lt_of_le ha0 hαmem.1, hαeq⟩, ?_⟩
  intro α' ⟨hα'0, hα'eq⟩
  exact strictAntiOn_alphaRatio_Ioi.injOn hα'0 (lt_of_lt_of_le ha0 hαmem.1) (hα'eq.trans hαeq.symm)

/-- Unique parameter `α ∈ (0, ∞)` satisfying `(1 - exp (-α)) / α = (r / r_c(d)) ^ 2` when
`0 < r < r_c(d)`. -/
def alphaParam (r : ℝ) (d : ℕ) : ℝ :=
  if h : 0 < r ∧ r < criticalRadius d then
    Classical.choose (existsUnique_alphaRatio_eq
      (sq_pos_of_pos (div_pos h.1 (criticalRadius_pos d)))
      (by
        have hlt : r / criticalRadius d < 1 := (div_lt_one (criticalRadius_pos d)).mpr h.2
        have hnn : 0 ≤ r / criticalRadius d := (div_pos h.1 (criticalRadius_pos d)).le
        nlinarith))
  else 0

theorem alphaParam_spec {r : ℝ} (hr : 0 < r) {d : ℕ} (hrc : r < criticalRadius d) :
    0 < alphaParam r d ∧ alphaRatio (alphaParam r d) = (r / criticalRadius d) ^ 2 := by
  have hy0 : 0 < (r / criticalRadius d) ^ 2 := sq_pos_of_pos (div_pos hr (criticalRadius_pos d))
  have hy1 : (r / criticalRadius d) ^ 2 < 1 := by
    have hlt : r / criticalRadius d < 1 := (div_lt_one (criticalRadius_pos d)).mpr hrc
    have hnn : 0 ≤ r / criticalRadius d := (div_pos hr (criticalRadius_pos d)).le
    nlinarith
  have hcond : 0 < r ∧ r < criticalRadius d := ⟨hr, hrc⟩
  dsimp only [alphaParam]
  split_ifs
  exact (Classical.choose_spec (existsUnique_alphaRatio_eq hy0 hy1)).1

theorem alphaParam_unique {r α : ℝ} (hr : 0 < r) {d : ℕ} (hrc : r < criticalRadius d)
    (hα : 0 < α) (heq : alphaRatio α = (r / criticalRadius d) ^ 2) :
    α = alphaParam r d := by
  have hspec := alphaParam_spec hr hrc
  exact strictAntiOn_alphaRatio_Ioi.injOn hα hspec.1 (heq.trans hspec.2.symm)

/-- Subcritical Jensen upper bound `L_*(r, d) = log (2 * r ^ 2 * α)` from `eq:sync_L_star`. -/
def lStar (r : ℝ) (d : ℕ) : ℝ :=
  Real.log (2 * r ^ 2 * alphaParam r d)

theorem lStar_def (r : ℝ) (d : ℕ) :
    lStar r d = Real.log (2 * r ^ 2 * alphaParam r d) :=
  rfl

/-- Dimension-independent scaling parameter `α(λ) ∈ (0, ∞)` satisfying
`(1 - exp (-α(λ))) / α(λ) = λ ^ 2` for `λ ∈ (0, 1)`. -/
def alphaLambda (lam : ℝ) : ℝ :=
  if h : 0 < lam ∧ lam < 1 then
    Classical.choose (existsUnique_alphaRatio_eq (sq_pos_of_pos h.1)
      (by have := h.1.le; nlinarith [h.2]))
  else 0

theorem alphaLambda_spec {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < alphaLambda lam ∧ alphaRatio (alphaLambda lam) = lam ^ 2 := by
  have hy0 : 0 < lam ^ 2 := sq_pos_of_pos h0
  have hy1 : lam ^ 2 < 1 := by nlinarith
  have hcond : 0 < lam ∧ lam < 1 := ⟨h0, h1⟩
  dsimp only [alphaLambda]
  split_ifs
  exact (Classical.choose_spec (existsUnique_alphaRatio_eq hy0 hy1)).1

theorem alphaLambda_unique {lam α : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hα : 0 < α) (heq : alphaRatio α = lam ^ 2) :
    α = alphaLambda lam := by
  have hspec := alphaLambda_spec h0 h1
  exact strictAntiOn_alphaRatio_Ioi.injOn hα hspec.1 (heq.trans hspec.2.symm)

end Papers.arxiv_2606_08218

