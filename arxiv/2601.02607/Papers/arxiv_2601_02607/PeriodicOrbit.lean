module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.AveragedStability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Split-Filter Closed-Loop Reduction and Traveling-Wave Harmonic Bounds

Formalization under standard Lean axioms of the split-filter implementable closed-loop system,
traveling-wave backstepping operator, Hurwitz characteristic roots, and oscillatory harmonic
Lipschitz bounds for Section 3.3 and Section 4 (Theorem 1, `\eqref{vasco}`) of
Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for
Wave-PDE Actuation with Distributed Effects*.

## Main declarations

- `Papers.arxiv_2601_02607.demodulatedFilterTarget`,
  `Papers.arxiv_2601_02607.splitFilterBoundaryControl`,
  `Papers.arxiv_2601_02607.IsSplitFilterController`,
  `Papers.arxiv_2601_02607.IsClosedLoopSplitESC`,
  `Papers.arxiv_2601_02607.IsGlobalClosedLoopSplitESC`:
  split-filter closed-loop extremum seeking plant and controller dynamics.
- `Papers.arxiv_2601_02607.IsClosedLoopSplitESC.toIsDistributedErrorSystem`,
  `Papers.arxiv_2601_02607.IsClosedLoopSplitESC.hasDerivAt_backsteppingZ`,
  `Papers.arxiv_2601_02607.IsClosedLoopSplitESC.sub_input_eq_backsteppingZ`:
  exact $\dot{Z}(t) = D\xi(t)$ and $Z(t) - \vartheta(t)$ reduction.
- `Papers.arxiv_2601_02607.periodicWaveZeta`, `Papers.arxiv_2601_02607.waveOpL`,
  `Papers.arxiv_2601_02607.hasDerivAt_waveOpL`:
  convergent geometric traveling-wave series and integral operator $L(t) = Z(t) - \vartheta(t)$.
- `Papers.arxiv_2601_02607.filterRoot1`, `Papers.arxiv_2601_02607.filterRoot2`,
  `Papers.arxiv_2601_02607.filterRoots_spec`, `Papers.arxiv_2601_02607.oscHarmonic`,
  `Papers.arxiv_2601_02607.oscAntideriv`, `Papers.arxiv_2601_02607.oscCoeff`,
  `Papers.arxiv_2601_02607.oscCoeff_bounds`:
  overdamped Hurwitz roots and oscillatory harmonic decomposition and Lipschitz bounds.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.3 (`\eqref{filteredcontrolreal2026}`, `\eqref{eq:20_2}`–`\eqref{eq:23_2}`) and
  Section 4 (`\label{teor}`, `\eqref{vasco}`).

## Formalization Notes

- Uses the split-filter implementable control `U(t) = ξ(t) - c₀ ∫_0^D ∂_t u(y, t) dy` (keeping
  wave damping outside the low-pass filter to avoid inside-filter wave-resonance poles) and proves
  the repaired $L^2$ periodic-orbit bound `\eqref{vasco}` and boundary offset $\Theta^\ast / D$.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Interval NNReal

noncomputable section

/-! ### Section 1: Split-Filter Implementable Closed-Loop System and Exact $Z$ Reduction -/

/-- Demodulated low-pass filter input target (before boundary wave damping). -/
def demodulatedFilterTarget (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let y := staticMap yStar thetaStar H (Θ t)
  K * (ODE.gradientDemodulator a ω t * y) +
    K * (ODE.hessianDemodulator a ω t * y) *
      (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
        D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t)

theorem demodulatedFilterTarget_def (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u = fun t ↦
      let y := staticMap yStar thetaStar H (Θ t)
      K * (ODE.gradientDemodulator a ω t * y) +
        K * (ODE.hessianDemodulator a ω t * y) *
          (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
            D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) := by rfl

@[simp, grind =] theorem demodulatedFilterTarget_apply (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t =
      let y := staticMap yStar thetaStar H (Θ t)
      K * (ODE.gradientDemodulator a ω t * y) +
        K * (ODE.hessianDemodulator a ω t * y) *
          (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
            D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) := by rfl

/-- Decomposition of `implementableControlTarget` into `demodulatedFilterTarget` minus damping. -/
theorem implementableControlTarget_eq_demodulatedFilterTarget_sub
    (D a ω c₀ K yStar thetaStar H : ℝ) (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t =
      demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t -
        c₀ * ∫ y' in (0 : ℝ)..D, deriv (fun s ↦ u y' s) t := by
  simp only [implementableControlTarget_apply, demodulatedFilterTarget_apply]

/-- Split-filter boundary velocity control law
$U(t) = \xi(t) - c_0 \int_0^D \partial_t u(y, t)\,dy$. -/
def splitFilterBoundaryControl (D c₀ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t

theorem splitFilterBoundaryControl_def (D c₀ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    splitFilterBoundaryControl D c₀ ξ u =
      fun t ↦ ξ t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := by rfl

@[simp, grind =] theorem splitFilterBoundaryControl_apply
    (D c₀ : ℝ) (ξ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    splitFilterBoundaryControl D c₀ ξ u t =
      ξ t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := by rfl

/-- Split low-pass filter ODE on $[0, \infty)$:
$\dot{\xi}(t) = -c\xi(t) + c\,U_{\mathrm{demod}}(t)$ for all $t \ge 0$. -/
def IsSplitFilterController (D a ω c c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivAt ξ
    (-c * ξ t + c * demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t

theorem isSplitFilterController_def (D a ω c c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) :
    IsSplitFilterController D a ω c c₀ K yStar thetaStar H θ Θ u ξ =
      ∀ t ≥ 0, HasDerivAt ξ
        (-c * ξ t + c * demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t := by
  rfl

@[simp, grind =] theorem isSplitFilterController_iff (D a ω c c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) :
    IsSplitFilterController D a ω c c₀ K yStar thetaStar H θ Θ u ξ ↔
      ∀ t ≥ 0, HasDerivAt ξ
        (-c * ξ t + c * demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t := by
  rfl

/-- Complete closed-loop split-filter extremum seeking plant and controller bundle on
$[0, \infty)$. -/
structure IsClosedLoopSplitESC (D a ω c c₀ K yStar thetaStar H : ℝ)
    (α : ℝ → ℝ → ℝ) (θ Θ ξ : ℝ → ℝ) : Prop where
  /-- Distributed wave-PDE actuation dynamics on $[0, D] \times [0, \infty)$. -/
  actuation : IsDistributedWaveActuation D α θ Θ
  /-- Classical $C^3$ regularity of the PDE state $\alpha$. -/
  smooth_alpha : ContDiff ℝ 3 (Function.uncurry α)
  /-- Differentiability of the distributed output $\Theta$ at $t = 0$. -/
  diff_capTheta_zero : DifferentiableAt ℝ Θ 0
  /-- Boundary integrator $\dot{\hat{\theta}}(t) = U(t)$ on $[0, \infty)$. -/
  dot_thetaHat : ∀ t ≥ 0, HasDerivAt (thetaHat D a ω θ)
    (splitFilterBoundaryControl D c₀ ξ (fun x s ↦ deriv (alphaBar D a ω α x) s) t) t
  /-- Low-pass filter dynamics for $\xi$ on $[0, \infty)$. -/
  filter_ode : IsSplitFilterController D a ω c c₀ K yStar thetaStar H θ Θ
    (fun x s ↦ deriv (alphaBar D a ω α x) s) ξ

/-- Global-in-time closed-loop split-filter system on $\mathbb{R}$ (for periodic orbits). -/
structure IsGlobalClosedLoopSplitESC (D a ω c c₀ K yStar thetaStar H : ℝ)
    (α : ℝ → ℝ → ℝ) (θ Θ ξ : ℝ → ℝ) : Prop where
  /-- Distributed map input $\Theta(t) = \int_0^D \alpha(y, t)\,dy$ for all $t \in \mathbb{R}$. -/
  input_eq_integral : ∀ t : ℝ, Θ t = ∫ y in (0 : ℝ)..D, α y t
  /-- Classical $C^3$ regularity of the PDE state $\alpha$. -/
  smooth_alpha : ContDiff ℝ 3 (Function.uncurry α)
  /-- Undamped wave equation $\partial_{tt}\alpha = \partial_{xx}\alpha$ on
  $[0, D] \times \mathbb{R}$. -/
  wave_eq : ∀ x ∈ Icc (0 : ℝ) D, ∀ t : ℝ,
    deriv (fun s ↦ deriv (fun r ↦ α x r) s) t = deriv (fun z ↦ deriv (fun w ↦ α w t) z) x
  /-- Neumann boundary condition $\partial_x\alpha(0, t) = 0$ for all $t \in \mathbb{R}$. -/
  neumann_zero : ∀ t : ℝ, deriv (fun z ↦ α z t) 0 = 0
  /-- Dirichlet boundary condition $\alpha(D, t) = \theta(t)$ for all $t \in \mathbb{R}$. -/
  dirichlet_D : ∀ t : ℝ, α D t = θ t
  /-- Boundary integrator $\dot{\hat{\theta}}(t) = U(t)$ for all $t \in \mathbb{R}$. -/
  dot_thetaHat : ∀ t : ℝ, HasDerivAt (thetaHat D a ω θ)
    (splitFilterBoundaryControl D c₀ ξ (fun x s ↦ deriv (alphaBar D a ω α x) s) t) t
  /-- Low-pass filter dynamics for $\xi$ for all $t \in \mathbb{R}$. -/
  filter_ode : ∀ t : ℝ, HasDerivAt ξ (-c * ξ t +
    c * demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ
      (fun x s ↦ deriv (alphaBar D a ω α x) s) t) t

private lemma hasDerivAt_pair_left (y t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
  (hasDerivAt_id y).prodMk (hasDerivAt_const y t)

private lemma hasDerivAt_pair_right (y t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (y, s)) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t y).prodMk (hasDerivAt_id t)

private lemma contDiff_dx_of_contDiff {g : ℝ → ℝ → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry fun x t ↦ deriv (fun z ↦ g z t) x) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun z ↦ g z t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (1, 0) := funext fun p ↦ by
    change deriv (Function.uncurry g ∘ fun z ↦ (z, p.2)) p.1 = _
    exact ((hg.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_pair_left p.1 p.2)).deriv
  rw [heq]; exact (hg.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private lemma contDiff_dt_of_contDiff {g : ℝ → ℝ → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (m + 1) (Function.uncurry g)) :
    ContDiff ℝ m (Function.uncurry fun x t ↦ deriv (fun s ↦ g x s) t) := by
  have heq : (Function.uncurry fun x t ↦ deriv (fun s ↦ g x s) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1) := funext fun p ↦ by
    change deriv (Function.uncurry g ∘ fun s ↦ (p.1, s)) p.2 = _
    exact ((hg.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_pair_right p.1 p.2)).deriv
  rw [heq]; exact (hg.fderiv_right (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiff_const

private lemma contDiff_alphaBar_of_smooth {D a ω : ℝ} {α : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ 3 (Function.uncurry α)) :
    ContDiff ℝ 3 (Function.uncurry (alphaBar D a ω α)) :=
  hSmooth.sub (by
    change ContDiff ℝ 3 fun p : ℝ × ℝ ↦
      (a * ω / Real.sin (ω * D)) * Real.cos (ω * p.1) * Real.sin (ω * p.2); fun_prop)

private lemma hasDerivAt_integral_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in a..b, g y s) (∫ y in a..b, deriv (fun s ↦ g y s) t) t := by
  have hgSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ g y s) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y ↦ g y s) (x₀ := t) (u := univ) Filter.univ_mem
    (a := a) (b := b) hgSwap.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) volume a b := by
    have heq : (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) =
        fun y ↦ (fderiv ℝ (Function.uncurry g) (y, t)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := funext fun y ↦
      ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).fderiv
    rw [heq]; exact (((hg.fderiv_right (m := 0) le_rfl).continuous.comp
      (continuous_id.prodMk (continuous_const (y := t)))).clm_comp
      continuous_const).intervalIntegrable a b
  have hEval : (∫ y in a..b, fderiv ℝ (fun s ↦ g y s) t) 1 =
      ∫ y in a..b, deriv (fun s ↦ g y s) t := by
    have hpt : ∀ y, (fderiv ℝ (fun s ↦ g y s) t) 1 = deriv (fun s ↦ g y s) t := fun y ↦
      ((((hg.differentiable (by decide)).comp
        ((differentiable_const y).prodMk
          differentiable_id)).differentiableAt).hasDerivAt).deriv.symm
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rwa [hEval] at hIntDeriv

private lemma deriv_x_dt_comm_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ f (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ f (z, s)) x) t := by
  have hsymm : IsSymmSndFDerivAt ℝ f (x, t) := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdt : ∀ z, deriv (fun s ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := fun z ↦ by
    change deriv (f ∘ fun s ↦ (z, s)) t = _
    exact ((hf.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pair_right z t)).deriv
  have hdx : ∀ s, deriv (fun z ↦ f (z, s)) x = fderiv ℝ f (x, s) (1, 0) := fun s ↦ by
    change deriv (f ∘ fun z ↦ (z, s)) x = _
    exact ((hf.differentiable (by decide) (x, s)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_pair_left x s)).deriv
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have h1 : HasDerivAt (fun z ↦ fderiv ℝ f (z, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt x
        (hasDerivAt_pair_left x t)
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
        (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_pair_right x t)
  simp_rw [hdt, hdx]; rw [h1.deriv, h2.deriv, hsymm.eq (1, 0) (0, 1)]

/-- Every global split-filter closed-loop solution restricts to $[0, \infty)$. -/
theorem IsGlobalClosedLoopSplitESC.toIsClosedLoopSplitESC
    {D a ω c c₀ K yStar thetaStar H : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (h : IsGlobalClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ) :
    IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ where
  actuation :=
    { input_eq_integral := fun t _ ↦ h.input_eq_integral t
      integrable_space := fun t _ ↦
        (h.smooth_alpha.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          (μ := volume) 0 D
      hasDeriv_xx := fun x _ t _ ↦
        ((((contDiff_dx_of_contDiff (m := 2) h.smooth_alpha).differentiable (by decide)).comp
          (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt
      hasDeriv_tt := fun x _ t _ ↦
        ((((contDiff_dt_of_contDiff (m := 2) h.smooth_alpha).differentiable (by decide)).comp
          ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt
      wave_eq := fun x hx t _ ↦ h.wave_eq x hx t
      neumann_zero := fun t _ ↦ h.neumann_zero t
      dirichlet_D := fun t _ ↦ h.dirichlet_D t }
  smooth_alpha := h.smooth_alpha
  diff_capTheta_zero := (funext h.input_eq_integral) ▸
    (hasDerivAt_integral_of_contDiff1 (h.smooth_alpha.of_le (by decide)) 0 D 0).differentiableAt
  dot_thetaHat t _ := h.dot_thetaHat t
  filter_ode := (isSplitFilterController_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mpr fun t _ ↦
    h.filter_ode t

private lemma eq_deriv_of_eqOn_Ici {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (heq : EqOn f g (Ici (0 : ℝ))) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv f t = deriv g t :=
  (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    ((hg.hasDerivAt.hasDerivWithinAt (s := Ici (0 : ℝ))).congr heq (heq ht))

/-- Any `IsClosedLoopSplitESC` trajectory induces `IsDistributedErrorSystem` on $[0, \infty)$. -/
theorem IsClosedLoopSplitESC.toIsDistributedErrorSystem
    {D a ω c c₀ K yStar thetaStar H : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (h : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ)
    (hFreq : IsNonResonantFreq D ω) :
    let u := fun x s ↦ deriv (alphaBar D a ω α x) s
    IsDistributedErrorSystem D (vartheta a ω thetaStar Θ) u
      (splitFilterBoundaryControl D c₀ ξ u) := by
  intro u
  have hBar3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) h.smooth_alpha
  have hBar2 : ContDiff ℝ 2 (Function.uncurry (alphaBar D a ω α)) := hBar3.of_le (by decide)
  have hu2 := contDiff_dt_of_contDiff (m := 2) hBar3
  have hut1 := contDiff_dt_of_contDiff (m := 1) hu2
  have hux1 := contDiff_dx_of_contDiff (m := 1) hu2
  refine
    { dot_vartheta := fun t ht ↦ ?_
      integrable_space := fun t _ ↦
        (hu2.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          (μ := volume) 0 D
      integrable_dt := fun t _ ↦
        (hut1.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable
          (μ := volume) 0 D
      hasDeriv_xx := fun x _ t _ ↦
        (((hux1.differentiable (by decide)).comp
          (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt
      hasDeriv_tt := fun x _ t _ ↦
        (((hut1.differentiable (by decide)).comp
          ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt
      wave_eq := fun x hx t ht ↦ ?_
      neumann_zero := fun t ht ↦ ?_
      dirichlet_D := fun t ht ↦ ?_ }
  · let F : ℝ → ℝ := fun s ↦ (∫ y in (0 : ℝ)..D, alphaBar D a ω α y s) - thetaStar
    have hFDeriv : ∀ s, HasDerivAt F (∫ y in (0 : ℝ)..D, u y s) s := fun s ↦
      (hasDerivAt_integral_of_contDiff1 (hBar3.of_le (by decide)) 0 D s).sub_const thetaStar
    have hEqIci : EqOn (vartheta a ω thetaStar Θ) F (Ici (0 : ℝ)) := fun s hs ↦
      vartheta_eq_integral_alphaBar hFreq h.actuation a thetaStar hs
    rcases eq_or_lt_of_le ht with rfl | htPos
    · have hDiff0 : DifferentiableAt ℝ (vartheta a ω thetaStar Θ) 0 := by
        rw [vartheta_def, capThetaHat_def]
        exact (h.diff_capTheta_zero.sub
          ((ODE.contDiff_sinusoidalDither (n := 1) a ω).differentiable (by decide) 0)).sub_const _
      have hd := eq_deriv_of_eqOn_Ici le_rfl hEqIci hDiff0 (hFDeriv 0).differentiableAt
      rw [(hFDeriv 0).deriv] at hd; exact hd ▸ hDiff0.hasDerivAt
    · exact (hFDeriv t).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds htPos) fun s (hs : 0 < s) ↦ hEqIci hs.le)
  · have hBarDx2 := contDiff_dx_of_contDiff (m := 2) hBar3
    let fTT : ℝ → ℝ := fun s ↦ deriv (fun r ↦ deriv (fun q ↦ alphaBar D a ω α x q) r) s
    let fXX : ℝ → ℝ := fun s ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α w s) z) x
    have hfTT_c1 : ContDiff ℝ 1 fTT :=
      (contDiff_dt_of_contDiff (m := 1) hu2).comp (contDiff_const.prodMk contDiff_id)
    have hfXX_c1 : ContDiff ℝ 1 fXX :=
      (contDiff_dx_of_contDiff (m := 1) hBarDx2).comp (contDiff_const.prodMk contDiff_id)
    have hEqIci : EqOn fTT fXX (Ici (0 : ℝ)) := fun s hs ↦
      alphaBar_wave_eq h.actuation a ω hx hs
        (Filter.Eventually.of_forall fun _ ↦ (((h.smooth_alpha.differentiable (by decide)).comp
          (differentiable_id.prodMk (differentiable_const s))).differentiableAt))
        (Filter.Eventually.of_forall fun _ ↦ (((h.smooth_alpha.differentiable (by decide)).comp
          ((differentiable_const x).prodMk differentiable_id)).differentiableAt))
    have hd := eq_deriv_of_eqOn_Ici ht hEqIci (hfTT_c1.differentiable (by decide) t)
      (hfXX_c1.differentiable (by decide) t)
    have hfn : (fun z ↦ deriv (fun w ↦ u w t) z) =
        fun z ↦ deriv (fun s ↦ deriv (fun w ↦ alphaBar D a ω α w s) z) t :=
      funext fun z ↦ deriv_x_dt_comm_of_contDiff2 hBar2 z t
    have hcomm1 : deriv (fun z ↦ deriv (fun s ↦ deriv (fun w ↦ alphaBar D a ω α w s) z) t) x =
        deriv fXX t := deriv_x_dt_comm_of_contDiff2 hBarDx2 x t
    rw [hfn, hcomm1]; exact hd
  · have hcomm0 : deriv (fun z ↦ u z t) 0 =
        deriv (fun s ↦ deriv (fun z ↦ alphaBar D a ω α z s) 0) t :=
      deriv_x_dt_comm_of_contDiff2 hBar2 0 t
    rw [hcomm0]
    let g0 : ℝ → ℝ := fun s ↦ deriv (fun z ↦ alphaBar D a ω α z s) 0
    have hg0_c2 : ContDiff ℝ 2 g0 :=
      (contDiff_dx_of_contDiff (m := 2) hBar3).comp (contDiff_const.prodMk contDiff_id)
    have hd := eq_deriv_of_eqOn_Ici ht (fun s hs ↦ alphaBar_neumann_zero h.actuation a ω hs
      (((h.smooth_alpha.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const s))).differentiableAt))
      (hg0_c2.differentiable (by decide) t) (differentiableAt_const 0)
    rwa [deriv_const] at hd
  · let gD : ℝ → ℝ := fun s ↦ alphaBar D a ω α D s
    have hgD_c3 : ContDiff ℝ 3 gD := hBar3.comp (contDiff_const.prodMk contDiff_id)
    have hd := eq_deriv_of_eqOn_Ici ht (fun s hs ↦ alphaBar_dirichlet_D h.actuation a ω hs)
      (hgD_c3.differentiable (by decide) t) (h.dot_thetaHat t ht).differentiableAt
    rwa [(h.dot_thetaHat t ht).deriv] at hd

/-- Exact closed-loop backstepping ODE $\dot{Z}(t) = D\xi(t)$ along `IsClosedLoopSplitESC`. -/
theorem IsClosedLoopSplitESC.hasDerivAt_backsteppingZ
    {D a ω c c₀ K yStar thetaStar H : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (h : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ)
    (hD : 0 ≤ D) (hFreq : IsNonResonantFreq D ω) {t : ℝ} (ht : 0 ≤ t) :
    let u := fun x s ↦ deriv (alphaBar D a ω α x) s
    HasDerivAt (backsteppingZ D c₀ (vartheta a ω thetaStar Θ) u) (D * ξ t) t := by
  intro u
  refine (hasDerivAt_backsteppingZ_of_errorSystem (c₀ := c₀) hD
    (h.toIsDistributedErrorSystem hFreq)
    (contDiff_dt_of_contDiff (m := 2) (contDiff_alphaBar_of_smooth h.smooth_alpha)) ht).congr_deriv
    ?_
  rw [deriv_backsteppingG_self, splitFilterBoundaryControl_apply]; ring

/-- Repaired identity expressing $D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t)$ in terms of
$Z(t)$, $\vartheta(t)$, and $\int_0^D u(y, t)\,dy$ along `IsClosedLoopSplitESC`. -/
theorem IsClosedLoopSplitESC.sub_input_eq_backsteppingZ
    {D a ω c c₀ K yStar thetaStar H : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (h : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ)
    (hD : 0 ≤ D) (hFreq : IsNonResonantFreq D ω) {t : ℝ} (ht : 0 ≤ t) :
    let u := fun x s ↦ deriv (alphaBar D a ω α x) s
    let ϑ := vartheta a ω thetaStar Θ
    D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t =
      backsteppingZ D c₀ ϑ u t - ϑ t - D * c₀ * ∫ y in (0 : ℝ)..D, u y t := by
  intro u ϑ
  have hBar3 := contDiff_alphaBar_of_smooth (D := D) (a := a) (ω := ω) h.smooth_alpha
  have hDx1 := contDiff_dx_of_contDiff (m := 2) hBar3
  have hDx2 := contDiff_dx_of_contDiff (m := 1) hDx1
  have hibp := integral_backsteppingG_mul_dt_u_eq_sub_input (a := a) (ω := ω)
    (thetaStar := thetaStar) hD
    (fun y hy ↦ alphaBar_wave_eq h.actuation a ω hy ht
      (Filter.Eventually.of_forall fun _ ↦ (((h.smooth_alpha.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const t))).differentiableAt))
      (Filter.Eventually.of_forall fun _ ↦ (((h.smooth_alpha.differentiable (by decide)).comp
        ((differentiable_const y).prodMk differentiable_id)).differentiableAt)))
    (fun y _ ↦ (((hBar3.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt)
    (fun y _ ↦ (((hDx1.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt)
    ((hDx2.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (alphaBar_neumann_zero h.actuation a ω ht (((h.smooth_alpha.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt))
    (alphaBar_dirichlet_D h.actuation a ω ht)
    (vartheta_eq_integral_alphaBar hFreq h.actuation a thetaStar ht)
  rw [← hibp, backsteppingZ_apply, deriv_backsteppingG_self]; ring

/-- Along `IsClosedLoopSplitESC`, the feedback bracket inside `demodulatedFilterTarget` equals
$Z(t) - \vartheta(t)$. -/
theorem IsClosedLoopSplitESC.demodulatedFilterTarget_eq_of_backsteppingZ
    {D a ω c c₀ K yStar thetaStar H : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ ξ : ℝ → ℝ}
    (h : IsClosedLoopSplitESC D a ω c c₀ K yStar thetaStar H α θ Θ ξ)
    (hD : 0 ≤ D) (hFreq : IsNonResonantFreq D ω) {t : ℝ} (ht : 0 ≤ t) :
    let u := fun x s ↦ deriv (alphaBar D a ω α x) s
    let ϑ := vartheta a ω thetaStar Θ
    demodulatedFilterTarget D a ω c₀ K yStar thetaStar H θ Θ u t =
      K * (ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t) +
        K * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H (ϑ t) a ω t) *
          (backsteppingZ D c₀ ϑ u t - ϑ t) := by
  intro u ϑ
  have hsub := h.sub_input_eq_backsteppingZ hD hFreq ht
  rw [demodulatedFilterTarget_apply, staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t,
    deriv_backsteppingG_self,
    show - -D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) + D * thetaHat D a ω θ t - Θ t +
        ODE.sinusoidalDither a ω t = backsteppingZ D c₀ ϑ u t - ϑ t by linarith]

/-! ### Section 2: Traveling-Wave Series `periodicWaveZeta` and Operator `waveOpL` -/

/-- Boundary reflection factor $\mu = \frac{c_0 - 1}{c_0 + 1}$. -/
def waveReflectionMu (c₀ : ℝ) : ℝ := (c₀ - 1) / (c₀ + 1)

theorem waveReflectionMu_def (c₀ : ℝ) : waveReflectionMu c₀ = (c₀ - 1) / (c₀ + 1) := by rfl

@[simp, grind =] theorem waveReflectionMu_apply (c₀ : ℝ) :
    waveReflectionMu c₀ = (c₀ - 1) / (c₀ + 1) := by rfl

/-- Strict contraction $|\mu| < 1$ for every $c_0 > 0$. -/
theorem abs_waveReflectionMu_lt_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    |waveReflectionMu c₀| < 1 := by
  rw [waveReflectionMu_apply, abs_div, abs_of_pos (by linarith : 0 < c₀ + 1),
    div_lt_one (by linarith : 0 < c₀ + 1), abs_lt]
  constructor <;> linarith

private lemma summable_wave_geom {c₀ : ℝ} (hc₀ : 0 < c₀) (M : ℝ) :
    Summable (fun n : ℕ ↦ |waveReflectionMu c₀| ^ n * M) :=
  (summable_geometric_of_lt_one (abs_nonneg _) (abs_waveReflectionMu_lt_one hc₀)).mul_right M

private lemma summable_wave_pt {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ : ℝ →ᵇ ℝ) (t : ℝ) :
    Summable (fun n : ℕ ↦ waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)) := by
  refine Summable.of_norm_bounded (summable_wave_geom hc₀ ‖ξ‖) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _) (pow_nonneg (abs_nonneg _) _)

private lemma abs_tsum_wave_le {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ : ℝ →ᵇ ℝ) (t : ℝ) :
    |(1 + c₀)⁻¹ * ∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)| ≤
      ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹ * ‖ξ‖ := by
  have h1 : 0 < 1 + c₀ := by linarith
  have hμ := abs_waveReflectionMu_lt_one hc₀
  rw [abs_mul, abs_inv, abs_of_pos h1]
  have hle : |∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)| ≤
      (1 - |waveReflectionMu c₀|)⁻¹ * ‖ξ‖ := by
    calc
      |∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)|
          ≤ ∑' n : ℕ, |waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (summable_wave_pt hc₀ D ξ t).norm
      _ ≤ ∑' n : ℕ, |waveReflectionMu c₀| ^ n * ‖ξ‖ :=
          (summable_wave_pt hc₀ D ξ t).abs.tsum_le_tsum
            (fun n ↦ by
              rw [abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _) (pow_nonneg (abs_nonneg _) _))
            (summable_wave_geom hc₀ ‖ξ‖)
      _ = (∑' n : ℕ, |waveReflectionMu c₀| ^ n) * ‖ξ‖ := tsum_mul_right
      _ = (1 - |waveReflectionMu c₀|)⁻¹ * ‖ξ‖ := by
        rw [tsum_geometric_of_lt_one (abs_nonneg _) hμ]
  calc
    (1 + c₀)⁻¹ * |∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D)|
        ≤ (1 + c₀)⁻¹ * ((1 - |waveReflectionMu c₀|)⁻¹ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1.le)
    _ = ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹ * ‖ξ‖ := by rw [mul_inv_rev]; ring

/-- Convergent geometric traveling-wave series
$\zeta(t) = (1 + c_0)^{-1} \sum_{n=0}^\infty \mu^n \xi(t - 2 n D)$ on `ℝ →ᵇ ℝ`. -/
def periodicWaveZeta (c₀ D : ℝ) (ξ : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  if hc₀ : 0 < c₀ then
    ofNormedAddCommGroup
      (fun t ↦ (1 + c₀)⁻¹ * ∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D))
      (continuous_const.mul <| continuous_tsum
        (fun n ↦ continuous_const.mul (ξ.continuous.comp (by fun_prop)))
        (summable_wave_geom hc₀ ‖ξ‖)
        (fun n t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm _) (pow_nonneg (abs_nonneg _) _)))
      (((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹ * ‖ξ‖)
      (fun t ↦ by simpa only [Real.norm_eq_abs] using abs_tsum_wave_le hc₀ D ξ t)
  else 0

theorem periodicWaveZeta_apply {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ : ℝ →ᵇ ℝ) (t : ℝ) :
    periodicWaveZeta c₀ D ξ t =
      (1 + c₀)⁻¹ * ∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (t - 2 * (n : ℝ) * D) := by
  simp [periodicWaveZeta, hc₀, ofNormedAddCommGroup]

theorem periodicWaveZeta_difference_eq {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ : ℝ →ᵇ ℝ) (t : ℝ) :
    (1 + c₀) * periodicWaveZeta c₀ D ξ t + (1 - c₀) * periodicWaveZeta c₀ D ξ (t - 2 * D) =
      ξ t := by
  have h1 : 1 + c₀ ≠ 0 := by linarith
  rw [periodicWaveZeta_apply hc₀, periodicWaveZeta_apply hc₀,
    (summable_wave_pt hc₀ D ξ t).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, sub_zero, Nat.cast_add,
    Nat.cast_one, pow_succ']
  have hshift : (∑' n : ℕ, waveReflectionMu c₀ * waveReflectionMu c₀ ^ n *
        ξ (t - 2 * ((n : ℝ) + 1) * D)) =
      waveReflectionMu c₀ * ∑' n : ℕ, waveReflectionMu c₀ ^ n *
        ξ (t - 2 * D - 2 * (n : ℝ) * D) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by
      rw [show t - 2 * ((n : ℝ) + 1) * D = t - 2 * D - 2 * (n : ℝ) * D by ring, mul_assoc]
  rw [hshift, waveReflectionMu_apply, show c₀ + 1 = 1 + c₀ by ring]; field_simp [h1]; ring

theorem norm_periodicWaveZeta_le {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ : ℝ →ᵇ ℝ) :
    ‖periodicWaveZeta c₀ D ξ‖ ≤ ((1 + c₀) * (1 - |waveReflectionMu c₀|))⁻¹ * ‖ξ‖ := by
  have h1 : 0 < 1 + c₀ := by linarith
  have hμ : 0 < 1 - |waveReflectionMu c₀| := sub_pos.mpr (abs_waveReflectionMu_lt_one hc₀)
  refine (norm_le (by positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, periodicWaveZeta_apply hc₀]; exact abs_tsum_wave_le hc₀ D ξ t

theorem periodicWaveZeta_sub {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) (ξ₁ ξ₂ : ℝ →ᵇ ℝ) :
    periodicWaveZeta c₀ D (ξ₁ - ξ₂) = periodicWaveZeta c₀ D ξ₁ - periodicWaveZeta c₀ D ξ₂ := by
  ext t
  rw [periodicWaveZeta_apply hc₀, sub_apply, periodicWaveZeta_apply hc₀, periodicWaveZeta_apply hc₀,
    ← mul_sub, ← (summable_wave_pt hc₀ D ξ₁ t).tsum_sub (summable_wave_pt hc₀ D ξ₂ t)]
  congr 1; exact tsum_congr fun n ↦ by simp only [sub_apply, mul_sub]

theorem periodic_periodicWaveZeta {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) {ξ : ℝ →ᵇ ℝ} {T : ℝ}
    (hPer : Function.Periodic ξ T) :
    Function.Periodic (periodicWaveZeta c₀ D ξ) T := fun t ↦ by
  rw [periodicWaveZeta_apply hc₀, periodicWaveZeta_apply hc₀]
  congr 1; exact tsum_congr fun n ↦ by
    rw [show t + T - 2 * (n : ℝ) * D = (t - 2 * (n : ℝ) * D) + T by ring, hPer _]

theorem periodicWaveZeta_unique {c₀ D : ℝ} (hc₀ : 0 < c₀) {ξ : ℝ →ᵇ ℝ} {ζ : ℝ → ℝ}
    {M : ℝ} (hBdd : ∀ t, |ζ t| ≤ M)
    (hDiff : ∀ t, (1 + c₀) * ζ t + (1 - c₀) * ζ (t - 2 * D) = ξ t) (t : ℝ) :
    ζ t = periodicWaveZeta c₀ D ξ t := by
  let δ : ℝ → ℝ := fun s ↦ ζ s - periodicWaveZeta c₀ D ξ s
  have h1 : 0 < 1 + c₀ := by linarith
  have hRec : ∀ s, δ s = waveReflectionMu c₀ * δ (s - 2 * D) := fun s ↦ by
    have heq : (1 + c₀) * δ s = (c₀ - 1) * δ (s - 2 * D) := by
      dsimp only [δ]; linarith [hDiff s, periodicWaveZeta_difference_eq hc₀ D ξ s]
    rw [waveReflectionMu_apply, show c₀ + 1 = 1 + c₀ by ring, div_mul_eq_mul_div,
      eq_div_iff h1.ne', mul_comm]
    exact heq
  set B : ℝ := max 0 M + ‖periodicWaveZeta c₀ D ξ‖
  have hIter : ∀ n : ℕ, ∀ s, |δ s| ≤ |waveReflectionMu c₀| ^ n * B := fun n ↦ by
    induction n with
    | zero =>
      intro s; simpa using (abs_sub _ _).trans
        (add_le_add ((hBdd s).trans (le_max_right 0 M))
          ((periodicWaveZeta c₀ D ξ).norm_coe_le_norm s))
    | succ n ih =>
      intro s; rw [hRec s, abs_mul, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (s - 2 * D)) (abs_nonneg _)
  have hLim : Tendsto (fun n : ℕ ↦ |waveReflectionMu c₀| ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _)
      (abs_waveReflectionMu_lt_one hc₀)).mul_const B
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto hLim (Filter.Eventually.of_forall fun n ↦ hIter n t)))

theorem hasDerivAt_periodicWaveZeta {c₀ : ℝ} (hc₀ : 0 < c₀) (D : ℝ) {ξ ξ' : ℝ →ᵇ ℝ}
    (hDeriv : ∀ t, HasDerivAt ξ (ξ' t) t) (t : ℝ) :
    HasDerivAt (periodicWaveZeta c₀ D ξ) (periodicWaveZeta c₀ D ξ' t) t := by
  have hfn : (periodicWaveZeta c₀ D ξ : ℝ → ℝ) =
      fun s ↦ (1 + c₀)⁻¹ * ∑' n : ℕ, waveReflectionMu c₀ ^ n * ξ (s - 2 * (n : ℝ) * D) :=
    funext (periodicWaveZeta_apply hc₀ D ξ)
  rw [hfn, periodicWaveZeta_apply hc₀ D ξ' t]
  exact (hasDerivAt_tsum (y₀ := 0) (summable_wave_geom hc₀ ‖ξ'‖)
    (fun n s ↦ by
      simpa using ((hDeriv (s - 2 * (n : ℝ) * D)).comp s
        ((hasDerivAt_id s).sub_const (2 * (n : ℝ) * D))).const_mul (waveReflectionMu c₀ ^ n))
    (fun n s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (ξ'.norm_coe_le_norm _) (pow_nonneg (abs_nonneg _) _))
    (summable_wave_pt hc₀ D ξ 0) t).const_mul (1 + c₀)⁻¹

/-- Traveling-wave backstepping integral operator $L(t)$. -/
def waveOpL (c₀ D : ℝ) (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  D * c₀ * (∫ s in (t - 2 * D)..t, ζ s) +
    (∫ s in (t - D)..t, (s - t + D) * ζ s) -
    ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s

theorem waveOpL_def (c₀ D : ℝ) (ζ : ℝ → ℝ) :
    waveOpL c₀ D ζ = fun t ↦
      D * c₀ * (∫ s in (t - 2 * D)..t, ζ s) +
        (∫ s in (t - D)..t, (s - t + D) * ζ s) -
        ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s := by rfl

@[simp, grind =] theorem waveOpL_apply (c₀ D : ℝ) (ζ : ℝ → ℝ) (t : ℝ) :
    waveOpL c₀ D ζ t =
      D * c₀ * (∫ s in (t - 2 * D)..t, ζ s) +
        (∫ s in (t - D)..t, (s - t + D) * ζ s) -
        ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s := by rfl

private lemma hasDerivAt_integral_window {f : ℝ → ℝ} (hf : Continuous f) (a b t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in (r - a)..(r - b), f s) (f (t - b) - f (t - a)) t := by
  have hSplit : ∀ r, (∫ s in (r - a)..(r - b), f s) =
      (∫ s in (0 : ℝ)..(r - b), f s) - ∫ s in (0 : ℝ)..(r - a), f s := fun r ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (r - a))
      (hf.intervalIntegrable (μ := volume) (r - a) (r - b))]
  simp_rw [hSplit]
  have hd (c : ℝ) : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..(r - c), f s) (f (t - c)) t := by
    simpa [Function.comp_def] using (intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable (μ := volume) 0 (t - c))
      (hf.stronglyMeasurableAtFilter volume (𝓝 (t - c)))
      hf.continuousAt).scomp t ((hasDerivAt_id t).sub_const c)
  exact (hd b).sub (hd a)

/-- Exact time derivative of `waveOpL c₀ D ζ` for any continuous
$\zeta : \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_waveOpL (c₀ D : ℝ) {ζ : ℝ → ℝ} (hζ : Continuous ζ) (t : ℝ) :
    HasDerivAt (waveOpL c₀ D ζ)
      (D * ((1 + c₀) * ζ t + (1 - c₀) * ζ (t - 2 * D)) - ∫ s in (t - 2 * D)..t, ζ s) t := by
  have hζs : Continuous fun s ↦ s * ζ s := continuous_id.mul hζ
  have hEq : waveOpL c₀ D ζ = fun r ↦
      D * c₀ * (∫ s in (r - 2 * D)..(r - 0), ζ s) +
        ((∫ s in (r - D)..(r - 0), s * ζ s) + (D - r) * ∫ s in (r - D)..(r - 0), ζ s) -
        ((r - D) * (∫ s in (r - 2 * D)..(r - D), ζ s) -
          ∫ s in (r - 2 * D)..(r - D), s * ζ s) := funext fun r ↦ by
    rw [waveOpL_apply, sub_zero,
      show (fun s ↦ (s - r + D) * ζ s) = fun s ↦ s * ζ s + (D - r) * ζ s from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_add (hζs.intervalIntegrable (μ := volume) _ _)
        ((hζ.const_mul _).intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul,
      show (fun s ↦ (r - D - s) * ζ s) = fun s ↦ (r - D) * ζ s - s * ζ s from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_sub ((hζ.const_mul _).intervalIntegrable (μ := volume) _ _)
        (hζs.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul]
  rw [hEq]
  refine ((((hasDerivAt_integral_window hζ (2 * D) 0 t).const_mul (D * c₀)).add
    ((hasDerivAt_integral_window hζs D 0 t).add
      (((hasDerivAt_const t D).sub (hasDerivAt_id t)).mul
        (hasDerivAt_integral_window hζ D 0 t)))).sub
    ((((hasDerivAt_id t).sub_const D).mul (hasDerivAt_integral_window hζ (2 * D) D t)).sub
      (hasDerivAt_integral_window hζs (2 * D) D t))).congr_deriv ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hζ.intervalIntegrable (μ := volume) (t - 2 * D) (t - D))
    (hζ.intervalIntegrable (μ := volume) (t - D) t)
  simp only [id_eq, Pi.sub_apply, sub_zero, zero_sub, one_mul, neg_one_mul] at *
  rw [← hadj]; ring

/-- Pointwise bound $|L(t)| \le 2 D^2 (c_0 + 1) M$ when $|\zeta| \le M$ on $[t - 2D, t]$. -/
theorem abs_waveOpL_le {c₀ D M : ℝ} (hc₀ : 0 ≤ c₀) (hD : 0 ≤ D)
    {ζ : ℝ → ℝ} {t : ℝ} (hBdd : ∀ s ∈ Icc (t - 2 * D) t, |ζ s| ≤ M) :
    |waveOpL c₀ D ζ t| ≤ 2 * D ^ 2 * (c₀ + 1) * M := by
  rw [waveOpL_apply]
  have hi1 : |∫ s in (t - 2 * D)..t, ζ s| ≤ M * (2 * D) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - 2 * D) (b := t)
      (C := M) (f := ζ) fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        simpa only [Real.norm_eq_abs] using hBdd s ⟨hs.1.le, hs.2⟩
    rwa [Real.norm_eq_abs, show t - (t - 2 * D) = 2 * D by ring,
      abs_of_nonneg (by linarith : 0 ≤ 2 * D)] at h
  have hi2 : |∫ s in (t - D)..t, (s - t + D) * ζ s| ≤ D * M * D := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - D) (b := t)
      (C := D * M) (f := fun s ↦ (s - t + D) * ζ s) fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hs.1])]
        exact mul_le_mul (by linarith [hs.2]) (hBdd s ⟨by linarith [hs.1], hs.2⟩)
          (abs_nonneg _) hD
    rwa [Real.norm_eq_abs, show t - (t - D) = D by ring, abs_of_nonneg hD] at h
  have hi3 : |∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s| ≤ D * M * D := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - 2 * D) (b := t - D)
      (C := D * M) (f := fun s ↦ (t - D - s) * ζ s) fun s hs ↦ by
        rw [uIoc_of_le (by linarith)] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hs.2])]
        exact mul_le_mul (by linarith [hs.1]) (hBdd s ⟨hs.1.le, by linarith [hs.2]⟩)
          (abs_nonneg _) hD
    rwa [Real.norm_eq_abs, show t - D - (t - 2 * D) = D by ring, abs_of_nonneg hD] at h
  have hDc : |D * c₀ * ∫ s in (t - 2 * D)..t, ζ s| ≤ D * c₀ * (M * (2 * D)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hc₀]
    exact mul_le_mul_of_nonneg_left hi1 (mul_nonneg hD hc₀)
  have htri := (abs_sub (D * c₀ * (∫ s in (t - 2 * D)..t, ζ s) +
      ∫ s in (t - D)..t, (s - t + D) * ζ s)
    (∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  linarith [show D * c₀ * (M * (2 * D)) + D * M * D + D * M * D =
    2 * D ^ 2 * (c₀ + 1) * M by ring]

/-- Subtraction linearity of `waveOpL`. -/
theorem waveOpL_sub (c₀ D : ℝ) {ζ₁ ζ₂ : ℝ → ℝ} (h₁ : Continuous ζ₁) (h₂ : Continuous ζ₂)
    (t : ℝ) :
    waveOpL c₀ D ζ₁ t - waveOpL c₀ D ζ₂ t = waveOpL c₀ D (fun s ↦ ζ₁ s - ζ₂ s) t := by
  simp only [waveOpL_apply]
  have i1 : (∫ s in (t - 2 * D)..t, ζ₁ s - ζ₂ s) =
      (∫ s in (t - 2 * D)..t, ζ₁ s) - ∫ s in (t - 2 * D)..t, ζ₂ s :=
    intervalIntegral.integral_sub (h₁.intervalIntegrable (μ := volume) _ _)
      (h₂.intervalIntegrable (μ := volume) _ _)
  have i2 : (∫ s in (t - D)..t, (s - t + D) * (ζ₁ s - ζ₂ s)) =
      (∫ s in (t - D)..t, (s - t + D) * ζ₁ s) - ∫ s in (t - D)..t, (s - t + D) * ζ₂ s := by
    have hfn : (fun s ↦ (s - t + D) * (ζ₁ s - ζ₂ s)) =
        fun s ↦ (s - t + D) * ζ₁ s - (s - t + D) * ζ₂ s := funext fun _ ↦ by ring
    rw [hfn]; exact intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have i3 : (∫ s in (t - 2 * D)..(t - D), (t - D - s) * (ζ₁ s - ζ₂ s)) =
      (∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ₁ s) -
        ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ₂ s := by
    have hfn : (fun s ↦ (t - D - s) * (ζ₁ s - ζ₂ s)) =
        fun s ↦ (t - D - s) * ζ₁ s - (t - D - s) * ζ₂ s := funext fun _ ↦ by ring
    rw [hfn]; exact intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [i1, i2, i3]; ring

/-- Periodicity preservation of `waveOpL`. -/
theorem periodic_waveOpL (c₀ D : ℝ) {ζ : ℝ → ℝ} {T : ℝ} (hPer : Function.Periodic ζ T) :
    Function.Periodic (waveOpL c₀ D ζ) T := fun t ↦ by
  simp only [waveOpL_apply]
  have h1 : (∫ s in (t + T - 2 * D)..(t + T), ζ s) = ∫ s in (t - 2 * D)..t, ζ s := by
    rw [← show t - 2 * D + T = t + T - 2 * D by ring,
      ← intervalIntegral.integral_comp_add_right ζ T]
    exact intervalIntegral.integral_congr fun s _ ↦ hPer s
  have h2 : (∫ s in (t + T - D)..(t + T), (s - (t + T) + D) * ζ s) =
      ∫ s in (t - D)..t, (s - t + D) * ζ s := by
    rw [← show t - D + T = t + T - D by ring,
      ← intervalIntegral.integral_comp_add_right (fun s ↦ (s - (t + T) + D) * ζ s) T]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [hPer s]; ring
  have h3 : (∫ s in (t + T - 2 * D)..(t + T - D), (t + T - D - s) * ζ s) =
      ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s := by
    rw [← show t - 2 * D + T = t + T - 2 * D by ring,
      ← show t - D + T = t + T - D by ring,
      ← intervalIntegral.integral_comp_add_right (fun s ↦ (t - D + T - s) * ζ s) T]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp only [hPer s]; ring
  rw [h1, h2, h3]

/-- Exact backstepping integral identity for d'Alembert waves
$u(x, t) = \zeta(t + x - D) + \zeta(t - x - D)$. -/
theorem waveOpL_eq_backstepping_of_dalembert {c₀ D : ℝ} {ζ : ℝ → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (t : ℝ) :
    let u := fun x s ↦ ζ (s + x - D) + ζ (s - x - D)
    (∫ y in (0 : ℝ)..D, u y t) = (∫ s in (t - 2 * D)..t, ζ s) ∧
      (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) = ζ t - ζ (t - 2 * D) ∧
      -deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) =
        waveOpL c₀ D ζ t := by
  intro u
  have hζCont : Continuous ζ := hζ.continuous
  have hζDeriv : ∀ r, HasDerivAt ζ (deriv ζ r) r := fun r ↦
    (hζ.differentiable (by decide) r).hasDerivAt
  have huDt : ∀ y, deriv (fun s ↦ u y s) t = deriv ζ (t + y - D) + deriv ζ (t - y - D) :=
    fun y ↦ (((hζDeriv (t + y - D)).scomp t (((hasDerivAt_id t).add_const y).sub_const D)
        |>.congr_deriv (one_smul ℝ _)).add
      ((hζDeriv (t - y - D)).scomp t (((hasDerivAt_id t).sub_const y).sub_const D)
        |>.congr_deriv (one_smul ℝ _))).deriv
  have hDiffZ : ∀ y, HasDerivAt (fun z ↦ ζ (t + z - D) - ζ (t - z - D))
      (deriv (fun s ↦ u y s) t) y := fun y ↦ by
    rw [huDt y]
    have d1 : HasDerivAt (fun z ↦ ζ (t + z - D)) (deriv ζ (t + y - D)) y := by
      simpa [Function.comp_def] using (hζDeriv (t + y - D)).scomp y
        (((hasDerivAt_const y t).add (hasDerivAt_id y)).sub_const D)
    have d2 : HasDerivAt (fun z ↦ ζ (t - z - D)) (-deriv ζ (t - y - D)) y := by
      simpa [Function.comp_def] using (hζDeriv (t - y - D)).scomp y
        (((hasDerivAt_const y t).sub (hasDerivAt_id y)).sub_const D)
    exact (d1.sub d2).congr_deriv (by ring)
  have hContDt : Continuous fun y ↦ deriv (fun s ↦ u y s) t := by
    have _ := hζ.continuous_deriv le_rfl; rw [funext huDt]; fun_prop
  have hIntU : (∫ y in (0 : ℝ)..D, u y t) = ∫ s in (t - 2 * D)..t, ζ s := by
    dsimp only [u]
    have hi1 : IntervalIntegrable (fun y ↦ ζ (t + y - D)) volume 0 D :=
      (hζCont.comp (by fun_prop : Continuous fun y ↦ t + y - D)).intervalIntegrable 0 D
    have hi2 : IntervalIntegrable (fun y ↦ ζ (t - y - D)) volume 0 D :=
      (hζCont.comp (by fun_prop : Continuous fun y ↦ t - y - D)).intervalIntegrable 0 D
    rw [intervalIntegral.integral_add hi1 hi2]
    have c1 : (∫ y in (0 : ℝ)..D, ζ (t + y - D)) = ∫ s in (t - D)..t, ζ s := by
      have hc := intervalIntegral.integral_comp_add_right ζ (t - D) (a := 0) (b := D)
      rw [zero_add, show D + (t - D) = t by ring] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp only [show t + y - D = y + (t - D) by ring]
    have c2 : (∫ y in (0 : ℝ)..D, ζ (t - y - D)) = ∫ s in (t - 2 * D)..(t - D), ζ s := by
      have hc := intervalIntegral.integral_comp_sub_left ζ (t - D) (a := 0) (b := D)
      rw [sub_zero, show t - D - D = t - 2 * D by ring] at hc; rw [← hc]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        simp only [show t - y - D = t - D - y by ring]
    rw [c1, c2, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hζCont.intervalIntegrable (μ := volume) _ _) (hζCont.intervalIntegrable (μ := volume) _ _)
  have hIntDt : (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) = ζ t - ζ (t - 2 * D) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hDiffZ y)
      (hContDt.intervalIntegrable (μ := volume) 0 D)]; ring_nf
  refine ⟨hIntU, hIntDt, ?_⟩
  have hAnt : ∀ y, HasDerivAt (fun z ↦ backsteppingG D z * (ζ (t + z - D) - ζ (t - z - D)))
      ((-y) * (ζ (t + y - D) - ζ (t - y - D)) +
        backsteppingG D y * deriv (fun s ↦ u y s) t) y := fun y ↦
    ((hasDerivAt_backsteppingG D y).mul (hDiffZ y)).congr_deriv (by ring)
  have hiA : IntervalIntegrable (fun y ↦ (-y) * (ζ (t + y - D) - ζ (t - y - D))) volume 0 D :=
    (by fun_prop : Continuous _).intervalIntegrable 0 D
  have hiB : IntervalIntegrable (fun y ↦ backsteppingG D y * deriv (fun s ↦ u y s) t) volume 0 D :=
    ((by rw [backsteppingG_def]; fun_prop : Continuous (backsteppingG D)).mul
      hContDt).intervalIntegrable 0 D
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hAnt y) (hiA.add hiB)
  rw [intervalIntegral.integral_add hiA hiB, backsteppingG_self, zero_mul,
    show ζ (t + 0 - D) - ζ (t - 0 - D) = 0 by ring_nf, mul_zero, sub_self] at hftc
  have hc1 : (∫ y in (0 : ℝ)..D, y * ζ (t + y - D)) = ∫ s in (t - D)..t, (s - t + D) * ζ s := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun s ↦ (s - t + D) * ζ s) (t - D) (a := 0) (b := D)
    rw [zero_add, show D + (t - D) = t by ring] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      simp only [show y + (t - D) - t + D = y by ring, show t + y - D = y + (t - D) by ring]
  have hc2 : (∫ y in (0 : ℝ)..D, y * ζ (t - y - D)) =
      ∫ s in (t - 2 * D)..(t - D), (t - D - s) * ζ s := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun s ↦ (t - D - s) * ζ s) (t - D) (a := 0) (b := D)
    rw [sub_zero, show t - D - D = t - 2 * D by ring] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun y _ ↦ by
      simp only [show t - D - (t - D - y) = y by ring, show t - y - D = t - D - y by ring]
  have hsplit : (∫ y in (0 : ℝ)..D, (-y) * (ζ (t + y - D) - ζ (t - y - D))) =
      (∫ y in (0 : ℝ)..D, y * ζ (t - y - D)) - ∫ y in (0 : ℝ)..D, y * ζ (t + y - D) := by
    rw [show (fun y ↦ (-y) * (ζ (t + y - D) - ζ (t - y - D))) =
          fun y ↦ y * ζ (t - y - D) - y * ζ (t + y - D) from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 D)
        ((by fun_prop : Continuous _).intervalIntegrable 0 D)]
  rw [hsplit, hc1, hc2] at hftc
  rw [deriv_backsteppingG_self, hIntU, waveOpL_apply]; linarith

/-! ### Section 3: Hurwitz Characteristic Roots and Oscillatory Harmonic Bounds -/

/-- Smaller positive characteristic root $r_1 = \frac{c - \sqrt{c^2 - 4c\lambda}}{2}$. -/
def filterRoot1 (D c K H : ℝ) : ℝ :=
  (c - Real.sqrt (c ^ 2 - 4 * c * (-D * (K * H)))) / 2

/-- Larger positive characteristic root $r_2 = \frac{c + \sqrt{c^2 - 4c\lambda}}{2}$. -/
def filterRoot2 (D c K H : ℝ) : ℝ :=
  (c + Real.sqrt (c ^ 2 - 4 * c * (-D * (K * H)))) / 2

@[simp, grind =] theorem filterRoot1_apply (D c K H : ℝ) :
    filterRoot1 D c K H = (c - Real.sqrt (c ^ 2 - 4 * c * (-D * (K * H)))) / 2 := by rfl

@[simp, grind =] theorem filterRoot2_apply (D c K H : ℝ) :
    filterRoot2 D c K H = (c + Real.sqrt (c ^ 2 - 4 * c * (-D * (K * H)))) / 2 := by rfl

/-- Overdamped Hurwitz root properties for $c > 4(-D K H)$. -/
theorem filterRoots_spec {D c K H : ℝ} (hD : 0 < D) (hK : 0 < K) (hH : H < 0)
    (hc : 4 * (-D * (K * H)) < c) :
    0 < filterRoot1 D c K H ∧
      filterRoot1 D c K H < filterRoot2 D c K H ∧
      filterRoot1 D c K H + filterRoot2 D c K H = c ∧
      filterRoot1 D c K H * filterRoot2 D c K H = c * (-D * (K * H)) := by
  set lam : ℝ := -D * (K * H)
  have hLam : 0 < lam := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hD) (mul_neg_of_pos_of_neg hK hH)
  have hcPos : 0 < c := by linarith
  have hDisc : 0 < c ^ 2 - 4 * c * lam := by nlinarith
  have hSqrtPos : 0 < Real.sqrt (c ^ 2 - 4 * c * lam) := Real.sqrt_pos.mpr hDisc
  have hSqrtLt : Real.sqrt (c ^ 2 - 4 * c * lam) < c :=
    (Real.sqrt_lt_sqrt hDisc.le (by nlinarith : c ^ 2 - 4 * c * lam < c ^ 2)).trans_eq
      (Real.sqrt_sq hcPos.le)
  rw [filterRoot1_apply, filterRoot2_apply]
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  calc
    (c - Real.sqrt (c ^ 2 - 4 * c * lam)) / 2 * ((c + Real.sqrt (c ^ 2 - 4 * c * lam)) / 2)
        = (c ^ 2 - Real.sqrt (c ^ 2 - 4 * c * lam) ^ 2) / 4 := by ring
    _ = (c ^ 2 - (c ^ 2 - 4 * c * lam)) / 4 := by rw [Real.sq_sqrt hDisc.le]
    _ = c * lam := by ring

/-- Pure oscillatory harmonics $e_j(t)$ ($j \in \{0, 1, 2, 3\}$). -/
def oscHarmonic (ω : ℝ) (j : Fin 4) (t : ℝ) : ℝ :=
  match j with
  | 0 => Real.sin (ω * t)
  | 1 => Real.cos (2 * ω * t)
  | 2 => Real.sin (3 * ω * t)
  | 3 => Real.cos (4 * ω * t)

/-- Zero-mean $\Pi$-periodic antiderivatives $E_j(t)$ satisfying $E_j'(t) = e_j(t)$. -/
def oscAntideriv (ω : ℝ) (j : Fin 4) (t : ℝ) : ℝ :=
  match j with
  | 0 => -(1 / ω) * Real.cos (ω * t)
  | 1 => (1 / (2 * ω)) * Real.sin (2 * ω * t)
  | 2 => -(1 / (3 * ω)) * Real.cos (3 * ω * t)
  | 3 => (1 / (4 * ω)) * Real.sin (4 * ω * t)

/-- State-dependent harmonic amplitudes $A_j(\vartheta, L)$. -/
def oscCoeff (a K yStar H : ℝ) (j : Fin 4) (ϑ L : ℝ) : ℝ :=
  match j with
  | 0 => K * ((2 * yStar + H * ϑ ^ 2) / a + (3 / 4) * H * a + (4 * H * ϑ / a) * L)
  | 1 => K * (-H * ϑ - ((8 * yStar + 4 * H * ϑ ^ 2) / a ^ 2 + 2 * H) * L)
  | 2 => K * (-(H * a / 4) - (4 * H * ϑ / a) * L)
  | 3 => K * (H * L)

/-- Formal directional derivative $\tilde{A}_j(\vartheta, L, \dot{\vartheta}, \dot{L})$. -/
def oscCoeffDeriv (a K yStar H : ℝ) (j : Fin 4) (ϑ L dϑ dL : ℝ) : ℝ :=
  match j with
  | 0 => K * ((2 * H * ϑ / a) * dϑ + (4 * H / a) * (dϑ * L + ϑ * dL))
  | 1 => K * (-H * dϑ - (8 * H * ϑ * dϑ / a ^ 2) * L -
      ((8 * yStar + 4 * H * ϑ ^ 2) / a ^ 2 + 2 * H) * dL)
  | 2 => K * (-(4 * H / a) * (dϑ * L + ϑ * dL))
  | 3 => K * (H * dL)

theorem hasDerivAt_oscAntideriv {ω : ℝ} (hω : ω ≠ 0) (j : Fin 4) (t : ℝ) :
    HasDerivAt (oscAntideriv ω j) (oscHarmonic ω j t) t := by
  fin_cases j <;> dsimp only [oscAntideriv, oscHarmonic]
  · exact (((Real.hasDerivAt_cos (ω * t)).comp t
      (hasDerivAt_const_mul ω)).const_mul (-(1 / ω))).congr_deriv (by field_simp [hω])
  · exact (((Real.hasDerivAt_sin (2 * ω * t)).comp t
      (hasDerivAt_const_mul (2 * ω))).const_mul (1 / (2 * ω))).congr_deriv (by field_simp [hω])
  · exact (((Real.hasDerivAt_cos (3 * ω * t)).comp t
      (hasDerivAt_const_mul (3 * ω))).const_mul (-(1 / (3 * ω)))).congr_deriv (by field_simp [hω])
  · exact (((Real.hasDerivAt_sin (4 * ω * t)).comp t
      (hasDerivAt_const_mul (4 * ω))).const_mul (1 / (4 * ω))).congr_deriv (by field_simp [hω])

private lemma sin_cos_mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) (k : ℕ) (t : ℝ) :
    Real.sin ((k : ℝ) * ω * (t + ODE.ditherPeriod ω)) = Real.sin ((k : ℝ) * ω * t) ∧
      Real.cos ((k : ℝ) * ω * (t + ODE.ditherPeriod ω)) = Real.cos ((k : ℝ) * ω * t) := by
  have h1 : (k : ℝ) * ω * (t + ODE.ditherPeriod ω) = (k : ℝ) * ω * t + k * (2 * Real.pi) := by
    calc
      (k : ℝ) * ω * (t + ODE.ditherPeriod ω)
          = (k : ℝ) * ω * t + (k : ℝ) * (ω * ODE.ditherPeriod ω) := by ring
      _ = (k : ℝ) * ω * t + k * (2 * Real.pi) := by rw [ODE.mul_ditherPeriod hω]
  rw [h1]
  exact ⟨Real.sin_add_nat_mul_two_pi _ k, Real.cos_add_nat_mul_two_pi _ k⟩

theorem periodic_oscAntideriv {ω : ℝ} (hω : ω ≠ 0) (j : Fin 4) :
    Function.Periodic (oscAntideriv ω j) (ODE.ditherPeriod ω) := fun t ↦ by
  fin_cases j <;> dsimp only [oscAntideriv]
  · simpa using congrArg (-(1 / ω) * ·) (sin_cos_mul_ditherPeriod hω 1 t).2
  · simpa using congrArg ((1 / (2 * ω)) * ·) (sin_cos_mul_ditherPeriod hω 2 t).1
  · simpa using congrArg (-(1 / (3 * ω)) * ·) (sin_cos_mul_ditherPeriod hω 3 t).2
  · simpa using congrArg ((1 / (4 * ω)) * ·) (sin_cos_mul_ditherPeriod hω 4 t).1

theorem periodic_oscHarmonic {ω : ℝ} (hω : ω ≠ 0) (j : Fin 4) :
    Function.Periodic (oscHarmonic ω j) (ODE.ditherPeriod ω) := fun t ↦ by
  fin_cases j <;> dsimp only [oscHarmonic]
  · simpa using (sin_cos_mul_ditherPeriod hω 1 t).1
  · simpa using (sin_cos_mul_ditherPeriod hω 2 t).2
  · simpa using (sin_cos_mul_ditherPeriod hω 3 t).1
  · simpa using (sin_cos_mul_ditherPeriod hω 4 t).2

theorem abs_oscAntideriv_le {ω : ℝ} (hω : 0 < ω) (j : Fin 4) (t : ℝ) :
    |oscAntideriv ω j t| ≤ 1 / ω := by
  fin_cases j <;> dsimp only [oscAntideriv]
  · rw [abs_mul, abs_neg, abs_one_div, abs_of_pos hω]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_one_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hω]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (one_div_le_one_div_of_le hω (by linarith))
  · rw [abs_mul, abs_neg, abs_one_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hω]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (one_div_le_one_div_of_le hω (by linarith))
  · rw [abs_mul, abs_one_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hω]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (one_div_le_one_div_of_le hω (by linarith))

theorem abs_oscHarmonic_le_one (ω : ℝ) (j : Fin 4) (t : ℝ) :
    |oscHarmonic ω j t| ≤ 1 := by
  fin_cases j <;> dsimp only [oscHarmonic]
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- Exact decomposition of the demodulated filter input into $K H (\vartheta + L)$ plus four pure
harmonics. -/
theorem demodulated_eq_kh_add_osc {a : ℝ} (ha : a ≠ 0) (K yStar H ω ϑ L t : ℝ) :
    K * (ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H ϑ a ω t) +
      K * (ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H ϑ a ω t) * L =
      K * H * (ϑ + L) + ∑ j : Fin 4, oscCoeff a K yStar H j ϑ L * oscHarmonic ω j t := by
  rw [ODE.gradientDemodulator_mul_ditheredQuadraticOutput ha,
    ODE.hessianDemodulator_mul_ditheredQuadraticOutput ha, Fin.sum_univ_four]
  dsimp only [oscCoeff, oscHarmonic]; ring

/-- Chain-rule derivative of `oscCoeff a K yStar H j (ϑ s) (L s)`. -/
theorem hasDerivAt_oscCoeff (a K yStar H : ℝ) (j : Fin 4) {ϑ L : ℝ → ℝ} {dϑ dL s : ℝ}
    (hϑ : HasDerivAt ϑ dϑ s) (hL : HasDerivAt L dL s) :
    HasDerivAt (fun r ↦ oscCoeff a K yStar H j (ϑ r) (L r))
      (oscCoeffDeriv a K yStar H j (ϑ s) (L s) dϑ dL) s := by
  have hmul : HasDerivAt (fun r ↦ ϑ r * ϑ r) (dϑ * ϑ s + ϑ s * dϑ) s := hϑ.mul hϑ
  have hϑ2 : HasDerivAt (fun r ↦ ϑ r ^ 2) (2 * ϑ s * dϑ) s := by
    simpa only [sq] using hmul.congr_deriv (show dϑ * ϑ s + ϑ s * dϑ = 2 * ϑ s * dϑ by ring)
  fin_cases j <;> dsimp only [oscCoeff, oscCoeffDeriv]
  · have h1 := ((hasDerivAt_const s (2 * yStar)).add (hϑ2.const_mul H)).div_const a
    have h2 := ((hϑ.const_mul (4 * H)).div_const a).mul hL
    exact ((h1.add_const ((3 / 4) * H * a)).add h2).const_mul K |>.congr_deriv (by ring)
  · have h1 := hϑ.const_mul (-H)
    have h2 := (((hasDerivAt_const s (8 * yStar)).add (hϑ2.const_mul (4 * H))).div_const
      (a ^ 2) |>.add_const (2 * H)).mul hL
    exact (h1.sub h2).const_mul K |>.congr_deriv (by simp only [Pi.add_apply]; ring)
  · have h1 := ((hϑ.const_mul (4 * H)).div_const a).mul hL
    exact ((hasDerivAt_const s (-(H * a / 4))).sub h1).const_mul K |>.congr_deriv (by ring)
  · exact ((hL.const_mul H).const_mul K).congr_deriv (by ring)

/-- Explicit polynomial amplitude bound for `oscCoeff` on $|\vartheta|, |L| \le B$. -/
def oscAmpBound (a K yStar H B : ℝ) : ℝ :=
  |K| * (2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 4 * |H| * B +
    9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2)

/-- Explicit polynomial amplitude bound for `oscCoeffDeriv` on $|\vartheta|, |L|, |\dot{\vartheta}|,
|\dot{L}| \le B$. -/
def oscDerivAmpBound (a K yStar H B : ℝ) : ℝ :=
  |K| * (8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 18 * |H| * B ^ 2 / |a| +
    12 * |H| * B ^ 3 / a ^ 2)

/-- Explicit Lipschitz constant for `oscCoeff` on $|\vartheta_i|, |L_i| \le B$. -/
def oscLipBound (a K yStar H B : ℝ) : ℝ :=
  |K| * (8 * |yStar| / a ^ 2 + 4 * |H| + 18 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2)

/-- Explicit Lipschitz constant for `oscCoeffDeriv` on $|\vartheta_i|, |L_i|, |\dot{\vartheta}_i|,
|\dot{L}_i| \le B$. -/
def oscDerivLipBound (a K yStar H B : ℝ) : ℝ :=
  |K| * (8 * |yStar| / a ^ 2 + 4 * |H| + 36 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2)

private lemma abs_mul2_sub_le {x₁ x₂ y₁ y₂ B δ : ℝ}
    (hx₁ : |x₁| ≤ B) (hy₂ : |y₂| ≤ B) (hdx : |x₁ - x₂| ≤ δ) (hdy : |y₁ - y₂| ≤ δ) :
    |x₁ * y₁ - x₂ * y₂| ≤ 2 * B * δ := by
  have hB : 0 ≤ B := (abs_nonneg x₁).trans hx₁
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hdx
  calc
    |x₁ * y₁ - x₂ * y₂| = |x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂| := by ring_nf
    _ ≤ |x₁| * |y₁ - y₂| + |x₁ - x₂| * |y₂| := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ B * δ + δ * B := add_le_add (mul_le_mul hx₁ hdy (abs_nonneg _) hB)
      (mul_le_mul hdx hy₂ (abs_nonneg _) hδ)
    _ = 2 * B * δ := by ring

private lemma abs_add3_le (x₁ x₂ x₃ : ℝ) : |x₁ + x₂ + x₃| ≤ |x₁| + |x₂| + |x₃| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private lemma abs_add4_le (x₁ x₂ x₃ x₄ : ℝ) : |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le _ _ _) le_rfl)

private lemma abs_add5_le (x₁ x₂ x₃ x₄ x₅ : ℝ) :
    |x₁ + x₂ + x₃ + x₄ + x₅| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| :=
  (abs_add_le _ _).trans (add_le_add (abs_add4_le _ _ _ _) le_rfl)

private lemma abs_mul3_sub_le {x₁ x₂ y₁ y₂ z₁ z₂ B δ : ℝ}
    (hx₁ : |x₁| ≤ B) (hy₁ : |y₁| ≤ B) (hy₂ : |y₂| ≤ B) (hz₂ : |z₂| ≤ B)
    (hdx : |x₁ - x₂| ≤ δ) (hdy : |y₁ - y₂| ≤ δ) (hdz : |z₁ - z₂| ≤ δ) :
    |x₁ * y₁ * z₁ - x₂ * y₂ * z₂| ≤ 3 * B ^ 2 * δ := by
  have hB : 0 ≤ B := (abs_nonneg x₁).trans hx₁
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hdx
  have hxy : |x₁ * y₁ - x₂ * y₂| ≤ 2 * B * δ := abs_mul2_sub_le hx₁ hy₂ hdx hdy
  have hxyB : |x₁ * y₁| ≤ B ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hx₁ hy₁ (abs_nonneg _) hB
  calc
    |x₁ * y₁ * z₁ - x₂ * y₂ * z₂| = |(x₁ * y₁) * (z₁ - z₂) + (x₁ * y₁ - x₂ * y₂) * z₂| := by ring_nf
    _ ≤ |x₁ * y₁| * |z₁ - z₂| + |x₁ * y₁ - x₂ * y₂| * |z₂| := by
      refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul (x₁ * y₁), abs_mul (x₁ * y₁ - x₂ * y₂)]
    _ ≤ B ^ 2 * δ + (2 * B * δ) * B := add_le_add
      (mul_le_mul hxyB hdz (abs_nonneg _) (sq_nonneg B))
      (mul_le_mul hxy hz₂ (abs_nonneg _) (by positivity))
    _ = 3 * B ^ 2 * δ := by ring

/-- Pointwise magnitude and Lipschitz bounds for `oscCoeff` and `oscCoeffDeriv`. -/
theorem oscCoeff_bounds (a K yStar H : ℝ) (j : Fin 4) {B δ : ℝ}
    {ϑ₁ L₁ dϑ₁ dL₁ ϑ₂ L₂ dϑ₂ dL₂ : ℝ}
    (hϑ₁ : |ϑ₁| ≤ B) (hL₁ : |L₁| ≤ B) (hdϑ₁ : |dϑ₁| ≤ B) (hdL₁ : |dL₁| ≤ B)
    (hϑ₂ : |ϑ₂| ≤ B) (hL₂ : |L₂| ≤ B) (hdϑ₂ : |dϑ₂| ≤ B) (hdL₂ : |dL₂| ≤ B)
    (hΔϑ : |ϑ₁ - ϑ₂| ≤ δ) (hΔL : |L₁ - L₂| ≤ δ)
    (hΔdϑ : |dϑ₁ - dϑ₂| ≤ δ) (hΔdL : |dL₁ - dL₂| ≤ δ) :
    |oscCoeff a K yStar H j ϑ₁ L₁| ≤ oscAmpBound a K yStar H B ∧
      |oscCoeffDeriv a K yStar H j ϑ₁ L₁ dϑ₁ dL₁| ≤ oscDerivAmpBound a K yStar H B ∧
      |oscCoeff a K yStar H j ϑ₁ L₁ - oscCoeff a K yStar H j ϑ₂ L₂| ≤
        oscLipBound a K yStar H B * δ ∧
      |oscCoeffDeriv a K yStar H j ϑ₁ L₁ dϑ₁ dL₁ - oscCoeffDeriv a K yStar H j ϑ₂ L₂ dϑ₂ dL₂| ≤
        oscDerivLipBound a K yStar H B * δ := by
  have hB : 0 ≤ B := (abs_nonneg ϑ₁).trans hϑ₁
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hΔϑ
  have hϑ₁2 : |ϑ₁| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hϑ₁ 2
  have hϑL₁ : |ϑ₁| * |L₁| ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hϑ₁ hL₁ (abs_nonneg _) hB
  have hϑ₁2L : |ϑ₁| ^ 2 * |L₁| ≤ B ^ 3 := by
    rw [show B ^ 3 = B ^ 2 * B by ring]; exact mul_le_mul hϑ₁2 hL₁ (abs_nonneg _) (sq_nonneg B)
  have hSqSub := abs_mul2_sub_le hϑ₁ hϑ₂ hΔϑ hΔϑ
  have hProdSub := abs_mul2_sub_le hϑ₁ hL₂ hΔϑ hΔL
  have hSqLSub := abs_mul3_sub_le hϑ₁ hϑ₁ hϑ₂ hL₂ hΔϑ hΔϑ hΔL
  have hd1Sub := abs_mul2_sub_le hϑ₁ hdϑ₂ hΔϑ hΔdϑ
  have hd2Sub := abs_mul2_sub_le hdϑ₁ hL₂ hΔdϑ hΔL
  have hd3Sub := abs_mul2_sub_le hϑ₁ hdL₂ hΔϑ hΔdL
  have ht1Sub := abs_mul3_sub_le hϑ₁ hdϑ₁ hdϑ₂ hL₂ hΔϑ hΔdϑ hΔL
  have ht2Sub := abs_mul3_sub_le hϑ₁ hϑ₁ hϑ₂ hdL₂ hΔϑ hΔϑ hΔdL
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [oscAmpBound]
    fin_cases j <;> dsimp only [oscCoeff] <;> rw [abs_mul] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    · have h1 : |(2 * yStar + H * ϑ₁ ^ 2) / a + (3 / 4) * H * a + (4 * H * ϑ₁ / a) * L₁| ≤
          2 * |yStar| / |a| + |H| * |ϑ₁| ^ 2 / |a| + (3 / 4) * |H| * |a| +
            4 * |H| * (|ϑ₁| * |L₁|) / |a| := by
        rw [show (2 * yStar + H * ϑ₁ ^ 2) / a + (3 / 4) * H * a + (4 * H * ϑ₁ / a) * L₁ =
            2 * yStar / a + H * ϑ₁ ^ 2 / a + (3 / 4) * H * a + 4 * H * (ϑ₁ * L₁) / a by ring]
        refine (abs_add4_le _ _ _ _).trans_eq ?_
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have p1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ₁2 (abs_nonneg H))
        (abs_nonneg a)
      have p2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hϑL₁
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      refine (h1.trans (add_le_add (add_le_add (add_le_add le_rfl p1) le_rfl) p2)).trans
        (sub_nonneg.mp ?_)
      rw [show (2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 4 * |H| * B +
          9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2) -
          (2 * |yStar| / |a| + |H| * B ^ 2 / |a| + (3 / 4) * |H| * |a| + 4 * |H| * B ^ 2 / |a|) =
          8 * |yStar| * B / a ^ 2 + (1 / 4) * |H| * |a| + 4 * |H| * B + 4 * |H| * B ^ 2 / |a| +
            4 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
    · have h1 : |-H * ϑ₁ - ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * L₁| ≤
          |H| * |ϑ₁| + 8 * |yStar| * |L₁| / a ^ 2 + 4 * |H| * (|ϑ₁| ^ 2 * |L₁|) / a ^ 2 +
            2 * |H| * |L₁| := by
        rw [show -H * ϑ₁ - ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * L₁ =
            -(H * ϑ₁) + (-(8 * yStar * L₁ / a ^ 2)) + (-(4 * H * (ϑ₁ ^ 2 * L₁) / a ^ 2)) +
              (-(2 * H * L₁)) by ring]
        refine (abs_add4_le _ _ _ _).trans_eq ?_
        simp only [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2), sq_abs]
      have p0 := mul_le_mul_of_nonneg_left hϑ₁ (abs_nonneg H)
      have p1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL₁
        (by positivity : (0 : ℝ) ≤ 8 * |yStar|)) (sq_nonneg a)
      have p2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ₁2L
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (sq_nonneg a)
      have p3 := mul_le_mul_of_nonneg_left hL₁ (by positivity : (0 : ℝ) ≤ 2 * |H|)
      refine (h1.trans (add_le_add (add_le_add (add_le_add p0 p1) p2) p3)).trans (sub_nonneg.mp ?_)
      rw [show (2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 4 * |H| * B +
          9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2) -
          (|H| * B + 8 * |yStar| * B / a ^ 2 + 4 * |H| * B ^ 3 / a ^ 2 + 2 * |H| * B) =
          2 * |yStar| / |a| + |H| * |a| + |H| * B + 9 * |H| * B ^ 2 / |a| by ring]; positivity
    · have h1 : |-(H * a / 4) - (4 * H * ϑ₁ / a) * L₁| ≤
          (1 / 4) * |H| * |a| + 4 * |H| * (|ϑ₁| * |L₁|) / |a| := by
        rw [show -(H * a / 4) - (4 * H * ϑ₁ / a) * L₁ =
            -((1 / 4) * H * a) + (-(4 * H * (ϑ₁ * L₁) / a)) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        simp only [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have p1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hϑL₁
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      refine (h1.trans (add_le_add le_rfl p1)).trans (sub_nonneg.mp ?_)
      rw [show (2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 4 * |H| * B +
          9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2) -
          ((1 / 4) * |H| * |a| + 4 * |H| * B ^ 2 / |a|) =
          2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + (3 / 4) * |H| * |a| + 4 * |H| * B +
            5 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hL₁ (abs_nonneg H)).trans (sub_nonneg.mp ?_)
      rw [show (2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 4 * |H| * B +
          9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2) - |H| * B =
          2 * |yStar| / |a| + 8 * |yStar| * B / a ^ 2 + |H| * |a| + 3 * |H| * B +
            9 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
  · dsimp only [oscDerivAmpBound]
    have hp1 : |ϑ₁| * |dϑ₁| ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hϑ₁ hdϑ₁ (abs_nonneg _) hB
    have hp2 : |dϑ₁| * |L₁| ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hdϑ₁ hL₁ (abs_nonneg _) hB
    have hp3 : |ϑ₁| * |dL₁| ≤ B ^ 2 := by rw [sq]; exact mul_le_mul hϑ₁ hdL₁ (abs_nonneg _) hB
    have hp4 : |ϑ₁| * |dϑ₁| * |L₁| ≤ B ^ 3 := by
      rw [show B ^ 3 = B ^ 2 * B by ring]; exact mul_le_mul hp1 hL₁ (abs_nonneg _) (sq_nonneg B)
    have hp5 : |ϑ₁| ^ 2 * |dL₁| ≤ B ^ 3 := by
      rw [show B ^ 3 = B ^ 2 * B by ring]; exact mul_le_mul hϑ₁2 hdL₁ (abs_nonneg _) (sq_nonneg B)
    fin_cases j <;> dsimp only [oscCoeffDeriv] <;> rw [abs_mul] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    · have h1 : |(2 * H * ϑ₁ / a) * dϑ₁ + (4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁)| ≤
          2 * |H| * (|ϑ₁| * |dϑ₁|) / |a| + 4 * |H| * (|dϑ₁| * |L₁|) / |a| +
            4 * |H| * (|ϑ₁| * |dL₁|) / |a| := by
        rw [show (2 * H * ϑ₁ / a) * dϑ₁ + (4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁) =
            2 * H * (ϑ₁ * dϑ₁) / a + 4 * H * (dϑ₁ * L₁) / a + 4 * H * (ϑ₁ * dL₁) / a by ring]
        refine (abs_add3_le _ _ _).trans_eq ?_
        simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have q1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1
        (by positivity : (0 : ℝ) ≤ 2 * |H|)) (abs_nonneg a)
      have q2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      have q3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp3
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      refine (h1.trans (add_le_add (add_le_add q1 q2) q3)).trans (sub_nonneg.mp ?_)
      rw [show (8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 18 * |H| * B ^ 2 / |a| +
          12 * |H| * B ^ 3 / a ^ 2) -
          (2 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 2 / |a|) =
          8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 8 * |H| * B ^ 2 / |a| +
            12 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
    · have h1 : |-H * dϑ₁ - (8 * H * ϑ₁ * dϑ₁ / a ^ 2) * L₁ -
          ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * dL₁| ≤
          |H| * |dϑ₁| + 8 * |H| * (|ϑ₁| * |dϑ₁| * |L₁|) / a ^ 2 +
            8 * |yStar| * |dL₁| / a ^ 2 + 4 * |H| * (|ϑ₁| ^ 2 * |dL₁|) / a ^ 2 +
            2 * |H| * |dL₁| := by
        rw [show -H * dϑ₁ - (8 * H * ϑ₁ * dϑ₁ / a ^ 2) * L₁ -
            ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * dL₁ =
            -(H * dϑ₁) + (-(8 * H * (ϑ₁ * dϑ₁ * L₁) / a ^ 2)) + (-(8 * yStar * dL₁ / a ^ 2)) +
              (-(4 * H * (ϑ₁ ^ 2 * dL₁) / a ^ 2)) + (-(2 * H * dL₁)) by ring]
        refine (abs_add5_le _ _ _ _ _).trans_eq ?_
        simp only [abs_neg, abs_div, abs_mul, abs_pow, sq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have q0 := mul_le_mul_of_nonneg_left hdϑ₁ (abs_nonneg H)
      have q1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp4
        (by positivity : (0 : ℝ) ≤ 8 * |H|)) (sq_nonneg a)
      have q2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdL₁
        (by positivity : (0 : ℝ) ≤ 8 * |yStar|)) (sq_nonneg a)
      have q3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp5
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (sq_nonneg a)
      have q4 := mul_le_mul_of_nonneg_left hdL₁ (by positivity : (0 : ℝ) ≤ 2 * |H|)
      refine (h1.trans (add_le_add (add_le_add (add_le_add (add_le_add q0 q1) q2) q3) q4)).trans
        (sub_nonneg.mp ?_)
      rw [show (8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 18 * |H| * B ^ 2 / |a| +
          12 * |H| * B ^ 3 / a ^ 2) -
          (|H| * B + 8 * |H| * B ^ 3 / a ^ 2 + 8 * |yStar| * B / a ^ 2 +
            4 * |H| * B ^ 3 / a ^ 2 + 2 * |H| * B) =
          |H| * B + 18 * |H| * B ^ 2 / |a| by ring]; positivity
    · have h1 : |-(4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁)| ≤
          4 * |H| * (|dϑ₁| * |L₁|) / |a| + 4 * |H| * (|ϑ₁| * |dL₁|) / |a| := by
        rw [show -(4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁) =
            -(4 * H * (dϑ₁ * L₁) / a) + (-(4 * H * (ϑ₁ * dL₁) / a)) by ring]
        refine (abs_add_le _ _).trans_eq ?_
        simp only [abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have q1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      have q2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp3
        (by positivity : (0 : ℝ) ≤ 4 * |H|)) (abs_nonneg a)
      refine (h1.trans (add_le_add q1 q2)).trans (sub_nonneg.mp ?_)
      rw [show (8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 18 * |H| * B ^ 2 / |a| +
          12 * |H| * B ^ 3 / a ^ 2) - (4 * |H| * B ^ 2 / |a| + 4 * |H| * B ^ 2 / |a|) =
          8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 10 * |H| * B ^ 2 / |a| +
            12 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
    · rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hdL₁ (abs_nonneg H)).trans (sub_nonneg.mp ?_)
      rw [show (8 * |yStar| * B / a ^ 2 + 4 * |H| * B + 18 * |H| * B ^ 2 / |a| +
          12 * |H| * B ^ 3 / a ^ 2) - |H| * B =
          8 * |yStar| * B / a ^ 2 + 3 * |H| * B + 18 * |H| * B ^ 2 / |a| +
            12 * |H| * B ^ 3 / a ^ 2 by ring]; positivity
  · dsimp only [oscLipBound]; rw [mul_assoc]
    fin_cases j <;> dsimp only [oscCoeff] <;> rw [← mul_sub, abs_mul] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    · rw [show ((2 * yStar + H * ϑ₁ ^ 2) / a + (3 / 4) * H * a + (4 * H * ϑ₁ / a) * L₁) -
            ((2 * yStar + H * ϑ₂ ^ 2) / a + (3 / 4) * H * a + (4 * H * ϑ₂ / a) * L₂) =
            (H / a) * (ϑ₁ * ϑ₁ - ϑ₂ * ϑ₂) + (4 * H / a) * (ϑ₁ * L₁ - ϑ₂ * L₂) by ring]
      have h1 : |(H / a) * (ϑ₁ * ϑ₁ - ϑ₂ * ϑ₂) + (4 * H / a) * (ϑ₁ * L₁ - ϑ₂ * L₂)| ≤
          (10 * |H| * B / |a|) * δ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (add_le_add (mul_le_mul_of_nonneg_left hSqSub (by positivity))
          (mul_le_mul_of_nonneg_left hProdSub (by positivity))).trans_eq (by ring)
      refine h1.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 18 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2) -
          10 * |H| * B / |a| =
          8 * |yStar| / a ^ 2 + 4 * |H| + 8 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2 by ring]
      positivity
    · rw [show (-H * ϑ₁ - ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * L₁) -
            (-H * ϑ₂ - ((8 * yStar + 4 * H * ϑ₂ ^ 2) / a ^ 2 + 2 * H) * L₂) =
            (-H) * (ϑ₁ - ϑ₂) + (-8 * yStar / a ^ 2) * (L₁ - L₂) +
              (-2 * H) * (L₁ - L₂) + (-4 * H / a ^ 2) * (ϑ₁ * ϑ₁ * L₁ - ϑ₂ * ϑ₂ * L₂) by ring]
      have h1 : |(-H) * (ϑ₁ - ϑ₂) + (-8 * yStar / a ^ 2) * (L₁ - L₂) +
            (-2 * H) * (L₁ - L₂) + (-4 * H / a ^ 2) * (ϑ₁ * ϑ₁ * L₁ - ϑ₂ * ϑ₂ * L₂)| ≤
          (8 * |yStar| / a ^ 2 + 3 * |H| + 12 * |H| * B ^ 2 / a ^ 2) * δ := by
        refine (abs_add4_le _ _ _ _).trans ?_
        simp only [abs_mul, abs_div, abs_neg, abs_pow, sq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hΔϑ (abs_nonneg H))
          (mul_le_mul_of_nonneg_left hΔL (by positivity)))
          (mul_le_mul_of_nonneg_left hΔL (by positivity)))
          (mul_le_mul_of_nonneg_left hSqLSub (by positivity))).trans_eq (by ring)
      refine h1.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 18 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2) -
          (8 * |yStar| / a ^ 2 + 3 * |H| + 12 * |H| * B ^ 2 / a ^ 2) =
          |H| + 18 * |H| * B / |a| by ring]; positivity
    · rw [show (-(H * a / 4) - (4 * H * ϑ₁ / a) * L₁) -
            (-(H * a / 4) - (4 * H * ϑ₂ / a) * L₂) =
            (-4 * H / a) * (ϑ₁ * L₁ - ϑ₂ * L₂) by ring, abs_mul, abs_div, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine ((mul_le_mul_of_nonneg_left hProdSub (by positivity)).trans_eq
        (show 4 * |H| / |a| * (2 * B * δ) = (8 * |H| * B / |a|) * δ by ring)).trans
        (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 18 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2) -
          8 * |H| * B / |a| =
          8 * |yStar| / a ^ 2 + 4 * |H| + 10 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2 by ring]
      positivity
    · rw [← mul_sub, abs_mul]
      refine (mul_le_mul_of_nonneg_left hΔL (abs_nonneg H)).trans
        (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 18 * |H| * B / |a| + 12 * |H| * B ^ 2 / a ^ 2) -
          |H| = 8 * |yStar| / a ^ 2 + 3 * |H| + 18 * |H| * B / |a| +
            12 * |H| * B ^ 2 / a ^ 2 by ring]; positivity
  · dsimp only [oscDerivLipBound]; rw [mul_assoc]
    fin_cases j <;> dsimp only [oscCoeffDeriv] <;> rw [← mul_sub, abs_mul] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    · rw [show ((2 * H * ϑ₁ / a) * dϑ₁ + (4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁)) -
            ((2 * H * ϑ₂ / a) * dϑ₂ + (4 * H / a) * (dϑ₂ * L₂ + ϑ₂ * dL₂)) =
            (2 * H / a) * (ϑ₁ * dϑ₁ - ϑ₂ * dϑ₂) + (4 * H / a) * (dϑ₁ * L₁ - dϑ₂ * L₂) +
              (4 * H / a) * (ϑ₁ * dL₁ - ϑ₂ * dL₂) by ring]
      have h1 : |(2 * H / a) * (ϑ₁ * dϑ₁ - ϑ₂ * dϑ₂) + (4 * H / a) * (dϑ₁ * L₁ - dϑ₂ * L₂) +
            (4 * H / a) * (ϑ₁ * dL₁ - ϑ₂ * dL₂)| ≤ (20 * |H| * B / |a|) * δ := by
        refine (abs_add3_le _ _ _).trans ?_
        simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd1Sub (by positivity))
          (mul_le_mul_of_nonneg_left hd2Sub (by positivity)))
          (mul_le_mul_of_nonneg_left hd3Sub (by positivity))).trans_eq (by ring)
      refine h1.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 36 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2) -
          20 * |H| * B / |a| =
          8 * |yStar| / a ^ 2 + 4 * |H| + 16 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2 by ring]
      positivity
    · rw [show (-H * dϑ₁ - (8 * H * ϑ₁ * dϑ₁ / a ^ 2) * L₁ -
              ((8 * yStar + 4 * H * ϑ₁ ^ 2) / a ^ 2 + 2 * H) * dL₁) -
            (-H * dϑ₂ - (8 * H * ϑ₂ * dϑ₂ / a ^ 2) * L₂ -
              ((8 * yStar + 4 * H * ϑ₂ ^ 2) / a ^ 2 + 2 * H) * dL₂) =
            (-H) * (dϑ₁ - dϑ₂) + (-8 * yStar / a ^ 2) * (dL₁ - dL₂) + (-2 * H) * (dL₁ - dL₂) +
              (-8 * H / a ^ 2) * (ϑ₁ * dϑ₁ * L₁ - ϑ₂ * dϑ₂ * L₂) +
              (-4 * H / a ^ 2) * (ϑ₁ * ϑ₁ * dL₁ - ϑ₂ * ϑ₂ * dL₂) by ring]
      have h1 : |(-H) * (dϑ₁ - dϑ₂) + (-8 * yStar / a ^ 2) * (dL₁ - dL₂) + (-2 * H) * (dL₁ - dL₂) +
              (-8 * H / a ^ 2) * (ϑ₁ * dϑ₁ * L₁ - ϑ₂ * dϑ₂ * L₂) +
              (-4 * H / a ^ 2) * (ϑ₁ * ϑ₁ * dL₁ - ϑ₂ * ϑ₂ * dL₂)| ≤
          (8 * |yStar| / a ^ 2 + 3 * |H| + 36 * |H| * B ^ 2 / a ^ 2) * δ := by
        refine (abs_add5_le _ _ _ _ _).trans ?_
        simp only [abs_mul, abs_div, abs_neg, abs_pow, sq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hΔdϑ (abs_nonneg H))
          (mul_le_mul_of_nonneg_left hΔdL (by positivity)))
          (mul_le_mul_of_nonneg_left hΔdL (by positivity)))
          (mul_le_mul_of_nonneg_left ht1Sub (by positivity)))
          (mul_le_mul_of_nonneg_left ht2Sub (by positivity))).trans_eq (by ring)
      refine h1.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 36 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2) -
          (8 * |yStar| / a ^ 2 + 3 * |H| + 36 * |H| * B ^ 2 / a ^ 2) =
          |H| + 36 * |H| * B / |a| by ring]; positivity
    · rw [show -(4 * H / a) * (dϑ₁ * L₁ + ϑ₁ * dL₁) - (-(4 * H / a) * (dϑ₂ * L₂ + ϑ₂ * dL₂)) =
            (-4 * H / a) * (dϑ₁ * L₁ - dϑ₂ * L₂) + (-4 * H / a) * (ϑ₁ * dL₁ - ϑ₂ * dL₂) by ring]
      have h1 : |(-4 * H / a) * (dϑ₁ * L₁ - dϑ₂ * L₂) + (-4 * H / a) * (ϑ₁ * dL₁ - ϑ₂ * dL₂)| ≤
          (16 * |H| * B / |a|) * δ := by
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (add_le_add (mul_le_mul_of_nonneg_left hd2Sub (by positivity))
          (mul_le_mul_of_nonneg_left hd3Sub (by positivity))).trans_eq (by ring)
      refine h1.trans (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 36 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2) -
          16 * |H| * B / |a| =
          8 * |yStar| / a ^ 2 + 4 * |H| + 20 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2 by ring]
      positivity
    · rw [← mul_sub, abs_mul]
      refine (mul_le_mul_of_nonneg_left hΔdL (abs_nonneg H)).trans
        (mul_le_mul_of_nonneg_right (sub_nonneg.mp ?_) hδ)
      rw [show (8 * |yStar| / a ^ 2 + 4 * |H| + 36 * |H| * B / |a| + 36 * |H| * B ^ 2 / a ^ 2) -
          |H| = 8 * |yStar| / a ^ 2 + 3 * |H| + 36 * |H| * B / |a| +
            36 * |H| * B ^ 2 / a ^ 2 by ring]; positivity

theorem contDiff_oscHarmonic {n : WithTop ℕ∞} (ω : ℝ) (j : Fin 4) :
    ContDiff ℝ n (oscHarmonic ω j) := by
  change ContDiff ℝ n fun t ↦ oscHarmonic ω j t; fin_cases j <;> (dsimp [oscHarmonic]; fun_prop)

theorem contDiff_oscAntideriv {n : WithTop ℕ∞} (ω : ℝ) (j : Fin 4) :
    ContDiff ℝ n (oscAntideriv ω j) := by
  change ContDiff ℝ n fun t ↦ oscAntideriv ω j t; fin_cases j <;> (dsimp [oscAntideriv]; fun_prop)

theorem contDiff_oscCoeff {n : WithTop ℕ∞} (a K yStar H : ℝ) (j : Fin 4) :
    ContDiff ℝ n (Function.uncurry (oscCoeff a K yStar H j)) := by
  change ContDiff ℝ n fun p : ℝ × ℝ ↦ oscCoeff a K yStar H j p.1 p.2
  fin_cases j <;> (dsimp [oscCoeff]; fun_prop)

theorem oscBounds_nonneg (a K yStar H : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ oscAmpBound a K yStar H B ∧ 0 ≤ oscDerivAmpBound a K yStar H B ∧
      0 ≤ oscLipBound a K yStar H B ∧ 0 ≤ oscDerivLipBound a K yStar H B := by
  dsimp only [oscAmpBound, oscDerivAmpBound, oscLipBound, oscDerivLipBound]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

end

end Papers.arxiv_2601_02607
