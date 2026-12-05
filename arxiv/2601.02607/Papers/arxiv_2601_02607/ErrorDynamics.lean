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

public import Papers.arxiv_2601_02607.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Estimation Error Dynamics, Averaged Demodulation, and Filtered Controller

Formalization of Section 2.4, Section 3.2, and Section 3.3 of Muchave, Coutinho, Oliveira, and
Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with Distributed
Effects*:
- Estimation variables $\hat{\theta}(t)$, $\hat{\Theta}(t)$ and estimation errors
  $\tilde{\theta}(t)$, $\vartheta(t)$ (`\eqref{eq:14}`–`\eqref{eq:24}`).
- Shifted wave-PDE state $\bar{\alpha}(x, t) = \alpha(x, t) - \beta(x, t)$ (`\eqref{eq:16}`–
  `\eqref{eq:19}`) and distributed error PDE/ODE system (`\eqref{eq:20}`–`\eqref{eq:23}`).
- Quadratic output harmonic expansion (`\eqref{eq:71}`–`\eqref{eq:73}`) and single-period averages
  of the gradient and Hessian demodulators (`\eqref{eq:75}`).
- Polynomial kernel $g(y) = (D^2 - y^2)/2$ (`\eqref{eq:32}`, `\eqref{eq:42}`–`\eqref{eq:44}`),
  the repaired double integration-by-parts identity (`\eqref{eq:854}`), the ideal and averaged
  backstepping controllers (`\eqref{eq:30}`–`\eqref{eq:31}`, `\eqref{eq:75..}`), and the
  low-pass filtered implementable controller (`\eqref{filteredcontrolreal2026}`,
  `\eqref{eq:20_2}`–`\eqref{eq:23_2}`).

## Main declarations

- `Papers.arxiv_2601_02607.thetaHat`, `Papers.arxiv_2601_02607.capThetaHat`,
  `Papers.arxiv_2601_02607.thetaTilde`, `Papers.arxiv_2601_02607.vartheta`:
  estimation variables and errors (`\eqref{eq:14}`–`\eqref{eq:15}`).
- `Papers.arxiv_2601_02607.alphaBar`: shifted distributed PDE state (`\eqref{eq:16}`–
  `\eqref{eq:19}`).
- `Papers.arxiv_2601_02607.IsDistributedErrorSystem`,
  `Papers.arxiv_2601_02607.isDistributedErrorSystem_of_alphaBar`:
  distributed error ODE/PDE system (`\eqref{eq:20}`–`\eqref{eq:23}`).
- `Papers.arxiv_2601_02607.staticMap_eq_ditheredQuadraticOutput`,
  `Papers.arxiv_2601_02607.periodAverage_gradientDemodEstimate_eq`,
  `Papers.arxiv_2601_02607.periodAverage_hessianDemodEstimate_eq`:
  harmonic expansion (`\eqref{eq:71}`) and single-period demodulation averages (`\eqref{eq:75}`).
- `Papers.arxiv_2601_02607.backsteppingG`,
  `Papers.arxiv_2601_02607.integral_backsteppingG_mul_dt_u`:
  backstepping polynomial kernel (`\eqref{eq:32}`) and repaired integration-by-parts identity
  (`\eqref{eq:854}`).
- `Papers.arxiv_2601_02607.idealControlLaw`, `Papers.arxiv_2601_02607.averagedControlLaw`,
  `Papers.arxiv_2601_02607.IsImplementableFilteredController`:
  ideal, averaged, and low-pass filtered controllers (`\eqref{eq:30}`–`\eqref{eq:31}`,
  `\eqref{eq:75..}`, `\eqref{filteredcontrolreal2026}`).

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  - `\eqref{eq:14}`–`\eqref{eq:24}` → `thetaHat`, `capThetaHat`, `thetaTilde`, `vartheta`,
    `vartheta_add_dither_eq`, `theta_sub_thetaStar_eq`
  - `\eqref{eq:16}`–`\eqref{eq:23}` → `alphaBar`, `vartheta_eq_integral_alphaBar`,
    `alphaBar_wave_eq`, `alphaBar_neumann_zero`, `alphaBar_dirichlet_D`,
    `IsDistributedErrorSystem`, `isDistributedErrorSystem_of_alphaBar`
  - `\eqref{eq:71}`–`\eqref{eq:75}` → `staticMap_eq_ditheredQuadraticOutput`,
    `periodAverage_gradientDemodEstimate_eq`, `periodAverage_hessianDemodEstimate_eq`
  - `\eqref{eq:30}`–`\eqref{eq:32}`, `\eqref{eq:42}`–`\eqref{eq:44}`, `\eqref{eq:75..}`,
    `\eqref{eq:854}`, `\eqref{filteredcontrolreal2026}`, `\eqref{eq:20_2}`–`\eqref{eq:23_2}` →
    `backsteppingG`, `integral_backsteppingG_mul_dt_u`, `idealControlLaw`, `averagedControlLaw`,
    `IsImplementableFilteredController`.

## Formalization Notes

- In `\eqref{eq:854}` and `\eqref{filteredcontrolreal2026}`/`\eqref{eq:23_2}`, the source text
  writes $-D\hat{\theta}(t)$ for the boundary term coming from $-g'(D)\bar{\alpha}(D, t)$; since
  $g'(D) = -D$, the true sign is $+D\hat{\theta}(t)$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Section 2.4: Estimation Variables, Errors, and Shifted PDE Dynamics -/

/-- Shifted boundary actuation estimate $\hat{\theta}(t) = \theta(t) - S(t)$ (`\eqref{eq:14}`). -/
@[expose] def thetaHat (D a ω : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  θ t - perturbationSignal D a ω t

theorem thetaHat_def (D a ω : ℝ) (θ : ℝ → ℝ) :
    thetaHat D a ω θ = fun t ↦ θ t - perturbationSignal D a ω t := rfl

@[simp, grind =] theorem thetaHat_apply (D a ω : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    thetaHat D a ω θ t = θ t - perturbationSignal D a ω t := rfl

/-- Shifted distributed input estimate $\hat{\Theta}(t) = \Theta(t) - a\sin(\omega t)$
(`\eqref{eq:14}`). -/
@[expose] def capThetaHat (a ω : ℝ) (Θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Θ t - ODE.sinusoidalDither a ω t

theorem capThetaHat_def (a ω : ℝ) (Θ : ℝ → ℝ) :
    capThetaHat a ω Θ = fun t ↦ Θ t - ODE.sinusoidalDither a ω t := rfl

@[simp, grind =] theorem capThetaHat_apply (a ω : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    capThetaHat a ω Θ t = Θ t - ODE.sinusoidalDither a ω t := rfl

/-- Boundary estimation error $\tilde{\theta}(t) = \hat{\theta}(t) - \Theta^\ast$
(`\eqref{eq:15}`). -/
@[expose] def thetaTilde (D a ω thetaStar : ℝ) (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  thetaHat D a ω θ t - thetaStar

theorem thetaTilde_def (D a ω thetaStar : ℝ) (θ : ℝ → ℝ) :
    thetaTilde D a ω thetaStar θ = fun t ↦ thetaHat D a ω θ t - thetaStar := rfl

@[simp, grind =] theorem thetaTilde_apply (D a ω thetaStar : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    thetaTilde D a ω thetaStar θ t = thetaHat D a ω θ t - thetaStar := rfl

/-- Distributed estimation error $\vartheta(t) = \hat{\Theta}(t) - \Theta^\ast$
(`\eqref{eq:15}`). -/
@[expose] def vartheta (a ω thetaStar : ℝ) (Θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  capThetaHat a ω Θ t - thetaStar

theorem vartheta_def (a ω thetaStar : ℝ) (Θ : ℝ → ℝ) :
    vartheta a ω thetaStar Θ = fun t ↦ capThetaHat a ω Θ t - thetaStar := rfl

@[simp, grind =] theorem vartheta_apply (a ω thetaStar : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    vartheta a ω thetaStar Θ t = capThetaHat a ω Θ t - thetaStar := rfl

/-- Fundamental identity $\vartheta(t) + a\sin(\omega t) = \Theta(t) - \Theta^\ast$
(`\eqref{eq:24}`). -/
theorem vartheta_add_dither_eq (a ω thetaStar : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    vartheta a ω thetaStar Θ t + ODE.sinusoidalDither a ω t = Θ t - thetaStar := by
  simp only [vartheta_apply, capThetaHat_apply]
  ring

/-- Boundary error decomposition $\theta(t) - \Theta^\ast = \tilde{\theta}(t) + S(t)$
(`\eqref{eq:14}`–`\eqref{eq:15}`, `\eqref{eq:output8}`). -/
theorem theta_sub_thetaStar_eq (D a ω thetaStar : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    θ t - thetaStar = thetaTilde D a ω thetaStar θ t + perturbationSignal D a ω t := by
  simp only [thetaTilde_apply, thetaHat_apply]
  ring

/-- Shifted distributed wave-PDE state $\bar{\alpha}(x, t) = \alpha(x, t) - \beta(x, t)$
(`\eqref{eq:16}`–`\eqref{eq:19}`). -/
@[expose] def alphaBar (D a ω : ℝ) (α : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  α x t - trajectoryBeta D a ω x t

theorem alphaBar_def (D a ω : ℝ) (α : ℝ → ℝ → ℝ) :
    alphaBar D a ω α = fun x t ↦ α x t - trajectoryBeta D a ω x t := rfl

@[simp, grind =] theorem alphaBar_apply (D a ω : ℝ) (α : ℝ → ℝ → ℝ) (x t : ℝ) :
    alphaBar D a ω α x t = α x t - trajectoryBeta D a ω x t := rfl

/-- Distributed error integral representation
$\vartheta(t) = \int_0^D \bar{\alpha}(y, t)\,dy - \Theta^\ast$ (`\eqref{eq:16}`). -/
theorem vartheta_eq_integral_alphaBar {D ω : ℝ} (hFreq : IsNonResonantFreq D ω)
    {α : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ} (hAct : IsDistributedWaveActuation D α θ Θ)
    (a thetaStar : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    vartheta a ω thetaStar Θ t = (∫ y in (0 : ℝ)..D, alphaBar D a ω α y t) - thetaStar := by
  have hBeta := trajectoryBeta_solves_motionPlanning hFreq a
  have hsub : ∫ y in (0 : ℝ)..D, alphaBar D a ω α y t =
      (∫ y in (0 : ℝ)..D, α y t) - ∫ y in (0 : ℝ)..D, trajectoryBeta D a ω y t :=
    intervalIntegral.integral_sub (hAct.integrable_space t ht) (hBeta.integrable_space t ht)
  rw [vartheta_apply, capThetaHat_apply, hsub, ← hAct.input_eq_integral t ht,
    ← hBeta.input_eq_integral t ht]

/-- Shifted PDE state satisfies the 1D wave equation
$\partial_{tt}\bar{\alpha}(x, t) = \partial_{xx}\bar{\alpha}(x, t)$ (`\eqref{eq:17}`). -/
theorem alphaBar_wave_eq {D : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hAct : IsDistributedWaveActuation D α θ Θ) (a ω : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t)
    (hDiffX : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ (fun z ↦ α z t) ξ)
    (hDiffT : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ (fun s ↦ α x s) τ) :
    deriv (fun s ↦ deriv (fun r ↦ alphaBar D a ω α x r) s) t =
      deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α w t) z) x := by
  have hEqX : (fun ξ ↦ deriv (fun z ↦ alphaBar D a ω α z t) ξ) =ᶠ[𝓝 x]
      fun ξ ↦ deriv (fun z ↦ α z t) ξ - deriv (fun z ↦ trajectoryBeta D a ω z t) ξ :=
    hDiffX.mono fun ξ hξ ↦ deriv_sub hξ (hasDerivAt_trajectoryBeta_x D a ω ξ t).differentiableAt
  have hEqT : (fun τ ↦ deriv (fun s ↦ alphaBar D a ω α x s) τ) =ᶠ[𝓝 t]
      fun τ ↦ deriv (fun s ↦ α x s) τ - deriv (fun s ↦ trajectoryBeta D a ω x s) τ :=
    hDiffT.mono fun τ hτ ↦ deriv_sub hτ (hasDerivAt_trajectoryBeta_t D a ω x τ).differentiableAt
  have hXX : HasDerivAt (fun ξ ↦ deriv (fun z ↦ alphaBar D a ω α z t) ξ)
      (deriv (fun z ↦ deriv (fun w ↦ α w t) z) x -
        deriv (fun z ↦ deriv (fun w ↦ trajectoryBeta D a ω w t) z) x) x := by
    rw [deriv_trajectoryBeta_xx]
    exact ((hAct.hasDeriv_xx x hx t ht).sub
      (hasDerivAt_trajectoryBeta_xx D a ω x t)).congr_of_eventuallyEq hEqX
  have hTT : HasDerivAt (fun τ ↦ deriv (fun s ↦ alphaBar D a ω α x s) τ)
      (deriv (fun s ↦ deriv (fun r ↦ α x r) s) t -
        deriv (fun s ↦ deriv (fun r ↦ trajectoryBeta D a ω x r) s) t) t := by
    rw [deriv_trajectoryBeta_tt]
    exact ((hAct.hasDeriv_tt x hx t ht).sub
      (hasDerivAt_trajectoryBeta_tt D a ω x t)).congr_of_eventuallyEq hEqT
  rw [hTT.deriv, hXX.deriv, hAct.wave_eq x hx t ht, trajectoryBeta_wave_eq]

/-- Shifted PDE state satisfies the Neumann boundary condition $\partial_x\bar{\alpha}(0, t) = 0$
(`\eqref{eq:18}`). -/
theorem alphaBar_neumann_zero {D : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hAct : IsDistributedWaveActuation D α θ Θ) (a ω : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hDiffX0 : DifferentiableAt ℝ (fun z ↦ α z t) 0) :
    deriv (fun z ↦ alphaBar D a ω α z t) 0 = 0 := by
  have hd : deriv (fun z ↦ alphaBar D a ω α z t) 0 =
      deriv (fun z ↦ α z t) 0 - deriv (fun z ↦ trajectoryBeta D a ω z t) 0 :=
    deriv_sub hDiffX0 (hasDerivAt_trajectoryBeta_x D a ω 0 t).differentiableAt
  rw [hd, hAct.neumann_zero t ht, trajectoryBeta_neumann_zero, sub_zero]

/-- Shifted PDE state satisfies the Dirichlet boundary condition
$\bar{\alpha}(D, t) = \hat{\theta}(t)$ (`\eqref{eq:19}`). -/
theorem alphaBar_dirichlet_D {D : ℝ} {α : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hAct : IsDistributedWaveActuation D α θ Θ) (a ω : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    alphaBar D a ω α D t = thetaHat D a ω θ t := by
  rw [alphaBar_apply, hAct.dirichlet_D t ht, thetaHat_apply, perturbationSignal_def]

/-- Distributed error PDE/ODE system (`\eqref{eq:20}`–`\eqref{eq:23}`):
$\dot{\vartheta}(t) = \int_0^D u(y, t)\,dy$, $\partial_{tt}u = \partial_{xx}u$,
$\partial_x u(0, t) = 0$, and $u(D, t) = U(t)$. -/
structure IsDistributedErrorSystem (D : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop where
  /-- Scalar error ODE $\dot{\vartheta}(t) = \int_0^D u(y, t)\,dy$ (`\eqref{eq:20}`). -/
  dot_vartheta : ∀ t ≥ 0, HasDerivAt ϑ (∫ y in (0 : ℝ)..D, u y t) t
  /-- Spatial integrability of $u(\cdot, t)$ on $[0, D]$. -/
  integrable_space : ∀ t ≥ 0, IntervalIntegrable (fun y ↦ u y t) volume 0 D
  /-- Spatial integrability of $\partial_t u(\cdot, t)$ on $[0, D]$. -/
  integrable_dt : ∀ t ≥ 0, IntervalIntegrable (fun y ↦ deriv (fun s ↦ u y s) t) volume 0 D
  /-- Second-order spatial derivatives $\partial_{xx}u(x, t)$ (`\eqref{eq:21}`). -/
  hasDeriv_xx : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    HasDerivAt (fun ξ ↦ deriv (fun z ↦ u z t) ξ)
      (deriv (fun z ↦ deriv (fun w ↦ u w t) z) x) x
  /-- Second-order temporal derivatives $\partial_{tt}u(x, t)$ (`\eqref{eq:21}`). -/
  hasDeriv_tt : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    HasDerivAt (fun τ ↦ deriv (fun s ↦ u x s) τ)
      (deriv (fun s ↦ deriv (fun r ↦ u x r) s) t) t
  /-- Undamped error wave equation $\partial_{tt}u(x, t) = \partial_{xx}u(x, t)$
  (`\eqref{eq:21}`). -/
  wave_eq : ∀ x ∈ Icc (0 : ℝ) D, ∀ t ≥ 0,
    deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = deriv (fun z ↦ deriv (fun w ↦ u w t) z) x
  /-- Neumann boundary condition $\partial_x u(0, t) = 0$ (`\eqref{eq:22}`). -/
  neumann_zero : ∀ t ≥ 0, deriv (fun z ↦ u z t) 0 = 0
  /-- Dirichlet boundary actuation $u(D, t) = U(t)$ (`\eqref{eq:23}`). -/
  dirichlet_D : ∀ t ≥ 0, u D t = U t

private theorem contDiff_trajectoryBeta_uncurry (D a ω : ℝ) :
    ContDiff ℝ 3 (Function.uncurry (trajectoryBeta D a ω)) := by
  have hfun : Function.uncurry (trajectoryBeta D a ω) =
      fun p : ℝ × ℝ ↦
        (a * ω / Real.sin (ω * D)) * Real.cos (ω * p.1) * Real.sin (ω * p.2) := rfl
  rw [hfun]
  fun_prop

private theorem contDiff_alphaBar_uncurry {D a ω : ℝ} {α : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ 3 (Function.uncurry α)) :
    ContDiff ℝ 3 (Function.uncurry (alphaBar D a ω α)) :=
  hSmooth.sub (contDiff_trajectoryBeta_uncurry D a ω)

private theorem contDiff_dt_of_contDiff3 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) := by
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hEq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) := by
    ext p
    have hp : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hf.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
  rw [hEq]
  exact h1

private theorem deriv_x_dt_comm_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ f (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ f (z, s)) x) t := by
  have hsymm : IsSymmSndFDerivAt ℝ f (x, t) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdt : ∀ z, deriv (fun s ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := by
    intro z
    have hp : HasDerivAt (fun s : ℝ ↦ (z, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact ((hf.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  have hdx : ∀ s, deriv (fun z ↦ f (z, s)) x = fderiv ℝ f (x, s) (1, 0) := by
    intro s
    have hp : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
    exact ((hf.differentiable (by decide) (x, s)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have h1 : HasDerivAt (fun z ↦ fderiv ℝ f (z, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    have hp : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt x hp
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt t hp
    simpa [Function.comp_def] using hcomp
  simp_rw [hdt, hdx]
  rw [h1.deriv, h2.deriv, hsymm.eq (1, 0) (0, 1)]

/-- Time-differentiating a smooth solution of `\eqref{eq:16}`–`\eqref{eq:19}` yields a solution
$u(x, t) = \partial_t \bar{\alpha}(x, t)$ of the distributed error system
`\eqref{eq:20}`–`\eqref{eq:23}`. -/
theorem isDistributedErrorSystem_of_alphaBar {D a ω thetaStar : ℝ}
    (hFreq : IsNonResonantFreq D ω) {α : ℝ → ℝ → ℝ} {θ Θ U : ℝ → ℝ}
    (hSmooth : ContDiff ℝ 3 (Function.uncurry α))
    (hThetaAll : ∀ t, Θ t = ∫ y in (0 : ℝ)..D, α y t)
    (hWaveAll : ∀ x ∈ Icc (0 : ℝ) D, ∀ t,
      deriv (fun s ↦ deriv (fun r ↦ α x r) s) t = deriv (fun z ↦ deriv (fun w ↦ α w t) z) x)
    (hNeumannAll : ∀ t, deriv (fun z ↦ α z t) 0 = 0)
    (hDirichletAll : ∀ t, α D t = θ t)
    (hCtrl : ∀ t ≥ 0, deriv (fun s ↦ thetaHat D a ω θ s) t = U t) :
    IsDistributedErrorSystem D (vartheta a ω thetaStar Θ)
      (fun x t ↦ deriv (fun s ↦ alphaBar D a ω α x s) t) U where
  dot_vartheta t _ := by
    have hBarSmooth := contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth
    have hVarthetaEq : vartheta a ω thetaStar Θ =
        fun s ↦ (∫ y in (0 : ℝ)..D, alphaBar D a ω α y s) - thetaStar := by
      ext s
      have hIntAlpha : IntervalIntegrable (fun y ↦ α y s) volume 0 D := by
        have hcont : Continuous fun y ↦ Function.uncurry α (y, s) :=
          hSmooth.continuous.comp (continuous_id.prodMk continuous_const)
        exact hcont.intervalIntegrable 0 D
      have hIntBeta : IntervalIntegrable (fun y ↦ trajectoryBeta D a ω y s) volume 0 D := by
        have hcont : Continuous fun y ↦ Function.uncurry (trajectoryBeta D a ω) (y, s) :=
          (contDiff_trajectoryBeta_uncurry D a ω).continuous.comp
            (continuous_id.prodMk continuous_const)
        exact hcont.intervalIntegrable 0 D
      have hsub : ∫ y in (0 : ℝ)..D, alphaBar D a ω α y s =
          (∫ y in (0 : ℝ)..D, α y s) - ∫ y in (0 : ℝ)..D, trajectoryBeta D a ω y s :=
        intervalIntegral.integral_sub hIntAlpha hIntBeta
      rw [vartheta_apply, capThetaHat_apply, hsub, ← hThetaAll s,
        ← integral_trajectoryBeta_eq hFreq]
    rw [hVarthetaEq]
    have hBarSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ alphaBar D a ω α y s) := by
      have hswap : (Function.uncurry fun s y ↦ alphaBar D a ω α y s) =
          fun p : ℝ × ℝ ↦ Function.uncurry (alphaBar D a ω α) (p.2, p.1) := rfl
      rw [hswap]
      exact (hBarSmooth.of_le (by decide)).comp (contDiff_snd.prodMk contDiff_fst)
    have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun s y ↦ alphaBar D a ω α y s) (x₀ := t) (u := univ) Filter.univ_mem
      (a := 0) (b := D) hBarSwap.contDiffOn).hasDerivAt
    have hFderivInt : IntervalIntegrable
        (fun y ↦ fderiv ℝ (fun s ↦ alphaBar D a ω α y s) t) volume 0 D := by
      have hcont : Continuous fun y ↦ fderiv ℝ (fun s ↦ alphaBar D a ω α y s) t := by
        have heq : (fun y ↦ fderiv ℝ (fun s ↦ alphaBar D a ω α y s) t) =
            fun y ↦ (fderiv ℝ (Function.uncurry (alphaBar D a ω α)) (y, t)).comp
              (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
          refine funext fun y ↦ ?_
          have hpair : HasFDerivAt (fun s : ℝ ↦ (y, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
            (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
          exact ((hBarSmooth.differentiable (by decide) (y, t)).hasFDerivAt.comp t hpair).fderiv
        rw [heq]
        have hf1 := (hBarSmooth.fderiv_right (m := 1) (by decide)).continuous.comp
          (continuous_id.prodMk (continuous_const (y := t)))
        exact hf1.clm_comp continuous_const
      exact hcont.intervalIntegrable 0 D
    have hEval : (∫ y in (0 : ℝ)..D, fderiv ℝ (fun s ↦ alphaBar D a ω α y s) t) 1 =
        ∫ y in (0 : ℝ)..D, deriv (fun s ↦ alphaBar D a ω α y s) t := by
      have hpt : ∀ y, (fderiv ℝ (fun s ↦ alphaBar D a ω α y s) t) 1 =
          deriv (fun s ↦ alphaBar D a ω α y s) t := fun y ↦
        (((hBarSmooth.differentiable (by decide)).comp
          ((differentiable_const y).prodMk
            differentiable_id)).differentiableAt.hasFDerivAt.hasDerivAt.deriv).symm
      simp only [intervalIntegral, sub_apply,
        ContinuousLinearMap.integral_apply hFderivInt.1,
        ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
    rw [hEval] at hIntDeriv
    exact hIntDeriv.sub_const thetaStar
  integrable_space t _ := by
    have hu := contDiff_dt_of_contDiff3
      (contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth)
    have hcont : Continuous fun y ↦ deriv (fun s ↦ alphaBar D a ω α y s) t :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    exact hcont.intervalIntegrable 0 D
  integrable_dt t _ := by
    have hu := contDiff_dt_of_contDiff3
      (contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦
        deriv (fun r ↦ alphaBar D a ω α p.1 r) s) p.2) := by
      have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
          deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) p (0, 1)) :=
        (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
      have hEq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦
          deriv (fun r ↦ alphaBar D a ω α p.1 r) s) p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
            deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) p (0, 1) := by
        ext p
        have hp : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hu.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
      rw [hEq]
      exact h1
    have hcont : Continuous fun y ↦
        deriv (fun s ↦ deriv (fun r ↦ alphaBar D a ω α y r) s) t :=
      h2.continuous.comp (continuous_id.prodMk continuous_const)
    exact hcont.intervalIntegrable 0 D
  hasDeriv_xx x _ t _ := by
    have hu := contDiff_dt_of_contDiff3
      (contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth)
    have hux : ContDiff ℝ 1 (fun z ↦ deriv (fun w ↦
        deriv (fun r ↦ alphaBar D a ω α w r) t) z) := by
      have h1 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
          deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) (z, t) (1, 0)) :=
        ((hu.fderiv_right (m := 1) le_rfl).comp
          (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
      have hEq : (fun z ↦ deriv (fun w ↦ deriv (fun r ↦ alphaBar D a ω α w r) t) z) =
          fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
            deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) (z, t) (1, 0) := by
        ext z
        have hp : HasDerivAt (fun w : ℝ ↦ (w, t)) ((1 : ℝ), (0 : ℝ)) z :=
          (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
        exact ((hu.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt z hp).deriv
      rw [hEq]
      exact h1
    exact (hux.differentiable (by decide) x).hasDerivAt
  hasDeriv_tt x _ t _ := by
    have hu := contDiff_dt_of_contDiff3
      (contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth)
    have hut : ContDiff ℝ 1 (fun τ ↦ deriv (fun s ↦
        deriv (fun r ↦ alphaBar D a ω α x r) s) τ) := by
      have h1 : ContDiff ℝ 1 (fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
          deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) (x, τ) (0, 1)) :=
        ((hu.fderiv_right (m := 1) le_rfl).comp
          (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
      have hEq : (fun τ ↦ deriv (fun s ↦ deriv (fun r ↦ alphaBar D a ω α x r) s) τ) =
          fun τ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦
            deriv (fun r ↦ alphaBar D a ω α q.1 r) q.2) (x, τ) (0, 1) := by
        ext τ
        have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) τ :=
          (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
        exact ((hu.differentiable (by decide) (x, τ)).hasFDerivAt.comp_hasDerivAt τ hp).deriv
      rw [hEq]
      exact h1
    exact (hut.differentiable (by decide) t).hasDerivAt
  wave_eq x hx t _ := by
    have hBarSmooth := contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth
    have hBar2 : ContDiff ℝ 2 (Function.uncurry (alphaBar D a ω α)) := hBarSmooth.of_le (by decide)
    have hDxSmooth : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        deriv (fun w ↦ alphaBar D a ω α w p.2) p.1) := by
      have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
          fderiv ℝ (Function.uncurry (alphaBar D a ω α)) p (1, 0)) :=
        (hBarSmooth.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
      have hEq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ alphaBar D a ω α w p.2) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (alphaBar D a ω α)) p (1, 0) := by
        ext p
        have hp : HasDerivAt (fun w : ℝ ↦ (w, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact ((hBarSmooth.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
      rw [hEq]
      exact h1
    have hBarWaveAll : ∀ r, deriv (fun s ↦ deriv (fun q ↦ alphaBar D a ω α x q) s) r =
        deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α w r) z) x := by
      intro r
      have hEqX : (fun ξ ↦ deriv (fun z ↦ alphaBar D a ω α z r) ξ) =
          fun ξ ↦ deriv (fun z ↦ α z r) ξ - deriv (fun z ↦ trajectoryBeta D a ω z r) ξ :=
        funext fun ξ ↦ deriv_sub
          (((hSmooth.differentiable (by decide)).comp
            (differentiable_id.prodMk (differentiable_const r))).differentiableAt)
          (hasDerivAt_trajectoryBeta_x D a ω ξ r).differentiableAt
      have hEqT : (fun τ ↦ deriv (fun s ↦ alphaBar D a ω α x s) τ) =
          fun τ ↦ deriv (fun s ↦ α x s) τ - deriv (fun s ↦ trajectoryBeta D a ω x s) τ :=
        funext fun τ ↦ deriv_sub
          (((hSmooth.differentiable (by decide)).comp
            ((differentiable_const x).prodMk differentiable_id)).differentiableAt)
          (hasDerivAt_trajectoryBeta_t D a ω x τ).differentiableAt
      have hDiffX2 : DifferentiableAt ℝ (fun ξ ↦ deriv (fun z ↦ α z r) ξ) x := by
        have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry α) p (1, 0)) :=
          (hSmooth.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
        have h2 : (fun ξ ↦ deriv (fun z ↦ α z r) ξ) =
            fun ξ ↦ fderiv ℝ (Function.uncurry α) (ξ, r) (1, 0) := by
          ext ξ
          have hp : HasDerivAt (fun z : ℝ ↦ (z, r)) ((1 : ℝ), (0 : ℝ)) ξ :=
            (hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ r)
          exact ((hSmooth.differentiable (by decide) (ξ, r)).hasFDerivAt.comp_hasDerivAt ξ hp).deriv
        rw [h2]
        exact ((h1.differentiable (by decide)).comp
          (differentiable_id.prodMk (differentiable_const r))).differentiableAt
      have hDiffT2 : DifferentiableAt ℝ (fun τ ↦ deriv (fun s ↦ α x s) τ) r := by
        have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry α) p (0, 1)) :=
          (hSmooth.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
        have h2 : (fun τ ↦ deriv (fun s ↦ α x s) τ) =
            fun τ ↦ fderiv ℝ (Function.uncurry α) (x, τ) (0, 1) := by
          ext τ
          have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) τ :=
            (hasDerivAt_const τ x).prodMk (hasDerivAt_id τ)
          exact ((hSmooth.differentiable (by decide) (x, τ)).hasFDerivAt.comp_hasDerivAt τ hp).deriv
        rw [h2]
        exact ((h1.differentiable (by decide)).comp
          ((differentiable_const x).prodMk differentiable_id)).differentiableAt
      have hSubT : deriv (fun τ ↦ deriv (fun s ↦ α x s) τ -
          deriv (fun s ↦ trajectoryBeta D a ω x s) τ) r =
          deriv (fun τ ↦ deriv (fun s ↦ α x s) τ) r -
            deriv (fun τ ↦ deriv (fun s ↦ trajectoryBeta D a ω x s) τ) r :=
        deriv_sub hDiffT2 (hasDerivAt_trajectoryBeta_tt D a ω x r).differentiableAt
      have hSubX : deriv (fun ξ ↦ deriv (fun z ↦ α z r) ξ -
          deriv (fun z ↦ trajectoryBeta D a ω z r) ξ) x =
          deriv (fun ξ ↦ deriv (fun z ↦ α z r) ξ) x -
            deriv (fun ξ ↦ deriv (fun z ↦ trajectoryBeta D a ω z r) ξ) x :=
        deriv_sub hDiffX2 (hasDerivAt_trajectoryBeta_xx D a ω x r).differentiableAt
      rw [hEqT, hEqX, hSubT, hSubX, hWaveAll x hx r, trajectoryBeta_wave_eq]
    have hComm2 : deriv (fun z ↦ deriv (fun w ↦ deriv (fun r ↦ alphaBar D a ω α w r) t) z) x =
        deriv (fun r ↦ deriv (fun z ↦ deriv (fun w ↦ alphaBar D a ω α w r) z) x) t := by
      have hfn : (fun z ↦ deriv (fun w ↦ deriv (fun r ↦ alphaBar D a ω α w r) t) z) =
          fun z ↦ deriv (fun r ↦ deriv (fun w ↦ alphaBar D a ω α w r) z) t :=
        funext fun z ↦ deriv_x_dt_comm_of_contDiff2 hBar2 z t
      rw [hfn]
      exact deriv_x_dt_comm_of_contDiff2 hDxSmooth x t
    rw [hComm2]
    exact congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext hBarWaveAll)
  neumann_zero t _ := by
    have hBar2 : ContDiff ℝ 2 (Function.uncurry (alphaBar D a ω α)) :=
      (contDiff_alphaBar_uncurry (D := D) (a := a) (ω := ω) hSmooth).of_le (by decide)
    have hcomm := deriv_x_dt_comm_of_contDiff2 hBar2 0 t
    change deriv (fun z ↦ deriv (fun s ↦ Function.uncurry (alphaBar D a ω α) (z, s)) t) 0 = 0
    rw [hcomm]
    have hZero : (fun s ↦ deriv (fun z ↦ Function.uncurry (alphaBar D a ω α) (z, s)) 0) =
        fun _ ↦ 0 := by
      ext s
      have hd : deriv (fun z ↦ alphaBar D a ω α z s) 0 =
          deriv (fun z ↦ α z s) 0 - deriv (fun z ↦ trajectoryBeta D a ω z s) 0 :=
        deriv_sub (((hSmooth.differentiable (by decide)).comp
          (differentiable_id.prodMk (differentiable_const s))).differentiableAt)
          (hasDerivAt_trajectoryBeta_x D a ω 0 s).differentiableAt
      change deriv (fun z ↦ alphaBar D a ω α z s) 0 = 0
      rw [hd, hNeumannAll s, trajectoryBeta_neumann_zero, sub_zero]
    rw [hZero, deriv_const]
  dirichlet_D t ht := by
    have hBoundary : (fun s ↦ alphaBar D a ω α D s) = thetaHat D a ω θ := by
      ext s
      rw [alphaBar_apply, hDirichletAll s, thetaHat_apply, perturbationSignal_def]
    rw [hBoundary, hCtrl t ht]

/-! ### Section 3.2: Demodulation Expansions and Single-Period Averages -/

/-- Quadratic map output expanded around the optimum in terms of $\vartheta(t)$ and the dither
$a\sin(\omega t)$ (`\eqref{eq:71}`). -/
theorem staticMap_eq_ditheredQuadraticOutput (yStar thetaStar H a ω : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    staticMap yStar thetaStar H (Θ t) =
      ODE.ditheredQuadraticOutput yStar H (vartheta a ω thetaStar Θ t) a ω t := by
  rw [staticMap_apply, ODE.ditheredQuadraticOutput_apply,
    ← vartheta_add_dither_eq a ω thetaStar Θ t, ODE.sinusoidalDither_apply]

/-- Instantaneous harmonic expansion of the gradient demodulation signal $\hat{G}(t)$
(`\eqref{eq:72}`). -/
theorem gradientDemodEstimate_staticMap_eq {a : ℝ} (ha : a ≠ 0)
    (yStar thetaStar H ω : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    gradientDemodEstimate a ω (fun s ↦ staticMap yStar thetaStar H (Θ s)) t =
      H * vartheta a ω thetaStar Θ t +
        ((2 * yStar + H * vartheta a ω thetaStar Θ t ^ 2) / a + (3 / 4) * H * a) *
          Real.sin (ω * t) -
        H * vartheta a ω thetaStar Θ t * Real.cos (2 * ω * t) -
        (H * a / 4) * Real.sin (3 * ω * t) := by
  simp only [gradientDemodEstimate_def,
    staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t,
    ODE.gradientDemodulator_mul_ditheredQuadraticOutput ha]

/-- Instantaneous harmonic expansion of the Hessian demodulation signal $\hat{H}(t)$
(`\eqref{eq:73}`). -/
theorem hessianDemodEstimate_staticMap_eq {a : ℝ} (ha : a ≠ 0)
    (yStar thetaStar H ω : ℝ) (Θ : ℝ → ℝ) (t : ℝ) :
    hessianDemodEstimate a ω (fun s ↦ staticMap yStar thetaStar H (Θ s)) t =
      H + (4 * H * vartheta a ω thetaStar Θ t / a) * Real.sin (ω * t) -
        ((8 * yStar + 4 * H * vartheta a ω thetaStar Θ t ^ 2) / a ^ 2 + 2 * H) *
          Real.cos (2 * ω * t) -
        (4 * H * vartheta a ω thetaStar Θ t / a) * Real.sin (3 * ω * t) +
        H * Real.cos (4 * ω * t) := by
  simp only [hessianDemodEstimate_def,
    staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t,
    ODE.hessianDemodulator_mul_ditheredQuadraticOutput ha]

/-- Single-period average of the gradient demodulation signal with frozen estimation error
$\vartheta(t) \equiv \vartheta_0$ over $\Pi = 2\pi/\omega$: $\hat{G}_{\mathrm{av}} = H\vartheta_0$
(`\eqref{eq:75}`). -/
theorem periodAverage_gradientDemodEstimate_eq {a ω : ℝ} (ha : a ≠ 0) (hω : ω ≠ 0)
    (yStar thetaStar H ϑ₀ : ℝ) {Θ : ℝ → ℝ} (hϑ : ∀ t, vartheta a ω thetaStar Θ t = ϑ₀) :
    Dynamics.periodAverage (ODE.ditherPeriod ω)
      (gradientDemodEstimate a ω (fun t ↦ staticMap yStar thetaStar H (Θ t))) = H * ϑ₀ := by
  have hfn : gradientDemodEstimate a ω (fun t ↦ staticMap yStar thetaStar H (Θ t)) =
      fun t ↦ ODE.gradientDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H ϑ₀ a ω t := by
    ext t
    simp only [gradientDemodEstimate_def,
      staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t, hϑ t]
  rw [hfn]
  exact ODE.periodAverage_gradientDemodulator_mul_ditheredQuadraticOutput ha hω yStar H ϑ₀

/-- Single-period average of the Hessian demodulation signal with frozen estimation error
$\vartheta(t) \equiv \vartheta_0$ over $\Pi = 2\pi/\omega$: $\hat{H}_{\mathrm{av}} = H$
(`\eqref{eq:75}`). -/
theorem periodAverage_hessianDemodEstimate_eq {a ω : ℝ} (ha : a ≠ 0) (hω : ω ≠ 0)
    (yStar thetaStar H ϑ₀ : ℝ) {Θ : ℝ → ℝ} (hϑ : ∀ t, vartheta a ω thetaStar Θ t = ϑ₀) :
    Dynamics.periodAverage (ODE.ditherPeriod ω)
      (hessianDemodEstimate a ω (fun t ↦ staticMap yStar thetaStar H (Θ t))) = H := by
  have hfn : hessianDemodEstimate a ω (fun t ↦ staticMap yStar thetaStar H (Θ t)) =
      fun t ↦ ODE.hessianDemodulator a ω t * ODE.ditheredQuadraticOutput yStar H ϑ₀ a ω t := by
    ext t
    simp only [hessianDemodEstimate_def,
      staticMap_eq_ditheredQuadraticOutput yStar thetaStar H a ω Θ t, hϑ t]
  rw [hfn]
  exact ODE.periodAverage_hessianDemodulator_mul_ditheredQuadraticOutput ha hω yStar H ϑ₀

/-! ### Section 3.1 & 3.3: Backstepping Kernel, Integration by Parts, and Filtered Controller -/

/-- Polynomial backstepping kernel $g(y) = \frac{D^2 - y^2}{2}$ (`\eqref{eq:32}`). -/
@[expose] def backsteppingG (D y : ℝ) : ℝ :=
  (D ^ 2 - y ^ 2) / 2

theorem backsteppingG_def (D : ℝ) :
    backsteppingG D = fun y ↦ (D ^ 2 - y ^ 2) / 2 := rfl

@[simp, grind =] theorem backsteppingG_apply (D y : ℝ) :
    backsteppingG D y = (D ^ 2 - y ^ 2) / 2 := rfl

/-- First derivative of $g(y)$: $g'(y) = -y$. -/
theorem hasDerivAt_backsteppingG (D y : ℝ) :
    HasDerivAt (backsteppingG D) (-y) y := by
  rw [backsteppingG_def]
  have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
    convert (hasDerivAt_id y).mul (hasDerivAt_id y) using 1
    · ext z; simp [sq]
    · simp [two_mul]
  exact (((hasDerivAt_const y (D ^ 2)).sub hp).div_const 2).congr_deriv (by ring)

theorem deriv_backsteppingG (D y : ℝ) :
    deriv (backsteppingG D) y = -y :=
  (hasDerivAt_backsteppingG D y).deriv

/-- Second derivative of $g(y)$: $g''(y) = -1$ (`\eqref{eq:42}`). -/
theorem hasDerivAt_deriv_backsteppingG (D y : ℝ) :
    HasDerivAt (deriv (backsteppingG D)) (-1) y := by
  have hfn : deriv (backsteppingG D) = fun z ↦ -z := funext (deriv_backsteppingG D)
  rw [hfn]
  exact (hasDerivAt_id y).neg

theorem deriv_deriv_backsteppingG (D y : ℝ) :
    deriv (deriv (backsteppingG D)) y = -1 :=
  (hasDerivAt_deriv_backsteppingG D y).deriv

/-- Neumann value $g'(0) = 0$ (`\eqref{eq:43}`). -/
theorem deriv_backsteppingG_zero (D : ℝ) :
    deriv (backsteppingG D) 0 = 0 := by
  rw [deriv_backsteppingG, neg_zero]

/-- Dirichlet endpoint value $g(D) = 0$ (`\eqref{eq:44}`). -/
theorem backsteppingG_self (D : ℝ) :
    backsteppingG D D = 0 := by
  rw [backsteppingG_apply, sub_self, zero_div]

/-- Right-endpoint derivative $g'(D) = -D$ (`\eqref{eq:33}`). -/
theorem deriv_backsteppingG_self (D : ℝ) :
    deriv (backsteppingG D) D = -D :=
  deriv_backsteppingG D D

/-- Repaired double integration-by-parts identity (`\eqref{eq:854}`):
under $\partial_t u(y, t) = \partial_{yy}\bar{\alpha}(y, t)$ on $[0, D]$,
$\partial_y\bar{\alpha}(0, t) = 0$, $\bar{\alpha}(D, t) = \hat{\theta}(t)$, and
$\vartheta(t) = \int_0^D \bar{\alpha}(y, t)\,dy - \Theta^\ast$,
$$\int_0^D g(y) \partial_t u(y, t)\,dy = D \hat{\theta}(t) - (\vartheta(t) + \Theta^\ast).$$ -/
theorem integral_backsteppingG_mul_dt_u {D t θHatVal ϑVal thetaStar : ℝ} (hD : 0 ≤ D)
    {αBar u : ℝ → ℝ → ℝ}
    (hWave : ∀ y ∈ Icc (0 : ℝ) D,
      deriv (fun s ↦ u y s) t = deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y)
    (hDeriv1 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun w ↦ αBar w t) (deriv (fun w ↦ αBar w t) y) y)
    (hDeriv2 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun z ↦ deriv (fun w ↦ αBar w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) y)
    (hCont2 : ContinuousOn
      (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) (Icc (0 : ℝ) D))
    (hNeumann : deriv (fun w ↦ αBar w t) 0 = 0)
    (hDirichlet : αBar D t = θHatVal)
    (hVartheta : ϑVal = (∫ y in (0 : ℝ)..D, αBar y t) - thetaStar) :
    ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t =
      D * θHatVal - (ϑVal + thetaStar) := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hCont1 : ContinuousOn (fun y ↦ deriv (fun w ↦ αBar w t) y) (Icc (0 : ℝ) D) := fun y hy ↦
    (hDeriv2 y hy).continuousAt.continuousWithinAt
  have hInt1 : IntervalIntegrable (fun y ↦ deriv (fun w ↦ αBar w t) y) volume 0 D :=
    (huIcc ▸ hCont1).intervalIntegrable
  have hInt2 : IntervalIntegrable
      (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) volume 0 D :=
    (huIcc ▸ hCont2).intervalIntegrable
  have hIntG' : IntervalIntegrable (deriv (backsteppingG D)) volume 0 D := by
    have hfn : deriv (backsteppingG D) = fun y ↦ -y := funext (deriv_backsteppingG D)
    rw [hfn]
    exact (by fun_prop : Continuous fun y : ℝ ↦ -y).intervalIntegrable 0 D
  have hCongr : ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t =
      ∫ y in (0 : ℝ)..D,
        backsteppingG D y * deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [hWave y (huIcc ▸ hy)]
  have hIBP1 : ∫ y in (0 : ℝ)..D,
      backsteppingG D y * deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y =
      backsteppingG D D * deriv (fun w ↦ αBar w t) D -
        backsteppingG D 0 * deriv (fun w ↦ αBar w t) 0 -
        ∫ y in (0 : ℝ)..D, deriv (backsteppingG D) y * deriv (fun w ↦ αBar w t) y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hasDerivAt_backsteppingG D y).congr_deriv (deriv_backsteppingG D y).symm)
      (fun y hy ↦ hDeriv2 y (huIcc ▸ hy)) hIntG' hInt2
  have hIBP2 : ∫ y in (0 : ℝ)..D, deriv (backsteppingG D) y * deriv (fun w ↦ αBar w t) y =
      deriv (backsteppingG D) D * αBar D t - deriv (backsteppingG D) 0 * αBar 0 t -
        ∫ y in (0 : ℝ)..D, (-1 : ℝ) * αBar y t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_deriv_backsteppingG D y)
      (fun y hy ↦ hDeriv1 y (huIcc ▸ hy)) intervalIntegrable_const hInt1
  have hNegInt : ∫ y in (0 : ℝ)..D, (-1 : ℝ) * αBar y t = -∫ y in (0 : ℝ)..D, αBar y t := by
    simp_rw [neg_one_mul]
    exact intervalIntegral.integral_neg
  rw [hCongr, hIBP1, backsteppingG_self, hNeumann, mul_zero, zero_mul, sub_self, zero_sub,
    hIBP2, deriv_backsteppingG_self, deriv_backsteppingG_zero, hDirichlet, hNegInt, hVartheta]
  ring

/-- Repaired double integration-by-parts identity written in terms of the distributed input
$\Theta(t)$ (`\eqref{eq:854}`):
$$\int_0^D g(y)\partial_t u(y, t)\,dy = D\hat{\theta}(t) - \Theta(t) + a\sin(\omega t).$$ -/
theorem integral_backsteppingG_mul_dt_u_eq_sub_input {D a ω thetaStar t : ℝ} (hD : 0 ≤ D)
    {αBar u : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hWave : ∀ y ∈ Icc (0 : ℝ) D,
      deriv (fun s ↦ u y s) t = deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y)
    (hDeriv1 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun w ↦ αBar w t) (deriv (fun w ↦ αBar w t) y) y)
    (hDeriv2 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun z ↦ deriv (fun w ↦ αBar w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) y)
    (hCont2 : ContinuousOn
      (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) (Icc (0 : ℝ) D))
    (hNeumann : deriv (fun w ↦ αBar w t) 0 = 0)
    (hDirichlet : αBar D t = thetaHat D a ω θ t)
    (hVartheta : vartheta a ω thetaStar Θ t = (∫ y in (0 : ℝ)..D, αBar y t) - thetaStar) :
    ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t =
      D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t := by
  have hd := vartheta_add_dither_eq a ω thetaStar Θ t
  rw [integral_backsteppingG_mul_dt_u hD hWave hDeriv1 hDeriv2 hCont2 hNeumann hDirichlet hVartheta]
  linarith

/-- Backstepping finite-dimensional transformed state
$Z(t) = \vartheta(t) - g'(D) c_0 \int_0^D u(y, t)\,dy + \int_0^D g(y) \partial_t u(y, t)\,dy$
(`\eqref{eq:31}`). -/
@[expose] def backsteppingZ (D c₀ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ϑ t - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
    ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t

theorem backsteppingZ_def (D c₀ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    backsteppingZ D c₀ ϑ u = fun t ↦
      ϑ t - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t := rfl

@[simp, grind =] theorem backsteppingZ_apply (D c₀ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingZ D c₀ ϑ u t =
      ϑ t - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) +
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t := rfl

/-- Ideal (unfiltered) backstepping boundary control law
$U(t) = \overline{K} Z(t) - c_0 \int_0^D \partial_t u(y, t)\,dy$
(`\eqref{eq:30}`–`\eqref{eq:31}`). -/
@[expose] def idealControlLaw (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  KBar * backsteppingZ D c₀ ϑ u t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t

theorem idealControlLaw_def (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    idealControlLaw D c₀ KBar ϑ u = fun t ↦
      KBar * backsteppingZ D c₀ ϑ u t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := rfl

@[simp, grind =] theorem idealControlLaw_apply (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (t : ℝ) :
    idealControlLaw D c₀ KBar ϑ u t =
      KBar * backsteppingZ D c₀ ϑ u t - c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := rfl

/-- Averaged boundary control law $U_{\mathrm{av}}(t)$ (`\eqref{eq:75..}`). -/
@[expose] def averagedControlLaw (D c₀ K : ℝ) (gHatAv hHatAv : ℝ → ℝ)
    (uAv : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  K * gHatAv t + K * hHatAv t *
    (-deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uAv y t) +
      ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ uAv y s) t) -
    c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ uAv y s) t

theorem averagedControlLaw_def (D c₀ K : ℝ) (gHatAv hHatAv : ℝ → ℝ) (uAv : ℝ → ℝ → ℝ) :
    averagedControlLaw D c₀ K gHatAv hHatAv uAv = fun t ↦
      K * gHatAv t + K * hHatAv t *
        (-deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uAv y t) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ uAv y s) t) -
        c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ uAv y s) t := rfl

@[simp, grind =] theorem averagedControlLaw_apply (D c₀ K : ℝ) (gHatAv hHatAv : ℝ → ℝ)
    (uAv : ℝ → ℝ → ℝ) (t : ℝ) :
    averagedControlLaw D c₀ K gHatAv hHatAv uAv t =
      K * gHatAv t + K * hHatAv t *
        (-deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uAv y t) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ uAv y s) t) -
        c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ uAv y s) t := rfl

/-- Substituting the period-averaged demodulators
$\hat{G}_{\mathrm{av}}(t) = H\vartheta_{\mathrm{av}}(t)$ and $\hat{H}_{\mathrm{av}}(t) = H$
(`\eqref{eq:75}`) reduces `averagedControlLaw` to `idealControlLaw` with gain
$\overline{K} = K H$ (`\eqref{eq:88.}`). -/
theorem averagedControlLaw_eq_idealControlLaw (D c₀ K H : ℝ) (ϑAv : ℝ → ℝ)
    (uAv : ℝ → ℝ → ℝ) (t : ℝ) :
    averagedControlLaw D c₀ K (fun s ↦ H * ϑAv s) (fun _ ↦ H) uAv t =
      idealControlLaw D c₀ (K * H) ϑAv uAv t := by
  simp only [averagedControlLaw_apply, idealControlLaw_apply, backsteppingZ_apply]
  ring

/-- Repaired unfiltered implementable control signal $U_{\mathrm{imp}}(t)$ obtained by
substituting `\eqref{eq:854}` (repaired sign $+D\hat{\theta}(t)$) into `\eqref{eq:75..}`
(`\eqref{filteredcontrolreal2026}`). -/
@[expose] def implementableControlTarget (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let y := staticMap yStar thetaStar H (Θ t)
  K * (ODE.gradientDemodulator a ω t * y) +
    K * (ODE.hessianDemodulator a ω t * y) *
      (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
        D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) -
    c₀ * ∫ y' in (0 : ℝ)..D, deriv (fun s ↦ u y' s) t

theorem implementableControlTarget_def (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u = fun t ↦
      let y := staticMap yStar thetaStar H (Θ t)
      K * (ODE.gradientDemodulator a ω t * y) +
        K * (ODE.hessianDemodulator a ω t * y) *
          (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
            D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) -
        c₀ * ∫ y' in (0 : ℝ)..D, deriv (fun s ↦ u y' s) t := rfl

@[simp, grind =] theorem implementableControlTarget_apply (D a ω c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t =
      let y := staticMap yStar thetaStar H (Θ t)
      K * (ODE.gradientDemodulator a ω t * y) +
        K * (ODE.hessianDemodulator a ω t * y) *
          (-deriv (backsteppingG D) D * c₀ * (∫ y' in (0 : ℝ)..D, u y' t) +
            D * thetaHat D a ω θ t - Θ t + ODE.sinusoidalDither a ω t) -
        c₀ * ∫ y' in (0 : ℝ)..D, deriv (fun s ↦ u y' s) t := rfl

/-- Under the double integration-by-parts identity (`\eqref{eq:854}`), `implementableControlTarget`
matches `averagedControlLaw` evaluated on the instantaneous demodulation signals
`\eqref{eq:12}`–`\eqref{eq:13}`. -/
theorem implementableControlTarget_eq_averagedControlLaw
    {D a ω c₀ K yStar thetaStar H t : ℝ} (hD : 0 ≤ D)
    {αBar u : ℝ → ℝ → ℝ} {θ Θ : ℝ → ℝ}
    (hWave : ∀ y ∈ Icc (0 : ℝ) D,
      deriv (fun s ↦ u y s) t = deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y)
    (hDeriv1 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun w ↦ αBar w t) (deriv (fun w ↦ αBar w t) y) y)
    (hDeriv2 : ∀ y ∈ Icc (0 : ℝ) D,
      HasDerivAt (fun z ↦ deriv (fun w ↦ αBar w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) y)
    (hCont2 : ContinuousOn
      (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ αBar w t) z) y) (Icc (0 : ℝ) D))
    (hNeumann : deriv (fun w ↦ αBar w t) 0 = 0)
    (hDirichlet : αBar D t = thetaHat D a ω θ t)
    (hVartheta : vartheta a ω thetaStar Θ t = (∫ y in (0 : ℝ)..D, αBar y t) - thetaStar) :
    implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t =
      averagedControlLaw D c₀ K
        (gradientDemodEstimate a ω (fun s ↦ staticMap yStar thetaStar H (Θ s)))
        (hessianDemodEstimate a ω (fun s ↦ staticMap yStar thetaStar H (Θ s))) u t := by
  have hibp := integral_backsteppingG_mul_dt_u_eq_sub_input (a := a) (ω := ω)
    (thetaStar := thetaStar) hD hWave hDeriv1 hDeriv2 hCont2 hNeumann hDirichlet hVartheta
  rw [implementableControlTarget_apply, averagedControlLaw_apply, gradientDemodEstimate_def,
    hessianDemodEstimate_def, hibp]
  ring

/-- Low-pass filtered implementable boundary controller (`\eqref{filteredcontrolreal2026}`):
$\dot{U}(t) = -c U(t) + c U_{\mathrm{imp}}(t)$ for all $t \ge 0$. -/
@[expose] def IsImplementableFilteredController (D a ω c c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, HasDerivAt U
    (-c * U t + c * implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t

theorem isImplementableFilteredController_def (D a ω c c₀ K yStar thetaStar H : ℝ)
    (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsImplementableFilteredController D a ω c c₀ K yStar thetaStar H θ Θ u U =
      ∀ t ≥ 0, HasDerivAt U
        (-c * U t + c * implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t := rfl

@[simp, grind =] theorem isImplementableFilteredController_iff
    (D a ω c c₀ K yStar thetaStar H : ℝ) (θ Θ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsImplementableFilteredController D a ω c c₀ K yStar thetaStar H θ Θ u U ↔
      ∀ t ≥ 0, HasDerivAt U
        (-c * U t + c * implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t :=
  Iff.rfl

/-- Closed-loop boundary dynamics `\eqref{eq:23_2}` obtained by coupling the distributed error
system `\eqref{eq:20}`–`\eqref{eq:23}` with the filtered controller
`\eqref{filteredcontrolreal2026}`. -/
theorem closedLoopFilteredBoundary_hasDerivAt {D a ω c c₀ K yStar thetaStar H : ℝ}
    {ϑ θ Θ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u U)
    (hCtrl : IsImplementableFilteredController D a ω c c₀ K yStar thetaStar H θ Θ u U)
    {t : ℝ} (ht : 0 ≤ t) (hBoundary : ∀ᶠ s in 𝓝 t, u D s = U s) :
    HasDerivAt (fun s ↦ u D s)
      (-c * u D t + c * implementableControlTarget D a ω c₀ K yStar thetaStar H θ Θ u t) t := by
  rw [hSys.dirichlet_D t ht]
  exact (hCtrl t ht).congr_of_eventuallyEq hBoundary

end

end Papers.arxiv_2601_02607
