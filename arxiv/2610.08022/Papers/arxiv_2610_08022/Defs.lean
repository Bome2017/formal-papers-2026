module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther D. Gutiérrez, Alexander López, R. K.
   Singh, Sébastien Fumeron, Malte Henkel, Trifce Sandev, "Heterogeneous diffusion with
   recruitment and mortality", arXiv:2610.08022 (v1), https://arxiv.org/abs/2610.08022v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Heterogeneous Diffusion with Recruitment and Mortality

Definitions and elementary algebraic, limiting, and monotonicity identities for the
one-dimensional heterogeneous diffusion process (HDP) with power-law diffusivity
`D(x) = D_α |x|^α` (`α < 2`), independent recruitment rate `λ`, and mortality rate `μ`.

## Main declarations

* `realSgn`, `anomExponent`, `diffCoeff`, `effCoord`, `effCoordInv`, `effDist`: sign function,
  anomalous diffusion exponent `p = 2 / (2 - α)`, position-dependent diffusivity, effective
  Brownian coordinate, and effective distance `Δy`.
* `freePropagator`, `rmPropagator`, `totalMass`, `normPropagator`: free Stratonovich HDP
  propagator `P₀(x, t)`, recruitment-mortality propagator `P(x, t)`, total mass `N(t)`, and
  normalized density `P_N(x, t)`.
* `freeMsdAtZero`, `freeMsd`, `rmMsdAtZero`, `rmMsd`, `stationaryDensity`, `stationaryMsd`:
  mean squared displacements, stationary profile `P_st(x)`, and saturated MSD.
* `transitionPhase`, `transitionRateFn`: phase function and large-deviation rate function
  governing the dynamical transition to the stationary state.
* `brownianPropagator`, `absorbingPropagator`, `freeSurvival`, `freeFptDensity`,
  `mortalSurvival`, `mortalArrivalProb`, `drmSurvival`, `drmFptDensity`, `effectiveDecayRate`,
  `drmMfpt`: first-passage propagators, survival probabilities, arrival probability `P_μ`,
  effective decay rate `λ_eff`, and mean first-passage time `<T>`.
* `trapezoidRecruitmentIntegral`, `trapezoidDrmSurvival`: trapezoidal quadrature approximations
  for the cumulative recruitment integral and full survival probability.

## Source correspondence

* Section 2: Eqs. (2) and (5).
* Section 3 & Appendix A: Eq. (7) and Appendix A.1.
* Section 4 & Appendix B: Eqs. (13)–(26) and (75)–(103).

## Formalization Notes

* `freeSurvival` and `mortalSurvival` are defined as `1` for `t ≤ 0` (matching `P(T > 0) = 1`
  and the `t → 0⁺` right-limit) rather than evaluating `1 / 0 = 0` at `t = 0`.
-/

public section

namespace Papers.arxiv_2610_08022

open MeasureTheory Set Filter Topology

/-- Real sign function `sgn(x) ∈ {-1, 0, 1}`. -/
@[expose]
noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem realSgn_def (x : ℝ) :
    realSgn x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- Anomalous diffusion exponent `p = 2 / (2 - α)` for heterogeneity exponent `α < 2`. -/
@[expose]
noncomputable def anomExponent (α : ℝ) : ℝ :=
  2 / (2 - α)

theorem anomExponent_def (α : ℝ) : anomExponent α = 2 / (2 - α) := rfl

/-- Position-dependent diffusion coefficient `D(x) = D_α |x|^α`. -/
@[expose]
noncomputable def diffCoeff (Dα α x : ℝ) : ℝ :=
  Dα * |x| ^ α

theorem diffCoeff_def (Dα α x : ℝ) : diffCoeff Dα α x = Dα * |x| ^ α := rfl

/-- Effective Brownian coordinate `y(x) = p sgn(x) |x|^(1/p)` with `p = 2 / (2 - α)`. -/
@[expose]
noncomputable def effCoord (α x : ℝ) : ℝ :=
  anomExponent α * realSgn x * |x| ^ (1 / anomExponent α)

theorem effCoord_def (α x : ℝ) :
    effCoord α x = anomExponent α * realSgn x * |x| ^ (1 / anomExponent α) := rfl

/-- Inverse coordinate map `x(y) = sgn(y) (|y| / p)^p`. -/
@[expose]
noncomputable def effCoordInv (α y : ℝ) : ℝ :=
  realSgn y * (|y| / anomExponent α) ^ anomExponent α

theorem effCoordInv_def (α y : ℝ) :
    effCoordInv α y = realSgn y * (|y| / anomExponent α) ^ anomExponent α := rfl

/-- Effective heterogeneous diffusion distance `Δy(x₀, L, α) = |y(L) - y(x₀)|`. -/
@[expose]
noncomputable def effDist (α x₀ L : ℝ) : ℝ :=
  |effCoord α L - effCoord α x₀|

theorem effDist_def (α x₀ L : ℝ) : effDist α x₀ L = |effCoord α L - effCoord α x₀| := rfl

/-- Free Stratonovich HDP propagator `P₀(x, t)` started at `x₀` without recruitment/mortality. -/
@[expose]
noncomputable def freePropagator (Dα α x₀ x t : ℝ) : ℝ :=
  let p := anomExponent α
  |x| ^ (1 / p - 1) / Real.sqrt (4 * Real.pi * Dα * t) *
    Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t))

theorem freePropagator_def (Dα α x₀ x t : ℝ) :
    freePropagator Dα α x₀ x t =
      |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Real.pi * Dα * t) *
        Real.exp (-((effCoord α x - effCoord α x₀) ^ 2) / (4 * Dα * t)) := rfl

/-- Renewal propagator `P(x, t)` of the HDP with recruitment rate `λ` at `x₀` and mortality `μ`. -/
@[expose]
noncomputable def rmPropagator (Dα α lam mu x₀ x t : ℝ) : ℝ :=
  Real.exp (-mu * t) * freePropagator Dα α x₀ x t +
    lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t'

theorem rmPropagator_def (Dα α lam mu x₀ x t : ℝ) :
    rmPropagator Dα α lam mu x₀ x t =
      Real.exp (-mu * t) * freePropagator Dα α x₀ x t +
        lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freePropagator Dα α x₀ x t' := rfl

/-- Total particle mass `N(t) = e^(-μ t) + λ ∫₀ᵗ e^(-μ t') dt'`. -/
@[expose]
noncomputable def totalMass (lam mu t : ℝ) : ℝ :=
  Real.exp (-mu * t) + lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t')

theorem totalMass_def (lam mu t : ℝ) :
    totalMass lam mu t =
      Real.exp (-mu * t) + lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') := rfl

/-- Normalized probability density `P_N(x, t) = P(x, t) / N(t)`. -/
@[expose]
noncomputable def normPropagator (Dα α lam mu x₀ x t : ℝ) : ℝ :=
  rmPropagator Dα α lam mu x₀ x t / totalMass lam mu t

theorem normPropagator_def (Dα α lam mu x₀ x t : ℝ) :
    normPropagator Dα α lam mu x₀ x t =
      rmPropagator Dα α lam mu x₀ x t / totalMass lam mu t := rfl

/-- Mean squared displacement `<x²(t)>₀` of the free HDP started at `x₀ = 0`. -/
@[expose]
noncomputable def freeMsdAtZero (Dα α t : ℝ) : ℝ :=
  let p := anomExponent α
  Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p)) * t ^ p

theorem freeMsdAtZero_def (Dα α t : ℝ) :
    freeMsdAtZero Dα α t =
      Real.Gamma (1 + 2 * anomExponent α) / anomExponent α ^ (2 * anomExponent α) *
        (Dα ^ anomExponent α / Real.Gamma (1 + anomExponent α)) * t ^ anomExponent α := rfl

/-- Mean squared displacement `<x²(t)>₀` of the free HDP started at arbitrary `x₀`. -/
@[expose]
noncomputable def freeMsd (Dα α x₀ t : ℝ) : ℝ :=
  let p := anomExponent α
  let arg : ℝ := -(p ^ 2 * Real.rpow |x₀| (2 / p) / (4 * Dα * t))
  freeMsdAtZero Dα α t * (Complex.kummerM (-p) (1 / 2) arg).re

theorem freeMsd_def (Dα α x₀ t : ℝ) :
    freeMsd Dα α x₀ t =
      freeMsdAtZero Dα α t *
        (Complex.kummerM (-anomExponent α) (1 / 2)
          ((-(anomExponent α ^ 2 * Real.rpow |x₀| (2 / anomExponent α) /
            (4 * Dα * t)) : ℝ) : ℂ)).re :=
  rfl

/-- Mean squared displacement `<x²(t)>` with recruitment and mortality started at `x₀ = 0`. -/
@[expose]
noncomputable def rmMsdAtZero (Dα α lam mu t : ℝ) : ℝ :=
  let p := anomExponent α
  (1 / totalMass lam mu t) *
    (Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))) *
    (Real.exp (-mu * t) * t ^ p +
      lam * (TauCeti.lowerIncompleteGamma (p + 1) (mu * t) / mu ^ (p + 1)))

theorem rmMsdAtZero_def (Dα α lam mu t : ℝ) :
    rmMsdAtZero Dα α lam mu t =
      (1 / totalMass lam mu t) *
        (Real.Gamma (1 + 2 * anomExponent α) / anomExponent α ^ (2 * anomExponent α) *
          (Dα ^ anomExponent α / Real.Gamma (1 + anomExponent α))) *
        (Real.exp (-mu * t) * t ^ anomExponent α +
          lam * (TauCeti.lowerIncompleteGamma (anomExponent α + 1) (mu * t) /
            mu ^ (anomExponent α + 1))) := rfl

/-- Mean squared displacement `<x²(t)>` with recruitment and mortality for arbitrary `x₀`. -/
@[expose]
noncomputable def rmMsd (Dα α lam mu x₀ t : ℝ) : ℝ :=
  (1 / totalMass lam mu t) *
    (Real.exp (-mu * t) * freeMsd Dα α x₀ t +
      lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α x₀ t')

theorem rmMsd_def (Dα α lam mu x₀ t : ℝ) :
    rmMsd Dα α lam mu x₀ t =
      (1 / totalMass lam mu t) *
        (Real.exp (-mu * t) * freeMsd Dα α x₀ t +
          lam * ∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α x₀ t') := rfl

/-- Long-time non-equilibrium stationary profile `P_st(x)`. -/
@[expose]
noncomputable def stationaryDensity (Dα α lam mu x₀ x : ℝ) : ℝ :=
  let p := anomExponent α
  lam * |x| ^ (1 / p - 1) / Real.sqrt (4 * Dα * mu) *
    Real.exp (-effDist α x₀ x * Real.sqrt (mu / Dα))

theorem stationaryDensity_def (Dα α lam mu x₀ x : ℝ) :
    stationaryDensity Dα α lam mu x₀ x =
      lam * |x| ^ (1 / anomExponent α - 1) / Real.sqrt (4 * Dα * mu) *
        Real.exp (-effDist α x₀ x * Real.sqrt (mu / Dα)) := rfl

/-- Saturated long-time mean squared displacement `<x²>_st`. -/
@[expose]
noncomputable def stationaryMsd (Dα α mu : ℝ) : ℝ :=
  let p := anomExponent α
  Real.Gamma (1 + 2 * p) * Dα ^ p / (mu ^ p * p ^ (2 * p))

theorem stationaryMsd_def (Dα α mu : ℝ) :
    stationaryMsd Dα α mu =
      Real.Gamma (1 + 2 * anomExponent α) * Dα ^ anomExponent α /
        (mu ^ anomExponent α * anomExponent α ^ (2 * anomExponent α)) := rfl

/-- Rescaled Laplace phase `Φ(τ, w) = μ τ + p² w² / (4 D_α τ)` for the stationary transition. -/
@[expose]
noncomputable def transitionPhase (Dα α mu tau w : ℝ) : ℝ :=
  mu * tau + anomExponent α ^ 2 * w ^ 2 / (4 * Dα * tau)

theorem transitionPhase_def (Dα α mu tau w : ℝ) :
    transitionPhase Dα α mu tau w =
      mu * tau + anomExponent α ^ 2 * w ^ 2 / (4 * Dα * tau) := rfl

/-- Large-deviation rate function `I(w)` characterizing the transient-to-stationary transition. -/
@[expose]
noncomputable def transitionRateFn (Dα α mu w : ℝ) : ℝ :=
  let p := anomExponent α
  if w ≤ Real.sqrt (4 * Dα * mu) / p then
    p * Real.sqrt (mu / Dα) * w
  else
    mu + p ^ 2 / (4 * Dα) * w ^ 2

theorem transitionRateFn_def (Dα α mu w : ℝ) :
    transitionRateFn Dα α mu w =
      if w ≤ Real.sqrt (4 * Dα * mu) / anomExponent α then
        anomExponent α * Real.sqrt (mu / Dα) * w
      else
        mu + anomExponent α ^ 2 / (4 * Dα) * w ^ 2 := rfl

/-- Free Brownian propagator `Π₀(y, t | y₀)` in the effective coordinate `y`. -/
@[expose]
noncomputable def brownianPropagator (Dα y₀ y t : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.pi * Dα * t) * Real.exp (-((y - y₀) ^ 2) / (4 * Dα * t))

theorem brownianPropagator_def (Dα y₀ y t : ℝ) :
    brownianPropagator Dα y₀ y t =
      1 / Real.sqrt (4 * Real.pi * Dα * t) * Real.exp (-((y - y₀) ^ 2) / (4 * Dα * t)) := rfl

/-- Method-of-images absorbing propagator `Π₀^(a)(y, t | y₀)` with absorbing boundary at `y_L`. -/
@[expose]
noncomputable def absorbingPropagator (Dα y₀ yL y t : ℝ) : ℝ :=
  brownianPropagator Dα y₀ y t - brownianPropagator Dα (2 * yL - y₀) y t

theorem absorbingPropagator_def (Dα y₀ yL y t : ℝ) :
    absorbingPropagator Dα y₀ yL y t =
      brownianPropagator Dα y₀ y t - brownianPropagator Dα (2 * yL - y₀) y t := rfl

/-- Free HDP survival probability `S₀(t) = erf(Δy / √(4 D_α t))` (with `S₀(t) = 1` for
`t ≤ 0`). -/
@[expose]
noncomputable def freeSurvival (Dα dy t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else TauCeti.Real.erf (dy / Real.sqrt (4 * Dα * t))

theorem freeSurvival_def (Dα dy t : ℝ) :
    freeSurvival Dα dy t =
      if t ≤ 0 then 1 else TauCeti.Real.erf (dy / Real.sqrt (4 * Dα * t)) := rfl

@[simp]
theorem freeSurvival_of_nonpos (Dα dy : ℝ) {t : ℝ} (ht : t ≤ 0) :
    freeSurvival Dα dy t = 1 :=
  ite_eq_left ht

theorem freeSurvival_of_pos (Dα dy : ℝ) {t : ℝ} (ht : 0 < t) :
    freeSurvival Dα dy t = TauCeti.Real.erf (dy / Real.sqrt (4 * Dα * t)) :=
  ite_eq_right (not_le.mpr ht)

/-- Free HDP first-passage time density `f₀(t) = Δy / √(4 π D_α t³) exp(-Δy² / (4 D_α t))`. -/
@[expose]
noncomputable def freeFptDensity (Dα dy t : ℝ) : ℝ :=
  dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-(dy ^ 2) / (4 * Dα * t))

theorem freeFptDensity_def (Dα dy t : ℝ) :
    freeFptDensity Dα dy t =
      dy / Real.sqrt (4 * Real.pi * Dα * t ^ 3) * Real.exp (-(dy ^ 2) / (4 * Dα * t)) := rfl

/-- Exact closed-form single-trajectory mortal survival probability `S_μ(t)` (with `S_μ(t) = 1`
for `t ≤ 0`). -/
@[expose]
noncomputable def mortalSurvival (Dα mu dy t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else
    1 -
      (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
        TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) -
      (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
        TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t))

theorem mortalSurvival_def (Dα mu dy t : ℝ) :
    mortalSurvival Dα mu dy t =
      if t ≤ 0 then 1 else
        1 -
          (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
            TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) -
          (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
            TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)) := rfl

@[simp]
theorem mortalSurvival_of_nonpos (Dα mu dy : ℝ) {t : ℝ} (ht : t ≤ 0) :
    mortalSurvival Dα mu dy t = 1 :=
  ite_eq_left ht

theorem mortalSurvival_of_pos (Dα mu dy : ℝ) {t : ℝ} (ht : 0 < t) :
    mortalSurvival Dα mu dy t =
      1 -
        (1 / 2) * Real.exp (-dy * Real.sqrt (mu / Dα)) *
          TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) - Real.sqrt (mu * t)) -
        (1 / 2) * Real.exp (dy * Real.sqrt (mu / Dα)) *
          TauCeti.Real.erfc (dy / Real.sqrt (4 * Dα * t) + Real.sqrt (mu * t)) :=
  ite_eq_right (not_le.mpr ht)

/-- Single-trajectory arrival probability before mortality `P_μ = exp(-Δy √(μ / D_α))`. -/
@[expose]
noncomputable def mortalArrivalProb (Dα mu dy : ℝ) : ℝ :=
  Real.exp (-dy * Real.sqrt (mu / Dα))

theorem mortalArrivalProb_def (Dα mu dy : ℝ) :
    mortalArrivalProb Dα mu dy = Real.exp (-dy * Real.sqrt (mu / Dα)) := rfl

/-- Full recruitment-mortality survival probability `S_{λ,μ}(t)`. -/
@[expose]
noncomputable def drmSurvival (Dα lam mu dy t : ℝ) : ℝ :=
  mortalSurvival Dα mu dy t *
    Real.exp (-lam * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t'))

theorem drmSurvival_def (Dα lam mu dy t : ℝ) :
    drmSurvival Dα lam mu dy t =
      mortalSurvival Dα mu dy t *
        Real.exp (-lam * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) := rfl

/-- First-passage time density `f_{λ,μ}(t) = -d S_{λ,μ}(t) / dt` of the full process. -/
@[expose]
noncomputable def drmFptDensity (Dα lam mu dy t : ℝ) : ℝ :=
  (Real.exp (-mu * t) * freeFptDensity Dα dy t +
      lam * mortalSurvival Dα mu dy t * (1 - mortalSurvival Dα mu dy t)) *
    Real.exp (-lam * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t'))

theorem drmFptDensity_def (Dα lam mu dy t : ℝ) :
    drmFptDensity Dα lam mu dy t =
      (Real.exp (-mu * t) * freeFptDensity Dα dy t +
          lam * mortalSurvival Dα mu dy t * (1 - mortalSurvival Dα mu dy t)) *
        Real.exp (-lam * ∫ t' in (0 : ℝ)..t, (1 - mortalSurvival Dα mu dy t')) := rfl

/-- Effective long-time exponential decay rate `λ_eff = λ P_μ`. -/
@[expose]
noncomputable def effectiveDecayRate (Dα lam mu dy : ℝ) : ℝ :=
  lam * mortalArrivalProb Dα mu dy

theorem effectiveDecayRate_def (Dα lam mu dy : ℝ) :
    effectiveDecayRate Dα lam mu dy = lam * mortalArrivalProb Dα mu dy := rfl

/-- Mean first-passage time `<T> = ∫₀^∞ S_{λ,μ}(t) dt`. -/
@[expose]
noncomputable def drmMfpt (Dα lam mu dy : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), drmSurvival Dα lam mu dy t

theorem drmMfpt_def (Dα lam mu dy : ℝ) :
    drmMfpt Dα lam mu dy = ∫ t in Ioi (0 : ℝ), drmSurvival Dα lam mu dy t := rfl

/-- Trapezoidal rule approximation `I_μ(t_n)` for `∫₀^{t_n} (1 - S_μ(t')) dt'`. -/
@[expose]
noncomputable def trapezoidRecruitmentIntegral (Dα mu dy : ℝ) (grid : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    (((1 - mortalSurvival Dα mu dy (grid j)) +
        (1 - mortalSurvival Dα mu dy (grid (j - 1)))) / 2) *
      (grid j - grid (j - 1))

theorem trapezoidRecruitmentIntegral_def (Dα mu dy : ℝ) (grid : ℕ → ℝ) (n : ℕ) :
    trapezoidRecruitmentIntegral Dα mu dy grid n =
      ∑ j ∈ Finset.Icc 1 n,
        (((1 - mortalSurvival Dα mu dy (grid j)) +
            (1 - mortalSurvival Dα mu dy (grid (j - 1)))) / 2) *
          (grid j - grid (j - 1)) := rfl

/-- Numerical approximation `S_μ(t_n) exp(-λ I_μ(t_n))` to the full survival probability. -/
@[expose]
noncomputable def trapezoidDrmSurvival (Dα lam mu dy : ℝ) (grid : ℕ → ℝ) (n : ℕ) : ℝ :=
  mortalSurvival Dα mu dy (grid n) *
    Real.exp (-lam * trapezoidRecruitmentIntegral Dα mu dy grid n)

theorem trapezoidDrmSurvival_def (Dα lam mu dy : ℝ) (grid : ℕ → ℝ) (n : ℕ) :
    trapezoidDrmSurvival Dα lam mu dy grid n =
      mortalSurvival Dα mu dy (grid n) *
        Real.exp (-lam * trapezoidRecruitmentIntegral Dα mu dy grid n) := rfl

/-! ### Elementary algebraic, coordinate, and limiting identities -/

@[simp]
theorem realSgn_zero : realSgn 0 = 0 := by
  simp [realSgn_def]

theorem realSgn_of_pos {x : ℝ} (hx : 0 < x) : realSgn x = 1 := by
  simp [realSgn_def, hx]

theorem realSgn_of_neg {x : ℝ} (hx : x < 0) : realSgn x = -1 := by
  rw [realSgn_def]
  split_ifs <;> linarith

theorem realSgn_neg (x : ℝ) : realSgn (-x) = -realSgn x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSgn_of_neg hx, realSgn_of_pos (neg_pos.mpr hx)]; ring
  · simp
  · rw [realSgn_of_pos hx, realSgn_of_neg (neg_lt_zero.mpr hx)]

/-- Positivity of `p = 2 / (2 - α)` for `α < 2`. -/
theorem anomExponent_pos {α : ℝ} (hα : α < 2) : 0 < anomExponent α := by
  rw [anomExponent_def]
  exact div_pos two_pos (sub_pos.mpr hα)

/-- Normal diffusion exponent `p = 1` at `α = 0`. -/
@[simp]
theorem anomExponent_zero : anomExponent 0 = 1 := by
  norm_num [anomExponent_def]

/-- Ballistic exponent `p = 2` at `α = 1`. -/
@[simp]
theorem anomExponent_one : anomExponent 1 = 2 := by
  norm_num [anomExponent_def]

/-- Reciprocal exponent identity `1 / p = (2 - α) / 2`. -/
theorem one_div_anomExponent (α : ℝ) : 1 / anomExponent α = (2 - α) / 2 := by
  rw [anomExponent_def, one_div_div]

/-- Effective coordinate vanishes at the origin. -/
@[simp]
theorem effCoord_zero (α : ℝ) : effCoord α 0 = 0 := by
  simp [effCoord_def]

/-- Inverse effective coordinate vanishes at the origin. -/
@[simp]
theorem effCoordInv_zero (α : ℝ) : effCoordInv α 0 = 0 := by
  simp [effCoordInv_def]

/-- Odd symmetry `y(-x) = -y(x)` of the effective coordinate. -/
theorem effCoord_neg (α x : ℝ) : effCoord α (-x) = -effCoord α x := by
  simp only [effCoord_def, realSgn_neg, abs_neg]
  ring

/-- Left inverse `effCoordInv α (effCoord α x) = x` for `α < 2`. -/
theorem effCoordInv_effCoord {α : ℝ} (hα : α < 2) (x : ℝ) :
    effCoordInv α (effCoord α x) = x := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsign : realSgn x = -1 := realSgn_of_neg hx
    have habs : |x| = -x := abs_of_neg hx
    have hpow : 0 < (-x) ^ (1 / anomExponent α) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
    have hy : effCoord α x < 0 := by
      rw [effCoord_def, hsign, habs]
      nlinarith
    rw [effCoordInv_def, realSgn_of_neg hy, abs_of_neg hy, effCoord_def, hsign, habs]
    have hdiv : -(anomExponent α * -1 * (-x) ^ (1 / anomExponent α)) / anomExponent α =
        (-x) ^ (1 / anomExponent α) := by
      field_simp [hp.ne']
    rw [hdiv, ← Real.rpow_mul (neg_nonneg.mpr hx.le), one_div_mul_cancel hp.ne', Real.rpow_one]
    ring
  · simp
  · have hsign : realSgn x = 1 := realSgn_of_pos hx
    have habs : |x| = x := abs_of_pos hx
    have hpow : 0 < x ^ (1 / anomExponent α) := Real.rpow_pos_of_pos hx _
    have hy : 0 < effCoord α x := by
      rw [effCoord_def, hsign, habs]
      positivity
    rw [effCoordInv_def, realSgn_of_pos hy, abs_of_pos hy, effCoord_def, hsign, habs]
    have hdiv : anomExponent α * 1 * x ^ (1 / anomExponent α) / anomExponent α =
        x ^ (1 / anomExponent α) := by
      field_simp [hp.ne']
    rw [hdiv, ← Real.rpow_mul hx.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    ring

/-- Right inverse `effCoord α (effCoordInv α y) = y` for `α < 2`. -/
theorem effCoord_effCoordInv {α : ℝ} (hα : α < 2) (y : ℝ) :
    effCoord α (effCoordInv α y) = y := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hsign : realSgn y = -1 := realSgn_of_neg hy
    have habs : |y| = -y := abs_of_neg hy
    have hpow : 0 < (-y / anomExponent α) ^ anomExponent α :=
      Real.rpow_pos_of_pos (div_pos (neg_pos.mpr hy) hp) _
    have hx : effCoordInv α y < 0 := by
      rw [effCoordInv_def, hsign, habs]
      nlinarith
    rw [effCoord_def, realSgn_of_neg hx, abs_of_neg hx, effCoordInv_def, hsign, habs]
    have hneg : -(-1 * (-y / anomExponent α) ^ anomExponent α) =
        (-y / anomExponent α) ^ anomExponent α := by ring
    rw [hneg, ← Real.rpow_mul (div_nonneg (neg_nonneg.mpr hy.le) hp.le),
      mul_one_div_cancel hp.ne', Real.rpow_one]
    field_simp [hp.ne']
  · simp
  · have hsign : realSgn y = 1 := realSgn_of_pos hy
    have habs : |y| = y := abs_of_pos hy
    have hpow : 0 < (y / anomExponent α) ^ anomExponent α :=
      Real.rpow_pos_of_pos (div_pos hy hp) _
    have hx : 0 < effCoordInv α y := by
      rw [effCoordInv_def, hsign, habs]
      positivity
    rw [effCoord_def, realSgn_of_pos hx, abs_of_pos hx, effCoordInv_def, hsign, habs]
    have hone : 1 * (y / anomExponent α) ^ anomExponent α =
        (y / anomExponent α) ^ anomExponent α := one_mul _
    rw [hone, ← Real.rpow_mul (div_nonneg hy.le hp.le),
      mul_one_div_cancel hp.ne', Real.rpow_one]
    field_simp [hp.ne']

/-- Effective distance on the positive half-axis `0 < x₀ ≤ L`. -/
theorem effDist_pos_axis {α x₀ L : ℝ} (hα : α < 2) (hx₀ : 0 < x₀) (hL : x₀ ≤ L) :
    effDist α x₀ L =
      (2 / (2 - α)) * (L ^ ((2 - α) / 2) - x₀ ^ ((2 - α) / 2)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hx₀ hL
  have hp : 0 < anomExponent α := anomExponent_pos hα
  have h1p : 0 ≤ 1 / anomExponent α := one_div_nonneg.mpr hp.le
  rw [effDist_def, effCoord_def, effCoord_def,
    realSgn_of_pos hL_pos, realSgn_of_pos hx₀, abs_of_pos hL_pos, abs_of_pos hx₀]
  have hmono : x₀ ^ (1 / anomExponent α) ≤ L ^ (1 / anomExponent α) :=
    Real.rpow_le_rpow hx₀.le hL h1p
  have hsub : 0 ≤ anomExponent α * 1 * L ^ (1 / anomExponent α) -
      anomExponent α * 1 * x₀ ^ (1 / anomExponent α) := by
    nlinarith
  rw [abs_of_nonneg hsub, one_div_anomExponent, anomExponent_def]
  ring

/-- Effective distance reduces to Euclidean distance `|L - x₀|` at `α = 0`. -/
theorem effDist_zero_exponent (x₀ L : ℝ) : effDist 0 x₀ L = |L - x₀| := by
  have hsign (x : ℝ) : realSgn x * |x| = x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [realSgn_of_neg hx, abs_of_neg hx]; ring
    · simp
    · rw [realSgn_of_pos hx, abs_of_pos hx]; ring
  simp [effDist_def, effCoord_def, hsign]

/-- Effective distance is strictly positive whenever `x₀ ≠ L` and `α < 2`. -/
theorem effDist_pos {α x₀ L : ℝ} (hα : α < 2) (hne : x₀ ≠ L) : 0 < effDist α x₀ L := by
  rw [effDist_def, abs_pos, sub_ne_zero]
  intro heq
  apply hne
  have := congrArg (effCoordInv α) heq
  simpa [effCoordInv_effCoord hα] using this.symm

/-- Effective distance is strictly antitone in `α < 2` for `1 ≤ x₀ < L`. -/
theorem effDist_strictAnti_alpha {x₀ L α₁ α₂ : ℝ}
    (hx₀ : 1 ≤ x₀) (hL : x₀ < L) (hα₁₂ : α₁ < α₂) (hα₂ : α₂ < 2) :
    effDist α₂ x₀ L < effDist α₁ x₀ L := by
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀
  have hL_pos : 0 < L := lt_trans hx₀_pos hL
  have hα₁ : α₁ < 2 := lt_trans hα₁₂ hα₂
  rw [effDist_pos_axis hα₁ hx₀_pos hL.le, effDist_pos_axis hα₂ hx₀_pos hL.le]
  set u₁ := (2 - α₁) / 2
  set u₂ := (2 - α₂) / 2
  have hu₂ : 0 < u₂ := div_pos (sub_pos.mpr hα₂) two_pos
  have hu₁ : 0 < u₁ := div_pos (sub_pos.mpr hα₁) two_pos
  have hu₁₂ : u₂ < u₁ := by dsimp [u₁, u₂]; linarith
  have h2u₁ : 2 / (2 - α₁) = 1 / u₁ := by dsimp [u₁]; field_simp
  have h2u₂ : 2 / (2 - α₂) = 1 / u₂ := by dsimp [u₂]; field_simp
  rw [h2u₁, h2u₂, one_div_mul_eq_div, one_div_mul_eq_div]
  have hint_eq (u : ℝ) (hu : 0 < u) :
      (L ^ u - x₀ ^ u) / u = ∫ s in x₀..L, s ^ (u - 1) := by
    have hd : ∀ s ∈ uIcc x₀ L, HasDerivAt (fun r : ℝ => r ^ u / u) (s ^ (u - 1)) s := by
      intro s hs
      rw [uIcc_of_le hL.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hx₀_pos hs.1
      convert (Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).div_const u using 1
      field_simp [hu.ne']
    have hcont : ContinuousOn (fun s : ℝ => s ^ (u - 1)) (uIcc x₀ L) := by
      intro s hs
      rw [uIcc_of_le hL.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hx₀_pos hs.1
      exact (Real.continuousAt_rpow_const s (u - 1) (Or.inl hs_pos.ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  rw [hint_eq u₂ hu₂, hint_eq u₁ hu₁]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL ?_ ?_ ?_ ?_
  · intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx₀_pos hs.1
    exact (Real.continuousAt_rpow_const s (u₂ - 1) (Or.inl hs_pos.ne')).continuousWithinAt
  · intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hx₀_pos hs.1
    exact (Real.continuousAt_rpow_const s (u₁ - 1) (Or.inl hs_pos.ne')).continuousWithinAt
  · intro s hs
    have hs1 : 1 ≤ s := le_trans hx₀ hs.1.le
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  · have hL1 : 1 < L := lt_of_le_of_lt hx₀ hL
    have hexp : u₂ - 1 < u₁ - 1 := by linarith
    exact ⟨L, ⟨hL.le, le_rfl⟩, Real.strictMono_rpow_of_base_gt_one hL1 hexp⟩

/-- Closed-form evaluation of the total mass `N(t)` for `μ ≠ 0`. -/
theorem totalMass_eq_closed {lam mu t : ℝ} (hmu : mu ≠ 0) :
    totalMass lam mu t = 1 - ((mu - lam) / mu) * (1 - Real.exp (-mu * t)) := by
  rw [totalMass_def]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => -(Real.exp (-mu * u) / mu)) (Real.exp (-mu * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => -mu * u) (-mu) s := by
      simpa using (hasDerivAt_id s).const_mul (-mu)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-mu * u)) (Real.exp (-mu * s) * (-mu)) s :=
      h1.exp
    convert (h2.div_const mu).neg using 1
    field_simp [hmu]
  have hint : Continuous (fun u : ℝ => Real.exp (-mu * u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable 0 t)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hmu]
  ring

/-- Total mass is identically `1` in the stochastic resetting regime `λ = μ`. -/
theorem totalMass_resetting (r t : ℝ) : totalMass r r t = 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [totalMass_def]
  · rw [totalMass_eq_closed hr]
    simp

/-- Total mass grows linearly `1 + λ t` when mortality vanishes (`μ = 0`). -/
theorem totalMass_zero_mortality (lam t : ℝ) : totalMass lam 0 t = 1 + lam * t := by
  simp [totalMass_def]

/-- Total mass is strictly positive for `0 ≤ λ`, `0 < μ`, and `0 ≤ t`. -/
theorem totalMass_pos {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    0 < totalMass lam mu t := by
  rw [totalMass_eq_closed hmu.ne']
  have hexp : Real.exp (-mu * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : 1 - ((mu - lam) / mu) * (1 - Real.exp (-mu * t)) =
      Real.exp (-mu * t) + (lam / mu) * (1 - Real.exp (-mu * t)) := by
    field_simp [hmu.ne']
    ring
  rw [h1]
  have hexp_pos : 0 < Real.exp (-mu * t) := Real.exp_pos _
  have hnonneg : 0 ≤ (lam / mu) * (1 - Real.exp (-mu * t)) :=
    mul_nonneg (div_nonneg hlam hmu.le) (sub_nonneg.mpr hexp)
  linarith

/-- Long-time limit `lim_{t → ∞} N(t) = λ / μ` for `μ > 0`. -/
theorem tendsto_totalMass {lam mu : ℝ} (hmu : 0 < mu) :
    Tendsto (totalMass lam mu) atTop (𝓝 (lam / mu)) := by
  have hfn : totalMass lam mu =
      fun t => 1 - ((mu - lam) / mu) * (1 - Real.exp (-mu * t)) := by
    ext t
    exact totalMass_eq_closed hmu.ne'
  rw [hfn]
  have h1 : Tendsto (fun t : ℝ => -mu * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hmu) tendsto_id
  have h2 : Tendsto (fun t : ℝ => Real.exp (-mu * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun t : ℝ => 1 - ((mu - lam) / mu) * (1 - Real.exp (-mu * t))) atTop
      (𝓝 (1 - ((mu - lam) / mu) * (1 - 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub h2))
  convert h3 using 2
  field_simp [hmu.ne']
  ring

/-- For `λ = μ = r`, `rmPropagator` recovers the stochastic resetting renewal equation. -/
theorem rmPropagator_eq_resetting (Dα α r x₀ x t : ℝ) :
    rmPropagator Dα α r r x₀ x t =
      Real.exp (-r * t) * freePropagator Dα α x₀ x t +
        r * ∫ t' in (0 : ℝ)..t, Real.exp (-r * t') * freePropagator Dα α x₀ x t' :=
  rmPropagator_def Dα α r r x₀ x t

/-- For `λ = μ = 0`, `rmPropagator` reduces to the free HDP propagator `P₀(x, t)`. -/
theorem rmPropagator_zero_rates (Dα α x₀ x t : ℝ) :
    rmPropagator Dα α 0 0 x₀ x t = freePropagator Dα α x₀ x t := by
  simp [rmPropagator_def]

/-- General-`x₀` MSD reduces to `rmMsdAtZero` at `x₀ = 0` for `α < 2`, `μ > 0`, `t ≥ 0`. -/
theorem rmMsd_at_zero {Dα α lam mu t : ℝ} (hα : α < 2) (hmu : 0 < mu) (ht : 0 ≤ t) :
    rmMsd Dα α lam mu 0 t = rmMsdAtZero Dα α lam mu t := by
  have hp : 0 < anomExponent α := anomExponent_pos hα
  have h2p : 0 < 2 / anomExponent α := div_pos two_pos hp
  have hfree (s : ℝ) : freeMsd Dα α 0 s = freeMsdAtZero Dα α s := by
    simp [freeMsd_def, Real.zero_rpow h2p.ne']
  rw [rmMsd_def, rmMsdAtZero_def, hfree t]
  have hint :
      (∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * freeMsd Dα α 0 t') =
        (Real.Gamma (1 + 2 * anomExponent α) / anomExponent α ^ (2 * anomExponent α) *
            (Dα ^ anomExponent α / Real.Gamma (1 + anomExponent α))) *
          (TauCeti.lowerIncompleteGamma (anomExponent α + 1) (mu * t) /
            mu ^ (anomExponent α + 1)) := by
    simp_rw [hfree, freeMsdAtZero_def]
    set p := anomExponent α
    set C := Real.Gamma (1 + 2 * p) / p ^ (2 * p) * (Dα ^ p / Real.Gamma (1 + p))
    have hmul :
        (∫ t' in (0 : ℝ)..t, Real.exp (-mu * t') * (C * t' ^ p)) =
          C * ∫ t' in (0 : ℝ)..t, t' ^ ((p + 1) - 1) * Real.exp (-mu * t') := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with t'
      rw [add_sub_cancel_right]
      ring
    rw [hmul, TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hmu.le ht)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => u ^ ((p + 1) - 1) * Real.exp (-u)) hmu.ne' (a := 0) (b := t)
    simp only [mul_zero, smul_eq_mul] at hsub
    have hcongr :
        (∫ u in (0 : ℝ)..t, (mu * u) ^ ((p + 1) - 1) * Real.exp (-(mu * u))) =
          mu ^ p * ∫ u in (0 : ℝ)..t, u ^ ((p + 1) - 1) * Real.exp (-mu * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le ht] at hu
      rw [add_sub_cancel_right, Real.mul_rpow hmu.le hu.1.le, neg_mul]
      ring
    have hsub' :
        (∫ x in (0 : ℝ)..mu * t, x ^ (p + 1 - 1) * Real.exp (-x)) =
          mu * (mu ^ p * ∫ u in (0 : ℝ)..t, u ^ (p + 1 - 1) * Real.exp (-mu * u)) := by
      calc
        (∫ x in (0 : ℝ)..mu * t, x ^ (p + 1 - 1) * Real.exp (-x)) =
            mu * (mu⁻¹ * ∫ x in (0 : ℝ)..mu * t, x ^ (p + 1 - 1) * Real.exp (-x)) := by
          field_simp [hmu.ne']
        _ = mu * ∫ u in (0 : ℝ)..t, (mu * u) ^ (p + 1 - 1) * Real.exp (-(mu * u)) := by
          rw [← hsub]
        _ = mu * (mu ^ p * ∫ u in (0 : ℝ)..t, u ^ (p + 1 - 1) * Real.exp (-mu * u)) := by
          rw [hcongr]
    rw [hsub', Real.rpow_add_one hmu.ne' p]
    field_simp [hmu.ne', (Real.rpow_pos_of_pos hmu p).ne']
  rw [hint, freeMsdAtZero_def]
  ring

/-- Single-trajectory mortal survival reduces to `freeSurvival` at `μ = 0`. -/
theorem mortalSurvival_zero_mortality (Dα dy t : ℝ) :
    mortalSurvival Dα 0 dy t = freeSurvival Dα dy t := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · simp [mortalSurvival_def, freeSurvival_def, ht, TauCeti.Real.erfc_def]
    ring

end Papers.arxiv_2610_08022
