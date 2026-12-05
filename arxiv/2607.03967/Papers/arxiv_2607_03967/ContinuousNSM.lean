module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2607_03967.SphericalScattering

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Nonlinear Second-Moment (NSM) Method for Anisotropic Slab Transport

Formalizes Section 2 of `arXiv:2607.03967v2` (*"Second-Moment Method for Transport Problems with
Anisotropic Scattering"* by India J. Allan and Dmitriy Y. Anistratov):

- **Angular moments and second-moment closure**: scalar flux $\phi(x) = 2\pi \int_{-1}^1
  \psi(x, \mu)\,d\mu$, angular current $J(x) = 2\pi \int_{-1}^1 \mu \psi(x, \mu)\,d\mu$, and
  second-moment closure $P(x) = \frac{2\pi}{3} \int_{-1}^1 (1 - 3\mu^2)\psi(x, \mu)\,d\mu$.
- **Boundary moments and Marshak closures**: half-range incoming boundary currents $J_{in}^{\pm}$,
  half-range incoming fluxes $\phi_{in}^{\pm}$, boundary closures $B_0, B_X$, and the exact
  half-range Marshak boundary identities at $x = 0$ and $x = X$.
- **Nonlinear prolongation operator**: Eddington factor $E(x)$, truncated Legendre residual factor
  $F_s^*(x, \mu)$, prolonged scattering operator, exact equivalence with the azimuthally integrated
  direct scattering operator when $\phi = \phi[\psi]$ and $J = J[\psi]$, and conservation of the
  $0$-th and $1$-st polar moments for arbitrary $(\phi, J)$.
- **Continuous high-order BTE, LOSM equations, and NSM $\iff$ BTE equivalence**: pure-absorber
  $P_1$ energy identity and uniqueness theorem, together with the full equivalence between the
  coupled continuous NSM system and the steady-state 1D slab Boltzmann transport equation.
- **NSM outer iteration fixed-point characterization**: state representation, stopping criterion
  bound, and proof that any fixed point of the NSM outer iteration solves the continuous NSM system
  and the Boltzmann transport equation, plus a concrete anisotropic transport benchmark witness.

## Main declarations

- `Papers.arxiv_2607_03967.scalarFlux`,
  `Papers.arxiv_2607_03967.angularCurrent`,
  `Papers.arxiv_2607_03967.secondMomentClosure`,
  `Papers.arxiv_2607_03967.secondMomentClosure_eq`,
  `Papers.arxiv_2607_03967.three_mul_secondMomentClosure_eq`.
- `Papers.arxiv_2607_03967.inflowCurrentPos`,
  `Papers.arxiv_2607_03967.inflowCurrentNeg`,
  `Papers.arxiv_2607_03967.inflowFluxPos`,
  `Papers.arxiv_2607_03967.inflowFluxNeg`,
  `Papers.arxiv_2607_03967.boundaryClosureB0`,
  `Papers.arxiv_2607_03967.boundaryClosureBX`,
  `Papers.arxiv_2607_03967.marshak_left_identity`,
  `Papers.arxiv_2607_03967.marshak_right_identity`.
- `Papers.arxiv_2607_03967.eddingtonFactor`,
  `Papers.arxiv_2607_03967.residualFactor`,
  `Papers.arxiv_2607_03967.prolongedScatteringRHS`,
  `Papers.arxiv_2607_03967.directScatteringRHS`,
  `Papers.arxiv_2607_03967.prolongedScatteringRHS_eq_directScatteringRHS`,
  `Papers.arxiv_2607_03967.moment0_prolongedScatteringRHS`,
  `Papers.arxiv_2607_03967.moment1_prolongedScatteringRHS`,
  `Papers.arxiv_2607_03967.moment0_directScatteringRHS`,
  `Papers.arxiv_2607_03967.moment1_directScatteringRHS`.
- `Papers.arxiv_2607_03967.HoldsContinuousBTE`,
  `Papers.arxiv_2607_03967.HoldsContinuousHighOrder`,
  `Papers.arxiv_2607_03967.HoldsContinuousLOSM`,
  `Papers.arxiv_2607_03967.continuousPureAbsorberP1_energy_identity`,
  `Papers.arxiv_2607_03967.continuousPureAbsorberP1_eq_zero`,
  `Papers.arxiv_2607_03967.continuousNSM_iff_bte`.
- `Papers.arxiv_2607_03967.NSMIterState`,
  `Papers.arxiv_2607_03967.nsmStoppingBound`,
  `Papers.arxiv_2607_03967.HoldsNSMIterStep`,
  `Papers.arxiv_2607_03967.nsmFixedPoint_implies_continuousNSM`,
  `Papers.arxiv_2607_03967.nsmFixedPoint_implies_continuousBTE`,
  `Papers.arxiv_2607_03967.benchmark_holdsContinuousBTE`,
  `Papers.arxiv_2607_03967.benchmark_holdsNSMIterStep`.

## Source correspondence

- `arXiv:2607.03967v2`, Section 2, Eqs. (1)–(17) and Algorithm 1.

## Formalization Notes

Consistent with `SphericalScattering`, the continuous transport and prolongation operators use the
azimuthally integrated scattering kernel $\sigma_s(x) \int_{-1}^1 f_s(\mu', \mu)\psi(x,\mu')\,d\mu'$
and matching $1/(4\pi)$ and $3/(4\pi)$ prefactors so that the $0$-th and $1$-st angular moments
recover $\sigma_{s,0}(x)\phi(x)$ and $\sigma_{s,1}(x)J(x)$, and the right-boundary inflow current
$J_{in}^- = -2\pi \int_0^{-1} \mu \psi_{in}^-(\mu)\,d\mu = 2\pi \int_{-1}^0 \mu
\psi_{in}^-(\mu)\,d\mu$ uses the oriented integral convention matching $J(X) = \frac{1}{2}\phi(X) +
2 J_{in}^- - B_X$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Real

namespace Papers.arxiv_2607_03967

private theorem ii (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

section AngularMoments

/-- Scalar flux $\phi(x) = 2\pi \int_{-1}^1 \psi(x, \mu)\,d\mu$ at slab position `x`. -/
def scalarFlux (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := 2 * π * ∫ μ in (-1 : ℝ)..1, ψ x μ

/-- Definitional unfolding of `scalarFlux`. -/
theorem scalarFlux_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    scalarFlux ψ x = 2 * π * ∫ μ in (-1 : ℝ)..1, ψ x μ := rfl

/-- Angular current $J(x) = 2\pi \int_{-1}^1 \mu \psi(x, \mu)\,d\mu$ at slab position `x`. -/
def angularCurrent (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ := 2 * π * ∫ μ in (-1 : ℝ)..1, μ * ψ x μ

/-- Definitional unfolding of `angularCurrent`. -/
theorem angularCurrent_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    angularCurrent ψ x = 2 * π * ∫ μ in (-1 : ℝ)..1, μ * ψ x μ := rfl

/-- Second-moment closure
$P(x) = \frac{2\pi}{3} \int_{-1}^1 (1 - 3\mu^2)\psi(x, \mu)\,d\mu$. -/
def secondMomentClosure (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 * π / 3) * ∫ μ in (-1 : ℝ)..1, (1 - 3 * μ ^ 2) * ψ x μ

/-- Definitional unfolding of `secondMomentClosure`. -/
theorem secondMomentClosure_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    secondMomentClosure ψ x = (2 * π / 3) * ∫ μ in (-1 : ℝ)..1, (1 - 3 * μ ^ 2) * ψ x μ := rfl

/-- Relation $P(x) = \frac{1}{3}\phi(x) - 2\pi \int_{-1}^1 \mu^2 \psi(x, \mu)\,d\mu$ for
interval-integrable angular flux `ψ x`. -/
theorem secondMomentClosure_eq {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : IntervalIntegrable (ψ x) volume (-1) 1) :
    secondMomentClosure ψ x =
      (1 / 3) * scalarFlux ψ x - 2 * π * ∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ := by
  rw [secondMomentClosure_def, scalarFlux_def]
  have hexp : (fun μ : ℝ ↦ (1 - 3 * μ ^ 2) * ψ x μ) =
      fun μ : ℝ ↦ ψ x μ - 3 * (μ ^ 2 * ψ x μ) := by ext μ; ring
  have hsq : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2 * ψ x μ) volume (-1) 1 :=
    hψ.continuousOn_mul (continuous_pow 2).continuousOn
  rw [hexp, intervalIntegral.integral_sub hψ (hsq.const_mul 3), intervalIntegral.integral_const_mul]
  ring

/-- Relation $2\pi \int_{-1}^1 (3\mu^2 - 1)\psi(x, \mu)\,d\mu = -3 P(x)$. -/
theorem three_mul_secondMomentClosure_eq (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    2 * π * ∫ μ in (-1 : ℝ)..1, (3 * μ ^ 2 - 1) * ψ x μ =
      -(3 * secondMomentClosure ψ x) := by
  rw [secondMomentClosure_def]
  have hneg : (fun μ : ℝ ↦ (3 * μ ^ 2 - 1) * ψ x μ) =
      fun μ : ℝ ↦ -((1 - 3 * μ ^ 2) * ψ x μ) := by ext μ; ring
  rw [hneg, intervalIntegral.integral_neg]
  ring

end AngularMoments

section BoundaryMoments

/-- Incoming partial current at the left slab boundary $x = 0$:
$J_{in}^+ = 2\pi \int_0^1 \mu \psi_{in}^+(\mu)\,d\mu$. -/
def inflowCurrentPos (ψInPos : ℝ → ℝ) : ℝ := 2 * π * ∫ μ in (0 : ℝ)..1, μ * ψInPos μ

/-- Definitional unfolding of `inflowCurrentPos`. -/
theorem inflowCurrentPos_def (ψInPos : ℝ → ℝ) :
    inflowCurrentPos ψInPos = 2 * π * ∫ μ in (0 : ℝ)..1, μ * ψInPos μ := rfl

/-- Oriented incoming partial current at the right slab boundary $x = X$:
$J_{in}^- = -2\pi \int_0^{-1} \mu \psi_{in}^-(\mu)\,d\mu =
2\pi \int_{-1}^0 \mu \psi_{in}^-(\mu)\,d\mu$. -/
def inflowCurrentNeg (ψInNeg : ℝ → ℝ) : ℝ := 2 * π * ∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ

/-- Definitional unfolding of `inflowCurrentNeg`. -/
theorem inflowCurrentNeg_def (ψInNeg : ℝ → ℝ) :
    inflowCurrentNeg ψInNeg = 2 * π * ∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ := rfl

/-- Oriented integral equivalence $J_{in}^- = -2\pi \int_0^{-1} \mu \psi_{in}^-(\mu)\,d\mu$. -/
theorem inflowCurrentNeg_eq_neg_integral_zero_neg_one (ψInNeg : ℝ → ℝ) :
    inflowCurrentNeg ψInNeg = -(2 * π * ∫ μ in (0 : ℝ)..(-1), μ * ψInNeg μ) := by
  rw [inflowCurrentNeg_def, intervalIntegral.integral_symm 0 (-1)]
  ring

/-- Incoming half-range scalar flux at the left slab boundary $x = 0$:
$\phi_{in}^+ = 2\pi \int_0^1 \psi_{in}^+(\mu)\,d\mu$. -/
def inflowFluxPos (ψInPos : ℝ → ℝ) : ℝ := 2 * π * ∫ μ in (0 : ℝ)..1, ψInPos μ

/-- Definitional unfolding of `inflowFluxPos`. -/
theorem inflowFluxPos_def (ψInPos : ℝ → ℝ) :
    inflowFluxPos ψInPos = 2 * π * ∫ μ in (0 : ℝ)..1, ψInPos μ := rfl

/-- Oriented incoming half-range scalar flux at the right slab boundary $x = X$:
$\phi_{in}^- = -2\pi \int_0^{-1} \psi_{in}^-(\mu)\,d\mu =
2\pi \int_{-1}^0 \psi_{in}^-(\mu)\,d\mu$. -/
def inflowFluxNeg (ψInNeg : ℝ → ℝ) : ℝ := 2 * π * ∫ μ in (-1 : ℝ)..0, ψInNeg μ

/-- Definitional unfolding of `inflowFluxNeg`. -/
theorem inflowFluxNeg_def (ψInNeg : ℝ → ℝ) :
    inflowFluxNeg ψInNeg = 2 * π * ∫ μ in (-1 : ℝ)..0, ψInNeg μ := rfl

/-- Oriented integral equivalence $\phi_{in}^- = -2\pi \int_0^{-1} \psi_{in}^-(\mu)\,d\mu$. -/
theorem inflowFluxNeg_eq_neg_integral_zero_neg_one (ψInNeg : ℝ → ℝ) :
    inflowFluxNeg ψInNeg = -(2 * π * ∫ μ in (0 : ℝ)..(-1), ψInNeg μ) := by
  rw [inflowFluxNeg_def, intervalIntegral.integral_symm 0 (-1)]
  ring

/-- Left-boundary Marshak closure factor
$B_0 = 2\pi \int_{-1}^1 (\frac{1}{2} - |\mu|) \psi(0, \mu)\,d\mu$. -/
def boundaryClosureB0 (ψ : ℝ → ℝ → ℝ) : ℝ :=
  2 * π * ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ 0 μ

/-- Definitional unfolding of `boundaryClosureB0`. -/
theorem boundaryClosureB0_def (ψ : ℝ → ℝ → ℝ) :
    boundaryClosureB0 ψ = 2 * π * ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ 0 μ := rfl

/-- Right-boundary Marshak closure factor
$B_X = 2\pi \int_{-1}^1 (\frac{1}{2} - |\mu|) \psi(X, \mu)\,d\mu$. -/
def boundaryClosureBX (ψ : ℝ → ℝ → ℝ) (X : ℝ) : ℝ :=
  2 * π * ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ X μ

/-- Definitional unfolding of `boundaryClosureBX`. -/
theorem boundaryClosureBX_def (ψ : ℝ → ℝ → ℝ) (X : ℝ) :
    boundaryClosureBX ψ X = 2 * π * ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) * ψ X μ := rfl

private theorem intervalIntegrable_neg_half {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) : IntervalIntegrable f volume (-1) 0 := by
  refine hf.mono_set ?_
  rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
  exact Set.Icc_subset_Icc_right (by norm_num)

private theorem intervalIntegrable_pos_half {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) : IntervalIntegrable f volume 0 1 := by
  refine hf.mono_set ?_
  rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
  exact Set.Icc_subset_Icc_left (by norm_num)

private theorem intervalIntegrable_mul_id {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun μ : ℝ ↦ μ * f μ) volume a b :=
  hf.continuousOn_mul (continuous_id : Continuous fun μ : ℝ ↦ μ).continuousOn

private theorem intervalIntegrable_half_sub_abs_mul {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun μ : ℝ ↦ (1 / 2 - |μ|) * f μ) volume a b :=
  hf.continuousOn_mul (continuous_const.sub continuous_abs).continuousOn

private theorem integral_half_sub_abs_neg {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 0) :
    ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * f μ =
      ((1 / 2) * ∫ μ in (-1 : ℝ)..0, f μ) + ∫ μ in (-1 : ℝ)..0, μ * f μ := by
  have hcongr : ∀ μ ∈ Set.uIcc (-1 : ℝ) 0,
      (1 / 2 - |μ|) * f μ = (1 / 2) * f μ + μ * f μ := by
    intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ; rw [abs_of_nonpos hμ.2]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hf.const_mul (1 / 2)) (intervalIntegrable_mul_id hf),
    intervalIntegral.integral_const_mul]

private theorem integral_half_sub_abs_pos {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * f μ =
      ((1 / 2) * ∫ μ in (0 : ℝ)..1, f μ) - ∫ μ in (0 : ℝ)..1, μ * f μ := by
  have hcongr : ∀ μ ∈ Set.uIcc (0 : ℝ) 1,
      (1 / 2 - |μ|) * f μ = (1 / 2) * f μ - μ * f μ := by
    intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ; rw [abs_of_nonneg hμ.1]; ring
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (hf.const_mul (1 / 2)) (intervalIntegrable_mul_id hf),
    intervalIntegral.integral_const_mul]

/-- Exact half-range Marshak boundary identity at $x = 0$:
$J(0) = -\frac{1}{2}\phi(0) + 2 J_{in}^+ + B_0$. -/
theorem marshak_left_identity {ψ : ℝ → ℝ → ℝ} {ψInPos : ℝ → ℝ}
    (hψ : IntervalIntegrable (ψ 0) volume (-1) 1)
    (hbc : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) :
    angularCurrent ψ 0 =
      -(1 / 2) * scalarFlux ψ 0 + 2 * inflowCurrentPos ψInPos + boundaryClosureB0 ψ := by
  have hψ_neg := intervalIntegrable_neg_half hψ
  have hψ_pos := intervalIntegrable_pos_half hψ
  have hin : ∫ μ in (0 : ℝ)..1, μ * ψ 0 μ = ∫ μ in (0 : ℝ)..1, μ * ψInPos μ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hμ; rw [hbc μ hμ]
  rw [angularCurrent_def, scalarFlux_def, inflowCurrentPos_def, boundaryClosureB0_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_id hψ_neg) (intervalIntegrable_mul_id hψ_pos),
    ← intervalIntegral.integral_add_adjacent_intervals hψ_neg hψ_pos,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_half_sub_abs_mul hψ_neg) (intervalIntegrable_half_sub_abs_mul hψ_pos),
    integral_half_sub_abs_neg hψ_neg, integral_half_sub_abs_pos hψ_pos, hin]
  exact (fun a0 b0 a1 b1 : ℝ ↦ by ring : ∀ a0 b0 a1 b1 : ℝ,
    2 * π * (a1 + b1) = -(1 / 2) * (2 * π * (a0 + b0)) + 2 * (2 * π * b1) +
      2 * π * (((1 / 2) * a0 + a1) + ((1 / 2) * b0 - b1)))
    (∫ μ in (-1 : ℝ)..0, ψ 0 μ) (∫ μ in (0 : ℝ)..1, ψ 0 μ)
    (∫ μ in (-1 : ℝ)..0, μ * ψ 0 μ) (∫ μ in (0 : ℝ)..1, μ * ψInPos μ)

/-- Exact half-range Marshak boundary identity at $x = X$:
$J(X) = \frac{1}{2}\phi(X) + 2 J_{in}^- - B_X$. -/
theorem marshak_right_identity {ψ : ℝ → ℝ → ℝ} {ψInNeg : ℝ → ℝ} {X : ℝ}
    (hψ : IntervalIntegrable (ψ X) volume (-1) 1)
    (hbc : ∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :
    angularCurrent ψ X =
      (1 / 2) * scalarFlux ψ X + 2 * inflowCurrentNeg ψInNeg - boundaryClosureBX ψ X := by
  have hψ_neg := intervalIntegrable_neg_half hψ
  have hψ_pos := intervalIntegrable_pos_half hψ
  have hin : ∫ μ in (-1 : ℝ)..0, μ * ψ X μ = ∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with μ hμ0 hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [hbc μ ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hμ0⟩]
  rw [angularCurrent_def, scalarFlux_def, inflowCurrentNeg_def, boundaryClosureBX_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_id hψ_neg) (intervalIntegrable_mul_id hψ_pos),
    ← intervalIntegral.integral_add_adjacent_intervals hψ_neg hψ_pos,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_half_sub_abs_mul hψ_neg) (intervalIntegrable_half_sub_abs_mul hψ_pos),
    integral_half_sub_abs_neg hψ_neg, integral_half_sub_abs_pos hψ_pos, hin]
  exact (fun a0 b0 a1 b1 : ℝ ↦ by ring : ∀ a0 b0 a1 b1 : ℝ,
    2 * π * (a1 + b1) = (1 / 2) * (2 * π * (a0 + b0)) + 2 * (2 * π * a1) -
      2 * π * (((1 / 2) * a0 + a1) + ((1 / 2) * b0 - b1)))
    (∫ μ in (-1 : ℝ)..0, ψ X μ) (∫ μ in (0 : ℝ)..1, ψ X μ)
    (∫ μ in (-1 : ℝ)..0, μ * ψInNeg μ) (∫ μ in (0 : ℝ)..1, μ * ψ X μ)

/-- When the outgoing flux at $x = 0$ vanishes ($\psi(0, \mu) = 0$ for $\mu \in [-1, 0)$), the
left-boundary closure reduces to $B_0 = \frac{1}{2}\phi_{in}^+ - J_{in}^+$. -/
theorem boundaryClosureB0_eq_inflow_sub_current {ψ : ℝ → ℝ → ℝ} {ψInPos : ℝ → ℝ}
    (hψ : IntervalIntegrable (ψ 0) volume (-1) 1)
    (hin : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ)
    (hout : ∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ 0 μ = 0) :
    boundaryClosureB0 ψ = (1 / 2) * inflowFluxPos ψInPos - inflowCurrentPos ψInPos := by
  have hψ_neg := intervalIntegrable_neg_half hψ
  have hψ_pos := intervalIntegrable_pos_half hψ
  have hzero : ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * ψ 0 μ = 0 := by
    have hae : ∀ᵐ μ ∂volume, μ ∈ Set.uIoc (-1 : ℝ) 0 → (1 / 2 - |μ|) * ψ 0 μ = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with μ hμ0 hmem
      rw [Set.uIoc_of_le (by norm_num)] at hmem
      rw [hout μ ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hμ0⟩, mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hpos_congr : ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * ψ 0 μ =
      ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * ψInPos μ := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hμ; rw [hin μ hμ]
  have hae_pos : ψ 0 =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] ψInPos := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun μ hμ ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hμ; exact hin μ hμ
  rw [boundaryClosureB0_def, inflowFluxPos_def, inflowCurrentPos_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_half_sub_abs_mul hψ_neg) (intervalIntegrable_half_sub_abs_mul hψ_pos),
    hzero, zero_add, hpos_congr, integral_half_sub_abs_pos (hψ_pos.congr_ae hae_pos)]
  ring

/-- When the outgoing flux at $x = X$ vanishes ($\psi(X, \mu) = 0$ for $\mu \in (0, 1]$), the
right-boundary closure reduces to $B_X = J_{in}^- + \frac{1}{2}\phi_{in}^-$. -/
theorem boundaryClosureBX_eq_current_add_inflow {ψ : ℝ → ℝ → ℝ} {ψInNeg : ℝ → ℝ} {X : ℝ}
    (hψ : IntervalIntegrable (ψ X) volume (-1) 1)
    (hin : ∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)
    (hout : ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ X μ = 0) :
    boundaryClosureBX ψ X = inflowCurrentNeg ψInNeg + (1 / 2) * inflowFluxNeg ψInNeg := by
  have hψ_neg := intervalIntegrable_neg_half hψ
  have hψ_pos := intervalIntegrable_pos_half hψ
  have hzero : ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) * ψ X μ = 0 := by
    have hae : ∀ᵐ μ ∂volume, μ ∈ Set.uIoc (0 : ℝ) 1 → (1 / 2 - |μ|) * ψ X μ = 0 := by
      refine Filter.Eventually.of_forall fun μ hμ ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at hμ; rw [hout μ hμ, mul_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hneg_congr : ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * ψ X μ =
      ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) * ψInNeg μ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with μ hμ0 hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [hin μ ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hμ0⟩]
  have hae_neg : ψ X =ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 0)] ψInNeg := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with μ hμ0 hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact hin μ ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hμ0⟩
  rw [boundaryClosureBX_def, inflowCurrentNeg_def, inflowFluxNeg_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_half_sub_abs_mul hψ_neg) (intervalIntegrable_half_sub_abs_mul hψ_pos),
    hzero, add_zero, hneg_congr, integral_half_sub_abs_neg (hψ_neg.congr_ae hae_neg)]
  ring

end BoundaryMoments

section NonlinearProlongation

/-- Nonlinear Eddington factor
$E(x) = \frac{\int_{-1}^1 \mu^2 \psi(x, \mu)\,d\mu}{\int_{-1}^1 \psi(x, \mu)\,d\mu}$. -/
def eddingtonFactor (ψ : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ) / (∫ μ in (-1 : ℝ)..1, ψ x μ)

/-- Definitional unfolding of `eddingtonFactor`. -/
theorem eddingtonFactor_def (ψ : ℝ → ℝ → ℝ) (x : ℝ) :
    eddingtonFactor ψ x =
      (∫ μ in (-1 : ℝ)..1, μ ^ 2 * ψ x μ) / (∫ μ in (-1 : ℝ)..1, ψ x μ) :=
  rfl

/-- Nonlinear phase-residual factor
$F_s^*(x, \mu) = \frac{\int_{-1}^1 f_s^*(\mu', \mu)\psi(x, \mu')\,d\mu'}
{\int_{-1}^1 \psi(x, \mu')\,d\mu'}$. -/
def residualFactor (fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  (∫ μ' in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ') /
    (∫ μ' in (-1 : ℝ)..1, ψ x μ')

/-- Definitional unfolding of `residualFactor`. -/
theorem residualFactor_def (fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x μ : ℝ) :
    residualFactor fs ψ x μ =
      (∫ μ' in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ') /
        (∫ μ' in (-1 : ℝ)..1, ψ x μ') :=
  rfl

/-- Prolonged anisotropic scattering source on the right-hand side of the high-order BTE:
$\frac{1}{4\pi}\sigma_s(x)\big(f_{s,0} + \frac{5}{4} f_{s,2}(3\mu^2 - 1)(3E(x) - 1) +
2 F_s^*(x, \mu)\big)\phi(x) + \frac{3}{4\pi}\sigma_s(x) f_{s,1}\mu J(x)$. -/
def prolongedScatteringRHS (σs fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (φ J : ℝ → ℝ)
    (x μ : ℝ) : ℝ :=
  (1 / (4 * π)) * σs x *
    (phaseLegendreCoeff fs 0 +
      (5 / 4) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) * (3 * eddingtonFactor ψ x - 1) +
      2 * residualFactor fs ψ x μ) * φ x +
    (3 / (4 * π)) * σs x * phaseLegendreCoeff fs 1 * μ * J x

/-- Definitional unfolding of `prolongedScatteringRHS`. -/
theorem prolongedScatteringRHS_def (σs fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (φ J : ℝ → ℝ)
    (x μ : ℝ) :
    prolongedScatteringRHS σs fs ψ φ J x μ =
      (1 / (4 * π)) * σs x *
        (phaseLegendreCoeff fs 0 +
          (5 / 4) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) * (3 * eddingtonFactor ψ x - 1) +
          2 * residualFactor fs ψ x μ) * φ x +
        (3 / (4 * π)) * σs x * phaseLegendreCoeff fs 1 * μ * J x :=
  rfl

/-- Direct azimuthally integrated scattering operator on the right-hand side of the BTE:
$\sigma_s(x) \int_{-1}^1 f_s(\mu', \mu)\psi(x, \mu')\,d\mu'$. -/
def directScatteringRHS (σs fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  σs x * ∫ μ' in (-1 : ℝ)..1, azimuthalAvg fs μ' μ * ψ x μ'

/-- Definitional unfolding of `directScatteringRHS`. -/
theorem directScatteringRHS_def (σs fs : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (x μ : ℝ) :
    directScatteringRHS σs fs ψ x μ =
      σs x * ∫ μ' in (-1 : ℝ)..1, azimuthalAvg fs μ' μ * ψ x μ' :=
  rfl

private theorem continuous_azimuthalAvg {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ ↦ azimuthalAvg g p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ azimuthalAvg g p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ γ' in (0 : ℝ)..(2 * π), g (scatteringCos p.2 p.1 0 γ') := by
    ext p; exact azimuthalAvg_eq_single_integral g p.1 p.2
  rw [hfun]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
  have hsc : (fun q : (ℝ × ℝ) × ℝ ↦ scatteringCos q.1.2 q.1.1 0 q.2) =
      fun q : (ℝ × ℝ) × ℝ ↦
        Real.cos (0 - q.2) * Real.sqrt ((1 - q.1.2 ^ 2) * (1 - q.1.1 ^ 2)) +
          q.1.2 * q.1.1 := by ext q; exact scatteringCos_def q.1.2 q.1.1 0 q.2
  exact hg.comp (by rw [hsc]; fun_prop)

private theorem integral_swap_Icc {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ μ in (-1 : ℝ)..1, ∫ μ' in (-1 : ℝ)..1, F (μ, μ') =
      ∫ μ' in (-1 : ℝ)..1, ∫ μ in (-1 : ℝ)..1, F (μ, μ') := by
  refine intervalIntegral_intervalIntegral_swap ?_
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private theorem integral_pow_Icc (n : ℕ) :
    ∫ μ in (-1 : ℝ)..1, μ ^ n = (1 ^ (n + 1) - (-1 : ℝ) ^ (n + 1)) / (n + 1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (n + 1)) (x ^ n) x := by
    intro x
    have hp := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    refine hp.congr_deriv ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ ↦ hderiv x) (ii (-1) 1 (continuous_pow n))]
  ring

private theorem integral_id_Icc : ∫ μ in (-1 : ℝ)..1, μ = 0 := by
  simpa using integral_pow_Icc 1

private theorem integral_sq_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = 2 / 3 := by
  rw [integral_pow_Icc 2]; norm_num

private theorem integral_three_mul_sq_sub_one :
    ∫ μ in (-1 : ℝ)..1, (3 * μ ^ 2 - 1 : ℝ) = 0 := by
  rw [intervalIntegral.integral_sub
      (ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ 3 * μ ^ 2))
      (ii (-1) 1 continuous_const),
    intervalIntegral.integral_const_mul, integral_sq_Icc, intervalIntegral.integral_const]
  norm_num

private theorem integral_mul_three_mul_sq_sub_one :
    ∫ μ in (-1 : ℝ)..1, μ * (3 * μ ^ 2 - 1 : ℝ) = 0 := by
  have hexp : (fun μ : ℝ ↦ μ * (3 * μ ^ 2 - 1)) = fun μ : ℝ ↦ 3 * μ ^ 3 - μ := by ext μ; ring
  rw [hexp, intervalIntegral.integral_sub
      (ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ 3 * μ ^ 3))
      (ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ μ)),
    intervalIntegral.integral_const_mul, integral_pow_Icc 3, integral_id_Icc]
  norm_num

private theorem continuous_residualFactor {fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    Continuous (fun μ : ℝ ↦ residualFactor fs ψ x μ) := by
  have hfn : (fun μ : ℝ ↦ residualFactor fs ψ x μ) =
      fun μ : ℝ ↦
        (∫ μ' in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ') /
          (∫ μ' in (-1 : ℝ)..1, ψ x μ') :=
    funext (residualFactor_def fs ψ x)
  rw [hfn]
  refine Continuous.div_const ?_ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-1) 1
  exact ((continuous_azimuthalAvg (continuous_phaseResidual hfs)).comp
    continuous_swap).mul (hψ.comp continuous_snd)

private theorem continuous_prolongedScatteringRHS {σs fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    {φ J : ℝ → ℝ} {x : ℝ} (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    Continuous (fun μ : ℝ ↦ prolongedScatteringRHS σs fs ψ φ J x μ) := by
  have hfn : (fun μ : ℝ ↦ prolongedScatteringRHS σs fs ψ φ J x μ) =
      fun μ : ℝ ↦
        (1 / (4 * π)) * σs x *
          (phaseLegendreCoeff fs 0 +
            (5 / 4) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) *
              (3 * eddingtonFactor ψ x - 1) +
            2 * residualFactor fs ψ x μ) * φ x +
          (3 / (4 * π)) * σs x * phaseLegendreCoeff fs 1 * μ * J x :=
    funext (prolongedScatteringRHS_def σs fs ψ φ J x)
  rw [hfn]
  have hres := continuous_residualFactor hfs hψ
  fun_prop

private theorem integral_residualFactor_eq_zero {fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    ∫ μ in (-1 : ℝ)..1, residualFactor fs ψ x μ = 0 := by
  simp_rw [residualFactor_def, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ azimuthalAvg (phaseResidual fs) p.2 p.1 * ψ x p.2) :=
    ((continuous_azimuthalAvg (continuous_phaseResidual hfs)).comp continuous_swap).mul
      (hψ.comp continuous_snd)
  rw [integral_swap_Icc hcont]
  have hinner : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ μ in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ') = 0 := by
    intro μ' hμ'; rw [Set.uIcc_of_le (by norm_num)] at hμ'
    rw [intervalIntegral.integral_mul_const,
      integral_azimuthalAvg_phaseResidual_eq_zero hfs hμ', zero_mul]
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero, zero_mul]

private theorem integral_mul_residualFactor_eq_zero {fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    ∫ μ in (-1 : ℝ)..1, μ * residualFactor fs ψ x μ = 0 := by
  have hmul : (fun μ : ℝ ↦ μ * residualFactor fs ψ x μ) =
      fun μ : ℝ ↦
        (∫ μ' in (-1 : ℝ)..1, μ * (azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ')) *
          (∫ μ' in (-1 : ℝ)..1, ψ x μ')⁻¹ := by
    ext μ
    rw [residualFactor_def, div_eq_mul_inv, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  rw [hmul, intervalIntegral.integral_mul_const]
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ p.1 * (azimuthalAvg (phaseResidual fs) p.2 p.1 * ψ x p.2)) :=
    continuous_fst.mul
      (((continuous_azimuthalAvg (continuous_phaseResidual hfs)).comp continuous_swap).mul
        (hψ.comp continuous_snd))
  rw [integral_swap_Icc hcont]
  have hinner : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ μ in (-1 : ℝ)..1, μ * (azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ')) = 0 := by
    intro μ' hμ'; rw [Set.uIcc_of_le (by norm_num)] at hμ'
    have hassoc : (fun μ : ℝ ↦ μ * (azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ')) =
        fun μ : ℝ ↦ (μ * azimuthalAvg (phaseResidual fs) μ' μ) * ψ x μ' := by ext μ; ring
    rw [hassoc, intervalIntegral.integral_mul_const,
      integral_mul_azimuthalAvg_phaseResidual_eq_zero hfs hμ', zero_mul]
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_zero, zero_mul]

/-- Exact equivalence between the nonlinear prolonged scattering operator and the azimuthally
integrated direct scattering operator when $\phi = \phi[\psi]$, $J = J[\psi]$, and
$\phi[\psi](x) \ne 0$. -/
theorem prolongedScatteringRHS_eq_directScatteringRHS {σs fs : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x))
    (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) (hflux : scalarFlux ψ x ≠ 0) :
    prolongedScatteringRHS σs fs ψ (scalarFlux ψ) (angularCurrent ψ) x μ =
      directScatteringRHS σs fs ψ x μ := by
  have hI0 : (∫ μ' in (-1 : ℝ)..1, ψ x μ') ≠ 0 := by
    rw [scalarFlux_def] at hflux; exact right_ne_zero_of_mul hflux
  have hcongr : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      azimuthalAvg fs μ' μ * ψ x μ' =
        ((1 / 2) * phaseLegendreCoeff fs 0 * ψ x μ' +
          (3 / 2) * phaseLegendreCoeff fs 1 * μ * (μ' * ψ x μ') +
          (5 / 8) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) *
            (3 * (μ' ^ 2 * ψ x μ') - ψ x μ')) +
        azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ' := by
    intro μ' hμ'; rw [Set.uIcc_of_le (by norm_num)] at hμ'
    rw [azimuthalAvg_phaseFunction_eq hfs hμ' hμ]; ring
  have hi0 : IntervalIntegrable (fun μ' : ℝ ↦ ψ x μ') volume (-1) 1 := ii (-1) 1 hψ
  have hi1 : IntervalIntegrable (fun μ' : ℝ ↦ μ' * ψ x μ') volume (-1) 1 :=
    ii (-1) 1 (continuous_id.mul hψ)
  have hi2 : IntervalIntegrable (fun μ' : ℝ ↦ μ' ^ 2 * ψ x μ') volume (-1) 1 :=
    ii (-1) 1 ((continuous_pow 2).mul hψ)
  have hires : IntervalIntegrable
      (fun μ' : ℝ ↦ azimuthalAvg (phaseResidual fs) μ' μ * ψ x μ') volume (-1) 1 :=
    ii (-1) 1 (((continuous_azimuthalAvg (continuous_phaseResidual hfs)).comp
      (continuous_id.prodMk continuous_const)).mul hψ)
  have ht0 := hi0.const_mul ((1 / 2) * phaseLegendreCoeff fs 0)
  have ht1 := hi1.const_mul ((3 / 2) * phaseLegendreCoeff fs 1 * μ)
  have ht2 := ((hi2.const_mul 3).sub hi0).const_mul
    ((5 / 8) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1))
  rw [directScatteringRHS_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add ((ht0.add ht1).add ht2) hires,
    intervalIntegral.integral_add (ht0.add ht1) ht2,
    intervalIntegral.integral_add ht0 ht1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi2.const_mul 3) hi0,
    intervalIntegral.integral_const_mul,
    prolongedScatteringRHS_def, scalarFlux_def, angularCurrent_def,
    eddingtonFactor_def, residualFactor_def]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hI0, hpi]; ring

/-- The $0$-th polar moment of `prolongedScatteringRHS` equals
$\sigma_{s,0}(x)\phi(x)$ for arbitrary $(\phi, J)$ even before equivalence. -/
theorem moment0_prolongedScatteringRHS {σs fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    {φ J : ℝ → ℝ} {x : ℝ} (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    2 * π * ∫ μ in (-1 : ℝ)..1, prolongedScatteringRHS σs fs ψ φ J x μ =
      anisotropicCrossSection σs fs 0 x * φ x := by
  have hexp : (fun μ : ℝ ↦ prolongedScatteringRHS σs fs ψ φ J x μ) =
      fun μ : ℝ ↦
        ((1 / (4 * π)) * σs x * phaseLegendreCoeff fs 0 * φ x * 1 +
          (1 / (4 * π)) * σs x * (5 / 4) * phaseLegendreCoeff fs 2 *
            (3 * eddingtonFactor ψ x - 1) * φ x * (3 * μ ^ 2 - 1) +
          (1 / (4 * π)) * σs x * 2 * φ x * residualFactor fs ψ x μ) +
          (3 / (4 * π)) * σs x * phaseLegendreCoeff fs 1 * J x * μ := by
    ext μ; rw [prolongedScatteringRHS_def]; ring
  have hi0 := ii (-1) 1 (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  have hi2 := ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ (3 * μ ^ 2 - 1 : ℝ))
  have hires := ii (-1) 1 (continuous_residualFactor hfs hψ)
  have hi1 := ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ μ)
  rw [hexp,
    intervalIntegral.integral_add
      (((hi0.const_mul _).add (hi2.const_mul _)).add (hires.const_mul _)) (hi1.const_mul _),
    intervalIntegral.integral_add ((hi0.const_mul _).add (hi2.const_mul _)) (hires.const_mul _),
    intervalIntegral.integral_add (hi0.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul, mul_one,
    integral_three_mul_sq_sub_one, integral_residualFactor_eq_zero hfs hψ, integral_id_Icc,
    anisotropicCrossSection_def]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- The $1$-st polar moment of `prolongedScatteringRHS` equals
$\sigma_{s,1}(x)J(x)$ for arbitrary $(\phi, J)$ even before equivalence. -/
theorem moment1_prolongedScatteringRHS {σs fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    {φ J : ℝ → ℝ} {x : ℝ} (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    2 * π * ∫ μ in (-1 : ℝ)..1, μ * prolongedScatteringRHS σs fs ψ φ J x μ =
      anisotropicCrossSection σs fs 1 x * J x := by
  have hexp : (fun μ : ℝ ↦ μ * prolongedScatteringRHS σs fs ψ φ J x μ) =
      fun μ : ℝ ↦
        ((1 / (4 * π)) * σs x * phaseLegendreCoeff fs 0 * φ x * μ +
          (1 / (4 * π)) * σs x * (5 / 4) * phaseLegendreCoeff fs 2 *
            (3 * eddingtonFactor ψ x - 1) * φ x * (μ * (3 * μ ^ 2 - 1)) +
          (1 / (4 * π)) * σs x * 2 * φ x * (μ * residualFactor fs ψ x μ)) +
          (3 / (4 * π)) * σs x * phaseLegendreCoeff fs 1 * J x * μ ^ 2 := by
    ext μ; rw [prolongedScatteringRHS_def]; ring
  have hi1 := ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ μ)
  have hi3 := ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ μ * (3 * μ ^ 2 - 1 : ℝ))
  have hires : IntervalIntegrable (fun μ : ℝ ↦ μ * residualFactor fs ψ x μ) volume (-1) 1 :=
    ii (-1) 1 (continuous_id.mul (continuous_residualFactor hfs hψ))
  have hi2 : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2) volume (-1) 1 :=
    ii (-1) 1 (continuous_pow 2)
  rw [hexp,
    intervalIntegral.integral_add
      (((hi1.const_mul _).add (hi3.const_mul _)).add (hires.const_mul _)) (hi2.const_mul _),
    intervalIntegral.integral_add ((hi1.const_mul _).add (hi3.const_mul _)) (hires.const_mul _),
    intervalIntegral.integral_add (hi1.const_mul _) (hi3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_Icc, integral_mul_three_mul_sq_sub_one, integral_mul_residualFactor_eq_zero hfs hψ,
    integral_sq_Icc, anisotropicCrossSection_def]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- The $0$-th polar moment of `directScatteringRHS` equals
$\sigma_{s,0}(x)\phi[\psi](x)$. -/
theorem moment0_directScatteringRHS {σs fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    2 * π * ∫ μ in (-1 : ℝ)..1, directScatteringRHS σs fs ψ x μ =
      anisotropicCrossSection σs fs 0 x * scalarFlux ψ x := by
  simp_rw [directScatteringRHS_def]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ azimuthalAvg fs p.2 p.1 * ψ x p.2) :=
    ((continuous_azimuthalAvg hfs).comp continuous_swap).mul (hψ.comp continuous_snd)
  rw [intervalIntegral.integral_const_mul, integral_swap_Icc hcont]
  have hinner : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ μ in (-1 : ℝ)..1, azimuthalAvg fs μ' μ * ψ x μ') =
        phaseLegendreCoeff fs 0 * ψ x μ' := by
    intro μ' hμ'; rw [Set.uIcc_of_le (by norm_num)] at hμ'
    rw [intervalIntegral.integral_mul_const, integral_azimuthalAvg_eq hfs hμ',
      phaseLegendreCoeff_def]
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    anisotropicCrossSection_def, scalarFlux_def]
  ring

/-- The $1$-st polar moment of `directScatteringRHS` equals
$\sigma_{s,1}(x)J[\psi](x)$. -/
theorem moment1_directScatteringRHS {σs fs : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {x : ℝ}
    (hfs : Continuous fs) (hψ : Continuous (ψ x)) :
    2 * π * ∫ μ in (-1 : ℝ)..1, μ * directScatteringRHS σs fs ψ x μ =
      anisotropicCrossSection σs fs 1 x * angularCurrent ψ x := by
  have hmul : (fun μ : ℝ ↦ μ * directScatteringRHS σs fs ψ x μ) =
      fun μ : ℝ ↦ σs x * ∫ μ' in (-1 : ℝ)..1, μ * (azimuthalAvg fs μ' μ * ψ x μ') := by
    ext μ; rw [directScatteringRHS_def, mul_left_comm, ← intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 * (azimuthalAvg fs p.2 p.1 * ψ x p.2)) :=
    continuous_fst.mul
      (((continuous_azimuthalAvg hfs).comp continuous_swap).mul (hψ.comp continuous_snd))
  rw [hmul, intervalIntegral.integral_const_mul, integral_swap_Icc hcont]
  have hinner : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ μ in (-1 : ℝ)..1, μ * (azimuthalAvg fs μ' μ * ψ x μ')) =
        phaseLegendreCoeff fs 1 * (μ' * ψ x μ') := by
    intro μ' hμ'; rw [Set.uIcc_of_le (by norm_num)] at hμ'
    have hassoc : (fun μ : ℝ ↦ μ * (azimuthalAvg fs μ' μ * ψ x μ')) =
        fun μ : ℝ ↦ (μ * azimuthalAvg fs μ' μ) * ψ x μ' := by ext μ; ring
    rw [hassoc, intervalIntegral.integral_mul_const, integral_mul_azimuthalAvg_eq hfs hμ',
      phaseLegendreCoeff_def]
    simp only [Polynomial.legendre_one, Polynomial.eval_X]
    rw [intervalIntegral.integral_congr (fun t _ ↦ mul_comm t (fs t))]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    anisotropicCrossSection_def, angularCurrent_def]
  ring

end NonlinearProlongation

section ContinuousNSMSystem

/-- Steady-state one-group 1D slab Boltzmann transport equation (BTE) with anisotropic scattering
and inflow boundary conditions on $x \in [0, X]$, $\mu \in [-1, 1]$. -/
def HoldsContinuousBTE (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
      directScatteringRHS σs fs ψ x μ + (1 / (4 * π)) * q x) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)

/-- Characterization of `HoldsContinuousBTE`. -/
@[simp]
theorem HoldsContinuousBTE_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (ψ : ℝ → ℝ → ℝ) :
    HoldsContinuousBTE σt σs fs q ψInPos ψInNeg X ψ ↔
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
          directScatteringRHS σs fs ψ x μ + (1 / (4 * π)) * q x) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :=
  Iff.rfl

/-- High-order transport equation of the continuous NSM system with nonlinear prolonged scattering
operator and inflow boundary conditions on $x \in [0, X]$, $\mu \in [-1, 1]$. -/
def HoldsContinuousHighOrder (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
      prolongedScatteringRHS σs fs ψ φ J x μ + (1 / (4 * π)) * q x) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)

/-- Characterization of `HoldsContinuousHighOrder`. -/
@[simp]
theorem HoldsContinuousHighOrder_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ ↔
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
          prolongedScatteringRHS σs fs ψ φ J x μ + (1 / (4 * π)) * q x) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :=
  Iff.rfl

/-- Continuous low-order second-moment (LOSM) differential equations and Marshak boundary
conditions on $x \in [0, X]$. -/
def HoldsContinuousLOSM (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 X,
    deriv J x + (σt x - anisotropicCrossSection σs fs 0 x) * φ x = q x) ∧
  (∀ x ∈ Set.Icc 0 X,
    (1 / 3) * deriv φ x + (σt x - anisotropicCrossSection σs fs 1 x) * J x =
      deriv (secondMomentClosure ψ) x) ∧
  (J 0 = -(1 / 2) * φ 0 + 2 * inflowCurrentPos ψInPos + boundaryClosureB0 ψ) ∧
  (J X = (1 / 2) * φ X + 2 * inflowCurrentNeg ψInNeg - boundaryClosureBX ψ X)

/-- Characterization of `HoldsContinuousLOSM`. -/
@[simp]
theorem HoldsContinuousLOSM_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X φ J ψ ↔
      (∀ x ∈ Set.Icc 0 X,
        deriv J x + (σt x - anisotropicCrossSection σs fs 0 x) * φ x = q x) ∧
      (∀ x ∈ Set.Icc 0 X,
        (1 / 3) * deriv φ x + (σt x - anisotropicCrossSection σs fs 1 x) * J x =
          deriv (secondMomentClosure ψ) x) ∧
      (J 0 = -(1 / 2) * φ 0 + 2 * inflowCurrentPos ψInPos + boundaryClosureB0 ψ) ∧
      (J X = (1 / 2) * φ X + 2 * inflowCurrentNeg ψInNeg - boundaryClosureBX ψ X) :=
  Iff.rfl

/-- Energy identity for the homogeneous pure-absorber $P_1$ system with vacuum Marshak boundary
conditions:
$\frac{1}{2}\delta\phi(0)^2 + \frac{1}{2}\delta\phi(X)^2 +
\int_0^X \sigma_t(x)(\delta\phi(x)^2 + 3\delta J(x)^2)\,dx = 0$. -/
theorem continuousPureAbsorberP1_energy_identity {σt δφ δJ : ℝ → ℝ} {X : ℝ}
    (hX : 0 ≤ X) (hφ : ContDiff ℝ 1 δφ) (hJ : ContDiff ℝ 1 δJ)
    (heq0 : ∀ x ∈ Set.Icc 0 X, deriv δJ x + σt x * δφ x = 0)
    (heq1 : ∀ x ∈ Set.Icc 0 X, (1 / 3) * deriv δφ x + σt x * δJ x = 0)
    (hbc0 : δJ 0 = -(1 / 2) * δφ 0) (hbcX : δJ X = (1 / 2) * δφ X) :
    (1 / 2) * δφ 0 ^ 2 + (1 / 2) * δφ X ^ 2 +
      ∫ x in (0 : ℝ)..X, σt x * (δφ x ^ 2 + 3 * δJ x ^ 2) = 0 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ δφ y * δJ y) (deriv δφ x * δJ x + δφ x * deriv δJ x) x :=
    fun x ↦ (hφ.differentiable one_ne_zero x).hasDerivAt.mul
      (hJ.differentiable one_ne_zero x).hasDerivAt
  have hint_cont : Continuous (fun x : ℝ ↦ deriv δφ x * δJ x + δφ x * deriv δJ x) :=
    ((hφ.continuous_deriv le_rfl).mul hJ.continuous).add
      (hφ.continuous.mul (hJ.continuous_deriv le_rfl))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := X)
    (fun x _ ↦ hderiv x) (hint_cont.intervalIntegrable 0 X)
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) X,
      deriv δφ x * δJ x + δφ x * deriv δJ x = -(σt x * (δφ x ^ 2 + 3 * δJ x ^ 2)) := by
    intro x hx; rw [Set.uIcc_of_le hX] at hx
    have h0 := heq0 x hx; have h1 := heq1 x hx
    linear_combination 3 * δJ x * h1 + δφ x * h0
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, hbcX, hbc0] at hftc
  linear_combination -hftc

/-- Uniqueness for the homogeneous pure-absorber $P_1$ system with positive total cross section
$\sigma_t > 0$ and vacuum Marshak boundary conditions: $\delta\phi = 0$ and $\delta J = 0$ on
$[0, X]$. -/
theorem continuousPureAbsorberP1_eq_zero {σt δφ δJ : ℝ → ℝ} {X : ℝ}
    (hX : 0 ≤ X) (hσt_cont : ContinuousOn σt (Set.Icc 0 X))
    (hσt_pos : ∀ x ∈ Set.Icc 0 X, 0 < σt x)
    (hφ : ContDiff ℝ 1 δφ) (hJ : ContDiff ℝ 1 δJ)
    (heq0 : ∀ x ∈ Set.Icc 0 X, deriv δJ x + σt x * δφ x = 0)
    (heq1 : ∀ x ∈ Set.Icc 0 X, (1 / 3) * deriv δφ x + σt x * δJ x = 0)
    (hbc0 : δJ 0 = -(1 / 2) * δφ 0) (hbcX : δJ X = (1 / 2) * δφ X) :
    ∀ x ∈ Set.Icc 0 X, δφ x = 0 ∧ δJ x = 0 := by
  let g : ℝ → ℝ := fun x ↦ σt x * (δφ x ^ 2 + 3 * δJ x ^ 2)
  have henergy := continuousPureAbsorberP1_energy_identity hX hφ hJ heq0 heq1 hbc0 hbcX
  have hg_nonneg : ∀ x ∈ Set.Icc 0 X, 0 ≤ g x := fun x hx ↦
    mul_nonneg (hσt_pos x hx).le (by positivity)
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..X, g x :=
    intervalIntegral.integral_nonneg (μ := volume) hX hg_nonneg
  have h0_nonneg : 0 ≤ (1 / 2 : ℝ) * δφ 0 ^ 2 := by positivity
  have hX_nonneg : 0 ≤ (1 / 2 : ℝ) * δφ X ^ 2 := by positivity
  have hint_zero : ∫ x in (0 : ℝ)..X, g x = 0 := by linarith
  have hφ0 : δφ 0 = 0 := by nlinarith
  have hφX : δφ X = 0 := by nlinarith
  have hJ0 : δJ 0 = 0 := by rw [hbc0, hφ0, mul_zero]
  have hJX : δJ X = 0 := by rw [hbcX, hφX, mul_zero]
  have hg_cont : ContinuousOn g (Set.Icc 0 X) :=
    hσt_cont.mul ((hφ.continuous.pow 2).add
      (continuous_const.mul (hJ.continuous.pow 2))).continuousOn
  have hg_Ioo : ∀ x ∈ Set.Ioo 0 X, g x = 0 := by
    intro x hx; by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hg_nonneg x ⟨hx.1.le, hx.2.le⟩) (Ne.symm hne)
    let V : Set ℝ := Set.Ioo 0 X ∩ g ⁻¹' Set.Ioi 0
    have hV_pos : 0 < volume V :=
      ((hg_cont.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage
        isOpen_Ioo isOpen_Ioi).measure_pos volume ⟨x, hx, hpos⟩
    have hsupp_pos : 0 < volume (Function.support g ∩ Set.Ioc 0 X) :=
      hV_pos.trans_le (measure_mono fun y hy ↦
        ⟨Function.mem_support.mpr hy.2.ne', ⟨hy.1.1, hy.1.2.le⟩⟩)
    have hae_nn : 0 ≤ᵐ[volume.restrict (Set.uIoc 0 X)] g := by
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
      rw [Set.uIoc_of_le hX] at hy; exact hg_nonneg y ⟨hy.1.le, hy.2⟩
    have hint_pos := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hae_nn
      (hg_cont.intervalIntegrable_of_Icc hX)).mpr ⟨hx.1.trans hx.2, hsupp_pos⟩
    linarith
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h0x
  · exact ⟨hφ0, hJ0⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hxX
    · exact ⟨hφX, hJX⟩
    · have hsum : δφ x ^ 2 + 3 * δJ x ^ 2 = 0 :=
        (mul_eq_zero.mp (hg_Ioo x ⟨h0x, hxX⟩)).resolve_left (hσt_pos x hx).ne'
      exact ⟨by nlinarith, by nlinarith⟩

private theorem hasDerivAt_integral_mul_weight (ψ : ℝ → ℝ → ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1))
    (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ μ in (-1 : ℝ)..1, w μ * ψ x μ)
      (∫ μ in (-1 : ℝ)..1, w μ * deriv (fun y ↦ ψ y μ) x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x μ ↦ w μ * ψ x μ
  let F' : ℝ → ℝ → ℝ := fun x μ ↦ w μ * deriv (fun y ↦ ψ y μ) x
  have hF_cont : Continuous F.uncurry := (hw.comp continuous_snd).mul hψ_cont
  have hF'_cont : Continuous F'.uncurry := (hw.comp continuous_snd).mul hψ_deriv_cont
  let K : Set (ℝ × ℝ) := Metric.closedBall x₀ 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn
    ⟨(x₀, 0), Metric.mem_closedBall_self zero_le_one, by norm_num⟩ hF'_cont.abs.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (μ := volume) (s := Metric.closedBall x₀ 1)
    (bound := fun _ ↦ |F' p₀.1 p₀.2|)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun x ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1) 1
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun μ hμ x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hμ
    have hle : |F'.uncurry (x, μ)| ≤ |F'.uncurry p₀| := hp₀ ⟨hx, ⟨hμ.1.le, hμ.2⟩⟩
    simpa [Real.norm_eq_abs, F', Function.uncurry] using hle
  · refine Filter.Eventually.of_forall fun μ hμ x _ ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hμ
    exact (hψ_diff μ ⟨hμ.1.le, hμ.2⟩ x).hasDerivAt.const_mul (w μ)

private theorem contDiff_moment_of_weight (ψ : ℝ → ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1)) :
    ContDiff ℝ 1 (fun x ↦ c * ∫ μ in (-1 : ℝ)..1, w μ * ψ x μ) := by
  let M : ℝ → ℝ := fun x ↦ c * ∫ μ in (-1 : ℝ)..1, w μ * ψ x μ
  let M' : ℝ → ℝ := fun x ↦ c * ∫ μ in (-1 : ℝ)..1, w μ * deriv (fun y ↦ ψ y μ) x
  have hhas : ∀ x : ℝ, HasDerivAt M (M' x) x := fun x ↦
    (hasDerivAt_integral_mul_weight ψ w hw hψ_cont hψ_diff hψ_deriv_cont x).const_mul c
  have hM'_cont : Continuous M' := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hw.comp continuous_snd).mul hψ_deriv_cont) (-1) 1)
  rw [contDiff_one_iff_deriv, show deriv M = M' from funext fun x ↦ (hhas x).deriv]
  exact ⟨fun x ↦ (hhas x).differentiableAt, hM'_cont⟩

private theorem contDiff_scalarFlux {ψ : ℝ → ℝ → ℝ}
    (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1)) :
    ContDiff ℝ 1 (scalarFlux ψ) := by
  have hfn : scalarFlux ψ = fun x ↦ (2 * π) * ∫ μ in (-1 : ℝ)..1, (1 : ℝ) * ψ x μ := by
    ext x; simp [scalarFlux_def]
  rw [hfn]
  exact contDiff_moment_of_weight ψ (2 * π) (fun _ ↦ 1) continuous_const
    hψ_cont hψ_diff hψ_deriv_cont

private theorem contDiff_angularCurrent {ψ : ℝ → ℝ → ℝ}
    (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1)) :
    ContDiff ℝ 1 (angularCurrent ψ) := by
  rw [show angularCurrent ψ = fun x ↦ (2 * π) * ∫ μ in (-1 : ℝ)..1, μ * ψ x μ from
    funext (angularCurrent_def ψ)]
  exact contDiff_moment_of_weight ψ (2 * π) (fun μ ↦ μ) continuous_id
    hψ_cont hψ_diff hψ_deriv_cont

private theorem transport_lhs_moments {σt : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1))
    (x : ℝ) :
    (2 * π * ∫ μ in (-1 : ℝ)..1, μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
        deriv (angularCurrent ψ) x + σt x * scalarFlux ψ x) ∧
    (2 * π * ∫ μ in (-1 : ℝ)..1, μ * (μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ) =
        (1 / 3) * deriv (scalarFlux ψ) x - deriv (secondMomentClosure ψ) x +
          σt x * angularCurrent ψ x) := by
  have hd_cont : Continuous (fun μ : ℝ ↦ deriv (fun y ↦ ψ y μ) x) :=
    hψ_deriv_cont.comp (continuous_const.prodMk continuous_id)
  have hψx_cont : Continuous (ψ x) :=
    hψ_cont.comp (continuous_const.prodMk continuous_id)
  have hd0_int : IntervalIntegrable (fun μ : ℝ ↦ deriv (fun y ↦ ψ y μ) x) volume (-1) 1 :=
    ii (-1) 1 hd_cont
  have hd1_int : IntervalIntegrable (fun μ : ℝ ↦ μ * deriv (fun y ↦ ψ y μ) x) volume (-1) 1 :=
    ii (-1) 1 (continuous_id.mul hd_cont)
  have hd2_int :
      IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2 * deriv (fun y ↦ ψ y μ) x) volume (-1) 1 :=
    ii (-1) 1 ((continuous_pow 2).mul hd_cont)
  have hψ0_int : IntervalIntegrable (fun μ : ℝ ↦ σt x * ψ x μ) volume (-1) 1 :=
    ii (-1) 1 (continuous_const.mul hψx_cont)
  have hψ1_int : IntervalIntegrable (fun μ : ℝ ↦ σt x * (μ * ψ x μ)) volume (-1) 1 :=
    ii (-1) 1 (continuous_const.mul (continuous_id.mul hψx_cont))
  have hJ_deriv : deriv (angularCurrent ψ) x =
      2 * π * ∫ μ in (-1 : ℝ)..1, μ * deriv (fun y ↦ ψ y μ) x :=
    (hasDerivAt_integral_mul_weight ψ (fun μ : ℝ ↦ μ) continuous_id
      hψ_cont hψ_diff hψ_deriv_cont x).const_mul (2 * π) |>.deriv
  have hφ_deriv : deriv (scalarFlux ψ) x =
      2 * π * ∫ μ in (-1 : ℝ)..1, deriv (fun y ↦ ψ y μ) x := by
    have h1 : HasDerivAt (fun z ↦ ∫ μ in (-1 : ℝ)..1, (1 : ℝ) * ψ z μ)
        (∫ μ in (-1 : ℝ)..1, (1 : ℝ) * deriv (fun y ↦ ψ y μ) x) x :=
      hasDerivAt_integral_mul_weight ψ (fun _ : ℝ ↦ (1 : ℝ)) continuous_const
        hψ_cont hψ_diff hψ_deriv_cont x
    have h2 := (h1.const_mul (2 * π)).deriv
    simp only [one_mul] at h2
    exact h2
  have hP_deriv : deriv (secondMomentClosure ψ) x =
      (2 * π / 3) * ∫ μ in (-1 : ℝ)..1, (1 - 3 * μ ^ 2) * deriv (fun y ↦ ψ y μ) x :=
    (hasDerivAt_integral_mul_weight ψ (fun μ : ℝ ↦ 1 - 3 * μ ^ 2)
      (continuous_const.sub (continuous_const.mul (continuous_pow 2)))
      hψ_cont hψ_diff hψ_deriv_cont x).const_mul (2 * π / 3) |>.deriv
  have hP_eq := secondMomentClosure_eq (ψ := fun _ μ ↦ deriv (fun y ↦ ψ y μ) x) (x := 0) hd0_int
  rw [secondMomentClosure_def, scalarFlux_def] at hP_eq
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_add hd1_int hψ0_int,
      intervalIntegral.integral_const_mul, hJ_deriv, scalarFlux_def]
    ring
  · have hexp : (fun μ : ℝ ↦ μ * (μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ)) =
        fun μ : ℝ ↦ μ ^ 2 * deriv (fun y ↦ ψ y μ) x + σt x * (μ * ψ x μ) := by ext μ; ring
    rw [hexp, intervalIntegral.integral_add hd2_int hψ1_int,
      intervalIntegral.integral_const_mul, hφ_deriv, hP_deriv, angularCurrent_def]
    linear_combination hP_eq

private theorem deriv_eqOn_Icc_of_eqOn {f g : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (heq : ∀ x ∈ Set.Icc 0 X, f x = g x) :
    ∀ x ∈ Set.Icc 0 X, deriv f x = deriv g x := by
  have hIoo : Set.EqOn (deriv f) (deriv g) (Set.Ioo 0 X) := fun x hx ↦
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      heq y ⟨hy.1.le, hy.2.le⟩).deriv_eq
  have hsub : Set.Icc 0 X ⊆ closure (Set.Ioo 0 X) := by
    rw [closure_Ioo (hX.ne : (0 : ℝ) ≠ X)]
  exact hIoo.of_subset_closure (hf.continuous_deriv le_rfl).continuousOn
    (hg.continuous_deriv le_rfl).continuousOn Set.Ioo_subset_Icc_self hsub

private theorem integral_transport_source_moments (q : ℝ → ℝ) (x : ℝ) :
    (2 * π * ∫ (_ : ℝ) in (-1 : ℝ)..1, ((1 / (4 * π)) * q x : ℝ) = q x) ∧
    (2 * π * ∫ μ in (-1 : ℝ)..1, μ * ((1 / (4 * π)) * q x : ℝ) = 0) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul]
    field_simp [hpi]; ring
  · have hmul : (fun μ : ℝ ↦ μ * ((1 / (4 * π)) * q x)) =
        fun μ : ℝ ↦ ((1 / (4 * π)) * q x) * μ := by ext μ; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_id_Icc]; norm_num

/-- Any smooth solution of the continuous high-order transport equation satisfies the two
differential moment equations of the LOSM system for arbitrary $(\phi, J)$. -/
theorem continuousHighOrder_implies_moment_eqs {σt σs fs q ψInPos ψInNeg φ J : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ} {X : ℝ}
    (hfs : Continuous fs)
    (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1))
    (hho : HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ) :
    (∀ x ∈ Set.Icc 0 X,
      deriv (angularCurrent ψ) x + σt x * scalarFlux ψ x =
        anisotropicCrossSection σs fs 0 x * φ x + q x) ∧
    (∀ x ∈ Set.Icc 0 X,
      (1 / 3) * deriv (scalarFlux ψ) x + σt x * angularCurrent ψ x =
        anisotropicCrossSection σs fs 1 x * J x + deriv (secondMomentClosure ψ) x) := by
  rcases hho with ⟨hpde, _, _⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hψx : Continuous (ψ x) := hψ_cont.comp (continuous_const.prodMk continuous_id)
    have hcongr0 : ∀ μ ∈ Set.uIcc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
          prolongedScatteringRHS σs fs ψ φ J x μ + (1 / (4 * π)) * q x := by
      intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ; exact hpde x hx μ hμ
    have hi_rhs : IntervalIntegrable
        (fun μ : ℝ ↦ prolongedScatteringRHS σs fs ψ φ J x μ) volume (-1) 1 :=
      ii (-1) 1 (continuous_prolongedScatteringRHS hfs hψx)
    have hi_q : IntervalIntegrable (fun _ : ℝ ↦ (1 / (4 * π)) * q x) volume (-1) 1 :=
      ii (-1) 1 continuous_const
    have hlhs := (transport_lhs_moments (σt := σt) hψ_cont hψ_diff hψ_deriv_cont x).1
    rw [intervalIntegral.integral_congr hcongr0, intervalIntegral.integral_add hi_rhs hi_q,
      mul_add, moment0_prolongedScatteringRHS hfs hψx,
      (integral_transport_source_moments q x).1] at hlhs
    exact hlhs.symm
  · have hψx : Continuous (ψ x) := hψ_cont.comp (continuous_const.prodMk continuous_id)
    have hcongr1 : ∀ μ ∈ Set.uIcc (-1 : ℝ) 1,
        μ * (μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ) =
          μ * prolongedScatteringRHS σs fs ψ φ J x μ + μ * ((1 / (4 * π)) * q x) := by
      intro μ hμ; rw [Set.uIcc_of_le (by norm_num)] at hμ; rw [hpde x hx μ hμ]; ring
    have hi_rhs : IntervalIntegrable
        (fun μ : ℝ ↦ μ * prolongedScatteringRHS σs fs ψ φ J x μ) volume (-1) 1 :=
      ii (-1) 1 (continuous_id.mul (continuous_prolongedScatteringRHS hfs hψx))
    have hi_q : IntervalIntegrable (fun μ : ℝ ↦ μ * ((1 / (4 * π)) * q x)) volume (-1) 1 :=
      ii (-1) 1 (by fun_prop)
    have hlhs := (transport_lhs_moments (σt := σt) hψ_cont hψ_diff hψ_deriv_cont x).2
    rw [intervalIntegral.integral_congr hcongr1, intervalIntegral.integral_add hi_rhs hi_q,
      mul_add, moment1_prolongedScatteringRHS hfs hψx,
      (integral_transport_source_moments q x).2, add_zero] at hlhs
    linear_combination -hlhs

/-- Equivalence between the continuous nonlinear second-moment (NSM) system (coupled high-order
equation and LOSM equations) and the steady-state 1D slab Boltzmann transport equation on $[0, X]$
when $\sigma_t > 0$ and $\phi[\psi] \ne 0$. -/
theorem continuousNSM_iff_bte {σt σs fs q ψInPos ψInNeg φ J : ℝ → ℝ}
    {ψ : ℝ → ℝ → ℝ} {X : ℝ}
    (hX : 0 < X) (hσt_cont : ContinuousOn σt (Set.Icc 0 X))
    (hσt_pos : ∀ x ∈ Set.Icc 0 X, 0 < σt x)
    (hfs : Continuous fs) (hφ : ContDiff ℝ 1 φ) (hJ : ContDiff ℝ 1 J)
    (hψ_cont : Continuous ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1))
    (hflux : ∀ x ∈ Set.Icc 0 X, scalarFlux ψ x ≠ 0) :
    (HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ ∧
        HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X φ J ψ) ↔
      (HoldsContinuousBTE σt σs fs q ψInPos ψInNeg X ψ ∧
        ∀ x ∈ Set.Icc 0 X, φ x = scalarFlux ψ x ∧ J x = angularCurrent ψ x) := by
  have hφψ_cd := contDiff_scalarFlux hψ_cont hψ_diff hψ_deriv_cont
  have hJψ_cd := contDiff_angularCurrent hψ_cont hψ_diff hψ_deriv_cont
  have hψ0_int := ii (-1) 1 (hψ_cont.comp (continuous_const.prodMk continuous_id) :
    Continuous (ψ 0))
  have hψX_int := ii (-1) 1 (hψ_cont.comp (continuous_const.prodMk continuous_id) :
    Continuous (ψ X))
  constructor
  · rintro ⟨hho, hlosm⟩
    have hmom := continuousHighOrder_implies_moment_eqs hfs hψ_cont hψ_diff hψ_deriv_cont hho
    rcases hho with ⟨hpde, hbc0, hbcX⟩
    rcases hlosm with ⟨hlosm0, hlosm1, hlosm_bc0, hlosm_bcX⟩
    let δφ : ℝ → ℝ := fun x ↦ scalarFlux ψ x - φ x
    let δJ : ℝ → ℝ := fun x ↦ angularCurrent ψ x - J x
    have hδ_eq0 : ∀ x ∈ Set.Icc 0 X, deriv δJ x + σt x * δφ x = 0 := by
      intro x hx
      have hd : deriv δJ x = deriv (angularCurrent ψ) x - deriv J x :=
        ((hJψ_cd.differentiable one_ne_zero x).hasDerivAt.sub
          (hJ.differentiable one_ne_zero x).hasDerivAt).deriv
      rw [hd]; have hm := hmom.1 x hx; have hl := hlosm0 x hx; linear_combination hm - hl
    have hδ_eq1 : ∀ x ∈ Set.Icc 0 X, (1 / 3) * deriv δφ x + σt x * δJ x = 0 := by
      intro x hx
      have hd : deriv δφ x = deriv (scalarFlux ψ) x - deriv φ x :=
        ((hφψ_cd.differentiable one_ne_zero x).hasDerivAt.sub
          (hφ.differentiable one_ne_zero x).hasDerivAt).deriv
      rw [hd]; have hm := hmom.2 x hx; have hl := hlosm1 x hx; linear_combination hm - hl
    have hδ_bc0 : δJ 0 = -(1 / 2) * δφ 0 := by
      have hm0 := marshak_left_identity hψ0_int hbc0
      dsimp only [δJ, δφ]; linear_combination hm0 - hlosm_bc0
    have hδ_bcX : δJ X = (1 / 2) * δφ X := by
      have hmX := marshak_right_identity hψX_int hbcX
      dsimp only [δJ, δφ]; linear_combination hmX - hlosm_bcX
    have hzero := continuousPureAbsorberP1_eq_zero hX.le hσt_cont hσt_pos
      (hφψ_cd.sub hφ) (hJψ_cd.sub hJ) hδ_eq0 hδ_eq1 hδ_bc0 hδ_bcX
    have hmatch : ∀ x ∈ Set.Icc 0 X, φ x = scalarFlux ψ x ∧ J x = angularCurrent ψ x :=
      fun x hx ↦ ⟨(sub_eq_zero.mp (hzero x hx).1).symm, (sub_eq_zero.mp (hzero x hx).2).symm⟩
    refine ⟨⟨fun x hx μ hμ ↦ ?_, hbc0, hbcX⟩, hmatch⟩
    have hprol := prolongedScatteringRHS_eq_directScatteringRHS (σs := σs) hfs
      (hψ_cont.comp (continuous_const.prodMk continuous_id)) hμ (hflux x hx)
    have hpde_x := hpde x hx μ hμ
    rw [prolongedScatteringRHS_def, (hmatch x hx).1, (hmatch x hx).2,
      ← prolongedScatteringRHS_def, hprol] at hpde_x
    exact hpde_x
  · rintro ⟨⟨hbte, hbc0, hbcX⟩, hmatch⟩
    have hho : HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ := by
      refine ⟨fun x hx μ hμ ↦ ?_, hbc0, hbcX⟩
      have hprol := prolongedScatteringRHS_eq_directScatteringRHS (σs := σs) hfs
        (hψ_cont.comp (continuous_const.prodMk continuous_id)) hμ (hflux x hx)
      rw [prolongedScatteringRHS_def, (hmatch x hx).1, (hmatch x hx).2,
        ← prolongedScatteringRHS_def, hprol]
      exact hbte x hx μ hμ
    have hmom := continuousHighOrder_implies_moment_eqs hfs hψ_cont hψ_diff hψ_deriv_cont hho
    have hdφ := deriv_eqOn_Icc_of_eqOn hX hφ hφψ_cd fun x hx ↦ (hmatch x hx).1
    have hdJ := deriv_eqOn_Icc_of_eqOn hX hJ hJψ_cd fun x hx ↦ (hmatch x hx).2
    refine ⟨hho, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩⟩
    · rw [hdJ x hx, (hmatch x hx).1]
      have hm := hmom.1 x hx; rw [(hmatch x hx).1] at hm; linear_combination hm
    · rw [hdφ x hx, (hmatch x hx).2]
      have hm := hmom.2 x hx; rw [(hmatch x hx).2] at hm; linear_combination hm
    · have h0mem : (0 : ℝ) ∈ Set.Icc 0 X := ⟨le_rfl, hX.le⟩
      rw [(hmatch 0 h0mem).1, (hmatch 0 h0mem).2]; exact marshak_left_identity hψ0_int hbc0
    · have hXmem : X ∈ Set.Icc 0 X := ⟨hX.le, le_rfl⟩
      rw [(hmatch X hXmem).1, (hmatch X hXmem).2]; exact marshak_right_identity hψX_int hbcX

end ContinuousNSMSystem

section FixedPointIteration

/-- State of the Nonlinear Second-Moment (NSM) fixed-point iteration scheme at outer iteration
`step`, recording the scalar flux `φ`, angular current `J`, angular flux `ψ`, second-moment
closure `P`, boundary closures `B0` and `BX`, Eddington factor `E`, residual factor `FStar`, and
estimated asymptotic convergence rate `ρ`. -/
@[ext]
structure NSMIterState where
  /-- Outer iteration index `s`. -/
  step : ℕ
  /-- Scalar flux $\phi^{(s)}(x)$. -/
  φ : ℝ → ℝ
  /-- Angular current $J^{(s)}(x)$. -/
  J : ℝ → ℝ
  /-- Angular flux $\psi^{(s)}(x, \mu)$. -/
  ψ : ℝ → ℝ → ℝ
  /-- Second-moment closure $P^{(s)}(x)$. -/
  P : ℝ → ℝ
  /-- Left-boundary Marshak closure $B_0^{(s)}$. -/
  B0 : ℝ
  /-- Right-boundary Marshak closure $B_X^{(s)}$. -/
  BX : ℝ
  /-- Nonlinear Eddington factor $E^{(s)}(x)$. -/
  E : ℝ → ℝ
  /-- Nonlinear phase-residual factor $F_s^{*(s)}(x, \mu)$. -/
  FStar : ℝ → ℝ → ℝ
  /-- Estimated asymptotic convergence rate $\rho^{(s)}$. -/
  ρ : ℝ

/-- Convergence stopping threshold bound $\varepsilon (1 / \rho - 1)$ in the NSM outer iteration
loop. -/
def nsmStoppingBound (ε ρ : ℝ) : ℝ := ε * (1 / ρ - 1)

/-- Definitional unfolding of `nsmStoppingBound`. -/
theorem nsmStoppingBound_def (ε ρ : ℝ) : nsmStoppingBound ε ρ = ε * (1 / ρ - 1) := rfl

/-- Initial left-boundary closure $B_0^{(0)} = \frac{1}{2}\phi_{in}^+ - J_{in}^+$ for the NSM
iteration scheme. -/
def nsmInitB0 (ψInPos : ℝ → ℝ) : ℝ := (1 / 2) * inflowFluxPos ψInPos - inflowCurrentPos ψInPos

/-- Definitional unfolding of `nsmInitB0`. -/
theorem nsmInitB0_def (ψInPos : ℝ → ℝ) :
    nsmInitB0 ψInPos = (1 / 2) * inflowFluxPos ψInPos - inflowCurrentPos ψInPos := rfl

/-- Initial right-boundary closure $B_X^{(0)} = J_{in}^- + \frac{1}{2}\phi_{in}^-$ for the NSM
iteration scheme. -/
def nsmInitBX (ψInNeg : ℝ → ℝ) : ℝ := inflowCurrentNeg ψInNeg + (1 / 2) * inflowFluxNeg ψInNeg

/-- Definitional unfolding of `nsmInitBX`. -/
theorem nsmInitBX_def (ψInNeg : ℝ → ℝ) :
    nsmInitBX ψInNeg = inflowCurrentNeg ψInNeg + (1 / 2) * inflowFluxNeg ψInNeg := rfl

/-- Estimated outer convergence rate $\rho^{(s)} = \|\phi^{(s)} - \phi^{(s-1)}\|_\infty /
\|\phi^{(s-1)} - \phi^{(s-2)}\|_\infty$. -/
def nsmConvRate (normCurr normPrev : ℝ) : ℝ := normCurr / normPrev

/-- Definitional unfolding of `nsmConvRate`. -/
theorem nsmConvRate_def (normCurr normPrev : ℝ) :
    nsmConvRate normCurr normPrev = normCurr / normPrev := rfl

/-- Initial iterate $s = 0$ of the NSM algorithm with $P^{(0)} = 0$,
$B_0^{(0)} = \frac{1}{2}\phi_{in}^+ - J_{in}^+$,
$B_X^{(0)} = J_{in}^- + \frac{1}{2}\phi_{in}^-$, and $\rho^{(0)} = \frac{1}{2}$. -/
def NSMIterState.init (φ₀ J₀ : ℝ → ℝ) (ψ₀ : ℝ → ℝ → ℝ)
    (ψInPos ψInNeg : ℝ → ℝ) : NSMIterState :=
  { step := 0, φ := φ₀, J := J₀, ψ := ψ₀, P := fun _ ↦ 0,
    B0 := nsmInitB0 ψInPos, BX := nsmInitBX ψInNeg,
    E := fun _ ↦ 1 / 3, FStar := fun _ _ ↦ 0, ρ := 1 / 2 }

/-- Definitional unfolding of `NSMIterState.init`. -/
theorem NSMIterState.init_def (φ₀ J₀ : ℝ → ℝ) (ψ₀ : ℝ → ℝ → ℝ)
    (ψInPos ψInNeg : ℝ → ℝ) :
    NSMIterState.init φ₀ J₀ ψ₀ ψInPos ψInNeg =
      { step := 0, φ := φ₀, J := J₀, ψ := ψ₀, P := fun _ ↦ 0,
        B0 := nsmInitB0 ψInPos, BX := nsmInitBX ψInNeg,
        E := fun _ ↦ 1 / 3, FStar := fun _ _ ↦ 0, ρ := 1 / 2 } :=
  rfl

/-- Construct an `NSMIterState` at outer step `s` with all nonlinear closures and prolongation
factors computed directly from `(φ, J, ψ)`. -/
def NSMIterState.ofFlux (s : ℕ) (fs : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (ρ : ℝ) : NSMIterState :=
  { step := s, φ := φ, J := J, ψ := ψ, P := secondMomentClosure ψ,
    B0 := boundaryClosureB0 ψ, BX := boundaryClosureBX ψ X,
    E := eddingtonFactor ψ, FStar := residualFactor fs ψ, ρ := ρ }

/-- Definitional unfolding of `NSMIterState.ofFlux`. -/
theorem NSMIterState.ofFlux_def (s : ℕ) (fs : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) (ρ : ℝ) :
    NSMIterState.ofFlux s fs X φ J ψ ρ =
      { step := s, φ := φ, J := J, ψ := ψ, P := secondMomentClosure ψ,
        B0 := boundaryClosureB0 ψ, BX := boundaryClosureBX ψ X,
        E := eddingtonFactor ψ, FStar := residualFactor fs ψ, ρ := ρ } :=
  rfl

/-- One outer iteration step `prev ↦ curr` ($s \ge 1$) of the continuous NSM scheme:
1. `curr.ψ` solves the linearized high-order transport equation using `prev.φ`, `prev.J`, `prev.ψ`.
2. `curr`'s closure and prolongation fields match the functionals of `curr.ψ`.
3. `(curr.φ, curr.J)` solves the LOSM equations closed with `curr.ψ`. -/
def HoldsNSMIterStep (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (prev curr : NSMIterState) : Prop :=
  curr.step = prev.step + 1 ∧
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * deriv (fun y ↦ curr.ψ y μ) x + σt x * curr.ψ x μ =
      prolongedScatteringRHS σs fs prev.ψ prev.φ prev.J x μ + (1 / (4 * π)) * q x) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, curr.ψ 0 μ = ψInPos μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, curr.ψ X μ = ψInNeg μ) ∧
  (∀ x ∈ Set.Icc 0 X, curr.P x = secondMomentClosure curr.ψ x) ∧
  curr.B0 = boundaryClosureB0 curr.ψ ∧
  curr.BX = boundaryClosureBX curr.ψ X ∧
  (∀ x ∈ Set.Icc 0 X, curr.E x = eddingtonFactor curr.ψ x) ∧
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    curr.FStar x μ = residualFactor fs curr.ψ x μ) ∧
  HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X curr.φ curr.J curr.ψ

/-- Characterization of `HoldsNSMIterStep`. -/
@[simp]
theorem HoldsNSMIterStep_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (prev curr : NSMIterState) :
    HoldsNSMIterStep σt σs fs q ψInPos ψInNeg X prev curr ↔
      curr.step = prev.step + 1 ∧
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ curr.ψ y μ) x + σt x * curr.ψ x μ =
          prolongedScatteringRHS σs fs prev.ψ prev.φ prev.J x μ + (1 / (4 * π)) * q x) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, curr.ψ 0 μ = ψInPos μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, curr.ψ X μ = ψInNeg μ) ∧
      (∀ x ∈ Set.Icc 0 X, curr.P x = secondMomentClosure curr.ψ x) ∧
      curr.B0 = boundaryClosureB0 curr.ψ ∧
      curr.BX = boundaryClosureBX curr.ψ X ∧
      (∀ x ∈ Set.Icc 0 X, curr.E x = eddingtonFactor curr.ψ x) ∧
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        curr.FStar x μ = residualFactor fs curr.ψ x μ) ∧
      HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X curr.φ curr.J curr.ψ :=
  Iff.rfl

/-- Any fixed point `(φ^{(s)} = φ^{(s-1)}, J^{(s)} = J^{(s-1)}, ψ^{(s)} = ψ^{(s-1)})` of the NSM
outer iteration solves the coupled continuous NSM system `(HoldsContinuousHighOrder ∧
HoldsContinuousLOSM)`. -/
theorem nsmFixedPoint_implies_continuousNSM {σt σs fs q ψInPos ψInNeg : ℝ → ℝ} {X : ℝ}
    {prev curr : NSMIterState}
    (hstep : HoldsNSMIterStep σt σs fs q ψInPos ψInNeg X prev curr)
    (hφ_fp : ∀ x ∈ Set.Icc 0 X, curr.φ x = prev.φ x)
    (hJ_fp : ∀ x ∈ Set.Icc 0 X, curr.J x = prev.J x)
    (hψ_fp : ∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, curr.ψ x μ = prev.ψ x μ) :
    HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X curr.φ curr.J curr.ψ ∧
      HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X curr.φ curr.J curr.ψ := by
  rcases hstep with ⟨_, hpde, hbc0, hbcX, _, _, _, _, _, hlosm⟩
  refine ⟨⟨fun x hx μ hμ ↦ ?_, hbc0, hbcX⟩, hlosm⟩
  have hψ_ae : ∀ᵐ μ' ∂volume, μ' ∈ Set.uIoc (-1 : ℝ) 1 → prev.ψ x μ' = curr.ψ x μ' := by
    refine Filter.Eventually.of_forall fun μ' hmem ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    exact (hψ_fp x hx μ' ⟨hmem.1.le, hmem.2⟩).symm
  have hI0 : ∫ μ' in (-1 : ℝ)..1, prev.ψ x μ' = ∫ μ' in (-1 : ℝ)..1, curr.ψ x μ' :=
    intervalIntegral.integral_congr_ae hψ_ae
  have hI2 :
      ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * prev.ψ x μ' =
        ∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * curr.ψ x μ' :=
    intervalIntegral.integral_congr_ae (hψ_ae.mono fun μ' hμ' hmem ↦ by rw [hμ' hmem])
  have hIres :
      ∫ μ' in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * prev.ψ x μ' =
        ∫ μ' in (-1 : ℝ)..1, azimuthalAvg (phaseResidual fs) μ' μ * curr.ψ x μ' :=
    intervalIntegral.integral_congr_ae (hψ_ae.mono fun μ' hμ' hmem ↦ by rw [hμ' hmem])
  have hrhs :
      prolongedScatteringRHS σs fs prev.ψ prev.φ prev.J x μ =
        prolongedScatteringRHS σs fs curr.ψ curr.φ curr.J x μ := by
    rw [prolongedScatteringRHS_def, prolongedScatteringRHS_def,
      eddingtonFactor_def, eddingtonFactor_def, residualFactor_def, residualFactor_def,
      hI2, hIres, hI0, hφ_fp x hx, hJ_fp x hx]
  rw [← hrhs]
  exact hpde x hx μ hμ

/-- Under the smoothness and positivity assumptions of the continuous equivalence theorem, any
fixed point of the NSM outer iteration solves the steady-state 1D slab Boltzmann transport
equation with $\phi^{(s)} = \phi[\psi^{(s)}]$ and $J^{(s)} = J[\psi^{(s)}]$. -/
theorem nsmFixedPoint_implies_continuousBTE {σt σs fs q ψInPos ψInNeg : ℝ → ℝ} {X : ℝ}
    {prev curr : NSMIterState}
    (hX : 0 < X) (hσt_cont : ContinuousOn σt (Set.Icc 0 X))
    (hσt_pos : ∀ x ∈ Set.Icc 0 X, 0 < σt x)
    (hfs : Continuous fs) (hφ : ContDiff ℝ 1 curr.φ) (hJ : ContDiff ℝ 1 curr.J)
    (hψ_cont : Continuous curr.ψ.uncurry)
    (hψ_diff : ∀ μ ∈ Set.Icc (-1 : ℝ) 1, Differentiable ℝ (fun x ↦ curr.ψ x μ))
    (hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ curr.ψ y p.2) p.1))
    (hflux : ∀ x ∈ Set.Icc 0 X, scalarFlux curr.ψ x ≠ 0)
    (hstep : HoldsNSMIterStep σt σs fs q ψInPos ψInNeg X prev curr)
    (hφ_fp : ∀ x ∈ Set.Icc 0 X, curr.φ x = prev.φ x)
    (hJ_fp : ∀ x ∈ Set.Icc 0 X, curr.J x = prev.J x)
    (hψ_fp : ∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1, curr.ψ x μ = prev.ψ x μ) :
    HoldsContinuousBTE σt σs fs q ψInPos ψInNeg X curr.ψ ∧
      ∀ x ∈ Set.Icc 0 X,
        curr.φ x = scalarFlux curr.ψ x ∧ curr.J x = angularCurrent curr.ψ x :=
  (continuousNSM_iff_bte hX hσt_cont hσt_pos hfs hφ hJ hψ_cont hψ_diff hψ_deriv_cont
    hflux).mp (nsmFixedPoint_implies_continuousNSM hstep hφ_fp hJ_fp hψ_fp)

end FixedPointIteration

section BenchmarkWitness

private abbrev benchPhase : ℝ → ℝ := fun μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)
private abbrev benchPsi : ℝ → ℝ → ℝ := fun x μ ↦ 2 + (5 / 6) * x - μ
private abbrev benchPhi : ℝ → ℝ := fun x ↦ 4 * π * (2 + (5 / 6) * x)
private abbrev benchCurr : ℝ → ℝ := fun _ ↦ -(4 * π / 3)

private theorem benchPsi_deriv_eq (x μ : ℝ) : deriv (fun y ↦ benchPsi y μ) x = 5 / 6 := by
  have hfn : (fun y ↦ benchPsi y μ) = fun y ↦ (5 / 6) * y + (2 - μ) := by ext y; ring
  rw [hfn]; simp

private theorem benchPhase_azimuthalAvg (μ' μ : ℝ) :
    azimuthalAvg benchPhase μ' μ = 1 / 2 + (1 / 2) * μ * μ' := by
  rw [azimuthalAvg_eq_single_integral]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hexp : (fun γ' : ℝ ↦ benchPhase (scatteringCos μ μ' 0 γ')) =
      fun γ' : ℝ ↦ ((1 / (4 * π)) * S) * Real.cos γ' + (1 / (4 * π)) * (1 + μ * μ') := by
    ext γ'; rw [scatteringCos_def, zero_sub, Real.cos_neg]; ring
  have hcos_zero : ∫ γ' in (0 : ℝ)..(2 * π), Real.cos γ' = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
      (fun θ _ ↦ Real.hasDerivAt_sin θ) (ii 0 (2 * π) Real.continuous_cos)
    simp only [Real.sin_two_pi, Real.sin_zero, sub_self] at h; exact h
  rw [hexp, intervalIntegral.integral_add
      (ii 0 (2 * π) (by fun_prop : Continuous fun γ' : ℝ ↦ ((1 / (4 * π)) * S) * Real.cos γ'))
      (ii 0 (2 * π) continuous_const),
    intervalIntegral.integral_const_mul, hcos_zero, mul_zero, zero_add,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private theorem benchPsi_scalarFlux (x : ℝ) : scalarFlux benchPsi x = benchPhi x := by
  rw [scalarFlux_def]
  have hexp : (fun μ : ℝ ↦ benchPsi x μ) = fun μ : ℝ ↦ (2 + (5 / 6) * x) - μ := rfl
  rw [hexp, intervalIntegral.integral_sub
      (ii (-1) 1 (continuous_const : Continuous fun _ : ℝ ↦ 2 + (5 / 6) * x))
      (ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ μ)),
    intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul,
    integral_id_Icc]
  ring

private theorem benchPsi_angularCurrent (x : ℝ) : angularCurrent benchPsi x = benchCurr x := by
  rw [angularCurrent_def]
  have hexp : (fun μ : ℝ ↦ μ * benchPsi x μ) = fun μ : ℝ ↦ (2 + (5 / 6) * x) * μ - μ ^ 2 := by
    ext μ; ring
  rw [hexp, intervalIntegral.integral_sub
      (ii (-1) 1 (by fun_prop : Continuous fun μ : ℝ ↦ (2 + (5 / 6) * x) * μ))
      (ii (-1) 1 (continuous_pow 2)),
    intervalIntegral.integral_const_mul, integral_id_Icc, integral_sq_Icc]
  ring

/-- Concrete non-degenerate solution of the steady-state 1D slab Boltzmann transport equation on
$[0, 1]$ with linearly anisotropic forward scattering $f_s(\mu_0) = \frac{1}{4\pi}(1 + \mu_0)$,
$\sigma_t = 1$, $\sigma_s = \frac{1}{2}$, and $\psi(x, \mu) = 2 + \frac{5}{6}x - \mu$. -/
theorem benchmark_holdsContinuousBTE :
    HoldsContinuousBTE (fun _ ↦ 1) (fun _ ↦ 1 / 2)
      (fun μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)) (fun x ↦ 4 * π * (1 + (5 / 12) * x))
      (fun μ ↦ 2 - μ) (fun μ ↦ 17 / 6 - μ) 1 (fun x μ ↦ 2 + (5 / 6) * x - μ) := by
  refine ⟨fun x _ μ _ ↦ ?_, fun μ _ ↦ ?_, fun μ _ ↦ ?_⟩
  · have hrhs : directScatteringRHS (fun _ ↦ 1 / 2) benchPhase benchPsi x μ =
        1 + (5 / 12) * x - (1 / 6) * μ := by
      rw [directScatteringRHS_def]
      have hcongr : ∀ μ' ∈ Set.uIcc (-1 : ℝ) 1,
          azimuthalAvg benchPhase μ' μ * benchPsi x μ' =
            ((1 / 2) * (2 + (5 / 6) * x) + ((1 / 2) * μ * (2 + (5 / 6) * x) - 1 / 2) * μ') -
              ((1 / 2) * μ) * μ' ^ 2 := by
        intro μ' _; rw [benchPhase_azimuthalAvg]; ring
      have hi0 := ii (-1) 1
        (continuous_const : Continuous fun _ : ℝ ↦ (1 / 2 : ℝ) * (2 + (5 / 6) * x))
      have hi1 := ii (-1) 1 (by fun_prop :
        Continuous fun μ' : ℝ ↦ ((1 / 2 : ℝ) * μ * (2 + (5 / 6) * x) - 1 / 2) * μ')
      have hi2 := ii (-1) 1 (by fun_prop : Continuous fun μ' : ℝ ↦ ((1 / 2 : ℝ) * μ) * μ' ^ 2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
        sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id_Icc, integral_sq_Icc]
      ring
    rw [benchPsi_deriv_eq x μ, hrhs]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  · simp
  · ring

/-- Concrete NSM iteration fixed-point witness on the anisotropic slab benchmark (`step = 0` to
`step = 1`), demonstrating joint satisfiability of `HoldsNSMIterStep`,
`HoldsContinuousHighOrder`, and `HoldsContinuousLOSM` on a non-degenerate anisotropic transport
solution. -/
theorem benchmark_holdsNSMIterStep :
    ∃ prev curr : NSMIterState,
      HoldsNSMIterStep (fun _ ↦ 1) (fun _ ↦ 1 / 2)
        (fun μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)) (fun x ↦ 4 * π * (1 + (5 / 12) * x))
        (fun μ ↦ 2 - μ) (fun μ ↦ 17 / 6 - μ) 1 prev curr ∧
      HoldsContinuousHighOrder (fun _ ↦ 1) (fun _ ↦ 1 / 2)
        (fun μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)) (fun x ↦ 4 * π * (1 + (5 / 12) * x))
        (fun μ ↦ 2 - μ) (fun μ ↦ 17 / 6 - μ) 1 curr.φ curr.J curr.ψ ∧
      HoldsContinuousLOSM (fun _ ↦ 1) (fun _ ↦ 1 / 2)
        (fun μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)) (fun x ↦ 4 * π * (1 + (5 / 12) * x))
        (fun μ ↦ 2 - μ) (fun μ ↦ 17 / 6 - μ) 1 curr.φ curr.J curr.ψ := by
  let prev := NSMIterState.init benchPhi benchCurr benchPsi (fun μ ↦ 2 - μ) (fun μ ↦ 17 / 6 - μ)
  let curr := NSMIterState.ofFlux 1 benchPhase 1 benchPhi benchCurr benchPsi (1 / 2)
  refine ⟨prev, curr, ?_⟩
  have hψ_deriv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ benchPsi y p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ benchPsi y p.2) p.1) = fun _ ↦ 5 / 6 from
      funext fun p ↦ benchPsi_deriv_eq p.1 p.2]
    exact continuous_const
  have hflux : ∀ x ∈ Set.Icc (0 : ℝ) 1, scalarFlux benchPsi x ≠ 0 := by
    intro x hx; rw [benchPsi_scalarFlux]
    have hpos : (2 + (5 / 6 : ℝ) * x) ≠ 0 := by linarith [hx.1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hpos
  have hnsm := (continuousNSM_iff_bte zero_lt_one continuous_const.continuousOn
    (fun _ _ ↦ zero_lt_one) (continuous_const.mul (continuous_const.add continuous_id))
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))) contDiff_const
    ((continuous_const.add (continuous_const.mul continuous_fst)).sub continuous_snd)
    (fun _ _ ↦ ((differentiable_const _).add
      ((differentiable_const _).mul differentiable_id)).sub_const _)
    hψ_deriv_cont hflux).mpr
    ⟨benchmark_holdsContinuousBTE,
      fun x _ ↦ ⟨(benchPsi_scalarFlux x).symm, (benchPsi_angularCurrent x).symm⟩⟩
  rcases hnsm with ⟨⟨hpde, hbc0, hbcX⟩, hlosm⟩
  exact ⟨⟨rfl, hpde, hbc0, hbcX, fun _ _ ↦ rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    hlosm⟩, ⟨hpde, hbc0, hbcX⟩, hlosm⟩

end BenchmarkWitness

end Papers.arxiv_2607_03967
