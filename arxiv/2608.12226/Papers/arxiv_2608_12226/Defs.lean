module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, William Kyle Barker, "The
   traveling wave solutions of the 1D hyperbolic Keller-Segel equations", arXiv:2608.12226,
   https://arxiv.org/abs/2608.12226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed

/-!
# Hyperbolic Keller–Segel System: Entropy Inequality, Jump Conditions, and Symmetries

Core definitions and foundational theorems for the 1D hyperbolic Keller–Segel system with
logistic/quorum sensitivity:
$$\partial_t \sigma + \partial_x (\sigma(1 - \sigma)\,\partial_x S) = 0, \qquad
  -\partial_{xx} S + S = \sigma,$$
following Section 1, Section 2, Section 4 (Definition of one-sided traveling semi-wave and
zero-flux relation), and Section 5.1 of Liu and Barker (`arXiv:2608.12226`). All results are
proved under standard Lean axioms.

## Main declarations

- `logisticFlux`: the quorum-sensitivity flux $g(\sigma) = \sigma(1 - \sigma)$.
- `kruzkovEntropyFlux`, `kruzkovEntropyFlux_eq_paper`: Kružkov's entropy flux via
  `TauCeti.PDE.kruzkovFlux` and its equivalence with the paper's explicit formula.
- `IsClassicalHKS`, `smooth_entropy_equality`: classical PDE solutions and smooth entropy
  identity (`eq:entropy_equality`).
- `distributionalEntropyPairing`, `SatisfiesDistributionalEntropyIneq`,
  `distributional_entropy_pairing_single_jump`,
  `shock_entropy_dissipation_of_distributional_single_jump`: distributional formulation of
  `eq:entropy_inequality` in moving coordinates and its exact integration-by-parts derivation of
  the Rankine–Hugoniot shock entropy dissipation inequality
  `MeasureTheory.SatisfiesShockEntropyDissipation`.
- `HasRHJump`, `HasKruzkovEntropyJump`, `HasConvexEntropyJump`, `HasAdmissibleJump`:
  Rankine–Hugoniot and entropy jump conditions across a discontinuity curve aligned with
  `eq:entropy_inequality`.
- `prop_jump_conditions`, `hasRHJump_and_kruzkov_iff_admissible`,
  `hasConvexEntropyJump_of_admissible`, `prop_jump_conditions_along_curve`: derivation and
  equivalence of the jump conditions across discontinuities (`prop:jump-entropy`, repaired sign).
- `IsEntropyTravelingWave`, `IsLeftFarField`, `IsRightFarField`, `IsOneSidedTravelingSemiWave`:
  piecewise-smooth entropy traveling-wave profiles and one-sided traveling semi-waves.
- `IsEntropyTravelingWave.flux_eq_const`: global zero/constant flux integral across finite
  jump sets.
- `IsEntropyTravelingWave.isClassicalHKS_spaceTime`: space-time PDE lifting off jump lines.
- `complementProfile`, `IsEntropyTravelingWave.complement`, `reflectProfile`,
  `IsEntropyTravelingWave.reflect`: saturation symmetry $(\sigma, S) \mapsto (1 - \sigma, 1 - S)$
  and spatial reflection symmetry $(\xi, c) \mapsto (-\xi, -c)$.

## Source correspondence

- `main.tex` (`arXiv:2608.12226`), Section 1.1 (`sys:hyperbolicKS`, `far-field-vacuum`,
  `non-vacuum-far-field`), Section 2 (`def:g`, `def:q`, `eq:entropy_equality`,
  `eq:entropy_inequality`, `prop:jump-entropy`, `entropy-abs`, `entropy-flux-abs`),
  Section 4 (`eq:tw-ansatz`, `sys:tw`, `eq:tw-03`, Definition of one-sided traveling semi-wave),
  and Section 5.1 (`subsec:saturation-far-field`, `remark:thm`).

## Formalization Notes

In `main.tex` L268 (`eq:RH-3`), the jump inequality derived from the distributional entropy
inequality `eq:entropy_inequality` (L213) is written with the reversed sign
$x'(t)[[\eta(\sigma)]] - [[\partial_x S\,q(\sigma)]] \le 0$ instead of
$[[\partial_x S\,q(\sigma)]] - x'(t)[[\eta(\sigma)]] \le 0$. This module formalizes
`eq:entropy_inequality` distributionally, derives the correct shock entropy dissipation sign
matching `MeasureTheory.SatisfiesShockEntropyDissipation`, and states `HasKruzkovEntropyJump`,
`HasConvexEntropyJump`, `HasAdmissibleJump`, and `prop_jump_conditions` with the corrected sign
($\partial_x S \ge 0$ when $\sigma^+ > \sigma^-$, $\partial_x S \le 0$ when $\sigma^+ < \sigma^-$).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_12226

open Filter MeasureTheory Set Topology

/-! ### Logistic quorum-sensitivity flux and Kružkov entropy calculus -/

/-- The logistic/quorum-sensitivity flux $g(\sigma) = \sigma(1 - \sigma)$. -/
def logisticFlux (σ : ℝ) : ℝ :=
  σ * (1 - σ)

/-- Definitional expansion of `logisticFlux`. -/
theorem logisticFlux_def : logisticFlux = fun σ ↦ σ * (1 - σ) := rfl

/-- Pointwise evaluation of `logisticFlux`. -/
@[simp]
theorem logisticFlux_apply (σ : ℝ) : logisticFlux σ = σ * (1 - σ) := rfl

/-- The logistic flux vanishes at $\sigma = 0$. -/
theorem logisticFlux_zero : logisticFlux 0 = 0 := by simp [logisticFlux]

/-- The logistic flux vanishes at $\sigma = 1$. -/
theorem logisticFlux_one : logisticFlux 1 = 0 := by simp [logisticFlux]

/-- Symmetry of the logistic flux under $\sigma \mapsto 1 - \sigma$. -/
theorem logisticFlux_symm (σ : ℝ) : logisticFlux (1 - σ) = logisticFlux σ := by
  simp only [logisticFlux]; ring

/-- Nonnegativity of the logistic flux on $[0, 1]$. -/
theorem logisticFlux_nonneg {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : 0 ≤ logisticFlux σ :=
  mul_nonneg h0 (sub_nonneg.mpr h1)

/-- Strict positivity of the logistic flux on $(0, 1)$. -/
theorem logisticFlux_pos {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : 0 < logisticFlux σ :=
  mul_pos h0 (sub_pos.mpr h1)

/-- Upper bound $g(\sigma) \le 1/4$ for all $\sigma \in \mathbb{R}$. -/
theorem logisticFlux_le_quarter (σ : ℝ) : logisticFlux σ ≤ 1 / 4 := by
  simp only [logisticFlux]
  nlinarith [sq_nonneg (σ - 1 / 2)]

/-- Derivative of `logisticFlux`: $g'(\sigma) = 1 - 2\sigma$. -/
theorem hasDerivAt_logisticFlux (σ : ℝ) : HasDerivAt logisticFlux (1 - 2 * σ) σ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - σ) + σ * (0 - 1)) σ :=
    (hasDerivAt_id σ).mul ((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ))
  exact (show logisticFlux = fun x : ℝ ↦ x * (1 - x) from rfl) ▸ h1.congr_deriv (by ring)

/-- Global differentiability of `logisticFlux`. -/
theorem differentiable_logisticFlux : Differentiable ℝ logisticFlux :=
  fun σ ↦ (hasDerivAt_logisticFlux σ).differentiableAt

/-- Explicit `deriv` formula for `logisticFlux`. -/
@[simp]
theorem deriv_logisticFlux (σ : ℝ) : deriv logisticFlux σ = 1 - 2 * σ :=
  (hasDerivAt_logisticFlux σ).deriv

/-- Difference factorization $g(\sigma^+) - g(\sigma^-) = (\sigma^+ - \sigma^-)(1 - \sigma^+ -
\sigma^-)$. -/
theorem logisticFlux_sub (σPlus σMinus : ℝ) :
    logisticFlux σPlus - logisticFlux σMinus = (σPlus - σMinus) * (1 - σPlus - σMinus) := by
  simp only [logisticFlux]; ring

/-- Kružkov entropy flux associated with `logisticFlux`, shifted by an additive constant $C$. -/
noncomputable def kruzkovEntropyFlux (σ₀ C σ : ℝ) : ℝ :=
  TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σ + C

/-- Definitional expansion of `kruzkovEntropyFlux`. -/
theorem kruzkovEntropyFlux_def (σ₀ C : ℝ) :
    kruzkovEntropyFlux σ₀ C = fun σ ↦ TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σ + C := rfl

/-- Pointwise evaluation of `kruzkovEntropyFlux`. -/
@[simp]
theorem kruzkovEntropyFlux_apply (σ₀ C σ : ℝ) :
    kruzkovEntropyFlux σ₀ C σ = TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σ + C := rfl

/-- Equivalence between `kruzkovEntropyFlux` and the paper's explicit formula
$|\sigma - \sigma_0| - 2\sigma|\sigma - \sigma_0| + |\sigma - \sigma_0|^2 \mathrm{sign}
(\sigma - \sigma_0) + C$. -/
theorem kruzkovEntropyFlux_eq_paper (σ₀ C σ : ℝ) :
    kruzkovEntropyFlux σ₀ C σ =
      |σ - σ₀| - 2 * σ * |σ - σ₀| +
        |σ - σ₀| ^ 2 * (if σ₀ < σ then (1 : ℝ) else if σ < σ₀ then -1 else 0) + C := by
  simp only [kruzkovEntropyFlux, TauCeti.PDE.kruzkovFlux_apply, logisticFlux]
  rcases lt_trichotomy σ₀ σ with hlt | rfl | hgt
  · have hle : σ₀ ≤ σ := hlt.le
    rw [ite_eq_left hle, ite_eq_left hlt, abs_of_pos (sub_pos.mpr hlt)]
    ring
  · simp
  · have hnotle : ¬ σ₀ ≤ σ := not_le.mpr hgt
    have hnotlt : ¬ σ₀ < σ := not_lt.mpr hgt.le
    rw [ite_eq_right hnotle, ite_eq_right hnotlt, ite_eq_left hgt, abs_of_neg (sub_neg.mpr hgt)]
    ring

/-- Kružkov jump identity in the case $\sigma^- \le \sigma_0 \le \sigma^+$. -/
theorem kruzkov_jump_identity_of_le {σMinus σ₀ σPlus : ℝ}
    (h1 : σMinus ≤ σ₀) (h2 : σ₀ ≤ σPlus) :
    (1 - σPlus - σMinus) *
        (TauCeti.PDE.kruzkovEntropy σ₀ σPlus - TauCeti.PDE.kruzkovEntropy σ₀ σMinus) -
      (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
        TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus) =
      -2 * (σ₀ - σPlus) * (σ₀ - σMinus) := by
  simp only [TauCeti.PDE.kruzkovEntropy_apply, TauCeti.PDE.kruzkovFlux_apply, logisticFlux]
  rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1), ite_eq_left h2]
  split_ifs with h3
  · have hEq : σMinus = σ₀ := le_antisymm h1 h3
    subst hEq; ring
  · ring

/-- Kružkov jump identity in the case $\sigma^+ \le \sigma_0 \le \sigma^-$. -/
theorem kruzkov_jump_identity_of_ge {σMinus σ₀ σPlus : ℝ}
    (h1 : σPlus ≤ σ₀) (h2 : σ₀ ≤ σMinus) :
    (1 - σPlus - σMinus) *
        (TauCeti.PDE.kruzkovEntropy σ₀ σPlus - TauCeti.PDE.kruzkovEntropy σ₀ σMinus) -
      (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
        TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus) =
      2 * (σ₀ - σPlus) * (σ₀ - σMinus) := by
  simp only [TauCeti.PDE.kruzkovEntropy_apply, TauCeti.PDE.kruzkovFlux_apply, logisticFlux]
  rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2), ite_eq_left h2]
  split_ifs with h3
  · have hEq : σPlus = σ₀ := le_antisymm h1 h3
    subst hEq; ring
  · ring

/-- Kružkov jump identity vanishes whenever $\sigma_0$ lies outside the open interval between
$\sigma^-$ and $\sigma^+$. -/
theorem kruzkov_jump_identity_outside {σMinus σ₀ σPlus : ℝ}
    (hout : σ₀ ≤ min σMinus σPlus ∨ max σMinus σPlus ≤ σ₀) :
    (1 - σPlus - σMinus) *
        (TauCeti.PDE.kruzkovEntropy σ₀ σPlus - TauCeti.PDE.kruzkovEntropy σ₀ σMinus) -
      (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
        TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus) = 0 := by
  simp only [TauCeti.PDE.kruzkovEntropy_apply, TauCeti.PDE.kruzkovFlux_apply, logisticFlux]
  rcases hout with hle | hge
  · have h1 : σ₀ ≤ σMinus := hle.trans (min_le_left _ _)
    have h2 : σ₀ ≤ σPlus := hle.trans (min_le_right _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h1),
      ite_eq_left h2, ite_eq_left h1]
    ring
  · have h1 : σMinus ≤ σ₀ := (le_max_left _ _).trans hge
    have h2 : σPlus ≤ σ₀ := (le_max_right _ _).trans hge
    rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1)]
    by_cases h3 : σ₀ ≤ σPlus <;> by_cases h4 : σ₀ ≤ σMinus
    · have hEq1 : σPlus = σ₀ := le_antisymm h2 h3
      have hEq2 : σMinus = σ₀ := le_antisymm h1 h4
      rw [ite_eq_left h3, ite_eq_left h4, hEq1, hEq2]; ring
    · have hEq1 : σPlus = σ₀ := le_antisymm h2 h3
      rw [ite_eq_left h3, ite_eq_right h4, hEq1]; ring
    · have hEq2 : σMinus = σ₀ := le_antisymm h1 h4
      rw [ite_eq_right h3, ite_eq_left h4, hEq2]; ring
    · rw [ite_eq_right h3, ite_eq_right h4]; ring

/-! ### Classical hyperbolic Keller–Segel system and smooth entropy equality -/

/-- Classical pointwise solution of the 1D hyperbolic Keller–Segel system with logistic
quorum sensitivity at space-time point $(t, x)$:
$\sigma(t, x) \in [0, 1]$, $\partial_t \sigma + \partial_x(\sigma(1-\sigma)\partial_x S) = 0$,
and $-\partial_{xx} S + S = \sigma$. -/
def IsClassicalHKS (σ S : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  σ t x ∈ Icc (0 : ℝ) 1 ∧
    DifferentiableAt ℝ (fun τ ↦ σ τ x) t ∧
    DifferentiableAt ℝ (fun y ↦ logisticFlux (σ t y) * deriv (S t) y) x ∧
    deriv (fun τ ↦ σ τ x) t + deriv (fun y ↦ logisticFlux (σ t y) * deriv (S t) y) x = 0 ∧
    DifferentiableAt ℝ (S t) x ∧
    DifferentiableAt ℝ (deriv (S t)) x ∧
    -deriv (deriv (S t)) x + S t x = σ t x

/-- Definitional characterization of `IsClassicalHKS`. -/
theorem isClassicalHKS_iff {σ S : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsClassicalHKS σ S t x ↔
      σ t x ∈ Icc (0 : ℝ) 1 ∧
        DifferentiableAt ℝ (fun τ ↦ σ τ x) t ∧
        DifferentiableAt ℝ (fun y ↦ logisticFlux (σ t y) * deriv (S t) y) x ∧
        deriv (fun τ ↦ σ τ x) t + deriv (fun y ↦ logisticFlux (σ t y) * deriv (S t) y) x = 0 ∧
        DifferentiableAt ℝ (S t) x ∧
        DifferentiableAt ℝ (deriv (S t)) x ∧
        -deriv (deriv (S t)) x + S t x = σ t x := Iff.rfl

/-- Smooth entropy equality for the hyperbolic Keller–Segel system: for any classical solution
$(\sigma, S)$ with spatially differentiable $\sigma$ and any smooth convex entropy pair $(\eta, q)$
for `logisticFlux`,
$\partial_t \eta(\sigma) + \partial_x(\partial_x S \cdot q(\sigma)) +
(\sigma - S)(q(\sigma) - g(\sigma)\eta'(\sigma)) = 0$. -/
theorem smooth_entropy_equality {σ S : ℝ → ℝ → ℝ} {η q : ℝ → ℝ} {t x : ℝ}
    (hsol : IsClassicalHKS σ S t x) (hσx : DifferentiableAt ℝ (σ t) x)
    (hent : TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q) :
    DifferentiableAt ℝ (fun τ ↦ η (σ τ x)) t ∧
      DifferentiableAt ℝ (fun y ↦ deriv (S t) y * q (σ t y)) x ∧
      deriv (fun τ ↦ η (σ τ x)) t + deriv (fun y ↦ deriv (S t) y * q (σ t y)) x +
        (σ t x - S t x) * (q (σ t x) - logisticFlux (σ t x) * deriv η (σ t x)) = 0 := by
  obtain ⟨_, hσt, _, hcont, _, hSxx, hpot⟩ := hsol
  rw [TauCeti.PDE.isSmoothConvexEntropyPair_iff] at hent
  obtain ⟨_, hη_diff, _, hq_diff, hcompat⟩ := hent
  have hηt : HasDerivAt (fun τ ↦ η (σ τ x))
      (deriv η (σ t x) * deriv (fun τ ↦ σ τ x) t) t :=
    (hη_diff (σ t x)).hasDerivAt.comp t hσt.hasDerivAt
  have hqx : HasDerivAt (fun y ↦ q (σ t y))
      (deriv q (σ t x) * deriv (σ t) x) x :=
    (hq_diff (σ t x)).hasDerivAt.comp x hσx.hasDerivAt
  have hprod : HasDerivAt (fun y ↦ deriv (S t) y * q (σ t y))
      (deriv (deriv (S t)) x * q (σ t x) + deriv (S t) x * (deriv q (σ t x) * deriv (σ t) x)) x :=
    hSxx.hasDerivAt.mul hqx
  have hgσ : HasDerivAt (fun y ↦ logisticFlux (σ t y))
      (deriv logisticFlux (σ t x) * deriv (σ t) x) x :=
    (differentiable_logisticFlux (σ t x)).hasDerivAt.comp x hσx.hasDerivAt
  have hflux : HasDerivAt (fun y ↦ logisticFlux (σ t y) * deriv (S t) y)
      ((deriv logisticFlux (σ t x) * deriv (σ t) x) * deriv (S t) x +
        logisticFlux (σ t x) * deriv (deriv (S t)) x) x :=
    hgσ.mul hSxx.hasDerivAt
  refine ⟨hηt.differentiableAt, hprod.differentiableAt, ?_⟩
  rw [hηt.deriv, hprod.deriv, hcompat (σ t x)]
  have hflux_eq : deriv (fun y ↦ logisticFlux (σ t y) * deriv (S t) y) x =
      (deriv logisticFlux (σ t x) * deriv (σ t) x) * deriv (S t) x +
        logisticFlux (σ t x) * deriv (deriv (S t)) x := hflux.deriv
  linear_combination
    deriv η (σ t x) * hcont - deriv η (σ t x) * hflux_eq -
      (q (σ t x) - logisticFlux (σ t x) * deriv η (σ t x)) * hpot

/-! ### Distributional entropy inequality and shock dissipation -/

/-- Traveling-wave smooth entropy equality in the moving coordinate $\xi = x - ct$: if
$(\sigma, S)$ satisfies the classical traveling-wave ODEs at $\xi$ and $(\eta, q)$ is a smooth
convex entropy pair for `logisticFlux`, then
$\partial_\xi(-c\eta(\sigma) + \partial_\xi S \cdot q(\sigma)) +
  (\sigma - S)(q(\sigma) - g(\sigma)\eta'(\sigma)) = 0$. -/
theorem smooth_entropy_equality_tw {c ξ : ℝ} {σ S η q : ℝ → ℝ}
    (hσ_diff : DifferentiableAt ℝ σ ξ)
    (hflux : HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) 0 ξ)
    (hSxx : HasDerivAt (deriv S) (S ξ - σ ξ) ξ)
    (hent : TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q) :
    HasDerivAt (fun y ↦ -c * η (σ y) + deriv S y * q (σ y))
      (-((σ ξ - S ξ) * (q (σ ξ) - logisticFlux (σ ξ) * deriv η (σ ξ)))) ξ := by
  rw [TauCeti.PDE.isSmoothConvexEntropyPair_iff] at hent
  obtain ⟨_, hη_diff, _, hq_diff, hcompat⟩ := hent
  have hη : HasDerivAt (fun y ↦ -c * η (σ y)) (-c * (deriv η (σ ξ) * deriv σ ξ)) ξ :=
    ((hη_diff (σ ξ)).hasDerivAt.comp ξ hσ_diff.hasDerivAt).const_mul (-c)
  have hq : HasDerivAt (fun y ↦ deriv S y * q (σ y))
      ((S ξ - σ ξ) * q (σ ξ) + deriv S ξ * (deriv q (σ ξ) * deriv σ ξ)) ξ :=
    hSxx.mul ((hq_diff (σ ξ)).hasDerivAt.comp ξ hσ_diff.hasDerivAt)
  have hprod : HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y)
      (-c * deriv σ ξ + ((deriv logisticFlux (σ ξ) * deriv σ ξ) * deriv S ξ +
        logisticFlux (σ ξ) * (S ξ - σ ξ))) ξ :=
    (hσ_diff.hasDerivAt.const_mul (-c)).add
      (((differentiable_logisticFlux (σ ξ)).hasDerivAt.comp ξ hσ_diff.hasDerivAt).mul hSxx)
  have hzero : -c * deriv σ ξ + ((deriv logisticFlux (σ ξ) * deriv σ ξ) * deriv S ξ +
      logisticFlux (σ ξ) * (S ξ - σ ξ)) = 0 := hprod.unique hflux
  refine (hη.add hq).congr_deriv ?_
  rw [hcompat (σ ξ)]
  linear_combination deriv η (σ ξ) * hzero

/-- Distributional pairing of the entropy inequality in moving coordinates $\xi = x - ct$ on
$[a, b]$ against a test function $\psi$ vanishing at $a$ and $b$:
$-\int_a^b (-c\eta(\sigma(\xi)) + \partial_\xi S(\xi)\,q(\sigma(\xi)))\psi'(\xi)\,d\xi +
  \int_a^b (\sigma(\xi) - S(\xi))(q(\sigma(\xi)) -
    g(\sigma(\xi))\eta'(\sigma(\xi)))\psi(\xi)\,d\xi$. -/
noncomputable def distributionalEntropyPairing (c : ℝ) (σ S η q ψ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -(∫ ξ in a..b, (-c * η (σ ξ) + deriv S ξ * q (σ ξ)) * deriv ψ ξ) +
    ∫ ξ in a..b, (σ ξ - S ξ) * (q (σ ξ) - logisticFlux (σ ξ) * deriv η (σ ξ)) * ψ ξ

/-- Definitional expansion of `distributionalEntropyPairing`. -/
theorem distributionalEntropyPairing_def (c : ℝ) (σ S η q ψ : ℝ → ℝ) (a b : ℝ) :
    distributionalEntropyPairing c σ S η q ψ a b =
      -(∫ ξ in a..b, (-c * η (σ ξ) + deriv S ξ * q (σ ξ)) * deriv ψ ξ) +
        ∫ ξ in a..b, (σ ξ - S ξ) * (q (σ ξ) - logisticFlux (σ ξ) * deriv η (σ ξ)) * ψ ξ := rfl

/-- Distributional entropy inequality in moving coordinates $\xi = x - ct$: for every compact
interval $[a, b]$ and nonnegative $C^1$ test function $\psi$ vanishing at $a$ and $b$, the
distributional pairing is nonpositive. -/
def SatisfiesDistributionalEntropyIneq (c : ℝ) (σ S η q : ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ) (ψ : ℝ → ℝ), a < b → ContDiff ℝ 1 ψ → (∀ ξ, 0 ≤ ψ ξ) →
    ψ a = 0 → ψ b = 0 → distributionalEntropyPairing c σ S η q ψ a b ≤ 0

/-- Definitional characterization of `SatisfiesDistributionalEntropyIneq`. -/
theorem satisfiesDistributionalEntropyIneq_iff {c : ℝ} {σ S η q : ℝ → ℝ} :
    SatisfiesDistributionalEntropyIneq c σ S η q ↔
      ∀ (a b : ℝ) (ψ : ℝ → ℝ), a < b → ContDiff ℝ 1 ψ → (∀ ξ, 0 ≤ ψ ξ) →
        ψ a = 0 → ψ b = 0 → distributionalEntropyPairing c σ S η q ψ a b ≤ 0 := Iff.rfl

private lemma continuous_deriv_of_convexOn_univ {η : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ η) (hdiff : Differentiable ℝ η) : Continuous (deriv η) := by
  have hmono : Monotone (deriv η) :=
    fun a b hab ↦ hconv.monotoneOn_deriv (fun x _ ↦ hdiff x) (mem_univ a) (mem_univ b) hab
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hsl : Tendsto (slope η x) (𝓝[≠] x) (𝓝 (deriv η x)) :=
    hasDerivAt_iff_tendsto_slope.mp (hdiff x).hasDerivAt
  obtain ⟨δ₁, hδ₁, hR⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hsl.mono_left (nhdsWithin_mono x (s := Ioi x) fun _ hy ↦ ne_of_gt hy)) ε hε
  obtain ⟨δ₂, hδ₂, hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hsl.mono_left (nhdsWithin_mono x (s := Iio x) fun _ hy ↦ ne_of_lt hy)) ε hε
  obtain ⟨cR, hcR_mem, hcR_eq⟩ := exists_hasDerivAt_eq_slope η (deriv η)
    (show x < x + δ₁ / 2 by linarith) hdiff.continuous.continuousOn
    (fun z _ ↦ (hdiff z).hasDerivAt)
  obtain ⟨cL, hcL_mem, hcL_eq⟩ := exists_hasDerivAt_eq_slope η (deriv η)
    (show x - δ₂ / 2 < x by linarith) hdiff.continuous.continuousOn
    (fun z _ ↦ (hdiff z).hasDerivAt)
  have hR_lt : deriv η cR < deriv η x + ε := by
    have h1 := hR (show x < x + δ₁ / 2 by linarith) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ₁)]; linarith)
    rw [Real.dist_eq, slope_def_field] at h1
    rw [hcR_eq]; linarith [(abs_lt.mp h1).2]
  have hL_gt : deriv η x - ε < deriv η cL := by
    have h1 := hL (show x - δ₂ / 2 < x by linarith) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ₂)]; linarith)
    rw [Real.dist_eq, slope_def_field] at h1
    have hdiv : (η x - η (x - δ₂ / 2)) / (x - (x - δ₂ / 2)) =
        (η (x - δ₂ / 2) - η x) / (x - δ₂ / 2 - x) := by
      have hne : δ₂ / 2 ≠ 0 := (half_pos hδ₂).ne'
      have h1' : x - (x - δ₂ / 2) = δ₂ / 2 := by ring
      have h2' : x - δ₂ / 2 - x = -(δ₂ / 2) := by ring
      rw [h1', h2']; ring
    rw [hcL_eq, hdiv]; linarith [(abs_lt.mp h1).1]
  refine ⟨min (cR - x) (x - cL), lt_min (sub_pos.mpr hcR_mem.1) (sub_pos.mpr hcL_mem.2),
    fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hyR : y ≤ cR := by linarith [(abs_lt.mp hy).2, min_le_left (cR - x) (x - cL)]
  have hyL : cL ≤ y := by linarith [(abs_lt.mp hy).1, min_le_right (cR - x) (x - cL)]
  exact abs_lt.mpr ⟨by linarith [hmono hyL], by linarith [hmono hyR]⟩

private lemma intervalIntegrable_of_piecewise_cont {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (heq : ∀ x ∈ Ioo a b, f x = g x) :
    IntervalIntegrable f volume a b := by
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  refine hgi.congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := by
    rw [ae_iff]; simp
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
    MeasureTheory.ae_restrict_of_ae hne] with x hx hxb
  rw [uIoc_of_le hab] at hx
  exact (heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm

/-- Exact integration-by-parts formula for the distributional entropy pairing across a single
discontinuity $\xi_0 \in (a, b)$: for any smooth convex entropy pair $(\eta, q)$ of
`logisticFlux`, $C^1$ potential $S$, piecewise-smooth density $\sigma$ solving the traveling-wave
ODEs on $(a, \xi_0)$ and $(\xi_0, b)$ with one-sided limits $\sigma^\pm$ at $\xi_0$, and any $C^1$
test function $\psi$ with $\psi(a) = \psi(b) = 0$, the distributional pairing equals
$(\partial_\xi S(\xi_0)(q(\sigma^+) - q(\sigma^-)) -
  c(\eta(\sigma^+) - \eta(\sigma^-)))\psi(\xi_0)$. -/
theorem distributional_entropy_pairing_single_jump {c a ξ₀ b σMinus σPlus : ℝ}
    {σ S η q ψ : ℝ → ℝ} (ha : a < ξ₀) (hb : ξ₀ < b)
    (hS : ContDiff ℝ 1 S) (hψ : ContDiff ℝ 1 ψ) (hψa : ψ a = 0) (hψb : ψ b = 0)
    (hσL_cont : ContinuousOn σ (Ico a ξ₀)) (hσR_cont : ContinuousOn σ (Ioc ξ₀ b))
    (hlimL : Tendsto σ (𝓝[<] ξ₀) (𝓝 σMinus)) (hlimR : Tendsto σ (𝓝[>] ξ₀) (𝓝 σPlus))
    (hode : ∀ ξ ∈ Ioo a ξ₀ ∪ Ioo ξ₀ b,
      DifferentiableAt ℝ σ ξ ∧
        HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) 0 ξ ∧
        HasDerivAt (deriv S) (S ξ - σ ξ) ξ)
    (hent : TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q) :
    distributionalEntropyPairing c σ S η q ψ a b =
      (deriv S ξ₀ * (q σPlus - q σMinus) - c * (η σPlus - η σMinus)) * ψ ξ₀ := by
  have hη_cont : Continuous η :=
    (TauCeti.PDE.isSmoothConvexEntropyPair_iff.mp hent).2.1.continuous
  have hη'_cont : Continuous (deriv η) :=
    continuous_deriv_of_convexOn_univ (TauCeti.PDE.isSmoothConvexEntropyPair_iff.mp hent).1
      (TauCeti.PDE.isSmoothConvexEntropyPair_iff.mp hent).2.1
  have hq_cont : Continuous q :=
    (TauCeti.PDE.isSmoothConvexEntropyPair_iff.mp hent).2.2.2.1.continuous
  have hS_cont : Continuous S := hS.continuous
  have hS'_cont : Continuous (deriv S) := hS.continuous_deriv le_rfl
  have hψ_cont : Continuous ψ := hψ.continuous
  have hψ'_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  let G : ℝ → ℝ := fun ξ ↦ -c * η (σ ξ) + deriv S ξ * q (σ ξ)
  let R : ℝ → ℝ := fun ξ ↦ (σ ξ - S ξ) * (q (σ ξ) - logisticFlux (σ ξ) * deriv η (σ ξ))
  let F : ℝ → ℝ := fun ξ ↦ -(G ξ * ψ ξ)
  let σL : ℝ → ℝ := fun ξ ↦ if ξ < ξ₀ then σ ξ else σMinus
  let σR : ℝ → ℝ := fun ξ ↦ if ξ₀ < ξ then σ ξ else σPlus
  have hσL_Icc : ContinuousOn σL (Icc a ξ₀) := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · have heq : σ =ᶠ[𝓝[Icc a ξ₀] x] σL := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with y hy
        exact (ite_eq_left hy).symm
      have hsub : 𝓝[Icc a ξ₀] x ≤ 𝓝[Ico a ξ₀] x :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
          fun y hy ↦ ⟨hy.1.1, hy.2⟩)
      rw [ContinuousWithinAt, show σL x = σ x from ite_eq_left hlt]
      exact ((hσL_cont x ⟨hx.1, hlt⟩).mono_left hsub).congr' heq
    · rw [ContinuousWithinAt, show σL x = σMinus from ite_eq_right (lt_irrefl _),
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimL ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      dsimp only [σL]
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · rw [ite_eq_left hlt]; exact hball hlt hdist
      · rw [ite_eq_right (lt_irrefl _), dist_self]; exact hε
  have hσR_Icc : ContinuousOn σR (Icc ξ₀ b) := by
    intro x hx
    rcases lt_or_eq_of_le hx.1 with hgt | rfl
    · have heq : σ =ᶠ[𝓝[Icc ξ₀ b] x] σR := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with y hy
        exact (ite_eq_left hy).symm
      have hsub : 𝓝[Icc ξ₀ b] x ≤ 𝓝[Ioc ξ₀ b] x :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))
          fun y hy ↦ ⟨hy.2, hy.1.2⟩)
      rw [ContinuousWithinAt, show σR x = σ x from ite_eq_left hgt]
      exact ((hσR_cont x ⟨hgt, hx.2⟩).mono_left hsub).congr' heq
    · rw [ContinuousWithinAt, show σR ξ₀ = σPlus from ite_eq_right (lt_irrefl _),
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimR ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      dsimp only [σR]
      rcases lt_or_eq_of_le hy.1 with hgt | rfl
      · rw [ite_eq_left hgt]; exact hball hgt hdist
      · rw [ite_eq_right (lt_irrefl _), dist_self]; exact hε
  have hint_g : ∀ {u v : ℝ} {σe : ℝ → ℝ}, u ≤ v → ContinuousOn σe (Icc u v) →
      (∀ x ∈ Ioo u v, σ x = σe x) →
      IntervalIntegrable (fun ξ ↦ G ξ * deriv ψ ξ) volume u v ∧
        IntervalIntegrable (fun ξ ↦ R ξ * ψ ξ) volume u v := fun {u v σe} huv hcont heq ↦ by
    have hGL : ContinuousOn (fun ξ ↦ (-c * η (σe ξ) + deriv S ξ * q (σe ξ)) * deriv ψ ξ)
        (Icc u v) :=
      (((continuousOn_const.mul (hη_cont.comp_continuousOn hcont)).add
        (hS'_cont.continuousOn.mul (hq_cont.comp_continuousOn hcont))).mul hψ'_cont.continuousOn)
    have hRL : ContinuousOn (fun ξ ↦ (σe ξ - S ξ) *
        (q (σe ξ) - logisticFlux (σe ξ) * deriv η (σe ξ)) * ψ ξ) (Icc u v) :=
      (((hcont.sub hS_cont.continuousOn).mul ((hq_cont.comp_continuousOn hcont).sub
        ((differentiable_logisticFlux.continuous.comp_continuousOn hcont).mul
          (hη'_cont.comp_continuousOn hcont)))).mul hψ_cont.continuousOn)
    refine ⟨intervalIntegrable_of_piecewise_cont huv hGL (fun x hx ↦ by simp [G, heq x hx]),
      intervalIntegrable_of_piecewise_cont huv hRL (fun x hx ↦ by simp [R, heq x hx])⟩
  have hL_int := hint_g ha.le hσL_Icc (fun x hx ↦ (ite_eq_left hx.2).symm)
  have hR_int := hint_g hb.le hσR_Icc (fun x hx ↦ (ite_eq_left hx.1).symm)
  have hF_deriv : ∀ ξ ∈ Ioo a ξ₀ ∪ Ioo ξ₀ b, HasDerivAt F (-(G ξ * deriv ψ ξ) + R ξ * ψ ξ) ξ := by
    intro ξ hξ
    obtain ⟨hσd, hfl, hSxx⟩ := hode ξ hξ
    have hGd := smooth_entropy_equality_tw hσd hfl hSxx hent
    exact (hGd.mul (hψ_diff ξ).hasDerivAt).neg.congr_deriv (by dsimp only [G, R]; ring)
  have hF_lim : ∀ {x₀ l : ℝ} {s : Set ℝ}, Tendsto σ (𝓝[s] x₀) (𝓝 l) →
      Tendsto F (𝓝[s] x₀) (𝓝 (-((-c * η l + deriv S x₀ * q l) * ψ x₀))) := fun {x₀ l s} hσl ↦ by
    have hG_lim : Tendsto G (𝓝[s] x₀) (𝓝 (-c * η l + deriv S x₀ * q l)) :=
      (tendsto_const_nhds.mul (hη_cont.continuousAt.tendsto.comp hσl)).add
        ((hS'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
          (hq_cont.continuousAt.tendsto.comp hσl))
    exact (hG_lim.mul (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).neg
  have hσa : Tendsto σ (𝓝[>] a) (𝓝 (σ a)) :=
    (hσL_cont a ⟨le_rfl, ha⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ha)
        fun _ hy ↦ ⟨hy.1.le, hy.2⟩))
  have hσb : Tendsto σ (𝓝[<] b) (𝓝 (σ b)) :=
    (hσR_cont b ⟨hb, le_rfl⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hb)
        fun _ hy ↦ ⟨hy.1, hy.2.le⟩))
  have hF_a : Tendsto F (𝓝[>] a) (𝓝 0) := by
    simpa [hψa] using hF_lim hσa
  have hF_b : Tendsto F (𝓝[<] b) (𝓝 0) := by
    simpa [hψb] using hF_lim hσb
  have hF_L := hF_lim hlimL
  have hF_R := hF_lim hlimR
  have hintL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
    (fun ξ hξ ↦ hF_deriv ξ (Or.inl hξ)) (hL_int.1.neg.add hL_int.2) hF_a hF_L
  have hintR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    (fun ξ hξ ↦ hF_deriv ξ (Or.inr hξ)) (hR_int.1.neg.add hR_int.2) hF_R hF_b
  have hsplitG := intervalIntegral.integral_add_adjacent_intervals hL_int.1 hR_int.1
  have hsplitR := intervalIntegral.integral_add_adjacent_intervals hL_int.2 hR_int.2
  have haddL : ∫ ξ in a..ξ₀, (-(G ξ * deriv ψ ξ) + R ξ * ψ ξ) =
      -(∫ ξ in a..ξ₀, G ξ * deriv ψ ξ) + ∫ ξ in a..ξ₀, R ξ * ψ ξ := by
    have hneg : IntervalIntegrable (fun ξ ↦ -(G ξ * deriv ψ ξ)) volume a ξ₀ := hL_int.1.neg
    rw [intervalIntegral.integral_add hneg hL_int.2, intervalIntegral.integral_neg]
  have haddR : ∫ ξ in ξ₀..b, (-(G ξ * deriv ψ ξ) + R ξ * ψ ξ) =
      -(∫ ξ in ξ₀..b, G ξ * deriv ψ ξ) + ∫ ξ in ξ₀..b, R ξ * ψ ξ := by
    have hneg : IntervalIntegrable (fun ξ ↦ -(G ξ * deriv ψ ξ)) volume ξ₀ b := hR_int.1.neg
    rw [intervalIntegral.integral_add hneg hR_int.2, intervalIntegral.integral_neg]
  rw [distributionalEntropyPairing_def]
  change -(∫ ξ in a..b, G ξ * deriv ψ ξ) + ∫ ξ in a..b, R ξ * ψ ξ = _
  rw [← hsplitG, ← hsplitR]
  linarith [hintL, hintR, haddL, haddR]

/-- Derivation of the shock entropy dissipation inequality from the distributional entropy
inequality across a single discontinuity $\xi_0 \in (a, b)$: if a piecewise-smooth traveling wave
satisfies `SatisfiesDistributionalEntropyIneq c σ S η q`, then the jump at $\xi_0$ satisfies
`MeasureTheory.SatisfiesShockEntropyDissipation η (fun u ↦ deriv S ξ₀ * q u) c σMinus σPlus`. -/
theorem shock_entropy_dissipation_of_distributional_single_jump {c a ξ₀ b σMinus σPlus : ℝ}
    {σ S η q : ℝ → ℝ} (ha : a < ξ₀) (hb : ξ₀ < b)
    (hS : ContDiff ℝ 1 S)
    (hσL_cont : ContinuousOn σ (Ico a ξ₀)) (hσR_cont : ContinuousOn σ (Ioc ξ₀ b))
    (hlimL : Tendsto σ (𝓝[<] ξ₀) (𝓝 σMinus)) (hlimR : Tendsto σ (𝓝[>] ξ₀) (𝓝 σPlus))
    (hode : ∀ ξ ∈ Ioo a ξ₀ ∪ Ioo ξ₀ b,
      DifferentiableAt ℝ σ ξ ∧
        HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) 0 ξ ∧
        HasDerivAt (deriv S) (S ξ - σ ξ) ξ)
    (hent : TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q)
    (hdist : SatisfiesDistributionalEntropyIneq c σ S η q) :
    MeasureTheory.SatisfiesShockEntropyDissipation η (fun u ↦ deriv S ξ₀ * q u) c σMinus σPlus := by
  let ψ : ℝ → ℝ := fun ξ ↦ ((ξ - a) * (b - ξ)) ^ 2
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    (((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)).pow 2)
  have hψ_nn : ∀ ξ, 0 ≤ ψ ξ := fun ξ ↦ sq_nonneg _
  have hψa : ψ a = 0 := by simp [ψ]
  have hψb : ψ b = 0 := by simp [ψ]
  have hψ₀_pos : 0 < ψ ξ₀ := sq_pos_of_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hle := hdist a b ψ (ha.trans hb) hψ_c1 hψ_nn hψa hψb
  rw [distributional_entropy_pairing_single_jump ha hb hS hψ_c1 hψa hψb hσL_cont hσR_cont
    hlimL hlimR hode hent] at hle
  have hjump := nonpos_of_mul_nonpos_left hle hψ₀_pos
  rw [MeasureTheory.satisfiesShockEntropyDissipation_iff]
  linarith

/-! ### Rankine–Hugoniot and entropy jump conditions -/

/-- Rankine–Hugoniot jump relations across a discontinuity with speed $s = x'(t)$:
$[[S]] = 0$, $[[\partial_x S]] = 0$, and $s[[\sigma]] - [[g(\sigma)\partial_x S]] = 0$. -/
def HasRHJump (s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ) : Prop :=
  SPlus - SMinus = 0 ∧
    SxPlus - SxMinus = 0 ∧
    s * (σPlus - σMinus) - (logisticFlux σPlus * SxPlus - logisticFlux σMinus * SxMinus) = 0

/-- Definitional characterization of `HasRHJump`. -/
theorem hasRHJump_iff {s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ} :
    HasRHJump s σMinus σPlus SMinus SPlus SxMinus SxPlus ↔
      SPlus - SMinus = 0 ∧
        SxPlus - SxMinus = 0 ∧
        s * (σPlus - σMinus) -
          (logisticFlux σPlus * SxPlus - logisticFlux σMinus * SxMinus) = 0 := Iff.rfl

/-- Kružkov shock entropy dissipation inequality across a discontinuity with speed $s$ and
continuous potential slope $S_x = \partial_x S$, derived from the distributional entropy
inequality: $S_x [[q_{\sigma_0}(\sigma)]] - s[[\eta_{\sigma_0}(\sigma)]] \le 0$ for all
$\sigma_0 \in [0, 1]$ (equivalently `MeasureTheory.SatisfiesShockEntropyDissipation`). -/
def HasKruzkovEntropyJump (s σMinus σPlus Sx : ℝ) : Prop :=
  ∀ σ₀ ∈ Icc (0 : ℝ) 1,
    MeasureTheory.SatisfiesShockEntropyDissipation (TauCeti.PDE.kruzkovEntropy σ₀)
      (fun u ↦ Sx * TauCeti.PDE.kruzkovFlux logisticFlux σ₀ u) s σMinus σPlus

/-- Definitional characterization of `HasKruzkovEntropyJump`. -/
theorem hasKruzkovEntropyJump_iff {s σMinus σPlus Sx : ℝ} :
    HasKruzkovEntropyJump s σMinus σPlus Sx ↔
      ∀ σ₀ ∈ Icc (0 : ℝ) 1,
        Sx * (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
            TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus) -
          s * (TauCeti.PDE.kruzkovEntropy σ₀ σPlus -
            TauCeti.PDE.kruzkovEntropy σ₀ σMinus) ≤ 0 := by
  simp only [HasKruzkovEntropyJump, MeasureTheory.satisfiesShockEntropyDissipation_iff]
  constructor <;> intro h σ₀ hσ₀ <;> linarith [h σ₀ hσ₀]

/-- Smooth convex shock entropy dissipation inequality across a discontinuity with speed $s$ and
slope $S_x$: $S_x [[q(\sigma)]] - s[[\eta(\sigma)]] \le 0$ for every smooth convex entropy pair
$(\eta, q)$ of `logisticFlux`. -/
def HasConvexEntropyJump (s σMinus σPlus Sx : ℝ) : Prop :=
  ∀ η q : ℝ → ℝ, TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q →
    MeasureTheory.SatisfiesShockEntropyDissipation η (fun u ↦ Sx * q u) s σMinus σPlus

/-- Definitional characterization of `HasConvexEntropyJump`. -/
theorem hasConvexEntropyJump_iff {s σMinus σPlus Sx : ℝ} :
    HasConvexEntropyJump s σMinus σPlus Sx ↔
      ∀ η q : ℝ → ℝ, TauCeti.PDE.IsSmoothConvexEntropyPair logisticFlux η q →
        Sx * (q σPlus - q σMinus) - s * (η σPlus - η σMinus) ≤ 0 := by
  simp only [HasConvexEntropyJump, MeasureTheory.satisfiesShockEntropyDissipation_iff]
  constructor <;> intro h η q hent <;> linarith [h η q hent]

/-- Admissible entropy jump conditions consistent with the distributional entropy inequality:
$[[S]] = [[\partial_x S]] = 0$, $s = \partial_x S(1 - \sigma^+ - \sigma^-)$ at a genuine
discontinuity $\sigma^+ \ne \sigma^-$, $\partial_x S \ge 0$ if $\sigma^+ > \sigma^-$, and
$\partial_x S \le 0$ if $\sigma^+ < \sigma^-$. -/
def HasAdmissibleJump (s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ) : Prop :=
  SPlus - SMinus = 0 ∧
    SxPlus - SxMinus = 0 ∧
    (σPlus ≠ σMinus → s = SxPlus * (1 - σPlus - σMinus)) ∧
    (σMinus < σPlus → 0 ≤ SxPlus) ∧
    (σPlus < σMinus → SxPlus ≤ 0)

/-- Definitional characterization of `HasAdmissibleJump`. -/
theorem hasAdmissibleJump_iff {s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ} :
    HasAdmissibleJump s σMinus σPlus SMinus SPlus SxMinus SxPlus ↔
      SPlus - SMinus = 0 ∧
        SxPlus - SxMinus = 0 ∧
        (σPlus ≠ σMinus → s = SxPlus * (1 - σPlus - σMinus)) ∧
        (σMinus < σPlus → 0 ≤ SxPlus) ∧
        (σPlus < σMinus → SxPlus ≤ 0) := Iff.rfl

/-- Jump conditions across a genuine discontinuity ($\sigma^+ \ne \sigma^-$) with
$\sigma^\pm \in [0, 1]$: the Rankine–Hugoniot relations and Kružkov shock entropy dissipation
imply $[[S]] = [[\partial_x S]] = 0$, $s = \partial_x S (1 - \sigma^+ - \sigma^-)$,
$\partial_x S \ge 0$ if $\sigma^+ > \sigma^-$, and $\partial_x S \le 0$ if $\sigma^+ < \sigma^-$. -/
theorem prop_jump_conditions {s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ}
    (hMinus : σMinus ∈ Icc (0 : ℝ) 1) (hPlus : σPlus ∈ Icc (0 : ℝ) 1)
    (hne : σPlus ≠ σMinus)
    (hRH : HasRHJump s σMinus σPlus SMinus SPlus SxMinus SxPlus)
    (hEnt : HasKruzkovEntropyJump s σMinus σPlus SxPlus) :
    SPlus - SMinus = 0 ∧
      SxPlus - SxMinus = 0 ∧
      s = SxPlus * (1 - σPlus - σMinus) ∧
      (σMinus < σPlus → 0 ≤ SxPlus) ∧
      (σPlus < σMinus → SxPlus ≤ 0) := by
  obtain ⟨hS, hSx, hflux⟩ := hRH
  rw [hasKruzkovEntropyJump_iff] at hEnt
  have hSxEq : SxMinus = SxPlus := by linarith
  have hs : s = SxPlus * (1 - σPlus - σMinus) := by
    have hdiff : (σPlus - σMinus) * (s - SxPlus * (1 - σPlus - σMinus)) = 0 := by
      have hfac := logisticFlux_sub σPlus σMinus
      rw [hSxEq] at hflux
      linear_combination hflux + SxPlus * hfac
    have hne' : σPlus - σMinus ≠ 0 := sub_ne_zero.mpr hne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne')
  refine ⟨hS, hSx, hs, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · let σ₀ : ℝ := (σMinus + σPlus) / 2
    have hσ₀_mem : σ₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [σ₀]; linarith [hMinus.1, hPlus.1], by dsimp [σ₀]; linarith [hMinus.2, hPlus.2]⟩
    have h1 : σMinus ≤ σ₀ := by dsimp [σ₀]; linarith
    have h2 : σ₀ ≤ σPlus := by dsimp [σ₀]; linarith
    have hI := hEnt σ₀ hσ₀_mem
    have hid := kruzkov_jump_identity_of_le h1 h2
    have hprod_ge : 0 ≤ SxPlus * (-2 * (σ₀ - σPlus) * (σ₀ - σMinus)) := by
      rw [← hid]
      rw [hs] at hI
      linarith
    have hpos : 0 < -2 * (σ₀ - σPlus) * (σ₀ - σMinus) := by
      dsimp [σ₀]; nlinarith
    exact nonneg_of_mul_nonneg_left hprod_ge hpos
  · let σ₀ : ℝ := (σMinus + σPlus) / 2
    have hσ₀_mem : σ₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨by dsimp [σ₀]; linarith [hMinus.1, hPlus.1], by dsimp [σ₀]; linarith [hMinus.2, hPlus.2]⟩
    have h1 : σPlus ≤ σ₀ := by dsimp [σ₀]; linarith
    have h2 : σ₀ ≤ σMinus := by dsimp [σ₀]; linarith
    have hI := hEnt σ₀ hσ₀_mem
    have hid := kruzkov_jump_identity_of_ge h1 h2
    have hprod_ge : 0 ≤ SxPlus * (2 * (σ₀ - σPlus) * (σ₀ - σMinus)) := by
      rw [← hid]
      rw [hs] at hI
      linarith
    have hneg : 2 * (σ₀ - σPlus) * (σ₀ - σMinus) < 0 := by
      dsimp [σ₀]; nlinarith
    exact nonpos_of_mul_nonneg_left hprod_ge hneg

/-- Complete equivalence between the Rankine–Hugoniot plus Kružkov shock entropy dissipation
conditions and `HasAdmissibleJump` for any $\sigma^\pm \in [0, 1]$ (including continuity points
$\sigma^+ = \sigma^-$). -/
theorem hasRHJump_and_kruzkov_iff_admissible {s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ}
    (hMinus : σMinus ∈ Icc (0 : ℝ) 1) (hPlus : σPlus ∈ Icc (0 : ℝ) 1) :
    (HasRHJump s σMinus σPlus SMinus SPlus SxMinus SxPlus ∧
        HasKruzkovEntropyJump s σMinus σPlus SxPlus) ↔
      HasAdmissibleJump s σMinus σPlus SMinus SPlus SxMinus SxPlus := by
  constructor
  · rintro ⟨hRH, hEnt⟩
    by_cases hne : σPlus = σMinus
    · obtain ⟨hS, hSx, _⟩ := hRH
      exact ⟨hS, hSx, fun h ↦ absurd hne h, fun h ↦ by linarith, fun h ↦ by linarith⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := prop_jump_conditions hMinus hPlus hne hRH hEnt
      exact ⟨h1, h2, fun _ ↦ h3, h4, h5⟩
  · rintro ⟨hS, hSx, hs, hup, hdown⟩
    have hSxEq : SxMinus = SxPlus := by linarith
    constructor
    · refine ⟨hS, hSx, ?_⟩
      by_cases hne : σPlus = σMinus
      · subst hne; rw [hSxEq]; ring
      · rw [hs hne, hSxEq]
        have hfac := logisticFlux_sub σPlus σMinus
        linear_combination -SxPlus * hfac
    · rw [hasKruzkovEntropyJump_iff]
      intro σ₀ _
      by_cases hne : σPlus = σMinus
      · subst hne; simp
      · have hs' : s = SxPlus * (1 - σPlus - σMinus) := hs hne
        rw [hs']
        have hrew :
            SxPlus *
                (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
                  TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus) -
              SxPlus * (1 - σPlus - σMinus) *
                (TauCeti.PDE.kruzkovEntropy σ₀ σPlus - TauCeti.PDE.kruzkovEntropy σ₀ σMinus) =
              -(SxPlus *
                ((1 - σPlus - σMinus) *
                    (TauCeti.PDE.kruzkovEntropy σ₀ σPlus - TauCeti.PDE.kruzkovEntropy σ₀ σMinus) -
                  (TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σPlus -
                    TauCeti.PDE.kruzkovFlux logisticFlux σ₀ σMinus))) := by ring
        rw [hrew, neg_nonpos]
        rcases lt_or_gt_of_ne hne with hgt | hlt
        · by_cases hmid : σPlus ≤ σ₀ ∧ σ₀ ≤ σMinus
          · rw [kruzkov_jump_identity_of_ge hmid.1 hmid.2]
            have hsign : 2 * (σ₀ - σPlus) * (σ₀ - σMinus) ≤ 0 := by nlinarith [hmid.1, hmid.2]
            exact mul_nonneg_of_nonpos_of_nonpos (hdown hgt) hsign
          · have hout : σ₀ ≤ min σMinus σPlus ∨ max σMinus σPlus ≤ σ₀ := by
              rw [min_eq_right hgt.le, max_eq_left hgt.le]
              by_cases h1 : σ₀ ≤ σPlus
              · exact Or.inl h1
              · push Not at h1
                exact Or.inr (le_of_not_ge fun h2 ↦ hmid ⟨h1.le, h2⟩)
            rw [kruzkov_jump_identity_outside hout, mul_zero]
        · by_cases hmid : σMinus ≤ σ₀ ∧ σ₀ ≤ σPlus
          · rw [kruzkov_jump_identity_of_le hmid.1 hmid.2]
            have hsign : 0 ≤ -2 * (σ₀ - σPlus) * (σ₀ - σMinus) := by nlinarith [hmid.1, hmid.2]
            exact mul_nonneg (hup hlt) hsign
          · have hout : σ₀ ≤ min σMinus σPlus ∨ max σMinus σPlus ≤ σ₀ := by
              rw [min_eq_left hlt.le, max_eq_right hlt.le]
              by_cases h1 : σ₀ ≤ σMinus
              · exact Or.inl h1
              · push Not at h1
                exact Or.inr (le_of_not_ge fun h2 ↦ hmid ⟨h1.le, h2⟩)
            rw [kruzkov_jump_identity_outside hout, mul_zero]

/-- An admissible jump satisfies the shock entropy dissipation inequality for every smooth convex
entropy pair $(\eta, q)$ of `logisticFlux`. -/
theorem hasConvexEntropyJump_of_admissible {s σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ}
    (hadm : HasAdmissibleJump s σMinus σPlus SMinus SPlus SxMinus SxPlus) :
    HasConvexEntropyJump s σMinus σPlus SxPlus := by
  obtain ⟨_, _, hs, hup, hdown⟩ := hadm
  rw [hasConvexEntropyJump_iff]
  intro η q hent
  by_cases hne : σPlus = σMinus
  · subst hne; simp
  · rw [hs hne]
    rw [TauCeti.PDE.isSmoothConvexEntropyPair_iff] at hent
    obtain ⟨hconv, hη_diff, _, hq_diff, hcompat⟩ := hent
    have hmonoOn : MonotoneOn (deriv η) univ := hconv.monotoneOn_deriv (fun x _ ↦ hη_diff x)
    have hmono : Monotone (deriv η) := fun a b hab ↦ hmonoOn (mem_univ a) (mem_univ b) hab
    let m : ℝ := (σPlus + σMinus) / 2
    let F : ℝ → ℝ := fun u ↦ (1 - σPlus - σMinus) * η u - q u
    have hF_deriv : ∀ u, HasDerivAt F ((2 * u - 2 * m) * deriv η u) u := fun u ↦ by
      have h1 := ((hη_diff u).hasDerivAt.const_mul (1 - σPlus - σMinus)).sub (hq_diff u).hasDerivAt
      convert h1 using 1
      rw [hcompat u, deriv_logisticFlux]
      dsimp [m]; ring
    let G : ℝ → ℝ := fun h ↦ F (m + h) - F (m - h)
    have hG_deriv : ∀ h, HasDerivAt G (2 * h * (deriv η (m + h) - deriv η (m - h))) h := fun h ↦ by
      have hadd : HasDerivAt (fun x : ℝ ↦ m + x) 1 h := by
        simpa using (hasDerivAt_id h).const_add m
      have hsub : HasDerivAt (fun x : ℝ ↦ m - x) (-1) h :=
        ((hasDerivAt_const h m).sub (hasDerivAt_id h)).congr_deriv (by ring)
      have hp : HasDerivAt (fun x ↦ F (m + x)) ((2 * (m + h) - 2 * m) * deriv η (m + h) * 1) h :=
        (hF_deriv (m + h)).comp h hadd
      have hm : HasDerivAt (fun x ↦ F (m - x))
          ((2 * (m - h) - 2 * m) * deriv η (m - h) * (-1)) h :=
        (hF_deriv (m - h)).comp h hsub
      exact (hp.sub hm).congr_deriv (by ring)
    have hG_mono : MonotoneOn G (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun h _ ↦ (hG_deriv h).continuousAt.continuousWithinAt)
        (fun h _ ↦ (hG_deriv h).differentiableAt.differentiableWithinAt) fun h hh ↦ ?_
      rw [interior_Ici] at hh
      have hh0 : 0 < h := mem_Ioi.mp hh
      rw [(hG_deriv h).deriv]
      exact mul_nonneg (by linarith) (sub_nonneg.mpr (hmono (by linarith)))
    have hG0 : G 0 = 0 := by simp [G]
    have hrew :
        SxPlus * (q σPlus - q σMinus) - SxPlus * (1 - σPlus - σMinus) * (η σPlus - η σMinus) =
          -(SxPlus * (F σPlus - F σMinus)) := by
      dsimp [F]; ring
    rw [hrew, neg_nonpos]
    rcases lt_or_gt_of_ne hne with hgt | hlt
    · let h₀ : ℝ := (σMinus - σPlus) / 2
      have hh₀ : 0 ≤ h₀ := by dsimp [h₀]; linarith
      have hGge : 0 ≤ G h₀ := hG0 ▸ hG_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hh₀ hh₀
      have hGeq : G h₀ = F σMinus - F σPlus := by
        dsimp [G, m, h₀]; congr 1 <;> congr 1 <;> ring
      exact mul_nonneg_of_nonpos_of_nonpos (hdown hgt) (by linarith)
    · let h₀ : ℝ := (σPlus - σMinus) / 2
      have hh₀ : 0 ≤ h₀ := by dsimp [h₀]; linarith
      have hGge : 0 ≤ G h₀ := hG0 ▸ hG_mono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hh₀ hh₀
      have hGeq : G h₀ = F σPlus - F σMinus := by
        dsimp [G, m, h₀]; congr 1 <;> congr 1 <;> ring
      exact mul_nonneg (hup hlt) (by linarith)

/-- Curve formulation of the jump conditions: along a space-time discontinuity curve $(t, x(t))$
where the elliptic potential $S(t, \cdot)$ is $C^1$ with one-sided spatial limits
$\sigma^\pm, S^\pm, (\partial_x S)^\pm$, the Rankine–Hugoniot flux balance and Kružkov shock
entropy dissipation yield $[[S]] = [[\partial_x S]] = 0$,
$x'(t) = (\partial_x S)(t, x(t)) (1 - \sigma^+ - \sigma^-)$, $\partial_x S \ge 0$ if
$\sigma^+ > \sigma^-$, and $\partial_x S \le 0$ if $\sigma^+ < \sigma^-$. -/
theorem prop_jump_conditions_along_curve {S : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    {σMinus σPlus SMinus SPlus SxMinus SxPlus : ℝ}
    (hMinus : σMinus ∈ Icc (0 : ℝ) 1) (hPlus : σPlus ∈ Icc (0 : ℝ) 1)
    (hne : σPlus ≠ σMinus) (hS_c1 : ContDiff ℝ 1 (S t))
    (hlimSMinus : Tendsto (S t) (𝓝[<] x t) (𝓝 SMinus))
    (hlimSPlus : Tendsto (S t) (𝓝[>] x t) (𝓝 SPlus))
    (hlimSxMinus : Tendsto (deriv (S t)) (𝓝[<] x t) (𝓝 SxMinus))
    (hlimSxPlus : Tendsto (deriv (S t)) (𝓝[>] x t) (𝓝 SxPlus))
    (hflux : deriv x t * (σPlus - σMinus) -
      (logisticFlux σPlus * SxPlus - logisticFlux σMinus * SxMinus) = 0)
    (hEnt : HasKruzkovEntropyJump (deriv x t) σMinus σPlus (deriv (S t) (x t))) :
    SPlus - SMinus = 0 ∧
      SxPlus - SxMinus = 0 ∧
      deriv x t = deriv (S t) (x t) * (1 - σPlus - σMinus) ∧
      (σMinus < σPlus → 0 ≤ deriv (S t) (x t)) ∧
      (σPlus < σMinus → deriv (S t) (x t) ≤ 0) := by
  have hS_cont : ContinuousAt (S t) (x t) := hS_c1.continuous.continuousAt
  have hSx_cont : ContinuousAt (deriv (S t)) (x t) := (hS_c1.continuous_deriv le_rfl).continuousAt
  have hSM : SMinus = S t (x t) :=
    tendsto_nhds_unique hlimSMinus (hS_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hSP : SPlus = S t (x t) :=
    tendsto_nhds_unique hlimSPlus (hS_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hSxM : SxMinus = deriv (S t) (x t) :=
    tendsto_nhds_unique hlimSxMinus (hSx_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hSxP : SxPlus = deriv (S t) (x t) :=
    tendsto_nhds_unique hlimSxPlus (hSx_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hRH : HasRHJump (deriv x t) σMinus σPlus SMinus SPlus SxMinus SxPlus :=
    ⟨by linarith, by linarith, hflux⟩
  rw [← hSxP] at hEnt ⊢
  exact prop_jump_conditions hMinus hPlus hne hRH hEnt

/-! ### Traveling-wave profiles, one-sided semi-waves, and flux conservation -/

/-- Traveling-wave density profile lifted to space-time: $\sigma(t, x) = \sigma_c(x - ct)$. -/
def travelingWaveDensity (c : ℝ) (σ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  σ (x - c * t)

/-- Pointwise evaluation of `travelingWaveDensity`. -/
@[simp]
theorem travelingWaveDensity_apply (c : ℝ) (σ : ℝ → ℝ) (t x : ℝ) :
    travelingWaveDensity c σ t x = σ (x - c * t) := rfl

/-- Traveling-wave potential profile lifted to space-time: $S(t, x) = S_c(x - ct)$. -/
def travelingWavePotential (c : ℝ) (S : ℝ → ℝ) (t x : ℝ) : ℝ :=
  S (x - c * t)

/-- Pointwise evaluation of `travelingWavePotential`. -/
@[simp]
theorem travelingWavePotential_apply (c : ℝ) (S : ℝ → ℝ) (t x : ℝ) :
    travelingWavePotential c S t x = S (x - c * t) := rfl

/-- Existence of left and right limits $\sigma(\xi_0^-)$ and $\sigma(\xi_0^+)$ at $\xi_0$. -/
def HasOneSidedLimits (σ : ℝ → ℝ) (ξ₀ σMinus σPlus : ℝ) : Prop :=
  Tendsto σ (𝓝[<] ξ₀) (𝓝 σMinus) ∧ Tendsto σ (𝓝[>] ξ₀) (𝓝 σPlus)

/-- Definitional characterization of `HasOneSidedLimits`. -/
theorem hasOneSidedLimits_iff {σ : ℝ → ℝ} {ξ₀ σMinus σPlus : ℝ} :
    HasOneSidedLimits σ ξ₀ σMinus σPlus ↔
      Tendsto σ (𝓝[<] ξ₀) (𝓝 σMinus) ∧ Tendsto σ (𝓝[>] ξ₀) (𝓝 σPlus) := Iff.rfl

/-- A continuous point $\xi_0$ of $\sigma$ has both one-sided limits equal to $\sigma(\xi_0)$. -/
theorem hasOneSidedLimits_of_continuousAt {σ : ℝ → ℝ} {ξ₀ : ℝ} (h : ContinuousAt σ ξ₀) :
    HasOneSidedLimits σ ξ₀ (σ ξ₀) (σ ξ₀) :=
  ⟨h.tendsto.mono_left nhdsWithin_le_nhds, h.tendsto.mono_left nhdsWithin_le_nhds⟩

/-- A piecewise-smooth entropy traveling-wave profile $(\sigma, S)$ of speed $c$ with jump/interface
set $J \subseteq \mathbb{R}$:
1. $\sigma(\xi) \in [0, 1]$ for all $\xi \in \mathbb{R}$;
2. $S \in C^1(\mathbb{R})$ (so $[[S]] = [[\partial_\xi S]] = 0$ everywhere);
3. Off $J$, $\sigma$ is differentiable and the traveling-wave ODEs
   $\partial_\xi(-c\sigma + g(\sigma)\partial_\xi S) = 0$ and $-\partial_{\xi\xi} S + S = \sigma$
   hold classically;
4. At every $\xi \in J$, one-sided limits $\sigma(\xi^\pm) \in [0, 1]$ exist,
   $\sigma(\xi) \in \{\sigma(\xi^-), \sigma(\xi^+)\}$, and the Rankine–Hugoniot and Kružkov
   entropy jump conditions hold with speed $c$ and slope $\partial_\xi S(\xi)$. -/
def IsEntropyTravelingWave (c : ℝ) (J : Set ℝ) (σ S : ℝ → ℝ) : Prop :=
  (∀ ξ, σ ξ ∈ Icc (0 : ℝ) 1) ∧
    ContDiff ℝ 1 S ∧
    (∀ ξ ∉ J, DifferentiableAt ℝ σ ξ ∧
      HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) 0 ξ ∧
      HasDerivAt (deriv S) (S ξ - σ ξ) ξ) ∧
    (∀ ξ ∈ J, ∃ σMinus σPlus,
      σMinus ∈ Icc (0 : ℝ) 1 ∧
      σPlus ∈ Icc (0 : ℝ) 1 ∧
      HasOneSidedLimits σ ξ σMinus σPlus ∧
      (σ ξ = σMinus ∨ σ ξ = σPlus) ∧
      HasRHJump c σMinus σPlus (S ξ) (S ξ) (deriv S ξ) (deriv S ξ) ∧
      HasKruzkovEntropyJump c σMinus σPlus (deriv S ξ))

/-- Definitional characterization of `IsEntropyTravelingWave`. -/
theorem isEntropyTravelingWave_iff {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ} :
    IsEntropyTravelingWave c J σ S ↔
      (∀ ξ, σ ξ ∈ Icc (0 : ℝ) 1) ∧
        ContDiff ℝ 1 S ∧
        (∀ ξ ∉ J, DifferentiableAt ℝ σ ξ ∧
          HasDerivAt (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) 0 ξ ∧
          HasDerivAt (deriv S) (S ξ - σ ξ) ξ) ∧
        (∀ ξ ∈ J, ∃ σMinus σPlus,
          σMinus ∈ Icc (0 : ℝ) 1 ∧
          σPlus ∈ Icc (0 : ℝ) 1 ∧
          HasOneSidedLimits σ ξ σMinus σPlus ∧
          (σ ξ = σMinus ∨ σ ξ = σPlus) ∧
          HasRHJump c σMinus σPlus (S ξ) (S ξ) (deriv S ξ) (deriv S ξ) ∧
          HasKruzkovEntropyJump c σMinus σPlus (deriv S ξ)) := Iff.rfl

/-- Left far-field equilibrium condition $\sigma(\xi) \to \sigma_\infty$,
$S(\xi) \to \sigma_\infty$, $\partial_\xi S(\xi) \to 0$ as $\xi \to -\infty$. -/
def IsLeftFarField (σ_inf : ℝ) (σ S : ℝ → ℝ) : Prop :=
  Tendsto σ atBot (𝓝 σ_inf) ∧
    Tendsto S atBot (𝓝 σ_inf) ∧
    Tendsto (deriv S) atBot (𝓝 0)

/-- Definitional characterization of `IsLeftFarField`. -/
theorem isLeftFarField_iff {σ_inf : ℝ} {σ S : ℝ → ℝ} :
    IsLeftFarField σ_inf σ S ↔
      Tendsto σ atBot (𝓝 σ_inf) ∧
        Tendsto S atBot (𝓝 σ_inf) ∧
        Tendsto (deriv S) atBot (𝓝 0) := Iff.rfl

/-- Right far-field equilibrium condition $\sigma(\xi) \to \sigma_\infty$,
$S(\xi) \to \sigma_\infty$, $\partial_\xi S(\xi) \to 0$ as $\xi \to +\infty$. -/
def IsRightFarField (σ_inf : ℝ) (σ S : ℝ → ℝ) : Prop :=
  Tendsto σ atTop (𝓝 σ_inf) ∧
    Tendsto S atTop (𝓝 σ_inf) ∧
    Tendsto (deriv S) atTop (𝓝 0)

/-- Definitional characterization of `IsRightFarField`. -/
theorem isRightFarField_iff {σ_inf : ℝ} {σ S : ℝ → ℝ} :
    IsRightFarField σ_inf σ S ↔
      Tendsto σ atTop (𝓝 σ_inf) ∧
        Tendsto S atTop (𝓝 σ_inf) ∧
        Tendsto (deriv S) atTop (𝓝 0) := Iff.rfl

/-- One-sided traveling semi-wave: an entropy traveling-wave profile $(\sigma, S)$ with wave
speed $c \in \mathbb{R}$ approaching an equilibrium state $(\sigma_-, \sigma_-)$
($\sigma_- \in [0, 1]$) with $\partial_\xi S \to 0$ at one spatial infinity ($-\infty$ or
$+\infty$), with no condition imposed at the opposite infinity. -/
def IsOneSidedTravelingSemiWave (c σ_eq : ℝ) (J : Set ℝ) (σ S : ℝ → ℝ) : Prop :=
  σ_eq ∈ Icc (0 : ℝ) 1 ∧
    IsEntropyTravelingWave c J σ S ∧
    (IsLeftFarField σ_eq σ S ∨ IsRightFarField σ_eq σ S)

/-- Definitional characterization of `IsOneSidedTravelingSemiWave`. -/
theorem isOneSidedTravelingSemiWave_iff {c σ_eq : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ} :
    IsOneSidedTravelingSemiWave c σ_eq J σ S ↔
      σ_eq ∈ Icc (0 : ℝ) 1 ∧
        IsEntropyTravelingWave c J σ S ∧
        (IsLeftFarField σ_eq σ S ∨ IsRightFarField σ_eq σ S) := Iff.rfl

/-- At every point $\xi \in \mathbb{R}$ of an entropy traveling wave, one-sided limits
$\sigma(\xi^\pm) \in [0, 1]$ exist and satisfy `HasRHJump`, `HasKruzkovEntropyJump`, and
`HasConvexEntropyJump`. -/
theorem IsEntropyTravelingWave.exists_limits_and_jumps {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (ξ : ℝ) :
    ∃ σMinus σPlus,
      σMinus ∈ Icc (0 : ℝ) 1 ∧
      σPlus ∈ Icc (0 : ℝ) 1 ∧
      HasOneSidedLimits σ ξ σMinus σPlus ∧
      (σ ξ = σMinus ∨ σ ξ = σPlus) ∧
      HasRHJump c σMinus σPlus (S ξ) (S ξ) (deriv S ξ) (deriv S ξ) ∧
      HasKruzkovEntropyJump c σMinus σPlus (deriv S ξ) ∧
      HasConvexEntropyJump c σMinus σPlus (deriv S ξ) := by
  by_cases hξ : ξ ∈ J
  · obtain ⟨σMinus, σPlus, hM, hP, hlim, hval, hRH, hEnt⟩ := htw.2.2.2 ξ hξ
    have hadm := (hasRHJump_and_kruzkov_iff_admissible hM hP).mp ⟨hRH, hEnt⟩
    exact ⟨σMinus, σPlus, hM, hP, hlim, hval, hRH, hEnt, hasConvexEntropyJump_of_admissible hadm⟩
  · have hdiff := (htw.2.2.1 ξ hξ).1
    have hM := htw.1 ξ
    refine ⟨σ ξ, σ ξ, hM, hM, hasOneSidedLimits_of_continuousAt hdiff.continuousAt, Or.inl rfl,
      ⟨by ring, by ring, by ring⟩, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Off the jump lines $x - ct \in J$, the lifted space-time traveling wave
$(\sigma(t, x), S(t, x)) = (\sigma_c(x - ct), S_c(x - ct))$ satisfies the classical hyperbolic
Keller–Segel PDE `IsClassicalHKS`. -/
theorem IsEntropyTravelingWave.isClassicalHKS_spaceTime {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) {t x : ℝ} (hnot : x - c * t ∉ J) :
    IsClassicalHKS (travelingWaveDensity c σ) (travelingWavePotential c S) t x := by
  let ξ := x - c * t
  obtain ⟨hσ_diff, hflux, hSxx⟩ := htw.2.2.1 ξ hnot
  have hS1 : Differentiable ℝ S := (htw.2.1 : ContDiff ℝ 1 S).differentiable one_ne_zero
  have hS_deriv_eq : deriv (travelingWavePotential c S t) = fun y ↦ deriv S (y - c * t) := by
    ext y
    have hshift : HasDerivAt (fun z : ℝ ↦ z - c * t) 1 y :=
      (hasDerivAt_id y).sub_const (c * t)
    have hcomp : HasDerivAt (fun z : ℝ ↦ S (z - c * t)) (deriv S (y - c * t) * 1) y :=
      (hS1 (y - c * t)).hasDerivAt.comp y hshift
    rw [mul_one] at hcomp
    exact hcomp.deriv
  have hσt : HasDerivAt (fun τ ↦ σ (x - c * τ)) (deriv σ ξ * (-c)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (-c) t := by
      have h0 : HasDerivAt (fun τ : ℝ ↦ x - c * τ) (0 - c * 1) t :=
        (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
      exact h0.congr_deriv (by ring)
    exact hσ_diff.hasDerivAt.comp t hlin
  have hshift_x : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x :=
    (hasDerivAt_id x).sub_const (c * t)
  have hσx : HasDerivAt (fun y ↦ σ (y - c * t)) (deriv σ ξ) x := by
    have h0 : HasDerivAt (fun y ↦ σ (y - c * t)) (deriv σ ξ * 1) x :=
      hσ_diff.hasDerivAt.comp x hshift_x
    exact h0.congr_deriv (mul_one _)
  have hF_shift : HasDerivAt (fun y ↦ -c * σ (y - c * t) +
      logisticFlux (σ (y - c * t)) * deriv S (y - c * t)) 0 x := by
    have h0 := hflux.comp x hshift_x
    exact h0.congr_deriv (zero_mul _)
  have hadd_flux : HasDerivAt (fun y ↦ logisticFlux (σ (y - c * t)) * deriv S (y - c * t))
      (c * deriv σ ξ) x := by
    have hlin_σ : HasDerivAt (fun y ↦ c * σ (y - c * t)) (c * deriv σ ξ) x :=
      hσx.const_mul c
    have hsum : HasDerivAt
        (fun y ↦ (-c * σ (y - c * t) + logisticFlux (σ (y - c * t)) * deriv S (y - c * t)) +
          c * σ (y - c * t)) (0 + c * deriv σ ξ) x := hF_shift.add hlin_σ
    have hfun : (fun y ↦ (-c * σ (y - c * t) +
        logisticFlux (σ (y - c * t)) * deriv S (y - c * t)) + c * σ (y - c * t)) =
        fun y ↦ logisticFlux (σ (y - c * t)) * deriv S (y - c * t) := by
      ext y; ring
    rw [hfun, zero_add] at hsum
    exact hsum
  have hSx_x : HasDerivAt (travelingWavePotential c S t) (deriv S ξ) x := by
    have h0 : HasDerivAt (fun y ↦ S (y - c * t)) (deriv S ξ * 1) x :=
      (hS1 ξ).hasDerivAt.comp x hshift_x
    exact h0.congr_deriv (mul_one _)
  have hSxx_x : HasDerivAt (deriv (travelingWavePotential c S t)) (S ξ - σ ξ) x := by
    rw [hS_deriv_eq]
    have h0 := hSxx.comp x hshift_x
    exact h0.congr_deriv (mul_one _)
  refine ⟨htw.1 ξ, hσt.differentiableAt, ?_, ?_, hSx_x.differentiableAt, hSxx_x.differentiableAt,
    ?_⟩
  · simpa [travelingWaveDensity, hS_deriv_eq] using hadd_flux.differentiableAt
  · simp only [travelingWaveDensity, hS_deriv_eq]
    rw [hσt.deriv, hadd_flux.deriv]
    ring
  · rw [hSxx_x.deriv]
    simp only [travelingWavePotential, travelingWaveDensity]
    ring

/-- Auxiliary lemma: a continuous function on `[a, b]` with zero derivative on `(a, b)` satisfies
`F a = F b`. -/
private lemma eq_of_hasDerivAt_zero_Ioo {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF_cont : Continuous F) (hdiff : ∀ x ∈ Ioo a b, HasDerivAt F 0 x) : F a = F b := by
  have hmono1 : MonotoneOn F (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hF_cont.continuousOn
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        exact (hdiff z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        rw [(hdiff z hz).deriv])
  have hmono2 : AntitoneOn F (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hF_cont.continuousOn
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        exact (hdiff z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [interior_Icc] at hz
        rw [(hdiff z hz).deriv])
  exact (le_antisymm (hmono2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
    (hmono1 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)).symm

/-- Auxiliary lemma: if a function $F : \mathbb{R} \to \mathbb{R}$ has zero derivative on every
point outside a finite set $J$, and at every $\xi \in J$ both one-sided limits of $F$ exist and
equal $F(\xi)$, then $F$ is globally constant on $\mathbb{R}$. -/
private lemma const_of_hasDerivAt_zero_off_finite {F : ℝ → ℝ} {J : Set ℝ} (hJ : J.Finite)
    (hderiv : ∀ ξ ∉ J, HasDerivAt F 0 ξ)
    (hcont : ∀ ξ ∈ J, ContinuousAt F ξ) :
    ∀ x y : ℝ, F x = F y := by
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro ξ
    by_cases hξ : ξ ∈ J
    · exact hcont ξ hξ
    · exact (hderiv ξ hξ).continuousAt
  suffices hle : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset.card ≤ n → F a = F b by
    intro x y
    rcases le_total x y with hxy | hyx
    · exact hle _ x y hxy le_rfl
    · exact (hle _ y x hyx le_rfl).symm
  intro n
  induction n with
  | zero =>
    intro a b hab hcard
    have hempty : J ∩ Ioo a b = ∅ := by
      rw [← Set.Finite.toFinset_eq_empty (h := hJ.subset inter_subset_left),
        ← Finset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero hcard
    exact eq_of_hasDerivAt_zero_Ioo hab hF_cont fun x hx ↦
      hderiv x fun hxJ ↦ by
        have : x ∈ (∅ : Set ℝ) := hempty ▸ ⟨hxJ, hx⟩
        exact this
  | succ k ih =>
    intro a b hab hcard
    by_cases hempty : (J ∩ Ioo a b).Nonempty
    · obtain ⟨m, hmJ, hmIoo⟩ := hempty
      have hsub1 : (hJ.subset (inter_subset_left (s := J) (t := Ioo a m))).toFinset ⊂
          (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, by simp [hmJ, hmIoo], by simp⟩
        · intro z hz
          simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_Ioo] at hz ⊢
          exact ⟨hz.1, hz.2.1, hz.2.2.trans hmIoo.2⟩
      have hsub2 : (hJ.subset (inter_subset_left (s := J) (t := Ioo m b))).toFinset ⊂
          (hJ.subset (inter_subset_left (s := J) (t := Ioo a b))).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨m, by simp [hmJ, hmIoo], by simp⟩
        · intro z hz
          simp only [Set.Finite.mem_toFinset, mem_inter_iff, mem_Ioo] at hz ⊢
          exact ⟨hz.1, hmIoo.1.trans hz.2.1, hz.2.2⟩
      have h1 := ih a m hmIoo.1.le (Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub1).trans_le hcard))
      have h2 := ih m b hmIoo.2.le (Nat.lt_succ_iff.mp ((Finset.card_lt_card hsub2).trans_le hcard))
      exact h1.trans h2
    · rw [not_nonempty_iff_eq_empty] at hempty
      exact eq_of_hasDerivAt_zero_Ioo hab hF_cont fun x hx ↦
        hderiv x fun hxJ ↦ by
          have : x ∈ (∅ : Set ℝ) := hempty ▸ ⟨hxJ, hx⟩
          exact this

/-- Global flux conservation across a finite jump set: for any entropy traveling wave $(\sigma, S)$
with speed $c$, finite jump set $J$, and left far-field state $\sigma_\infty$, the first integral
$-c\sigma(\xi) + \sigma(\xi)(1 - \sigma(\xi))\partial_\xi S(\xi) = -c\sigma_\infty$
holds for every $\xi \in \mathbb{R}$. -/
theorem IsEntropyTravelingWave.flux_eq_const {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) (ξ : ℝ) :
    -c * σ ξ + logisticFlux (σ ξ) * deriv S ξ = -c * σ_inf := by
  let F : ℝ → ℝ := fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y
  have hS'_cont : Continuous (deriv S) := (htw.2.1 : ContDiff ℝ 1 S).continuous_deriv le_rfl
  have hF_cont_J : ∀ z ∈ J, ContinuousAt F z := by
    intro z hz
    obtain ⟨σMinus, σPlus, _, _, ⟨hlimM, hlimP⟩, hval, ⟨_, _, hRH⟩, _⟩ := htw.2.2.2 z hz
    have hEq : -c * σPlus + logisticFlux σPlus * deriv S z =
        -c * σMinus + logisticFlux σMinus * deriv S z := by linear_combination -hRH
    have hFz : F z = -c * σMinus + logisticFlux σMinus * deriv S z := by
      rcases hval with h1 | h2
      · simp [F, h1]
      · simp only [F, h2, hEq]
    have hflux_cont : Continuous logisticFlux := differentiable_logisticFlux.continuous
    have hlimFM : Tendsto F (𝓝[<] z) (𝓝 (F z)) := by
      rw [hFz]
      exact (tendsto_const_nhds.mul hlimM).add
        ((hflux_cont.continuousAt.tendsto.comp hlimM).mul
          (hS'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have hlimFP : Tendsto F (𝓝[>] z) (𝓝 (F z)) := by
      rw [hFz, ← hEq]
      exact (tendsto_const_nhds.mul hlimP).add
        ((hflux_cont.continuousAt.tendsto.comp hlimP).mul
          (hS'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    exact continuousAt_iff_continuous_left'_right'.mpr ⟨hlimFM, hlimFP⟩
  have hF_const : ∀ x y : ℝ, F x = F y :=
    const_of_hasDerivAt_zero_off_finite hJ (fun z hz ↦ (htw.2.2.1 z hz).2.1) hF_cont_J
  have hF_lim : Tendsto F atBot (𝓝 (-c * σ_inf)) := by
    have hflux_cont : Continuous logisticFlux := differentiable_logisticFlux.continuous
    have h1 := (tendsto_const_nhds (x := -c).mul hff.1).add
      ((hflux_cont.continuousAt.tendsto.comp hff.1).mul hff.2.2)
    simpa [F] using h1
  have hF_const_lim : Tendsto F atBot (𝓝 (F ξ)) := by
    have : F = fun _ ↦ F ξ := funext fun y ↦ hF_const y ξ
    rw [this]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hF_const_lim hF_lim

/-- Same flux relation holds for both one-sided limits $\sigma(\xi_0^\pm)$ at any point $\xi_0$. -/
theorem IsEntropyTravelingWave.flux_eq_const_limits {c σ_inf : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) (hJ : J.Finite)
    (hff : IsLeftFarField σ_inf σ S) {ξ₀ σMinus σPlus : ℝ}
    (hlim : HasOneSidedLimits σ ξ₀ σMinus σPlus) :
    -c * σMinus + logisticFlux σMinus * deriv S ξ₀ = -c * σ_inf ∧
      -c * σPlus + logisticFlux σPlus * deriv S ξ₀ = -c * σ_inf := by
  have hS'_cont : Continuous (deriv S) := (htw.2.1 : ContDiff ℝ 1 S).continuous_deriv le_rfl
  have hflux_cont : Continuous logisticFlux := differentiable_logisticFlux.continuous
  have hconst : (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) = fun _ ↦ -c * σ_inf :=
    funext fun y ↦ htw.flux_eq_const hJ hff y
  constructor
  · have h1 : Tendsto (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) (𝓝[<] ξ₀)
        (𝓝 (-c * σMinus + logisticFlux σMinus * deriv S ξ₀)) :=
      (tendsto_const_nhds.mul hlim.1).add
        ((hflux_cont.continuousAt.tendsto.comp hlim.1).mul
          (hS'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have h2 : Tendsto (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) (𝓝[<] ξ₀)
        (𝓝 (-c * σ_inf)) := by rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) (𝓝[>] ξ₀)
        (𝓝 (-c * σPlus + logisticFlux σPlus * deriv S ξ₀)) :=
      (tendsto_const_nhds.mul hlim.2).add
        ((hflux_cont.continuousAt.tendsto.comp hlim.2).mul
          (hS'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    have h2 : Tendsto (fun y ↦ -c * σ y + logisticFlux (σ y) * deriv S y) (𝓝[>] ξ₀)
        (𝓝 (-c * σ_inf)) := by rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2

/-! ### Symmetries: saturation complement (Section 5.1) and spatial reflection (Section 1.1) -/

/-- Complement transformation $(\eta, Q) = (1 - \sigma, 1 - S)$ mapping the saturated far-field
regime $\sigma_\infty = 1$ to the vacuum far-field regime $\sigma_\infty = 0$. -/
def complementProfile (σ S : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun ξ ↦ 1 - σ ξ, fun ξ ↦ 1 - S ξ)

/-- Evaluation of the first component of `complementProfile`. -/
@[simp]
theorem complementProfile_fst (σ S : ℝ → ℝ) (ξ : ℝ) :
    (complementProfile σ S).1 ξ = 1 - σ ξ := rfl

/-- Evaluation of the second component of `complementProfile`. -/
@[simp]
theorem complementProfile_snd (σ S : ℝ → ℝ) (ξ : ℝ) :
    (complementProfile σ S).2 ξ = 1 - S ξ := rfl

/-- Saturation symmetry: if $(\sigma, S)$ is an entropy traveling wave of speed $c$ with jump set
$J$, then $(1 - \sigma, 1 - S)$ is also an entropy traveling wave of the same speed $c$ and jump
set $J$, transforming left far field $\sigma_\infty$ into $1 - \sigma_\infty$. -/
theorem IsEntropyTravelingWave.complement {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) :
    IsEntropyTravelingWave c J (complementProfile σ S).1 (complementProfile σ S).2 := by
  have hS_diff : Differentiable ℝ S := (htw.2.1 : ContDiff ℝ 1 S).differentiable one_ne_zero
  have hderivQ : deriv (complementProfile σ S).2 = fun ξ ↦ -deriv S ξ := by
    ext ξ
    have h0 : HasDerivAt (fun x ↦ 1 - S x) (0 - deriv S ξ) ξ :=
      (hasDerivAt_const ξ (1 : ℝ)).sub (hS_diff ξ).hasDerivAt
    have h0' : deriv (fun x ↦ 1 - S x) ξ = -deriv S ξ := by
      rw [h0.deriv]; ring
    exact h0'
  refine ⟨fun ξ ↦ ⟨by dsimp [complementProfile]; linarith [(htw.1 ξ).2],
      by dsimp [complementProfile]; linarith [(htw.1 ξ).1]⟩,
    contDiff_const.sub htw.2.1, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨hσ_diff, hflux, hSxx⟩ := htw.2.2.1 ξ hξ
    refine ⟨(differentiableAt_const (1 : ℝ)).sub hσ_diff, ?_, ?_⟩
    · have hEq : (fun y ↦ -c * (complementProfile σ S).1 y +
            logisticFlux ((complementProfile σ S).1 y) * deriv (complementProfile σ S).2 y) =
          fun y ↦ -c - (-c * σ y + logisticFlux (σ y) * deriv S y) := by
        ext y
        rw [hderivQ]
        dsimp [complementProfile, logisticFlux]
        ring
      rw [hEq]
      have h0 := (hasDerivAt_const ξ (-c)).sub hflux
      exact h0.congr_deriv (by ring)
    · rw [hderivQ]
      have h0 := hSxx.neg
      exact h0.congr_deriv (by dsimp [complementProfile]; ring)
  · obtain ⟨σMinus, σPlus, hM, hP, ⟨hlimM, hlimP⟩, hval, hRH, hEnt⟩ := htw.2.2.2 ξ hξ
    have hadm := (hasRHJump_and_kruzkov_iff_admissible hM hP).mp ⟨hRH, hEnt⟩
    obtain ⟨_, _, hs, hup, hdown⟩ := hadm
    have hM' : 1 - σMinus ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hM.2], by linarith [hM.1]⟩
    have hP' : 1 - σPlus ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hP.2], by linarith [hP.1]⟩
    have hadm' : HasAdmissibleJump c (1 - σMinus) (1 - σPlus)
        ((complementProfile σ S).2 ξ) ((complementProfile σ S).2 ξ)
        (deriv (complementProfile σ S).2 ξ) (deriv (complementProfile σ S).2 ξ) := by
      rw [hderivQ]
      refine ⟨by ring, by ring, fun hne ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · have hne' : σPlus ≠ σMinus := fun h ↦ hne (by rw [h])
        rw [hs hne']; ring
      · have : σPlus < σMinus := by linarith
        linarith [hdown this]
      · have : σMinus < σPlus := by linarith
        linarith [hup this]
    obtain ⟨hRH', hEnt'⟩ := (hasRHJump_and_kruzkov_iff_admissible hM' hP').mpr hadm'
    refine ⟨1 - σMinus, 1 - σPlus, hM', hP',
      ⟨tendsto_const_nhds.sub hlimM, tendsto_const_nhds.sub hlimP⟩, ?_, hRH', hEnt'⟩
    rcases hval with h1 | h2
    · left; simp [h1]
    · right; simp [h2]

/-- Complement transformation maps left far-field state $\sigma_\infty$ to $1 - \sigma_\infty$. -/
theorem IsLeftFarField.complement {σ_inf : ℝ} {σ S : ℝ → ℝ} (hS : ContDiff ℝ 1 S)
    (hff : IsLeftFarField σ_inf σ S) :
    IsLeftFarField (1 - σ_inf) (complementProfile σ S).1 (complementProfile σ S).2 := by
  have hS_diff : Differentiable ℝ S := hS.differentiable one_ne_zero
  have hderivQ : deriv (complementProfile σ S).2 = fun ξ ↦ -deriv S ξ := by
    ext ξ
    have h0 : HasDerivAt (fun x ↦ 1 - S x) (0 - deriv S ξ) ξ :=
      (hasDerivAt_const ξ (1 : ℝ)).sub (hS_diff ξ).hasDerivAt
    have h0' : deriv (fun x ↦ 1 - S x) ξ = -deriv S ξ := by
      rw [h0.deriv]; ring
    exact h0'
  refine ⟨tendsto_const_nhds.sub hff.1, tendsto_const_nhds.sub hff.2.1, ?_⟩
  rw [hderivQ]
  simpa using hff.2.2.neg

/-- Spatial reflection transformation $(\tilde{\sigma}(\xi), \tilde{S}(\xi)) =
(\sigma(-\xi), S(-\xi))$ negating the wave speed $c \mapsto -c$ and exchanging $-\infty$ with
$+\infty$. -/
def reflectProfile (σ S : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun ξ ↦ σ (-ξ), fun ξ ↦ S (-ξ))

/-- Evaluation of the first component of `reflectProfile`. -/
@[simp]
theorem reflectProfile_fst (σ S : ℝ → ℝ) (ξ : ℝ) :
    (reflectProfile σ S).1 ξ = σ (-ξ) := rfl

/-- Evaluation of the second component of `reflectProfile`. -/
@[simp]
theorem reflectProfile_snd (σ S : ℝ → ℝ) (ξ : ℝ) :
    (reflectProfile σ S).2 ξ = S (-ξ) := rfl

/-- Spatial reflection symmetry: reflecting $\xi \mapsto -\xi$ transforms an entropy traveling wave
of speed $c$ and jump set $J$ into one of speed $-c$ and jump set $-J$. -/
theorem IsEntropyTravelingWave.reflect {c : ℝ} {J : Set ℝ} {σ S : ℝ → ℝ}
    (htw : IsEntropyTravelingWave c J σ S) :
    IsEntropyTravelingWave (-c) (Neg.neg ⁻¹' J)
      (reflectProfile σ S).1 (reflectProfile σ S).2 := by
  have hS_diff : Differentiable ℝ S := (htw.2.1 : ContDiff ℝ 1 S).differentiable one_ne_zero
  have hderivR : deriv (reflectProfile σ S).2 = fun ξ ↦ -deriv S (-ξ) := by
    ext ξ
    have h0 : HasDerivAt (fun x : ℝ ↦ S (-x)) (deriv S (-ξ) * (-1)) ξ :=
      (hS_diff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_neg ξ)
    exact (h0.congr_deriv (by ring)).deriv
  refine ⟨fun ξ ↦ htw.1 (-ξ), htw.2.1.comp contDiff_neg, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨hσ_diff, hflux, hSxx⟩ := htw.2.2.1 (-ξ) hξ
    refine ⟨hσ_diff.comp ξ (hasDerivAt_neg ξ).differentiableAt, ?_, ?_⟩
    · have hEq : (fun y ↦ -(-c) * (reflectProfile σ S).1 y +
            logisticFlux ((reflectProfile σ S).1 y) * deriv (reflectProfile σ S).2 y) =
          fun y ↦ -((-c) * σ (-y) + logisticFlux (σ (-y)) * deriv S (-y)) := by
        ext y; rw [hderivR]; dsimp [reflectProfile]; ring
      rw [hEq]
      have h0 : HasDerivAt (fun y ↦ -c * σ (-y) + logisticFlux (σ (-y)) * deriv S (-y))
          (0 * (-1)) ξ := hflux.comp ξ (hasDerivAt_neg ξ)
      exact h0.neg.congr_deriv (by ring)
    · rw [hderivR]
      have h0 : HasDerivAt (fun y ↦ deriv S (-y)) ((S (-ξ) - σ (-ξ)) * (-1)) ξ :=
        hSxx.comp ξ (hasDerivAt_neg ξ)
      exact h0.neg.congr_deriv (by dsimp [reflectProfile]; ring)
  · obtain ⟨σMinus, σPlus, hM, hP, ⟨hlimM, hlimP⟩, hval, hRH, hEnt⟩ := htw.2.2.2 (-ξ) hξ
    have hadm := (hasRHJump_and_kruzkov_iff_admissible hM hP).mp ⟨hRH, hEnt⟩
    obtain ⟨_, _, hs, hup, hdown⟩ := hadm
    have hneg_lt : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] ξ) (𝓝[>] (-ξ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto ξ).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact neg_lt_neg hy
    have hneg_gt : Tendsto (fun y : ℝ ↦ -y) (𝓝[>] ξ) (𝓝[<] (-ξ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto ξ).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact neg_lt_neg hy
    have hadm' : HasAdmissibleJump (-c) σPlus σMinus
        ((reflectProfile σ S).2 ξ) ((reflectProfile σ S).2 ξ)
        (deriv (reflectProfile σ S).2 ξ) (deriv (reflectProfile σ S).2 ξ) := by
      rw [hderivR]
      refine ⟨by ring, by ring, fun hne ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
      · rw [hs hne.symm]; ring
      · linarith [hdown hlt]
      · linarith [hup hgt]
    obtain ⟨hRH', hEnt'⟩ := (hasRHJump_and_kruzkov_iff_admissible hP hM).mpr hadm'
    refine ⟨σPlus, σMinus, hP, hM, ⟨hlimP.comp hneg_lt, hlimM.comp hneg_gt⟩, ?_, hRH', hEnt'⟩
    rcases hval with h1 | h2
    · right; exact h1
    · left; exact h2

/-- Spatial reflection maps a left far-field state $\sigma_\infty$ to a right far-field state
$\sigma_\infty$. -/
theorem IsLeftFarField.reflect {σ_inf : ℝ} {σ S : ℝ → ℝ} (hS : ContDiff ℝ 1 S)
    (hff : IsLeftFarField σ_inf σ S) :
    IsRightFarField σ_inf (reflectProfile σ S).1 (reflectProfile σ S).2 := by
  have hS_diff : Differentiable ℝ S := hS.differentiable one_ne_zero
  have hderivR : deriv (reflectProfile σ S).2 = fun ξ ↦ -deriv S (-ξ) := by
    ext ξ
    have h0 : HasDerivAt (fun x : ℝ ↦ S (-x)) (deriv S (-ξ) * (-1)) ξ :=
      (hS_diff (-ξ)).hasDerivAt.comp ξ (hasDerivAt_neg ξ)
    exact (h0.congr_deriv (by ring)).deriv
  refine ⟨hff.1.comp tendsto_neg_atTop_atBot, hff.2.1.comp tendsto_neg_atTop_atBot, ?_⟩
  rw [hderivR]
  simpa using (hff.2.2.comp tendsto_neg_atTop_atBot).neg

end Papers.arxiv_2608_12226
