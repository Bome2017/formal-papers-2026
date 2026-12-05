module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Survival in a Partially Reactive Wedge

Canonical geometric, partial-differential-operator, special-function, matched-asymptotic, and
exact inner-polynomial definitions for Brownian survival in a partially reactive infinite planar
wedge of opening angle `α`.

## Main declarations

- `Papers.arxiv_2609_02665.polarPoint`: Complex-plane polar embedding `(r, φ) ↦ r * exp (φ * I)`.
- `Papers.arxiv_2609_02665.planarWedge`: Open planar sector
  `Ω_α = {(r, φ) : r > 0, -α / 2 < φ < α / 2}` in `ℂ`.
- `Papers.arxiv_2609_02665.wedgeExponent` and
  `Papers.arxiv_2609_02665.persistenceExponent`:
  Angular parameter `ν = π / α` and algebraic persistence exponent `π / (2 α) = ν / 2`.
- `Papers.arxiv_2609_02665.absorbingAmplitude` and
  `Papers.arxiv_2609_02665.absorbingOuterAsymptotic`:
  Leading absorbing-wedge angular amplitude `A_ν = 2^(2 - ν) * Γ(1 + ν / 2) / (π * Γ(1 + ν))` and
  outer survival approximation `A_ν * (r / √(D t))^ν * cos(ν φ)`.
- `Papers.arxiv_2609_02665.polarLaplacian`,
  `Papers.arxiv_2609_02665.robinBoundaryUpper`,
  `Papers.arxiv_2609_02665.robinBoundaryLower`, and
  `Papers.arxiv_2609_02665.IsWedgeRobinDiffusionSolution`:
  Polar Laplacian, dimensional Robin boundary operators `(± 1 / r) ∂_φ S + q S`, and the
  time-dependent wedge diffusion initial-boundary value problem.
- `Papers.arxiv_2609_02665.IsInnerRobinSolution`,
  `Papers.arxiv_2609_02665.matchedInnerTimeFactor`,
  `Papers.arxiv_2609_02665.matchedPrefactor`, and
  `Papers.arxiv_2609_02665.matchedSurvivalAsymptotic`:
  Stationary harmonic inner Robin problem in `Ω_α`, inner time-scale factor `K(t)`, matched
  spatial prefactor `B_α(q x_0)`, and long-time survival asymptotic.
- `Papers.arxiv_2609_02665.InTruncatedSectorPolar` and
  `Papers.arxiv_2609_02665.IsTruncatedSectorRobinSolution`:
  Truncated circular sector `Ω_{α, R}` and auxiliary far-field boundary value problem from
  Section 2.5.
- `Papers.arxiv_2609_02665.wedgeCoeff`,
  `Papers.arxiv_2609_02665.exactInnerPoly`, and
  `Papers.arxiv_2609_02665.exactInnerHarmonicComplex`:
  Closed-form trigonometric product coefficients `c_m` and degree-`n` inner harmonic polynomial
  `u_n(ρ, φ)` for `α = π / n`.

## Source correspondence

- `wedge_v6.tex`, Section 1 (Eqs. (1)–(3)) and Section 2
  (lines 148–425, Eqs. (4)–(15) and Section 2.5 truncated-sector BVP).
- See `Papers/arxiv_2609_02665/README.md` (`## Formalization Notes`) for the factorial denominator
  repair in Section 3, Eq. (27) (, `wedge_v6.tex:630`).
-/

public section

namespace Papers.arxiv_2609_02665

open Complex Real Finset Filter
open scoped Topology

/-- Embedding of polar coordinates `(r, φ)` into the complex plane `ℂ`. -/
noncomputable def polarPoint (r φ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

lemma polarPoint_def (r φ : ℝ) :
    polarPoint r φ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  unfold polarPoint
  rfl

@[simp]
lemma polarPoint_zero_radius (φ : ℝ) : polarPoint 0 φ = 0 := by
  simp [polarPoint_def]

@[scoped simp]
lemma polarPoint_re (r φ : ℝ) : (polarPoint r φ).re = r * Real.cos φ := by
  simp [polarPoint_def, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

@[scoped simp]
lemma polarPoint_im (r φ : ℝ) : (polarPoint r φ).im = r * Real.sin φ := by
  simp [polarPoint_def, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Polar coordinate membership predicate `r > 0` and `-α / 2 < φ < α / 2` for `Ω_α`. -/
@[expose] def InWedgePolar (α r φ : ℝ) : Prop :=
  0 < r ∧ -α / 2 < φ ∧ φ < α / 2

lemma inWedgePolar_iff (α r φ : ℝ) :
    InWedgePolar α r φ ↔ 0 < r ∧ -α / 2 < φ ∧ φ < α / 2 := Iff.rfl

/-- Infinite open planar wedge `Ω_α = {(r, φ) : r > 0, -α / 2 < φ < α / 2}` in `ℂ`. -/
@[expose] def planarWedge (α : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r φ : ℝ, InWedgePolar α r φ ∧ z = polarPoint r φ}

lemma polarPoint_mem_planarWedge {α r φ : ℝ} (h : InWedgePolar α r φ) :
    polarPoint r φ ∈ planarWedge α :=
  ⟨r, φ, h, rfl⟩

/-- Angular parameter `ν = π / α` associated with a wedge of opening angle `α` (Eq. (5)). -/
@[expose] noncomputable def wedgeExponent (α : ℝ) : ℝ :=
  Real.pi / α

lemma wedgeExponent_def (α : ℝ) : wedgeExponent α = Real.pi / α := by
  unfold wedgeExponent
  rfl

@[simp]
lemma wedgeExponent_pi_div_nat {n : ℕ} (hn : n ≠ 0) :
    wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [wedgeExponent_def]
  field_simp [Real.pi_ne_zero, hn0]

/-- Algebraic long-time persistence exponent `π / (2 α) = ν / 2` governing survival decay
`S(t | x_0) ∝ t^{-π / (2 α)}` (Eq. (1) and Section 2.2, line 252). -/
noncomputable def persistenceExponent (α : ℝ) : ℝ :=
  Real.pi / (2 * α)

lemma persistenceExponent_def (α : ℝ) : persistenceExponent α = Real.pi / (2 * α) := by
  unfold persistenceExponent
  rfl

@[simp]
lemma persistenceExponent_eq_half_wedgeExponent (α : ℝ) :
    persistenceExponent α = wedgeExponent α / 2 := by
  rw [persistenceExponent_def, wedgeExponent_def]
  ring

lemma persistenceExponent_pi_div_nat {n : ℕ} (hn : n ≠ 0) :
    persistenceExponent (Real.pi / (n : ℝ)) = (n : ℝ) / 2 := by
  rw [persistenceExponent_eq_half_wedgeExponent, wedgeExponent_pi_div_nat hn]

/-- Leading outer absorbing-wedge angular amplitude
`A_ν = 2^(2 - ν) * Γ(1 + ν / 2) / (π * Γ(1 + ν))` (Eq. (5)). -/
noncomputable def absorbingAmplitude (ν : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 - ν) * Real.Gamma (1 + ν / 2) / (Real.pi * Real.Gamma (1 + ν))

lemma absorbingAmplitude_def (ν : ℝ) :
    absorbingAmplitude ν =
      (2 : ℝ) ^ (2 - ν) * Real.Gamma (1 + ν / 2) / (Real.pi * Real.Gamma (1 + ν)) := by
  unfold absorbingAmplitude
  rfl

/-- Leading long-time outer absorbing-wedge survival approximation
`S_∞(t | x_0) ≈ A_ν * (r / sqrt(D * t))^ν * cos(ν * φ)` (Eq. (4)). -/
noncomputable def absorbingOuterAsymptotic (α D t r φ : ℝ) : ℝ :=
  let ν := wedgeExponent α
  absorbingAmplitude ν * (r / Real.sqrt (D * t)) ^ ν * Real.cos (ν * φ)

lemma absorbingOuterAsymptotic_def (α D t r φ : ℝ) :
    absorbingOuterAsymptotic α D t r φ =
      absorbingAmplitude (wedgeExponent α) *
        (r / Real.sqrt (D * t)) ^ wedgeExponent α *
        Real.cos (wedgeExponent α * φ) := by
  unfold absorbingOuterAsymptotic
  rfl

/-- Two-dimensional Laplacian in polar coordinates `(ρ, φ)`:
`∂_ρ^2 u + (1 / ρ) ∂_ρ u + (1 / ρ^2) ∂_φ^2 u` (Section 2, `wedge_v6.tex:160`). -/
noncomputable def polarLaplacian (u : ℝ → ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  deriv (fun r ↦ deriv (fun s ↦ u s φ) r) ρ +
    (1 / ρ) * deriv (fun r ↦ u r φ) ρ +
    (1 / ρ ^ 2) * deriv (fun ψ ↦ deriv (fun θ ↦ u ρ θ) ψ) φ

lemma polarLaplacian_def (u : ℝ → ℝ → ℝ) (ρ φ : ℝ) :
    polarLaplacian u ρ φ =
      deriv (fun r ↦ deriv (fun s ↦ u s φ) r) ρ +
        (1 / ρ) * deriv (fun r ↦ u r φ) ρ +
        (1 / ρ ^ 2) * deriv (fun ψ ↦ deriv (fun θ ↦ u ρ θ) ψ) φ := by
  unfold polarLaplacian
  rfl

/-- Dimensional Robin boundary residual `(1 / r) ∂_φ S(r, α / 2) + q S(r, α / 2)` on the upper
wedge side `φ = α / 2` (Section 2, `wedge_v6.tex:170`). -/
noncomputable def robinBoundaryUpper (S : ℝ → ℝ → ℝ) (α q r : ℝ) : ℝ :=
  (1 / r) * deriv (fun ψ ↦ S r ψ) (α / 2) + q * S r (α / 2)

lemma robinBoundaryUpper_def (S : ℝ → ℝ → ℝ) (α q r : ℝ) :
    robinBoundaryUpper S α q r = (1 / r) * deriv (fun ψ ↦ S r ψ) (α / 2) + q * S r (α / 2) := by
  unfold robinBoundaryUpper
  rfl

/-- Dimensional Robin boundary residual `-(1 / r) ∂_φ S(r, -α / 2) + q S(r, -α / 2)` on the lower
wedge side `φ = -α / 2` (Section 2, `wedge_v6.tex:170`). -/
noncomputable def robinBoundaryLower (S : ℝ → ℝ → ℝ) (α q r : ℝ) : ℝ :=
  -(1 / r) * deriv (fun ψ ↦ S r ψ) (-α / 2) + q * S r (-α / 2)

lemma robinBoundaryLower_def (S : ℝ → ℝ → ℝ) (α q r : ℝ) :
    robinBoundaryLower S α q r =
      -(1 / r) * deriv (fun ψ ↦ S r ψ) (-α / 2) + q * S r (-α / 2) := by
  unfold robinBoundaryLower
  rfl

/-- Time-dependent classical diffusion initial-boundary value problem for the survival probability
`S_q(t | r, φ)` in the partially reactive wedge `Ω_α` (Section 2, lines 156–174):
for every `t > 0`, `S_q(t | ·, ·)` is `C²` in polar coordinates on `Ω_α` and continuous on the
closed wedge `{(r, φ) : 0 ≤ r, -α / 2 ≤ φ ≤ α / 2}` with single-valued apex
`S_q(t | 0, φ) = S_q(t | 0, 0)`, `t ↦ S_q(t | r, φ)` is differentiable for `t > 0` in `Ω_α` and
satisfies the diffusion equation `∂_t S_q = D Δ S_q`, `φ ↦ S_q(t | r, φ)` is differentiable at
`φ = ±α / 2` with Robin boundary conditions `∂_n S_q + q S_q = 0` for `t > 0, r > 0`, and
`S_q(t | r, φ) → 1` as `t → 0⁺` inside `Ω_α`. -/
@[expose] def IsWedgeRobinDiffusionSolution (α D q : ℝ) (S : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t →
    ContDiffOn ℝ 2 (Function.uncurry (S t)) {p : ℝ × ℝ | InWedgePolar α p.1 p.2} ∧
      ContinuousOn (Function.uncurry (S t))
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} ∧
      ∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 → S t 0 φ = S t 0 0) ∧
    (∀ t r φ : ℝ, 0 < t → InWedgePolar α r φ →
      DifferentiableAt ℝ (fun s ↦ S s r φ) t ∧
        deriv (fun s ↦ S s r φ) t = D * polarLaplacian (S t) r φ) ∧
    (∀ t r : ℝ, 0 < t → 0 < r →
      DifferentiableAt ℝ (fun ψ ↦ S t r ψ) (α / 2) ∧
        DifferentiableAt ℝ (fun ψ ↦ S t r ψ) (-α / 2) ∧
        robinBoundaryUpper (S t) α q r = 0 ∧ robinBoundaryLower (S t) α q r = 0) ∧
    ∀ r φ : ℝ, InWedgePolar α r φ →
      Filter.Tendsto (fun t ↦ S t r φ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)

/-- Parameter-free inner Robin boundary residual `(1 / ρ) ∂_φ u(ρ, α / 2) + u(ρ, α / 2)`
on the upper wedge boundary `φ = α / 2` (Eq. (8)). -/
noncomputable def innerRobinUpper (u : ℝ → ℝ → ℝ) (α ρ : ℝ) : ℝ :=
  (1 / ρ) * deriv (fun ψ ↦ u ρ ψ) (α / 2) + u ρ (α / 2)

lemma innerRobinUpper_def (u : ℝ → ℝ → ℝ) (α ρ : ℝ) :
    innerRobinUpper u α ρ = (1 / ρ) * deriv (fun ψ ↦ u ρ ψ) (α / 2) + u ρ (α / 2) := by
  unfold innerRobinUpper
  rfl

/-- Parameter-free inner Robin boundary residual `-(1 / ρ) ∂_φ u(ρ, -α / 2) + u(ρ, -α / 2)`
on the lower wedge boundary `φ = -α / 2` (Eq. (8)). -/
noncomputable def innerRobinLower (u : ℝ → ℝ → ℝ) (α ρ : ℝ) : ℝ :=
  -(1 / ρ) * deriv (fun ψ ↦ u ρ ψ) (-α / 2) + u ρ (-α / 2)

lemma innerRobinLower_def (u : ℝ → ℝ → ℝ) (α ρ : ℝ) :
    innerRobinLower u α ρ = -(1 / ρ) * deriv (fun ψ ↦ u ρ ψ) (-α / 2) + u ρ (-α / 2) := by
  unfold innerRobinLower
  rfl

/-- Classical stationary inner harmonic Robin boundary value problem on `Ω_α` (Section 2.2,
Eqs. (7)–(8), lines 220–231): `u` is `C²` in polar coordinates on `Ω_α`, continuous on the closed
wedge `{(ρ, φ) : 0 ≤ ρ, -α / 2 ≤ φ ≤ α / 2}` (coupling the interior continuously to both the
boundary rays and the apex `ρ = 0`), satisfies `Δ u = 0` in `Ω_α`, is differentiable in `φ` at
`φ = ±α / 2` with parameter-free Robin boundary conditions `(± 1 / ρ) ∂_φ u + u = 0` for `ρ > 0`,
is symmetric across the bisector `u(ρ, -φ) = u(ρ, φ)`, and satisfies the apex normalization
`u(0, φ) = 1` for all `-α / 2 ≤ φ ≤ α / 2` (in particular `u(0, 0) = 1`). -/
@[expose] def IsInnerRobinSolution (α : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) {p : ℝ × ℝ | InWedgePolar α p.1 p.2} ∧
    ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} ∧
    (∀ ρ φ : ℝ, InWedgePolar α ρ φ → polarLaplacian u ρ φ = 0) ∧
    (∀ ρ : ℝ, 0 < ρ →
      DifferentiableAt ℝ (fun ψ ↦ u ρ ψ) (α / 2) ∧
        DifferentiableAt ℝ (fun ψ ↦ u ρ ψ) (-α / 2) ∧
        innerRobinUpper u α ρ = 0 ∧ innerRobinLower u α ρ = 0) ∧
    (∀ ρ φ : ℝ, 0 ≤ ρ → u ρ (-φ) = u ρ φ) ∧
    (∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 → u 0 φ = 1) ∧
    u 0 0 = 1

/-- Quasistationary inner time-scale factor `K(t) = (A_ν / b_ν) * (q √(D t))^{-ν}` determined by
matching the inner Robin ansatz `K(t) u_ν(q r, φ)` to the outer Dirichlet mode (Eq. (6) and
Section 2.2, `wedge_v6.tex:243`). -/
noncomputable def matchedInnerTimeFactor (α b_ν q D t : ℝ) : ℝ :=
  (absorbingAmplitude (wedgeExponent α) / b_ν) * (q * Real.sqrt (D * t)) ^ (-wedgeExponent α)

lemma matchedInnerTimeFactor_def (α b_ν q D t : ℝ) :
    matchedInnerTimeFactor α b_ν q D t =
      (absorbingAmplitude (wedgeExponent α) / b_ν) *
        (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) := by
  unfold matchedInnerTimeFactor
  rfl

/-- Matched-asymptotic spatial prefactor `B_α(q x_0) = (A_ν / b_ν) * u_ν(q * r, φ)` (Eq. (10)). -/
noncomputable def matchedPrefactor (α b_ν : ℝ) (u_ν : ℝ → ℝ → ℝ) (q r φ : ℝ) : ℝ :=
  (absorbingAmplitude (wedgeExponent α) / b_ν) * u_ν (q * r) φ

lemma matchedPrefactor_def (α b_ν : ℝ) (u_ν : ℝ → ℝ → ℝ) (q r φ : ℝ) :
    matchedPrefactor α b_ν u_ν q r φ =
      (absorbingAmplitude (wedgeExponent α) / b_ν) * u_ν (q * r) φ := by
  unfold matchedPrefactor
  rfl

/-- Matched-asymptotic long-time survival probability approximation
`B_α(q x_0) * (q * sqrt(D * t))^(-π / α)` (Eq. (3)). -/
noncomputable def matchedSurvivalAsymptotic (α b_ν : ℝ) (u_ν : ℝ → ℝ → ℝ) (q D t r φ : ℝ) : ℝ :=
  matchedPrefactor α b_ν u_ν q r φ * (q * Real.sqrt (D * t)) ^ (-wedgeExponent α)

lemma matchedSurvivalAsymptotic_def (α b_ν : ℝ) (u_ν : ℝ → ℝ → ℝ) (q D t r φ : ℝ) :
    matchedSurvivalAsymptotic α b_ν u_ν q D t r φ =
      matchedPrefactor α b_ν u_ν q r φ * (q * Real.sqrt (D * t)) ^ (-wedgeExponent α) := by
  unfold matchedSurvivalAsymptotic
  rfl

/-- Polar coordinate membership predicate `0 < ρ < R` and `-α / 2 < φ < α / 2` for the truncated
circular sector `Ω_{α, R}` of radius `R` (Section 2.5, lines 402–404). -/
@[expose] def InTruncatedSectorPolar (α R ρ φ : ℝ) : Prop :=
  0 < ρ ∧ ρ < R ∧ -α / 2 < φ ∧ φ < α / 2

lemma inTruncatedSectorPolar_iff (α R ρ φ : ℝ) :
    InTruncatedSectorPolar α R ρ φ ↔ 0 < ρ ∧ ρ < R ∧ -α / 2 < φ ∧ φ < α / 2 := Iff.rfl

/-- Auxiliary classical truncated-sector harmonic Robin boundary value problem in `Ω_{α, R}` with
far-field Dirichlet arc condition `v(R, φ) = R^ν cos(ν φ)` used in Section 2.5 (lines 401–421):
`v` is `C²` in polar coordinates on `Ω_{α, R}`, continuous on the closed sector
`{(ρ, φ) : 0 ≤ ρ ≤ R, -α / 2 ≤ φ ≤ α / 2}` with single-valued apex `v(0, φ) = v(0, 0)`,
satisfies `Δ v = 0` in `Ω_{α, R}`, is differentiable in `φ` at `φ = ±α / 2` with parameter-free
Robin conditions for `0 < ρ < R`, is symmetric across the bisector, and satisfies the Dirichlet
condition `v(R, φ) = R^ν cos(ν φ)` on the outer circular arc. -/
@[expose] def IsTruncatedSectorRobinSolution (α R : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2} ∧
    ContinuousOn (Function.uncurry v)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2} ∧
    (∀ ρ φ : ℝ, InTruncatedSectorPolar α R ρ φ → polarLaplacian v ρ φ = 0) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < R →
      DifferentiableAt ℝ (fun ψ ↦ v ρ ψ) (α / 2) ∧
        DifferentiableAt ℝ (fun ψ ↦ v ρ ψ) (-α / 2) ∧
        innerRobinUpper v α ρ = 0 ∧ innerRobinLower v α ρ = 0) ∧
    (∀ ρ φ : ℝ, 0 ≤ ρ → ρ ≤ R → v ρ (-φ) = v ρ φ) ∧
    (∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 → v 0 φ = v 0 0) ∧
    ∀ φ : ℝ, -α / 2 ≤ φ → φ ≤ α / 2 →
      v R φ = R ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)

/-- Closed-form series/polynomial coefficient `c_m` for the wedge of angle `α = π / n`
(Eq. (11), `wedge_v6.tex:291`):
`c_m = (1 / m!) * (∏_{j=0}^{m-1} cos(j π / (2n))) / (∏_{j=1}^m sin(j π / (2n)))` for `m ≤ n`,
and `c_m = 0` for `m > n` (matching the termination `c_{n+1} = c_{n+2} = ⋯ = 0` forced by
`cos(n π / (2n)) = cos(π / 2) = 0` without evaluating degenerate sine zeros at `m ≥ 2 n`). -/
noncomputable def wedgeCoeff (n m : ℕ) : ℝ :=
  if m ≤ n then
    (1 / (m.factorial : ℝ)) *
      ((∏ j ∈ range m, Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ)))) /
        (∏ j ∈ Icc 1 m, Real.sin ((j : ℝ) * Real.pi / (2 * (n : ℝ)))))
  else 0

lemma wedgeCoeff_def (n m : ℕ) :
    wedgeCoeff n m =
      if m ≤ n then
        (1 / (m.factorial : ℝ)) *
          ((∏ j ∈ range m, Real.cos ((j : ℝ) * Real.pi / (2 * (n : ℝ)))) /
            (∏ j ∈ Icc 1 m, Real.sin ((j : ℝ) * Real.pi / (2 * (n : ℝ)))))
      else 0 := by
  unfold wedgeCoeff
  rfl

/-- Exact inner harmonic polynomial `u_n(ρ, φ) = ∑_{m=0}^n c_m ρ^m cos(m φ)` for `α = π / n`
(Eq. (12)). -/
noncomputable def exactInnerPoly (n : ℕ) (ρ φ : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), wedgeCoeff n m * ρ ^ m * Real.cos ((m : ℝ) * φ)

lemma exactInnerPoly_def (n : ℕ) (ρ φ : ℝ) :
    exactInnerPoly n ρ φ =
      ∑ m ∈ range (n + 1), wedgeCoeff n m * ρ ^ m * Real.cos ((m : ℝ) * φ) := by
  unfold exactInnerPoly
  rfl

/-- Complex-plane harmonic polynomial `z ↦ ∑_{m=0}^n c_m Re(z^m)` corresponding to `u_n`. -/
noncomputable def exactInnerHarmonicComplex (n : ℕ) (z : ℂ) : ℝ :=
  ∑ m ∈ range (n + 1), wedgeCoeff n m * (z ^ m).re

lemma exactInnerHarmonicComplex_def (n : ℕ) (z : ℂ) :
    exactInnerHarmonicComplex n z =
      ∑ m ∈ range (n + 1), wedgeCoeff n m * (z ^ m).re := by
  unfold exactInnerHarmonicComplex
  rfl

/-- Exact connection coefficient `b_n = 1 / n!` for `α = π / n` (Eq. (13)). -/
noncomputable def exactConnectionCoeff (n : ℕ) : ℝ :=
  1 / (n.factorial : ℝ)

lemma exactConnectionCoeff_def (n : ℕ) :
    exactConnectionCoeff n = 1 / (n.factorial : ℝ) := by
  unfold exactConnectionCoeff
  rfl

/-- Exact spatial prefactor `B_{π / n}(q x_0) = (2^(2 - n) / π) * Γ(1 + n / 2) * u_n(q r, φ)`
(Eq. (14)). -/
noncomputable def exactWedgePrefactor (n : ℕ) (q r φ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2) * exactInnerPoly n (q * r) φ

lemma exactWedgePrefactor_def (n : ℕ) (q r φ : ℝ) :
    exactWedgePrefactor n q r φ =
      ((2 : ℝ) ^ (2 - (n : ℝ)) / Real.pi) * Real.Gamma (1 + (n : ℝ) / 2) *
        exactInnerPoly n (q * r) φ := by
  unfold exactWedgePrefactor
  rfl

end Papers.arxiv_2609_02665
