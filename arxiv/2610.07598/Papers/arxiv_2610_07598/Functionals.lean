module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2610_07598.Defs

/-!
# Hypocoercive Energy Functionals, Anisotropic Sobolev Norms, and Perturbation Solution Spaces

Energy and dissipation functionals, anisotropic initial and decay Sobolev norms, and classical
solution predicates for the perturbation system `\eqref{1.3}` and nonzero-mode system `\eqref{4.1}`
in Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq
equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `zeroOmegaEnergy`, `zeroThetaEnergy`, `zeroOmegaDissipation`, `zeroOmegaDissipationLiteral`,
  `zeroThetaDissipation`, `modeOmegaEnergy`, `modeThetaEnergy`, `modeOmegaDissipation`,
  `modeThetaDissipation`, `nonzeroOmegaEnergy`, `nonzeroThetaEnergy`, `nonzeroOmegaDissipation`,
  `nonzeroThetaDissipation`, `totalOmegaEnergy`, `totalThetaEnergy`, `channelOmegaEnergy`,
  `channelThetaEnergy`: hypocoercive energy and dissipation functionals
  `\eqref{2.2}`–`\eqref{2.13}`, `\eqref{2.18}`–`\eqref{2.19}`, and `\eqref{2.26}`–`\eqref{2.27}`.
* `weightedPlancherelNorm`, `nonzeroPlancherelNorm`, `nonzeroGradStreamNorm`, `initialOmegaNorm`,
  `initialThetaNorm`, `nonzeroOmegaDecayNorm`, `nonzeroThetaDecayNorm`, `zeroOmegaChannelNorm`,
  `zeroThetaChannelNorm`: anisotropic Sobolev norms in Theorems 1.1 and 1.2
  (`\eqref{1.4}`–`\eqref{1.13}`).
* `SmoothPeriodicField`, `TimeDiffL2`, `TimeDiffL2Real`, `ZeroFluxRegular`, `ZeroModeDecay`,
  `ZeroModeRegular`, `ModeProfileDecay`, `ModeProfileRegular`, `IsSingleModeEvolution`,
  `IsPoiseuilleNSBSolution`: classical regularity, single-mode evolution `\eqref{4.1}`, and full
  perturbation system `\eqref{1.3}` on `Torus2Pi × D`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.3}` and `\eqref{1.4}`–`\eqref{1.13}`.
* Section 2, `\eqref{2.2}`–`\eqref{2.13}`, `\eqref{2.18}`–`\eqref{2.19}`, and
  `\eqref{2.26}`–`\eqref{2.27}`.
* Section 4, `\eqref{4.1}`.

## Formalization notes

1. In `\eqref{2.4}`, `\mathcal{D}_{\omega,0}` includes an unscaled `\|\partial_y u_0\|^2` term
   absent from `\eqref{2.5}` and not produced by the Section 3 zero-mode vorticity identity; both
   `zeroOmegaDissipation` (repaired) and `zeroOmegaDissipationLiteral` (literal) are defined here,
   and counterexamples are proved in `CounterexamplesUnbounded.lean` (`\eqref{2.14}`) and
   `Counterexamples.lean` (`\eqref{2.24}`) (see `README.md#formalization-notes`).
2. In Lemma 4.2 `\eqref{4.48}`, streamfunction integration by parts on the finite channel
   `D = [-1, 1]` leaves `+ 2|k|² D.channelBdrySq (dyFun φ_k)` on the right-hand side; a
   classical single-mode solution of `\eqref{4.1}` on `[-1, 1]` refuting literal `\eqref{4.48}` is
   proved in `ModeCounterexample.lean` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

/-! ### Energy and Dissipation Functionals `(2.2)`–`(2.13)`, `(2.18)`–`(2.19)`, `(2.26)`–`(2.27)` -/

/-- Zero-mode vorticity energy `\mathcal{E}_{\omega,0}`:
`(1/4) (2 ‖ω_0‖² + ‖y ∂_y ω_0‖² + 2 ν^(1/2) ‖∂_y ω_0‖²)`. -/
noncomputable def zeroOmegaEnergy (D : VerticalDomain) (ν : ℝ) (ω₀ : ℝ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (2 * yNormSq D ω₀ + yNormSq D (fun y ↦ y * dyFun ω₀ y) +
    2 * ν ^ (1 / 2 : ℝ) * yNormSq D (dyFun ω₀))

theorem zeroOmegaEnergy_def (D : VerticalDomain) (ν : ℝ) (ω₀ : ℝ → ℝ) :
    zeroOmegaEnergy D ν ω₀ =
      (1 / 4 : ℝ) * (2 * yNormSq D ω₀ + yNormSq D (fun y ↦ y * dyFun ω₀ y) +
        2 * ν ^ (1 / 2 : ℝ) * yNormSq D (dyFun ω₀)) := by rfl

/-- Zero-mode temperature energy `\mathcal{E}_{\theta,0}`:
`(1/4) (2 ‖θ_0‖² + ‖y ∂_y θ_0‖² + 2 μ^(1/2) ‖∂_y θ_0‖²)`. -/
noncomputable def zeroThetaEnergy (D : VerticalDomain) (μ : ℝ) (θ₀ : ℝ → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (2 * yNormSq D θ₀ + yNormSq D (fun y ↦ y * dyFun θ₀ y) +
    2 * μ ^ (1 / 2 : ℝ) * yNormSq D (dyFun θ₀))

theorem zeroThetaEnergy_def (D : VerticalDomain) (μ : ℝ) (θ₀ : ℝ → ℝ) :
    zeroThetaEnergy D μ θ₀ =
      (1 / 4 : ℝ) * (2 * yNormSq D θ₀ + yNormSq D (fun y ↦ y * dyFun θ₀ y) +
        2 * μ ^ (1 / 2 : ℝ) * yNormSq D (dyFun θ₀)) := by rfl

/-- Zero-mode vorticity dissipation `\mathcal{D}_{\omega,0}`:
`ν ‖∂_y ω_0‖² + ν ‖y ∂_{yy} ω_0‖² + ν^(3/2) ‖∂_{yy} ω_0‖²`. -/
noncomputable def zeroOmegaDissipation (D : VerticalDomain) (ν : ℝ) (ω₀ : ℝ → ℝ) : ℝ :=
  ν * yNormSq D (dyFun ω₀) + ν * yNormSq D (fun y ↦ y * dyyFun ω₀ y) +
    ν ^ (3 / 2 : ℝ) * yNormSq D (dyyFun ω₀)

theorem zeroOmegaDissipation_def (D : VerticalDomain) (ν : ℝ) (ω₀ : ℝ → ℝ) :
    zeroOmegaDissipation D ν ω₀ =
      ν * yNormSq D (dyFun ω₀) + ν * yNormSq D (fun y ↦ y * dyyFun ω₀ y) +
        ν ^ (3 / 2 : ℝ) * yNormSq D (dyyFun ω₀) := by rfl

/-- Unscaled zero-mode vorticity dissipation variant adding `+ ‖∂_y u_0^1‖²`. -/
noncomputable def zeroOmegaDissipationLiteral (D : VerticalDomain) (ν : ℝ)
    (u₀₁ ω₀ : ℝ → ℝ) : ℝ :=
  zeroOmegaDissipation D ν ω₀ + yNormSq D (dyFun u₀₁)

theorem zeroOmegaDissipationLiteral_def (D : VerticalDomain) (ν : ℝ) (u₀₁ ω₀ : ℝ → ℝ) :
    zeroOmegaDissipationLiteral D ν u₀₁ ω₀ =
      zeroOmegaDissipation D ν ω₀ + yNormSq D (dyFun u₀₁) := by rfl

/-- Zero-mode temperature dissipation `\mathcal{D}_{\theta,0}`:
`μ ‖∂_y θ_0‖² + μ ‖y ∂_{yy} θ_0‖² + μ^(3/2) ‖∂_{yy} θ_0‖²`. -/
noncomputable def zeroThetaDissipation (D : VerticalDomain) (μ : ℝ) (θ₀ : ℝ → ℝ) : ℝ :=
  μ * yNormSq D (dyFun θ₀) + μ * yNormSq D (fun y ↦ y * dyyFun θ₀ y) +
    μ ^ (3 / 2 : ℝ) * yNormSq D (dyyFun θ₀)

theorem zeroThetaDissipation_def (D : VerticalDomain) (μ : ℝ) (θ₀ : ℝ → ℝ) :
    zeroThetaDissipation D μ θ₀ =
      μ * yNormSq D (dyFun θ₀) + μ * yNormSq D (fun y ↦ y * dyyFun θ₀ y) +
        μ ^ (3 / 2 : ℝ) * yNormSq D (dyyFun θ₀) := by rfl

/-- Single-mode hypocoercive vorticity energy `E_ω[ω_k]` for `k ≠ 0`. -/
noncomputable def modeOmegaEnergy (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (ωk φk : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (yNormSq D ωk +
    ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ωk) +
    5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * ωk y) (dyFun ωk) +
    100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      (yNormSq D (fun y ↦ (y : ℂ) * ωk y) + 2 * modeGradSq D k φk))

theorem modeOmegaEnergy_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk : ℝ → ℂ) :
    modeOmegaEnergy D ν k ωk φk =
      (1 / 2 : ℝ) * (yNormSq D ωk +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun ωk) +
        5 * |(k : ℝ)|⁻¹ * yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * ωk y) (dyFun ωk) +
        100 * ν ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          (yNormSq D (fun y ↦ (y : ℂ) * ωk y) + 2 * modeGradSq D k φk)) := by rfl

/-- Single-mode hypocoercive temperature energy `E_θ[θ_k]` for `k ≠ 0`. -/
noncomputable def modeThetaEnergy (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * (yNormSq D θk +
    (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun θk) +
    (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
      yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk y) (dyFun θk) +
    (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
      yNormSq D (fun y ↦ (y : ℂ) * θk y))

theorem modeThetaEnergy_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk : ℝ → ℂ) :
    modeThetaEnergy D μ k θk =
      (1 / 2 : ℝ) * (yNormSq D θk +
        (2 : ℝ) ^ (-7 : ℤ) * μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) *
          yNormSq D (dyFun θk) +
        (2 : ℝ) ^ (-10 : ℤ) * |(k : ℝ)|⁻¹ *
          yInnerRe D (fun y ↦ Complex.I * (k : ℂ) * (y : ℂ) * θk y) (dyFun θk) +
        (2 : ℝ) ^ (-9 : ℤ) * μ ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
          yNormSq D (fun y ↦ (y : ℂ) * θk y)) := by rfl

/-- Single-mode vorticity dissipation `D_ω[ω_k]` for `k ≠ 0`. -/
noncomputable def modeOmegaDissipation (D : VerticalDomain) (ν : ℝ) (k : ℤ)
    (ωk φk : ℝ → ℂ) : ℝ :=
  ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk +
    ν * modeGradSq D k ωk +
    ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ωk) +
    |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ωk y) +
    |(k : ℝ)| * modeGradSq D k φk +
    ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ωk

theorem modeOmegaDissipation_def (D : VerticalDomain) (ν : ℝ) (k : ℤ) (ωk φk : ℝ → ℂ) :
    modeOmegaDissipation D ν k ωk φk =
      ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D ωk +
        ν * modeGradSq D k ωk +
        ν ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun ωk) +
        |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * ωk y) +
        |(k : ℝ)| * modeGradSq D k φk +
        ν ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k ωk := by rfl

/-- Single-mode temperature dissipation `D_θ[θ_k]` for `k ≠ 0`. -/
noncomputable def modeThetaDissipation (D : VerticalDomain) (μ : ℝ) (k : ℤ)
    (θk : ℝ → ℂ) : ℝ :=
  μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θk +
    μ * modeGradSq D k θk +
    μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun θk) +
    |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θk y) +
    μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k θk

theorem modeThetaDissipation_def (D : VerticalDomain) (μ : ℝ) (k : ℤ) (θk : ℝ → ℂ) :
    modeThetaDissipation D μ k θk =
      μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * yNormSq D θk +
        μ * modeGradSq D k θk +
        μ ^ (3 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * modeGradSq D k (dyFun θk) +
        |(k : ℝ)| * yNormSq D (fun y ↦ (y : ℂ) * θk y) +
        μ ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) * weightedModeGradSq D k θk := by rfl

/-- Time-weighted nonzero-mode vorticity energy `\mathcal{E}_{\omega,\neq}`. -/
noncomputable def nonzeroOmegaEnergy (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (ωk φk : ℤ → ℝ → ℂ) : ℝ :=
  Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
    ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)

theorem nonzeroOmegaEnergy_def (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (ωk φk : ℤ → ℝ → ℂ) :
    nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk =
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) := by rfl

/-- Time-weighted nonzero-mode temperature energy `\mathcal{E}_{\theta,\neq}`. -/
noncomputable def nonzeroThetaEnergy (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (θk : ℤ → ℝ → ℂ) : ℝ :=
  Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
    ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1)

theorem nonzeroThetaEnergy_def (D : VerticalDomain) (ν μ m δ₀ t : ℝ) (θk : ℤ → ℝ → ℂ) :
    nonzeroThetaEnergy D ν μ m δ₀ t θk =
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (θk k.1) := by rfl

/-- Time-weighted nonzero-mode vorticity dissipation `\mathcal{D}_{\omega,\neq}`. -/
noncomputable def nonzeroOmegaDissipation (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (ωk φk : ℤ → ℝ → ℂ) : ℝ :=
  Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
    ∑' k : {k : ℤ // k ≠ 0},
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)

theorem nonzeroOmegaDissipation_def (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (ωk φk : ℤ → ℝ → ℂ) :
    nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk =
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) := by rfl

/-- Time-weighted nonzero-mode temperature dissipation `\mathcal{D}_{\theta,\neq}`. -/
noncomputable def nonzeroThetaDissipation (D : VerticalDomain) (ν μ m δ₀ t : ℝ)
    (θk : ℤ → ℝ → ℂ) : ℝ :=
  Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
    ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1)

theorem nonzeroThetaDissipation_def (D : VerticalDomain) (ν μ m δ₀ t : ℝ) (θk : ℤ → ℝ → ℂ) :
    nonzeroThetaDissipation D ν μ m δ₀ t θk =
      Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
        ∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1) := by rfl

/-- Integrated vorticity bootstrap functional `\mathfrak{E}_\omega(t)`. -/
noncomputable def totalOmegaEnergy (D : VerticalDomain) (ν μ m δ₀ : ℝ)
    (ω₀ : ℝ → ℝ → ℝ) (ωk φk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) : ℝ :=
  zeroOmegaEnergy D ν (ω₀ t) + nonzeroOmegaEnergy D ν μ m δ₀ t (ωk t) (φk t) +
    (1 / 4 : ℝ) * ∫ τ in Set.Icc 0 t,
      (zeroOmegaDissipation D ν (ω₀ τ) + nonzeroOmegaDissipation D ν μ m δ₀ τ (ωk τ) (φk τ))

theorem totalOmegaEnergy_def (D : VerticalDomain) (ν μ m δ₀ : ℝ)
    (ω₀ : ℝ → ℝ → ℝ) (ωk φk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) :
    totalOmegaEnergy D ν μ m δ₀ ω₀ ωk φk t =
      zeroOmegaEnergy D ν (ω₀ t) + nonzeroOmegaEnergy D ν μ m δ₀ t (ωk t) (φk t) +
        (1 / 4 : ℝ) * ∫ τ in Set.Icc 0 t,
          (zeroOmegaDissipation D ν (ω₀ τ) +
            nonzeroOmegaDissipation D ν μ m δ₀ τ (ωk τ) (φk τ)) := by rfl

/-- Integrated temperature bootstrap functional `\mathfrak{E}_\theta(t)`. -/
noncomputable def totalThetaEnergy (D : VerticalDomain) (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) : ℝ :=
  zeroThetaEnergy D μ (θ₀ t) + nonzeroThetaEnergy D ν μ m δ₀ t (θk t) +
    (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Set.Icc 0 t,
      (zeroThetaDissipation D μ (θ₀ τ) + nonzeroThetaDissipation D ν μ m δ₀ τ (θk τ))

theorem totalThetaEnergy_def (D : VerticalDomain) (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) :
    totalThetaEnergy D ν μ m δ₀ θ₀ θk t =
      zeroThetaEnergy D μ (θ₀ t) + nonzeroThetaEnergy D ν μ m δ₀ t (θk t) +
        (2 : ℝ) ^ (-14 : ℤ) * ∫ τ in Set.Icc 0 t,
          (zeroThetaDissipation D μ (θ₀ τ) + nonzeroThetaDissipation D ν μ m δ₀ τ (θk τ)) := by rfl

/-- Channel-weighted integrated vorticity functional `\bar{\mathfrak{E}}_\omega(t)`. -/
noncomputable def channelOmegaEnergy (ν μ m δ₀ : ℝ)
    (ω₀ : ℝ → ℝ → ℝ) (ωk φk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroOmegaEnergy .channel ν (ω₀ t) +
    nonzeroOmegaEnergy .channel ν μ m δ₀ t (ωk t) (φk t) +
    (1 / 4 : ℝ) * ∫ τ in Set.Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroOmegaDissipation .channel ν (ω₀ τ) +
        nonzeroOmegaDissipation .channel ν μ m δ₀ τ (ωk τ) (φk τ))

theorem channelOmegaEnergy_def (ν μ m δ₀ : ℝ)
    (ω₀ : ℝ → ℝ → ℝ) (ωk φk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) :
    channelOmegaEnergy ν μ m δ₀ ω₀ ωk φk t =
      Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroOmegaEnergy .channel ν (ω₀ t) +
        nonzeroOmegaEnergy .channel ν μ m δ₀ t (ωk t) (φk t) +
        (1 / 4 : ℝ) * ∫ τ in Set.Icc 0 t,
          (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroOmegaDissipation .channel ν (ω₀ τ) +
            nonzeroOmegaDissipation .channel ν μ m δ₀ τ (ωk τ) (φk τ)) := by rfl

/-- Channel-weighted integrated temperature functional `\bar{\mathfrak{E}}_\theta(t)`. -/
noncomputable def channelThetaEnergy (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroThetaEnergy .channel μ (θ₀ t) +
    nonzeroThetaEnergy .channel ν μ m δ₀ t (θk t) +
    (2 : ℝ) ^ (-12 : ℤ) * ∫ τ in Set.Icc 0 t,
      (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroThetaDissipation .channel μ (θ₀ τ) +
        nonzeroThetaDissipation .channel ν μ m δ₀ τ (θk τ))

theorem channelThetaEnergy_def (ν μ m δ₀ : ℝ)
    (θ₀ : ℝ → ℝ → ℝ) (θk : ℝ → ℤ → ℝ → ℂ) (t : ℝ) :
    channelThetaEnergy ν μ m δ₀ θ₀ θk t =
      Real.exp (2 * δ₀ * kappaMin ν μ * t) * zeroThetaEnergy .channel μ (θ₀ t) +
        nonzeroThetaEnergy .channel ν μ m δ₀ t (θk t) +
        (2 : ℝ) ^ (-12 : ℤ) * ∫ τ in Set.Icc 0 t,
          (Real.exp (2 * δ₀ * kappaMin ν μ * τ) * zeroThetaDissipation .channel μ (θ₀ τ) +
            nonzeroThetaDissipation .channel ν μ m δ₀ τ (θk τ)) := by rfl

/-! ### Anisotropic Sobolev Norms in Theorems 1.1 and 1.2 (`\eqref{1.4}`–`\eqref{1.13}`) -/

/-- Fourier-Plancherel `L²(𝕋 × D)` norm `√(∑'_{k : ℤ} w(k)² ‖g_k‖²_{L²(D)})` of a multiplier
with symbol `w : ℤ → ℝ` acting on a mode family `gk : ℤ → ℝ → ℂ`. -/
noncomputable def weightedPlancherelNorm (D : VerticalDomain) (w : ℤ → ℝ)
    (gk : ℤ → ℝ → ℂ) : ℝ :=
  Real.sqrt (∑' k : ℤ, (w k) ^ 2 * yNormSq D (gk k))

theorem weightedPlancherelNorm_def (D : VerticalDomain) (w : ℤ → ℝ) (gk : ℤ → ℝ → ℂ) :
    weightedPlancherelNorm D w gk = Real.sqrt (∑' k : ℤ, (w k) ^ 2 * yNormSq D (gk k)) := by rfl

/-- Nonzero-mode Fourier-Plancherel `L²(𝕋 × D)` norm
`√(∑'_{k ≠ 0} w(k)² ‖g_k‖²_{L²(D)})`. -/
noncomputable def nonzeroPlancherelNorm (D : VerticalDomain) (w : ℤ → ℝ)
    (gk : ℤ → ℝ → ℂ) : ℝ :=
  Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (w k.1) ^ 2 * yNormSq D (gk k.1))

theorem nonzeroPlancherelNorm_def (D : VerticalDomain) (w : ℤ → ℝ) (gk : ℤ → ℝ → ℂ) :
    nonzeroPlancherelNorm D w gk =
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, (w k.1) ^ 2 * yNormSq D (gk k.1)) := by rfl

/-- Nonzero-mode Fourier-Plancherel `L²(𝕋 × D)` norm of `|∂_x|^s ∇φ_≠`:
`√(∑'_{k ≠ 0} |k|^{2s} ‖∇_k φ_k‖²_{L²(D)})`. -/
noncomputable def nonzeroGradStreamNorm (D : VerticalDomain) (s : ℝ)
    (φk : ℤ → ℝ → ℂ) : ℝ :=
  Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * s) * modeGradSq D k.1 (φk k.1))

theorem nonzeroGradStreamNorm_def (D : VerticalDomain) (s : ℝ) (φk : ℤ → ℝ → ℂ) :
    nonzeroGradStreamNorm D s φk =
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * s) * modeGradSq D k.1 (φk k.1)) := by rfl

/-- Anisotropic initial vorticity norm:
`‖u_{0,in}^1‖ + ‖y ∂_y ω_{0,in}‖ + ∑_{j=0}^1 ‖(ν^(1/4) ∂_y)^j ⟨∂_x⟩^{m - j/4} ω_{in}‖`
plus `ν^(-1/4) ‖|∂_x|^{m + 1/4} (y ω_{in}, ∇φ_{in})‖`. -/
noncomputable def initialOmegaNorm (D : VerticalDomain) (ν m : ℝ)
    (u₀₁ ω₀ : ℝ → ℝ) (ωk φk : ℤ → ℝ → ℂ) : ℝ :=
  yNorm D u₀₁ +
    yNorm D (fun y ↦ y * dyFun ω₀ y) +
    (weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) ωk +
      ν ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
        (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (ωk k))) +
    ν ^ (-(1 / 4 : ℝ)) *
      (nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * ωk k y) +
        nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk)

theorem initialOmegaNorm_def (D : VerticalDomain) (ν m : ℝ)
    (u₀₁ ω₀ : ℝ → ℝ) (ωk φk : ℤ → ℝ → ℂ) :
    initialOmegaNorm D ν m u₀₁ ω₀ ωk φk =
      yNorm D u₀₁ +
        yNorm D (fun y ↦ y * dyFun ω₀ y) +
        (weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) ωk +
          ν ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
            (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (ωk k))) +
        ν ^ (-(1 / 4 : ℝ)) *
          (nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
              (fun k y ↦ (y : ℂ) * ωk k y) +
            nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk) := by rfl

/-- Anisotropic initial temperature norm:
`‖y ∂_y θ_{0,in}‖ + ∑_{j=0}^1 ‖(μ^(1/4) ∂_y)^j ⟨∂_x⟩^{m - j/4} θ_{in}‖`
plus `μ^(-1/4) ‖|∂_x|^{m + 1/4} y θ_{in}‖`. -/
noncomputable def initialThetaNorm (D : VerticalDomain) (μ m : ℝ)
    (θ₀ : ℝ → ℝ) (θk : ℤ → ℝ → ℂ) : ℝ :=
  yNorm D (fun y ↦ y * dyFun θ₀ y) +
    (weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) θk +
      μ ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
        (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (θk k))) +
    μ ^ (-(1 / 4 : ℝ)) *
      nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * θk k y)

theorem initialThetaNorm_def (D : VerticalDomain) (μ m : ℝ)
    (θ₀ : ℝ → ℝ) (θk : ℤ → ℝ → ℂ) :
    initialThetaNorm D μ m θ₀ θk =
      yNorm D (fun y ↦ y * dyFun θ₀ y) +
        (weightedPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) θk +
          μ ^ (1 / 4 : ℝ) * weightedPlancherelNorm D
            (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (θk k))) +
        μ ^ (-(1 / 4 : ℝ)) *
          nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
            (fun k y ↦ (y : ℂ) * θk k y) := by rfl

/-- Anisotropic nonzero-mode vorticity norm:
`∑_{j=0}^1 ‖(ν^(1/4) ∂_y)^j ⟨∂_x⟩^{m - j/4} ω_≠‖ + ν^(-1/4) ‖|∂_x|^{m + 1/4} (y ω_≠, ∇φ_≠)‖`. -/
noncomputable def nonzeroOmegaDecayNorm (D : VerticalDomain) (ν m : ℝ)
    (ωk φk : ℤ → ℝ → ℂ) : ℝ :=
  (nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) ωk +
    ν ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (ωk k))) +
    ν ^ (-(1 / 4 : ℝ)) *
      (nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
          (fun k y ↦ (y : ℂ) * ωk k y) +
        nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk)

theorem nonzeroOmegaDecayNorm_def (D : VerticalDomain) (ν m : ℝ) (ωk φk : ℤ → ℝ → ℂ) :
    nonzeroOmegaDecayNorm D ν m ωk φk =
      (nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) ωk +
        ν ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
          (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (ωk k))) +
        ν ^ (-(1 / 4 : ℝ)) *
          (nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
              (fun k y ↦ (y : ℂ) * ωk k y) +
            nonzeroGradStreamNorm D (m + 1 / 4 : ℝ) φk) := by rfl

/-- Anisotropic nonzero-mode temperature norm:
`∑_{j=0}^1 ‖(μ^(1/4) ∂_y)^j ⟨∂_x⟩^{m - j/4} θ_≠‖ + μ^(-1/4) ‖|∂_x|^{m + 1/4} y θ_≠‖`. -/
noncomputable def nonzeroThetaDecayNorm (D : VerticalDomain) (μ m : ℝ)
    (θk : ℤ → ℝ → ℂ) : ℝ :=
  (nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) θk +
    μ ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
      (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (θk k))) +
    μ ^ (-(1 / 4 : ℝ)) *
      nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
        (fun k y ↦ (y : ℂ) * θk k y)

theorem nonzeroThetaDecayNorm_def (D : VerticalDomain) (μ m : ℝ) (θk : ℤ → ℝ → ℂ) :
    nonzeroThetaDecayNorm D μ m θk =
      (nonzeroPlancherelNorm D (fun k ↦ japBracket (k : ℝ) ^ m) θk +
        μ ^ (1 / 4 : ℝ) * nonzeroPlancherelNorm D
          (fun k ↦ japBracket (k : ℝ) ^ (m - 1 / 4 : ℝ)) (fun k ↦ dyFun (θk k))) +
        μ ^ (-(1 / 4 : ℝ)) *
          nonzeroPlancherelNorm D (fun k ↦ |(k : ℝ)| ^ (m + 1 / 4 : ℝ))
            (fun k y ↦ (y : ℂ) * θk k y) := by rfl

/-- Zero-mode channel vorticity norm:
`‖ω_0‖ + ν^(1/4) ‖∂_y ω_0‖ + ‖y ∂_y ω_0‖`. -/
noncomputable def zeroOmegaChannelNorm (ν : ℝ) (ω₀ : ℝ → ℝ) : ℝ :=
  (yNorm .channel ω₀ + ν ^ (1 / 4 : ℝ) * yNorm .channel (dyFun ω₀)) +
    yNorm .channel (fun y ↦ y * dyFun ω₀ y)

theorem zeroOmegaChannelNorm_def (ν : ℝ) (ω₀ : ℝ → ℝ) :
    zeroOmegaChannelNorm ν ω₀ =
      (yNorm .channel ω₀ + ν ^ (1 / 4 : ℝ) * yNorm .channel (dyFun ω₀)) +
        yNorm .channel (fun y ↦ y * dyFun ω₀ y) := by rfl

/-- Zero-mode channel temperature norm:
`‖θ_0‖ + μ^(1/4) ‖∂_y θ_0‖ + ‖y ∂_y θ_0‖`. -/
noncomputable def zeroThetaChannelNorm (μ : ℝ) (θ₀ : ℝ → ℝ) : ℝ :=
  (yNorm .channel θ₀ + μ ^ (1 / 4 : ℝ) * yNorm .channel (dyFun θ₀)) +
    yNorm .channel (fun y ↦ y * dyFun θ₀ y)

theorem zeroThetaChannelNorm_def (μ : ℝ) (θ₀ : ℝ → ℝ) :
    zeroThetaChannelNorm μ θ₀ =
      (yNorm .channel θ₀ + μ ^ (1 / 4 : ℝ) * yNorm .channel (dyFun θ₀)) +
        yNorm .channel (fun y ↦ y * dyFun θ₀ y) := by rfl

/-! ### Classical Regularity and Solution Predicates for `(4.1)` and `(1.3)` -/

/-- Joint `C³` smoothness in `(t, x, y)` on `(-1/2, ∞) × Torus2Pi × ℝ` of a periodic scalar field
`f : ℝ → Torus2Pi → ℝ → ℝ` lifted horizontally to `ℝ`. -/
def SmoothPeriodicField (f : ℝ → Torus2Pi → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ f p.1 (p.2.1 : Torus2Pi) p.2.2) {p | -1 / 2 < p.1}

theorem smoothPeriodicField_def (f : ℝ → Torus2Pi → ℝ → ℝ) :
    SmoothPeriodicField f =
      ContDiffOn ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ f p.1 (p.2.1 : Torus2Pi) p.2.2)
        {p | -1 / 2 < p.1} := by rfl

/-- `C¹_t L²_y(D)` regularity of a complex time-dependent vertical profile `g(t, y)` on `t ≥ 0`
for Leibniz differentiation under `∫_D`. -/
structure TimeDiffL2 (D : VerticalDomain) (g : ℝ → ℝ → ℂ) : Prop where
  /-- Pointwise time differentiability on a neighborhood of `[0, ∞)` at every `y ∈ ℝ`. -/
  diffAt_t : ∀ t ≥ 0, ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ g s y) t
  /-- Spatial `L²(D)` membership of `g(t, ·)` and `∂_t g(t, ·)` for `t ≥ 0`. -/
  memLp_g : ∀ t ≥ 0, MemLp (g t) 2 D.measure
  memLp_dt : ∀ t ≥ 0, MemLp (fun y ↦ deriv (fun s ↦ g s y) t) 2 D.measure
  /-- Local-in-time `L²(D)` domination of `g` and `∂_t g` around every `t ≥ 0`. -/
  dominated_loc : ∀ t ≥ 0, ∃ ε > 0, ∃ B : ℝ → ℝ, MemLp B 2 D.measure ∧
    ∀ s : ℝ, |s - t| < ε → (∀ y : ℝ, DifferentiableAt ℝ (fun τ ↦ g τ y) s) ∧
      ∀ y ∈ D.domainSet, ‖g s y‖ ≤ B y ∧ ‖deriv (fun τ ↦ g τ y) s‖ ≤ B y

/-- `C¹_t L²_y(D)` regularity of a real time-dependent vertical profile `g(t, y)` on `t ≥ 0`. -/
def TimeDiffL2Real (D : VerticalDomain) (g : ℝ → ℝ → ℝ) : Prop :=
  TimeDiffL2 D (fun t y ↦ (g t y : ℂ))

theorem timeDiffL2Real_def (D : VerticalDomain) (g : ℝ → ℝ → ℝ) :
    TimeDiffL2Real D g = TimeDiffL2 D (fun t y ↦ (g t y : ℂ)) := by rfl

/-- Series regularity and uniform derivative domination of a zero-mode convective series
`(∇^⊥ φ · ∇f)_0 = modeAdvect φk fk 0` for termwise differentiation via `hasDerivAt_tsum`. -/
structure ZeroFluxRegular (D : VerticalDomain) (φk fk : ℤ → ℝ → ℂ) : Prop where
  /-- Pointwise vertical differentiability of every horizontal mode `φ_l` and `f_l`. -/
  diff_φ : ∀ l : ℤ, Differentiable ℝ (φk l)
  diff_f : ∀ l : ℤ, Differentiable ℝ (fk l)
  /-- Absolute summability of `modeAdvectTerm φk fk 0 · y` at every `y ∈ ℝ`. -/
  summable_advect : ∀ y : ℝ, Summable (fun l : ℤ ↦ ‖modeAdvectTerm φk fk 0 l y‖)
  /-- Convergence at `y = 0` and uniform `ℓ¹` domination of the termwise derivative of
  `il φ_l(y) f_{-l}(y)`. -/
  summable_flux_zero : Summable (fun l : {l : ℤ // l ≠ 0} ↦
    Complex.I * (l.1 : ℂ) * φk l.1 0 * fk (-l.1) 0)
  dominated_dy_flux : ∃ B : {l : ℤ // l ≠ 0} → ℝ, Summable B ∧ ∀ l y,
    ‖Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * fk (-l.1) y +
      Complex.I * (l.1 : ℂ) * φk l.1 y * dyFun (fk (-l.1)) y‖ ≤ B l
  /-- Spatial differentiability and `L²(D)` integrability of the flux primitive and
  `(∇^⊥ φ · ∇f)_0`. -/
  memLp_flux : MemLp (fun y ↦ (∑' l : {l : ℤ // l ≠ 0},
    Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y).re) 2 D.measure
  diff_advect : Differentiable ℝ (fun y ↦ (modeAdvect φk fk 0 y).re)
  memLp_advect : MemLp (fun y ↦ (modeAdvect φk fk 0 y).re) 2 D.measure
  memLp_dy_advect : MemLp (dyFun fun y ↦ (modeAdvect φk fk 0 y).re) 2 D.measure
  memLp_y_advect : MemLp (fun y ↦ y * (modeAdvect φk fk 0 y).re) 2 D.measure

/-- Spatial `L²(D)` and weighted-`L²(D)` decay of a real zero-mode profile `g : ℝ → ℝ` up to third
order. -/
structure ZeroModeDecay (D : VerticalDomain) (g : ℝ → ℝ) : Prop where
  memLp_g : MemLp g 2 D.measure
  memLp_dy : MemLp (dyFun g) 2 D.measure
  memLp_dyy : MemLp (dyyFun g) 2 D.measure
  memLp_dyyy : MemLp (dyFun (dyyFun g)) 2 D.measure
  memLp_y_dy : MemLp (fun y ↦ y * dyFun g y) 2 D.measure
  memLp_y_dyy : MemLp (fun y ↦ y * dyyFun g y) 2 D.measure
  integrable_y2_dy_dyyy :
    Integrable (fun y ↦ y ^ 2 * dyFun g y * dyFun (dyyFun g) y) D.measure

/-- Vertical `C³` regularity, boundary vanishing `g = ∂_{yy} g = 0` on `∂D`, and `L²(D)` decay of a
real zero-mode profile `g : ℝ → ℝ`. -/
structure ZeroModeRegular (D : VerticalDomain) (g : ℝ → ℝ) : Prop extends ZeroModeDecay D g where
  diff_g : Differentiable ℝ g
  diff_dy : Differentiable ℝ (dyFun g)
  diff_dyy : Differentiable ℝ (dyyFun g)
  bdry_zero : ∀ y ∈ D.boundarySet, g y = 0
  bdry_dyy_zero : ∀ y ∈ D.boundarySet, dyyFun g y = 0

/-- Spatial `L²(D)` and weighted-`L²(D)` decay of a complex horizontal mode `g : ℝ → ℂ` up to
second order. -/
structure ModeProfileDecay (D : VerticalDomain) (g : ℝ → ℂ) : Prop where
  memLp_g : MemLp g 2 D.measure
  memLp_dy : MemLp (dyFun g) 2 D.measure
  memLp_dyy : MemLp (dyyFun g) 2 D.measure
  memLp_y_g : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure
  memLp_y_dy : MemLp (fun y : ℝ ↦ (y : ℂ) * dyFun g y) 2 D.measure
  memLp_y2_g : MemLp (fun y : ℝ ↦ ((y : ℂ) ^ 2) * g y) 2 D.measure

/-- Vertical `C²` regularity, homogeneous Dirichlet boundary condition `g = 0` on `∂D`, and
`L²(D)` decay of a complex horizontal mode `g : ℝ → ℂ`. -/
structure ModeProfileRegular (D : VerticalDomain) (g : ℝ → ℂ) : Prop
    extends ModeProfileDecay D g where
  diff_g : Differentiable ℝ g
  diff_dy : Differentiable ℝ (dyFun g)
  bdry_zero : ∀ y ∈ D.boundarySet, g y = 0

/-- Classical solution predicate for a single nonzero horizontal mode `(ω_k, φ_k, θ_k)` of
`\eqref{4.1}` on `t ≥ 0` with convective forcing terms `Nω, Nθ`. -/
structure IsSingleModeEvolution (D : VerticalDomain) (ν μ : ℝ) (k : ℤ)
    (ωk φk θk Nω Nθ : ℝ → ℝ → ℂ) : Prop where
  /-- Nonzero horizontal frequency `k ≠ 0`. -/
  hk : k ≠ 0
  /-- Spatial regularity at every `t ≥ 0`. -/
  reg_ω : ∀ t ≥ 0, ModeProfileRegular D (ωk t)
  reg_φ : ∀ t ≥ 0, ModeProfileRegular D (φk t)
  reg_θ : ∀ t ≥ 0, ModeProfileRegular D (θk t)
  /-- Stream-vorticity Poisson relation `Δ_k φ_k = ω_k`. -/
  poisson_eq : ∀ t ≥ 0, ∀ y ∈ D.domainSet, modeLap k (φk t) y = ωk t y
  /-- Vorticity mode equation `∂_t ω_k + iky² ω_k - 2ik φ_k - ν Δ_k ω_k + Nω = ik θ_k`. -/
  vort_mode_eq : ∀ t ≥ 0, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ ωk s y) t +
      Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * ωk t y -
      2 * Complex.I * (k : ℂ) * φk t y -
      (ν : ℂ) * modeLap k (ωk t) y + Nω t y = Complex.I * (k : ℂ) * θk t y
  /-- Temperature mode equation `∂_t θ_k + iky² θ_k + Nθ - μ Δ_k θ_k = 0`. -/
  temp_mode_eq : ∀ t ≥ 0, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ θk s y) t +
      Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * θk t y +
      Nθ t y - (μ : ℂ) * modeLap k (θk t) y = 0
  /-- Spatial differentiability, boundary vanishing, and `L²(D)` bounds of `Nω` and `Nθ`. -/
  diff_Nω : ∀ t ≥ 0, Differentiable ℝ (Nω t)
  diff_Nθ : ∀ t ≥ 0, Differentiable ℝ (Nθ t)
  bdry_Nω : ∀ t ≥ 0, ∀ y ∈ D.boundarySet, Nω t y = 0
  bdry_Nθ : ∀ t ≥ 0, ∀ y ∈ D.boundarySet, Nθ t y = 0
  memLp_Nω : ∀ t ≥ 0, MemLp (Nω t) 2 D.measure
  memLp_dy_Nω : ∀ t ≥ 0, MemLp (dyFun (Nω t)) 2 D.measure
  memLp_Nθ : ∀ t ≥ 0, MemLp (Nθ t) 2 D.measure
  memLp_dy_Nθ : ∀ t ≥ 0, MemLp (dyFun (Nθ t)) 2 D.measure
  /-- `C¹_t L²_y(D)` regularity and mixed-partial commutation of `(θ_k, ω_k, φ_k)`. -/
  time_θ : TimeDiffL2 D θk
  time_dy_θ : TimeDiffL2 D (fun t ↦ dyFun (θk t))
  time_y_θ : TimeDiffL2 D (fun t y ↦ (y : ℂ) * θk t y)
  time_ω : TimeDiffL2 D ωk
  time_dy_ω : TimeDiffL2 D (fun t ↦ dyFun (ωk t))
  time_y_ω : TimeDiffL2 D (fun t y ↦ (y : ℂ) * ωk t y)
  time_φ : TimeDiffL2 D φk
  time_dy_φ : TimeDiffL2 D (fun t ↦ dyFun (φk t))
  bdry_dt_θ : ∀ t ≥ 0, ∀ y ∈ D.boundarySet, deriv (fun s ↦ θk s y) t = 0
  bdry_dt_ω : ∀ t ≥ 0, ∀ y ∈ D.boundarySet, deriv (fun s ↦ ωk s y) t = 0
  bdry_dt_φ : ∀ t ≥ 0, ∀ y ∈ D.boundarySet, deriv (fun s ↦ φk s y) t = 0
  diff_dt_θ : ∀ t ≥ 0, Differentiable ℝ (fun y ↦ deriv (fun s ↦ θk s y) t)
  dt_dy_θ : ∀ t ≥ 0, ∀ y : ℝ,
    deriv (fun s ↦ dyFun (θk s) y) t = dyFun (fun y' ↦ deriv (fun s ↦ θk s y') t) y
  diff_dt_ω : ∀ t ≥ 0, Differentiable ℝ (fun y ↦ deriv (fun s ↦ ωk s y) t)
  dt_dy_ω : ∀ t ≥ 0, ∀ y : ℝ,
    deriv (fun s ↦ dyFun (ωk s) y) t = dyFun (fun y' ↦ deriv (fun s ↦ ωk s y') t) y
  diff_dt_φ : ∀ t ≥ 0, Differentiable ℝ (fun y ↦ deriv (fun s ↦ φk s y) t)
  diff_dy_dt_φ : ∀ t ≥ 0, Differentiable ℝ (dyFun fun y ↦ deriv (fun s ↦ φk s y) t)
  memLp_dyy_dt_φ : ∀ t ≥ 0, MemLp (dyyFun fun y ↦ deriv (fun s ↦ φk s y) t) 2 D.measure
  dt_dy_φ : ∀ t ≥ 0, ∀ y : ℝ,
    deriv (fun s ↦ dyFun (φk s) y) t = dyFun (fun y' ↦ deriv (fun s ↦ φk s y') t) y
  dt_poisson_eq : ∀ t ≥ 0, ∀ y ∈ D.domainSet,
    modeLap k (fun y' ↦ deriv (fun s ↦ φk s y') t) y = deriv (fun s ↦ ωk s y) t

/-- Classical global solution predicate for the 2D Navier-Stokes Boussinesq perturbation system
`\eqref{1.3}` around the Poiseuille flow `(y², 0)` on `Torus2Pi × D` for `t ≥ 0`. All zero-mode
equations `\eqref{zero}` and nonzero-mode equations `\eqref{4.1}` are proved downstream from
these physical `(x, y)`-space PDEs via horizontal Fourier analysis on `Torus2Pi`. -/
structure IsPoiseuilleNSBSolution (D : VerticalDomain) (ν μ m : ℝ)
    (u : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (ω φ θ : ℝ → Torus2Pi → ℝ → ℝ) : Prop where
  /-- Classical `C³` smoothness of `(u, ω, φ, θ)` on `(-1/2, ∞) × Torus2Pi × ℝ`. -/
  smooth_u1 : SmoothPeriodicField (fun t x y ↦ (u t x y).1)
  smooth_u2 : SmoothPeriodicField (fun t x y ↦ (u t x y).2)
  smooth_ω : SmoothPeriodicField ω
  smooth_φ : SmoothPeriodicField φ
  smooth_θ : SmoothPeriodicField θ
  /-- Pointwise vorticity perturbation equation `\eqref{1.3}_1` on `t ≥ 0, y ∈ D`. -/
  vort_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ ω s x y) t + y ^ 2 * dxFun (fun x' ↦ ω t x' y) x -
      2 * dxFun (fun x' ↦ φ t x' y) x - ν * lap2D (ω t) x y +
      advect2D (u t) (ω t) x y = dxFun (fun x' ↦ θ t x' y) x
  /-- Pointwise temperature perturbation equation `\eqref{1.3}_2` on `t ≥ 0, y ∈ D`. -/
  temp_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ θ s x y) t + y ^ 2 * dxFun (fun x' ↦ θ t x' y) x +
      advect2D (u t) (θ t) x y - μ * lap2D (θ t) x y = 0
  /-- Biot-Savart and stream-function Poisson equations `\eqref{1.3}_3` on `t ≥ 0, y ∈ D`. -/
  vel_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet, u t x y = gradPerp (φ t) x y
  stream_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet, lap2D (φ t) x y = ω t x y
  /-- Horizontal velocity perturbation equation with `2π`-periodic pressure perturbation `p`. -/
  horiz_mom_eq : ∃ p : ℝ → Torus2Pi → ℝ → ℝ, SmoothPeriodicField p ∧
    ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet,
      deriv (fun s ↦ (u s x y).1) t + y ^ 2 * dxFun (fun x' ↦ (u t x' y).1) x +
        2 * y * (u t x y).2 + advect2D (u t) (fun x' y' ↦ (u t x' y').1) x y +
        dxFun (fun x' ↦ p t x' y) x - ν * lap2D (fun x' y' ↦ (u t x' y').1) x y = 0
  /-- Homogeneous Dirichlet boundary conditions `φ = ω = θ = 0` on `∂D`. -/
  bdry_φ : ∀ t : ℝ, ∀ x : Torus2Pi, ∀ y ∈ D.boundarySet, φ t x y = 0
  bdry_ω : ∀ t : ℝ, ∀ x : Torus2Pi, ∀ y ∈ D.boundarySet, ω t x y = 0
  bdry_θ : ∀ t : ℝ, ∀ x : Torus2Pi, ∀ y ∈ D.boundarySet, θ t x y = 0
  /-- Spatial `L²(D)` and weighted-`L²(D)` decay of the horizontal Fourier modes. -/
  memLp_u01 : ∀ t ≥ 0, MemLp (zeroModeReal (fun x y ↦ (u t x y).1)) 2 D.measure
  decay_ω0 : ∀ t ≥ 0, ZeroModeDecay D (zeroModeReal (ω t))
  decay_θ0 : ∀ t ≥ 0, ZeroModeDecay D (zeroModeReal (θ t))
  decay_ω : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 → ModeProfileDecay D (xMode (ω t) k)
  decay_φ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 → ModeProfileDecay D (xMode (φ t) k)
  decay_θ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 → ModeProfileDecay D (xMode (θ t) k)
  memLp_dyy_dt_φ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 →
    MemLp (dyyFun fun y ↦ deriv (fun s ↦ xMode (φ s) k y) t) 2 D.measure
  memLp_advect_ω : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 →
    MemLp (modeAdvect (xMode (φ t)) (xMode (ω t)) k) 2 D.measure ∧
      MemLp (dyFun (modeAdvect (xMode (φ t)) (xMode (ω t)) k)) 2 D.measure
  memLp_advect_θ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 →
    MemLp (modeAdvect (xMode (φ t)) (xMode (θ t)) k) 2 D.measure ∧
      MemLp (dyFun (modeAdvect (xMode (φ t)) (xMode (θ t)) k)) 2 D.measure
  /-- Series regularity of the zero-mode convective fluxes and weighted integrability. -/
  flux_u : ∀ t ≥ 0, ZeroFluxRegular D (xMode (φ t)) (fun l ↦ dyFun (xMode (φ t) l))
  flux_ω : ∀ t ≥ 0, ZeroFluxRegular D (xMode (φ t)) (xMode (ω t))
  flux_θ : ∀ t ≥ 0, ZeroFluxRegular D (xMode (φ t)) (xMode (θ t))
  integrable_y2_dyω0_dyAdvect_ω : ∀ t ≥ 0, Integrable (fun y ↦
    y ^ 2 * dyFun (zeroModeReal (ω t)) y *
      dyFun (fun y' ↦ (modeAdvect (xMode (φ t)) (xMode (ω t)) 0 y').re) y) D.measure
  integrable_y2_dyθ0_dyAdvect_θ : ∀ t ≥ 0, Integrable (fun y ↦
    y ^ 2 * dyFun (zeroModeReal (θ t)) y *
      dyFun (fun y' ↦ (modeAdvect (xMode (φ t)) (xMode (θ t)) 0 y').re) y) D.measure
  /-- `C¹_t L²_y(D)` regularity of the zero modes and nonzero modes. -/
  time_u01 : TimeDiffL2Real D (fun t ↦ zeroModeReal (fun x y ↦ (u t x y).1))
  time_ω0 : TimeDiffL2Real D (fun t ↦ zeroModeReal (ω t))
  time_dy_ω0 : TimeDiffL2Real D (fun t ↦ dyFun (zeroModeReal (ω t)))
  time_y_dy_ω0 : TimeDiffL2Real D (fun t y ↦ y * dyFun (zeroModeReal (ω t)) y)
  time_θ0 : TimeDiffL2Real D (fun t ↦ zeroModeReal (θ t))
  time_dy_θ0 : TimeDiffL2Real D (fun t ↦ dyFun (zeroModeReal (θ t)))
  time_y_dy_θ0 : TimeDiffL2Real D (fun t y ↦ y * dyFun (zeroModeReal (θ t)) y)
  time_ω : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ xMode (ω t) k)
  time_dy_ω : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ dyFun (xMode (ω t) k))
  time_y_ω : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t y ↦ (y : ℂ) * xMode (ω t) k y)
  time_φ : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ xMode (φ t) k)
  time_dy_φ : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ dyFun (xMode (φ t) k))
  time_θ : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ xMode (θ t) k)
  time_dy_θ : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t ↦ dyFun (xMode (θ t) k))
  time_y_θ : ∀ k : ℤ, k ≠ 0 → TimeDiffL2 D (fun t y ↦ (y : ℂ) * xMode (θ t) k y)
  /-- Anisotropic Sobolev summability, termwise series time-differentiation, `L²(D)` series
  exchange, and continuity in time on `[0, ∞)`. -/
  summable_modeOmegaDissipation : ∀ t ≥ 0,
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (xMode (ω t) k.1) (xMode (φ t) k.1)
  summable_modeThetaDissipation : ∀ t ≥ 0,
    Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ t) k.1)
  hasDerivAt_unweighted_omegaEnergy : ∀ t ≥ 0, ∃ dω : ℤ → ℝ,
    (∀ k : ℤ, k ≠ 0 →
      HasDerivAt (fun s ↦ modeOmegaEnergy D ν k (xMode (ω s) k) (xMode (φ s) k)) (dω k) t) ∧
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * dω k.1) ∧
    HasDerivAt
      (fun s ↦ ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (xMode (ω s) k.1) (xMode (φ s) k.1))
      (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * dω k.1) t
  hasDerivAt_unweighted_thetaEnergy : ∀ t ≥ 0, ∃ dθ : ℤ → ℝ,
    (∀ k : ℤ, k ≠ 0 →
      HasDerivAt (fun s ↦ modeThetaEnergy D μ k (xMode (θ s) k)) (dθ k) t) ∧
    Summable (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * dθ k.1) ∧
    HasDerivAt
      (fun s ↦ ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaEnergy D μ k.1 (xMode (θ s) k.1))
      (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * dθ k.1) t
  yInnerRe_modeAdvect_θ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 → ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
    Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm (xMode (φ t)) (xMode (θ t)) k l)|) ∧
    yInnerRe D ψ (modeAdvect (xMode (φ t)) (xMode (θ t)) k) =
      ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm (xMode (φ t)) (xMode (θ t)) k l)
  yInnerRe_dy_modeAdvect_θ : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 →
    Summable (fun l : ℤ ↦
      |yInnerRe D (dyFun (xMode (θ t) k))
        (dyFun (modeAdvectTerm (xMode (φ t)) (xMode (θ t)) k l))|) ∧
    yInnerRe D (dyFun (xMode (θ t) k))
        (dyFun (modeAdvect (xMode (φ t)) (xMode (θ t)) k)) =
      ∑' l : ℤ, yInnerRe D (dyFun (xMode (θ t) k))
        (dyFun (modeAdvectTerm (xMode (φ t)) (xMode (θ t)) k l))
  yInnerRe_modeAdvect_ω : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 → ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
    Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm (xMode (φ t)) (xMode (ω t)) k l)|) ∧
    yInnerRe D ψ (modeAdvect (xMode (φ t)) (xMode (ω t)) k) =
      ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm (xMode (φ t)) (xMode (ω t)) k l)
  yInnerRe_dy_modeAdvect_ω : ∀ t ≥ 0, ∀ k : ℤ, k ≠ 0 →
    Summable (fun l : ℤ ↦
      |yInnerRe D (dyFun (xMode (ω t) k))
        (dyFun (modeAdvectTerm (xMode (φ t)) (xMode (ω t)) k l))|) ∧
    yInnerRe D (dyFun (xMode (ω t) k))
        (dyFun (modeAdvect (xMode (φ t)) (xMode (ω t)) k)) =
      ∑' l : ℤ, yInnerRe D (dyFun (xMode (ω t) k))
        (dyFun (modeAdvectTerm (xMode (φ t)) (xMode (ω t)) k l))
  continuousOn_zeroOmegaDissipation :
    ContinuousOn (fun τ ↦ zeroOmegaDissipation D ν (zeroModeReal (ω τ))) (Set.Ici 0)
  continuousOn_zeroThetaDissipation :
    ContinuousOn (fun τ ↦ zeroThetaDissipation D μ (zeroModeReal (θ τ))) (Set.Ici 0)
  continuousOn_unweighted_omegaDissipation :
    ContinuousOn
      (fun τ ↦ ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (xMode (ω τ) k.1) (xMode (φ τ) k.1))
      (Set.Ici 0)
  continuousOn_unweighted_thetaDissipation :
    ContinuousOn
      (fun τ ↦ ∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (xMode (θ τ) k.1))
      (Set.Ici 0)
  continuousOn_sup_u01 :
    ContinuousOn (fun τ ↦ ySupNorm D (zeroModeReal fun x y ↦ (u τ x y).1)) (Set.Ici 0)

end Papers.arxiv_2610_07598
