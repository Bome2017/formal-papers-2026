module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia L. Celora, Marjorie Watts, Carles
   Falcó, Mohit P. Dalwadi, "A nonlinear theory for chemotactic fronts of mixed populations",
   arXiv:2606.17891 (v2), https://arxiv.org/abs/2606.17891. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Core Definitions for Chemotactic Fronts of Mixed Consumer–Sensor Populations

This module defines the PDE and travelling-wave ODE systems, scaling quantities, asymptotic
reduced equations, and colocalisation metrics studied in
*A nonlinear theory for chemotactic fronts of mixed populations* (`arXiv:2606.17891v2`).

## Main declarations

- `waveSpeed`, `diffusivityRatio`, `alphaS`, `innerWidthScale`, `decayRateQ`,
  `decayRateQSharp`: travelling-wave velocity, relative diffusivity, back-of-wave linearization
  rate, boundary-layer thickness, and sensor decay-length ratios.
- `ChemoAttractantPDE`, `ChemoTransportPDE`, `BurgersSignalPDE`, `NondimChemoPDE`: dimensional
  Keller–Segel, Cole–Hopf viscous Burgers, and nondimensionalised 1D PDE systems.
- `ConservativeTWSystem`, `TravellingWaveODE`, `DiffusiveLeadingODE`, `OuterSharpODE`,
  `InnerSharpODE`, `InnerLeadingODE`, `InnerScalarODE`: travelling-wave and matched-asymptotic
  ODE systems.
- `colocMass`, `colocMean`, `colocVar`: general spatial-density colocalisation mean and variance.
- `sensorDensityRhoA`, `colocMeanA`, `colocVarA`, `optimalKappaA`, `sensorKernelB`, `colocMeanB`,
  `colocVarB`, `tailMassBehind`, `tailMassAheadC`, `colocBernoulliC`, `tailMassAheadD`,
  `colocBernoulliD`: sublimit sensor profiles and closed-form colocalisation metrics across
  asymptotic regimes A–D.

## Source correspondence

- Compiled source `apssamp.tex` (`arXiv:2606.17891v2`):
  - Section 1 (`eq:time-dependent problem_a`, `eq:velocity`, `eq:time-dependent problem`,
    `eq:travelling_wave_population`), Appendix A (`eq:scalings`, `sys:nondimensional`, `sys: TW 1`,
    `sys:fitting`), Appendix B (`eq:expression alphaS`), Appendix C (`sys:asymptotics`,
    `limitI:dS`, `eq:leading-order front`, `sys:blayer`, `sys:blayer leading-order`,
    `sys:single ODE BL leading-order`), Appendix D (`eq: definition colocalisation metrics`,
    `expression mixing metrics small chi limit`, `limit A optimal`, `eq:sensor distribution canosa`,
    `canosa moments`, `mixingC`, `eq:mixing D`).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2606_17891

/-! ### Non-dimensional parameters and wave scales -/

/-- Travelling-wave speed `v = √(ρ† * r_ρ * χ̃_ρ² / (D_a + χ̃_ρ))` at the back of the wave. -/
def waveSpeed (dA rRho chiRhoDim rhoBack : ℝ) : ℝ :=
  Real.sqrt (rhoBack * rRho * chiRhoDim ^ 2 / (dA + chiRhoDim))

@[simp]
theorem waveSpeed_apply (dA rRho chiRhoDim rhoBack : ℝ) :
    waveSpeed dA rRho chiRhoDim rhoBack =
      Real.sqrt (rhoBack * rRho * chiRhoDim ^ 2 / (dA + chiRhoDim)) := by rfl

theorem waveSpeed_def :
    waveSpeed = fun dA rRho chiRhoDim rhoBack ↦
      Real.sqrt (rhoBack * rRho * chiRhoDim ^ 2 / (dA + chiRhoDim)) := by rfl

/-- Positivity of `waveSpeed` when all physical parameters are positive. -/
theorem waveSpeed_pos {dA rRho chiRhoDim rhoBack : ℝ}
    (hdA : 0 < dA) (hr : 0 < rRho) (hchi : 0 < chiRhoDim) (hrho : 0 < rhoBack) :
    0 < waveSpeed dA rRho chiRhoDim rhoBack := by
  rw [waveSpeed_apply]
  exact Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos hrho hr) (sq_pos_of_pos hchi))
    (add_pos hdA hchi))

/-- Squared travelling-wave speed identity `v² = ρ† * r_ρ * χ̃_ρ² / (D_a + χ̃_ρ)`. -/
theorem waveSpeed_sq {dA rRho chiRhoDim rhoBack : ℝ}
    (hdA : 0 ≤ dA) (hr : 0 ≤ rRho) (hchi : 0 ≤ chiRhoDim) (hrho : 0 ≤ rhoBack) :
    waveSpeed dA rRho chiRhoDim rhoBack ^ 2 =
      rhoBack * rRho * chiRhoDim ^ 2 / (dA + chiRhoDim) := by
  rw [waveSpeed_apply]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg hrho hr) (sq_nonneg _))
    (add_nonneg hdA hchi))

/-- Relative cell diffusivity ratio `ν = D_η / D_ρ`. -/
def diffusivityRatio (dEta dRho : ℝ) : ℝ := dEta / dRho

@[simp]
theorem diffusivityRatio_apply (dEta dRho : ℝ) :
    diffusivityRatio dEta dRho = dEta / dRho := by rfl

theorem diffusivityRatio_def : diffusivityRatio = fun dEta dRho ↦ dEta / dRho := by rfl

/-- Positivity of the relative diffusivity ratio `ν = D_η / D_ρ` for positive diffusivities. -/
theorem diffusivityRatio_pos {dEta dRho : ℝ} (hdEta : 0 < dEta) (hdRho : 0 < dRho) :
    0 < diffusivityRatio dEta dRho :=
  div_pos hdEta hdRho

/-- Unstable linearization decay exponent `α_S` near the rear steady state `(ρ, S) = (1, 1)`. -/
def alphaS (chiRho dRho : ℝ) : ℝ :=
  -dRho * ((1 + chiRho / 2) / chiRho -
    Real.sqrt (((1 + chiRho / 2) / chiRho) ^ 2 + (1 + chiRho) / (chiRho * dRho)))

@[simp]
theorem alphaS_apply (chiRho dRho : ℝ) :
    alphaS chiRho dRho = -dRho * ((1 + chiRho / 2) / chiRho -
      Real.sqrt (((1 + chiRho / 2) / chiRho) ^ 2 + (1 + chiRho) / (chiRho * dRho))) := by rfl

theorem alphaS_def :
    alphaS = fun chiRho dRho ↦ -dRho * ((1 + chiRho / 2) / chiRho -
      Real.sqrt (((1 + chiRho / 2) / chiRho) ^ 2 + (1 + chiRho) / (chiRho * dRho))) := by rfl

/-- Boundary-layer width scaling `ε̃ = √(χ_ρ / (χ_ρ + 1) * D_ρ)` in the sharp-front regime. -/
def innerWidthScale (chiRho dRho : ℝ) : ℝ :=
  Real.sqrt (chiRho / (chiRho + 1) * dRho)

@[simp]
theorem innerWidthScale_apply (chiRho dRho : ℝ) :
    innerWidthScale chiRho dRho = Real.sqrt (chiRho / (chiRho + 1) * dRho) := by rfl

theorem innerWidthScale_def :
    innerWidthScale = fun chiRho dRho ↦ Real.sqrt (chiRho / (chiRho + 1) * dRho) := by rfl

/-- Positivity of the boundary-layer width `ε̃` when `0 < χ_ρ` and `0 < D_ρ`. -/
theorem innerWidthScale_pos {chiRho dRho : ℝ} (hchi : 0 < chiRho) (hdRho : 0 < dRho) :
    0 < innerWidthScale chiRho dRho := by
  rw [innerWidthScale_apply]
  exact Real.sqrt_pos.2 (mul_pos (div_pos hchi (by linarith)) hdRho)

/-- Sensor decay ratio `Q = ((κ - 1) / ν) * √(χ_ρ / D_ρ)` in Sublimit C (`ν = D_η / D_ρ`). -/
def decayRateQ (chiRho dRho dEta kappa : ℝ) : ℝ :=
  (kappa - 1) / (dEta / dRho) * Real.sqrt (chiRho / dRho)

@[simp]
theorem decayRateQ_apply (chiRho dRho dEta kappa : ℝ) :
    decayRateQ chiRho dRho dEta kappa =
      (kappa - 1) / (dEta / dRho) * Real.sqrt (chiRho / dRho) := by rfl

/-- Positivity of `decayRateQ` for `0 < χ_ρ`, `0 < D_ρ`, `0 < D_η`, and `1 < κ`. -/
theorem decayRateQ_pos {chiRho dRho dEta kappa : ℝ}
    (hchi : 0 < chiRho) (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    0 < decayRateQ chiRho dRho dEta kappa := by
  rw [decayRateQ_apply]
  exact mul_pos (div_pos (sub_pos.2 hkappa) (div_pos hdEta hdRho))
    (Real.sqrt_pos.2 (div_pos hchi hdRho))

/-- Sensor decay ratio `Q = (κ - 1) / (ν * √D_ρ)` in Sublimit D (`ν = D_η / D_ρ`). -/
def decayRateQSharp (dRho dEta kappa : ℝ) : ℝ :=
  (kappa - 1) / (dEta / dRho * Real.sqrt dRho)

@[simp]
theorem decayRateQSharp_apply (dRho dEta kappa : ℝ) :
    decayRateQSharp dRho dEta kappa = (kappa - 1) / (dEta / dRho * Real.sqrt dRho) := by rfl

/-- Positivity of `decayRateQSharp` for `0 < D_ρ`, `0 < D_η`, and `1 < κ`. -/
theorem decayRateQSharp_pos {dRho dEta kappa : ℝ}
    (hdRho : 0 < dRho) (hdEta : 0 < dEta) (hkappa : 1 < kappa) :
    0 < decayRateQSharp dRho dEta kappa := by
  rw [decayRateQSharp_apply]
  exact div_pos (sub_pos.2 hkappa) (mul_pos (div_pos hdEta hdRho) (Real.sqrt_pos.2 hdRho))

/-! ### PDE and travelling-wave ODE predicates -/

/-- Chemoattractant consumption-diffusion PDE `∂_t a = D_a ∂_{xx} a - r_ρ a ρ` in 1D. -/
def ChemoAttractantPDE (dA rRho : ℝ) (a ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, deriv (fun s ↦ a x s) t =
    dA * deriv (fun y ↦ deriv (fun u ↦ a u t) y) x - rRho * a x t * ρ x t

@[simp]
theorem chemoAttractantPDE_iff (dA rRho : ℝ) (a ρ : ℝ → ℝ → ℝ) :
    ChemoAttractantPDE dA rRho a ρ ↔
      ∀ x t : ℝ, deriv (fun s ↦ a x s) t =
        dA * deriv (fun y ↦ deriv (fun u ↦ a u t) y) x - rRho * a x t * ρ x t := Iff.rfl

/-- Chemotactic advection-diffusion PDE `∂_t φ = ∂_x(D_φ ∂_x φ - χ_φ S φ)` in 1D. -/
def ChemoTransportPDE (dPhi chiPhi : ℝ) (φ S : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, deriv (fun s ↦ φ x s) t =
    deriv (fun y ↦ dPhi * deriv (fun u ↦ φ u t) y - chiPhi * S y t * φ y t) x

@[simp]
theorem chemoTransportPDE_iff (dPhi chiPhi : ℝ) (φ S : ℝ → ℝ → ℝ) :
    ChemoTransportPDE dPhi chiPhi φ S ↔
      ∀ x t : ℝ, deriv (fun s ↦ φ x s) t =
        deriv (fun y ↦ dPhi * deriv (fun u ↦ φ u t) y - chiPhi * S y t * φ y t) x := Iff.rfl

/-- Forced viscous Burgers PDE `∂_t S = D_a ∂_x(∂_x S + S²) - r_ρ ∂_x ρ` for `S = ∂_x ln a`. -/
def BurgersSignalPDE (dA rRho : ℝ) (S ρ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, deriv (fun s ↦ S x s) t =
    dA * deriv (fun y ↦ deriv (fun u ↦ S u t) y + S y t ^ 2) x -
      rRho * deriv (fun y ↦ ρ y t) x

@[simp]
theorem burgersSignalPDE_iff (dA rRho : ℝ) (S ρ : ℝ → ℝ → ℝ) :
    BurgersSignalPDE dA rRho S ρ ↔
      ∀ x t : ℝ, deriv (fun s ↦ S x s) t =
        dA * deriv (fun y ↦ deriv (fun u ↦ S u t) y + S y t ^ 2) x -
          rRho * deriv (fun y ↦ ρ y t) x := Iff.rfl

/-- Nondimensional 1D sensor–consumer PDE system. -/
def NondimChemoPDE (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ → ℝ) : Prop :=
  ChemoTransportPDE dRho 1 ρ S ∧
    ChemoTransportPDE dEta kappa η S ∧
    ∀ x t : ℝ, deriv (fun s ↦ S x s) t =
      deriv (fun y ↦ deriv (fun u ↦ S u t) y + S y t ^ 2 / chiRho) x -
        (1 + chiRho) / chiRho * deriv (fun y ↦ ρ y t) x

@[simp]
theorem nondimChemoPDE_iff (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ → ℝ) :
    NondimChemoPDE chiRho dRho dEta kappa ρ η S ↔
      ChemoTransportPDE dRho 1 ρ S ∧
        ChemoTransportPDE dEta kappa η S ∧
        ∀ x t : ℝ, deriv (fun s ↦ S x s) t =
          deriv (fun y ↦ deriv (fun u ↦ S u t) y + S y t ^ 2 / chiRho) x -
            (1 + chiRho) / chiRho * deriv (fun y ↦ ρ y t) x := Iff.rfl

/-- Second-order conservative travelling-wave ODE system obtained under `z = x - t`. -/
def ConservativeTWSystem (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ) : Prop :=
  ∀ z : ℝ,
    deriv (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y) z = 0 ∧
      deriv (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y) z = 0 ∧
      deriv (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y - (1 + chiRho) / chiRho * ρ y) z = 0

@[simp]
theorem conservativeTWSystem_iff (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ) :
    ConservativeTWSystem chiRho dRho dEta kappa ρ η S ↔
      ∀ z : ℝ,
        deriv (fun y ↦ dRho * deriv ρ y + ρ y - S y * ρ y) z = 0 ∧
          deriv (fun y ↦ dEta * deriv η y + η y - kappa * S y * η y) z = 0 ∧
          deriv (fun y ↦ deriv S y + S y ^ 2 / chiRho + S y -
            (1 + chiRho) / chiRho * ρ y) z = 0 := Iff.rfl

/-- First-order travelling-wave ODE system `(D_ρ ρ' = ρ(S - 1), D_η η' = η(κ S - 1),
`χ_ρ S' = (1 + χ_ρ)ρ - S(S + χ_ρ))`. -/
def TravellingWaveODE (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ) : Prop :=
  ∀ z : ℝ,
    dRho * deriv ρ z = ρ z * (S z - 1) ∧
      dEta * deriv η z = η z * (kappa * S z - 1) ∧
      chiRho * deriv S z = (1 + chiRho) * ρ z - S z * (S z + chiRho)

@[simp]
theorem travellingWaveODE_iff (chiRho dRho dEta kappa : ℝ) (ρ η S : ℝ → ℝ) :
    TravellingWaveODE chiRho dRho dEta kappa ρ η S ↔
      ∀ z : ℝ,
        dRho * deriv ρ z = ρ z * (S z - 1) ∧
          dEta * deriv η z = η z * (kappa * S z - 1) ∧
          chiRho * deriv S z = (1 + chiRho) * ρ z - S z * (S z + chiRho) := Iff.rfl

/-- Leading-order diffusive-front ODE `S₀' = S₀(χ_ρ + S₀)(S₀ - 1) / (χ_ρ + 2 S₀)`. -/
def DiffusiveLeadingODE (chiRho : ℝ) (S₀ : ℝ → ℝ) : Prop :=
  ∀ Z : ℝ, deriv S₀ Z = S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) / (chiRho + 2 * S₀ Z)

@[simp]
theorem diffusiveLeadingODE_iff (chiRho : ℝ) (S₀ : ℝ → ℝ) :
    DiffusiveLeadingODE chiRho S₀ ↔
      ∀ Z : ℝ, deriv S₀ Z =
        S₀ Z * (chiRho + S₀ Z) * (S₀ Z - 1) / (chiRho + 2 * S₀ Z) := Iff.rfl

/-- Outer sharp-front leading-order ODE system `f₀' = 1 - S₀`, `S₀' = -S₀(1 + S₀ / χ_ρ)` on `s`. -/
def OuterSharpODE (chiRho : ℝ) (s : Set ℝ) (f₀ S₀ : ℝ → ℝ) : Prop :=
  ∀ z ∈ s, deriv f₀ z = 1 - S₀ z ∧ deriv S₀ z = -S₀ z * (1 + S₀ z / chiRho)

@[simp]
theorem outerSharpODE_iff (chiRho : ℝ) (s : Set ℝ) (f₀ S₀ : ℝ → ℝ) :
    OuterSharpODE chiRho s f₀ S₀ ↔
      ∀ z ∈ s, deriv f₀ z = 1 - S₀ z ∧ deriv S₀ z = -S₀ z * (1 + S₀ z / chiRho) := Iff.rfl

/-- Rescaled boundary-layer ODE system in the inner variable `u`. -/
def InnerSharpODE (chiRho eps : ℝ) (ρ Y : ℝ → ℝ) : Prop :=
  ∀ u : ℝ,
    deriv ρ u = -ρ u * Y u ∧
      (chiRho + 1) * deriv Y u =
        -(1 + chiRho) * (ρ u - 1 + eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u) -
          eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u *
            (1 - eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u)

@[simp]
theorem innerSharpODE_iff (chiRho eps : ℝ) (ρ Y : ℝ → ℝ) :
    InnerSharpODE chiRho eps ρ Y ↔
      ∀ u : ℝ,
        deriv ρ u = -ρ u * Y u ∧
          (chiRho + 1) * deriv Y u =
            -(1 + chiRho) * (ρ u - 1 + eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u) -
              eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u *
                (1 - eps * Real.sqrt ((chiRho + 1) / chiRho) * Y u) := Iff.rfl

/-- Leading-order boundary-layer ODE system `ρ₀' = -Y₀ ρ₀`, `Y₀' = -(ρ₀ - 1)`. -/
def InnerLeadingODE (ρ₀ Y₀ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, deriv ρ₀ u = -Y₀ u * ρ₀ u ∧ deriv Y₀ u = -(ρ₀ u - 1)

@[simp]
theorem innerLeadingODE_iff (ρ₀ Y₀ : ℝ → ℝ) :
    InnerLeadingODE ρ₀ Y₀ ↔
      ∀ u : ℝ, deriv ρ₀ u = -Y₀ u * ρ₀ u ∧ deriv Y₀ u = -(ρ₀ u - 1) := Iff.rfl

/-- Scalar reduction `ρ₀' = -√2 * ρ₀ * √(ρ₀ - 1 - ln ρ₀)` of the boundary-layer system. -/
def InnerScalarODE (ρ₀ : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, deriv ρ₀ u = -Real.sqrt 2 * ρ₀ u * Real.sqrt (ρ₀ u - 1 - Real.log (ρ₀ u))

@[simp]
theorem innerScalarODE_iff (ρ₀ : ℝ → ℝ) :
    InnerScalarODE ρ₀ ↔
      ∀ u : ℝ,
        deriv ρ₀ u = -Real.sqrt 2 * ρ₀ u * Real.sqrt (ρ₀ u - 1 - Real.log (ρ₀ u)) := Iff.rfl

/-! ### Colocalisation metrics and sublimit profiles -/

/-- Total sensor mass `∫₀¹ η(r) dr` with respect to consumer density `r ∈ (0, 1)`. -/
def colocMass (η : ℝ → ℝ) : ℝ := ∫ r in Ioo (0 : ℝ) 1, η r

theorem colocMass_def : colocMass = fun η ↦ ∫ r in Ioo (0 : ℝ) 1, η r := by rfl

@[simp]
theorem colocMass_apply (η : ℝ → ℝ) : colocMass η = ∫ r in Ioo (0 : ℝ) 1, η r := by rfl

/-- Colocalisation mean `μ̄ = (∫₀¹ η(r) dr)⁻¹ ∫₀¹ r η(r) dr`. -/
def colocMean (η : ℝ → ℝ) : ℝ :=
  (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, r * η r

theorem colocMean_def :
    colocMean = fun η ↦ (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, r * η r := by rfl

@[simp]
theorem colocMean_apply (η : ℝ → ℝ) :
    colocMean η = (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, r * η r := by rfl

/-- Colocalisation variance `σ² = (∫₀¹ η(r) dr)⁻¹ ∫₀¹ (r - μ̄)² η(r) dr`. -/
def colocVar (η : ℝ → ℝ) : ℝ :=
  (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, (r - colocMean η) ^ 2 * η r

theorem colocVar_def :
    colocVar = fun η ↦ (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, (r - colocMean η) ^ 2 * η r := by
  rfl

@[simp]
theorem colocVar_apply (η : ℝ → ℝ) :
    colocVar η = (colocMass η)⁻¹ * ∫ r in Ioo (0 : ℝ) 1, (r - colocMean η) ^ 2 * η r := by rfl

/-- Unnormalized Sublimit A sensor density as a function of consumer density `r = S² ∈ (0, 1)`. -/
def sensorDensityRhoA (nu kappa r : ℝ) : ℝ :=
  r ^ (1 / nu) * (1 - Real.sqrt r) ^ (2 * (kappa - 1) / nu)

@[simp]
theorem sensorDensityRhoA_apply (nu kappa r : ℝ) :
    sensorDensityRhoA nu kappa r =
      r ^ (1 / nu) * (1 - Real.sqrt r) ^ (2 * (kappa - 1) / nu) := by rfl

theorem sensorDensityRhoA_def :
    sensorDensityRhoA =
      fun nu kappa r ↦ r ^ (1 / nu) * (1 - Real.sqrt r) ^ (2 * (kappa - 1) / nu) := by rfl

/-- Closed-form Sublimit A colocalisation mean `μ̄_A(ν, κ)`. -/
def colocMeanA (nu kappa : ℝ) : ℝ :=
  2 * (1 + nu) * (2 + 3 * nu) / ((2 * kappa + 3 * nu) * (2 * kappa + 4 * nu))

@[simp]
theorem colocMeanA_apply (nu kappa : ℝ) :
    colocMeanA nu kappa =
      2 * (1 + nu) * (2 + 3 * nu) / ((2 * kappa + 3 * nu) * (2 * kappa + 4 * nu)) := by rfl

theorem colocMeanA_def :
    colocMeanA = fun nu kappa ↦
      2 * (1 + nu) * (2 + 3 * nu) / ((2 * kappa + 3 * nu) * (2 * kappa + 4 * nu)) := by rfl

/-- Closed-form Sublimit A colocalisation variance `σ²_A(ν, κ)`. -/
def colocVarA (nu kappa : ℝ) : ℝ :=
  nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
    (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) /
    ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) * (2 * kappa + 3 * nu) ^ 2 * (2 * kappa + 5 * nu))

@[simp]
theorem colocVarA_apply (nu kappa : ℝ) :
    colocVarA nu kappa =
      nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
        (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) /
        ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) *
          (2 * kappa + 3 * nu) ^ 2 * (2 * kappa + 5 * nu)) := by rfl

theorem colocVarA_def :
    colocVarA = fun nu kappa ↦
      nu * (nu + 1) * (3 * nu + 2) * (2 * kappa + nu - 2) *
        (7 * kappa * nu + 4 * kappa + 15 * nu ^ 2 + 9 * nu) /
        ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu) *
          (2 * kappa + 3 * nu) ^ 2 * (2 * kappa + 5 * nu)) := by rfl

/-- Critical chemotactic sensitivity ratio `κ*(ν)` solving `μ̄_A(ν, κ) = 1 / 2`. -/
def optimalKappaA (nu : ℝ) : ℝ :=
  -(7 * nu / 4) + (1 / 2) * Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu)

@[simp]
theorem optimalKappaA_apply (nu : ℝ) :
    optimalKappaA nu = -(7 * nu / 4) + (1 / 2) * Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu) := by
  rfl

theorem optimalKappaA_def :
    optimalKappaA =
      fun nu ↦ -(7 * nu / 4) + (1 / 2) * Real.sqrt (49 * nu ^ 2 / 4 + 8 + 20 * nu) := by rfl

/-- Unnormalized Sublimit B sensor density `[(1 - r)^(κ - 1) * r]^(1 / ν)` on `r ∈ (0, 1)`. -/
def sensorKernelB (nu kappa r : ℝ) : ℝ :=
  (1 - r) ^ ((kappa - 1) / nu) * r ^ (1 / nu)

@[simp]
theorem sensorKernelB_apply (nu kappa r : ℝ) :
    sensorKernelB nu kappa r = (1 - r) ^ ((kappa - 1) / nu) * r ^ (1 / nu) := by rfl

theorem sensorKernelB_def :
    sensorKernelB = fun nu kappa r ↦ (1 - r) ^ ((kappa - 1) / nu) * r ^ (1 / nu) := by rfl

/-- Closed-form Sublimit B colocalisation mean `μ̄_B(ν, κ) = (1 + ν) / (κ + 2 ν)`. -/
def colocMeanB (nu kappa : ℝ) : ℝ := (1 + nu) / (kappa + 2 * nu)

@[simp]
theorem colocMeanB_apply (nu kappa : ℝ) :
    colocMeanB nu kappa = (1 + nu) / (kappa + 2 * nu) := by rfl

theorem colocMeanB_def : colocMeanB = fun nu kappa ↦ (1 + nu) / (kappa + 2 * nu) := by rfl

/-- Closed-form Sublimit B colocalisation variance `σ²_B(ν, κ)`. -/
def colocVarB (nu kappa : ℝ) : ℝ :=
  nu * (1 + nu) * (nu + kappa - 1) / ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu))

@[simp]
theorem colocVarB_apply (nu kappa : ℝ) :
    colocVarB nu kappa =
      nu * (1 + nu) * (nu + kappa - 1) / ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) := by rfl

theorem colocVarB_def :
    colocVarB = fun nu kappa ↦
      nu * (1 + nu) * (nu + kappa - 1) / ((kappa + 2 * nu) ^ 2 * (kappa + 3 * nu)) := by rfl

/-- Rear sensor mass `I_- = ∫_{-∞}^0 exp((κ - 1) z / D_η) dz` in sharp-front regimes C and D. -/
def tailMassBehind (dEta kappa : ℝ) : ℝ :=
  ∫ z in Iio (0 : ℝ), Real.exp ((kappa - 1) * z / dEta)

@[simp]
theorem tailMassBehind_apply (dEta kappa : ℝ) :
    tailMassBehind dEta kappa = ∫ z in Iio (0 : ℝ), Real.exp ((kappa - 1) * z / dEta) := by rfl

/-- Leading-edge sensor mass `I_+` in Sublimit C. -/
def tailMassAheadC (chiRho dEta kappa : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta)

@[simp]
theorem tailMassAheadC_apply (chiRho dEta kappa : ℝ) :
    tailMassAheadC chiRho dEta kappa =
      ∫ z in Ioi (0 : ℝ), Real.exp (-z / dEta) * (1 + z / chiRho) ^ (chiRho * kappa / dEta) := by
  rfl

/-- Closed-form Sublimit C colocalisation metric `μ_C` via `Real.upperIncompleteGamma`. -/
def colocBernoulliC (chiRho dEta kappa : ℝ) : ℝ :=
  (1 + (kappa - 1) * (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) *
    Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta))⁻¹

@[simp]
theorem colocBernoulliC_apply (chiRho dEta kappa : ℝ) :
    colocBernoulliC chiRho dEta kappa =
      (1 + (kappa - 1) * (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) *
        Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta))⁻¹ := by rfl

theorem colocBernoulliC_def :
    colocBernoulliC = fun chiRho dEta kappa ↦
      (1 + (kappa - 1) * (Real.exp 1 * dEta ^ kappa / chiRho ^ kappa) ^ (chiRho / dEta) *
        Real.upperIncompleteGamma (kappa * chiRho / dEta + 1) (chiRho / dEta))⁻¹ := by rfl

/-- Leading-edge sensor mass `I_+` in Sublimit D. -/
def tailMassAheadD (dEta kappa : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta)

@[simp]
theorem tailMassAheadD_apply (dEta kappa : ℝ) :
    tailMassAheadD dEta kappa =
      ∫ z in Ioi (0 : ℝ), Real.exp (-(z - kappa * (1 - Real.exp (-z))) / dEta) := by rfl

/-- Closed-form Sublimit D colocalisation metric `μ_D` via `TauCeti.lowerIncompleteGamma`. -/
def colocBernoulliD (dEta kappa : ℝ) : ℝ :=
  (1 + (kappa - 1) / dEta * (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
    TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta))⁻¹

@[simp]
theorem colocBernoulliD_apply (dEta kappa : ℝ) :
    colocBernoulliD dEta kappa =
      (1 + (kappa - 1) / dEta * (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
        TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta))⁻¹ := by rfl

theorem colocBernoulliD_def :
    colocBernoulliD = fun dEta kappa ↦
      (1 + (kappa - 1) / dEta * (Real.exp kappa * dEta / kappa) ^ (1 / dEta) *
        TauCeti.lowerIncompleteGamma (1 / dEta) (kappa / dEta))⁻¹ := by rfl

end Papers.arxiv_2606_17891
