module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity

/-!
# Definitions for Linearized Periodic Travelling Water Waves with Constant Vorticity

Core definitions and definitional boundary lemmas for the physical and nondimensional governing
equations, linearized travelling-wave system, Fourier mode decomposition, dispersion relation,
critical layer, vorticity thresholds, dynamic pressure, and hydrodynamic pressure.

## Main declarations

- `SatisfiesPhysicalEulerVorticity`, `physicalPressureOfDynamic`, `SatisfiesNondimEuler`,
  `SatisfiesLinearizedTravellingWave`: physical, nondimensional, and linearized travelling-wave
  Euler water-wave systems with constant vorticity over a flat bed.
- `modeV`, `modeU`, `modePsi`, `modeP`, `modeH`: single-mode vertical velocity, horizontal
  velocity, stream function, dynamic pressure, and free-surface elevation.
- `dispersionPoly`, `dispersionBranchPlus`, `dispersionBranchMinus`, `nondimSpeedPlus`,
  `nondimSpeedMinus`: dispersion relation polynomial and fast/slow wave-speed branches.
- `principalAmplitude`, `principalSurfaceWave`, `principalDynPressure`: principal unit-period
  wave amplitude, surface profile, and dynamic pressure.
- `periodicityBox`, `criticalLevel`, `stationaryVorticitySq`, `bedSurfaceVorticitySq`,
  `zeroHorizontalGradFunc`, `criticalVsCrestThreshold`, `hydrodynamicPressure`: periodicity
  rectangle, critical layer depth, vorticity thresholds, horizontal-derivative root function,
  and total hydrodynamic pressure.

## Source correspondence

- `\label{mc0}`, `\label{ee0}`, `\label{vort0}`, `\label{bcb0}`, `\label{bcs0}`, `\label{bcp0}`:
  `SatisfiesPhysicalEulerVorticity`.
- `\label{pn}`: `physicalPressureOfDynamic`.
- `\label{gend}`: `SatisfiesNondimEuler`.
- `\label{lint}`: `SatisfiesLinearizedTravellingWave`.
- `\label{vnd}`, `\label{und}`, `\label{sli}`, `\label{dpl}`, `\label{h1}`: `modeV`, `modeU`,
  `modePsi`, `modeP`, `modeH`.
- `\label{eqfc1}`, `\label{eqfc2}`, `\label{fw}`, `\label{sws}`, `\label{wa}`: `dispersionPoly`,
  `dispersionBranchPlus`, `dispersionBranchMinus`, `nondimSpeedPlus`, `nondimSpeedMinus`.
- `\label{lw}`, `\label{A}`, `\label{edpl}`: `principalAmplitude`, `principalSurfaceWave`,
  `principalDynPressure`.
- `\label{perb}`, `\label{crl0}`, `\label{block}`, `\label{bol}`, `\label{y+}`, `\label{dec2}`,
  `\label{hydp}`: `periodicityBox`, `criticalLevel`, `stationaryVorticitySq`,
  `bedSurfaceVorticitySq`, `zeroHorizontalGradFunc`, `criticalVsCrestThreshold`,
  `hydrodynamicPressure`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

/-- Free-boundary two-dimensional Euler equations in physical variables `(X, Y, T)` for a
wave-current interaction `(U(X,Y,T) + Ω(Y+d), V(X,Y,T))` with constant vorticity `Ω` over a flat
rigid bed `Y = -d` and free surface `Y = η(X, T)`. -/
def SatisfiesPhysicalEulerVorticity (d g ρ P_atm Ω : ℝ) (η : ℝ → ℝ → ℝ)
    (U V P : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ X Y T, -d < Y → Y < η X T →
    curriedDiv2D (fun X' Y' ↦ U X' Y' T) (fun X' Y' ↦ V X' Y' T) X Y = 0) ∧
  (∀ X Y T, -d < Y → Y < η X T →
    deriv (fun T' ↦ U X Y T') T +
      (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ U X' Y' T) X Y +
      V X Y T * (Ω + curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y) =
      -(1 / ρ) * curriedPartialX (fun X' Y' ↦ P X' Y' T) X Y) ∧
  (∀ X Y T, -d < Y → Y < η X T →
    deriv (fun T' ↦ V X Y T') T +
      (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y +
      V X Y T * curriedPartialY (fun X' Y' ↦ V X' Y' T) X Y =
      -(1 / ρ) * curriedPartialY (fun X' Y' ↦ P X' Y' T) X Y - g) ∧
  (∀ X Y T, -d < Y → Y < η X T →
    curriedPartialY (fun X' Y' ↦ U X' Y' T + Ω * (Y' + d)) X Y -
      curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = Ω) ∧
  (∀ X T, V X (-d) T = 0) ∧
  (∀ X T, V X (η X T) T =
    deriv (fun T' ↦ η X T') T +
      (Ω * (η X T + d) + U X (η X T) T) * deriv (fun X' ↦ η X' T) X) ∧
  (∀ X T, P X (η X T) T = P_atm)

lemma satisfiesPhysicalEulerVorticity_def (d g ρ P_atm Ω : ℝ) (η : ℝ → ℝ → ℝ)
    (U V P : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesPhysicalEulerVorticity d g ρ P_atm Ω η U V P ↔
      (∀ X Y T, -d < Y → Y < η X T →
        curriedDiv2D (fun X' Y' ↦ U X' Y' T) (fun X' Y' ↦ V X' Y' T) X Y = 0) ∧
      (∀ X Y T, -d < Y → Y < η X T →
        deriv (fun T' ↦ U X Y T') T +
          (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ U X' Y' T) X Y +
          V X Y T * (Ω + curriedPartialY (fun X' Y' ↦ U X' Y' T) X Y) =
          -(1 / ρ) * curriedPartialX (fun X' Y' ↦ P X' Y' T) X Y) ∧
      (∀ X Y T, -d < Y → Y < η X T →
        deriv (fun T' ↦ V X Y T') T +
          (Ω * (Y + d) + U X Y T) * curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y +
          V X Y T * curriedPartialY (fun X' Y' ↦ V X' Y' T) X Y =
          -(1 / ρ) * curriedPartialY (fun X' Y' ↦ P X' Y' T) X Y - g) ∧
      (∀ X Y T, -d < Y → Y < η X T →
        curriedPartialY (fun X' Y' ↦ U X' Y' T + Ω * (Y' + d)) X Y -
          curriedPartialX (fun X' Y' ↦ V X' Y' T) X Y = Ω) ∧
      (∀ X T, V X (-d) T = 0) ∧
      (∀ X T, V X (η X T) T =
        deriv (fun T' ↦ η X T') T +
          (Ω * (η X T + d) + U X (η X T) T) * deriv (fun X' ↦ η X' T) X) ∧
      (∀ X T, P X (η X T) T = P_atm) :=
  Iff.rfl

/-- Physical pressure `P(X, Y, T) = P_atm - ρ g Y + ρ g d p_dyn(X, Y, T)` decomposed into
hydrostatic and nondimensional dynamic contributions. -/
def physicalPressureOfDynamic (ρ g d P_atm : ℝ) (p_dyn : ℝ → ℝ → ℝ → ℝ)
    (X Y T : ℝ) : ℝ :=
  P_atm - ρ * g * Y + ρ * g * d * p_dyn X Y T

lemma physicalPressureOfDynamic_def (ρ g d P_atm : ℝ) (p_dyn : ℝ → ℝ → ℝ → ℝ) :
    physicalPressureOfDynamic ρ g d P_atm p_dyn =
      fun X Y T ↦ P_atm - ρ * g * Y + ρ * g * d * p_dyn X Y T :=
  rfl

@[simp]
lemma physicalPressureOfDynamic_apply (ρ g d P_atm : ℝ) (p_dyn : ℝ → ℝ → ℝ → ℝ)
    (X Y T : ℝ) :
    physicalPressureOfDynamic ρ g d P_atm p_dyn X Y T =
      P_atm - ρ * g * Y + ρ * g * d * p_dyn X Y T :=
  rfl

/-- Nondimensional free-boundary nonlinear Euler system with shallowness parameter `δ`,
amplitude parameter `ε`, and nondimensional vorticity `ω`. -/
def SatisfiesNondimEuler (δ ε ω : ℝ) (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y t, -1 < y → y < ε * h x t →
    curriedDiv2D (fun x' y' ↦ u x' y' t) (fun x' y' ↦ v x' y' t) x y = 0) ∧
  (∀ x y t, -1 < y → y < ε * h x t →
    deriv (fun t' ↦ u x y t') t +
      (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ u x' y' t) x y +
      v x y t * (ω + curriedPartialY (fun x' y' ↦ u x' y' t) x y) =
      -curriedPartialX (fun x' y' ↦ p x' y' t) x y) ∧
  (∀ x y t, -1 < y → y < ε * h x t →
    δ ^ 2 * (deriv (fun t' ↦ v x y t') t +
      (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ v x' y' t) x y +
      v x y t * curriedPartialY (fun x' y' ↦ v x' y' t) x y) =
      -curriedPartialY (fun x' y' ↦ p x' y' t) x y) ∧
  (∀ x t, v x (-1) t = 0) ∧
  (∀ x t, v x (ε * h x t) t =
    ε * (deriv (fun t' ↦ h x t') t +
      (u x (ε * h x t) t + ω * (1 + ε * h x t)) * deriv (fun x' ↦ h x' t) x)) ∧
  (∀ x t, p x (ε * h x t) t = ε * h x t) ∧
  (∀ x y t, -1 < y → y < ε * h x t →
    curriedPartialY (fun x' y' ↦ u x' y' t) x y =
      δ ^ 2 * curriedPartialX (fun x' y' ↦ v x' y' t) x y)

lemma satisfiesNondimEuler_def (δ ε ω : ℝ) (h : ℝ → ℝ → ℝ) (u v p : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesNondimEuler δ ε ω h u v p ↔
      (∀ x y t, -1 < y → y < ε * h x t →
        curriedDiv2D (fun x' y' ↦ u x' y' t) (fun x' y' ↦ v x' y' t) x y = 0) ∧
      (∀ x y t, -1 < y → y < ε * h x t →
        deriv (fun t' ↦ u x y t') t +
          (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ u x' y' t) x y +
          v x y t * (ω + curriedPartialY (fun x' y' ↦ u x' y' t) x y) =
          -curriedPartialX (fun x' y' ↦ p x' y' t) x y) ∧
      (∀ x y t, -1 < y → y < ε * h x t →
        δ ^ 2 * (deriv (fun t' ↦ v x y t') t +
          (u x y t + ω * (1 + y)) * curriedPartialX (fun x' y' ↦ v x' y' t) x y +
          v x y t * curriedPartialY (fun x' y' ↦ v x' y' t) x y) =
          -curriedPartialY (fun x' y' ↦ p x' y' t) x y) ∧
      (∀ x t, v x (-1) t = 0) ∧
      (∀ x t, v x (ε * h x t) t =
        ε * (deriv (fun t' ↦ h x t') t +
          (u x (ε * h x t) t + ω * (1 + ε * h x t)) * deriv (fun x' ↦ h x' t) x)) ∧
      (∀ x t, p x (ε * h x t) t = ε * h x t) ∧
      (∀ x y t, -1 < y → y < ε * h x t →
        curriedPartialY (fun x' y' ↦ u x' y' t) x y =
          δ ^ 2 * curriedPartialX (fun x' y' ↦ v x' y' t) x y) :=
  Iff.rfl

/-- Linearized travelling-wave Euler system on `-1 < y < 0` in a frame moving at speed `ĉ`. -/
def SatisfiesLinearizedTravellingWave (δ ω cHat : ℝ) (h : ℝ → ℝ)
    (uHat vHat pHat : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, -1 < y → y < 0 → curriedDiv2D uHat vHat x y = 0) ∧
  (∀ x y, -1 < y → y < 0 →
    (cHat - ω * (1 + y)) * curriedPartialX uHat x y - ω * vHat x y =
      curriedPartialX pHat x y) ∧
  (∀ x y, -1 < y → y < 0 →
    (cHat - ω * (1 + y)) * δ ^ 2 * curriedPartialX vHat x y = curriedPartialY pHat x y) ∧
  (∀ x, vHat x (-1) = 0) ∧
  (∀ x, vHat x 0 = (ω - cHat) * deriv h x) ∧
  (∀ x, pHat x 0 = h x) ∧
  (∀ x y, -1 < y → y < 0 → curriedPartialY uHat x y = δ ^ 2 * curriedPartialX vHat x y)

lemma satisfiesLinearizedTravellingWave_def (δ ω cHat : ℝ) (h : ℝ → ℝ)
    (uHat vHat pHat : ℝ → ℝ → ℝ) :
    SatisfiesLinearizedTravellingWave δ ω cHat h uHat vHat pHat ↔
      (∀ x y, -1 < y → y < 0 → curriedDiv2D uHat vHat x y = 0) ∧
      (∀ x y, -1 < y → y < 0 →
        (cHat - ω * (1 + y)) * curriedPartialX uHat x y - ω * vHat x y =
          curriedPartialX pHat x y) ∧
      (∀ x y, -1 < y → y < 0 →
        (cHat - ω * (1 + y)) * δ ^ 2 * curriedPartialX vHat x y = curriedPartialY pHat x y) ∧
      (∀ x, vHat x (-1) = 0) ∧
      (∀ x, vHat x 0 = (ω - cHat) * deriv h x) ∧
      (∀ x, pHat x 0 = h x) ∧
      (∀ x y, -1 < y → y < 0 → curriedPartialY uHat x y = δ ^ 2 * curriedPartialX vHat x y) :=
  Iff.rfl

/-- `k`-th Fourier mode of the linearized vertical velocity `v̂(x, y)`. -/
def modeV (δ : ℝ) (k : ℕ) (γ x y : ℝ) : ℝ :=
  γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x)

lemma modeV_def (δ : ℝ) (k : ℕ) (γ : ℝ) :
    modeV δ k γ = fun x y ↦
      γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x) :=
  rfl

@[simp]
lemma modeV_apply (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    modeV δ k γ x y =
      γ * Real.sinh (2 * Real.pi * k * δ * (y + 1)) * Real.cos (2 * Real.pi * k * x) :=
  rfl

/-- `k`-th Fourier mode of the linearized horizontal velocity `û(x, y)`. -/
def modeU (δ : ℝ) (k : ℕ) (γ x y : ℝ) : ℝ :=
  -δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x)

lemma modeU_def (δ : ℝ) (k : ℕ) (γ : ℝ) :
    modeU δ k γ = fun x y ↦
      -δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x) :=
  rfl

@[simp]
lemma modeU_apply (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    modeU δ k γ x y =
      -δ * γ * Real.cosh (2 * Real.pi * k * δ * (y + 1)) * Real.sin (2 * Real.pi * k * x) :=
  rfl

/-- `k`-th Fourier mode of the linearized stream function `ψ̂(x, y)`. -/
def modePsi (δ : ℝ) (k : ℕ) (γ x y : ℝ) : ℝ :=
  -(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
    Real.sin (2 * Real.pi * k * x)

lemma modePsi_def (δ : ℝ) (k : ℕ) (γ : ℝ) :
    modePsi δ k γ = fun x y ↦
      -(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x) :=
  rfl

@[simp]
lemma modePsi_apply (δ : ℝ) (k : ℕ) (γ x y : ℝ) :
    modePsi δ k γ x y =
      -(γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ * (y + 1)) *
        Real.sin (2 * Real.pi * k * x) :=
  rfl

/-- `k`-th Fourier mode of the linearized dynamic pressure `p̂(x, y)` (with zero surface mean). -/
def modeP (δ ω cHat : ℝ) (k : ℕ) (γ x y : ℝ) : ℝ :=
  (cHat - ω * (1 + y)) * modeU δ k γ x y + ω * modePsi δ k γ x y

lemma modeP_def (δ ω cHat : ℝ) (k : ℕ) (γ : ℝ) :
    modeP δ ω cHat k γ = fun x y ↦
      (cHat - ω * (1 + y)) * modeU δ k γ x y + ω * modePsi δ k γ x y :=
  rfl

@[simp]
lemma modeP_apply (δ ω cHat : ℝ) (k : ℕ) (γ x y : ℝ) :
    modeP δ ω cHat k γ x y =
      (cHat - ω * (1 + y)) * modeU δ k γ x y + ω * modePsi δ k γ x y :=
  rfl

/-- `k`-th Fourier mode of the free-surface profile `h(x)`. -/
def modeH (δ ω cHat : ℝ) (k : ℕ) (γ x : ℝ) : ℝ :=
  -δ * (cHat - ω) * γ * Real.cosh (2 * Real.pi * k * δ) * Real.sin (2 * Real.pi * k * x) -
    ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ) *
      Real.sin (2 * Real.pi * k * x)

lemma modeH_def (δ ω cHat : ℝ) (k : ℕ) (γ : ℝ) :
    modeH δ ω cHat k γ = fun x ↦
      -δ * (cHat - ω) * γ * Real.cosh (2 * Real.pi * k * δ) * Real.sin (2 * Real.pi * k * x) -
        ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ) *
          Real.sin (2 * Real.pi * k * x) :=
  rfl

@[simp]
lemma modeH_apply (δ ω cHat : ℝ) (k : ℕ) (γ x : ℝ) :
    modeH δ ω cHat k γ x =
      -δ * (cHat - ω) * γ * Real.cosh (2 * Real.pi * k * δ) * Real.sin (2 * Real.pi * k * x) -
        ω * (γ / (2 * Real.pi * k)) * Real.sinh (2 * Real.pi * k * δ) *
          Real.sin (2 * Real.pi * k * x) :=
  rfl

/-- Quadratic dispersion polynomial in `w = ĉ - ω` for wavenumber `k ≥ 1`. -/
def dispersionPoly (δ ω : ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  w ^ 2 + (ω * Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)) * w -
    Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)

lemma dispersionPoly_def (δ ω : ℝ) (k : ℕ) :
    dispersionPoly δ ω k = fun w ↦
      w ^ 2 + (ω * Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)) * w -
        Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ) :=
  rfl

@[simp]
lemma dispersionPoly_apply (δ ω : ℝ) (k : ℕ) (w : ℝ) :
    dispersionPoly δ ω k w =
      w ^ 2 + (ω * Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ)) * w -
        Real.tanh (2 * Real.pi * k * δ) / (2 * Real.pi * k * δ) :=
  rfl

/-- Positive root branch `S_+(s) = -(ω s)/2 + √((ω s)^2 / 4 + s)` of the dispersion relation. -/
def dispersionBranchPlus (s ω : ℝ) : ℝ :=
  -(ω * s) / 2 + Real.sqrt ((ω * s) ^ 2 / 4 + s)

lemma dispersionBranchPlus_def (s ω : ℝ) :
    dispersionBranchPlus s ω = -(ω * s) / 2 + Real.sqrt ((ω * s) ^ 2 / 4 + s) :=
  rfl

/-- Negative root branch `S_-(s) = -(ω s)/2 - √((ω s)^2 / 4 + s)` of the dispersion relation. -/
def dispersionBranchMinus (s ω : ℝ) : ℝ :=
  -(ω * s) / 2 - Real.sqrt ((ω * s) ^ 2 / 4 + s)

lemma dispersionBranchMinus_def (s ω : ℝ) :
    dispersionBranchMinus s ω = -(ω * s) / 2 - Real.sqrt ((ω * s) ^ 2 / 4 + s) :=
  rfl

/-- Nondimensional wave speed `ĉ_+` corresponding to the `+` sign in the `k = 1` dispersion
relation. -/
def nondimSpeedPlus (δ ω : ℝ) : ℝ :=
  ω + dispersionBranchPlus (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ω

lemma nondimSpeedPlus_def (δ ω : ℝ) :
    nondimSpeedPlus δ ω =
      ω + dispersionBranchPlus (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ω :=
  rfl

/-- Nondimensional wave speed `ĉ_-` corresponding to the `-` sign in the `k = 1` dispersion
relation. -/
def nondimSpeedMinus (δ ω : ℝ) : ℝ :=
  ω + dispersionBranchMinus (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ω

lemma nondimSpeedMinus_def (δ ω : ℝ) :
    nondimSpeedMinus δ ω =
      ω + dispersionBranchMinus (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ω :=
  rfl

/-- Surface-wave amplitude `A` of the principal (`k = 1`) unit-period solution. -/
def principalAmplitude (δ ω cHat γ₁ : ℝ) : ℝ :=
  -γ₁ * δ * ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ))

lemma principalAmplitude_def (δ ω cHat γ₁ : ℝ) :
    principalAmplitude δ ω cHat γ₁ =
      -γ₁ * δ * ((cHat - ω) * Real.cosh (2 * Real.pi * δ) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ)) :=
  rfl

/-- Principal unit-period free-surface profile `h(x) = A sin(2π x)`. -/
def principalSurfaceWave (δ ω cHat γ₁ x : ℝ) : ℝ :=
  principalAmplitude δ ω cHat γ₁ * Real.sin (2 * Real.pi * x)

lemma principalSurfaceWave_def (δ ω cHat γ₁ : ℝ) :
    principalSurfaceWave δ ω cHat γ₁ = fun x ↦
      principalAmplitude δ ω cHat γ₁ * Real.sin (2 * Real.pi * x) :=
  rfl

@[simp]
lemma principalSurfaceWave_apply (δ ω cHat γ₁ x : ℝ) :
    principalSurfaceWave δ ω cHat γ₁ x =
      principalAmplitude δ ω cHat γ₁ * Real.sin (2 * Real.pi * x) :=
  rfl

/-- Principal unit-period dynamic pressure `p̂(x, y)`. -/
def principalDynPressure (δ ω cHat γ₁ x y : ℝ) : ℝ :=
  -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) *
    Real.sin (2 * Real.pi * x)

lemma principalDynPressure_def (δ ω cHat γ₁ : ℝ) :
    principalDynPressure δ ω cHat γ₁ = fun x y ↦
      -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) *
        Real.sin (2 * Real.pi * x) :=
  rfl

@[simp]
lemma principalDynPressure_apply (δ ω cHat γ₁ x y : ℝ) :
    principalDynPressure δ ω cHat γ₁ x y =
      -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
        (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1))) *
        Real.sin (2 * Real.pi * x) :=
  rfl

/-- Half-wavelength periodicity rectangle `[-1/4, 1/4] × [-1, 0]` between trough and crest. -/
def periodicityBox : Set (ℝ × ℝ) :=
  Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0

lemma periodicityBox_def :
    periodicityBox = Set.Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Set.Icc (-1 : ℝ) 0 :=
  rfl

@[simp]
lemma mem_periodicityBox {q : ℝ × ℝ} :
    q ∈ periodicityBox ↔ (-1 / 4 : ℝ) ≤ q.1 ∧ q.1 ≤ 1 / 4 ∧ (-1 : ℝ) ≤ q.2 ∧ q.2 ≤ 0 := by
  rw [periodicityBox_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- Nondimensional critical level `y₀ = (ĉ - ω) / ω` where `ĉ - ω(1 + y) = 0`. -/
def criticalLevel (ω cHat : ℝ) : ℝ :=
  (cHat - ω) / ω

lemma criticalLevel_def (ω cHat : ℝ) :
    criticalLevel ω cHat = (cHat - ω) / ω :=
  rfl

/-- Critical squared vorticity `tanh(2π δ) / (2π δ - tanh(2π δ))` for stationary waves (`ĉ = 0`). -/
def stationaryVorticitySq (δ : ℝ) : ℝ :=
  Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ - Real.tanh (2 * Real.pi * δ))

lemma stationaryVorticitySq_def (δ : ℝ) :
    stationaryVorticitySq δ =
      Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ - Real.tanh (2 * Real.pi * δ)) :=
  rfl

/-- Squared vorticity threshold separating bed-dominated and surface-dominated dynamic pressure
extrema on the boundary `y ∈ {-1, 0}`. -/
def bedSurfaceVorticitySq (δ : ℝ) : ℝ :=
  (Real.cosh (2 * Real.pi * δ) + 1) ^ 2 *
    (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) /
    (1 + (Real.cosh (2 * Real.pi * δ) - 1) *
      (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) -
      Real.cosh (2 * Real.pi * δ) *
        (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ^ 2)

lemma bedSurfaceVorticitySq_def (δ : ℝ) :
    bedSurfaceVorticitySq δ =
      (Real.cosh (2 * Real.pi * δ) + 1) ^ 2 *
        (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) /
        (1 + (Real.cosh (2 * Real.pi * δ) - 1) *
          (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) -
          Real.cosh (2 * Real.pi * δ) *
            (Real.tanh (2 * Real.pi * δ) / (2 * Real.pi * δ)) ^ 2) :=
  rfl

/-- Depth-profile function whose unique root `y_+ ∈ (y₀, 0)` marks the sign change of `p̂_x`
(and `P_x`) in the flow-reversal regime. -/
def zeroHorizontalGradFunc (δ ω cHat y : ℝ) : ℝ :=
  ω * (1 + y) - cHat - (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (1 + y))

lemma zeroHorizontalGradFunc_def (δ ω cHat : ℝ) :
    zeroHorizontalGradFunc δ ω cHat = fun y ↦
      ω * (1 + y) - cHat - (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (1 + y)) :=
  rfl

@[simp]
lemma zeroHorizontalGradFunc_apply (δ ω cHat y : ℝ) :
    zeroHorizontalGradFunc δ ω cHat y =
      ω * (1 + y) - cHat - (ω / (2 * Real.pi * δ)) * Real.tanh (2 * Real.pi * δ * (1 + y)) :=
  rfl

/-- Vorticity threshold `π δ sinh(4π δ) / (sinh(2π δ(y₀ + 1)) (sinh(2π δ) + sinh(2π δ(y₀ + 1))))`
comparing dynamic pressure at the wave crest `(1/4, 0)` against the critical level `(-1/4, y₀)`. -/
def criticalVsCrestThreshold (δ y₀ : ℝ) : ℝ :=
  Real.pi * δ * Real.sinh (4 * Real.pi * δ) /
    (Real.sinh (2 * Real.pi * δ * (y₀ + 1)) *
      (Real.sinh (2 * Real.pi * δ) + Real.sinh (2 * Real.pi * δ * (y₀ + 1))))

lemma criticalVsCrestThreshold_def (δ y₀ : ℝ) :
    criticalVsCrestThreshold δ y₀ =
      Real.pi * δ * Real.sinh (4 * Real.pi * δ) /
        (Real.sinh (2 * Real.pi * δ * (y₀ + 1)) *
          (Real.sinh (2 * Real.pi * δ) + Real.sinh (2 * Real.pi * δ * (y₀ + 1)))) :=
  rfl

/-- Total (hydrodynamic) pressure `P(x, y) = P_atm - ρ g d y + ε ρ g d p̂(x, y)` in physical
units beneath a principal-period linearized travelling wave. -/
def hydrodynamicPressure (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) : ℝ :=
  P_atm - ρ * g * d * y + ε * ρ * g * d * principalDynPressure δ ω cHat γ₁ x y

lemma hydrodynamicPressure_def (P_atm ρ g d ε δ ω cHat γ₁ : ℝ) :
    hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ = fun x y ↦
      P_atm - ρ * g * d * y + ε * ρ * g * d * principalDynPressure δ ω cHat γ₁ x y :=
  rfl

@[simp]
lemma hydrodynamicPressure_apply (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) :
    hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y =
      P_atm - ρ * g * d * y + ε * ρ * g * d * principalDynPressure δ ω cHat γ₁ x y :=
  rfl

end Papers.arxiv_2602_21077
