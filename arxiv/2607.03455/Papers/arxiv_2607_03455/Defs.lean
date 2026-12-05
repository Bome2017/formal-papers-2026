module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.MaxeyRiley
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Kinetic-Theory Phase Space Operators, Moments, and Anisotropy Definitions

Core definitions for the kinetic-theory phase-space JPDF `P(r, z, w, ω_∥, ω_z)`, conditional
moments and fluctuations, differential operators (`𝒟_i`, `ℳ_i`, `ℱ_i`), the unsteady and steady
master PDEs, regularity conditions, and the particle anisotropy metric and `η_C + η_F` decomposition
under standard Lean axioms.

## Source correspondence
- `main.tex` (`arXiv:2607.03455v1`), §2.1 & §3.2
  (lines 159–216, 462–468): JPDF normalization, unsteady full master PDE
  (`\eqref{conservation equation}`), marginal density, conditional averages, second-order structure
  functions, transport/coupling/flux operators, `paperMainMeanCouplingOp`, `particleAniso`,
  `anisoCorr`, `anisoFluxPrinted`, and `anisoFlux`.
- `appendix1.tex` (lines 6–142): slab-wise reduced master PDE,
  steady master PDE, and derived `meanCouplingOp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory Filter
open scoped Topology

/-! ### Velocity Coordinates and Genuine Calculus Operators -/

/-- Structure-function component index: longitudinal (`par`, `∥`) or vertical (`vert`, `z`). -/
inductive SFComp
  | par
  | vert
  deriving DecidableEq

/-- Reference-particle vertical velocity coordinate `w` on phase space `ℝ × ℝ × ℝ`. -/
def velW (ξ : ℝ × ℝ × ℝ) : ℝ := ξ.1

theorem velW_def : velW = fun ξ : ℝ × ℝ × ℝ ↦ ξ.1 := by rfl

@[simp]
theorem velW_apply (ξ : ℝ × ℝ × ℝ) : velW ξ = ξ.1 := by rfl

/-- Longitudinal relative velocity coordinate `ω_∥` on phase space `ℝ × ℝ × ℝ`. -/
def velPar (ξ : ℝ × ℝ × ℝ) : ℝ := ξ.2.1

theorem velPar_def : velPar = fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.1 := by rfl

@[simp]
theorem velPar_apply (ξ : ℝ × ℝ × ℝ) : velPar ξ = ξ.2.1 := by rfl

/-- Vertical relative velocity coordinate `ω_z` on phase space `ℝ × ℝ × ℝ`. -/
def velVert (ξ : ℝ × ℝ × ℝ) : ℝ := ξ.2.2

theorem velVert_def : velVert = fun ξ : ℝ × ℝ × ℝ ↦ ξ.2.2 := by rfl

@[simp]
theorem velVert_apply (ξ : ℝ × ℝ × ℝ) : velVert ξ = ξ.2.2 := by rfl

/-- Component-indexed relative velocity coordinate `ω_i` on `ℝ × ℝ × ℝ`. -/
def velComp (c : SFComp) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  match c with
  | .par => ξ.2.1
  | .vert => ξ.2.2

theorem velComp_def :
    velComp = fun c (ξ : ℝ × ℝ × ℝ) ↦
      match c with
      | .par => ξ.2.1
      | .vert => ξ.2.2 := by rfl

@[simp]
theorem velComp_par (ξ : ℝ × ℝ × ℝ) : velComp .par ξ = ξ.2.1 := by rfl

@[simp]
theorem velComp_vert (ξ : ℝ × ℝ × ℝ) : velComp .vert ξ = ξ.2.2 := by rfl

/-- Partial derivative `∂_r f(r, z)`. -/
def partialR (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  deriv (fun s ↦ f s z) r

theorem partialR_def :
    partialR = fun f r z ↦ deriv (fun s ↦ f s z) r := by rfl

@[simp]
theorem partialR_apply (f : ℝ → ℝ → ℝ) (r z : ℝ) :
    partialR f r z = deriv (fun s ↦ f s z) r := by rfl

/-- Partial derivative `∂_z f(r, z)`. -/
def partialZ (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  deriv (fun s ↦ f r s) z

theorem partialZ_def :
    partialZ = fun f r z ↦ deriv (fun s ↦ f r s) z := by rfl

@[simp]
theorem partialZ_apply (f : ℝ → ℝ → ℝ) (r z : ℝ) :
    partialZ f r z = deriv (fun s ↦ f r s) z := by rfl

/-- Cylindrical radial divergence operator `r⁻¹ ∂_r (r f(r, z))`. -/
def radialDiv (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  r⁻¹ * deriv (fun s ↦ s * f s z) r

theorem radialDiv_def :
    radialDiv = fun f r z ↦ r⁻¹ * deriv (fun s ↦ s * f s z) r := by rfl

@[simp]
theorem radialDiv_apply (f : ℝ → ℝ → ℝ) (r z : ℝ) :
    radialDiv f r z = r⁻¹ * deriv (fun s ↦ s * f s z) r := by rfl

/-- Velocity partial derivative `∂_w f(w, ω_∥, ω_z)` along `ξ.1`. -/
def partialW (f : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ f (t, ξ.2.1, ξ.2.2)) ξ.1

theorem partialW_def :
    partialW = fun f (ξ : ℝ × ℝ × ℝ) ↦ deriv (fun t ↦ f (t, ξ.2.1, ξ.2.2)) ξ.1 := by rfl

@[simp]
theorem partialW_apply (f : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ × ℝ × ℝ) :
    partialW f ξ = deriv (fun t ↦ f (t, ξ.2.1, ξ.2.2)) ξ.1 := by rfl

/-- Velocity partial derivative `∂_{ω_i} f(w, ω_∥, ω_z)` along `ξ.2.1` or `ξ.2.2`. -/
def partialVel (c : SFComp) (f : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  match c with
  | .par => deriv (fun t ↦ f (ξ.1, t, ξ.2.2)) ξ.2.1
  | .vert => deriv (fun t ↦ f (ξ.1, ξ.2.1, t)) ξ.2.2

theorem partialVel_def :
    partialVel = fun c f (ξ : ℝ × ℝ × ℝ) ↦
      match c with
      | .par => deriv (fun t ↦ f (ξ.1, t, ξ.2.2)) ξ.2.1
      | .vert => deriv (fun t ↦ f (ξ.1, ξ.2.1, t)) ξ.2.2 := by rfl

@[simp]
theorem partialVel_par (f : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ × ℝ × ℝ) :
    partialVel .par f ξ = deriv (fun t ↦ f (ξ.1, t, ξ.2.2)) ξ.2.1 := by rfl

@[simp]
theorem partialVel_vert (f : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ × ℝ × ℝ) :
    partialVel .vert f ξ = deriv (fun t ↦ f (ξ.1, ξ.2.1, t)) ξ.2.2 := by rfl

/-! ### Kinetic-Theory Moments and Structure Functions -/

/-- Marginal joint density `ϱ(r, z) = ∫_{ℝ³} P(r, z, ξ) dξ` (`appendix1.tex:26`). -/
def marginalDensity (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) : ℝ :=
  ∫ ξ : ℝ × ℝ × ℝ, P r z ξ

theorem marginalDensity_def :
    marginalDensity = fun P r z ↦ ∫ ξ : ℝ × ℝ × ℝ, P r z ξ := by rfl

@[simp]
theorem marginalDensity_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) :
    marginalDensity P r z = ∫ ξ : ℝ × ℝ × ℝ, P r z ξ := by rfl

/-- Conditioned expectation `⟨g⟩(r, z) = ϱ(r, z)⁻¹ ∫_{ℝ³} g(r, z, ξ) P(r, z, ξ) dξ`. -/
def condMean (P g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) : ℝ :=
  (marginalDensity P r z)⁻¹ * ∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ

theorem condMean_def :
    condMean = fun P g r z ↦
      (marginalDensity P r z)⁻¹ * ∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ := by rfl

@[simp]
theorem condMean_apply (P g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) :
    condMean P g r z =
      (marginalDensity P r z)⁻¹ * ∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ := by rfl

/-- Conditioned fluctuation `g'(r, z, ξ) = g(r, z, ξ) - ⟨g⟩(r, z)`. -/
def condFluc (P g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  g r z ξ - condMean P g r z

theorem condFluc_def :
    condFluc = fun P g r z ξ ↦ g r z ξ - condMean P g r z := by rfl

@[simp]
theorem condFluc_apply (P g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    condFluc P g r z ξ = g r z ξ - condMean P g r z := by rfl

/-- Conditioned mean vertical reference velocity `⟨w⟩(r, z)` (`appendix1.tex:32`). -/
def meanW (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) : ℝ :=
  condMean P (fun _ _ ξ ↦ velW ξ) r z

theorem meanW_def :
    meanW = fun P r z ↦ condMean P (fun _ _ ξ ↦ velW ξ) r z := by rfl

@[simp]
theorem meanW_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) :
    meanW P r z = condMean P (fun _ _ ξ ↦ velW ξ) r z := by rfl

/-- Conditioned mean relative velocity `⟨ω_i⟩(r, z)` (`appendix1.tex:32`). -/
def meanComp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun _ _ ξ ↦ velComp c ξ) r z

theorem meanComp_def :
    meanComp = fun P c r z ↦ condMean P (fun _ _ ξ ↦ velComp c ξ) r z := by rfl

@[simp]
theorem meanComp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    meanComp P c r z = condMean P (fun _ _ ξ ↦ velComp c ξ) r z := by rfl

/-- Fluctuating vertical reference velocity `w' = w - ⟨w⟩`. -/
def flucW (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  condFluc P (fun _ _ η ↦ velW η) r z ξ

theorem flucW_def :
    flucW = fun P r z ξ ↦ condFluc P (fun _ _ η ↦ velW η) r z ξ := by rfl

@[simp]
theorem flucW_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    flucW P r z ξ = velW ξ - meanW P r z := by rfl

/-- Fluctuating relative velocity component `ω'_i = ω_i - ⟨ω_i⟩`. -/
def flucComp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  condFluc P (fun _ _ η ↦ velComp c η) r z ξ

theorem flucComp_def :
    flucComp = fun P c r z ξ ↦ condFluc P (fun _ _ η ↦ velComp c η) r z ξ := by rfl

@[simp]
theorem flucComp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ)
    (ξ : ℝ × ℝ × ℝ) :
    flucComp P c r z ξ = velComp c ξ - meanComp P c r z := by rfl

/-- Second-order particle structure function `⟨ω'_i²⟩(r, z)` (`main.tex:176`). -/
def particleSoSF (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ flucComp P c r' z' ξ ^ 2) r z

theorem particleSoSF_def :
    particleSoSF = fun P c r z ↦
      condMean P (fun r' z' ξ ↦ flucComp P c r' z' ξ ^ 2) r z := by rfl

@[simp]
theorem particleSoSF_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    particleSoSF P c r z = condMean P (fun r' z' ξ ↦ flucComp P c r' z' ξ ^ 2) r z := by rfl

/-- Velocity covariance `⟨w' ω'_i⟩(r, z)`. -/
def covWComp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ) r z

theorem covWComp_def :
    covWComp = fun P c r z ↦
      condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

@[simp]
theorem covWComp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    covWComp P c r z =
      condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

/-- Velocity covariance `⟨ω'_∥ ω'_i⟩(r, z)`. -/
def covParComp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ) r z

theorem covParComp_def :
    covParComp = fun P c r z ↦
      condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

@[simp]
theorem covParComp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    covParComp P c r z =
      condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

/-- Third-order vertical energy flux moment `⟨w' ω'_i²⟩(r, z)`. -/
def fluxWCompSq (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ ^ 2) r z

theorem fluxWCompSq_def :
    fluxWCompSq = fun P c r z ↦
      condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ ^ 2) r z := by rfl

@[simp]
theorem fluxWCompSq_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    fluxWCompSq P c r z =
      condMean P (fun r' z' ξ ↦ flucW P r' z' ξ * flucComp P c r' z' ξ ^ 2) r z := by rfl

/-- Third-order longitudinal energy flux moment `⟨ω'_∥ ω'_i²⟩(r, z)`. -/
def fluxParCompSq (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ ^ 2) r z

theorem fluxParCompSq_def :
    fluxParCompSq = fun P c r z ↦
      condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ ^ 2) r z := by
  rfl

@[simp]
theorem fluxParCompSq_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    fluxParCompSq P c r z =
      condMean P (fun r' z' ξ ↦ flucComp P .par r' z' ξ * flucComp P c r' z' ξ ^ 2) r z := by
  rfl

/-- Fluid–particle relative velocity covariance `⟨Δu'_i ω'_i⟩(r, z)` (`main.tex:192`). -/
def fluidParticleCov (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (c : SFComp) (r z : ℝ) : ℝ :=
  condMean P (fun r' z' ξ ↦ condFluc P (U c) r' z' ξ * flucComp P c r' z' ξ) r z

theorem fluidParticleCov_def :
    fluidParticleCov = fun P U c r z ↦
      condMean P (fun r' z' ξ ↦ condFluc P (U c) r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

@[simp]
theorem fluidParticleCov_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ)
    (U : SFComp → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    fluidParticleCov P U c r z =
      condMean P (fun r' z' ξ ↦ condFluc P (U c) r' z' ξ * flucComp P c r' z' ξ) r z := by rfl

/-- The density-weighted integral of any centered fluctuation vanishes, and therefore its
conditional mean vanishes whenever `marginalDensity P r z ≠ 0`. -/
theorem condMean_fluc_eq_zero {P g : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r z : ℝ}
    (hρ : marginalDensity P r z ≠ 0) (hP : Integrable (fun ξ ↦ P r z ξ))
    (hgP : Integrable (fun ξ ↦ g r z ξ * P r z ξ)) :
    (∫ ξ : ℝ × ℝ × ℝ, condFluc P g r z ξ * P r z ξ) = 0 ∧
      condMean P (condFluc P g) r z = 0 := by
  have hsub :
      (fun ξ : ℝ × ℝ × ℝ ↦ condFluc P g r z ξ * P r z ξ) =
        fun ξ ↦ g r z ξ * P r z ξ - condMean P g r z * P r z ξ := by
    ext ξ
    simp [condFluc_apply, sub_mul]
  have hint :
      ∫ ξ : ℝ × ℝ × ℝ, condFluc P g r z ξ * P r z ξ =
        (∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ) -
          condMean P g r z * marginalDensity P r z := by
    rw [hsub, integral_sub hgP (hP.const_mul (condMean P g r z)), integral_const_mul,
      ← marginalDensity_apply]
  have hzero : ∫ ξ : ℝ × ℝ × ℝ, condFluc P g r z ξ * P r z ξ = 0 := by
    rw [hint, condMean_apply]
    have hmul :
        (marginalDensity P r z)⁻¹ * (∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ) *
            marginalDensity P r z =
          ∫ ξ : ℝ × ℝ × ℝ, g r z ξ * P r z ξ := by
      rw [mul_right_comm, inv_mul_cancel₀ hρ, one_mul]
    rw [hmul, sub_self]
  refine ⟨hzero, ?_⟩
  rw [condMean_apply, hzero, mul_zero]

/-! ### Differential Operators (`𝒟_i`, `ℳ_i`, `ℱ_i`) -/

/-- Mean transport operator `𝒟_i` (`main.tex:196`, `appendix1.tex:114,132`). -/
def transportOp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  marginalDensity P r z * meanW P r z * partialZ (particleSoSF P c) r z +
    marginalDensity P r z * meanComp P .par r z * partialR (particleSoSF P c) r z

theorem transportOp_def :
    transportOp = fun P c r z ↦
      marginalDensity P r z * meanW P r z * partialZ (particleSoSF P c) r z +
        marginalDensity P r z * meanComp P .par r z * partialR (particleSoSF P c) r z := by
  rfl

@[simp]
theorem transportOp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    transportOp P c r z =
      marginalDensity P r z * meanW P r z * partialZ (particleSoSF P c) r z +
        marginalDensity P r z * meanComp P .par r z * partialR (particleSoSF P c) r z := by
  rfl

/-- Mean-gradient coupling operator `ℳ_i` (`appendix1.tex:122,141`):
`2 ϱ ⟨w' ω'_i⟩ ∂_z ⟨ω_i⟩ + 2 ϱ ⟨ω'_∥ ω'_i⟩ ∂_r ⟨ω_i⟩`. -/
def meanCouplingOp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  2 * marginalDensity P r z * covWComp P c r z * partialZ (meanComp P c) r z +
    2 * marginalDensity P r z * covParComp P c r z * partialR (meanComp P c) r z

theorem meanCouplingOp_def :
    meanCouplingOp = fun P c r z ↦
      2 * marginalDensity P r z * covWComp P c r z * partialZ (meanComp P c) r z +
        2 * marginalDensity P r z * covParComp P c r z * partialR (meanComp P c) r z := by
  rfl

@[simp]
theorem meanCouplingOp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    meanCouplingOp P c r z =
      2 * marginalDensity P r z * covWComp P c r z * partialZ (meanComp P c) r z +
        2 * marginalDensity P r z * covParComp P c r z * partialR (meanComp P c) r z := by
  rfl

/-- Literal expression printed in `main.tex:204`:
`2 ⟨w' ω'_z⟩ ∂_z ⟨ω'_i⟩ + 2 ⟨ω'_i ω'_∥⟩ ∂_r ⟨ω_i⟩`, which omits `ϱ`, substitutes `ω'_z` and
`⟨ω'_i⟩` in the first term, and thus vanishes identically in the `∂_z` term (since `⟨ω'_i⟩ = 0`)
while differing from the derived `meanCouplingOp` (`appendix1.tex:122,141`). -/
def paperMainMeanCouplingOp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  2 * covWComp P .vert r z * partialZ (fun r' z' ↦ condMean P (flucComp P c) r' z') r z +
    2 * covParComp P c r z * partialR (meanComp P c) r z

theorem paperMainMeanCouplingOp_def :
    paperMainMeanCouplingOp = fun P c r z ↦
      2 * covWComp P .vert r z * partialZ (fun r' z' ↦ condMean P (flucComp P c) r' z') r z +
        2 * covParComp P c r z * partialR (meanComp P c) r z := by
  rfl

@[simp]
theorem paperMainMeanCouplingOp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    paperMainMeanCouplingOp P c r z =
      2 * covWComp P .vert r z * partialZ (fun r' z' ↦ condMean P (flucComp P c) r' z') r z +
        2 * covParComp P c r z * partialR (meanComp P c) r z := by
  rfl

/-- The `∂_z ⟨ω'_i⟩` term printed in `main.tex:204` vanishes identically wherever `ϱ ≠ 0`
in a neighborhood of `z₀`, so `paperMainMeanCouplingOp` reduces to its second term. -/
theorem paperMainMeanCouplingOp_eq
    {P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {c : SFComp} {r₀ z₀ : ℝ}
    (hρ : ∀ᶠ z in 𝓝 z₀, marginalDensity P r₀ z ≠ 0)
    (hP : ∀ᶠ z in 𝓝 z₀, Integrable (fun ξ ↦ P r₀ z ξ))
    (hω : ∀ᶠ z in 𝓝 z₀, Integrable (fun ξ ↦ velComp c ξ * P r₀ z ξ)) :
    paperMainMeanCouplingOp P c r₀ z₀ =
      2 * covParComp P c r₀ z₀ * partialR (meanComp P c) r₀ z₀ := by
  have hzero : ∀ᶠ z in 𝓝 z₀, condMean P (flucComp P c) r₀ z = 0 := by
    filter_upwards [hρ, hP, hω] with z hzρ hzP hzω
    exact (condMean_fluc_eq_zero hzρ hzP hzω).2
  have hderiv0 : partialZ (fun r' z' ↦ condMean P (flucComp P c) r' z') r₀ z₀ = 0 := by
    rw [partialZ_apply, Filter.EventuallyEq.deriv_eq hzero, deriv_const]
  rw [paperMainMeanCouplingOp_apply, hderiv0, mul_zero, zero_add]

/-- Energy-flux divergence operator `ℱ_i` (`main.tex:208`, `appendix1.tex:118,136`). -/
def fluxOp (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) : ℝ :=
  partialZ (fun r' z' ↦ marginalDensity P r' z' * fluxWCompSq P c r' z') r z +
    radialDiv (fun r' z' ↦ marginalDensity P r' z' * fluxParCompSq P c r' z') r z

theorem fluxOp_def :
    fluxOp = fun P c r z ↦
      partialZ (fun r' z' ↦ marginalDensity P r' z' * fluxWCompSq P c r' z') r z +
        radialDiv (fun r' z' ↦ marginalDensity P r' z' * fluxParCompSq P c r' z') r z := by
  rfl

@[simp]
theorem fluxOp_apply (P : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (c : SFComp) (r z : ℝ) :
    fluxOp P c r z =
      partialZ (fun r' z' ↦ marginalDensity P r' z' * fluxWCompSq P c r' z') r z +
        radialDiv (fun r' z' ↦ marginalDensity P r' z' * fluxParCompSq P c r' z') r z := by
  rfl

/-! ### Unsteady and Steady Master PDEs and Regularity -/

/-- Phase-space JPDF normalization `∫ r P(r, θ, x, v, ω) = 1` over `Ω` (`main.tex:163`). -/
def IsNormalizedJPDF
    (P : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ r θ x v ω, 0 ≤ P r θ x v ω) ∧
    (∫ r in Set.Ici (0 : ℝ), ∫ θ in Set.Icc (-Real.pi) Real.pi,
      ∫ x : EuclideanSpace ℝ (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3),
        ∫ ω : EuclideanSpace ℝ (Fin 3), r * P r θ x v ω) = 1

theorem isNormalizedJPDF_def :
    IsNormalizedJPDF = fun P ↦
      (∀ r θ x v ω, 0 ≤ P r θ x v ω) ∧
        (∫ r in Set.Ici (0 : ℝ), ∫ θ in Set.Icc (-Real.pi) Real.pi,
          ∫ x : EuclideanSpace ℝ (Fin 3), ∫ v : EuclideanSpace ℝ (Fin 3),
            ∫ ω : EuclideanSpace ℝ (Fin 3), r * P r θ x v ω) = 1 := by
  rfl

/-- Unsteady full phase-space master conservation PDE (`main.tex:166`,
`\eqref{conservation equation}`):
`∂_t P + ∑_α ∂_{x_α}(v_α P) + ∑_α ∂_{v_α}(vdot_α P) + r⁻¹ ∂_r(r ω_∥ P) + ∑_α ∂_{ω_α}(ωdot_α P) = 0`,
where `ω_∥ = (cos θ) ω₀ + (sin θ) ω₁`. -/
def IsUnsteadyFullMasterPDE
    (P : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (vdot ωdot : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t r θ : ℝ) (x v ω : EuclideanSpace ℝ (Fin 3)) : Prop :=
  deriv (fun s ↦ P s r θ x v ω) t +
    (∑ α : Fin 3,
      fderiv ℝ (fun y ↦ v α * P t r θ y v ω) x (EuclideanSpace.single α 1)) +
    (∑ α : Fin 3,
      fderiv ℝ (fun u ↦ vdot t r θ x u ω α * P t r θ x u ω) v (EuclideanSpace.single α 1)) +
    r⁻¹ * deriv (fun s ↦ s * (Real.cos θ * ω 0 + Real.sin θ * ω 1) * P t s θ x v ω) r +
    (∑ α : Fin 3,
      fderiv ℝ (fun w ↦ ωdot t r θ x v w α * P t r θ x v w) ω (EuclideanSpace.single α 1)) = 0

theorem isUnsteadyFullMasterPDE_def :
    IsUnsteadyFullMasterPDE = fun P vdot ωdot t r θ x v ω ↦
      deriv (fun s ↦ P s r θ x v ω) t +
        (∑ α : Fin 3,
          fderiv ℝ (fun y ↦ v α * P t r θ y v ω) x (EuclideanSpace.single α 1)) +
        (∑ α : Fin 3,
          fderiv ℝ (fun u ↦ vdot t r θ x u ω α * P t r θ x u ω) v
            (EuclideanSpace.single α 1)) +
        r⁻¹ * deriv (fun s ↦ s * (Real.cos θ * ω 0 + Real.sin θ * ω 1) * P t s θ x v ω) r +
        (∑ α : Fin 3,
          fderiv ℝ (fun w ↦ ωdot t r θ x v w α * P t r θ x v w) ω
            (EuclideanSpace.single α 1)) = 0 := by
  rfl

/-- Unsteady slab-wise reduced master transport PDE (`appendix1.tex:11`) in
`(t, r, z, w, ω_∥, ω_z)`. -/
def IsUnsteadySlabMasterPDE
    (P wdot parDot vertDot : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : Prop :=
  ∀ ξ : ℝ × ℝ × ℝ,
    deriv (fun s ↦ P s r z ξ) t +
      partialZ (fun r' z' ↦ velW ξ * P t r' z' ξ) r z +
      radialDiv (fun r' z' ↦ velPar ξ * P t r' z' ξ) r z +
      partialW (fun η ↦ wdot t r z η * P t r z η) ξ +
      partialVel .par (fun η ↦ parDot t r z η * P t r z η) ξ +
      partialVel .vert (fun η ↦ vertDot t r z η * P t r z η) ξ = 0

theorem isUnsteadySlabMasterPDE_def :
    IsUnsteadySlabMasterPDE = fun P wdot parDot vertDot t r z ↦
      ∀ ξ : ℝ × ℝ × ℝ,
        deriv (fun s ↦ P s r z ξ) t +
          partialZ (fun r' z' ↦ velW ξ * P t r' z' ξ) r z +
          radialDiv (fun r' z' ↦ velPar ξ * P t r' z' ξ) r z +
          partialW (fun η ↦ wdot t r z η * P t r z η) ξ +
          partialVel .par (fun η ↦ parDot t r z η * P t r z η) ξ +
          partialVel .vert (fun η ↦ vertDot t r z η * P t r z η) ξ = 0 := by
  rfl

/-- Steady master transport PDE (`appendix1.tex:11,18`) in phase space `(r, z, w, ω_∥, ω_z)`. -/
def IsSteadyMasterPDE (P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) : Prop :=
  ∀ ξ : ℝ × ℝ × ℝ,
    partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r z +
      radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r z +
      partialW (fun η ↦ wdot r z η * P r z η) ξ +
      partialVel .par (fun η ↦ parDot r z η * P r z η) ξ +
      partialVel .vert (fun η ↦ vertDot r z η * P r z η) ξ = 0

theorem isSteadyMasterPDE_def :
    IsSteadyMasterPDE = fun P wdot parDot vertDot r z ↦
      ∀ ξ : ℝ × ℝ × ℝ,
        partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r z +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r z +
          partialW (fun η ↦ wdot r z η * P r z η) ξ +
          partialVel .par (fun η ↦ parDot r z η * P r z η) ξ +
          partialVel .vert (fun η ↦ vertDot r z η * P r z η) ξ = 0 := by
  rfl

@[simp]
theorem isSteadyMasterPDE_iff (P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r z : ℝ) :
    IsSteadyMasterPDE P wdot parDot vertDot r z ↔
      ∀ ξ : ℝ × ℝ × ℝ,
        partialZ (fun r' z' ↦ velW ξ * P r' z' ξ) r z +
          radialDiv (fun r' z' ↦ velPar ξ * P r' z' ξ) r z +
          partialW (fun η ↦ wdot r z η * P r z η) ξ +
          partialVel .par (fun η ↦ parDot r z η * P r z η) ξ +
          partialVel .vert (fun η ↦ vertDot r z η * P r z η) ξ = 0 := by
  rfl

/-- Any time-independent solution of `IsUnsteadySlabMasterPDE` satisfies `IsSteadyMasterPDE`
(`appendix1.tex:11,18`). -/
theorem isSteadyMasterPDE_of_timeIndependent
    {P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ} {r z : ℝ}
    (h : IsUnsteadySlabMasterPDE (fun _ ↦ P) (fun _ ↦ wdot) (fun _ ↦ parDot) (fun _ ↦ vertDot)
      0 r z) :
    IsSteadyMasterPDE P wdot parDot vertDot r z := by
  rw [isSteadyMasterPDE_iff]
  intro ξ
  have hξ := h ξ
  simpa [deriv_const] using hξ

/-- Regularity predicate at `(r₀, z₀)` for dominated spatial differentiation under `∫ dξ` and
vanishing velocity-boundary fluxes for moments up to degree 2. -/
def IsMasterPDERegularAt
    (P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r₀ z₀ : ℝ) : Prop :=
  ∃ δ > 0, ∃ B : ℝ × ℝ × ℝ → ℝ,
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) ∧
    (∀ r ∈ Metric.ball r₀ δ, ∀ z ∈ Metric.ball z₀ δ,
      AEStronglyMeasurable (fun ξ ↦ P r z ξ) volume ∧
      AEStronglyMeasurable (fun ξ ↦ partialR (fun r' _ ↦ P r' z ξ) r z) volume ∧
      AEStronglyMeasurable (fun ξ ↦ partialZ (fun _ z' ↦ P r z' ξ) r z) volume ∧
      AEStronglyMeasurable (fun ξ ↦ wdot r z ξ * P r z ξ) volume ∧
      AEStronglyMeasurable (fun ξ ↦ parDot r z ξ * P r z ξ) volume ∧
      AEStronglyMeasurable (fun ξ ↦ vertDot r z ξ * P r z ξ) volume ∧
      Integrable (fun ξ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |wdot r z ξ * P r z ξ|) ∧
      Integrable (fun ξ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |parDot r z ξ * P r z ξ|) ∧
      Integrable (fun ξ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |vertDot r z ξ * P r z ξ|) ∧
      (∀ ξ : ℝ × ℝ × ℝ,
        ‖P r z ξ‖ ≤ B ξ ∧
        ‖partialR (fun r' _ ↦ P r' z ξ) r z‖ ≤ B ξ ∧
        ‖partialZ (fun _ z' ↦ P r z' ξ) r z‖ ≤ B ξ ∧
        HasDerivAt (fun r' ↦ P r' z ξ) (partialR (fun r'' _ ↦ P r'' z ξ) r z) r ∧
        HasDerivAt (fun z' ↦ P r z' ξ) (partialZ (fun _ z'' ↦ P r z'' ξ) r z) z)) ∧
    (∀ ξ : ℝ × ℝ × ℝ,
      Integrable (fun t : ℝ ↦
        (1 + |t| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
          |partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) (t, ξ.2.1, ξ.2.2)|) ∧
      Integrable (fun t : ℝ ↦
        (1 + |ξ.1| + |t| + |ξ.2.2|) ^ 2 *
          |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) (ξ.1, t, ξ.2.2)|) ∧
      Integrable (fun t : ℝ ↦
        (1 + |ξ.1| + |ξ.2.1| + |t|) ^ 2 *
          |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) (ξ.1, ξ.2.1, t)|) ∧
      Integrable (fun t : ℝ ↦
        (1 + |t|) * |wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) * P r₀ z₀ (t, ξ.2.1, ξ.2.2)|) ∧
      Integrable (fun t : ℝ ↦
        (1 + |t|) * |parDot r₀ z₀ (ξ.1, t, ξ.2.2) * P r₀ z₀ (ξ.1, t, ξ.2.2)|) ∧
      Integrable (fun t : ℝ ↦
        (1 + |t|) * |vertDot r₀ z₀ (ξ.1, ξ.2.1, t) * P r₀ z₀ (ξ.1, ξ.2.1, t)|) ∧
      HasDerivAt (fun t : ℝ ↦ wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) * P r₀ z₀ (t, ξ.2.1, ξ.2.2))
        (partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.1 ∧
      HasDerivAt (fun t : ℝ ↦ parDot r₀ z₀ (ξ.1, t, ξ.2.2) * P r₀ z₀ (ξ.1, t, ξ.2.2))
        (partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.2.1 ∧
      HasDerivAt (fun t : ℝ ↦ vertDot r₀ z₀ (ξ.1, ξ.2.1, t) * P r₀ z₀ (ξ.1, ξ.2.1, t))
        (partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.2.2 ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) *
        P r₀ z₀ (t, ξ.2.1, ξ.2.2))) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) *
        P r₀ z₀ (t, ξ.2.1, ξ.2.2))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (parDot r₀ z₀ (ξ.1, t, ξ.2.2) *
        P r₀ z₀ (ξ.1, t, ξ.2.2))) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (parDot r₀ z₀ (ξ.1, t, ξ.2.2) *
        P r₀ z₀ (ξ.1, t, ξ.2.2))) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (vertDot r₀ z₀ (ξ.1, ξ.2.1, t) *
        P r₀ z₀ (ξ.1, ξ.2.1, t))) atBot (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (vertDot r₀ z₀ (ξ.1, ξ.2.1, t) *
        P r₀ z₀ (ξ.1, ξ.2.1, t))) atTop (𝓝 0)) ∧
    AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
      partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
    AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
      partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
    AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
      partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
        |partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ|) ∧
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
        |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ|) ∧
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦
      (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
        |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ|)

/-- Equivalence characterization of `IsMasterPDERegularAt`. -/
theorem isMasterPDERegularAt_iff
    (P wdot parDot vertDot : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ) (r₀ z₀ : ℝ) :
    IsMasterPDERegularAt P wdot parDot vertDot r₀ z₀ ↔
      ∃ δ > 0, ∃ B : ℝ × ℝ × ℝ → ℝ,
        Integrable (fun ξ : ℝ × ℝ × ℝ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 3 * B ξ) ∧
        (∀ r ∈ Metric.ball r₀ δ, ∀ z ∈ Metric.ball z₀ δ,
          AEStronglyMeasurable (fun ξ ↦ P r z ξ) volume ∧
          AEStronglyMeasurable (fun ξ ↦ partialR (fun r' _ ↦ P r' z ξ) r z) volume ∧
          AEStronglyMeasurable (fun ξ ↦ partialZ (fun _ z' ↦ P r z' ξ) r z) volume ∧
          AEStronglyMeasurable (fun ξ ↦ wdot r z ξ * P r z ξ) volume ∧
          AEStronglyMeasurable (fun ξ ↦ parDot r z ξ * P r z ξ) volume ∧
          AEStronglyMeasurable (fun ξ ↦ vertDot r z ξ * P r z ξ) volume ∧
          Integrable (fun ξ ↦ (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |wdot r z ξ * P r z ξ|) ∧
          Integrable (fun ξ ↦
            (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |parDot r z ξ * P r z ξ|) ∧
          Integrable (fun ξ ↦
            (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 * |vertDot r z ξ * P r z ξ|) ∧
          (∀ ξ : ℝ × ℝ × ℝ,
            ‖P r z ξ‖ ≤ B ξ ∧
            ‖partialR (fun r' _ ↦ P r' z ξ) r z‖ ≤ B ξ ∧
            ‖partialZ (fun _ z' ↦ P r z' ξ) r z‖ ≤ B ξ ∧
            HasDerivAt (fun r' ↦ P r' z ξ) (partialR (fun r'' _ ↦ P r'' z ξ) r z) r ∧
            HasDerivAt (fun z' ↦ P r z' ξ) (partialZ (fun _ z'' ↦ P r z'' ξ) r z) z)) ∧
        (∀ ξ : ℝ × ℝ × ℝ,
          Integrable (fun t : ℝ ↦
            (1 + |t| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
              |partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) (t, ξ.2.1, ξ.2.2)|) ∧
          Integrable (fun t : ℝ ↦
            (1 + |ξ.1| + |t| + |ξ.2.2|) ^ 2 *
              |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) (ξ.1, t, ξ.2.2)|) ∧
          Integrable (fun t : ℝ ↦
            (1 + |ξ.1| + |ξ.2.1| + |t|) ^ 2 *
              |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) (ξ.1, ξ.2.1, t)|) ∧
          Integrable (fun t : ℝ ↦
            (1 + |t|) * |wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) * P r₀ z₀ (t, ξ.2.1, ξ.2.2)|) ∧
          Integrable (fun t : ℝ ↦
            (1 + |t|) * |parDot r₀ z₀ (ξ.1, t, ξ.2.2) * P r₀ z₀ (ξ.1, t, ξ.2.2)|) ∧
          Integrable (fun t : ℝ ↦
            (1 + |t|) * |vertDot r₀ z₀ (ξ.1, ξ.2.1, t) * P r₀ z₀ (ξ.1, ξ.2.1, t)|) ∧
          HasDerivAt (fun t : ℝ ↦ wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) * P r₀ z₀ (t, ξ.2.1, ξ.2.2))
            (partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.1 ∧
          HasDerivAt (fun t : ℝ ↦ parDot r₀ z₀ (ξ.1, t, ξ.2.2) * P r₀ z₀ (ξ.1, t, ξ.2.2))
            (partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.2.1 ∧
          HasDerivAt (fun t : ℝ ↦ vertDot r₀ z₀ (ξ.1, ξ.2.1, t) * P r₀ z₀ (ξ.1, ξ.2.1, t))
            (partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) ξ.2.2 ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) *
            P r₀ z₀ (t, ξ.2.1, ξ.2.2))) atBot (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (wdot r₀ z₀ (t, ξ.2.1, ξ.2.2) *
            P r₀ z₀ (t, ξ.2.1, ξ.2.2))) atTop (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (parDot r₀ z₀ (ξ.1, t, ξ.2.2) *
            P r₀ z₀ (ξ.1, t, ξ.2.2))) atBot (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (parDot r₀ z₀ (ξ.1, t, ξ.2.2) *
            P r₀ z₀ (ξ.1, t, ξ.2.2))) atTop (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (vertDot r₀ z₀ (ξ.1, ξ.2.1, t) *
            P r₀ z₀ (ξ.1, ξ.2.1, t))) atBot (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ (1 + |t|) ^ 2 * (vertDot r₀ z₀ (ξ.1, ξ.2.1, t) *
            P r₀ z₀ (ξ.1, ξ.2.1, t))) atTop (𝓝 0)) ∧
        AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
          partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
        AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
          partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
        AEStronglyMeasurable (fun ξ : ℝ × ℝ × ℝ ↦
          partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ) volume ∧
        Integrable (fun ξ : ℝ × ℝ × ℝ ↦
          (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
            |partialW (fun η ↦ wdot r₀ z₀ η * P r₀ z₀ η) ξ|) ∧
        Integrable (fun ξ : ℝ × ℝ × ℝ ↦
          (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
            |partialVel .par (fun η ↦ parDot r₀ z₀ η * P r₀ z₀ η) ξ|) ∧
        Integrable (fun ξ : ℝ × ℝ × ℝ ↦
          (1 + |ξ.1| + |ξ.2.1| + |ξ.2.2|) ^ 2 *
            |partialVel .vert (fun η ↦ vertDot r₀ z₀ η * P r₀ z₀ η) ξ|) := by
  rfl

/-! ### Particle Phase Anisotropy Metric and Decomposition (`main.tex:214, 462–468`) -/

/-- Particle phase scale-wise anisotropy metric (`\eqref{particle_aniso}`, `main.tex:214`):
`η^{(p)} = (⟨ω'_∥²⟩⁺ - ⟨ω'_z²⟩⁺) / (⟨ω'_∥²⟩⁺ + ⟨ω'_z²⟩⁺)`. -/
def particleAniso (parSoSF vertSoSF : ℝ) : ℝ :=
  (parSoSF - vertSoSF) / (parSoSF + vertSoSF)

theorem particleAniso_def :
    particleAniso = fun parSoSF vertSoSF ↦ (parSoSF - vertSoSF) / (parSoSF + vertSoSF) := by rfl

@[simp]
theorem particleAniso_apply (parSoSF vertSoSF : ℝ) :
    particleAniso parSoSF vertSoSF = (parSoSF - vertSoSF) / (parSoSF + vertSoSF) := by rfl

theorem particleAniso_self (a : ℝ) : particleAniso a a = 0 := by simp [particleAniso_apply]

theorem particleAniso_abs_le_one {parSoSF vertSoSF : ℝ}
    (hp : 0 ≤ parSoSF) (hv : 0 ≤ vertSoSF) :
    |particleAniso parSoSF vertSoSF| ≤ 1 := by
  rw [particleAniso_apply]
  rcases eq_or_lt_of_le (add_nonneg hp hv) with h0 | hpos
  · simp [← h0]
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    constructor <;> linarith

/-- Fluid–particle correlation component `η_C` of `η^{(p)}` (`main.tex:462`). -/
def anisoCorr (covPar covVert parSoSF vertSoSF : ℝ) : ℝ :=
  (covPar - covVert) / (parSoSF + vertSoSF)

theorem anisoCorr_def :
    anisoCorr = fun covPar covVert parSoSF vertSoSF ↦
      (covPar - covVert) / (parSoSF + vertSoSF) := by rfl

@[simp]
theorem anisoCorr_apply (covPar covVert parSoSF vertSoSF : ℝ) :
    anisoCorr covPar covVert parSoSF vertSoSF =
      (covPar - covVert) / (parSoSF + vertSoSF) := by rfl

/-- Literal flux component `η_F` as printed in `main.tex:466` (missing the factor `1/2`):
`-St⁺ ((opPar - opVert) / (ϱ ⟨ω'_∥²⟩⁺ + ϱ ⟨ω'_z²⟩⁺))`. -/
def anisoFluxPrinted (stPlus ρ opPar opVert parSoSF vertSoSF : ℝ) : ℝ :=
  -stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF))

theorem anisoFluxPrinted_def :
    anisoFluxPrinted = fun stPlus ρ opPar opVert parSoSF vertSoSF ↦
      -stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF)) := by rfl

@[simp]
theorem anisoFluxPrinted_apply (stPlus ρ opPar opVert parSoSF vertSoSF : ℝ) :
    anisoFluxPrinted stPlus ρ opPar opVert parSoSF vertSoSF =
      -stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF)) := by rfl

/-- Corrected flux component `η_F` (`main.tex:466, 468`) restoring the factor `1/2` from
`\eqref{SoSF}` so that `η^{(p)} = η_C + η_F` holds exactly. -/
def anisoFlux (stPlus ρ opPar opVert parSoSF vertSoSF : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF))

theorem anisoFlux_def :
    anisoFlux = fun stPlus ρ opPar opVert parSoSF vertSoSF ↦
      -(1 / 2 : ℝ) * stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF)) := by rfl

@[simp]
theorem anisoFlux_apply (stPlus ρ opPar opVert parSoSF vertSoSF : ℝ) :
    anisoFlux stPlus ρ opPar opVert parSoSF vertSoSF =
      -(1 / 2 : ℝ) * stPlus * ((opPar - opVert) / (ρ * parSoSF + ρ * vertSoSF)) := by rfl

theorem anisoFlux_eq_half_printed (stPlus ρ opPar opVert parSoSF vertSoSF : ℝ) :
    anisoFlux stPlus ρ opPar opVert parSoSF vertSoSF =
      (1 / 2 : ℝ) * anisoFluxPrinted stPlus ρ opPar opVert parSoSF vertSoSF := by
  simp only [anisoFlux_apply, anisoFluxPrinted_apply]
  ring

end Papers.arxiv_2607_03455

end
end
