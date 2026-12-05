module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstic, "Global Exponential Stabilization of a 3D Nonholonomic Vehicle in Spherical
   Coordinates", arXiv:2609.24192, https://arxiv.org/abs/2609.24192. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# 3D Nonholonomic Vehicle Kinematics in Cartesian and Spherical Coordinates

This module formalizes the kinematic model, spherical coordinate transformation, domain
$\mathcal{D}$, domain metric, and stability/CLF definitions for the 3D nonholonomic vehicle
from `arXiv:2609.24192`.

## Main declarations

- `SphericalState`, `CartesianState`, `mkState`, `rho`, `delta`, `gamma`, `zeta`, `theta`,
  `xCoord`, `yCoord`, `zCoord`, `psiCoord`, `thetaCoord`: state representations in
  `EuclideanSpace ℝ (Fin 5)` and coordinate projections.
- `domainD`, `domainSigma`, `domainOpenT`, `metricD`, `distD`: spherical coordinate domains,
  barrier-type state gauge, and metric on $\mathcal{D}$.
- `ControlGains`, `simGains`: positive controller gains $(k_1, k_2, k_3, k_4, k_5)$.
- `cartesianField`, `yawRate`, `sphericalField`, `sphericalNormalizedField`: 3D Cartesian and
  spherical kinematic vector fields.
- `sphericalOfCartesian`, `cartesianOfSpherical`: forward and inverse spherical coordinate maps
  with round-trip and ODE transformation theorems.
- `IsContinuousOnDistD`, `IsGESFeedback`, `IsStrictCLF`: global exponential stability on
  $\mathcal{D}$ and strict control Lyapunov function definitions.

## Source correspondence

Corresponds to Section II of `CDC2026_Revised_pqr.tex` (`arXiv:2609.24192`):
- `\label{eq:cart_3d_sys}`, `\label{eq:omega_actual}`: `cartesianField`, `yawRate`.
- `\label{eq:spheric_3d_sys}`, `\label{tab:spherical_coords}`: `sphericalField`,
  `sphericalOfCartesian`, `cartesianOfSpherical`.
- `\label{eq:domainD}`, `\label{eq:metricD}`: `domainD`, `metricD`, `distD`.
- `\label{def-our-GES}`: `IsGESFeedback`.
- `\label{def-CLF}`: `IsStrictCLF`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2609_24192

/-! ## State Space and Coordinate Projections -/

/-- Five-dimensional spherical state vector `Θ = (ρ, δ, γ, ζ, θ)ᵀ`. -/
abbrev SphericalState : Type := EuclideanSpace ℝ (Fin 5)

/-- Five-dimensional Cartesian state vector `X = (x, y, z, ψ, θ)ᵀ`. -/
abbrev CartesianState : Type := EuclideanSpace ℝ (Fin 5)

/-- Constructs a five-dimensional Euclidean state vector from scalar coordinates. -/
def mkState (a b c d e : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![a, b, c, d, e]

/-- Radial distance `ρ` of a spherical state. -/
def rho (Θ : SphericalState) : ℝ := Θ 0

/-- Azimuth angle `δ` of a spherical state. -/
def delta (Θ : SphericalState) : ℝ := Θ 1

/-- Line-of-sight angle `γ` of a spherical state. -/
def gamma (Θ : SphericalState) : ℝ := Θ 2

/-- Elevation angle `ζ` of a spherical state. -/
def zeta (Θ : SphericalState) : ℝ := Θ 3

/-- Pitch angle `θ` of a spherical state. -/
def theta (Θ : SphericalState) : ℝ := Θ 4

/-- Cartesian `x`-position coordinate. -/
def xCoord (X : CartesianState) : ℝ := X 0

/-- Cartesian `y`-position coordinate. -/
def yCoord (X : CartesianState) : ℝ := X 1

/-- Cartesian `z`-position coordinate. -/
def zCoord (X : CartesianState) : ℝ := X 2

/-- Cartesian yaw angle `ψ`. -/
def psiCoord (X : CartesianState) : ℝ := X 3

/-- Cartesian pitch angle `θ`. -/
def thetaCoord (X : CartesianState) : ℝ := X 4

@[simp] theorem mkState_apply_zero (a b c d e : ℝ) : mkState a b c d e 0 = a := rfl
@[simp] theorem mkState_apply_one (a b c d e : ℝ) : mkState a b c d e 1 = b := rfl
@[simp] theorem mkState_apply_two (a b c d e : ℝ) : mkState a b c d e 2 = c := rfl
@[simp] theorem mkState_apply_three (a b c d e : ℝ) : mkState a b c d e 3 = d := rfl
@[simp] theorem mkState_apply_four (a b c d e : ℝ) : mkState a b c d e 4 = e := rfl

@[simp] theorem rho_mkState (a b c d e : ℝ) : rho (mkState a b c d e) = a := rfl
@[simp] theorem delta_mkState (a b c d e : ℝ) : delta (mkState a b c d e) = b := rfl
@[simp] theorem gamma_mkState (a b c d e : ℝ) : gamma (mkState a b c d e) = c := rfl
@[simp] theorem zeta_mkState (a b c d e : ℝ) : zeta (mkState a b c d e) = d := rfl
@[simp] theorem theta_mkState (a b c d e : ℝ) : theta (mkState a b c d e) = e := rfl

@[simp] theorem xCoord_mkState (a b c d e : ℝ) : xCoord (mkState a b c d e) = a := rfl
@[simp] theorem yCoord_mkState (a b c d e : ℝ) : yCoord (mkState a b c d e) = b := rfl
@[simp] theorem zCoord_mkState (a b c d e : ℝ) : zCoord (mkState a b c d e) = c := rfl
@[simp] theorem psiCoord_mkState (a b c d e : ℝ) : psiCoord (mkState a b c d e) = d := rfl
@[simp] theorem thetaCoord_mkState (a b c d e : ℝ) : thetaCoord (mkState a b c d e) = e := rfl

@[simp] theorem rho_zero : rho 0 = 0 := rfl
@[simp] theorem delta_zero : delta 0 = 0 := rfl
@[simp] theorem gamma_zero : gamma 0 = 0 := rfl
@[simp] theorem zeta_zero : zeta 0 = 0 := rfl
@[simp] theorem theta_zero : theta 0 = 0 := rfl

theorem rho_def (Θ : SphericalState) : rho Θ = Θ 0 := rfl
theorem delta_def (Θ : SphericalState) : delta Θ = Θ 1 := rfl
theorem gamma_def (Θ : SphericalState) : gamma Θ = Θ 2 := rfl
theorem zeta_def (Θ : SphericalState) : zeta Θ = Θ 3 := rfl
theorem theta_def (Θ : SphericalState) : theta Θ = Θ 4 := rfl

theorem xCoord_def (X : CartesianState) : xCoord X = X 0 := rfl
theorem yCoord_def (X : CartesianState) : yCoord X = X 1 := rfl
theorem zCoord_def (X : CartesianState) : zCoord X = X 2 := rfl
theorem psiCoord_def (X : CartesianState) : psiCoord X = X 3 := rfl
theorem thetaCoord_def (X : CartesianState) : thetaCoord X = X 4 := rfl

/-- Component projection `(Θ : EuclideanSpace ℝ (Fin 5)) ↦ Θ i` as a continuous linear map. -/
noncomputable def coordCLM (i : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem coordCLM_apply (i : Fin 5) (Θ : EuclideanSpace ℝ (Fin 5)) : coordCLM i Θ = Θ i := rfl

/-- Smoothness of a coordinate projection. -/
@[fun_prop]
theorem contDiff_coord (i : Fin 5) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ i) :=
  (coordCLM i).contDiff

@[fun_prop]
theorem contDiff_rho {n : WithTop ℕ∞} : ContDiff ℝ n rho := contDiff_coord 0
@[fun_prop]
theorem contDiff_delta {n : WithTop ℕ∞} : ContDiff ℝ n delta := contDiff_coord 1
@[fun_prop]
theorem contDiff_gamma {n : WithTop ℕ∞} : ContDiff ℝ n gamma := contDiff_coord 2
@[fun_prop]
theorem contDiff_zeta {n : WithTop ℕ∞} : ContDiff ℝ n zeta := contDiff_coord 3
@[fun_prop]
theorem contDiff_theta {n : WithTop ℕ∞} : ContDiff ℝ n theta := contDiff_coord 4

private lemma mkState_eq_sum (a b c d e : ℝ) :
    mkState a b c d e =
      a • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
      c • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
      d • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
      e • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [mkState]

/-- Smoothness of `mkState` from smoothness of its five component functions. -/
theorem contDiffOn_mkState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {n : WithTop ℕ∞} {f₀ f₁ f₂ f₃ f₄ : E → ℝ}
    (h₀ : ContDiffOn ℝ n f₀ s) (h₁ : ContDiffOn ℝ n f₁ s) (h₂ : ContDiffOn ℝ n f₂ s)
    (h₃ : ContDiffOn ℝ n f₃ s) (h₄ : ContDiffOn ℝ n f₄ s) :
    ContDiffOn ℝ n (fun x ↦ mkState (f₀ x) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) s := by
  have heq : (fun x ↦ mkState (f₀ x) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) =
      fun x ↦
        f₀ x • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        f₁ x • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
        f₂ x • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
        f₃ x • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
        f₄ x • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    funext fun x ↦ mkState_eq_sum _ _ _ _ _
  rw [heq]
  exact ((((h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)).add
    (h₂.smul contDiffOn_const)).add (h₃.smul contDiffOn_const)).add (h₄.smul contDiffOn_const)

/-- Derivative of `mkState` along a curve in terms of component derivatives. -/
theorem hasDerivAt_mkState {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {d₀ d₁ d₂ d₃ d₄ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t)
    (h₃ : HasDerivAt f₃ d₃ t) (h₄ : HasDerivAt f₄ d₄ t) :
    HasDerivAt (fun s ↦ mkState (f₀ s) (f₁ s) (f₂ s) (f₃ s) (f₄ s))
      (mkState d₀ d₁ d₂ d₃ d₄) t := by
  have heq : (fun s ↦ mkState (f₀ s) (f₁ s) (f₂ s) (f₃ s) (f₄ s)) =
      fun s ↦
        f₀ s • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        f₁ s • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
        f₂ s • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
        f₃ s • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
        f₄ s • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    funext fun s ↦ mkState_eq_sum _ _ _ _ _
  rw [heq, mkState_eq_sum]
  exact ((((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add
    (h₃.smul_const _)).add (h₄.smul_const _)

/-- Derivative within a set of `mkState` along a curve in terms of component derivatives. -/
theorem hasDerivWithinAt_mkState {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {d₀ d₁ d₂ d₃ d₄ : ℝ}
    {s : Set ℝ} {t : ℝ}
    (h₀ : HasDerivWithinAt f₀ d₀ s t) (h₁ : HasDerivWithinAt f₁ d₁ s t)
    (h₂ : HasDerivWithinAt f₂ d₂ s t) (h₃ : HasDerivWithinAt f₃ d₃ s t)
    (h₄ : HasDerivWithinAt f₄ d₄ s t) :
    HasDerivWithinAt (fun r ↦ mkState (f₀ r) (f₁ r) (f₂ r) (f₃ r) (f₄ r))
      (mkState d₀ d₁ d₂ d₃ d₄) s t := by
  have heq : (fun r ↦ mkState (f₀ r) (f₁ r) (f₂ r) (f₃ r) (f₄ r)) =
      fun r ↦
        f₀ r • EuclideanSpace.single (0 : Fin 5) (1 : ℝ) +
        f₁ r • EuclideanSpace.single (1 : Fin 5) (1 : ℝ) +
        f₂ r • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) +
        f₃ r • EuclideanSpace.single (3 : Fin 5) (1 : ℝ) +
        f₄ r • EuclideanSpace.single (4 : Fin 5) (1 : ℝ) :=
    funext fun r ↦ mkState_eq_sum _ _ _ _ _
  rw [heq, mkState_eq_sum]
  exact ((((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add
    (h₃.smul_const _)).add (h₄.smul_const _)

/-- Componentwise projection of `HasDerivWithinAt` for a spherical state curve. -/
theorem hasDerivWithinAt_coord {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) (i : Fin 5) :
    HasDerivWithinAt (fun r ↦ Θ r i) (d i) s t :=
  (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDerivWithinAt_rho {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) : HasDerivWithinAt (fun r ↦ rho (Θ r)) (rho d) s t :=
  hasDerivWithinAt_coord h 0

theorem hasDerivWithinAt_delta {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) : HasDerivWithinAt (fun r ↦ delta (Θ r)) (delta d) s t :=
  hasDerivWithinAt_coord h 1

theorem hasDerivWithinAt_gamma {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) : HasDerivWithinAt (fun r ↦ gamma (Θ r)) (gamma d) s t :=
  hasDerivWithinAt_coord h 2

theorem hasDerivWithinAt_zeta {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) : HasDerivWithinAt (fun r ↦ zeta (Θ r)) (zeta d) s t :=
  hasDerivWithinAt_coord h 3

theorem hasDerivWithinAt_theta {Θ : ℝ → SphericalState} {d : SphericalState} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Θ d s t) : HasDerivWithinAt (fun r ↦ theta (Θ r)) (theta d) s t :=
  hasDerivWithinAt_coord h 4

/-- Componentwise projection of `HasDerivAt` for a spherical state curve. -/
theorem hasDerivAt_coord {Θ : ℝ → SphericalState} {d : SphericalState} {t : ℝ}
    (h : HasDerivAt Θ d t) (i : Fin 5) :
    HasDerivAt (fun r ↦ Θ r i) (d i) t :=
  (coordCLM i).hasFDerivAt.comp_hasDerivAt t h

/-! ## Domain $\mathcal{D}$, $\Sigma$, and Metric $|\Theta|_{\mathcal{D}}$ -/

/-- The natural open spherical state domain `𝒟 = {ρ > 0} × {|ζ| < π / 2}`. -/
def domainD : Set SphericalState :=
  {Θ | 0 < rho Θ ∧ |zeta Θ| < π / 2}

/-- The extended spherical domain `Σ = {ρ ≥ 0} × {|ζ| < π / 2}` for the strict CLF. -/
def domainSigma : Set SphericalState :=
  {Θ | 0 ≤ rho Θ ∧ |zeta Θ| < π / 2}

/-- The open strip `{|ζ| < π / 2}` containing `Σ` and `𝒟`. -/
def domainOpenT : Set SphericalState :=
  {Θ | |zeta Θ| < π / 2}

theorem domainD_def : domainD = {Θ | 0 < rho Θ ∧ |zeta Θ| < π / 2} := rfl
theorem domainSigma_def : domainSigma = {Θ | 0 ≤ rho Θ ∧ |zeta Θ| < π / 2} := rfl
theorem domainOpenT_def : domainOpenT = {Θ | |zeta Θ| < π / 2} := rfl

@[simp, grind =]
theorem mem_domainD_iff {Θ : SphericalState} :
    Θ ∈ domainD ↔ 0 < rho Θ ∧ |zeta Θ| < π / 2 := Iff.rfl

@[simp, grind =]
theorem mem_domainSigma_iff {Θ : SphericalState} :
    Θ ∈ domainSigma ↔ 0 ≤ rho Θ ∧ |zeta Θ| < π / 2 := Iff.rfl

@[simp, grind =]
theorem mem_domainOpenT_iff {Θ : SphericalState} :
    Θ ∈ domainOpenT ↔ |zeta Θ| < π / 2 := Iff.rfl

theorem domainD_subset_domainSigma : domainD ⊆ domainSigma :=
  fun _ h ↦ ⟨h.1.le, h.2⟩

theorem domainSigma_subset_domainOpenT : domainSigma ⊆ domainOpenT :=
  fun _ h ↦ h.2

theorem domainD_subset_domainOpenT : domainD ⊆ domainOpenT :=
  fun _ h ↦ h.2

theorem zero_mem_domainSigma : (0 : SphericalState) ∈ domainSigma :=
  ⟨le_rfl, by simp [Real.pi_pos]⟩

theorem zero_mem_domainOpenT : (0 : SphericalState) ∈ domainOpenT :=
  domainSigma_subset_domainOpenT zero_mem_domainSigma

/-- `domainD` is open in `SphericalState`. -/
theorem isOpen_domainD : IsOpen domainD :=
  (isOpen_lt continuous_const (contDiff_rho (n := 1)).continuous).inter
    (isOpen_lt (contDiff_zeta (n := 1)).continuous.abs continuous_const)

/-- `domainOpenT` is open in `SphericalState`. -/
theorem isOpen_domainOpenT : IsOpen domainOpenT :=
  isOpen_lt (contDiff_zeta (n := 1)).continuous.abs continuous_const

/-- Positive cosine on `domainOpenT`. -/
theorem cos_zeta_pos_of_mem_domainOpenT {Θ : SphericalState} (hΘ : Θ ∈ domainOpenT) :
    0 < Real.cos (zeta Θ) :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp (mem_domainOpenT_iff.mp hΘ))

/-- Positive cosine on `domainD`. -/
theorem cos_zeta_pos_of_mem_domainD {Θ : SphericalState} (hΘ : Θ ∈ domainD) :
    0 < Real.cos (zeta Θ) :=
  cos_zeta_pos_of_mem_domainOpenT (domainD_subset_domainOpenT hΘ)

/-- The barrier-type state norm `|Θ|_𝒟 = ρ + |δ| + |γ| + |tan ζ| + |θ|`. -/
noncomputable def metricD (Θ : SphericalState) : ℝ :=
  rho Θ + |delta Θ| + |gamma Θ| + |Real.tan (zeta Θ)| + |theta Θ|

theorem metricD_def (Θ : SphericalState) :
    metricD Θ = rho Θ + |delta Θ| + |gamma Θ| + |Real.tan (zeta Θ)| + |theta Θ| := rfl

@[simp, grind =]
theorem metricD_apply (Θ : SphericalState) :
    metricD Θ = rho Θ + |delta Θ| + |gamma Θ| + |Real.tan (zeta Θ)| + |theta Θ| := rfl

theorem metricD_zero : metricD 0 = 0 := by
  simp [metricD]

/-- Nonnegativity of `metricD` on `Σ`. -/
theorem metricD_nonneg {Θ : SphericalState} (hΘ : Θ ∈ domainSigma) : 0 ≤ metricD Θ := by
  have h0 : 0 ≤ rho Θ := (mem_domainSigma_iff.mp hΘ).1
  unfold metricD
  positivity

/-- Definiteness of `metricD` on `Σ`. -/
theorem metricD_eq_zero_iff {Θ : SphericalState} (hΘ : Θ ∈ domainSigma) :
    metricD Θ = 0 ↔ Θ = 0 := by
  constructor
  · intro hm
    have hmem := mem_domainSigma_iff.mp hΘ
    have hρ0 : 0 ≤ rho Θ := hmem.1
    have h1 : 0 ≤ |delta Θ| := abs_nonneg _
    have h2 : 0 ≤ |gamma Θ| := abs_nonneg _
    have h3 : 0 ≤ |Real.tan (zeta Θ)| := abs_nonneg _
    have h4 : 0 ≤ |theta Θ| := abs_nonneg _
    have hm' : rho Θ + |delta Θ| + |gamma Θ| + |Real.tan (zeta Θ)| + |theta Θ| = 0 := hm
    have hρ : rho Θ = 0 := by linarith
    have hδ : delta Θ = 0 := abs_eq_zero.mp (by linarith)
    have hγ : gamma Θ = 0 := abs_eq_zero.mp (by linarith)
    have htan : Real.tan (zeta Θ) = 0 := abs_eq_zero.mp (by linarith)
    have hθ : theta Θ = 0 := abs_eq_zero.mp (by linarith)
    have hζ0 : zeta Θ = 0 := by
      have hIoo : zeta Θ ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hmem.2
      have hsin : Real.sin (zeta Θ) = 0 := by
        rw [Real.tan_eq_sin_div_cos] at htan
        exact (div_eq_zero_iff.mp htan).resolve_right (cos_zeta_pos_of_mem_domainOpenT hmem.2).ne'
      rw [← Real.arcsin_sin hIoo.1.le hIoo.2.le, hsin, Real.arcsin_zero]
    ext i
    fin_cases i <;> simp_all [rho, delta, gamma, zeta, theta]
  · rintro rfl
    exact metricD_zero

/-- The distance induced by the `𝒟`-coordinates `|ρ₁ - ρ₂| + |δ₁ - δ₂| + |γ₁ - γ₂| +
|tan ζ₁ - tan ζ₂| + |θ₁ - θ₂|`. -/
noncomputable def distD (Θ₁ Θ₂ : SphericalState) : ℝ :=
  |rho Θ₁ - rho Θ₂| + |delta Θ₁ - delta Θ₂| + |gamma Θ₁ - gamma Θ₂| +
    |Real.tan (zeta Θ₁) - Real.tan (zeta Θ₂)| + |theta Θ₁ - theta Θ₂|

theorem distD_def (Θ₁ Θ₂ : SphericalState) :
    distD Θ₁ Θ₂ = |rho Θ₁ - rho Θ₂| + |delta Θ₁ - delta Θ₂| + |gamma Θ₁ - gamma Θ₂| +
      |Real.tan (zeta Θ₁) - Real.tan (zeta Θ₂)| + |theta Θ₁ - theta Θ₂| := rfl

@[simp, grind =]
theorem distD_apply (Θ₁ Θ₂ : SphericalState) :
    distD Θ₁ Θ₂ = |rho Θ₁ - rho Θ₂| + |delta Θ₁ - delta Θ₂| + |gamma Θ₁ - gamma Θ₂| +
      |Real.tan (zeta Θ₁) - Real.tan (zeta Θ₂)| + |theta Θ₁ - theta Θ₂| := rfl

/-- Pointwise inequality `|ζ₁ - ζ₂| ≤ |tan ζ₁ - tan ζ₂|` on `(-π/2, π/2)`. -/
theorem abs_sub_le_abs_tan_sub {ζ₁ ζ₂ : ℝ} (h₁ : |ζ₁| < π / 2) (h₂ : |ζ₂| < π / 2) :
    |ζ₁ - ζ₂| ≤ |Real.tan ζ₁ - Real.tan ζ₂| := by
  wlog hle : ζ₁ ≤ ζ₂ generalizing ζ₁ ζ₂
  · rw [abs_sub_comm ζ₁ ζ₂, abs_sub_comm (Real.tan ζ₁) (Real.tan ζ₂)]
    exact this h₂ h₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hsub : Icc ζ₁ ζ₂ ⊆ Ioo (-(π / 2)) (π / 2) := by
    intro x hx
    exact ⟨(abs_lt.mp h₁).1.trans_le hx.1, hx.2.trans_lt (abs_lt.mp h₂).2⟩
  have hcont : ContinuousOn Real.tan (Icc ζ₁ ζ₂) := fun x hx ↦
    (Real.hasDerivAt_tan_of_mem_Ioo (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo ζ₁ ζ₂,
      HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := fun x hx ↦
    Real.hasDerivAt_tan_of_mem_Ioo (hsub (Ioo_subset_Icc_self hx))
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.tan _ hlt hcont hdiff
  have hc_cos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo (hsub (Ioo_subset_Icc_self hc))
  have hcos_sq_le : Real.cos c ^ 2 ≤ 1 := by
    have := Real.cos_le_one c
    have := hc_cos.le
    nlinarith
  have hslope_ge : 1 ≤ (Real.tan ζ₂ - Real.tan ζ₁) / (ζ₂ - ζ₁) := by
    rw [← hmv, one_le_div (sq_pos_of_pos hc_cos)]
    exact hcos_sq_le
  have hdiff_le : ζ₂ - ζ₁ ≤ Real.tan ζ₂ - Real.tan ζ₁ := by
    rwa [one_le_div (sub_pos.mpr hlt)] at hslope_ge
  rw [abs_sub_comm, abs_sub_comm (Real.tan ζ₁) (Real.tan ζ₂),
    abs_of_pos (sub_pos.mpr hlt), abs_of_pos (lt_of_lt_of_le (sub_pos.mpr hlt) hdiff_le)]
  exact hdiff_le

/-- Continuity with respect to the `distD` metric on `domainD`. -/
def IsContinuousOnDistD (f : SphericalState → ℝ) : Prop :=
  ∀ Θ ∈ domainD, ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
    ∀ Θ' ∈ domainD, distD Θ' Θ < η → |f Θ' - f Θ| < ε

theorem isContinuousOnDistD_def (f : SphericalState → ℝ) :
    IsContinuousOnDistD f = (∀ Θ ∈ domainD, ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ Θ' ∈ domainD, distD Θ' Θ < η → |f Θ' - f Θ| < ε) := rfl

@[grind =]
theorem isContinuousOnDistD_iff {f : SphericalState → ℝ} :
    IsContinuousOnDistD f ↔ ∀ Θ ∈ domainD, ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ Θ' ∈ domainD, distD Θ' Θ < η → |f Θ' - f Θ| < ε := Iff.rfl

/-- Any function continuous on `domainD` in the subspace Euclidean topology is continuous on
`domainD` with respect to `distD`. -/
theorem isContinuousOnDistD_of_continuousOn {f : SphericalState → ℝ}
    (hf : ContinuousOn f domainD) : IsContinuousOnDistD f := by
  intro Θ hΘ ε hε
  have hca : ContinuousWithinAt f domainD Θ := hf Θ hΘ
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hca ε hε
  refine ⟨δ / Real.sqrt 5, div_pos hδ (Real.sqrt_pos.mpr (by norm_num)), fun Θ' hΘ' hdist ↦ ?_⟩
  rw [← Real.dist_eq]
  apply hball hΘ'
  rw [dist_eq_norm]
  have h0 : |Θ'.ofLp 0 - Θ.ofLp 0| ≤ distD Θ' Θ := by
    have := abs_nonneg (delta Θ' - delta Θ)
    have := abs_nonneg (gamma Θ' - gamma Θ)
    have := abs_nonneg (Real.tan (zeta Θ') - Real.tan (zeta Θ))
    have := abs_nonneg (theta Θ' - theta Θ)
    unfold distD rho; linarith
  have h1 : |Θ'.ofLp 1 - Θ.ofLp 1| ≤ distD Θ' Θ := by
    have := abs_nonneg (rho Θ' - rho Θ)
    have := abs_nonneg (gamma Θ' - gamma Θ)
    have := abs_nonneg (Real.tan (zeta Θ') - Real.tan (zeta Θ))
    have := abs_nonneg (theta Θ' - theta Θ)
    unfold distD delta; linarith
  have h2 : |Θ'.ofLp 2 - Θ.ofLp 2| ≤ distD Θ' Θ := by
    have := abs_nonneg (rho Θ' - rho Θ)
    have := abs_nonneg (delta Θ' - delta Θ)
    have := abs_nonneg (Real.tan (zeta Θ') - Real.tan (zeta Θ))
    have := abs_nonneg (theta Θ' - theta Θ)
    unfold distD gamma; linarith
  have h3 : |Θ'.ofLp 3 - Θ.ofLp 3| ≤ distD Θ' Θ := by
    have hsub := abs_sub_le_abs_tan_sub (mem_domainD_iff.mp hΘ').2 (mem_domainD_iff.mp hΘ).2
    have := abs_nonneg (rho Θ' - rho Θ)
    have := abs_nonneg (delta Θ' - delta Θ)
    have := abs_nonneg (gamma Θ' - gamma Θ)
    have := abs_nonneg (theta Θ' - theta Θ)
    unfold distD zeta at *; linarith
  have h4 : |Θ'.ofLp 4 - Θ.ofLp 4| ≤ distD Θ' Θ := by
    have := abs_nonneg (rho Θ' - rho Θ)
    have := abs_nonneg (delta Θ' - delta Θ)
    have := abs_nonneg (gamma Θ' - gamma Θ)
    have := abs_nonneg (Real.tan (zeta Θ') - Real.tan (zeta Θ))
    unfold distD theta; linarith
  have hdist_nn : 0 ≤ distD Θ' Θ := by
    unfold distD; positivity
  have hsq0 : (Θ'.ofLp 0 - Θ.ofLp 0) ^ 2 ≤ distD Θ' Θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (Θ'.ofLp 1 - Θ.ofLp 1) ^ 2 ≤ distD Θ' Θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : (Θ'.ofLp 2 - Θ.ofLp 2) ^ 2 ≤ distD Θ' Θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hsq3 : (Θ'.ofLp 3 - Θ.ofLp 3) ^ 2 ≤ distD Θ' Θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hsq4 : (Θ'.ofLp 4 - Θ.ofLp 4) ^ 2 ≤ distD Θ' Θ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h4 2
  have hnorm_sq : ‖Θ' - Θ‖ ^ 2 ≤ 5 * distD Θ' Θ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_five, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith
  have hnorm_le : ‖Θ' - Θ‖ ≤ Real.sqrt 5 * distD Θ' Θ := by
    have h1 := Real.le_sqrt_of_sq_le hnorm_sq
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq hdist_nn] at h1
  have h5pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  calc ‖Θ' - Θ‖ ≤ Real.sqrt 5 * distD Θ' Θ := hnorm_le
    _ < Real.sqrt 5 * (δ / Real.sqrt 5) := mul_lt_mul_of_pos_left hdist h5pos
    _ = δ := mul_div_cancel₀ δ h5pos.ne'

/-! ## Control Gains -/

/-- Positive controller gains `(k₁, k₂, k₃, k₄, k₅) > 0` for the 3D spherical backstepping
feedback laws. -/
@[ext]
structure ControlGains where
  /-- Surge velocity gain `k₁ > 0`. -/
  k₁ : ℝ
  /-- Azimuth backstepping gain `k₂ > 0`. -/
  k₂ : ℝ
  /-- Elevation backstepping gain `k₃ > 0`. -/
  k₃ : ℝ
  /-- Yaw error damping gain `k₄ > 0`. -/
  k₄ : ℝ
  /-- Pitch error damping gain `k₅ > 0`. -/
  k₅ : ℝ
  /-- Positivity of `k₁`. -/
  hk₁ : 0 < k₁
  /-- Positivity of `k₂`. -/
  hk₂ : 0 < k₂
  /-- Positivity of `k₃`. -/
  hk₃ : 0 < k₃
  /-- Positivity of `k₄`. -/
  hk₄ : 0 < k₄
  /-- Positivity of `k₅`. -/
  hk₅ : 0 < k₅

/-- Simulation control gains `(k₁, k₂, k₃, k₄, k₅) = (0.6, 0.5, 0.25, 1, 0.5)`. -/
noncomputable def simGains : ControlGains where
  k₁ := 3 / 5
  k₂ := 1 / 2
  k₃ := 1 / 4
  k₄ := 1
  k₅ := 1 / 2
  hk₁ := by norm_num
  hk₂ := by norm_num
  hk₃ := by norm_num
  hk₄ := by norm_num
  hk₅ := by norm_num

/-! ## Kinematic Vector Fields and Coordinate Transformation -/

/-- Desingularized yaw input `r = r̃ cos θ`. -/
noncomputable def yawRate (rTilde θ : ℝ) : ℝ := rTilde * Real.cos θ

theorem yawRate_def (rTilde θ : ℝ) : yawRate rTilde θ = rTilde * Real.cos θ := rfl

@[simp, grind =]
theorem yawRate_apply (rTilde θ : ℝ) : yawRate rTilde θ = rTilde * Real.cos θ := rfl

/-- Cartesian 3D nonholonomic vehicle vector field with inputs `(v, q, r̃)` where
`r = r̃ cos θ` cancels the `1 / cos θ` factor in `ψ̇ = r / cos θ`. -/
noncomputable def cartesianField (v q rTilde : ℝ) (X : CartesianState) : CartesianState :=
  mkState
    (v * Real.cos (psiCoord X) * Real.cos (thetaCoord X))
    (v * Real.sin (psiCoord X) * Real.cos (thetaCoord X))
    (v * Real.sin (thetaCoord X))
    rTilde
    q

theorem cartesianField_def (v q rTilde : ℝ) (X : CartesianState) :
    cartesianField v q rTilde X =
      mkState (v * Real.cos (psiCoord X) * Real.cos (thetaCoord X))
        (v * Real.sin (psiCoord X) * Real.cos (thetaCoord X))
        (v * Real.sin (thetaCoord X)) rTilde q := rfl

/-- Spherical 3D nonholonomic vehicle vector field in `(ρ, δ, γ, ζ, θ)` with inputs
`(v, q, r̃)`. -/
noncomputable def sphericalField (v q rTilde : ℝ) (Θ : SphericalState) : SphericalState :=
  mkState
    (v * (Real.sin (theta Θ) * Real.sin (zeta Θ) -
      Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)))
    (v * Real.cos (theta Θ) / (rho Θ * Real.cos (zeta Θ)) * Real.sin (gamma Θ))
    (v * Real.cos (theta Θ) / (rho Θ * Real.cos (zeta Θ)) * Real.sin (gamma Θ) - rTilde)
    (v / rho Θ * (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
      Real.sin (theta Θ) * Real.cos (zeta Θ)))
    q

theorem sphericalField_def (v q rTilde : ℝ) (Θ : SphericalState) :
    sphericalField v q rTilde Θ =
      mkState
        (v * (Real.sin (theta Θ) * Real.sin (zeta Θ) -
          Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)))
        (v * Real.cos (theta Θ) / (rho Θ * Real.cos (zeta Θ)) * Real.sin (gamma Θ))
        (v * Real.cos (theta Θ) / (rho Θ * Real.cos (zeta Θ)) * Real.sin (gamma Θ) - rTilde)
        (v / rho Θ * (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
          Real.sin (theta Θ) * Real.cos (zeta Θ)))
        q := rfl

/-- Spherical 3D nonholonomic vehicle vector field parameterized by `(u_v, q, r̃)` where
`u_v = v / ρ` and `r̃ = r / cos θ`, remaining well-defined at `ρ = 0` on `Σ`. -/
noncomputable def sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    SphericalState :=
  mkState
    (rho Θ * u_v * (Real.sin (theta Θ) * Real.sin (zeta Θ) -
      Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)))
    (u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ))
    (u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ) - rTilde)
    (u_v * (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
      Real.sin (theta Θ) * Real.cos (zeta Θ)))
    q

theorem sphericalNormalizedField_def (u_v q rTilde : ℝ) (Θ : SphericalState) :
    sphericalNormalizedField u_v q rTilde Θ =
      mkState
        (rho Θ * u_v * (Real.sin (theta Θ) * Real.sin (zeta Θ) -
          Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)))
        (u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ))
        (u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ) - rTilde)
        (u_v * (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
          Real.sin (theta Θ) * Real.cos (zeta Θ)))
        q := rfl

@[simp]
theorem rho_sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    rho (sphericalNormalizedField u_v q rTilde Θ) =
      rho Θ * u_v * (Real.sin (theta Θ) * Real.sin (zeta Θ) -
        Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)) := rfl

@[simp]
theorem delta_sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    delta (sphericalNormalizedField u_v q rTilde Θ) =
      u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ) := rfl

@[simp]
theorem gamma_sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    gamma (sphericalNormalizedField u_v q rTilde Θ) =
      u_v * Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ) - rTilde := rfl

@[simp]
theorem zeta_sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    zeta (sphericalNormalizedField u_v q rTilde Θ) =
      u_v * (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
        Real.sin (theta Θ) * Real.cos (zeta Θ)) := rfl

@[simp]
theorem theta_sphericalNormalizedField (u_v q rTilde : ℝ) (Θ : SphericalState) :
    theta (sphericalNormalizedField u_v q rTilde Θ) = q := rfl

theorem sphericalNormalizedField_eq_sphericalField {u_v q rTilde : ℝ} {Θ : SphericalState}
    (hρ : rho Θ ≠ 0) :
    sphericalNormalizedField u_v q rTilde Θ =
      sphericalField (rho Θ * u_v) q rTilde Θ := by
  have hρ' : Θ.ofLp 0 ≠ 0 := hρ
  dsimp only [sphericalNormalizedField, sphericalField, mkState, rho, delta, gamma, zeta, theta]
  ext i
  fin_cases i
  all_goals dsimp
  all_goals field_simp [hρ']

theorem sphericalField_eq_sphericalNormalizedField {v q rTilde : ℝ} {Θ : SphericalState}
    (hρ : rho Θ ≠ 0) :
    sphericalField v q rTilde Θ =
      sphericalNormalizedField (v / rho Θ) q rTilde Θ := by
  have := sphericalNormalizedField_eq_sphericalField (u_v := v / rho Θ) (q := q)
    (rTilde := rTilde) hρ
  rw [mul_div_cancel₀ _ hρ] at this
  exact this.symm

/-- Spherical coordinates `(ρ, δ, γ, ζ, θ)` associated to Cartesian state `(x, y, z, ψ, θ)`. -/
noncomputable def sphericalOfCartesian (X : CartesianState) : SphericalState :=
  let x := xCoord X
  let y := yCoord X
  let z := zCoord X
  let ψ := psiCoord X
  let θ := thetaCoord X
  let ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  let δ := Complex.arg ((-x : ℂ) + (-y : ℂ) * Complex.I)
  mkState ρ δ (δ - ψ) (Real.arcsin (z / ρ)) θ

theorem sphericalOfCartesian_def (X : CartesianState) :
    sphericalOfCartesian X =
      mkState (Real.sqrt (xCoord X ^ 2 + yCoord X ^ 2 + zCoord X ^ 2))
        (Complex.arg ((-xCoord X : ℂ) + (-yCoord X : ℂ) * Complex.I))
        (Complex.arg ((-xCoord X : ℂ) + (-yCoord X : ℂ) * Complex.I) - psiCoord X)
        (Real.arcsin (zCoord X / Real.sqrt (xCoord X ^ 2 + yCoord X ^ 2 + zCoord X ^ 2)))
        (thetaCoord X) := rfl

@[simp]
theorem rho_sphericalOfCartesian (X : CartesianState) :
    rho (sphericalOfCartesian X) = Real.sqrt (xCoord X ^ 2 + yCoord X ^ 2 + zCoord X ^ 2) := rfl

@[simp]
theorem delta_sphericalOfCartesian (X : CartesianState) :
    delta (sphericalOfCartesian X) =
      Complex.arg ((-xCoord X : ℂ) + (-yCoord X : ℂ) * Complex.I) := rfl

@[simp]
theorem gamma_sphericalOfCartesian (X : CartesianState) :
    gamma (sphericalOfCartesian X) =
      Complex.arg ((-xCoord X : ℂ) + (-yCoord X : ℂ) * Complex.I) - psiCoord X := rfl

@[simp]
theorem zeta_sphericalOfCartesian (X : CartesianState) :
    zeta (sphericalOfCartesian X) =
      Real.arcsin (zCoord X / Real.sqrt (xCoord X ^ 2 + yCoord X ^ 2 + zCoord X ^ 2)) := rfl

@[simp]
theorem theta_sphericalOfCartesian (X : CartesianState) :
    theta (sphericalOfCartesian X) = thetaCoord X := rfl

/-- Cartesian state `(x, y, z, ψ, θ)` reconstructed from spherical coordinates
`(ρ, δ, γ, ζ, θ)`. -/
noncomputable def cartesianOfSpherical (Θ : SphericalState) : CartesianState :=
  mkState
    (-rho Θ * Real.cos (zeta Θ) * Real.cos (delta Θ))
    (-rho Θ * Real.cos (zeta Θ) * Real.sin (delta Θ))
    (rho Θ * Real.sin (zeta Θ))
    (delta Θ - gamma Θ)
    (theta Θ)

theorem cartesianOfSpherical_def (Θ : SphericalState) :
    cartesianOfSpherical Θ =
      mkState (-rho Θ * Real.cos (zeta Θ) * Real.cos (delta Θ))
        (-rho Θ * Real.cos (zeta Θ) * Real.sin (delta Θ))
        (rho Θ * Real.sin (zeta Θ)) (delta Θ - gamma Θ) (theta Θ) := rfl

@[simp]
theorem xCoord_cartesianOfSpherical (Θ : SphericalState) :
    xCoord (cartesianOfSpherical Θ) = -rho Θ * Real.cos (zeta Θ) * Real.cos (delta Θ) := rfl

@[simp]
theorem yCoord_cartesianOfSpherical (Θ : SphericalState) :
    yCoord (cartesianOfSpherical Θ) = -rho Θ * Real.cos (zeta Θ) * Real.sin (delta Θ) := rfl

@[simp]
theorem zCoord_cartesianOfSpherical (Θ : SphericalState) :
    zCoord (cartesianOfSpherical Θ) = rho Θ * Real.sin (zeta Θ) := rfl

@[simp]
theorem psiCoord_cartesianOfSpherical (Θ : SphericalState) :
    psiCoord (cartesianOfSpherical Θ) = delta Θ - gamma Θ := rfl

@[simp]
theorem thetaCoord_cartesianOfSpherical (Θ : SphericalState) :
    thetaCoord (cartesianOfSpherical Θ) = theta Θ := rfl

/-- Whenever `x² + y² > 0`, `sphericalOfCartesian X` lies in `domainD`. -/
theorem sphericalOfCartesian_mem_domainD {X : CartesianState}
    (hxy : 0 < xCoord X ^ 2 + yCoord X ^ 2) :
    sphericalOfCartesian X ∈ domainD := by
  set x := xCoord X
  set y := yCoord X
  set z := zCoord X
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hsum_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := add_pos_of_pos_of_nonneg hxy (sq_nonneg z)
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hsum_pos.le
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum_pos
  have hz_lt : |z / ρ| < 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos, ← abs_of_pos hρ_pos, ← sq_lt_sq, hρ_sq]
    linarith [hxy]
  have hζ_lt : |Real.arcsin (z / ρ)| < π / 2 := by
    rw [abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hz_lt).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hz_lt).2⟩
  dsimp only [domainD, sphericalOfCartesian, rho, zeta, mem_ofPred_eq, rho_mkState, zeta_mkState]
  exact ⟨hρ_pos, hζ_lt⟩

/-- Right-inverse identity `cartesianOfSpherical (sphericalOfCartesian X) = X` when
`x² + y² > 0`. -/
theorem cartesianOfSpherical_sphericalOfCartesian {X : CartesianState}
    (hxy : 0 < xCoord X ^ 2 + yCoord X ^ 2) :
    cartesianOfSpherical (sphericalOfCartesian X) = X := by
  set x := xCoord X
  set y := yCoord X
  set z := zCoord X
  set ψ := psiCoord X
  set θ := thetaCoord X
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  set w : ℂ := (-x : ℂ) + (-y : ℂ) * Complex.I
  set δ := Complex.arg w
  have hsum_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := add_pos_of_pos_of_nonneg hxy (sq_nonneg z)
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hsum_pos.le
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum_pos
  have hrxy_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
  have hw_norm : ‖w‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hsq : Complex.normSq w = x ^ 2 + y ^ 2 := by
      simp [w, Complex.normSq_apply]
      ring
    rw [Complex.norm_def, hsq]
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    linarith
  have hz_le : |z / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg x, sq_nonneg y])
  have hcos_ζ : Real.cos (Real.arcsin (z / ρ)) = Real.sqrt (x ^ 2 + y ^ 2) / ρ := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (z / ρ) ^ 2 = (x ^ 2 + y ^ 2) / ρ ^ 2 := by
      field_simp [hρ_pos.ne']
      linarith [hρ_sq]
    rw [h1, Real.sqrt_div (le_of_lt hxy), Real.sqrt_sq hρ_pos.le]
  have hsin_ζ : Real.sin (Real.arcsin (z / ρ)) = z / ρ :=
    Real.sin_arcsin (abs_le.mp hz_le).1 (abs_le.mp hz_le).2
  have hcos_δ : Real.cos δ = -x / Real.sqrt (x ^ 2 + y ^ 2) := by
    have h1 := Complex.cos_arg hw_ne
    change Real.cos δ = w.re / ‖w‖ at h1
    rw [hw_norm] at h1
    simpa [w] using h1
  have hsin_δ : Real.sin δ = -y / Real.sqrt (x ^ 2 + y ^ 2) := by
    have h1 := Complex.sin_arg w
    change Real.sin δ = w.im / ‖w‖ at h1
    rw [hw_norm] at h1
    simpa [w] using h1
  ext i
  fin_cases i
  · change -ρ * Real.cos (Real.arcsin (z / ρ)) * Real.cos δ = x
    rw [hcos_ζ, hcos_δ]
    field_simp [hρ_pos.ne', hrxy_pos.ne']
  · change -ρ * Real.cos (Real.arcsin (z / ρ)) * Real.sin δ = y
    rw [hcos_ζ, hsin_δ]
    field_simp [hρ_pos.ne', hrxy_pos.ne']
  · change ρ * Real.sin (Real.arcsin (z / ρ)) = z
    rw [hsin_ζ]
    field_simp [hρ_pos.ne']
  · change δ - (δ - ψ) = ψ
    ring
  · rfl

/-- Along any curve `Θ` in `domainD` solving the spherical kinematic ODEs, the reconstructed
Cartesian curve `cartesianOfSpherical ∘ Θ` solves the Cartesian 3D kinematic ODEs. -/
theorem hasDerivWithinAt_cartesianOfSpherical {Θ : ℝ → SphericalState} {s : Set ℝ} {t : ℝ}
    {v q rTilde : ℝ} (hΘ : Θ t ∈ domainD)
    (hd : HasDerivWithinAt Θ (sphericalField v q rTilde (Θ t)) s t) :
    HasDerivWithinAt (fun r ↦ cartesianOfSpherical (Θ r))
      (cartesianField v q rTilde (cartesianOfSpherical (Θ t))) s t := by
  have hρ_pos : 0 < rho (Θ t) := (mem_domainD_iff.mp hΘ).1
  have hcos_pos : 0 < Real.cos (zeta (Θ t)) := cos_zeta_pos_of_mem_domainD hΘ
  have hd0 : HasDerivWithinAt (fun r ↦ rho (Θ r))
      (v * (Real.sin (theta (Θ t)) * Real.sin (zeta (Θ t)) -
        Real.cos (theta (Θ t)) * Real.cos (zeta (Θ t)) * Real.cos (gamma (Θ t)))) s t :=
    hasDerivWithinAt_coord hd 0
  have hd1 : HasDerivWithinAt (fun r ↦ delta (Θ r))
      (v * Real.cos (theta (Θ t)) / (rho (Θ t) * Real.cos (zeta (Θ t))) *
        Real.sin (gamma (Θ t))) s t :=
    hasDerivWithinAt_coord hd 1
  have hd2 : HasDerivWithinAt (fun r ↦ gamma (Θ r))
      (v * Real.cos (theta (Θ t)) / (rho (Θ t) * Real.cos (zeta (Θ t))) *
        Real.sin (gamma (Θ t)) - rTilde) s t :=
    hasDerivWithinAt_coord hd 2
  have hd3 : HasDerivWithinAt (fun r ↦ zeta (Θ r))
      (v / rho (Θ t) * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
        Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t)))) s t :=
    hasDerivWithinAt_coord hd 3
  have hd4 : HasDerivWithinAt (fun r ↦ theta (Θ r)) q s t :=
    hasDerivWithinAt_coord hd 4
  have hcosζ : HasDerivWithinAt (fun r ↦ Real.cos (zeta (Θ r)))
      (-Real.sin (zeta (Θ t)) *
        (v / rho (Θ t) * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t :=
    hd3.cos.congr_deriv (by ring)
  have hsinζ : HasDerivWithinAt (fun r ↦ Real.sin (zeta (Θ r)))
      (Real.cos (zeta (Θ t)) *
        (v / rho (Θ t) * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t :=
    hd3.sin.congr_deriv (by ring)
  have hcosδ : HasDerivWithinAt (fun r ↦ Real.cos (delta (Θ r)))
      (-Real.sin (delta (Θ t)) *
        (v * Real.cos (theta (Θ t)) / (rho (Θ t) * Real.cos (zeta (Θ t))) *
          Real.sin (gamma (Θ t)))) s t :=
    hd1.cos.congr_deriv (by ring)
  have hsinδ : HasDerivWithinAt (fun r ↦ Real.sin (delta (Θ r)))
      (Real.cos (delta (Θ t)) *
        (v * Real.cos (theta (Θ t)) / (rho (Θ t) * Real.cos (zeta (Θ t))) *
          Real.sin (gamma (Θ t)))) s t :=
    hd1.sin.congr_deriv (by ring)
  have hsc : Real.sin (zeta (Θ t)) ^ 2 + Real.cos (zeta (Θ t)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hx : HasDerivWithinAt (fun r ↦ -rho (Θ r) * Real.cos (zeta (Θ r)) * Real.cos (delta (Θ r)))
      (v * Real.cos (delta (Θ t) - gamma (Θ t)) * Real.cos (theta (Θ t))) s t := by
    have hprod := (hd0.neg.mul hcosζ).mul hcosδ
    refine hprod.congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.neg_apply]
    rw [Real.cos_sub]
    field_simp [hρ_pos.ne', hcos_pos.ne']
    linear_combination
      v * Real.cos (theta (Θ t)) * Real.cos (gamma (Θ t)) * Real.cos (delta (Θ t)) * hsc
  have hy : HasDerivWithinAt (fun r ↦ -rho (Θ r) * Real.cos (zeta (Θ r)) * Real.sin (delta (Θ r)))
      (v * Real.sin (delta (Θ t) - gamma (Θ t)) * Real.cos (theta (Θ t))) s t := by
    have hprod := (hd0.neg.mul hcosζ).mul hsinδ
    refine hprod.congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.neg_apply]
    rw [Real.sin_sub]
    field_simp [hρ_pos.ne', hcos_pos.ne']
    linear_combination
      v * Real.cos (theta (Θ t)) * Real.cos (gamma (Θ t)) * Real.sin (delta (Θ t)) * hsc
  have hz : HasDerivWithinAt (fun r ↦ rho (Θ r) * Real.sin (zeta (Θ r)))
      (v * Real.sin (theta (Θ t))) s t := by
    have hprod := hd0.mul hsinζ
    refine hprod.congr_deriv ?_
    field_simp [hρ_pos.ne']
    linear_combination v * Real.sin (theta (Θ t)) * hsc
  have hψ : HasDerivWithinAt (fun r ↦ delta (Θ r) - gamma (Θ r)) rTilde s t := by
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  simpa [cartesianOfSpherical, cartesianField, psiCoord, thetaCoord] using
    hasDerivWithinAt_mkState hx hy hz hψ hd4

/-- Along a Cartesian solution curve `X` whose planar projection `(-x, -y)` lies in the complex
slit plane, the spherical transform `sphericalOfCartesian ∘ X` solves the spherical kinematic ODEs.
-/
theorem hasDerivAt_sphericalOfCartesian {X : ℝ → CartesianState} {t v q rTilde : ℝ}
    (hxy : 0 < xCoord (X t) ^ 2 + yCoord (X t) ^ 2)
    (hslit : (-xCoord (X t) : ℂ) + (-yCoord (X t) : ℂ) * Complex.I ∈ Complex.slitPlane)
    (hd : HasDerivAt X (cartesianField v q rTilde (X t)) t) :
    HasDerivAt (fun r ↦ sphericalOfCartesian (X r))
      (sphericalField v q rTilde (sphericalOfCartesian (X t))) t := by
  set x := xCoord (X t)
  set y := yCoord (X t)
  set z := zCoord (X t)
  set ψ := psiCoord (X t)
  set θ := thetaCoord (X t)
  set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  set w : ℂ := (-x : ℂ) + (-y : ℂ) * Complex.I
  set δ := Complex.arg w
  have hsum_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := add_pos_of_pos_of_nonneg hxy (sq_nonneg z)
  have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hsum_pos.le
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum_pos
  have hrxy_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hxy
  have hdx : HasDerivAt (fun r ↦ xCoord (X r)) (v * Real.cos ψ * Real.cos θ) t :=
    hasDerivAt_coord hd 0
  have hdy : HasDerivAt (fun r ↦ yCoord (X r)) (v * Real.sin ψ * Real.cos θ) t :=
    hasDerivAt_coord hd 1
  have hdz : HasDerivAt (fun r ↦ zCoord (X r)) (v * Real.sin θ) t :=
    hasDerivAt_coord hd 2
  have hdψ : HasDerivAt (fun r ↦ psiCoord (X r)) rTilde t :=
    hasDerivAt_coord hd 3
  have hdθ : HasDerivAt (fun r ↦ thetaCoord (X r)) q t :=
    hasDerivAt_coord hd 4
  have hsum_deriv : HasDerivAt (fun r ↦ xCoord (X r) ^ 2 + yCoord (X r) ^ 2 + zCoord (X r) ^ 2)
      (2 * x * (v * Real.cos ψ * Real.cos θ) + 2 * y * (v * Real.sin ψ * Real.cos θ) +
        2 * z * (v * Real.sin θ)) t := by
    have hx2 : HasDerivAt (fun r ↦ xCoord (X r) ^ 2) (2 * x * (v * Real.cos ψ * Real.cos θ)) t :=
      (hdx.fun_pow 2).congr_deriv (by ring)
    have hy2 : HasDerivAt (fun r ↦ yCoord (X r) ^ 2) (2 * y * (v * Real.sin ψ * Real.cos θ)) t :=
      (hdy.fun_pow 2).congr_deriv (by ring)
    have hz2 : HasDerivAt (fun r ↦ zCoord (X r) ^ 2) (2 * z * (v * Real.sin θ)) t :=
      (hdz.fun_pow 2).congr_deriv (by ring)
    exact (hx2.add hy2).add hz2
  have hρ_deriv : HasDerivAt (fun r ↦ Real.sqrt (xCoord (X r) ^ 2 + yCoord (X r) ^ 2 +
      zCoord (X r) ^ 2))
      ((x * (v * Real.cos ψ * Real.cos θ) + y * (v * Real.sin ψ * Real.cos θ) +
        z * (v * Real.sin θ)) / ρ) t := by
    refine (hsum_deriv.sqrt hsum_pos.ne').congr_deriv ?_
    ring
  have hw_deriv : HasDerivAt (fun r ↦ (-xCoord (X r) : ℂ) + (-yCoord (X r) : ℂ) * Complex.I)
      (((-(v * Real.cos ψ * Real.cos θ) : ℝ) : ℂ) +
        ((-(v * Real.sin ψ * Real.cos θ) : ℝ) : ℂ) * Complex.I) t := by
    have hxC : HasDerivAt (fun r ↦ (-xCoord (X r) : ℂ))
        ((-(v * Real.cos ψ * Real.cos θ) : ℝ) : ℂ) t := by
      have h := hdx.neg.ofReal_comp
      simpa only [Pi.neg_apply, Complex.ofReal_neg] using h
    have hyC : HasDerivAt (fun r ↦ (-yCoord (X r) : ℂ) * Complex.I)
        (((-(v * Real.sin ψ * Real.cos θ) : ℝ) : ℂ) * Complex.I) t := by
      have h := hdy.neg.ofReal_comp.mul_const Complex.I
      simpa only [Pi.neg_apply, Complex.ofReal_neg] using h
    exact hxC.add hyC
  have hlog := hw_deriv.clog_real hslit
  have harg_ev :
      (fun r ↦ Complex.arg ((-xCoord (X r) : ℂ) + (-yCoord (X r) : ℂ) * Complex.I)) =ᶠ[𝓝 t]
      (fun r ↦ (Complex.log ((-xCoord (X r) : ℂ) + (-yCoord (X r) : ℂ) * Complex.I)).im) :=
    Eventually.of_forall fun _ ↦ (Complex.log_im _).symm
  have hδ_deriv_raw : HasDerivAt
      (fun r ↦ Complex.arg ((-xCoord (X r) : ℂ) + (-yCoord (X r) : ℂ) * Complex.I))
      ((((-(v * Real.cos ψ * Real.cos θ) : ℝ) : ℂ) +
        ((-(v * Real.sin ψ * Real.cos θ) : ℝ) : ℂ) * Complex.I) / w).im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog).congr_of_eventuallyEq harg_ev
  have hw_norm : ‖w‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    have hsq : Complex.normSq w = x ^ 2 + y ^ 2 := by
      simp [w, Complex.normSq_apply]; ring
    rw [Complex.norm_def, hsq]
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hcos_δ : Real.cos δ = -x / Real.sqrt (x ^ 2 + y ^ 2) := by
    have h1 := Complex.cos_arg hw_ne
    change Real.cos δ = w.re / ‖w‖ at h1
    rw [hw_norm] at h1
    simpa [w] using h1
  have hsin_δ : Real.sin δ = -y / Real.sqrt (x ^ 2 + y ^ 2) := by
    have h1 := Complex.sin_arg w
    change Real.sin δ = w.im / ‖w‖ at h1
    rw [hw_norm] at h1
    simpa [w] using h1
  have hz_lt : |z / ρ| < 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos, ← abs_of_pos hρ_pos, ← sq_lt_sq, hρ_sq]
    linarith [hxy]
  have hcos_ζ : Real.cos (Real.arcsin (z / ρ)) = Real.sqrt (x ^ 2 + y ^ 2) / ρ := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (z / ρ) ^ 2 = (x ^ 2 + y ^ 2) / ρ ^ 2 := by
      field_simp [hρ_pos.ne']; linarith [hρ_sq]
    rw [h1, Real.sqrt_div hxy.le, Real.sqrt_sq hρ_pos.le]
  have hsin_ζ : Real.sin (Real.arcsin (z / ρ)) = z / ρ :=
    Real.sin_arcsin (abs_lt.mp hz_lt).1.le (abs_lt.mp hz_lt).2.le
  have hsin_cos_δ : Real.sin (δ - ψ) = Real.sin δ * Real.cos ψ - Real.cos δ * Real.sin ψ :=
    Real.sin_sub δ ψ
  have hcos_sub_δ : Real.cos (δ - ψ) = Real.cos δ * Real.cos ψ + Real.sin δ * Real.sin ψ :=
    Real.cos_sub δ ψ
  have hρ_eq : (x * (v * Real.cos ψ * Real.cos θ) + y * (v * Real.sin ψ * Real.cos θ) +
      z * (v * Real.sin θ)) / ρ =
      v * (Real.sin θ * Real.sin (Real.arcsin (z / ρ)) -
        Real.cos θ * Real.cos (Real.arcsin (z / ρ)) * Real.cos (δ - ψ)) := by
    rw [hsin_ζ, hcos_ζ, hcos_sub_δ, hcos_δ, hsin_δ]
    field_simp [hρ_pos.ne', hrxy_pos.ne']
    ring
  have hδ_eq : ((((-(v * Real.cos ψ * Real.cos θ) : ℝ) : ℂ) +
      ((-(v * Real.sin ψ * Real.cos θ) : ℝ) : ℂ) * Complex.I) / w).im =
      v * Real.cos θ / (ρ * Real.cos (Real.arcsin (z / ρ))) * Real.sin (δ - ψ) := by
    have hnormSq_w : Complex.normSq w = x ^ 2 + y ^ 2 := by
      simp [w, Complex.normSq_apply]; ring
    rw [Complex.div_im, hnormSq_w]
    have hre : w.re = -x := by simp [w]
    have him : w.im = -y := by simp [w]
    rw [hre, him]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_add]
    rw [hcos_ζ, hsin_cos_δ, hcos_δ, hsin_δ]
    have hsq_xy : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
    field_simp [hρ_pos.ne', hrxy_pos.ne', hxy.ne']
    linear_combination
      (x * v * Real.cos θ * Real.sin ψ - y * v * Real.cos θ * Real.cos ψ) * hsq_xy
  have hzdiv_deriv : HasDerivAt
      (fun r ↦ zCoord (X r) / Real.sqrt (xCoord (X r) ^ 2 + yCoord (X r) ^ 2 + zCoord (X r) ^ 2))
      ((v * Real.sin θ * ρ - z * ((x * (v * Real.cos ψ * Real.cos θ) +
        y * (v * Real.sin ψ * Real.cos θ) + z * (v * Real.sin θ)) / ρ)) / ρ ^ 2) t :=
    hdz.div hρ_deriv hρ_pos.ne'
  have hζ_deriv_raw : HasDerivAt
      (fun r ↦ Real.arcsin (zCoord (X r) /
        Real.sqrt (xCoord (X r) ^ 2 + yCoord (X r) ^ 2 + zCoord (X r) ^ 2)))
      ((1 / Real.sqrt (1 - (z / ρ) ^ 2)) *
        ((v * Real.sin θ * ρ - z * ((x * (v * Real.cos ψ * Real.cos θ) +
          y * (v * Real.sin ψ * Real.cos θ) + z * (v * Real.sin θ)) / ρ)) / ρ ^ 2)) t := by
    have hcomp := (Real.hasDerivAt_arcsin (x := z / ρ) (abs_lt.mp hz_lt).1.ne'
      (abs_lt.mp hz_lt).2.ne).comp t hzdiv_deriv
    change HasDerivAt (fun r ↦ Real.arcsin (zCoord (X r) /
      Real.sqrt (xCoord (X r) ^ 2 + yCoord (X r) ^ 2 + zCoord (X r) ^ 2))) _ t at hcomp
    refine hcomp.congr_deriv ?_
    have hsubpos : 0 < 1 - (z / ρ) ^ 2 := by
      have : (z / ρ) ^ 2 < 1 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hz_lt (abs_nonneg _) (by norm_num : 2 ≠ 0)
      linarith
    field_simp [hρ_pos.ne', hsubpos.ne']
  have hζ_eq : (1 / Real.sqrt (1 - (z / ρ) ^ 2)) *
      ((v * Real.sin θ * ρ - z * ((x * (v * Real.cos ψ * Real.cos θ) +
        y * (v * Real.sin ψ * Real.cos θ) + z * (v * Real.sin θ)) / ρ)) / ρ ^ 2) =
      v / ρ * (Real.cos θ * Real.sin (Real.arcsin (z / ρ)) * Real.cos (δ - ψ) +
        Real.sin θ * Real.cos (Real.arcsin (z / ρ))) := by
    have hsqrt1 : Real.sqrt (1 - (z / ρ) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / ρ := by
      have h1 : 1 - (z / ρ) ^ 2 = (x ^ 2 + y ^ 2) / ρ ^ 2 := by
        field_simp [hρ_pos.ne']; linarith [hρ_sq]
      rw [h1, Real.sqrt_div hxy.le, Real.sqrt_sq hρ_pos.le]
    rw [hsqrt1, hsin_ζ, hcos_ζ, hcos_sub_δ, hcos_δ, hsin_δ]
    field_simp [hρ_pos.ne', hrxy_pos.ne']
    have hsq_xy : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy.le
    linear_combination v * Real.sin θ * (hρ_sq - hsq_xy)
  have hρ_deriv' := hρ_deriv.congr_deriv hρ_eq
  have hδ_deriv' := hδ_deriv_raw.congr_deriv hδ_eq
  have hγ_deriv' : HasDerivAt
      (fun r ↦ Complex.arg ((-xCoord (X r) : ℂ) + (-yCoord (X r) : ℂ) * Complex.I) -
        psiCoord (X r))
      (v * Real.cos θ / (ρ * Real.cos (Real.arcsin (z / ρ))) * Real.sin (δ - ψ) - rTilde) t :=
    hδ_deriv'.sub hdψ
  have hζ_deriv' := hζ_deriv_raw.congr_deriv hζ_eq
  dsimp only [sphericalOfCartesian, sphericalField, rho, delta, gamma, zeta, theta]
  change HasDerivAt (fun r ↦ mkState _ _ _ _ _) (mkState _ _ _ _ _) t
  exact hasDerivAt_mkState hρ_deriv' hδ_deriv' hγ_deriv' hζ_deriv' hdθ

/-! ## Stability and Control Lyapunov Function Definitions -/

/-- Global exponential stability (GES) on `domainD` for feedback `(v, q, r̃)` (with
`r = r̃ cos θ`): the feedback `(v, q, r)` is continuous on `domainD` with respect to `distD`,
every initial state in `domainD` admits a unique global forward solution on `[t₀, ∞)` staying in
`domainD`, and all solutions satisfy `|Θ(t)|_𝒟 ≤ K |Θ(t₀)|_𝒟 e^{-λ (t - t₀)}`. -/
def IsGESFeedback (v q rTilde : SphericalState → ℝ) : Prop :=
  IsContinuousOnDistD v ∧ IsContinuousOnDistD q ∧
    IsContinuousOnDistD (fun Θ ↦ yawRate (rTilde Θ) (theta Θ)) ∧
    IsContinuousOnDistD rTilde ∧
    ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
      (∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD,
        ∃ Θ : ℝ → SphericalState,
          Θ t₀ = Θ₀ ∧
          (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
            HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
              (Ici t₀) t) ∧
          (∀ Θ' : ℝ → SphericalState, Θ' t₀ = Θ₀ →
            (∀ t ∈ Ici t₀, Θ' t ∈ domainD ∧
              HasDerivWithinAt Θ' (sphericalField (v (Θ' t)) (q (Θ' t)) (rTilde (Θ' t)) (Θ' t))
                (Ici t₀) t) →
            EqOn Θ' Θ (Ici t₀))) ∧
      (∀ t₀ : ℝ, ∀ Θ : ℝ → SphericalState,
        (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
          HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
            (Ici t₀) t) →
        ∀ t ∈ Ici t₀, metricD (Θ t) ≤ K * metricD (Θ t₀) * Real.exp (-lam * (t - t₀)))

theorem isGESFeedback_def (v q rTilde : SphericalState → ℝ) :
    IsGESFeedback v q rTilde =
      (IsContinuousOnDistD v ∧ IsContinuousOnDistD q ∧
        IsContinuousOnDistD (fun Θ ↦ yawRate (rTilde Θ) (theta Θ)) ∧
        IsContinuousOnDistD rTilde ∧
        ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          (∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD,
            ∃ Θ : ℝ → SphericalState,
              Θ t₀ = Θ₀ ∧
              (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
                HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
                  (Ici t₀) t) ∧
              (∀ Θ' : ℝ → SphericalState, Θ' t₀ = Θ₀ →
                (∀ t ∈ Ici t₀, Θ' t ∈ domainD ∧
                  HasDerivWithinAt Θ'
                    (sphericalField (v (Θ' t)) (q (Θ' t)) (rTilde (Θ' t)) (Θ' t)) (Ici t₀) t) →
                EqOn Θ' Θ (Ici t₀))) ∧
          (∀ t₀ : ℝ, ∀ Θ : ℝ → SphericalState,
            (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
              HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
                (Ici t₀) t) →
            ∀ t ∈ Ici t₀, metricD (Θ t) ≤ K * metricD (Θ t₀) * Real.exp (-lam * (t - t₀)))) :=
  rfl

@[grind =]
theorem isGESFeedback_iff {v q rTilde : SphericalState → ℝ} :
    IsGESFeedback v q rTilde ↔
      IsContinuousOnDistD v ∧ IsContinuousOnDistD q ∧
        IsContinuousOnDistD (fun Θ ↦ yawRate (rTilde Θ) (theta Θ)) ∧
        IsContinuousOnDistD rTilde ∧
        ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          (∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD,
            ∃ Θ : ℝ → SphericalState,
              Θ t₀ = Θ₀ ∧
              (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
                HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
                  (Ici t₀) t) ∧
              (∀ Θ' : ℝ → SphericalState, Θ' t₀ = Θ₀ →
                (∀ t ∈ Ici t₀, Θ' t ∈ domainD ∧
                  HasDerivWithinAt Θ'
                    (sphericalField (v (Θ' t)) (q (Θ' t)) (rTilde (Θ' t)) (Θ' t)) (Ici t₀) t) →
                EqOn Θ' Θ (Ici t₀))) ∧
          (∀ t₀ : ℝ, ∀ Θ : ℝ → SphericalState,
            (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
              HasDerivWithinAt Θ (sphericalField (v (Θ t)) (q (Θ t)) (rTilde (Θ t)) (Θ t))
                (Ici t₀) t) →
            ∀ t ∈ Ici t₀, metricD (Θ t) ≤ K * metricD (Θ t₀) * Real.exp (-lam * (t - t₀))) :=
  Iff.rfl

/-- Strict control Lyapunov function (CLF) on `Σ = {ρ ≥ 0} × {|ζ| < π / 2}` for the spherical
vehicle dynamics: `V` is `C¹` on a neighborhood of `Σ`, admits class-`𝒦` comparison bounds in
`|Θ|_𝒟`, and admits `(v/ρ, q, r/cos θ) ∈ ℝ³` making `V̇(Θ) < 0` for every nonzero `Θ ∈ Σ`. -/
def IsStrictCLF (V : SphericalState → ℝ) : Prop :=
  ContDiffOn ℝ 1 V domainOpenT ∧
    (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
      ∀ Θ ∈ domainSigma, α₁ (metricD Θ) ≤ V Θ ∧ V Θ ≤ α₂ (metricD Θ)) ∧
    (∀ Θ ∈ domainSigma, Θ ≠ 0 →
      ∃ u q rTilde : ℝ, fderiv ℝ V Θ (sphericalNormalizedField u q rTilde Θ) < 0)

theorem isStrictCLF_def (V : SphericalState → ℝ) :
    IsStrictCLF V =
      (ContDiffOn ℝ 1 V domainOpenT ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
          ∀ Θ ∈ domainSigma, α₁ (metricD Θ) ≤ V Θ ∧ V Θ ≤ α₂ (metricD Θ)) ∧
        (∀ Θ ∈ domainSigma, Θ ≠ 0 →
          ∃ u q rTilde : ℝ, fderiv ℝ V Θ (sphericalNormalizedField u q rTilde Θ) < 0)) := rfl

@[grind =]
theorem isStrictCLF_iff {V : SphericalState → ℝ} :
    IsStrictCLF V ↔
      ContDiffOn ℝ 1 V domainOpenT ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
          ∀ Θ ∈ domainSigma, α₁ (metricD Θ) ≤ V Θ ∧ V Θ ≤ α₂ (metricD Θ)) ∧
        (∀ Θ ∈ domainSigma, Θ ≠ 0 →
          ∃ u q rTilde : ℝ, fderiv ℝ V Θ (sphericalNormalizedField u q rTilde Θ) < 0) := Iff.rfl

end Papers.arxiv_2609_24192
