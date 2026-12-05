module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Bornology.Basic

/-!
# Time-Harmonic Maxwell Problem, Cartesian PML Truncation, and Variational Formulation

This module formalizes the continuous electromagnetic formulation of the time-harmonic Maxwell
radiation problem, its Cartesian perfectly matched layer (PML) truncation, and its complex
sesquilinear $H_0(\mathrm{curl}; \Omega)$ variational formulation under standard Lean axioms.
Concrete $(0, 1)^3$ non-Hermitianness, high-frequency indefiniteness, and strong/weak solution
witnesses are in `Papers.arxiv_2608_22903.PMLMaxwellCube`.

## Main declarations

* Free-space radiation problem and curl-curl elimination:
  `Papers.arxiv_2608_22903.freeSpaceWavenumber`,
  `Papers.arxiv_2608_22903.freeSpaceImpedance`,
  `Papers.arxiv_2608_22903.electricSource`,
  `Papers.arxiv_2608_22903.SatisfiesIsotropicMaxwell`,
  `Papers.arxiv_2608_22903.SatisfiesElectricCurlCurl`,
  `Papers.arxiv_2608_22903.satisfiesElectricCurlCurl_of_satisfiesIsotropicMaxwell`,
  `Papers.arxiv_2608_22903.satisfiesIsotropicMaxwell_of_satisfiesElectricCurlCurl`,
  `Papers.arxiv_2608_22903.exists_satisfiesIsotropicMaxwell_iff_satisfiesElectricCurlCurl`,
  `Papers.arxiv_2608_22903.SatisfiesSilverMuller`,
  `Papers.arxiv_2608_22903.exists_satisfiesSilverMuller_compactSupport`.
* Cartesian PML complex coordinate stretching and anisotropic material tensors:
  `Papers.arxiv_2608_22903.pmlStretchFactor`,
  `Papers.arxiv_2608_22903.pmlStretchedCoord`,
  `Papers.arxiv_2608_22903.norm_exp_I_mul_k_mul_pmlStretchedCoord_lt_one`,
  `Papers.arxiv_2608_22903.pmlQuadraticProfile`,
  `Papers.arxiv_2608_22903.pmlTensor`,
  `Papers.arxiv_2608_22903.pmlPermittivity`,
  `Papers.arxiv_2608_22903.pmlPermeability`,
  `Papers.arxiv_2608_22903.det_pmlTensor`,
  `Papers.arxiv_2608_22903.pmlTensor_inv`,
  `Papers.arxiv_2608_22903.isSymm_pmlTensor`,
  `Papers.arxiv_2608_22903.exists_not_isHermitian_pmlTensor`,
  `Papers.arxiv_2608_22903.SatisfiesStrongPMLMaxwell`,
  `Papers.arxiv_2608_22903.satisfiesElectricCurlCurl_of_satisfiesStrongPMLMaxwell`.
* $H_0(\mathrm{curl}; \Omega)$ variational formulation and complex symmetry:
  `Papers.arxiv_2608_22903.MemH0Curl`,
  `Papers.arxiv_2608_22903.h0CurlSubmodule`,
  `Papers.arxiv_2608_22903.physicsVecDot`,
  `Papers.arxiv_2608_22903.l2OmegaInner`,
  `Papers.arxiv_2608_22903.pmlWeakForm`,
  `Papers.arxiv_2608_22903.IsWeakPMLSolution`,
  `Papers.arxiv_2608_22903.pmlWeakForm_realToComplexVec_comm`.

## Source correspondence

Corresponds to `maxwell3g.tex` (`\label{sec:maxwell-discretization}`,
Subsections 2.1--2.3, lines 69--201):
* `\label{eq:maxwell-electric-exterior}`: `freeSpaceWavenumber`, `electricSource`,
  `SatisfiesIsotropicMaxwell`, `SatisfiesElectricCurlCurl`,
  `satisfiesElectricCurlCurl_of_satisfiesIsotropicMaxwell`,
  `satisfiesIsotropicMaxwell_of_satisfiesElectricCurlCurl`.
* `\label{eq:silver-muller}`: `freeSpaceImpedance`, `SatisfiesSilverMuller`,
  `satisfiesSilverMuller_of_radial_bound`, `exists_satisfiesSilverMuller_compactSupport`.
* `\label{eq:pml-stretch}`: `pmlStretchFactor`, `pmlStretchedCoord`,
  `hasDerivAt_pmlStretchedCoord`, `norm_exp_I_mul_k_mul_pmlStretchedCoord_lt_one`.
* `\label{eq:pml-profile}`: `pmlQuadraticProfile`, `pmlQuadraticProfile_pos`,
  `pmlQuadraticProfile_at_outer_boundary`.
* `\label{eq:pml-tensors}`: `pmlTensor`, `pmlPermittivity`, `pmlPermeability`, `det_pmlTensor`,
  `pmlTensor_inv`, `isSymm_pmlTensor`, `exists_not_isHermitian_pmlTensor`.
* `\label{eq:maxwell-pml-strong}`: `SatisfiesStrongPMLMaxwell`,
  `satisfiesElectricCurlCurl_of_satisfiesStrongPMLMaxwell`.
* `\label{eq:maxwell-pml-weak}`: `MemH0Curl`, `h0CurlSubmodule`, `physicsVecDot`, `l2OmegaInner`,
  `pmlWeakForm`, `IsWeakPMLSolution`, `pmlWeakForm_realToComplexVec_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22903

open Matrix MeasureTheory
open scoped Matrix

/-! ### Unconditional Scalar Homogeneity and Real Embedding of Fr\'echet Curl -/

/-- Complex scalar multiplication commutes with `Electromagnetism.partialDerivC` unconditionally. -/
private theorem partialDerivC_const_mul_unconditional (c : ℂ) (g : Electromagnetism.Vec3R → ℂ)
    (x : Electromagnetism.Vec3R) (i : Fin 3) :
    Electromagnetism.partialDerivC i (fun y ↦ c * g y) x =
      c * Electromagnetism.partialDerivC i g x := by
  by_cases hc : c = 0
  · subst hc; simp [Electromagnetism.partialDerivC_def]
  · by_cases hg : DifferentiableAt ℝ g x
    · exact Electromagnetism.partialDerivC_smul_complex c hg i
    · have hncg : ¬ DifferentiableAt ℝ (fun y ↦ c * g y) x := fun hcg ↦ by
        let Linv : ℂ →L[ℝ] ℂ := (c⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        have hcomp : DifferentiableAt ℝ (fun y ↦ Linv (c * g y)) x :=
          Linv.differentiableAt.comp x hcg
        have heq : (fun y ↦ Linv (c * g y)) = g := by
          ext y; change c⁻¹ * (c * g y) = g y; exact inv_mul_cancel_left₀ hc (g y)
        exact hg (heq ▸ hcomp)
      simp [Electromagnetism.partialDerivC_def, fderiv_zero_of_not_differentiableAt hg,
        fderiv_zero_of_not_differentiableAt hncg]

/-- Complex scalar multiplication commutes with `Electromagnetism.curl3DC` unconditionally. -/
private theorem curl3DC_smul_unconditional (c : ℂ)
    (u : Electromagnetism.Vec3R → Electromagnetism.Vec3C) (x : Electromagnetism.Vec3R) :
    Electromagnetism.curl3DC (fun y ↦ c • u y) x = c • Electromagnetism.curl3DC u x := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Electromagnetism.curl3DC_apply_zero, Pi.smul_apply, smul_eq_mul,
      partialDerivC_const_mul_unconditional]; ring
  · simp only [Fin.mk_one, Electromagnetism.curl3DC_apply_one, Pi.smul_apply, smul_eq_mul,
      partialDerivC_const_mul_unconditional]; ring
  · simp only [Fin.reduceFinMk, Electromagnetism.curl3DC_apply_two, Pi.smul_apply, smul_eq_mul,
      partialDerivC_const_mul_unconditional]; ring

/-- Real-to-complex embedding commutes with `Electromagnetism.partialDerivC` unconditionally. -/
private theorem partialDerivC_ofReal_unconditional (g : Electromagnetism.Vec3R → ℝ)
    (x : Electromagnetism.Vec3R) (i : Fin 3) :
    Electromagnetism.partialDerivC i (fun y ↦ (g y : ℂ)) x =
      ((Electromagnetism.partialDerivC i g x : ℝ) : ℂ) := by
  by_cases hg : DifferentiableAt ℝ g x
  · have hfd : HasFDerivAt (fun y ↦ (g y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
    rw [Electromagnetism.partialDerivC_def, Electromagnetism.partialDerivC_def, hfd.fderiv]; rfl
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x := fun hcg ↦
      hg (Complex.reCLM.differentiableAt.comp x hcg)
    simp [Electromagnetism.partialDerivC_def, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hng]

/-- Real three-dimensional curl $\nabla \times \varphi$ on $\mathbb{R}^3$-valued vector fields. -/
private noncomputable def curl3DR (φ : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3R :=
  ![Electromagnetism.partialDerivC 1 (fun y ↦ φ y 2) x -
      Electromagnetism.partialDerivC 2 (fun y ↦ φ y 1) x,
    Electromagnetism.partialDerivC 2 (fun y ↦ φ y 0) x -
      Electromagnetism.partialDerivC 0 (fun y ↦ φ y 2) x,
    Electromagnetism.partialDerivC 0 (fun y ↦ φ y 1) x -
      Electromagnetism.partialDerivC 1 (fun y ↦ φ y 0) x]

/-- The complex curl of an embedded real vector field equals the embedded real curl. -/
private theorem curl3DC_realToComplexVec (φ : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (x : Electromagnetism.Vec3R) :
    Electromagnetism.curl3DC (fun y ↦ Electromagnetism.realToComplexVec (φ y)) x =
      Electromagnetism.realToComplexVec (curl3DR φ x) := by
  ext i; fin_cases i <;> simp [curl3DR, partialDerivC_ofReal_unconditional]

/-! ### Radiation Problem, Curl-Curl Elimination, and Silver--Muller Condition -/

/-- Free-space wavenumber $k_0 = \omega \sqrt{\varepsilon_0 \mu_0}$. -/
noncomputable def freeSpaceWavenumber (ω ε₀ μ₀ : ℝ) : ℝ := ω * Real.sqrt (ε₀ * μ₀)
lemma freeSpaceWavenumber_def (ω ε₀ μ₀ : ℝ) :
    freeSpaceWavenumber ω ε₀ μ₀ = ω * Real.sqrt (ε₀ * μ₀) := rfl
@[simp, grind =] lemma freeSpaceWavenumber_apply (ω ε₀ μ₀ : ℝ) :
    freeSpaceWavenumber ω ε₀ μ₀ = ω * Real.sqrt (ε₀ * μ₀) := rfl

theorem freeSpaceWavenumber_pos {ω ε₀ μ₀ : ℝ} (hω : 0 < ω) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) :
    0 < freeSpaceWavenumber ω ε₀ μ₀ :=
  mul_pos hω (Real.sqrt_pos.mpr (mul_pos hε₀ hμ₀))

theorem freeSpaceWavenumber_nonneg {ω ε₀ μ₀ : ℝ} (hω : 0 ≤ ω) :
    0 ≤ freeSpaceWavenumber ω ε₀ μ₀ :=
  mul_nonneg hω (Real.sqrt_nonneg _)

theorem freeSpaceWavenumber_ne_zero {ω ε₀ μ₀ : ℝ} (hω : 0 < ω) (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) :
    freeSpaceWavenumber ω ε₀ μ₀ ≠ 0 :=
  (freeSpaceWavenumber_pos hω hε₀ hμ₀).ne'

/-- Free-space wave impedance $\eta_0 = \sqrt{\mu_0 / \varepsilon_0}$. -/
noncomputable def freeSpaceImpedance (ε₀ μ₀ : ℝ) : ℝ := Real.sqrt (μ₀ / ε₀)
lemma freeSpaceImpedance_def (ε₀ μ₀ : ℝ) :
    freeSpaceImpedance ε₀ μ₀ = Real.sqrt (μ₀ / ε₀) := rfl
@[simp, grind =] lemma freeSpaceImpedance_apply (ε₀ μ₀ : ℝ) :
    freeSpaceImpedance ε₀ μ₀ = Real.sqrt (μ₀ / ε₀) := rfl

theorem freeSpaceImpedance_pos {ε₀ μ₀ : ℝ} (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) :
    0 < freeSpaceImpedance ε₀ μ₀ :=
  Real.sqrt_pos.mpr (div_pos hμ₀ hε₀)

theorem freeSpaceImpedance_nonneg (ε₀ μ₀ : ℝ) : 0 ≤ freeSpaceImpedance ε₀ μ₀ :=
  Real.sqrt_nonneg _

theorem freeSpaceImpedance_ne_zero {ε₀ μ₀ : ℝ} (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) :
    freeSpaceImpedance ε₀ μ₀ ≠ 0 :=
  (freeSpaceImpedance_pos hε₀ hμ₀).ne'

/-- Squared wavenumber identity $k_0^2 = \omega^2 \varepsilon_0 \mu_0$. -/
theorem freeSpaceWavenumber_sq (ω : ℝ) {ε₀ μ₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hμ₀ : 0 ≤ μ₀) :
    freeSpaceWavenumber ω ε₀ μ₀ ^ 2 = ω ^ 2 * ε₀ * μ₀ := by
  rw [freeSpaceWavenumber_def, mul_pow, Real.sq_sqrt (mul_nonneg hε₀ hμ₀)]; ring

/-- Product identity $k_0 \eta_0 = \omega \mu_0$. -/
theorem freeSpaceWavenumber_mul_freeSpaceImpedance (ω : ℝ) {ε₀ μ₀ : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 ≤ μ₀) :
    freeSpaceWavenumber ω ε₀ μ₀ * freeSpaceImpedance ε₀ μ₀ = ω * μ₀ := by
  rw [freeSpaceWavenumber_def, freeSpaceImpedance_def, mul_assoc,
    ← Real.sqrt_mul (mul_nonneg hε₀.le hμ₀)]
  have hmul : ε₀ * μ₀ * (μ₀ / ε₀) = μ₀ ^ 2 := by field_simp [hε₀.ne']
  rw [hmul, Real.sqrt_sq hμ₀]

/-- Quotient identity $k_0 / \eta_0 = \omega \varepsilon_0$. -/
theorem freeSpaceWavenumber_div_freeSpaceImpedance (ω : ℝ) {ε₀ μ₀ : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) :
    freeSpaceWavenumber ω ε₀ μ₀ / freeSpaceImpedance ε₀ μ₀ = ω * ε₀ := by
  rw [div_eq_iff (freeSpaceImpedance_ne_zero hε₀ hμ₀),
    freeSpaceWavenumber_def, freeSpaceImpedance_def, mul_assoc]
  congr 1
  calc Real.sqrt (ε₀ * μ₀)
      = Real.sqrt (ε₀ ^ 2 * (μ₀ / ε₀)) := by congr 1; field_simp [hε₀.ne']
    _ = ε₀ * Real.sqrt (μ₀ / ε₀) := by rw [Real.sqrt_mul (sq_nonneg ε₀), Real.sqrt_sq hε₀.le]

/-- Scaled electric-field source term $f(x) = i \omega \mu_0 J(x)$. -/
def electricSource (ω μ₀ : ℝ) (J : Electromagnetism.Vec3R → Electromagnetism.Vec3C)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Vec3C :=
  (Complex.I * (ω : ℂ) * (μ₀ : ℂ)) • J x
lemma electricSource_def (ω μ₀ : ℝ) (J : Electromagnetism.Vec3R → Electromagnetism.Vec3C)
    (x : Electromagnetism.Vec3R) :
    electricSource ω μ₀ J x = (Complex.I * (ω : ℂ) * (μ₀ : ℂ)) • J x := rfl
@[simp, grind =] lemma electricSource_apply (ω μ₀ : ℝ)
    (J : Electromagnetism.Vec3R → Electromagnetism.Vec3C) (x : Electromagnetism.Vec3R) :
    electricSource ω μ₀ J x = (Complex.I * (ω : ℂ) * (μ₀ : ℂ)) • J x := rfl
lemma electricSource_zero (ω μ₀ : ℝ) (x : Electromagnetism.Vec3R) :
    electricSource ω μ₀ 0 x = 0 := by simp
lemma electricSource_add (ω μ₀ : ℝ) (J₁ J₂ : Electromagnetism.Vec3R → Electromagnetism.Vec3C)
    (x : Electromagnetism.Vec3R) :
    electricSource ω μ₀ (J₁ + J₂) x = electricSource ω μ₀ J₁ x + electricSource ω μ₀ J₂ x := by
  simp [smul_add]
lemma electricSource_smul (ω μ₀ : ℝ) (c : ℂ)
    (J : Electromagnetism.Vec3R → Electromagnetism.Vec3C) (x : Electromagnetism.Vec3R) :
    electricSource ω μ₀ (c • J) x = c • electricSource ω μ₀ J x := by
  simp only [electricSource_apply, Pi.smul_apply]; rw [smul_comm]

/-- First-order time-harmonic Maxwell system in an isotropic physical medium on
$\Omega \subseteq \mathbb{R}^3$ under $\exp(-i \omega t)$:
$\nabla \times E = i \omega \mu_0 \mu_r H$ and
$\nabla \times H = -i \omega \varepsilon_0 \varepsilon_r E + J$. -/
def SatisfiesIsotropicMaxwell (Ω : Set Electromagnetism.Vec3R) (ω ε₀ μ₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ)
    (J E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  Electromagnetism.SatisfiesComplexMaxwellEquations Ω
    (fun x ↦ ((ε₀ * ε_r x : ℝ) : ℂ) • (1 : Electromagnetism.Mat3C))
    (fun x ↦ ((μ₀ * μ_r x : ℝ) : ℂ) • (1 : Electromagnetism.Mat3C)) J ω E H

lemma satisfiesIsotropicMaxwell_def (Ω : Set Electromagnetism.Vec3R) (ω ε₀ μ₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ)
    (J E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E H ↔
      Electromagnetism.SatisfiesComplexMaxwellEquations Ω
        (fun x ↦ ((ε₀ * ε_r x : ℝ) : ℂ) • (1 : Electromagnetism.Mat3C))
        (fun x ↦ ((μ₀ * μ_r x : ℝ) : ℂ) • (1 : Electromagnetism.Mat3C)) J ω E H := Iff.rfl

@[simp, grind =] lemma satisfiesIsotropicMaxwell_iff {Ω : Set Electromagnetism.Vec3R}
    {ω ε₀ μ₀ : ℝ} {ε_r μ_r : Electromagnetism.Vec3R → ℝ}
    {J E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E H ↔
      ∀ x ∈ Ω,
        Electromagnetism.curl3DC E x =
          (Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (μ_r x : ℂ)) • H x ∧
        Electromagnetism.curl3DC H x =
          (-Complex.I * (ω : ℂ) * (ε₀ : ℂ) * (ε_r x : ℂ)) • E x + J x := by
  simp only [SatisfiesIsotropicMaxwell, Electromagnetism.satisfiesComplexMaxwellEquations_iff,
    Matrix.smul_mulVec, Matrix.one_mulVec, Complex.ofReal_mul, smul_smul]
  refine forall₂_congr fun x _ ↦ ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
  · convert h1 using 2; ring
  · convert h2 using 3; ring
  · convert h1 using 2; ring
  · convert h2 using 3; ring

/-- Second-order electric-field curl-curl equation
$\nabla \times (\mu_r^{-1} \nabla \times E) - k_0^2 \varepsilon_r E = f$ on $\Omega$. -/
def SatisfiesElectricCurlCurl (Ω : Set Electromagnetism.Vec3R) (k₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  ∀ x ∈ Ω,
    Electromagnetism.curl3DC (fun y ↦ ((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) x -
      ((k₀ ^ 2 * ε_r x : ℝ) : ℂ) • E x = f x

lemma satisfiesElectricCurlCurl_def (Ω : Set Electromagnetism.Vec3R) (k₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesElectricCurlCurl Ω k₀ ε_r μ_r f E ↔
      ∀ x ∈ Ω,
        Electromagnetism.curl3DC (fun y ↦ ((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) x -
          ((k₀ ^ 2 * ε_r x : ℝ) : ℂ) • E x = f x := Iff.rfl

@[simp, grind =] lemma satisfiesElectricCurlCurl_iff {Ω : Set Electromagnetism.Vec3R} {k₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ}
    {f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    SatisfiesElectricCurlCurl Ω k₀ ε_r μ_r f E ↔
      ∀ x ∈ Ω,
        Electromagnetism.curl3DC (fun y ↦ ((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) x -
          ((k₀ ^ 2 * ε_r x : ℝ) : ℂ) • E x = f x := Iff.rfl

/-- Eliminating the magnetic field $H$ from the first-order isotropic Maxwell equations on an open
set $\Omega$ yields the second-order electric curl-curl equation. -/
theorem satisfiesElectricCurlCurl_of_satisfiesIsotropicMaxwell
    {Ω : Set Electromagnetism.Vec3R} {ω ε₀ μ₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ}
    {J E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hΩ : IsOpen Ω) (hε₀ : 0 ≤ ε₀) (hμ₀ : 0 ≤ μ₀)
    (hμ_r : ∀ x ∈ Ω, μ_r x ≠ 0)
    (hMax : SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E H) :
    SatisfiesElectricCurlCurl Ω (freeSpaceWavenumber ω ε₀ μ₀) ε_r μ_r
      (electricSource ω μ₀ J) E := by
  rw [satisfiesIsotropicMaxwell_iff] at hMax
  intro x hx
  have hev : (fun y ↦ ((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) =ᶠ[nhds x]
      (fun y ↦ (Complex.I * (ω : ℂ) * (μ₀ : ℂ)) • H y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hμy : (μ_r y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_r y hy)
    rw [(hMax y hy).1, smul_smul]; congr 1; field_simp [hμy]
  rw [Electromagnetism.curl3DC_congr_nhds hev, curl3DC_smul_unconditional, (hMax x hx).2,
    smul_add, smul_smul, freeSpaceWavenumber_sq ω hε₀ hμ₀]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, electricSource_apply,
    Complex.ofReal_mul, Complex.ofReal_pow]
  have hI : Complex.I * -Complex.I = 1 := by simp
  calc Complex.I * (ω : ℂ) * (μ₀ : ℂ) *
        (-Complex.I * (ω : ℂ) * (ε₀ : ℂ) * (ε_r x : ℂ)) * E x i +
        Complex.I * (ω : ℂ) * (μ₀ : ℂ) * J x i -
        (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ) * E x i
      = ((Complex.I * -Complex.I) * (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ) -
          (ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ)) * E x i +
          Complex.I * (ω : ℂ) * (μ₀ : ℂ) * J x i := by ring
    _ = Complex.I * (ω : ℂ) * (μ₀ : ℂ) * J x i := by rw [hI]; ring

/-- Reconstructing $H(y) = (i \omega \mu_0 \mu_r(y))^{-1} \nabla \times E(y)$ from a solution of
the electric curl-curl equation recovers a solution of the first-order isotropic Maxwell system. -/
theorem satisfiesIsotropicMaxwell_of_satisfiesElectricCurlCurl
    {Ω : Set Electromagnetism.Vec3R} {ω ε₀ μ₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ}
    {J E : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hω : 0 < ω) (hε₀ : 0 ≤ ε₀) (hμ₀ : 0 < μ₀)
    (hμ_r : ∀ x ∈ Ω, μ_r x ≠ 0)
    (hE : SatisfiesElectricCurlCurl Ω (freeSpaceWavenumber ω ε₀ μ₀) ε_r μ_r
      (electricSource ω μ₀ J) E) :
    SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E
      (fun y ↦ ((Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (μ_r y : ℂ))⁻¹) •
        Electromagnetism.curl3DC E y) := by
  rw [satisfiesIsotropicMaxwell_iff]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hμ₀C : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
  have hc : Complex.I * (ω : ℂ) * (μ₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hωC) hμ₀C
  intro x hx
  have hμx : (μ_r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_r x hx)
  refine ⟨by rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero hc hμx), one_smul], ?_⟩
  have hfun :
      (fun y ↦ ((Complex.I * (ω : ℂ) * (μ₀ : ℂ) * (μ_r y : ℂ))⁻¹) •
        Electromagnetism.curl3DC E y) =
      fun y ↦ (Complex.I * (ω : ℂ) * (μ₀ : ℂ))⁻¹ •
        (((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) := by
    ext y i; simp only [Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev]; ring
  rw [hfun, curl3DC_smul_unconditional, sub_eq_iff_eq_add.mp (hE x hx),
    freeSpaceWavenumber_sq ω hε₀ hμ₀.le, smul_add, electricSource_apply, smul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  have hmul : (Complex.I * (ω : ℂ) * (μ₀ : ℂ))⁻¹ *
      ((ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ)) =
      -Complex.I * (ω : ℂ) * (ε₀ : ℂ) * (ε_r x : ℂ) := by
    have hIinv : (Complex.I : ℂ)⁻¹ = -Complex.I := inv_eq_of_mul_eq_one_right (by simp)
    calc (Complex.I * (ω : ℂ) * (μ₀ : ℂ))⁻¹ *
          ((ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ))
        = (μ₀ : ℂ)⁻¹ * ((ω : ℂ)⁻¹ * (Complex.I : ℂ)⁻¹) *
            ((ω : ℂ) ^ 2 * (ε₀ : ℂ) * (μ₀ : ℂ) * (ε_r x : ℂ)) := by
          simp only [_root_.mul_inv_rev]
      _ = -Complex.I * (ω : ℂ) * (ε₀ : ℂ) * (ε_r x : ℂ) := by
          rw [hIinv]; field_simp [hωC, hμ₀C]
  rw [hmul]
  ring

/-- On an open set $\Omega$ with $\omega > 0$, $\varepsilon_0 \ge 0$, $\mu_0 > 0$,
and $\mu_r \ne 0$, existence of a magnetic field $H$ solving the isotropic Maxwell system is
equivalent to the second-order electric curl-curl equation. -/
theorem exists_satisfiesIsotropicMaxwell_iff_satisfiesElectricCurlCurl
    {Ω : Set Electromagnetism.Vec3R} {ω ε₀ μ₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ}
    {J E : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hΩ : IsOpen Ω) (hω : 0 < ω) (hε₀ : 0 ≤ ε₀) (hμ₀ : 0 < μ₀)
    (hμ_r : ∀ x ∈ Ω, μ_r x ≠ 0) :
    (∃ H, SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E H) ↔
      SatisfiesElectricCurlCurl Ω (freeSpaceWavenumber ω ε₀ μ₀) ε_r μ_r
        (electricSource ω μ₀ J) E :=
  ⟨fun ⟨_, hMax⟩ ↦
      satisfiesElectricCurlCurl_of_satisfiesIsotropicMaxwell hΩ hε₀ hμ₀.le hμ_r hMax,
    fun hE ↦ ⟨_, satisfiesIsotropicMaxwell_of_satisfiesElectricCurlCurl hω hε₀ hμ₀ hμ_r hE⟩⟩

/-- Non-vacuity witness for `SatisfiesIsotropicMaxwell` and `SatisfiesElectricCurlCurl` via a
transverse propagating plane wave on $\mathbb{R}^3$. -/
theorem exists_satisfiesIsotropicMaxwell_and_curlCurl :
    ∃ (Ω : Set Electromagnetism.Vec3R) (ω ε₀ μ₀ : ℝ) (ε_r μ_r : Electromagnetism.Vec3R → ℝ)
      (J E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      IsOpen Ω ∧ Ω.Nonempty ∧ 0 < ω ∧ 0 < ε₀ ∧ 0 < μ₀ ∧ E ≠ 0 ∧ H ≠ 0 ∧
      SatisfiesIsotropicMaxwell Ω ω ε₀ μ₀ ε_r μ_r J E H ∧
      SatisfiesElectricCurlCurl Ω (freeSpaceWavenumber ω ε₀ μ₀) ε_r μ_r
        (electricSource ω μ₀ J) E := by
  let d : Electromagnetism.Vec3R := Electromagnetism.stdBasisR 0
  let P : Electromagnetism.Vec3C := Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 1)
  have hd : Electromagnetism.normSqR d = 1 := by simp [d, Electromagnetism.normSqR_eq_sum_sq]
  have hP : Electromagnetism.realToComplexVec d ⬝ᵥ P = 0 := by
    simp [d, P, dotProduct, Fin.sum_univ_three]
  have hFree := Electromagnetism.satisfiesFreeSpaceMaxwell_planeWave Set.univ (ω := 1) hd hP
  have hIso : SatisfiesIsotropicMaxwell Set.univ 1 1 1 (fun _ ↦ 1) (fun _ ↦ 1) 0
      (Electromagnetism.planeWaveField 1 d P)
      (Electromagnetism.planeWaveMagneticField 1 d P) := by
    rw [satisfiesIsotropicMaxwell_iff]; intro x hx; simpa using hFree x hx
  refine ⟨Set.univ, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 0,
    Electromagnetism.planeWaveField 1 d P, Electromagnetism.planeWaveMagneticField 1 d P,
    isOpen_univ, Set.univ_nonempty, one_pos, one_pos, one_pos, ?_, ?_, hIso,
    satisfiesElectricCurlCurl_of_satisfiesIsotropicMaxwell isOpen_univ zero_le_one
      zero_le_one (fun _ _ ↦ one_ne_zero) hIso⟩
  · intro hE; have h1 := congr_fun (congr_fun hE 0) 1
    simp [Electromagnetism.planeWaveField_def, P] at h1
  · intro hH; have h2 := congr_fun (congr_fun hH 0) 2
    simp [Electromagnetism.planeWaveMagneticField_def, d, P, cross_apply] at h2

/-- Silver--Muller outgoing radiation condition
$\lim_{|x| \to \infty} |x| (H(x) \times \hat{x} - \eta_0^{-1} E(x)) = 0$ on $\mathbb{R}^3$. -/
def SatisfiesSilverMuller (η₀ : ℝ) (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    Prop :=
  Filter.Tendsto
    (fun x : Electromagnetism.Vec3R ↦
      (Electromagnetism.euclidNormR x : ℂ) •
        (H x ⨯₃ Electromagnetism.realToComplexVec (Electromagnetism.unitRadialNormal x) -
          ((η₀ : ℂ)⁻¹) • E x))
    (Bornology.cobounded Electromagnetism.Vec3R) (nhds 0)

lemma satisfiesSilverMuller_def (η₀ : ℝ) (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesSilverMuller η₀ E H ↔
      Filter.Tendsto
        (fun x : Electromagnetism.Vec3R ↦
          (Electromagnetism.euclidNormR x : ℂ) •
            (H x ⨯₃ Electromagnetism.realToComplexVec (Electromagnetism.unitRadialNormal x) -
              ((η₀ : ℂ)⁻¹) • E x))
        (Bornology.cobounded Electromagnetism.Vec3R) (nhds 0) := Iff.rfl

@[simp, grind =] lemma satisfiesSilverMuller_iff {η₀ : ℝ}
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    SatisfiesSilverMuller η₀ E H ↔
      Filter.Tendsto
        (fun x : Electromagnetism.Vec3R ↦
          (Electromagnetism.euclidNormR x : ℂ) •
            (H x ⨯₃ Electromagnetism.realToComplexVec (Electromagnetism.unitRadialNormal x) -
              ((η₀ : ℂ)⁻¹) • E x))
        (Bornology.cobounded Electromagnetism.Vec3R) (nhds 0) := Iff.rfl

theorem satisfiesSilverMuller_zero (η₀ : ℝ) : SatisfiesSilverMuller η₀ 0 0 := by
  simp [SatisfiesSilverMuller]

theorem SatisfiesSilverMuller.add {η₀ : ℝ}
    {E₁ H₁ E₂ H₂ : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h₁ : SatisfiesSilverMuller η₀ E₁ H₁) (h₂ : SatisfiesSilverMuller η₀ E₂ H₂) :
    SatisfiesSilverMuller η₀ (E₁ + E₂) (H₁ + H₂) := by
  have hsum := Filter.Tendsto.add h₁ h₂
  rw [add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  ext i
  simp only [Pi.add_apply, LinearMap.map_add, LinearMap.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

theorem SatisfiesSilverMuller.smul {η₀ : ℝ} (c : ℂ)
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h : SatisfiesSilverMuller η₀ E H) :
    SatisfiesSilverMuller η₀ (c • E) (c • H) := by
  have hsmul := Filter.Tendsto.const_smul h c
  rw [smul_zero] at hsmul
  refine hsmul.congr fun x ↦ ?_
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem SatisfiesSilverMuller.neg {η₀ : ℝ}
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h : SatisfiesSilverMuller η₀ E H) :
    SatisfiesSilverMuller η₀ (-E) (-H) := by simpa using h.smul (-1 : ℂ)

theorem SatisfiesSilverMuller.sub {η₀ : ℝ}
    {E₁ H₁ E₂ H₂ : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h₁ : SatisfiesSilverMuller η₀ E₁ H₁) (h₂ : SatisfiesSilverMuller η₀ E₂ H₂) :
    SatisfiesSilverMuller η₀ (E₁ - E₂) (H₁ - H₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

private theorem norm_le_euclidNormR (x : Electromagnetism.Vec3R) :
    ‖x‖ ≤ Electromagnetism.euclidNormR x := by
  rw [pi_norm_le_iff_of_nonneg (Electromagnetism.euclidNormR_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [Electromagnetism.normSqR_eq_sum_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- The Euclidean radial norm tends to $+\infty$ along the cobounded filter on $\mathbb{R}^3$. -/
theorem tendsto_euclidNormR_cobounded_atTop :
    Filter.Tendsto Electromagnetism.euclidNormR
      (Bornology.cobounded Electromagnetism.Vec3R) Filter.atTop :=
  Filter.tendsto_atTop_mono norm_le_euclidNormR tendsto_norm_cobounded_atTop

/-- Any radial majorant $g(|x|) \to 0$ as $|x| \to \infty$ for the Silver--Muller residual implies
`SatisfiesSilverMuller`. -/
theorem satisfiesSilverMuller_of_radial_bound {η₀ : ℝ}
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C} {g : ℝ → ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hbd : ∃ R : ℝ, ∀ x : Electromagnetism.Vec3R, R ≤ Electromagnetism.euclidNormR x →
      ‖(Electromagnetism.euclidNormR x : ℂ) •
        (H x ⨯₃ Electromagnetism.realToComplexVec (Electromagnetism.unitRadialNormal x) -
          ((η₀ : ℂ)⁻¹) • E x)‖ ≤ g (Electromagnetism.euclidNormR x)) :
    SatisfiesSilverMuller η₀ E H := by
  rcases hbd with ⟨R, hR⟩
  rw [SatisfiesSilverMuller, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hg.comp tendsto_euclidNormR_cobounded_atTop)
  filter_upwards [tendsto_euclidNormR_cobounded_atTop.eventually (Filter.eventually_ge_atTop R)]
    with x hx
  exact hR x hx

/-- Compactly supported (or exterior-vanishing) fields satisfy the Silver--Muller condition. -/
theorem satisfiesSilverMuller_of_eventually_zero {η₀ : ℝ}
    {E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (h0 : ∃ R : ℝ, ∀ x : Electromagnetism.Vec3R, R ≤ Electromagnetism.euclidNormR x →
      E x = 0 ∧ H x = 0) :
    SatisfiesSilverMuller η₀ E H := by
  rcases h0 with ⟨R, hR⟩
  refine satisfiesSilverMuller_of_radial_bound (g := fun _ ↦ 0) tendsto_const_nhds ⟨R, ?_⟩
  intro x hx; rcases hR x hx with ⟨hEx, hHx⟩; simp [hEx, hHx]

/-- Non-vacuity witness: nontrivial compactly supported fields satisfy `SatisfiesSilverMuller`. -/
theorem exists_satisfiesSilverMuller_compactSupport :
    ∃ (η₀ : ℝ) (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      0 < η₀ ∧ E ≠ 0 ∧ H ≠ 0 ∧ HasCompactSupport E ∧ HasCompactSupport H ∧
      SatisfiesSilverMuller η₀ E H := by
  let E : Electromagnetism.Vec3R → Electromagnetism.Vec3C := fun x ↦
    if Electromagnetism.normSqR x < 1 then
      ((1 - Electromagnetism.normSqR x : ℝ) : ℂ) •
        Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 0)
    else 0
  let H : Electromagnetism.Vec3R → Electromagnetism.Vec3C := fun x ↦
    if Electromagnetism.normSqR x < 1 then
      ((1 - Electromagnetism.normSqR x : ℝ) : ℂ) •
        Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 1)
    else 0
  have hsupp : ∀ (F : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      (∀ x, ¬ Electromagnetism.normSqR x < 1 → F x = 0) → HasCompactSupport F := fun F hF ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    have hlt : Electromagnetism.normSqR x < 1 := by by_contra hge; exact hx (hF x hge)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclidNormR x).trans
      ((Real.sqrt_lt_sqrt (Electromagnetism.normSqR_nonneg x) hlt).le.trans (by simp))
  refine ⟨1, E, H, one_pos, ?_, ?_,
    hsupp E (fun x hx ↦ by simp [E, hx]), hsupp H (fun x hx ↦ by simp [H, hx]), ?_⟩
  · intro hE0; have h := congr_fun (congr_fun hE0 0) 0; simp [E] at h
  · intro hH0; have h := congr_fun (congr_fun hH0 0) 1; simp [H] at h
  · refine satisfiesSilverMuller_of_eventually_zero ⟨1, fun x hx ↦ ?_⟩
    have hge : ¬ Electromagnetism.normSqR x < 1 := by
      rw [not_lt, ← Electromagnetism.euclidNormR_sq]; nlinarith
    exact ⟨by simp [E, hge], by simp [H, hge]⟩

/-- Non-tautology witness: a nonzero spatially constant electric field fails Silver--Muller. -/
theorem exists_not_satisfiesSilverMuller :
    ∃ (η₀ : ℝ) (E H : Electromagnetism.Vec3R → Electromagnetism.Vec3C),
      0 < η₀ ∧ ¬ SatisfiesSilverMuller η₀ E H := by
  let E : Electromagnetism.Vec3R → Electromagnetism.Vec3C :=
    fun _ ↦ Electromagnetism.realToComplexVec (Electromagnetism.stdBasisR 0)
  refine ⟨1, E, 0, one_pos, fun hSM ↦ ?_⟩
  have hseq : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) • Electromagnetism.stdBasisR 0)
      Filter.atTop (Bornology.cobounded Electromagnetism.Vec3R) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    calc (n : ℝ) ≤ |(n : ℝ)| := le_abs_self _
      _ = ‖((n : ℝ) • Electromagnetism.stdBasisR 0) 0‖ := by simp
      _ ≤ ‖(n : ℝ) • Electromagnetism.stdBasisR 0‖ := norm_le_pi_norm _ 0
  have hlim := (tendsto_zero_iff_norm_tendsto_zero.mp hSM).comp hseq
  have hge : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) ≤ ‖(Electromagnetism.euclidNormR ((n : ℝ) • Electromagnetism.stdBasisR 0) : ℂ) •
        ((0 : Electromagnetism.Vec3C) ⨯₃
          Electromagnetism.realToComplexVec
            (Electromagnetism.unitRadialNormal ((n : ℝ) • Electromagnetism.stdBasisR 0)) -
          (((1 : ℝ) : ℂ)⁻¹) • E ((n : ℝ) • Electromagnetism.stdBasisR 0))‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    let v := (Electromagnetism.euclidNormR ((n : ℝ) • Electromagnetism.stdBasisR 0) : ℂ) •
      ((0 : Electromagnetism.Vec3C) ⨯₃
        Electromagnetism.realToComplexVec
          (Electromagnetism.unitRadialNormal ((n : ℝ) • Electromagnetism.stdBasisR 0)) -
        (((1 : ℝ) : ℂ)⁻¹) • E ((n : ℝ) • Electromagnetism.stdBasisR 0))
    have hnormR : Electromagnetism.euclidNormR ((n : ℝ) • Electromagnetism.stdBasisR 0) = n := by
      rw [Electromagnetism.euclidNormR_smul_nonneg (Nat.cast_nonneg n),
        Electromagnetism.euclidNormR_def]
      simp [Electromagnetism.normSqR_eq_sum_sq]
    have hv0 : v 0 = -(n : ℂ) := by simp [v, hnormR, E]
    calc (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      _ = ‖-(n : ℂ)‖ := by simp
      _ = ‖v 0‖ := by rw [hv0]
      _ ≤ ‖v‖ := norm_le_pi_norm v 0
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim hge
  linarith

/-! ### Cartesian PML Complex Stretching, Quadratic Profile, and Material Tensors -/

/-- One-dimensional PML complex stretch factor $\widetilde{s}(t) = 1 + i \zeta(t)$. -/
def pmlStretchFactor (ζ : ℝ → ℝ) (t : ℝ) : ℂ := 1 + Complex.I * (ζ t : ℂ)
lemma pmlStretchFactor_def (ζ : ℝ → ℝ) (t : ℝ) :
    pmlStretchFactor ζ t = 1 + Complex.I * (ζ t : ℂ) := rfl
@[grind =] lemma pmlStretchFactor_apply (ζ : ℝ → ℝ) (t : ℝ) :
    pmlStretchFactor ζ t = 1 + Complex.I * (ζ t : ℂ) := rfl

@[simp] theorem re_pmlStretchFactor (ζ : ℝ → ℝ) (t : ℝ) : (pmlStretchFactor ζ t).re = 1 := by
  simp [pmlStretchFactor]
@[simp] theorem im_pmlStretchFactor (ζ : ℝ → ℝ) (t : ℝ) : (pmlStretchFactor ζ t).im = ζ t := by
  simp [pmlStretchFactor]

theorem pmlStretchFactor_of_eq_zero {ζ : ℝ → ℝ} {t : ℝ} (h : ζ t = 0) :
    pmlStretchFactor ζ t = 1 := by simp [pmlStretchFactor, h]

theorem normSq_pmlStretchFactor (ζ : ℝ → ℝ) (t : ℝ) :
    Complex.normSq (pmlStretchFactor ζ t) = 1 + ζ t ^ 2 := by
  rw [Complex.normSq_apply, re_pmlStretchFactor, im_pmlStretchFactor]; ring

theorem pmlStretchFactor_ne_zero (ζ : ℝ → ℝ) (t : ℝ) : pmlStretchFactor ζ t ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre

theorem one_le_norm_pmlStretchFactor (ζ : ℝ → ℝ) (t : ℝ) : 1 ≤ ‖pmlStretchFactor ζ t‖ := by
  calc (1 : ℝ) = |(pmlStretchFactor ζ t).re| := by simp
    _ ≤ ‖pmlStretchFactor ζ t‖ := Complex.abs_re_le_norm _

/-- Complex stretched coordinate $\widetilde{x}(x) = \int_0^x (1 + i \zeta(t))\,dt$. -/
noncomputable def pmlStretchedCoord (ζ : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, pmlStretchFactor ζ t
lemma pmlStretchedCoord_def (ζ : ℝ → ℝ) (x : ℝ) :
    pmlStretchedCoord ζ x = ∫ t in (0 : ℝ)..x, pmlStretchFactor ζ t := rfl
@[grind =] lemma pmlStretchedCoord_apply (ζ : ℝ → ℝ) (x : ℝ) :
    pmlStretchedCoord ζ x = ∫ t in (0 : ℝ)..x, pmlStretchFactor ζ t := rfl
@[simp] theorem pmlStretchedCoord_zero (ζ : ℝ → ℝ) : pmlStretchedCoord ζ 0 = 0 := by
  simp [pmlStretchedCoord]

/-- Real-and-imaginary decomposition $\widetilde{x}(x) = x + i \int_0^x \zeta(t)\,dt$. -/
theorem pmlStretchedCoord_eq_add_I_mul_integral {ζ : ℝ → ℝ} {x : ℝ}
    (hζ : IntervalIntegrable ζ volume 0 x) :
    pmlStretchedCoord ζ x = (x : ℂ) + Complex.I * ((∫ t in (0 : ℝ)..x, ζ t : ℝ) : ℂ) := by
  have hζC : IntervalIntegrable (fun t ↦ (ζ t : ℂ)) volume 0 x :=
    ⟨Complex.ofRealCLM.integrable_comp hζ.1, Complex.ofRealCLM.integrable_comp hζ.2⟩
  rw [pmlStretchedCoord_def]
  change (∫ t in (0 : ℝ)..x, ((1 : ℂ) + Complex.I * (ζ t : ℂ))) = _
  rw [intervalIntegral.integral_add intervalIntegrable_const (hζC.const_mul Complex.I),
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

theorem pmlStretchedCoord_eq_add_I_mul_integral_of_continuous {ζ : ℝ → ℝ}
    (hζ : Continuous ζ) (x : ℝ) :
    pmlStretchedCoord ζ x = (x : ℂ) + Complex.I * ((∫ t in (0 : ℝ)..x, ζ t : ℝ) : ℂ) :=
  pmlStretchedCoord_eq_add_I_mul_integral (hζ.intervalIntegrable 0 x)

/-- FTC for the complex stretched coordinate:
$\frac{d\widetilde{x}}{dx}(x) = \widetilde{s}(x)$ whenever $\zeta$ is continuous. -/
theorem hasDerivAt_pmlStretchedCoord {ζ : ℝ → ℝ} (hζ : Continuous ζ) (x : ℝ) :
    HasDerivAt (pmlStretchedCoord ζ) (pmlStretchFactor ζ x) x := by
  have hcont : Continuous (pmlStretchFactor ζ) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp hζ))
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt

/-- Where $\zeta$ vanishes on $[0, x]$, $\widetilde{x}(x) = x$. -/
theorem pmlStretchedCoord_eq_self_of_eq_zero {ζ : ℝ → ℝ} {x : ℝ}
    (hζ : ∀ t ∈ Set.uIcc 0 x, ζ t = 0) :
    pmlStretchedCoord ζ x = (x : ℂ) := by
  rw [pmlStretchedCoord_def]
  have hcongr : ∫ t in (0 : ℝ)..x, pmlStretchFactor ζ t = ∫ _ in (0 : ℝ)..x, (1 : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ pmlStretchFactor_of_eq_zero (hζ t ht)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]

private theorem intervalIntegrable_of_integral_ne_zero {ζ : ℝ → ℝ} {a b : ℝ}
    (hne : ∫ t in a..b, ζ t ≠ 0) : IntervalIntegrable ζ volume a b := by
  rcases le_total a b with hab | hba
  · refine ⟨?_, by rw [Set.Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty⟩
    rw [intervalIntegral.integral_of_le hab] at hne
    by_contra hnot; exact hne (integral_undef hnot)
  · refine ⟨by rw [Set.Ioc_eq_empty (not_lt.mpr hba)]; exact integrableOn_empty, ?_⟩
    rw [intervalIntegral.integral_of_ge hba, neg_ne_zero] at hne
    by_contra hnot; exact hne (integral_undef hnot)

/-- Exact amplitude $|\exp(i k \widetilde{x}(x))| = \exp(-k \int_0^x \zeta(t)\,dt)$. -/
theorem norm_exp_I_mul_k_mul_pmlStretchedCoord {ζ : ℝ → ℝ} {x : ℝ} (k : ℝ)
    (hζ : IntervalIntegrable ζ volume 0 x) :
    ‖Complex.exp (Complex.I * (k : ℂ) * pmlStretchedCoord ζ x)‖ =
      Real.exp (-k * ∫ t in (0 : ℝ)..x, ζ t) := by
  rw [Complex.norm_exp, pmlStretchedCoord_eq_add_I_mul_integral hζ]
  congr 1; simp [mul_add, ← mul_assoc]

/-- Outgoing plane-wave attenuation across the PML: when $k > 0$ and $\int_0^x \zeta(t)\,dt > 0$,
$|\exp(i k \widetilde{x}(x))| < 1$. -/
theorem norm_exp_I_mul_k_mul_pmlStretchedCoord_lt_one {ζ : ℝ → ℝ} {k x : ℝ}
    (hk : 0 < k) (hζ : 0 < ∫ t in (0 : ℝ)..x, ζ t) :
    ‖Complex.exp (Complex.I * (k : ℂ) * pmlStretchedCoord ζ x)‖ < 1 := by
  rw [norm_exp_I_mul_k_mul_pmlStretchedCoord k (intervalIntegrable_of_integral_ne_zero hζ.ne'),
    Real.exp_lt_one_iff]
  nlinarith

/-- Quadratic PML damping profile $\zeta(x) = \zeta_{\max} (d(x) / d_{\mathrm{pml}})^2$. -/
noncomputable def pmlQuadraticProfile (ζ_max d_pml : ℝ) (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  ζ_max * (d x / d_pml) ^ 2
lemma pmlQuadraticProfile_def (ζ_max d_pml : ℝ) (d : ℝ → ℝ) (x : ℝ) :
    pmlQuadraticProfile ζ_max d_pml d x = ζ_max * (d x / d_pml) ^ 2 := rfl
@[grind =] lemma pmlQuadraticProfile_apply (ζ_max d_pml : ℝ) (d : ℝ → ℝ) (x : ℝ) :
    pmlQuadraticProfile ζ_max d_pml d x = ζ_max * (d x / d_pml) ^ 2 := rfl

theorem pmlQuadraticProfile_nonneg {ζ_max : ℝ} (hζ : 0 ≤ ζ_max) (d_pml : ℝ) (d : ℝ → ℝ) (x : ℝ) :
    0 ≤ pmlQuadraticProfile ζ_max d_pml d x := mul_nonneg hζ (sq_nonneg _)

theorem pmlQuadraticProfile_of_dist_eq_zero (ζ_max d_pml : ℝ) {d : ℝ → ℝ} {x : ℝ}
    (hd : d x = 0) : pmlQuadraticProfile ζ_max d_pml d x = 0 := by simp [pmlQuadraticProfile, hd]

theorem pmlQuadraticProfile_pos {ζ_max d_pml : ℝ} {d : ℝ → ℝ} {x : ℝ}
    (hζ : 0 < ζ_max) (hd_pml : 0 < d_pml) (hd : d x ≠ 0) :
    0 < pmlQuadraticProfile ζ_max d_pml d x :=
  mul_pos hζ (sq_pos_of_ne_zero (div_ne_zero hd hd_pml.ne'))

theorem pmlQuadraticProfile_at_outer_boundary (ζ_max : ℝ) {d_pml : ℝ} {d : ℝ → ℝ} {x : ℝ}
    (hd_pml : d_pml ≠ 0) (hd : d x = d_pml) :
    pmlQuadraticProfile ζ_max d_pml d x = ζ_max := by
  rw [pmlQuadraticProfile_def, hd, div_self hd_pml, one_pow, mul_one]

/-- Diagonal complex anisotropic PML tensor
$S(x) = \mathrm{diag}(\widetilde{s}_1 \widetilde{s}_2 / \widetilde{s}_0,
\widetilde{s}_0 \widetilde{s}_2 / \widetilde{s}_1,
\widetilde{s}_0 \widetilde{s}_1 / \widetilde{s}_2)$. -/
noncomputable def pmlTensor (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    Electromagnetism.Mat3C :=
  Matrix.diagonal ![
    pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2) /
      pmlStretchFactor (ζ 0) (x 0),
    pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2) /
      pmlStretchFactor (ζ 1) (x 1),
    pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1) /
      pmlStretchFactor (ζ 2) (x 2)]

lemma pmlTensor_def (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    pmlTensor ζ x =
      Matrix.diagonal ![
        pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 0) (x 0),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 1) (x 1),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1) /
          pmlStretchFactor (ζ 2) (x 2)] := rfl

@[grind =] lemma pmlTensor_apply (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R)
    (i j : Fin 3) :
    pmlTensor ζ x i j =
      Matrix.diagonal ![
        pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 0) (x 0),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 1) (x 1),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1) /
          pmlStretchFactor (ζ 2) (x 2)] i j := rfl

/-- Complex anisotropic PML relative permittivity tensor
$\widetilde{\varepsilon}_r(x) = \varepsilon_r(x) S(x)$. -/
noncomputable def pmlPermittivity (ε_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Mat3C :=
  (ε_r x : ℂ) • pmlTensor ζ x
lemma pmlPermittivity_def (ε_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) :
    pmlPermittivity ε_r ζ x = (ε_r x : ℂ) • pmlTensor ζ x := rfl
@[grind =] lemma pmlPermittivity_apply (ε_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) (i j : Fin 3) :
    pmlPermittivity ε_r ζ x i j = (ε_r x : ℂ) * pmlTensor ζ x i j := rfl

/-- Complex anisotropic PML relative permeability tensor
$\widetilde{\mu}_r(x) = \mu_r(x) S(x)$. -/
noncomputable def pmlPermeability (μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) : Electromagnetism.Mat3C :=
  (μ_r x : ℂ) • pmlTensor ζ x
lemma pmlPermeability_def (μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) :
    pmlPermeability μ_r ζ x = (μ_r x : ℂ) • pmlTensor ζ x := rfl
@[grind =] lemma pmlPermeability_apply (μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) (i j : Fin 3) :
    pmlPermeability μ_r ζ x i j = (μ_r x : ℂ) * pmlTensor ζ x i j := rfl

theorem pmlTensor_eq_one_of_zero {ζ : Fin 3 → ℝ → ℝ} {x : Electromagnetism.Vec3R}
    (h : ∀ j : Fin 3, ζ j (x j) = 0) : pmlTensor ζ x = 1 := by
  rw [pmlTensor_def, pmlStretchFactor_of_eq_zero (h 0), pmlStretchFactor_of_eq_zero (h 1),
    pmlStretchFactor_of_eq_zero (h 2)]
  have hvec : ![(1 : ℂ) * 1 / 1, 1 * 1 / 1, 1 * 1 / 1] = fun _ : Fin 3 ↦ (1 : ℂ) := by
    ext i; fin_cases i <;> simp
  rw [hvec, Matrix.diagonal_one]

theorem det_pmlTensor (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    (pmlTensor ζ x).det = ∏ j : Fin 3, pmlStretchFactor (ζ j) (x j) := by
  rw [pmlTensor_def, Matrix.det_diagonal, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h0 := pmlStretchFactor_ne_zero (ζ 0) (x 0)
  have h1 := pmlStretchFactor_ne_zero (ζ 1) (x 1)
  have h2 := pmlStretchFactor_ne_zero (ζ 2) (x 2)
  field_simp [h0, h1, h2]

theorem det_pmlTensor_ne_zero (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    (pmlTensor ζ x).det ≠ 0 := by
  rw [det_pmlTensor, Finset.prod_ne_zero_iff]
  exact fun j _ ↦ pmlStretchFactor_ne_zero (ζ j) (x j)

theorem isUnit_pmlTensor (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    IsUnit (pmlTensor ζ x) :=
  (pmlTensor ζ x).isUnit_iff_isUnit_det.mpr (det_pmlTensor_ne_zero ζ x).isUnit

theorem pmlTensor_inv (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    (pmlTensor ζ x)⁻¹ =
      Matrix.diagonal ![
        pmlStretchFactor (ζ 0) (x 0) /
          (pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2)),
        pmlStretchFactor (ζ 1) (x 1) /
          (pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2)),
        pmlStretchFactor (ζ 2) (x 2) /
          (pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1))] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [pmlTensor_def, Matrix.diagonal_mul_diagonal]
  have h0 := pmlStretchFactor_ne_zero (ζ 0) (x 0)
  have h1 := pmlStretchFactor_ne_zero (ζ 1) (x 1)
  have h2 := pmlStretchFactor_ne_zero (ζ 2) (x 2)
  have hdiag : (fun i : Fin 3 ↦
      ![pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 0) (x 0),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2) /
          pmlStretchFactor (ζ 1) (x 1),
        pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1) /
          pmlStretchFactor (ζ 2) (x 2)] i *
      ![pmlStretchFactor (ζ 0) (x 0) /
          (pmlStretchFactor (ζ 1) (x 1) * pmlStretchFactor (ζ 2) (x 2)),
        pmlStretchFactor (ζ 1) (x 1) /
          (pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 2) (x 2)),
        pmlStretchFactor (ζ 2) (x 2) /
          (pmlStretchFactor (ζ 0) (x 0) * pmlStretchFactor (ζ 1) (x 1))] i) =
      fun _ ↦ (1 : ℂ) := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      field_simp [h0, h1, h2]
  rw [hdiag, Matrix.diagonal_one]

theorem pmlPermeability_inv (μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) :
    (pmlPermeability μ_r ζ x)⁻¹ = ((μ_r x : ℂ)⁻¹) • (pmlTensor ζ x)⁻¹ := by
  rw [pmlPermeability_def]
  by_cases hμ : μ_r x = 0
  · simp [hμ]
  · have hμC : (μ_r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμC, one_smul,
      Matrix.mul_nonsing_inv _ (det_pmlTensor_ne_zero ζ x).isUnit]

theorem isSymm_pmlTensor (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R) :
    (pmlTensor ζ x).IsSymm := Matrix.isSymm_diagonal _

theorem isSymm_pmlPermittivity (ε_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) : (pmlPermittivity ε_r ζ x).IsSymm := by
  rw [Matrix.IsSymm, pmlPermittivity_def, Matrix.transpose_smul, (isSymm_pmlTensor ζ x).eq]

theorem isSymm_pmlPermeability_inv (μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (x : Electromagnetism.Vec3R) : ((pmlPermeability μ_r ζ x)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, pmlPermeability_inv, pmlTensor_inv, Matrix.transpose_smul,
    Matrix.diagonal_transpose]

theorem exists_not_isHermitian_pmlTensor :
    ∃ (ζ : Fin 3 → ℝ → ℝ) (x : Electromagnetism.Vec3R), ¬ (pmlTensor ζ x).IsHermitian := by
  let ζ : Fin 3 → ℝ → ℝ := fun j _ ↦ if j = 0 then 1 else 0
  refine ⟨ζ, 0, fun hHerm ↦ ?_⟩
  have h11 : (pmlTensor ζ 0)ᴴ 1 1 = pmlTensor ζ 0 1 1 := by rw [hHerm.eq]
  have hval : pmlTensor ζ 0 1 1 = 1 + Complex.I := by simp [pmlTensor_def, ζ, pmlStretchFactor]
  rw [Matrix.conjTranspose_apply, hval] at h11
  have him := congr_arg Complex.im h11
  norm_num at him

/-- Strong boundary-value formulation of the PML-truncated electric-field problem on $\Omega$:
$\nabla \times (\widetilde{\mu}_r^{-1} \nabla \times E) - k_0^2 \widetilde{\varepsilon}_r E = f$
in $\Omega$ and $n \times E = 0$ on $\partial \Omega$. -/
def SatisfiesStrongPMLMaxwell (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (k₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  (∀ x ∈ Ω,
    Electromagnetism.curl3DC
      (fun y ↦ (pmlPermeability μ_r ζ y)⁻¹ *ᵥ Electromagnetism.curl3DC E y) x -
      (k₀ ^ 2 : ℂ) • (pmlPermittivity ε_r ζ x *ᵥ E x) = f x) ∧
  (∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n E x = 0)

lemma satisfiesStrongPMLMaxwell_def (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) (k₀ : ℝ)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    SatisfiesStrongPMLMaxwell Ω n k₀ ε_r μ_r ζ f E ↔
      (∀ x ∈ Ω,
        Electromagnetism.curl3DC
          (fun y ↦ (pmlPermeability μ_r ζ y)⁻¹ *ᵥ Electromagnetism.curl3DC E y) x -
          (k₀ ^ 2 : ℂ) • (pmlPermittivity ε_r ζ x *ᵥ E x) = f x) ∧
      (∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n E x = 0) := Iff.rfl

@[simp, grind =] lemma satisfiesStrongPMLMaxwell_iff {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R} {k₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ} {ζ : Fin 3 → ℝ → ℝ}
    {f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    SatisfiesStrongPMLMaxwell Ω n k₀ ε_r μ_r ζ f E ↔
      (∀ x ∈ Ω,
        Electromagnetism.curl3DC
          (fun y ↦ (pmlPermeability μ_r ζ y)⁻¹ *ᵥ Electromagnetism.curl3DC E y) x -
          (k₀ ^ 2 : ℂ) • (pmlPermittivity ε_r ζ x *ᵥ E x) = f x) ∧
      (∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n E x = 0) := Iff.rfl

/-- Restriction theorem: on any open physical subdomain $\Omega_{\mathrm{ph}} \subseteq \Omega$
where all PML damping profiles vanish, `SatisfiesStrongPMLMaxwell` reduces directly to
`SatisfiesElectricCurlCurl`. -/
theorem satisfiesElectricCurlCurl_of_satisfiesStrongPMLMaxwell
    {Ω_ph Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R} {k₀ : ℝ}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ} {ζ : Fin 3 → ℝ → ℝ}
    {f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hsub : Ω_ph ⊆ Ω) (hopen : IsOpen Ω_ph)
    (hζ : ∀ x ∈ Ω_ph, ∀ j : Fin 3, ζ j (x j) = 0)
    (hStrong : SatisfiesStrongPMLMaxwell Ω n k₀ ε_r μ_r ζ f E) :
    SatisfiesElectricCurlCurl Ω_ph k₀ ε_r μ_r f E := by
  intro x hx
  have hev :
      (fun y ↦ (pmlPermeability μ_r ζ y)⁻¹ *ᵥ Electromagnetism.curl3DC E y) =ᶠ[nhds x]
      (fun y ↦ ((μ_r y : ℂ)⁻¹) • Electromagnetism.curl3DC E y) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [pmlPermeability_inv, pmlTensor_eq_one_of_zero (hζ y hy), inv_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← Electromagnetism.curl3DC_congr_nhds hev]
  have hmass :
      ((k₀ ^ 2 * ε_r x : ℝ) : ℂ) • E x = (k₀ ^ 2 : ℂ) • (pmlPermittivity ε_r ζ x *ᵥ E x) := by
    rw [pmlPermittivity_def, pmlTensor_eq_one_of_zero (hζ x hx), Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hmass]; exact hStrong.1 x (hsub hx)

/-! ### Variational Formulation in $H_0(\mathrm{curl}; \Omega)$ -/

/-- Membership in $H_0(\mathrm{curl}; \Omega) = \{v \in H(\mathrm{curl}; \Omega) :
n \times v = 0 \text{ on } \partial \Omega\}$. -/
def MemH0Curl (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  Electromagnetism.MemHCurl Ω v ∧
    ∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n v x = 0

lemma memH0Curl_def (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    MemH0Curl Ω n v ↔
      Electromagnetism.MemHCurl Ω v ∧
        ∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n v x = 0 := Iff.rfl

@[simp, grind =] lemma memH0Curl_iff {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {v : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    MemH0Curl Ω n v ↔
      Electromagnetism.MemHCurl Ω v ∧
        ∀ x ∈ frontier Ω, Electromagnetism.tangentialTrace n v x = 0 := Iff.rfl

theorem memH0Curl_zero (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) : MemH0Curl Ω n 0 :=
  ⟨Electromagnetism.memHCurl_zero Ω, fun x _ ↦ Electromagnetism.tangentialTrace_zero n x⟩

theorem MemH0Curl.smul {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R} (c : ℂ)
    {v : Electromagnetism.Vec3R → Electromagnetism.Vec3C} (hv : MemH0Curl Ω n v) :
    MemH0Curl Ω n (c • v) := by
  refine ⟨⟨hv.1.1.const_smul c, ?_⟩, fun x hx ↦ ?_⟩
  · have hcurl : Electromagnetism.curl3DC (c • v) = fun y ↦ c • Electromagnetism.curl3DC v y :=
      funext (curl3DC_smul_unconditional c v)
    rw [hcurl]; exact hv.1.2.const_smul c
  · change Electromagnetism.tangentialTrace n (fun y ↦ c • v y) x = 0
    rw [Electromagnetism.tangentialTrace_smul, hv.2 x hx, smul_zero]

theorem MemH0Curl.neg {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {v : Electromagnetism.Vec3R → Electromagnetism.Vec3C} (hv : MemH0Curl Ω n v) :
    MemH0Curl Ω n (-v) := by simpa using hv.smul (-1 : ℂ)

theorem MemH0Curl.add {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hdiff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x)
    (hu : MemH0Curl Ω n u) (hv : MemH0Curl Ω n v) :
    MemH0Curl Ω n (u + v) := by
  refine ⟨⟨hu.1.1.add hv.1.1, ?_⟩, fun x hx ↦ ?_⟩
  · refine (hu.1.2.add hv.1.2).ae_eq ?_
    filter_upwards [hdiff] with x hx; exact (Electromagnetism.curl3DC_add hx.1 hx.2).symm
  · change Electromagnetism.tangentialTrace n (fun y ↦ u y + v y) x = 0
    rw [Electromagnetism.tangentialTrace_add, hu.2 x hx, hv.2 x hx, add_zero]

/-- Bundled $\mathbb{C}$-submodule of a.e.-differentiable $H_0(\mathrm{curl}; \Omega)$ fields. -/
def h0CurlSubmodule (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    Submodule ℂ (Electromagnetism.Vec3R → Electromagnetism.Vec3C) where
  carrier := {v | (∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x) ∧ MemH0Curl Ω n v}
  zero_mem' := ⟨Filter.Eventually.of_forall fun _ ↦ differentiableAt_const 0, memH0Curl_zero Ω n⟩
  add_mem' {u v} hu hv :=
    ⟨hu.1.and hv.1 |>.mono fun _ h ↦ h.1.add h.2, MemH0Curl.add (hu.1.and hv.1) hu.2 hv.2⟩
  smul_mem' c {v} hv := by
    refine ⟨hv.1.mono fun x hx ↦ ?_, hv.2.smul c⟩
    let L : Electromagnetism.Vec3C →L[ℝ] Electromagnetism.Vec3C :=
      (c • ContinuousLinearMap.id ℂ Electromagnetism.Vec3C).restrictScalars ℝ
    exact L.differentiableAt.comp x hx

@[simp, grind =] lemma mem_h0CurlSubmodule_iff {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {v : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    v ∈ h0CurlSubmodule Ω n ↔
      (∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ v x) ∧ MemH0Curl Ω n v := Iff.rfl

theorem memH0Curl_of_mem_h0CurlSubmodule {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {v : Electromagnetism.Vec3R → Electromagnetism.Vec3C}
    (hv : v ∈ h0CurlSubmodule Ω n) : MemH0Curl Ω n v := hv.2

/-- Physics sesquilinear dot product $u \cdot \overline{v} = \sum_{i=0}^2 u_i \overline{v_i}$. -/
def physicsVecDot (u v : Electromagnetism.Vec3C) : ℂ := ∑ i : Fin 3, u i * star (v i)
lemma physicsVecDot_def (u v : Electromagnetism.Vec3C) :
    physicsVecDot u v = ∑ i : Fin 3, u i * star (v i) := rfl
@[grind =] lemma physicsVecDot_apply (u v : Electromagnetism.Vec3C) :
    physicsVecDot u v = ∑ i : Fin 3, u i * star (v i) := rfl

theorem physicsVecDot_eq_hermitianDot_swap (u v : Electromagnetism.Vec3C) :
    physicsVecDot u v = Electromagnetism.hermitianDot v u := by
  simp [physicsVecDot, Electromagnetism.hermitianDot_def, mul_comm]

@[simp] lemma physicsVecDot_zero_left (v : Electromagnetism.Vec3C) : physicsVecDot 0 v = 0 := by
  simp [physicsVecDot]
@[simp] lemma physicsVecDot_zero_right (u : Electromagnetism.Vec3C) : physicsVecDot u 0 = 0 := by
  simp [physicsVecDot]
lemma physicsVecDot_smul_left (c : ℂ) (u v : Electromagnetism.Vec3C) :
    physicsVecDot (c • u) v = c * physicsVecDot u v := by
  simp [physicsVecDot, Finset.mul_sum, mul_assoc]
lemma physicsVecDot_smul_right (c : ℂ) (u v : Electromagnetism.Vec3C) :
    physicsVecDot u (c • v) = star c * physicsVecDot u v := by
  simp [physicsVecDot, Finset.mul_sum, mul_left_comm]

theorem physicsVecDot_conj_symm (u v : Electromagnetism.Vec3C) :
    star (physicsVecDot u v) = physicsVecDot v u := by simp [physicsVecDot, mul_comm]

theorem physicsVecDot_self (u : Electromagnetism.Vec3C) :
    physicsVecDot u u = (Electromagnetism.complexVecNormSq u : ℂ) := by
  rw [physicsVecDot_eq_hermitianDot_swap, Electromagnetism.hermitianDot_self]

/-- Complex-symmetric commutation $(M u) \cdot \overline{v} = (M v) \cdot \overline{u}$
for $M^T = M$ and real $u, v \in \mathbb{R}^3$. -/
theorem physicsVecDot_mulVec_realToComplexVec_comm {M : Electromagnetism.Mat3C} (hM : M.IsSymm)
    (u v : Electromagnetism.Vec3R) :
    physicsVecDot (M *ᵥ Electromagnetism.realToComplexVec u) (Electromagnetism.realToComplexVec v) =
      physicsVecDot (M *ᵥ Electromagnetism.realToComplexVec v)
        (Electromagnetism.realToComplexVec u) := by
  have hsymm : ∀ i j : Fin 3, M i j = M j i := fun i j ↦ by
    have := congr_fun (congr_fun hM.eq i) j; simpa [Matrix.transpose_apply] using this.symm
  simp only [physicsVecDot_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Electromagnetism.realToComplexVec_apply, Complex.star_def, Complex.conj_ofReal,
    hsymm 1 0, hsymm 2 0, hsymm 2 1]
  ring

/-- Sesquilinear $L^2(\Omega)^3$ pairing $(u, v)_\Omega = \int_\Omega u(x) \cdot \overline{v(x)}
\,dx$. -/
noncomputable def l2OmegaInner (Ω : Set Electromagnetism.Vec3R)
    (u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : ℂ :=
  ∫ x in Ω, physicsVecDot (u x) (v x)
lemma l2OmegaInner_def (Ω : Set Electromagnetism.Vec3R)
    (u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω u v = ∫ x in Ω, physicsVecDot (u x) (v x) := rfl
@[grind =] lemma l2OmegaInner_apply (Ω : Set Electromagnetism.Vec3R)
    (u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω u v = ∫ x in Ω, physicsVecDot (u x) (v x) := rfl

@[simp] lemma l2OmegaInner_zero_left (Ω : Set Electromagnetism.Vec3R)
    (v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω 0 v = 0 := by simp [l2OmegaInner]
@[simp] lemma l2OmegaInner_zero_right (Ω : Set Electromagnetism.Vec3R)
    (u : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω u 0 = 0 := by simp [l2OmegaInner]
@[simp] lemma l2OmegaInner_const_zero_left (Ω : Set Electromagnetism.Vec3R)
    (v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω (fun _ ↦ 0) v = 0 := l2OmegaInner_zero_left Ω v
@[simp] lemma l2OmegaInner_const_zero_right (Ω : Set Electromagnetism.Vec3R)
    (u : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω u (fun _ ↦ 0) = 0 := l2OmegaInner_zero_right Ω u

theorem l2OmegaInner_smul_left (Ω : Set Electromagnetism.Vec3R) (c : ℂ)
    (u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω (c • u) v = c * l2OmegaInner Ω u v := by
  simp [l2OmegaInner, physicsVecDot_smul_left, integral_const_mul]

theorem l2OmegaInner_smul_right (Ω : Set Electromagnetism.Vec3R) (c : ℂ)
    (u v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    l2OmegaInner Ω u (c • v) = star c * l2OmegaInner Ω u v := by
  simp [l2OmegaInner, physicsVecDot_smul_right, integral_const_mul]

/-- Sesquilinear PML Maxwell variational form
$a(E, v) = (\widetilde{\mu}_r^{-1} \nabla \times E, \nabla \times v)_\Omega -
k_0^2 (\widetilde{\varepsilon}_r E, v)_\Omega$. -/
noncomputable def pmlWeakForm (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (E v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : ℂ :=
  l2OmegaInner Ω (fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC E x)
    (Electromagnetism.curl3DC v) -
  (k₀ ^ 2 : ℂ) * l2OmegaInner Ω (fun x ↦ pmlPermittivity ε_r ζ x *ᵥ E x) v

lemma pmlWeakForm_def (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (E v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ E v =
      l2OmegaInner Ω (fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC E x)
        (Electromagnetism.curl3DC v) -
      (k₀ ^ 2 : ℂ) * l2OmegaInner Ω (fun x ↦ pmlPermittivity ε_r ζ x *ᵥ E x) v := rfl

@[grind =] lemma pmlWeakForm_apply (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (E v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ E v =
      l2OmegaInner Ω (fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC E x)
        (Electromagnetism.curl3DC v) -
      (k₀ ^ 2 : ℂ) * l2OmegaInner Ω (fun x ↦ pmlPermittivity ε_r ζ x *ᵥ E x) v := rfl

@[simp] lemma pmlWeakForm_zero_left (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ 0 v = 0 := by
  have hcurl : (fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC 0 x) = 0 := by
    ext x i; simp [Electromagnetism.curl3DC_zero]
  have hmass : (fun x ↦ pmlPermittivity ε_r ζ x *ᵥ (0 : Electromagnetism.Vec3R →
      Electromagnetism.Vec3C) x) = 0 := by ext x i; simp
  rw [pmlWeakForm_def, hcurl, hmass, l2OmegaInner_zero_left, l2OmegaInner_zero_left]
  ring

@[simp] lemma pmlWeakForm_zero_right (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ E 0 = 0 := by
  have hcurl : Electromagnetism.curl3DC 0 = 0 := funext Electromagnetism.curl3DC_zero
  simp [pmlWeakForm_def, hcurl]

theorem pmlWeakForm_smul_left (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ) (c : ℂ)
    (E v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ (c • E) v = c * pmlWeakForm Ω ε_r μ_r ζ k₀ E v := by
  have hcurl :
      (fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC (c • E) x) =
      c • fun x ↦ (pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC E x := by
    ext x i
    change ((pmlPermeability μ_r ζ x)⁻¹ *ᵥ Electromagnetism.curl3DC (fun y ↦ c • E y) x) i = _
    rw [curl3DC_smul_unconditional, Matrix.mulVec_smul]; rfl
  have hmass :
      (fun x ↦ pmlPermittivity ε_r ζ x *ᵥ (c • E) x) =
      c • fun x ↦ pmlPermittivity ε_r ζ x *ᵥ E x := by ext x i; simp [Matrix.mulVec_smul]
  rw [pmlWeakForm_def, hcurl, hmass, l2OmegaInner_smul_left, l2OmegaInner_smul_left,
    pmlWeakForm_def]
  ring

theorem pmlWeakForm_smul_right (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ) (c : ℂ)
    (E v : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    pmlWeakForm Ω ε_r μ_r ζ k₀ E (c • v) = star c * pmlWeakForm Ω ε_r μ_r ζ k₀ E v := by
  have hcurl : Electromagnetism.curl3DC (c • v) = c • Electromagnetism.curl3DC v :=
    funext (curl3DC_smul_unconditional c v)
  rw [pmlWeakForm_def, hcurl, l2OmegaInner_smul_right, l2OmegaInner_smul_right, pmlWeakForm_def]
  ring

/-- Complex symmetry of `pmlWeakForm` on real-valued basis fields:
$a(\varphi, \psi) = a(\psi, \varphi)$. -/
theorem pmlWeakForm_realToComplexVec_comm (Ω : Set Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (φ ψ : Electromagnetism.Vec3R → Electromagnetism.Vec3R) :
    pmlWeakForm Ω ε_r μ_r ζ k₀
      (fun x ↦ Electromagnetism.realToComplexVec (φ x))
      (fun x ↦ Electromagnetism.realToComplexVec (ψ x)) =
    pmlWeakForm Ω ε_r μ_r ζ k₀
      (fun x ↦ Electromagnetism.realToComplexVec (ψ x))
      (fun x ↦ Electromagnetism.realToComplexVec (φ x)) := by
  simp only [pmlWeakForm_def, l2OmegaInner_def]
  congr 1
  · congr 1; ext x
    rw [curl3DC_realToComplexVec φ x, curl3DC_realToComplexVec ψ x]
    exact physicsVecDot_mulVec_realToComplexVec_comm (isSymm_pmlPermeability_inv μ_r ζ x)
      (curl3DR φ x) (curl3DR ψ x)
  · congr 2; ext x
    exact physicsVecDot_mulVec_realToComplexVec_comm (isSymm_pmlPermittivity ε_r ζ x) (φ x) (ψ x)

/-- Weak variational solution of the PML-truncated Maxwell problem. -/
def IsWeakPMLSolution (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) : Prop :=
  MemH0Curl Ω n E ∧
    ∀ v : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
      MemH0Curl Ω n v → pmlWeakForm Ω ε_r μ_r ζ k₀ E v = l2OmegaInner Ω f v

lemma isWeakPMLSolution_def (Ω : Set Electromagnetism.Vec3R)
    (n : Electromagnetism.Vec3R → Electromagnetism.Vec3R)
    (ε_r μ_r : Electromagnetism.Vec3R → ℝ) (ζ : Fin 3 → ℝ → ℝ) (k₀ : ℝ)
    (f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C) :
    IsWeakPMLSolution Ω n ε_r μ_r ζ k₀ f E ↔
      MemH0Curl Ω n E ∧
        ∀ v : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
          MemH0Curl Ω n v → pmlWeakForm Ω ε_r μ_r ζ k₀ E v = l2OmegaInner Ω f v := Iff.rfl

@[simp, grind =] lemma isWeakPMLSolution_iff {Ω : Set Electromagnetism.Vec3R}
    {n : Electromagnetism.Vec3R → Electromagnetism.Vec3R}
    {ε_r μ_r : Electromagnetism.Vec3R → ℝ} {ζ : Fin 3 → ℝ → ℝ} {k₀ : ℝ}
    {f E : Electromagnetism.Vec3R → Electromagnetism.Vec3C} :
    IsWeakPMLSolution Ω n ε_r μ_r ζ k₀ f E ↔
      MemH0Curl Ω n E ∧
        ∀ v : Electromagnetism.Vec3R → Electromagnetism.Vec3C,
          MemH0Curl Ω n v → pmlWeakForm Ω ε_r μ_r ζ k₀ E v = l2OmegaInner Ω f v := Iff.rfl

end Papers.arxiv_2608_22903
