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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_22903.NedelecElement

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimally Blended Quadrature, Element Matrices, and Dispersion Analysis

This module formalizes the optimally blended two-point/eight-point finite-spectral quadrature rule,
complex-symmetric discrete Maxwell assembly, exact $12 \times 12$ cubic element mass and
curl--curl matrices, and second- versus fourth-order anisotropic dispersion expansions in Lean with
standard axioms.

## Main declarations

* Optimally blended quadrature and discrete Maxwell assembly: `optimalBlendParam`,
  `blendCoeffA`, `blendCoeffB`, `unitBlendMassEntry`, `blendedNode1D`, `blendedQuad1D`,
  `blendedQuad1D_lagrange_mul`, `blendedQuad3D`, `HexCell`, `quadWeakForm`,
  `discreteMaxwellMatrix`, `discreteMaxwellRhs`, `isSymm_discreteMaxwellMatrix`.
* Cubic $12 \times 12$ element matrices: `faceSign`, `faceBit`, `elemMassMatrix`,
  `elemCurlCurlMatrix`, `discreteMaxwellMatrix_singleCube`, `curl3DC_cubeScaledBasis`,
  `elemMassMatrix_apply`, `elemCurlCurlMatrix_apply`.
* Anisotropic dispersion Taylor analysis: `anisoDispersionBranch`, `quadDispersionCoeff`,
  `quadDispersionCoeff_eq_zero_iff`, `exists_anisoDispersionBranch_tau_bound`,
  `exists_anisoDispersionBranch_gauss_bound`, `anisoDispersionBranch_gauss_isBigO`,
  `exists_anisoDispersionBranch_blended_bound`, `anisoDispersionBranch_blended_isBigO`.

## Source correspondence

Corresponds to `maxwell3g.tex`, Sections 2.4, 3.1, and 4.1:
* `\label{eq:discrete-maxwell-system}`: `HexCell`, `quadWeakForm`, `discreteMaxwellMatrix`,
  `discreteMaxwellRhs`, `isSymm_discreteMaxwellMatrix`.
* `\label{eq:blended-rule-1d}` and Section 4.1 element assembly: `optimalBlendParam`,
  `blendCoeffA`, `blendCoeffB`, `blendedNode1D`, `blendedQuad1D`, `blendedQuad3D`,
  `elemMassMatrix`, `elemCurlCurlMatrix`, `elemMassMatrix_apply`, `elemCurlCurlMatrix_apply`.
* `\label{eq:dispersion-gauss}` and `\label{eq:dispersion-blended}`: `anisoDispersionBranch`,
  `quadDispersionCoeff`, `quadDispersionCoeff_eq_zero_iff`,
  `exists_anisoDispersionBranch_gauss_bound`, `anisoDispersionBranch_gauss_isBigO`,
  `exists_anisoDispersionBranch_blended_bound`, `anisoDispersionBranch_blended_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22903

open Electromagnetism Matrix MeasureTheory Set
open scoped Matrix

/-! ### Optimally Blended Quadrature and Complex-Symmetric Discrete Maxwell System -/

section BlendedQuadratureAndAssembly

/-- Optimal finite-spectral blending parameter $\tau_p = p / (p + 1)$ for polynomial order $p$. -/
noncomputable def optimalBlendParam (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ) + 1)

lemma optimalBlendParam_def (p : ℕ) : optimalBlendParam p = (p : ℝ) / ((p : ℝ) + 1) := rfl

/-- For lowest-order elements ($p = 1$), the optimal blending parameter is $\tau = 1/2$. -/
@[simp]
theorem optimalBlendParam_one : optimalBlendParam 1 = 1 / 2 := by norm_num [optimalBlendParam]

/-- Blended diagonal 1D mass parameter $a_\tau = (2 + \tau) / 3$. -/
noncomputable def blendCoeffA (τ : ℝ) : ℝ := (2 + τ) / 3

/-- Blended off-diagonal 1D mass parameter $b_\tau = (1 - \tau) / 3$. -/
noncomputable def blendCoeffB (τ : ℝ) : ℝ := (1 - τ) / 3

lemma blendCoeffA_def (τ : ℝ) : blendCoeffA τ = (2 + τ) / 3 := rfl
lemma blendCoeffB_def (τ : ℝ) : blendCoeffB τ = (1 - τ) / 3 := rfl

@[simp]
theorem blendCoeffA_add_blendCoeffB (τ : ℝ) : blendCoeffA τ + blendCoeffB τ = 1 := by
  simp only [blendCoeffA, blendCoeffB]; ring

@[simp] theorem blendCoeffA_zero : blendCoeffA 0 = 2 / 3 := by norm_num [blendCoeffA]
@[simp] theorem blendCoeffB_zero : blendCoeffB 0 = 1 / 3 := by norm_num [blendCoeffB]
theorem blendCoeffA_half : blendCoeffA (1 / 2) = 5 / 6 := by norm_num [blendCoeffA]
theorem blendCoeffB_half : blendCoeffB (1 / 2) = 1 / 6 := by norm_num [blendCoeffB]
@[simp] theorem blendCoeffA_one : blendCoeffA 1 = 1 := by norm_num [blendCoeffA]
@[simp] theorem blendCoeffB_one : blendCoeffB 1 = 0 := by norm_num [blendCoeffB]

/-- Dimensionless 1D blended mass entry $\widetilde{B}_\tau(\alpha, \beta)$: equals $a_\tau / 2$
on the diagonal and $b_\tau / 2$ off the diagonal. -/
noncomputable def unitBlendMassEntry (τ : ℝ) (α β : Fin 2) : ℝ :=
  if α = β then blendCoeffA τ / 2 else blendCoeffB τ / 2

lemma unitBlendMassEntry_def (τ : ℝ) (α β : Fin 2) :
    unitBlendMassEntry τ α β = if α = β then blendCoeffA τ / 2 else blendCoeffB τ / 2 := rfl

lemma unitBlendMassEntry_symm (τ : ℝ) (α β : Fin 2) :
    unitBlendMassEntry τ α β = unitBlendMassEntry τ β α := by simp [unitBlendMassEntry, eq_comm]

/-- Symmetric two-point blended quadrature nodes $\widehat{x}_\pm(\tau) =
\pm \sqrt{(1 + 2\tau) / 3}$ on $[-1, 1]$. -/
noncomputable def blendedNode1D (τ : ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then -Real.sqrt ((1 + 2 * τ) / 3) else Real.sqrt ((1 + 2 * τ) / 3)

lemma blendedNode1D_def (τ : ℝ) (s : Fin 2) :
    blendedNode1D τ s =
      if s = 0 then -Real.sqrt ((1 + 2 * τ) / 3) else Real.sqrt ((1 + 2 * τ) / 3) := rfl

/-- At $\tau = 1/2$, the blended nodes are $\widehat{x}_\pm = \pm \sqrt{2/3}$. -/
theorem blendedNode1D_half_zero : blendedNode1D (1 / 2) 0 = -Real.sqrt (2 / 3) := by
  simp [blendedNode1D]; norm_num

/-- Positive node $\widehat{x}_+ = \sqrt{2/3}$ at $\tau = 1/2$. -/
theorem blendedNode1D_half_one : blendedNode1D (1 / 2) 1 = Real.sqrt (2 / 3) := by
  simp [blendedNode1D]; norm_num

lemma blendedNode1D_sq {τ : ℝ} (hτ : -1 / 2 ≤ τ) (s : Fin 2) :
    blendedNode1D τ s ^ 2 = (1 + 2 * τ) / 3 := by
  have hnn : 0 ≤ (1 + 2 * τ) / 3 := by linarith
  fin_cases s
  · change (-Real.sqrt ((1 + 2 * τ) / 3)) ^ 2 = (1 + 2 * τ) / 3
    rw [neg_sq, Real.sq_sqrt hnn]
  · change (Real.sqrt ((1 + 2 * τ) / 3)) ^ 2 = (1 + 2 * τ) / 3
    rw [Real.sq_sqrt hnn]

/-- Two-point unit-weight 1D blended quadrature rule $Q_\tau^{1\mathrm{D}}(g) =
g(\widehat{x}_-) + g(\widehat{x}_+)$ on $[-1, 1]$. -/
noncomputable def blendedQuad1D (τ : ℝ) (g : ℝ → ℝ) : ℝ :=
  g (blendedNode1D τ 0) + g (blendedNode1D τ 1)

lemma blendedQuad1D_def (τ : ℝ) (g : ℝ → ℝ) :
    blendedQuad1D τ g = g (blendedNode1D τ 0) + g (blendedNode1D τ 1) := rfl

@[simp]
theorem blendedQuad1D_const (τ c : ℝ) : blendedQuad1D τ (fun _ ↦ c) = 2 * c := by
  simp [blendedQuad1D]; ring

/-- Exactness of `blendedQuad1D τ` on affine functions $c_0 + c_1 t$ for every $\tau$. -/
theorem blendedQuad1D_affine (τ c₀ c₁ : ℝ) :
    blendedQuad1D τ (fun t ↦ c₀ + c₁ * t) = ∫ t in (-1 : ℝ)..1, (c₀ + c₁ * t) := by
  have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c₀ * s + c₁ * (s ^ 2 / 2)) (c₀ + c₁ * t) t := fun t _ ↦ by
    have h2 := ((hasDerivAt_id t).const_mul c₀).add
      (((hasDerivAt_pow 2 t).div_const 2).const_mul c₁)
    exact h2.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t) volume (-1) 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [blendedQuad1D, blendedNode1D]; ring

/-- Exactness of standard two-point Gauss quadrature ($\tau = 0$) on all cubic polynomials
$c_0 + c_1 t + c_2 t^2 + c_3 t^3$ over $[-1, 1]$. -/
theorem blendedQuad1D_zero_cubic (c₀ c₁ c₂ c₃ : ℝ) :
    blendedQuad1D 0 (fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) =
      ∫ t in (-1 : ℝ)..1, (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) := by
  have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ c₀ * s + c₁ * (s ^ 2 / 2) + c₂ * (s ^ 3 / 3) + c₃ * (s ^ 4 / 4))
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) t := fun t _ ↦ by
    have h := ((((hasDerivAt_id t).const_mul c₀).add
      (((hasDerivAt_pow 2 t).div_const 2).const_mul c₁)).add
      (((hasDerivAt_pow 3 t).div_const 3).const_mul c₂)).add
      (((hasDerivAt_pow 4 t).div_const 4).const_mul c₃)
    exact h.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
      volume (-1) 1 :=
    ((((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 3))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsq : Real.sqrt ((1 + 2 * (0 : ℝ)) / 3) ^ 2 = 1 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : blendedNode1D 0 0 = -Real.sqrt ((1 + 2 * (0 : ℝ)) / 3) := rfl
  have h1 : blendedNode1D 0 1 = Real.sqrt ((1 + 2 * (0 : ℝ)) / 3) := by simp [blendedNode1D]
  rw [blendedQuad1D, h0, h1]
  set r := Real.sqrt ((1 + 2 * (0 : ℝ)) / 3)
  have hsum : (-r) ^ 2 + r ^ 2 = 2 / 3 := by linarith [hsq]
  calc (c₀ + c₁ * (-r) + c₂ * (-r) ^ 2 + c₃ * (-r) ^ 3) +
        (c₀ + c₁ * r + c₂ * r ^ 2 + c₃ * r ^ 3)
      = 2 * c₀ + c₂ * ((-r) ^ 2 + r ^ 2) := by ring
    _ = 2 * c₀ + c₂ * (2 / 3) := by rw [hsum]
    _ = c₀ * 1 + c₁ * (1 ^ 2 / 2) + c₂ * (1 ^ 3 / 3) + c₃ * (1 ^ 4 / 4) -
          (c₀ * -1 + c₁ * ((-1) ^ 2 / 2) + c₂ * ((-1) ^ 3 / 3) + c₃ * ((-1) ^ 4 / 4)) := by ring

/-- Reference 1D blended mass evaluation: $Q_\tau^{1\mathrm{D}}(L_\alpha L_\beta) =
2 \widetilde{B}_\tau(\alpha, \beta)$ for $\tau \ge -1/2$. -/
theorem blendedQuad1D_lagrange_mul {τ : ℝ} (hτ : -1 / 2 ≤ τ) (α β : Fin 2) :
    blendedQuad1D τ (fun t ↦ lagrange1D α t * lagrange1D β t) =
      2 * unitBlendMassEntry τ α β := by
  have hsq0 := blendedNode1D_sq hτ 0
  have hsq1 := blendedNode1D_sq hτ 1
  have hsum : blendedNode1D τ 0 + blendedNode1D τ 1 = 0 := by simp [blendedNode1D]
  have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
  have hβ : β = 0 ∨ β = 1 := by fin_cases β <;> simp
  rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
  · simp only [blendedQuad1D, lagrange1D_zero, unitBlendMassEntry, blendCoeffA, ↓reduceIte]
    nlinarith [hsq0, hsq1, hsum]
  · have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [blendedQuad1D, lagrange1D_zero, lagrange1D_one, unitBlendMassEntry, blendCoeffB,
      hne, ↓reduceIte]
    nlinarith [hsq0, hsq1, hsum]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [blendedQuad1D, lagrange1D_zero, lagrange1D_one, unitBlendMassEntry, blendCoeffB,
      hne, ↓reduceIte]
    nlinarith [hsq0, hsq1, hsum]
  · simp only [blendedQuad1D, lagrange1D_one, unitBlendMassEntry, blendCoeffA, ↓reduceIte]
    nlinarith [hsq0, hsq1, hsum]

/-- Physical 1D blended linear mass identity on an interval of length $h$: the two-point rule
equals both $h \widetilde{B}_\tau(\alpha, \beta)$ and the convex combination
$(1 - \tau) M_{\mathrm{Gauss}} + \tau M_{\mathrm{GL}}$. -/
theorem interval_blended_mass_identity {τ : ℝ} (hτ : -1 / 2 ≤ τ) (h : ℝ) (α β : Fin 2) :
    (h / 2) * blendedQuad1D τ (fun t ↦ lagrange1D α t * lagrange1D β t) =
      h * (if α = β then blendCoeffA τ / 2 else blendCoeffB τ / 2) ∧
    (h / 2) * blendedQuad1D τ (fun t ↦ lagrange1D α t * lagrange1D β t) =
      (1 - τ) * (h * (if α = β then (1 / 3 : ℝ) else (1 / 6 : ℝ))) +
        τ * (h * (if α = β then (1 / 2 : ℝ) else 0)) := by
  rw [blendedQuad1D_lagrange_mul hτ α β, unitBlendMassEntry]
  refine ⟨by ring, ?_⟩
  split_ifs <;> simp only [blendCoeffA, blendCoeffB] <;> ring

/-- Eight-point tensor-product blended quadrature rule on the reference cube $\widehat{K}$. -/
noncomputable def blendedQuad3D (τ : ℝ) (G : Vec3R → ℂ) : ℂ :=
  ∑ sx : Fin 2, ∑ sy : Fin 2, ∑ sz : Fin 2,
    G ![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz]

lemma blendedQuad3D_def (τ : ℝ) (G : Vec3R → ℂ) :
    blendedQuad3D τ G =
      ∑ sx : Fin 2, ∑ sy : Fin 2, ∑ sz : Fin 2,
        G ![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz] := rfl

/-- Tensor-product factorization of `blendedQuad3D` on real separable integrands lifted to
$\mathbb{C}$. -/
theorem blendedQuad3D_mul_real (τ : ℝ) (fx fy fz : ℝ → ℝ) :
    blendedQuad3D τ (fun x ↦ ((fx (x 0) * fy (x 1) * fz (x 2) : ℝ) : ℂ)) =
      ((blendedQuad1D τ fx * blendedQuad1D τ fy * blendedQuad1D τ fz : ℝ) : ℂ) := by
  simp [blendedQuad3D, blendedQuad1D, Fin.sum_univ_two]; ring

/-- Affine hexahedral mesh cell $K = F_K(\widehat{K})$ with map $F_K(\widehat{x}) =
x_0 + J_K \widehat{x}$. -/
structure HexCell where
  /-- Affine Jacobian matrix $J_K \in \mathbb{R}^{3 \times 3}$. -/
  J_K : Mat3R
  /-- Cell center $x_0 \in \mathbb{R}^3$. -/
  x₀ : Vec3R

/-- Blended-quadrature approximation $a_h(u, v)$ of the PML-truncated Maxwell sesquilinear form
$(\widetilde{\mu}_r^{-1} \nabla \times u, \nabla \times v)_\Omega -
k_0^2 (\widetilde{\varepsilon}_r u, v)_\Omega$ over a finite list of hexahedral cells. -/
noncomputable def quadWeakForm (cells : List HexCell) (τ k₀ : ℝ)
    (invMu eps : Vec3R → Mat3C) (u v : Vec3R → Vec3C) : ℂ :=
  (cells.map fun K ↦
    ((|K.J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
      let x := K.x₀ + K.J_K *ᵥ xh
      hermitianDot (curl3DC v x) (invMu x *ᵥ curl3DC u x) -
        (k₀ ^ 2 : ℂ) * hermitianDot (v x) (eps x *ᵥ u x))).sum

lemma quadWeakForm_def (cells : List HexCell) (τ k₀ : ℝ)
    (invMu eps : Vec3R → Mat3C) (u v : Vec3R → Vec3C) :
    quadWeakForm cells τ k₀ invMu eps u v =
      (cells.map fun K ↦
        ((|K.J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
          let x := K.x₀ + K.J_K *ᵥ xh
          hermitianDot (curl3DC v x) (invMu x *ᵥ curl3DC u x) -
            (k₀ ^ 2 : ℂ) * hermitianDot (v x) (eps x *ᵥ u x))).sum := rfl

/-- Discrete Maxwell system matrix $(A_h)_{ij} = a_h(\phi_j, \phi_i)$ assembled in a real-valued
edge basis $\{\phi_i\}_{i \in I}$ with complex material tensors $(\widetilde{\mu}_r^{-1},
\widetilde{\varepsilon}_r)$. -/
noncomputable def discreteMaxwellMatrix {I : Type*} (cells : List HexCell) (τ k₀ : ℝ)
    (invMu eps : Vec3R → Mat3C) (φ : I → Vec3R → Vec3R) : Matrix I I ℂ :=
  Matrix.of fun i j ↦
    quadWeakForm cells τ k₀ invMu eps
      (fun x ↦ realToComplexVec (φ j x))
      (fun x ↦ realToComplexVec (φ i x))

lemma discreteMaxwellMatrix_def {I : Type*} (cells : List HexCell) (τ k₀ : ℝ)
    (invMu eps : Vec3R → Mat3C) (φ : I → Vec3R → Vec3R) :
    discreteMaxwellMatrix cells τ k₀ invMu eps φ =
      Matrix.of fun i j ↦
        quadWeakForm cells τ k₀ invMu eps
          (fun x ↦ realToComplexVec (φ j x))
          (fun x ↦ realToComplexVec (φ i x)) := rfl

@[simp, grind =]
lemma discreteMaxwellMatrix_apply {I : Type*} (cells : List HexCell) (τ k₀ : ℝ)
    (invMu eps : Vec3R → Mat3C) (φ : I → Vec3R → Vec3R) (i j : I) :
    discreteMaxwellMatrix cells τ k₀ invMu eps φ i j =
      quadWeakForm cells τ k₀ invMu eps
        (fun x ↦ realToComplexVec (φ j x))
        (fun x ↦ realToComplexVec (φ i x)) := rfl

/-- Discrete right-hand side vector $(F_h)_i =
\int_\Omega f(x) \cdot \overline{\phi_i(x)} \, dx$. -/
noncomputable def discreteMaxwellRhs {I : Type*} (Ω : Set Vec3R) (f : Vec3R → Vec3C)
    (φ : I → Vec3R → Vec3R) (i : I) : ℂ :=
  ∫ x in Ω, hermitianDot (realToComplexVec (φ i x)) (f x)

lemma discreteMaxwellRhs_def {I : Type*} (Ω : Set Vec3R) (f : Vec3R → Vec3C)
    (φ : I → Vec3R → Vec3R) (i : I) :
    discreteMaxwellRhs Ω f φ i = ∫ x in Ω, hermitianDot (realToComplexVec (φ i x)) (f x) := rfl

private lemma star_partialDerivC_ofReal (g : Vec3R → ℝ) (i : Fin 3) (x : Vec3R) :
    star (partialDerivC i (fun y ↦ (g y : ℂ)) x) = partialDerivC i (fun y ↦ (g y : ℂ)) x := by
  by_cases hg : DifferentiableAt ℝ g x
  · have hfd : HasFDerivAt (fun y ↦ (g y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
    rw [partialDerivC_def, hfd.fderiv]; simp
  · have hnc : ¬ DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x := fun hc ↦ by
      have hre : HasFDerivAt (fun y ↦ (g y : ℂ).re)
          (Complex.reCLM.comp (fderiv ℝ (fun y ↦ (g y : ℂ)) x)) x :=
        Complex.reCLM.hasFDerivAt.comp x hc.hasFDerivAt
      exact hg hre.differentiableAt
    rw [partialDerivC_def, fderiv_zero_of_not_differentiableAt hnc]; simp

private lemma star_curl3DC_realToComplexVec (w : Vec3R → Vec3R) (x : Vec3R) (k : Fin 3) :
    star (curl3DC (fun y ↦ realToComplexVec (w y)) x k) =
      curl3DC (fun y ↦ realToComplexVec (w y)) x k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [curl3DC_apply_zero, star_sub]
    change star (partialDerivC 1 (fun y ↦ (w y 2 : ℂ)) x) -
        star (partialDerivC 2 (fun y ↦ (w y 1 : ℂ)) x) =
      partialDerivC 1 (fun y ↦ (w y 2 : ℂ)) x - partialDerivC 2 (fun y ↦ (w y 1 : ℂ)) x
    rw [star_partialDerivC_ofReal, star_partialDerivC_ofReal]
  · rw [curl3DC_apply_one, star_sub]
    change star (partialDerivC 2 (fun y ↦ (w y 0 : ℂ)) x) -
        star (partialDerivC 0 (fun y ↦ (w y 2 : ℂ)) x) =
      partialDerivC 2 (fun y ↦ (w y 0 : ℂ)) x - partialDerivC 0 (fun y ↦ (w y 2 : ℂ)) x
    rw [star_partialDerivC_ofReal, star_partialDerivC_ofReal]
  · rw [curl3DC_apply_two, star_sub]
    change star (partialDerivC 0 (fun y ↦ (w y 1 : ℂ)) x) -
        star (partialDerivC 1 (fun y ↦ (w y 0 : ℂ)) x) =
      partialDerivC 0 (fun y ↦ (w y 1 : ℂ)) x - partialDerivC 1 (fun y ↦ (w y 0 : ℂ)) x
    rw [star_partialDerivC_ofReal, star_partialDerivC_ofReal]

private lemma hermitianDot_isSymm_comm {M : Mat3C} (hM : M.IsSymm) {u v : Vec3C}
    (hu : ∀ k, star (u k) = u k) (hv : ∀ k, star (v k) = v k) :
    hermitianDot u (M *ᵥ v) = hermitianDot v (M *ᵥ u) := by
  have h1 : hermitianDot u (M *ᵥ v) = u ⬝ᵥ (M *ᵥ v) := by
    rw [hermitianDot_def, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hu k]
  have h2 : hermitianDot v (M *ᵥ u) = v ⬝ᵥ (M *ᵥ u) := by
    rw [hermitianDot_def, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hv k]
  rw [h1, h2, ← hM.eq, Matrix.dotProduct_transpose_mulVec, hM.eq]

/-- **Complex symmetry of the discrete Maxwell matrix**: for complex-symmetric material tensors
$\widetilde{\mu}_r^{-1}(x)^T = \widetilde{\mu}_r^{-1}(x)$ and
$\widetilde{\varepsilon}_r(x)^T = \widetilde{\varepsilon}_r(x)$ (including Cartesian PML tensors)
and any real-valued edge basis $\phi$, the matrix $A_h$ is complex symmetric ($A_h^T = A_h$). -/
theorem isSymm_discreteMaxwellMatrix {I : Type*} (cells : List HexCell) (τ k₀ : ℝ)
    {invMu eps : Vec3R → Mat3C} (hMu : ∀ x, (invMu x).IsSymm) (hEps : ∀ x, (eps x).IsSymm)
    (φ : I → Vec3R → Vec3R) :
    (discreteMaxwellMatrix cells τ k₀ invMu eps φ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [discreteMaxwellMatrix_apply, quadWeakForm]
  congr 1
  refine List.map_congr_left fun K _ ↦ ?_
  congr 1
  simp only [blendedQuad3D]
  refine Finset.sum_congr rfl fun sx _ ↦ Finset.sum_congr rfl fun sy _ ↦
    Finset.sum_congr rfl fun sz _ ↦ ?_
  set x := K.x₀ + K.J_K *ᵥ ![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz]
  have hcurl := hermitianDot_isSymm_comm (hMu x)
    (star_curl3DC_realToComplexVec (φ i) x)
    (star_curl3DC_realToComplexVec (φ j) x)
  have hmass := hermitianDot_isSymm_comm (hEps x)
    (fun k ↦ by simp) (fun k ↦ by simp)
    (u := realToComplexVec (φ i x)) (v := realToComplexVec (φ j x))
  rw [hcurl, hmass]

end BlendedQuadratureAndAssembly

/-! ### Exact $12 \times 12$ Cubic Element Mass and Curl--Curl Matrices -/

section CubicElementMatrices

/-- Edge-to-face curl incidence sign $\sigma(e, d) \in \{-1, 0, +1\}$ for edge
$e = (r, \alpha, \beta)$ and face normal direction $d \in \{0, 1, 2\}$, matching the physical
curl of `cubeScaledBasis h 0 e`. -/
def faceSign (e : CubeEdge) (d : Fin 3) : ℝ :=
  if e.1 = 0 ∧ d = 1 then signNode e.2.2
  else if e.1 = 0 ∧ d = 2 then -signNode e.2.1
  else if e.1 = 1 ∧ d = 0 then -signNode e.2.2
  else if e.1 = 1 ∧ d = 2 then signNode e.2.1
  else if e.1 = 2 ∧ d = 0 then signNode e.2.2
  else if e.1 = 2 ∧ d = 1 then -signNode e.2.1
  else 0

/-- Remaining transverse Lagrange nodal bit $\beta_{\mathrm{rem}}(e, d) \in \{0, 1\}$ carried by
the $d$-th curl component of edge $e = (r, \alpha, \beta)$. -/
def faceBit (e : CubeEdge) (d : Fin 3) : Fin 2 :=
  if e.1 = 0 ∧ d = 1 then e.2.1
  else if e.1 = 0 ∧ d = 2 then e.2.2
  else if e.1 = 1 ∧ d = 0 then e.2.1
  else if e.1 = 1 ∧ d = 2 then e.2.2
  else if e.1 = 2 ∧ d = 0 then e.2.1
  else if e.1 = 2 ∧ d = 1 then e.2.2
  else 0

/-- Homogeneous cubic cell $12 \times 12$ mass matrix $M_K(\tau, h)$ defined directly by 8-point
blended quadrature of `cubeScaledBasis h 0` on $(-h/2, h/2)^3$. -/
noncomputable def elemMassMatrix (τ h : ℝ) : Matrix CubeEdge CubeEdge ℂ :=
  Matrix.of fun ei ej ↦
    let J_K : Mat3R := (h / 2 : ℝ) • (1 : Mat3R)
    ((|J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
      let x := J_K *ᵥ xh
      hermitianDot (realToComplexVec (cubeScaledBasis h 0 ei x))
        (realToComplexVec (cubeScaledBasis h 0 ej x)))

lemma elemMassMatrix_def (τ h : ℝ) :
    elemMassMatrix τ h =
      Matrix.of fun ei ej ↦
        let J_K : Mat3R := (h / 2 : ℝ) • (1 : Mat3R)
        ((|J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
          let x := J_K *ᵥ xh
          hermitianDot (realToComplexVec (cubeScaledBasis h 0 ei x))
            (realToComplexVec (cubeScaledBasis h 0 ej x))) := rfl

/-- Homogeneous cubic cell $12 \times 12$ curl--curl stiffness matrix $C_K(\tau, h)$ defined
directly by 8-point blended quadrature of the physical `curl3DC` of `cubeScaledBasis h 0` on
$(-h/2, h/2)^3$. -/
noncomputable def elemCurlCurlMatrix (τ h : ℝ) : Matrix CubeEdge CubeEdge ℂ :=
  Matrix.of fun ei ej ↦
    let J_K : Mat3R := (h / 2 : ℝ) • (1 : Mat3R)
    ((|J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
      let x := J_K *ᵥ xh
      hermitianDot
        (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ei y)) x)
        (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ej y)) x))

lemma elemCurlCurlMatrix_def (τ h : ℝ) :
    elemCurlCurlMatrix τ h =
      Matrix.of fun ei ej ↦
        let J_K : Mat3R := (h / 2 : ℝ) • (1 : Mat3R)
        ((|J_K.det| : ℝ) : ℂ) * blendedQuad3D τ (fun xh ↦
          let x := J_K *ᵥ xh
          hermitianDot
            (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ei y)) x)
            (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ej y)) x)) := rfl

/-- Single-cell compatibility: on $K = (-h/2, h/2)^3$ with unit material tensors, the discrete
Maxwell matrix equals $C_K(\tau, h) - k_0^2 M_K(\tau, h)$. -/
theorem discreteMaxwellMatrix_singleCube (τ k₀ h : ℝ) :
    discreteMaxwellMatrix [⟨(h / 2 : ℝ) • (1 : Mat3R), 0⟩] τ k₀ (fun _ ↦ 1) (fun _ ↦ 1)
        (cubeScaledBasis h 0) =
      elemCurlCurlMatrix τ h - (k₀ ^ 2 : ℂ) • elemMassMatrix τ h := by
  ext ei ej
  simp only [discreteMaxwellMatrix_apply, quadWeakForm, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, zero_add, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, elemCurlCurlMatrix, elemMassMatrix, Matrix.of_apply, blendedQuad3D,
    Matrix.one_mulVec]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]; ring

private lemma partialDerivC_scaled_lagrange_prod {h : ℝ} (α β : Fin 2) (j1 j2 i : Fin 3)
    (x : Vec3R) :
    partialDerivC i
      (fun y : Vec3R ↦
        ((lagrange1D α ((2 / h) * y j1) * lagrange1D β ((2 / h) * y j2) : ℝ) : ℂ)) x =
      ((((if i = j1 then (2 / h) * (signNode α / 2) * lagrange1D β ((2 / h) * x j2) else 0) +
        (if i = j2 then lagrange1D α ((2 / h) * x j1) * ((2 / h) * (signNode β / 2)) else 0)) :
          ℝ) : ℂ) := by
  have hcoord : ∀ j : Fin 3,
      HasFDerivAt (fun y : Vec3R ↦ (2 / h) * y j)
        ((2 / h : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt).const_smul
      (2 / h : ℝ)
  have hlag : ∀ (γ : Fin 2) (j : Fin 3),
      HasFDerivAt (fun y : Vec3R ↦ lagrange1D γ ((2 / h) * y j))
        (((signNode γ / 2) * (2 / h)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) x := by
    intro γ j
    have hd : (if γ = 0 then (-1 / 2 : ℝ) else 1 / 2) = signNode γ / 2 := by
      fin_cases γ <;> simp [signNode_def]
    have hcomp := (hd ▸ hasDerivAt_lagrange1D γ ((2 / h) * x j)).comp_hasFDerivAt x (hcoord j)
    exact hcomp.congr_fderiv (by ext v; simp [smul_smul, mul_comm])
  have hprod : HasFDerivAt
      (fun y : Vec3R ↦ lagrange1D α ((2 / h) * y j1) * lagrange1D β ((2 / h) * y j2))
      (lagrange1D α ((2 / h) * x j1) •
          (((signNode β / 2) * (2 / h)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j2) +
        lagrange1D β ((2 / h) * x j2) •
          (((signNode α / 2) * (2 / h)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j1)) x :=
    (hlag α j1).mul (hlag β j2)
  have hC : HasFDerivAt
      (fun y : Vec3R ↦
        ((lagrange1D α ((2 / h) * y j1) * lagrange1D β ((2 / h) * y j2) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (lagrange1D α ((2 / h) * x j1) •
            (((signNode β / 2) * (2 / h)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j2) +
          lagrange1D β ((2 / h) * x j2) •
            (((signNode α / 2) * (2 / h)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j1))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hprod
  rw [partialDerivC_def, hC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, stdBasisR_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  congr 1
  by_cases h1 : i = j1 <;> by_cases h2 : i = j2
  · subst h1; subst h2; simp; ring
  · subst h1
    have h2' : j2 ≠ i := fun h ↦ h2 h.symm
    simp only [↓reduceIte, mul_one, h2', mul_zero, add_zero, h2]; ring
  · subst h2
    have h1' : j1 ≠ i := fun h ↦ h1 h.symm
    simp only [↓reduceIte, mul_one, h1', mul_zero, zero_add, h1]; ring
  · have h1' : j1 ≠ i := fun h ↦ h1 h.symm
    have h2' : j2 ≠ i := fun h ↦ h2 h.symm
    simp only [h1, h2, h1', h2', ↓reduceIte, mul_zero, add_zero]

/-- Exact physical curl of `cubeScaledBasis h 0 e` for $h \ne 0$: its $d$-th component equals
$h^{-1} \sigma(e, d) L_{\beta_{\mathrm{rem}}(e, d)}((2/h) x_d)$. -/
theorem curl3DC_cubeScaledBasis {h : ℝ} (hh : h ≠ 0) (e : CubeEdge) (x : Vec3R) (d : Fin 3) :
    curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 e y)) x d =
      (((h⁻¹ * faceSign e d * lagrange1D (faceBit e d) ((2 / h) * x d)) : ℝ) : ℂ) := by
  have hfun : (fun y ↦ realToComplexVec (cubeScaledBasis h 0 e y)) =
      fun y ↦ realToComplexVec (refNedelecScaledBasis e ((2 / h : ℝ) • y)) := by
    ext y k; simp [cubeScaledBasis_apply hh]
  rw [hfun]
  rcases e with ⟨r, α, β⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  rcases hr with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  · simp [curl3DC_apply_zero, faceSign, faceBit]
  · rw [curl3DC_apply_one, faceSign, faceBit]
    have h0 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (0, α, β) ((2 / h) • y)) 0) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 1) * lagrange1D β ((2 / h) * y 2) : ℝ) : ℂ) := by
      ext y; simp
    have h2 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (0, α, β) ((2 / h) • y)) 2) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    rw [h0, h2, partialDerivC_const, sub_zero, partialDerivC_scaled_lagrange_prod]
    have h1 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h1, ↓reduceIte, zero_add, and_self]
    change (((lagrange1D α (2 / h * x 1) * (2 / h * (signNode β / 2)) : ℝ) : ℂ)) =
      (((h⁻¹ * signNode β * lagrange1D α (2 / h * x 1) : ℝ) : ℂ))
    congr 1; field_simp [hh]
  · rw [curl3DC_apply_two, faceSign, faceBit]
    have h0 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (0, α, β) ((2 / h) • y)) 0) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 1) * lagrange1D β ((2 / h) * y 2) : ℝ) : ℂ) := by
      ext y; simp
    have h1 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (0, α, β) ((2 / h) • y)) 1) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    rw [h0, h1, partialDerivC_const, zero_sub, partialDerivC_scaled_lagrange_prod]
    have h2 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h2, ↓reduceIte, add_zero, and_self, true_and]
    change -(((2 / h * (signNode α / 2) * lagrange1D β (2 / h * x 2) : ℝ) : ℂ)) =
      (((h⁻¹ * -signNode α * lagrange1D β (2 / h * x 2) : ℝ) : ℂ))
    push_cast; field_simp [hh]
  · rw [curl3DC_apply_zero, faceSign, faceBit]
    have h1 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (1, α, β) ((2 / h) • y)) 1) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 0) * lagrange1D β ((2 / h) * y 2) : ℝ) : ℂ) := by
      ext y; simp
    have h2 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (1, α, β) ((2 / h) • y)) 2) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    rw [h1, h2, partialDerivC_const, zero_sub, partialDerivC_scaled_lagrange_prod]
    have h0 : (2 : Fin 3) ≠ 0 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [h0, h10, ↓reduceIte, zero_add, false_and, and_self]
    change -(((lagrange1D α (2 / h * x 0) * (2 / h * (signNode β / 2)) : ℝ) : ℂ)) =
      (((h⁻¹ * -signNode β * lagrange1D α (2 / h * x 0) : ℝ) : ℂ))
    push_cast; field_simp [hh]
  · simp [curl3DC_apply_one, faceSign, faceBit]
  · rw [curl3DC_apply_two, faceSign, faceBit]
    have h0 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (1, α, β) ((2 / h) • y)) 0) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    have h1 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (1, α, β) ((2 / h) • y)) 1) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 0) * lagrange1D β ((2 / h) * y 2) : ℝ) : ℂ) := by
      ext y; simp
    rw [h0, h1, partialDerivC_const, sub_zero, partialDerivC_scaled_lagrange_prod]
    have h2 : (0 : Fin 3) ≠ 2 := by decide
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [h2, h10, ↓reduceIte, add_zero, false_and, and_self, true_and]
    change (((2 / h * (signNode α / 2) * lagrange1D β (2 / h * x 2) : ℝ) : ℂ)) =
      (((h⁻¹ * signNode α * lagrange1D β (2 / h * x 2) : ℝ) : ℂ))
    congr 1; field_simp [hh]
  · rw [curl3DC_apply_zero, faceSign, faceBit]
    have h1 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (2, α, β) ((2 / h) • y)) 1) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    have h2 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (2, α, β) ((2 / h) • y)) 2) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 0) * lagrange1D β ((2 / h) * y 1) : ℝ) : ℂ) := by
      ext y; simp
    rw [h1, h2, partialDerivC_const, sub_zero, partialDerivC_scaled_lagrange_prod]
    have h0 : (1 : Fin 3) ≠ 0 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h0, h20, h21, ↓reduceIte, zero_add, false_and, and_self]
    change (((lagrange1D α (2 / h * x 0) * (2 / h * (signNode β / 2)) : ℝ) : ℂ)) =
      (((h⁻¹ * signNode β * lagrange1D α (2 / h * x 0) : ℝ) : ℂ))
    congr 1; field_simp [hh]
  · rw [curl3DC_apply_one, faceSign, faceBit]
    have h0 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (2, α, β) ((2 / h) • y)) 0) =
        fun _ : Vec3R ↦ (0 : ℂ) := by ext y; simp
    have h2 : (fun y : Vec3R ↦ realToComplexVec (refNedelecScaledBasis (2, α, β) ((2 / h) • y)) 2) =
        fun y : Vec3R ↦
          ((lagrange1D α ((2 / h) * y 0) * lagrange1D β ((2 / h) * y 1) : ℝ) : ℂ) := by
      ext y; simp
    rw [h0, h2, partialDerivC_const, zero_sub, partialDerivC_scaled_lagrange_prod]
    have h1 : (0 : Fin 3) ≠ 1 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [h1, h20, h21, ↓reduceIte, add_zero, false_and, and_self, true_and]
    change -(((2 / h * (signNode α / 2) * lagrange1D β (2 / h * x 1) : ℝ) : ℂ)) =
      (((h⁻¹ * -signNode α * lagrange1D β (2 / h * x 1) : ℝ) : ℂ))
    push_cast; field_simp [hh]
  · simp [curl3DC_apply_two, faceSign, faceBit]

/-- **Closed-form $12 \times 12$ cubic element mass matrix**: orthogonal edge orientations do not
couple, while parallel edges have tensor-product entries $h^3 \widetilde{B}_\tau(\alpha_i, \alpha_j)
\widetilde{B}_\tau(\beta_i, \beta_j)$. -/
theorem elemMassMatrix_apply {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (ei ej : CubeEdge) :
    elemMassMatrix τ h ei ej =
      if ei.1 = ej.1 then
        ((h ^ 3 : ℝ) : ℂ) *
          ((if ei.2.1 = ej.2.1 then blendCoeffA τ / 2 else blendCoeffB τ / 2) : ℂ) *
          ((if ei.2.2 = ej.2.2 then blendCoeffA τ / 2 else blendCoeffB τ / 2) : ℂ)
      else 0 := by
  have hτ' : -1 / 2 ≤ τ := by linarith [hτ.1]
  have hdet : |((h / 2 : ℝ) • (1 : Mat3R)).det| = h ^ 3 / 8 := by
    have hd : ((h / 2 : ℝ) • (1 : Mat3R)).det = (h / 2) ^ 3 := by simp
    rw [hd, abs_of_pos (by positivity)]; ring
  have hunit : ∀ xh : Vec3R,
      cubeScaledBasis h 0 ei (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh) = refNedelecScaledBasis ei xh := by
    intro xh; simpa using cubeScaledBasis_comp_affine hh.ne' 0 ei xh
  have hunitj : ∀ xh : Vec3R,
      cubeScaledBasis h 0 ej (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh) = refNedelecScaledBasis ej xh := by
    intro xh; simpa using cubeScaledBasis_comp_affine hh.ne' 0 ej xh
  simp only [elemMassMatrix, Matrix.of_apply, hunit, hunitj]
  rw [hdet]
  rcases ei with ⟨ri, αi, βi⟩; rcases ej with ⟨rj, αj, βj⟩
  have hri : ri = 0 ∨ ri = 1 ∨ ri = 2 := by fin_cases ri <;> simp
  have hrj : rj = 0 ∨ rj = 1 ∨ rj = 2 := by fin_cases rj <;> simp
  rcases hri with rfl | rfl | rfl <;> rcases hrj with rfl | rfl | rfl
  · simp only [↓reduceIte, refNedelecScaledBasis_zero]
    have hdot : ∀ xh : Vec3R,
        hermitianDot
            (realToComplexVec ((lagrange1D αi (xh 1) * lagrange1D βi (xh 2)) • stdBasisR 0))
            (realToComplexVec ((lagrange1D αj (xh 1) * lagrange1D βj (xh 2)) • stdBasisR 0)) =
          (((fun _ : ℝ ↦ (1 : ℝ)) (xh 0) * (lagrange1D αi (xh 1) * lagrange1D αj (xh 1)) *
            (lagrange1D βi (xh 2) * lagrange1D βj (xh 2)) : ℝ) : ℂ) := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp; ring
    simp only [hdot]
    have hmul := blendedQuad3D_mul_real τ
      (fun _ ↦ (1 : ℝ))
      (fun t ↦ lagrange1D αi t * lagrange1D αj t)
      (fun t ↦ lagrange1D βi t * lagrange1D βj t)
    rw [hmul, blendedQuad1D_const, blendedQuad1D_lagrange_mul hτ' αi αj,
      blendedQuad1D_lagrange_mul hτ' βi βj]
    simp only [unitBlendMassEntry]; split_ifs <;> push_cast <;> ring
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (0, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (1, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (0 : Fin 3) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (0, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (2, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (0 : Fin 3) ≠ 2 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (1, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (0, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (1 : Fin 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · simp only [↓reduceIte, refNedelecScaledBasis_one]
    have hdot : ∀ xh : Vec3R,
        hermitianDot
            (realToComplexVec ((lagrange1D αi (xh 0) * lagrange1D βi (xh 2)) • stdBasisR 1))
            (realToComplexVec ((lagrange1D αj (xh 0) * lagrange1D βj (xh 2)) • stdBasisR 1)) =
          (((lagrange1D αi (xh 0) * lagrange1D αj (xh 0)) * (fun _ : ℝ ↦ (1 : ℝ)) (xh 1) *
            (lagrange1D βi (xh 2) * lagrange1D βj (xh 2)) : ℝ) : ℂ) := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp; ring
    simp only [hdot]
    have hmul := blendedQuad3D_mul_real τ
      (fun t ↦ lagrange1D αi t * lagrange1D αj t)
      (fun _ ↦ (1 : ℝ))
      (fun t ↦ lagrange1D βi t * lagrange1D βj t)
    rw [hmul, blendedQuad1D_const, blendedQuad1D_lagrange_mul hτ' αi αj,
      blendedQuad1D_lagrange_mul hτ' βi βj]
    simp only [unitBlendMassEntry]; split_ifs <;> push_cast <;> ring
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (1, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (2, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (1 : Fin 3) ≠ 2 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (2, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (0, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (2 : Fin 3) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · have hzero : ∀ xh : Vec3R,
        hermitianDot (realToComplexVec (refNedelecScaledBasis (2, αi, βi) xh))
          (realToComplexVec (refNedelecScaledBasis (1, αj, βj) xh)) = 0 := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp
    have hne : (2 : Fin 3) ≠ 1 := by decide
    simp only [hne, ↓reduceIte, blendedQuad3D, hzero, Finset.sum_const_zero, mul_zero]
  · simp only [↓reduceIte, refNedelecScaledBasis_two]
    have hdot : ∀ xh : Vec3R,
        hermitianDot
            (realToComplexVec ((lagrange1D αi (xh 0) * lagrange1D βi (xh 1)) • stdBasisR 2))
            (realToComplexVec ((lagrange1D αj (xh 0) * lagrange1D βj (xh 1)) • stdBasisR 2)) =
          (((lagrange1D αi (xh 0) * lagrange1D αj (xh 0)) *
            (lagrange1D βi (xh 1) * lagrange1D βj (xh 1)) *
              (fun _ : ℝ ↦ (1 : ℝ)) (xh 2) : ℝ) : ℂ) := fun xh ↦ by
      rw [hermitianDot_def, Fin.sum_univ_three]; simp; ring
    simp only [hdot]
    have hmul := blendedQuad3D_mul_real τ
      (fun t ↦ lagrange1D αi t * lagrange1D αj t)
      (fun t ↦ lagrange1D βi t * lagrange1D βj t)
      (fun _ ↦ (1 : ℝ))
    rw [hmul, blendedQuad1D_const, blendedQuad1D_lagrange_mul hτ' αi αj,
      blendedQuad1D_lagrange_mul hτ' βi βj]
    simp only [unitBlendMassEntry]; split_ifs <;> push_cast <;> ring

/-- **Closed-form $12 \times 12$ cubic element curl--curl matrix**:
$C_K(\tau, h)_{e_i, e_j} = h \sum_{d=0}^2 \sigma(e_i, d) \sigma(e_j, d)
\widetilde{B}_\tau(\beta_{\mathrm{rem}}(e_i, d), \beta_{\mathrm{rem}}(e_j, d))$. -/
theorem elemCurlCurlMatrix_apply {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (ei ej : CubeEdge) :
    elemCurlCurlMatrix τ h ei ej =
      (h : ℂ) * ∑ d : Fin 3,
        ((faceSign ei d * faceSign ej d *
          unitBlendMassEntry τ (faceBit ei d) (faceBit ej d) : ℝ) : ℂ) := by
  have hτ' : -1 / 2 ≤ τ := by linarith [hτ.1]
  have hdet : |((h / 2 : ℝ) • (1 : Mat3R)).det| = h ^ 3 / 8 := by
    have hd : ((h / 2 : ℝ) • (1 : Mat3R)).det = (h / 2) ^ 3 := by simp
    rw [hd, abs_of_pos (by positivity)]; ring
  have hscale : ∀ (xh : Vec3R) (d : Fin 3),
      (2 / h) * ((((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh) d) = xh d := fun xh d ↦ by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    field_simp [hh.ne']
  simp only [elemCurlCurlMatrix, Matrix.of_apply]
  rw [hdet]
  have hquad : blendedQuad3D τ (fun xh ↦
      hermitianDot
        (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ei y))
          (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh))
        (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ej y))
          (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh))) =
      ∑ d : Fin 3, blendedQuad3D τ (fun xh ↦
        (((h⁻¹ ^ 2 * (faceSign ei d * faceSign ej d)) *
          (lagrange1D (faceBit ei d) (xh d) * lagrange1D (faceBit ej d) (xh d)) : ℝ) : ℂ)) := by
    have hterm_eq : ∀ xh : Vec3R,
        hermitianDot
          (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ei y))
            (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh))
          (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ej y))
            (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh)) =
        ∑ d : Fin 3,
          (((h⁻¹ ^ 2 * (faceSign ei d * faceSign ej d)) *
            (lagrange1D (faceBit ei d) (xh d) * lagrange1D (faceBit ej d) (xh d)) : ℝ) : ℂ) := by
      intro xh
      rw [hermitianDot_def]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [curl3DC_cubeScaledBasis hh.ne', curl3DC_cubeScaledBasis hh.ne',
        hscale xh d, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    simp only [blendedQuad3D]
    have hsum1 : ∀ sx sy sz : Fin 2,
        hermitianDot
          (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ei y))
            (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ
              ![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz]))
          (curl3DC (fun y ↦ realToComplexVec (cubeScaledBasis h 0 ej y))
            (((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ
              ![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz])) =
        ∑ d : Fin 3,
          (((h⁻¹ ^ 2 * (faceSign ei d * faceSign ej d)) *
            (lagrange1D (faceBit ei d)
                (![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz] d) *
              lagrange1D (faceBit ej d)
                (![blendedNode1D τ sx, blendedNode1D τ sy, blendedNode1D τ sz] d)) : ℝ) : ℂ) :=
      fun sx sy sz ↦ hterm_eq _
    simp_rw [hsum1, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
      (t := (Finset.univ : Finset (Fin 3)))]
  rw [hquad, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hpow : (h : ℂ) ^ 3 * ((h : ℂ)⁻¹ ^ 2) = (h : ℂ) := by
    rw [inv_pow, pow_succ', mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc), mul_one]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by fin_cases d <;> simp
  rcases hd with rfl | rfl | rfl
  · have h0 : (fun xh : Vec3R ↦
        (((h⁻¹ ^ 2 * (faceSign ei 0 * faceSign ej 0)) *
          (lagrange1D (faceBit ei 0) (xh 0) * lagrange1D (faceBit ej 0) (xh 0)) : ℝ) : ℂ)) =
        fun xh : Vec3R ↦
          ((((h⁻¹ ^ 2 * (faceSign ei 0 * faceSign ej 0)) *
            (lagrange1D (faceBit ei 0) (xh 0) * lagrange1D (faceBit ej 0) (xh 0))) *
              (fun _ : ℝ ↦ (1 : ℝ)) (xh 1) * (fun _ : ℝ ↦ (1 : ℝ)) (xh 2) : ℝ) : ℂ) := by
      ext xh; simp
    have hmul := blendedQuad3D_mul_real τ
      (fun t ↦ (h⁻¹ ^ 2 * (faceSign ei 0 * faceSign ej 0)) *
        (lagrange1D (faceBit ei 0) t * lagrange1D (faceBit ej 0) t))
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    rw [h0, hmul, blendedQuad1D_const]
    have hq := blendedQuad1D_lagrange_mul hτ' (faceBit ei 0) (faceBit ej 0)
    have hq' : blendedQuad1D τ (fun t : ℝ ↦
        (h⁻¹ ^ 2 * (faceSign ei 0 * faceSign ej 0)) *
          (lagrange1D (faceBit ei 0) t * lagrange1D (faceBit ej 0) t)) =
        h⁻¹ ^ 2 * (faceSign ei 0 * faceSign ej 0) *
          (2 * unitBlendMassEntry τ (faceBit ei 0) (faceBit ej 0)) := by
      simp only [blendedQuad1D] at hq ⊢; rw [← mul_add, hq]
    rw [hq']; push_cast
    calc ((h : ℂ) ^ 3 / 8) *
          (((h : ℂ)⁻¹ ^ 2 * (↑(faceSign ei 0) * ↑(faceSign ej 0)) *
            (2 * ↑(unitBlendMassEntry τ (faceBit ei 0) (faceBit ej 0)))) *
            (2 * 1) * (2 * 1))
        = ((h : ℂ) ^ 3 * (h : ℂ)⁻¹ ^ 2) *
            (↑(faceSign ei 0) * ↑(faceSign ej 0) *
              ↑(unitBlendMassEntry τ (faceBit ei 0) (faceBit ej 0))) := by ring
      _ = (h : ℂ) * (↑(faceSign ei 0) * ↑(faceSign ej 0) *
            ↑(unitBlendMassEntry τ (faceBit ei 0) (faceBit ej 0))) := by rw [hpow]
  · have h1 : (fun xh : Vec3R ↦
        (((h⁻¹ ^ 2 * (faceSign ei 1 * faceSign ej 1)) *
          (lagrange1D (faceBit ei 1) (xh 1) * lagrange1D (faceBit ej 1) (xh 1)) : ℝ) : ℂ)) =
        fun xh : Vec3R ↦
          (((fun _ : ℝ ↦ (1 : ℝ)) (xh 0) *
            ((h⁻¹ ^ 2 * (faceSign ei 1 * faceSign ej 1)) *
              (lagrange1D (faceBit ei 1) (xh 1) * lagrange1D (faceBit ej 1) (xh 1))) *
            (fun _ : ℝ ↦ (1 : ℝ)) (xh 2) : ℝ) : ℂ) := by ext xh; simp
    have hmul := blendedQuad3D_mul_real τ
      (fun _ ↦ (1 : ℝ))
      (fun t ↦ (h⁻¹ ^ 2 * (faceSign ei 1 * faceSign ej 1)) *
        (lagrange1D (faceBit ei 1) t * lagrange1D (faceBit ej 1) t))
      (fun _ ↦ (1 : ℝ))
    rw [h1, hmul, blendedQuad1D_const]
    have hq := blendedQuad1D_lagrange_mul hτ' (faceBit ei 1) (faceBit ej 1)
    have hq' : blendedQuad1D τ (fun t : ℝ ↦
        (h⁻¹ ^ 2 * (faceSign ei 1 * faceSign ej 1)) *
          (lagrange1D (faceBit ei 1) t * lagrange1D (faceBit ej 1) t)) =
        h⁻¹ ^ 2 * (faceSign ei 1 * faceSign ej 1) *
          (2 * unitBlendMassEntry τ (faceBit ei 1) (faceBit ej 1)) := by
      simp only [blendedQuad1D] at hq ⊢; rw [← mul_add, hq]
    rw [hq']; push_cast
    calc ((h : ℂ) ^ 3 / 8) *
          ((2 * 1) *
            ((h : ℂ)⁻¹ ^ 2 * (↑(faceSign ei 1) * ↑(faceSign ej 1)) *
              (2 * ↑(unitBlendMassEntry τ (faceBit ei 1) (faceBit ej 1)))) *
            (2 * 1))
        = ((h : ℂ) ^ 3 * (h : ℂ)⁻¹ ^ 2) *
            (↑(faceSign ei 1) * ↑(faceSign ej 1) *
              ↑(unitBlendMassEntry τ (faceBit ei 1) (faceBit ej 1))) := by ring
      _ = (h : ℂ) * (↑(faceSign ei 1) * ↑(faceSign ej 1) *
            ↑(unitBlendMassEntry τ (faceBit ei 1) (faceBit ej 1))) := by rw [hpow]
  · have h2 : (fun xh : Vec3R ↦
        (((h⁻¹ ^ 2 * (faceSign ei 2 * faceSign ej 2)) *
          (lagrange1D (faceBit ei 2) (xh 2) * lagrange1D (faceBit ej 2) (xh 2)) : ℝ) : ℂ)) =
        fun xh : Vec3R ↦
          (((fun _ : ℝ ↦ (1 : ℝ)) (xh 0) * (fun _ : ℝ ↦ (1 : ℝ)) (xh 1) *
            ((h⁻¹ ^ 2 * (faceSign ei 2 * faceSign ej 2)) *
              (lagrange1D (faceBit ei 2) (xh 2) * lagrange1D (faceBit ej 2) (xh 2))) : ℝ) : ℂ) := by
      ext xh; simp
    have hmul := blendedQuad3D_mul_real τ
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun t ↦ (h⁻¹ ^ 2 * (faceSign ei 2 * faceSign ej 2)) *
        (lagrange1D (faceBit ei 2) t * lagrange1D (faceBit ej 2) t))
    rw [h2, hmul, blendedQuad1D_const]
    have hq := blendedQuad1D_lagrange_mul hτ' (faceBit ei 2) (faceBit ej 2)
    have hq' : blendedQuad1D τ (fun t : ℝ ↦
        (h⁻¹ ^ 2 * (faceSign ei 2 * faceSign ej 2)) *
          (lagrange1D (faceBit ei 2) t * lagrange1D (faceBit ej 2) t)) =
        h⁻¹ ^ 2 * (faceSign ei 2 * faceSign ej 2) *
          (2 * unitBlendMassEntry τ (faceBit ei 2) (faceBit ej 2)) := by
      simp only [blendedQuad1D] at hq ⊢; rw [← mul_add, hq]
    rw [hq']; push_cast
    calc ((h : ℂ) ^ 3 / 8) *
          ((2 * 1) * (2 * 1) *
            ((h : ℂ)⁻¹ ^ 2 * (↑(faceSign ei 2) * ↑(faceSign ej 2)) *
              (2 * ↑(unitBlendMassEntry τ (faceBit ei 2) (faceBit ej 2)))))
        = ((h : ℂ) ^ 3 * (h : ℂ)⁻¹ ^ 2) *
            (↑(faceSign ei 2) * ↑(faceSign ej 2) *
              ↑(unitBlendMassEntry τ (faceBit ei 2) (faceBit ej 2))) := by ring
      _ = (h : ℂ) * (↑(faceSign ei 2) * ↑(faceSign ej 2) *
            ↑(unitBlendMassEntry τ (faceBit ei 2) (faceBit ej 2))) := by rw [hpow]

end CubicElementMatrices

/-! ### Anisotropic Dispersion Branch and Second- vs. Fourth-Order Taylor Expansions -/

section DispersionAnalysis

/-- Three-dimensional transverse Maxwell dispersion branch on an anisotropic Cartesian grid with
mesh spacings $h = (h_0, h_1, h_2)$ and wave vector $\xi = (\xi_0, \xi_1, \xi_2)$:
$\lambda_{h,\tau}(\xi) = \sum_{j=0}^2 \frac{4 \sin^2(h_j \xi_j / 2)}{h_j^2 (a_\tau + b_\tau
\cos(h_j \xi_j))}$. -/
noncomputable def anisoDispersionBranch (τ : ℝ) (h ξ : Vec3R) : ℝ :=
  ∑ j : Fin 3,
    4 * Real.sin (h j * ξ j / 2) ^ 2 /
      (h j ^ 2 * (blendCoeffA τ + blendCoeffB τ * Real.cos (h j * ξ j)))

lemma anisoDispersionBranch_def (τ : ℝ) (h ξ : Vec3R) :
    anisoDispersionBranch τ h ξ =
      ∑ j : Fin 3,
        4 * Real.sin (h j * ξ j / 2) ^ 2 /
          (h j ^ 2 * (blendCoeffA τ + blendCoeffB τ * Real.cos (h j * ξ j))) := rfl

/-- Leading quadratic dispersion error coefficient $c_2(\tau) = b_\tau / 2 - 1 / 12 =
(1 - 2\tau) / 12$. -/
noncomputable def quadDispersionCoeff (τ : ℝ) : ℝ := blendCoeffB τ / 2 - 1 / 12

lemma quadDispersionCoeff_def (τ : ℝ) : quadDispersionCoeff τ = blendCoeffB τ / 2 - 1 / 12 := rfl

theorem quadDispersionCoeff_eq (τ : ℝ) : quadDispersionCoeff τ = (1 - 2 * τ) / 12 := by
  simp only [quadDispersionCoeff, blendCoeffB]; ring

/-- **Optimality of $\tau = 1/2$**: the quadratic dispersion error coefficient vanishes if and
only if $\tau = 1 / 2$. -/
@[simp]
theorem quadDispersionCoeff_eq_zero_iff (τ : ℝ) :
    quadDispersionCoeff τ = 0 ↔ τ = 1 / 2 := by
  rw [quadDispersionCoeff_eq]; constructor <;> intro h <;> linarith

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hcont : ContinuousOn (fun t ↦ -f t) (Icc 0 u) :=
    fun t _ ↦ (hd t).neg.continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico 0 u, HasDerivWithinAt (fun s ↦ -f s) (-f' t) (Ici t) t :=
    fun t _ ↦ (hd t).neg.hasDerivWithinAt
  have hle := image_le_of_deriv_right_le_deriv_boundary hcont hder
    (by simp [h0] : -f 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) 0) continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (0 : ℝ))
    (fun t ht ↦ by linarith [hnn t ht.1]) ⟨hu, le_rfl⟩
  linarith

private lemma cos_taylor_bounds (u : ℝ) :
    |(1 - Real.cos u) - (u ^ 2 / 2 - u ^ 4 / 24)| ≤ u ^ 6 / 720 ∧
    |(1 - Real.cos u) - (u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720)| ≤ u ^ 8 / 40320 := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t →
      |(1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24)| ≤ t ^ 6 / 720 ∧
      |(1 - Real.cos t) - (t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 720)| ≤ t ^ 8 / 40320 by
    rcases le_total 0 u with hu | hu
    · exact hpos u hu
    · have hp := hpos (-u) (by linarith)
      have hev : ∀ (n : ℕ), (-u) ^ (2 * n) = u ^ (2 * n) := fun n ↦ by
        rw [pow_mul, neg_sq, ← pow_mul]
      simpa only [Real.cos_neg, hev 1, hev 2, hev 3, hev 4] using hp
  intro t ht
  have hd_pow : ∀ (n : ℕ) (c s : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * s ^ n / c) s :=
    fun n c s ↦ (hasDerivAt_pow (n + 1) s).div_const c
  have hcos4 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (f' := fun x ↦ Real.sin x - (x - x ^ 3 / 6))
      (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) hs
    · have h1 := (((hasDerivAt_const x (1 : ℝ)).sub (hd_pow 1 2 x)).add (hd_pow 3 24 x)).sub
        (Real.hasDerivAt_cos x)
      exact h1.congr_deriv (by push_cast; ring)
    · linarith [Real.sin_ge_sub_cube hx]
  have hsin5 : ∀ s : ℝ, 0 ≤ s → 0 ≤ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (f' := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
      (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) hs
    · have h1 := (((hasDerivAt_id x).sub (hd_pow 2 6 x)).add (hd_pow 4 120 x)).sub
        (Real.hasDerivAt_sin x)
      exact h1.congr_deriv (by push_cast; ring)
    · linarith [hcos4 x hx]
  have hcos6 : ∀ s : ℝ, 0 ≤ s →
      0 ≤ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (f' := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) hs
    · have h1 := (Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub (hd_pow 1 2 x)).add (hd_pow 3 24 x)).sub
          (hd_pow 5 720 x))
      exact h1.congr_deriv (by push_cast; ring)
    · linarith [hsin5 x hx]
  have hsin7 : ∀ s : ℝ, 0 ≤ s →
      0 ≤ Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040) := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun x ↦ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (f' := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
      (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) hs
    · have h1 := (Real.hasDerivAt_sin x).sub
        ((((hasDerivAt_id x).sub (hd_pow 2 6 x)).add (hd_pow 4 120 x)).sub (hd_pow 6 5040 x))
      exact h1.congr_deriv (by push_cast; ring)
    · linarith [hcos6 x hx]
  have hcos8 : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s := by
    intro s hs
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x)
      (f' := fun x ↦ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
      (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) hs
    · have h1 := (((((hasDerivAt_const x (1 : ℝ)).sub (hd_pow 1 2 x)).add (hd_pow 3 24 x)).sub
          (hd_pow 5 720 x)).add (hd_pow 7 40320 x)).sub (Real.hasDerivAt_cos x)
      exact h1.congr_deriv (by push_cast; ring)
    · linarith [hsin7 x hx]
  have hb4 := hcos4 t ht; have hb6 := hcos6 t ht; have hb8 := hcos8 t ht
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private noncomputable def disp1D (τ u : ℝ) : ℝ :=
  4 * Real.sin (u / 2) ^ 2 / (blendCoeffA τ + blendCoeffB τ * Real.cos u)

private lemma disp1D_eq_one_sub_cos (τ u : ℝ) :
    disp1D τ u = 2 * (1 - Real.cos u) / (1 - blendCoeffB τ * (1 - Real.cos u)) := by
  have hsin : 4 * Real.sin (u / 2) ^ 2 = 2 * (1 - Real.cos u) := by
    have h := Real.sin_sq_eq_half_sub (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h; linarith
  have hden : blendCoeffA τ + blendCoeffB τ * Real.cos u =
      1 - blendCoeffB τ * (1 - Real.cos u) := by simp only [blendCoeffA, blendCoeffB]; ring
  rw [disp1D, hsin, hden]

private lemma denom_lower_bound {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    1 / 3 ≤ 1 - blendCoeffB τ * (1 - Real.cos u) := by
  have hb_nn : 0 ≤ blendCoeffB τ := by simp only [blendCoeffB]; linarith [hτ.2]
  have hb_le : blendCoeffB τ ≤ 1 / 3 := by simp only [blendCoeffB]; linarith [hτ.1]
  have hc1 : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  have hc2 : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
  nlinarith

private lemma disp1D_tau_bound {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : |u| ≤ 1) :
    |disp1D τ u - (u ^ 2 + quadDispersionCoeff τ * u ^ 4)| ≤ u ^ 6 := by
  set s := 1 - Real.cos u
  set b := blendCoeffB τ
  set r6 := s - (u ^ 2 / 2 - u ^ 4 / 24)
  have hden : 1 / 3 ≤ 1 - b * s := denom_lower_bound hτ u
  have hden_pos : 0 < 1 - b * s := by linarith
  have hs_def : s = u ^ 2 / 2 - u ^ 4 / 24 + r6 := by ring
  have hr6 : |r6| ≤ u ^ 6 / 720 := (cos_taylor_bounds u).1
  have hb0 : 0 ≤ b := by simp only [b, blendCoeffB]; linarith [hτ.2]
  have hb1 : b ≤ 1 / 3 := by simp only [b, blendCoeffB]; linarith [hτ.1]
  have hu2 : u ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |u| ≤ |1| by simpa using hu); simpa using this
  have hu6_nn : 0 ≤ u ^ 6 := by positivity
  have hu8_le : u ^ 8 ≤ u ^ 6 := by nlinarith [hu6_nn, hu2]
  have halg : 2 * s / (1 - b * s) - (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) =
      (2 * r6 + (b ^ 2 / 4 - b / 12) * u ^ 6 + (-b ^ 2 / 48 + b / 288) * u ^ 8 +
        b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) * r6) / (1 - b * s) := by
    have hmul : (1 - b * s) * (2 * s / (1 - b * s) - (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)) =
        2 * s - (1 - b * s) * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) := by
      rw [mul_sub, mul_div_cancel₀ _ hden_pos.ne']
    rw [eq_div_iff hden_pos.ne']
    calc (2 * s / (1 - b * s) - (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)) * (1 - b * s)
        = (1 - b * s) * (2 * s / (1 - b * s) - (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)) := by ring
      _ = 2 * s - (1 - b * s) * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) := hmul
      _ = 2 * r6 + (b ^ 2 / 4 - b / 12) * u ^ 6 + (-b ^ 2 / 48 + b / 288) * u ^ 8 +
            b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) * r6 := by rw [hs_def]; ring
  rw [disp1D_eq_one_sub_cos, quadDispersionCoeff, halg, abs_div, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hb_prod1 : |b ^ 2 / 4 - b / 12| ≤ 1 / 12 := by
    rw [abs_le]; constructor <;> nlinarith
  have hb_prod2 : |-b ^ 2 / 48 + b / 288| ≤ 1 / 48 := by
    rw [abs_le]; constructor <;> nlinarith
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hu4_le : u ^ 4 ≤ 1 := by nlinarith [hu2, sq_nonneg u]
  have hpoly_in : |u ^ 2 + (b / 2 - 1 / 12) * u ^ 4| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hpoly : |b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hb0]; nlinarith
  have htri : |2 * r6 + (b ^ 2 / 4 - b / 12) * u ^ 6 + (-b ^ 2 / 48 + b / 288) * u ^ 8 +
      b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) * r6| ≤
      2 * |r6| + |b ^ 2 / 4 - b / 12| * u ^ 6 + |-b ^ 2 / 48 + b / 288| * u ^ 8 +
        |b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)| * |r6| := by
    have h1 := abs_add_le
      (2 * r6 + (b ^ 2 / 4 - b / 12) * u ^ 6 + (-b ^ 2 / 48 + b / 288) * u ^ 8)
      (b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) * r6)
    have h2 := abs_add_le
      (2 * r6 + (b ^ 2 / 4 - b / 12) * u ^ 6)
      ((-b ^ 2 / 48 + b / 288) * u ^ 8)
    have h3 := abs_add_le (2 * r6) ((b ^ 2 / 4 - b / 12) * u ^ 6)
    have ha1 : |2 * r6| = 2 * |r6| := by rw [abs_mul]; norm_num
    have ha2 : |(b ^ 2 / 4 - b / 12) * u ^ 6| = |b ^ 2 / 4 - b / 12| * u ^ 6 := by
      rw [abs_mul, abs_of_nonneg hu6_nn]
    have ha3 : |(-b ^ 2 / 48 + b / 288) * u ^ 8| = |-b ^ 2 / 48 + b / 288| * u ^ 8 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 8)]
    have ha4 : |b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4) * r6| =
        |b * (u ^ 2 + (b / 2 - 1 / 12) * u ^ 4)| * |r6| := abs_mul _ _
    linarith
  have hr6_nn : 0 ≤ |r6| := abs_nonneg r6
  have hu8_nn : 0 ≤ u ^ 8 := by positivity
  nlinarith

private lemma disp1D_blended_bound {u : ℝ} (hu : |u| ≤ 1) :
    |disp1D (1 / 2) u - (u ^ 2 - u ^ 6 / 240)| ≤ u ^ 8 := by
  set s := 1 - Real.cos u
  set r8 := s - (u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720)
  have hτ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hden : 1 / 3 ≤ 1 - blendCoeffB (1 / 2) * s := denom_lower_bound hτ u
  rw [blendCoeffB_half] at hden
  have hden_pos : 0 < 1 - (1 / 6 : ℝ) * s := by linarith
  have hs_def : s = u ^ 2 / 2 - u ^ 4 / 24 + u ^ 6 / 720 + r8 := by ring
  have hr8 : |r8| ≤ u ^ 8 / 40320 := (cos_taylor_bounds u).2
  have hu2 : u ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |u| ≤ |1| by simpa using hu); simpa using this
  have hu8_nn : 0 ≤ u ^ 8 := by positivity
  have hu10_le : u ^ 10 ≤ u ^ 8 := by nlinarith [hu8_nn, hu2]
  have hu12_le : u ^ 12 ≤ u ^ 8 := by nlinarith [hu10_le, hu2, show 0 ≤ u ^ 10 by positivity]
  have halg : 2 * s / (1 - (1 / 6 : ℝ) * s) - (u ^ 2 - u ^ 6 / 240) =
      (2 * r8 - (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560 - u ^ 12 / 1036800 +
        (u ^ 2 / 6 - u ^ 6 / 1440) * r8) / (1 - (1 / 6 : ℝ) * s) := by
    have hmul : (1 - (1 / 6 : ℝ) * s) * (2 * s / (1 - (1 / 6 : ℝ) * s) - (u ^ 2 - u ^ 6 / 240)) =
        2 * s - (1 - (1 / 6 : ℝ) * s) * (u ^ 2 - u ^ 6 / 240) := by
      rw [mul_sub, mul_div_cancel₀ _ hden_pos.ne']
    rw [eq_div_iff hden_pos.ne']
    calc (2 * s / (1 - (1 / 6 : ℝ) * s) - (u ^ 2 - u ^ 6 / 240)) * (1 - (1 / 6 : ℝ) * s)
        = (1 - (1 / 6 : ℝ) * s) * (2 * s / (1 - (1 / 6 : ℝ) * s) - (u ^ 2 - u ^ 6 / 240)) := by ring
      _ = 2 * s - (1 - (1 / 6 : ℝ) * s) * (u ^ 2 - u ^ 6 / 240) := hmul
      _ = 2 * r8 - (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560 - u ^ 12 / 1036800 +
            (u ^ 2 / 6 - u ^ 6 / 1440) * r8 := by rw [hs_def]; ring
  rw [disp1D_eq_one_sub_cos, blendCoeffB_half, halg, abs_div, abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
  have hu6_nn : 0 ≤ u ^ 6 := by positivity
  have hu6_le : u ^ 6 ≤ 1 := by nlinarith [hu2, sq_nonneg u, show 0 ≤ u ^ 4 by positivity]
  have hpoly : |u ^ 2 / 6 - u ^ 6 / 1440| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have htri : |2 * r8 - (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560 - u ^ 12 / 1036800 +
      (u ^ 2 / 6 - u ^ 6 / 1440) * r8| ≤
      2 * |r8| + (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560 + u ^ 12 / 1036800 +
        |u ^ 2 / 6 - u ^ 6 / 1440| * |r8| := by
    have h1 := abs_add_le
      (2 * r8 - (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560 - u ^ 12 / 1036800)
      ((u ^ 2 / 6 - u ^ 6 / 1440) * r8)
    have h2 := abs_sub
      (2 * r8 - (1 / 8640 : ℝ) * u ^ 8 + u ^ 10 / 34560)
      (u ^ 12 / 1036800)
    have h3 := abs_add_le (2 * r8 - (1 / 8640 : ℝ) * u ^ 8) (u ^ 10 / 34560)
    have h4 := abs_sub (2 * r8) ((1 / 8640 : ℝ) * u ^ 8)
    have ha1 : |2 * r8| = 2 * |r8| := by rw [abs_mul]; norm_num
    have ha2 : |(1 / 8640 : ℝ) * u ^ 8| = (1 / 8640 : ℝ) * u ^ 8 :=
      abs_of_nonneg (by positivity)
    have ha3 : |u ^ 10 / 34560| = u ^ 10 / 34560 := abs_of_nonneg (by positivity)
    have ha4 : |u ^ 12 / 1036800| = u ^ 12 / 1036800 := abs_of_nonneg (by positivity)
    have ha5 : |(u ^ 2 / 6 - u ^ 6 / 1440) * r8| = |u ^ 2 / 6 - u ^ 6 / 1440| * |r8| :=
      abs_mul _ _
    linarith
  have hr8_nn : 0 ≤ |r8| := abs_nonneg r8
  nlinarith

private lemma coord_sq_le_euclidNormR_sq (ξ : Vec3R) (j : Fin 3) :
    ξ j ^ 2 ≤ euclidNormR ξ ^ 2 := by
  rw [euclidNormR_sq, normSqR_eq_sum_sq]
  have h0 : 0 ≤ ξ 0 ^ 2 := sq_nonneg _; have h1 : 0 ≤ ξ 1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ξ 2 ^ 2 := sq_nonneg _
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl <;> linarith

private lemma coord_le_max3 (h : Vec3R) (j : Fin 3) :
    h j ≤ max (h 0) (max (h 1) (h 2)) := by
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Quantitative dispersion expansion for general $\tau \in [0, 1]$:
$|\lambda_{h,\tau}(\xi) - (|\xi|^2 + c_2(\tau) \sum_j h_j^2 \xi_j^4)| \le 3 h_{\max}^4 |\xi|^6$. -/
theorem exists_anisoDispersionBranch_tau_bound :
    ∃ C > 0, ∀ (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (h ξ : Vec3R), (∀ j, 0 < h j) → (∀ j, |h j * ξ j| ≤ 1) →
        |anisoDispersionBranch τ h ξ -
            (normSqR ξ + quadDispersionCoeff τ * ∑ j : Fin 3, h j ^ 2 * ξ j ^ 4)| ≤
          C * (max (h 0) (max (h 1) (h 2))) ^ 4 * euclidNormR ξ ^ 6 := by
  refine ⟨3, by norm_num, fun τ hτ h ξ hh hξ ↦ ?_⟩
  have hsum : anisoDispersionBranch τ h ξ -
      (normSqR ξ + quadDispersionCoeff τ * ∑ j : Fin 3, h j ^ 2 * ξ j ^ 4) =
      ∑ j : Fin 3,
        (disp1D τ (h j * ξ j) -
          ((h j * ξ j) ^ 2 + quadDispersionCoeff τ * (h j * ξ j) ^ 4)) / h j ^ 2 := by
    rw [anisoDispersionBranch, normSqR_eq_sum_sq, Finset.mul_sum]
    simp only [Fin.sum_univ_three, disp1D]
    have h0 := (hh 0).ne'; have h1 := (hh 1).ne'; have h2 := (hh 2).ne'
    field_simp [h0, h1, h2]; ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set hM := max (h 0) (max (h 1) (h 2))
  have hterm : ∀ j : Fin 3,
      |(disp1D τ (h j * ξ j) -
          ((h j * ξ j) ^ 2 + quadDispersionCoeff τ * (h j * ξ j) ^ 4)) / h j ^ 2| ≤
        hM ^ 4 * euclidNormR ξ ^ 6 := fun j ↦ by
    have hj_pos : 0 < h j ^ 2 := sq_pos_of_pos (hh j)
    rw [abs_div, abs_of_pos hj_pos, div_le_iff₀ hj_pos]
    have hb := disp1D_tau_bound hτ (hξ j)
    have hpow : (h j * ξ j) ^ 6 = h j ^ 4 * ξ j ^ 6 * h j ^ 2 := by ring
    rw [hpow] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hj_pos.le)
    have hh4 : h j ^ 4 ≤ hM ^ 4 := pow_le_pow_left₀ (hh j).le (coord_le_max3 h j) 4
    have hξ6 : ξ j ^ 6 ≤ euclidNormR ξ ^ 6 := by
      have hsq := coord_sq_le_euclidNormR_sq ξ j
      have h1 : (ξ j ^ 2) ^ 3 ≤ (euclidNormR ξ ^ 2) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 3
      calc ξ j ^ 6 = (ξ j ^ 2) ^ 3 := by ring
        _ ≤ (euclidNormR ξ ^ 2) ^ 3 := h1
        _ = euclidNormR ξ ^ 6 := by ring
    exact mul_le_mul hh4 hξ6 (by positivity) (by positivity)
  calc ∑ j : Fin 3,
        |(disp1D τ (h j * ξ j) -
            ((h j * ξ j) ^ 2 + quadDispersionCoeff τ * (h j * ξ j) ^ 4)) / h j ^ 2|
      ≤ ∑ _j : Fin 3, hM ^ 4 * euclidNormR ξ ^ 6 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 3 * hM ^ 4 * euclidNormR ξ ^ 6 := by simp; ring

/-- **Standard Gauss dispersion expansion ($\tau = 0$)**:
$\lambda_{h,\mathrm{G}}(\xi) = |\xi|^2 + \frac{1}{12} \sum_{j=0}^2 h_j^2 \xi_j^4 +
O(h_{\max}^4 |\xi|^6)$. -/
theorem exists_anisoDispersionBranch_gauss_bound :
    ∃ C > 0, ∀ (h ξ : Vec3R), (∀ j, 0 < h j) → (∀ j, |h j * ξ j| ≤ 1) →
      |anisoDispersionBranch 0 h ξ -
          (normSqR ξ + (1 / 12 : ℝ) * ∑ j : Fin 3, h j ^ 2 * ξ j ^ 4)| ≤
        C * (max (h 0) (max (h 1) (h 2))) ^ 4 * euclidNormR ξ ^ 6 := by
  rcases exists_anisoDispersionBranch_tau_bound with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun h ξ hh hξ ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcoeff : quadDispersionCoeff 0 = 1 / 12 := by rw [quadDispersionCoeff_eq]; norm_num
  simpa [hcoeff] using hbound 0 h0 h ξ hh hξ

private lemma small_step_abs_mul_le_one {h₀ ξ : Vec3R} (hh₀ : ∀ j, 0 < h₀ j) {s : ℝ}
    (hs_pos : 0 < s)
    (hs_lt : s < (1 + max (h₀ 0) (max (h₀ 1) (h₀ 2)) * (|ξ 0| + |ξ 1| + |ξ 2|))⁻¹)
    (j : Fin 3) : |(s • h₀) j * ξ j| ≤ 1 := by
  set hM := max (h₀ 0) (max (h₀ 1) (h₀ 2))
  have hhM_pos : 0 < hM := (hh₀ 0).trans_le (le_max_left _ _)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (hh₀ j)]
  have hj_le : h₀ j * |ξ j| ≤ hM * (|ξ 0| + |ξ 1| + |ξ 2|) := by
    have h1 := coord_le_max3 h₀ j
    have a0 : 0 ≤ |ξ 0| := abs_nonneg _; have a1 : 0 ≤ |ξ 1| := abs_nonneg _
    have a2 : 0 ≤ |ξ 2| := abs_nonneg _
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have h2 : |ξ j| ≤ |ξ 0| + |ξ 1| + |ξ 2| := by rcases hj with rfl | rfl | rfl <;> linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) hhM_pos.le
  have hdenom : 0 < 1 + hM * (|ξ 0| + |ξ 1| + |ξ 2|) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hhM_pos.le (by positivity))
  have hle : s ≤ (1 + hM * (|ξ 0| + |ξ 1| + |ξ 2|))⁻¹ := hs_lt.le
  have hinv : s * (1 + hM * (|ξ 0| + |ξ 1| + |ξ 2|)) ≤ 1 := by
    rwa [← le_div_iff₀ hdenom, one_div]
  nlinarith

/-- Asymptotic `IsBigO` formulation of the Gauss dispersion expansion along uniform mesh
refinement $h_s = s h_0$ as $s \to 0^+$. -/
theorem anisoDispersionBranch_gauss_isBigO (h₀ ξ : Vec3R) (hh₀ : ∀ j, 0 < h₀ j) :
    (fun s : ℝ ↦
      anisoDispersionBranch 0 (s • h₀) ξ -
        (normSqR ξ + (1 / 12 : ℝ) * ∑ j : Fin 3, (s * h₀ j) ^ 2 * ξ j ^ 4))
      =O[nhdsWithin 0 {s : ℝ | 0 < s}] (fun s : ℝ ↦ s ^ 4) := by
  rcases exists_anisoDispersionBranch_gauss_bound with ⟨C, _, hbound⟩
  set hM := max (h₀ 0) (max (h₀ 1) (h₀ 2))
  have hhM_pos : 0 < hM := (hh₀ 0).trans_le (le_max_left _ _)
  set δ : ℝ := (1 + hM * (|ξ 0| + |ξ 1| + |ξ 2|))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  refine Asymptotics.IsBigO.of_bound (C * hM ^ 4 * euclidNormR ξ ^ 6) ?_
  rw [Filter.Eventually, mem_nhdsWithin]
  refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, fun s hs ↦ ?_⟩
  rcases hs with ⟨hs_ball, hs_pos : 0 < s⟩
  have hs_lt : s < δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_ball; exact hs_ball
  have hb := hbound (s • h₀) ξ (fun j ↦ mul_pos hs_pos (hh₀ j))
    (small_step_abs_mul_le_one hh₀ hs_pos hs_lt)
  have hmax_s : max ((s • h₀) 0) (max ((s • h₀) 1) ((s • h₀) 2)) = s * hM := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_max_of_nonneg _ _ hs_pos.le, hM]
  rw [hmax_s] at hb
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs_pos 4)]
  simpa only [Pi.smul_apply, smul_eq_mul] using hb.trans_eq (by ring)

/-- **Optimally blended fourth-order dispersion expansion ($\tau = 1/2$)**:
$\lambda_{h,\mathrm{blend}}(\xi) = |\xi|^2 - \frac{1}{240} \sum_{j=0}^2 h_j^4 \xi_j^6 +
O(h_{\max}^6 |\xi|^8)$. -/
theorem exists_anisoDispersionBranch_blended_bound :
    ∃ C > 0, ∀ (h ξ : Vec3R), (∀ j, 0 < h j) → (∀ j, |h j * ξ j| ≤ 1) →
      |anisoDispersionBranch (1 / 2) h ξ -
          (normSqR ξ - (1 / 240 : ℝ) * ∑ j : Fin 3, h j ^ 4 * ξ j ^ 6)| ≤
        C * (max (h 0) (max (h 1) (h 2))) ^ 6 * euclidNormR ξ ^ 8 := by
  refine ⟨3, by norm_num, fun h ξ hh hξ ↦ ?_⟩
  have hsum : anisoDispersionBranch (1 / 2) h ξ -
      (normSqR ξ - (1 / 240 : ℝ) * ∑ j : Fin 3, h j ^ 4 * ξ j ^ 6) =
      ∑ j : Fin 3,
        (disp1D (1 / 2) (h j * ξ j) -
          ((h j * ξ j) ^ 2 - (h j * ξ j) ^ 6 / 240)) / h j ^ 2 := by
    rw [anisoDispersionBranch, normSqR_eq_sum_sq, Finset.mul_sum]
    simp only [Fin.sum_univ_three, disp1D]
    have h0 := (hh 0).ne'; have h1 := (hh 1).ne'; have h2 := (hh 2).ne'
    field_simp [h0, h1, h2]; ring
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set hM := max (h 0) (max (h 1) (h 2))
  have hterm : ∀ j : Fin 3,
      |(disp1D (1 / 2) (h j * ξ j) -
          ((h j * ξ j) ^ 2 - (h j * ξ j) ^ 6 / 240)) / h j ^ 2| ≤
        hM ^ 6 * euclidNormR ξ ^ 8 := fun j ↦ by
    have hj_pos : 0 < h j ^ 2 := sq_pos_of_pos (hh j)
    rw [abs_div, abs_of_pos hj_pos, div_le_iff₀ hj_pos]
    have hb := disp1D_blended_bound (hξ j)
    have hpow : (h j * ξ j) ^ 8 = h j ^ 6 * ξ j ^ 8 * h j ^ 2 := by ring
    rw [hpow] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hj_pos.le)
    have hh6 : h j ^ 6 ≤ hM ^ 6 := pow_le_pow_left₀ (hh j).le (coord_le_max3 h j) 6
    have hξ8 : ξ j ^ 8 ≤ euclidNormR ξ ^ 8 := by
      have hsq := coord_sq_le_euclidNormR_sq ξ j
      have h1 : (ξ j ^ 2) ^ 4 ≤ (euclidNormR ξ ^ 2) ^ 4 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 4
      calc ξ j ^ 8 = (ξ j ^ 2) ^ 4 := by ring
        _ ≤ (euclidNormR ξ ^ 2) ^ 4 := h1
        _ = euclidNormR ξ ^ 8 := by ring
    exact mul_le_mul hh6 hξ8 (by positivity) (by positivity)
  calc ∑ j : Fin 3,
        |(disp1D (1 / 2) (h j * ξ j) -
            ((h j * ξ j) ^ 2 - (h j * ξ j) ^ 6 / 240)) / h j ^ 2|
      ≤ ∑ _j : Fin 3, hM ^ 6 * euclidNormR ξ ^ 8 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 3 * hM ^ 6 * euclidNormR ξ ^ 8 := by simp; ring

/-- Asymptotic `IsBigO` formulation of the fourth-order blended dispersion expansion along
uniform mesh refinement $h_s = s h_0$ as $s \to 0^+$. -/
theorem anisoDispersionBranch_blended_isBigO (h₀ ξ : Vec3R) (hh₀ : ∀ j, 0 < h₀ j) :
    (fun s : ℝ ↦
      anisoDispersionBranch (1 / 2) (s • h₀) ξ -
        (normSqR ξ - (1 / 240 : ℝ) * ∑ j : Fin 3, (s * h₀ j) ^ 4 * ξ j ^ 6))
      =O[nhdsWithin 0 {s : ℝ | 0 < s}] (fun s : ℝ ↦ s ^ 6) := by
  rcases exists_anisoDispersionBranch_blended_bound with ⟨C, _, hbound⟩
  set hM := max (h₀ 0) (max (h₀ 1) (h₀ 2))
  have hhM_pos : 0 < hM := (hh₀ 0).trans_le (le_max_left _ _)
  set δ : ℝ := (1 + hM * (|ξ 0| + |ξ 1| + |ξ 2|))⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  refine Asymptotics.IsBigO.of_bound (C * hM ^ 6 * euclidNormR ξ ^ 8) ?_
  rw [Filter.Eventually, mem_nhdsWithin]
  refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, fun s hs ↦ ?_⟩
  rcases hs with ⟨hs_ball, hs_pos : 0 < s⟩
  have hs_lt : s < δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_ball; exact hs_ball
  have hb := hbound (s • h₀) ξ (fun j ↦ mul_pos hs_pos (hh₀ j))
    (small_step_abs_mul_le_one hh₀ hs_pos hs_lt)
  have hmax_s : max ((s • h₀) 0) (max ((s • h₀) 1) ((s • h₀) 2)) = s * hM := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_max_of_nonneg _ _ hs_pos.le, hM]
  rw [hmax_s] at hb
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hs_pos 6)]
  simpa only [Pi.smul_apply, smul_eq_mul] using hb.trans_eq (by ring)

end DispersionAnalysis

end Papers.arxiv_2608_22903
