module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmed Abbas Jaber Al-Furaiji, Ghorbanali Haghighatdoost, and Mustafa Bazghandi,
"Lie symmetry analysis of a (2+1)-dimensional flux-limited Keller--Segel system",
arXiv:2606.25113 (2026-06-23), https://arxiv.org/abs/2606.25113.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Planar Euclidean Geometry, Polar Frames, and Differential Operators

This module establishes the planar Euclidean geometry, polar orthonormal frames, planar rotations,
coordinate-free divergence, polar coordinate differential operators, and space--time partial
derivatives used throughout the formalization of `arXiv:2606.25113` (2026-06-23).

## Main declarations

* Planar vectors, polar frames, and rotations:
  * `Papers.arxiv_2606_25113.vec2`, `Papers.arxiv_2606_25113.polarRadial`,
    `Papers.arxiv_2606_25113.polarTangent`, `Papers.arxiv_2606_25113.polarOrthonormalBasis`,
    `Papers.arxiv_2606_25113.rot2D`.
* Coordinate-free Euclidean divergence and polar formulas:
  * `Papers.arxiv_2606_25113.eucDiv`,
    `Papers.arxiv_2606_25113.eucDiv_eq_sum_orthonormalBasis`,
    `Papers.arxiv_2606_25113.eucDiv_eq_coord`,
    `Papers.arxiv_2606_25113.eucDiv_gradient_eq_laplacian`,
    `Papers.arxiv_2606_25113.eucDiv_comp_linearIsometryEquiv`,
    `Papers.arxiv_2606_25113.eucDiv_comp_add`,
    `Papers.arxiv_2606_25113.eucDiv_polarFrame`,
    `Papers.arxiv_2606_25113.gradient_polarFrame`,
    `Papers.arxiv_2606_25113.laplacian_polarFrame`.
* Space--time partial derivatives:
  * `Papers.arxiv_2606_25113.partialX`, `Papers.arxiv_2606_25113.partialY`,
    `Papers.arxiv_2606_25113.partialT`, `Papers.arxiv_2606_25113.partialXY_comm`.

## Source correspondence

* Section 4.3 (, lines 505--519) and Section 4.5 (lines 571--616): polar
  gradient, divergence, and Laplacian formulas (`gradient_polarFrame`, `eucDiv_polarFrame`,
  `laplacian_polarFrame`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25113

open InnerProductSpace
open scoped Gradient Laplacian RealInnerProductSpace Topology

/-! ### Planar vectors, polar frames, and rotations -/

/-- Planar Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

theorem vec2_def (x y : ℝ) : vec2 x y = !₂[x, y] := rfl

@[simp]
theorem vec2_zero_apply (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
theorem vec2_one_apply (x y : ℝ) : vec2 x y 1 = y := rfl

/-- Eta expansion for a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vec2_eta (p : EuclideanSpace ℝ (Fin 2)) : vec2 (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Squared Euclidean norm of `vec2 x y`. -/
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

@[simp]
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem vec2_zero : vec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean inner product of two planar vectors in `vec2` form. -/
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- First standard basis vector `(1, 0)` as `EuclideanSpace.single 0 1`. -/
theorem vec2_one_zero : vec2 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Second standard basis vector `(0, 1)` as `EuclideanSpace.single 1 1`. -/
theorem vec2_zero_one : vec2 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Decomposition of `vec2 x y` in the standard basis `{vec2 1 0, vec2 0 1}`. -/
theorem vec2_eq_smul_add (x y : ℝ) : vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  simp

/-- Unit radial vector `(cos θ, sin θ)` in the Euclidean plane. -/
noncomputable def polarRadial (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

theorem polarRadial_def (θ : ℝ) : polarRadial θ = !₂[Real.cos θ, Real.sin θ] := rfl

/-- Expression of `polarRadial θ` via `vec2`. -/
theorem polarRadial_eq_vec2 (θ : ℝ) : polarRadial θ = vec2 (Real.cos θ) (Real.sin θ) := rfl

@[simp]
theorem polarRadial_zero_apply (θ : ℝ) : polarRadial θ 0 = Real.cos θ := rfl

@[simp]
theorem polarRadial_one_apply (θ : ℝ) : polarRadial θ 1 = Real.sin θ := rfl

/-- Unit tangential vector `(-sin θ, cos θ)` in the Euclidean plane. -/
noncomputable def polarTangent (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin θ, Real.cos θ]

theorem polarTangent_def (θ : ℝ) : polarTangent θ = !₂[-Real.sin θ, Real.cos θ] := rfl

/-- Expression of `polarTangent θ` via `vec2`. -/
theorem polarTangent_eq_vec2 (θ : ℝ) : polarTangent θ = vec2 (-Real.sin θ) (Real.cos θ) := rfl

@[simp]
theorem polarTangent_zero_apply (θ : ℝ) : polarTangent θ 0 = -Real.sin θ := rfl

@[simp]
theorem polarTangent_one_apply (θ : ℝ) : polarTangent θ 1 = Real.cos θ := rfl

/-- The radial unit vector has norm `1`. -/
@[simp]
theorem norm_polarRadial (θ : ℝ) : ‖polarRadial θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, polarRadial_eq_vec2, norm_sq_vec2,
    Real.cos_sq_add_sin_sq]

/-- The tangential unit vector has norm `1`. -/
@[simp]
theorem norm_polarTangent (θ : ℝ) : ‖polarTangent θ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, polarTangent_eq_vec2, norm_sq_vec2,
    neg_sq, Real.sin_sq_add_cos_sq]

/-- The radial and tangential unit vectors are orthogonal. -/
@[simp]
theorem inner_polarRadial_polarTangent (θ : ℝ) : ⟪polarRadial θ, polarTangent θ⟫_ℝ = 0 := by
  rw [polarRadial_eq_vec2, polarTangent_eq_vec2, inner_vec2]
  ring

@[simp]
theorem inner_polarTangent_polarRadial (θ : ℝ) : ⟪polarTangent θ, polarRadial θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_polarRadial_polarTangent]

/-- Derivative of `polarRadial` with respect to angle `θ`. -/
theorem hasDerivAt_polarRadial (θ : ℝ) : HasDerivAt polarRadial (polarTangent θ) θ := by
  have hfun : polarRadial = fun φ ↦ Real.cos φ • vec2 1 0 + Real.sin φ • vec2 0 1 := by
    ext φ i
    fin_cases i <;> simp [polarRadial]
  rw [hfun, show polarTangent θ = (-Real.sin θ) • vec2 1 0 + Real.cos θ • vec2 0 1 by
    ext i; fin_cases i <;> simp [polarTangent]]
  exact ((Real.hasDerivAt_cos θ).smul_const (vec2 1 0)).add
    ((Real.hasDerivAt_sin θ).smul_const (vec2 0 1))

/-- Derivative of `polarTangent` with respect to angle `θ`. -/
theorem hasDerivAt_polarTangent (θ : ℝ) : HasDerivAt polarTangent (-polarRadial θ) θ := by
  have hfun : polarTangent = fun φ ↦ (-Real.sin φ) • vec2 1 0 + Real.cos φ • vec2 0 1 := by
    ext φ i
    fin_cases i <;> simp [polarTangent]
  rw [hfun, show -polarRadial θ = (-Real.cos θ) • vec2 1 0 + (-Real.sin θ) • vec2 0 1 by
    ext i; fin_cases i <;> simp [polarRadial]]
  exact ((Real.hasDerivAt_sin θ).neg.smul_const (vec2 1 0)).add
    ((Real.hasDerivAt_cos θ).smul_const (vec2 0 1))

/-- Smoothness of `polarRadial`. -/
theorem contDiff_polarRadial : ContDiff ℝ ⊤ polarRadial := by
  rw [show polarRadial = fun φ ↦ Real.cos φ • vec2 1 0 + Real.sin φ • vec2 0 1 by
    ext φ i; fin_cases i <;> simp [polarRadial]]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- Planar counterclockwise rotation by angle `θ` as a linear isometry equivalence. -/
noncomputable def rot2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := vec2 (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)
  invFun p := vec2 (Real.cos θ * p 0 + Real.sin θ * p 1) (-Real.sin θ * p 0 + Real.cos θ * p 1)
  left_inv p := by
    ext i
    have hcs := Real.cos_sq_add_sin_sq θ
    fin_cases i
    · change Real.cos θ * (Real.cos θ * p 0 - Real.sin θ * p 1) +
          Real.sin θ * (Real.sin θ * p 0 + Real.cos θ * p 1) = p 0
      calc
        Real.cos θ * (Real.cos θ * p 0 - Real.sin θ * p 1) +
            Real.sin θ * (Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · change -Real.sin θ * (Real.cos θ * p 0 - Real.sin θ * p 1) +
          Real.cos θ * (Real.sin θ * p 0 + Real.cos θ * p 1) = p 1
      calc
        -Real.sin θ * (Real.cos θ * p 0 - Real.sin θ * p 1) +
            Real.cos θ * (Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  right_inv p := by
    ext i
    have hcs := Real.cos_sq_add_sin_sq θ
    fin_cases i
    · change Real.cos θ * (Real.cos θ * p 0 + Real.sin θ * p 1) -
          Real.sin θ * (-Real.sin θ * p 0 + Real.cos θ * p 1) = p 0
      calc
        Real.cos θ * (Real.cos θ * p 0 + Real.sin θ * p 1) -
            Real.sin θ * (-Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 0 := by ring
        _ = p 0 := by rw [hcs, one_mul]
    · change Real.sin θ * (Real.cos θ * p 0 + Real.sin θ * p 1) +
          Real.cos θ * (-Real.sin θ * p 0 + Real.cos θ * p 1) = p 1
      calc
        Real.sin θ * (Real.cos θ * p 0 + Real.sin θ * p 1) +
            Real.cos θ * (-Real.sin θ * p 0 + Real.cos θ * p 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * p 1 := by ring
        _ = p 1 := by rw [hcs, one_mul]
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖vec2 (Real.cos θ * p 0 - Real.sin θ * p 1)
        (Real.sin θ * p 0 + Real.cos θ * p 1)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_vec2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * p 0 - Real.sin θ * p 1) ^ 2 + (Real.sin θ * p 0 + Real.cos θ * p 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
      _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hcs, one_mul]

@[simp]
theorem rot2D_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ p =
      vec2 (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1) :=
  rfl

@[simp]
theorem rot2D_zero : rot2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext p i
  fin_cases i <;> simp

/-- Addition law for planar rotations. -/
theorem rot2D_add (θ φ : ℝ) : rot2D (θ + φ) = (rot2D φ).trans (rot2D θ) := by
  ext p i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Composition of two planar rotations adds their angles. -/
theorem rot2D_rot2D (θ φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rot2D θ (rot2D φ p) = rot2D (θ + φ) p := by
  rw [rot2D_add]
  rfl

@[simp]
theorem rot2D_symm (θ : ℝ) : (rot2D θ).symm = rot2D (-θ) := by
  ext p i
  fin_cases i
  · change vec2 (Real.cos θ * p 0 + Real.sin θ * p 1)
      (-Real.sin θ * p 0 + Real.cos θ * p 1) 0 = _
    simp [Real.cos_neg, Real.sin_neg]
  · change vec2 (Real.cos θ * p 0 + Real.sin θ * p 1)
      (-Real.sin θ * p 0 + Real.cos θ * p 1) 1 = _
    simp [Real.cos_neg, Real.sin_neg]

/-- Action of `rot2D θ` on `polarRadial φ`. -/
theorem rot2D_polarRadial (θ φ : ℝ) : rot2D θ (polarRadial φ) = polarRadial (θ + φ) := by
  ext i
  fin_cases i <;> simp [polarRadial, Real.cos_add, Real.sin_add]

/-- Action of `rot2D θ` on `polarTangent φ`. -/
theorem rot2D_polarTangent (θ φ : ℝ) : rot2D θ (polarTangent φ) = polarTangent (θ + φ) := by
  ext i
  fin_cases i
  · simp [polarTangent, Real.cos_add, Real.sin_add]
    ring
  · simp [polarTangent, Real.cos_add, Real.sin_add]
    ring

/-- The orthonormal polar frame `{polarRadial θ, polarTangent θ}` as an `OrthonormalBasis` of
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarOrthonormalBasis (θ : ℝ) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).map (rot2D θ)

@[simp]
theorem polarOrthonormalBasis_zero (θ : ℝ) : polarOrthonormalBasis θ 0 = polarRadial θ := by
  simp [polarOrthonormalBasis, ← vec2_one_zero, polarRadial_eq_vec2]

@[simp]
theorem polarOrthonormalBasis_one (θ : ℝ) : polarOrthonormalBasis θ 1 = polarTangent θ := by
  simp [polarOrthonormalBasis, ← vec2_zero_one, polarTangent_eq_vec2]

/-- Coordinate representation of a vector in `polarOrthonormalBasis θ` is `rot2D (-θ)`. -/
@[simp]
theorem polarOrthonormalBasis_repr (θ : ℝ) :
    (polarOrthonormalBasis θ).repr = rot2D (-θ) := by
  ext p i
  simp [polarOrthonormalBasis, OrthonormalBasis.map]

/-! ### Coordinate-free Euclidean divergence and polar formulas -/

/-- Coordinate-free divergence of a planar vector field `F` at `p`, defined as the trace of its
Fréchet derivative. -/
noncomputable def eucDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F p).toLinearMap

theorem eucDiv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv F p = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F p).toLinearMap :=
  rfl

/-- Expansion of `eucDiv` along any orthonormal basis of `EuclideanSpace ℝ (Fin 2)`. -/
theorem eucDiv_eq_sum_orthonormalBasis
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2))
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    eucDiv F p = ∑ i, ⟪fderiv ℝ F p (b i), b i⟫_ℝ := by
  rw [eucDiv_def, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact real_inner_comm _ _

/-- Standard Cartesian coordinate formula for `eucDiv` at a point of differentiability. -/
theorem eucDiv_eq_coord {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F p) :
    eucDiv F p =
      fderiv ℝ (fun q ↦ F q 0) p (vec2 1 0) + fderiv ℝ (fun q ↦ F q 1) p (vec2 0 1) := by
  rw [eucDiv_eq_sum_orthonormalBasis F p (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
  have hcomp : ∀ i : Fin 2,
      fderiv ℝ (fun q ↦ F q i) p = (EuclideanSpace.proj i).comp (fderiv ℝ F p) := fun i ↦ by
    change fderiv ℝ ((EuclideanSpace.proj i) ∘ F) p = _
    exact ((EuclideanSpace.proj i).hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  simp [hcomp 0, hcomp 1, vec2_one_zero, vec2_zero_one, EuclideanSpace.inner_single_right]

/-- The divergence of the gradient equals the Laplacian everywhere. -/
theorem eucDiv_gradient_eq_laplacian (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv (∇ f) p = Δ f p := by
  have h := TauCeti.laplacian_eq_trace_iteratedGradientChain_one f p
  simp only [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero] at h
  exact h.symm

/-- Conjugation invariance of `eucDiv` under any linear isometry equivalence of the plane. -/
theorem eucDiv_comp_linearIsometryEquiv
    (l : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv (fun q ↦ l.symm (F (l q))) p = eucDiv F (l p) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [eucDiv_eq_sum_orthonormalBasis _ p b, eucDiv_eq_sum_orthonormalBasis F (l p) (b.map l)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun q ↦ l.symm (F (l q))) = l.symm.toContinuousLinearEquiv ∘ F ∘
      l.toContinuousLinearEquiv := rfl
  have hf : fderiv ℝ (fun q ↦ l.symm (F (l q))) p =
      (l.symm.toContinuousLinearMap.comp (fderiv ℝ F (l p))).comp l.toContinuousLinearMap := by
    rw [hfun, l.symm.toContinuousLinearEquiv.comp_fderiv,
      l.toContinuousLinearEquiv.comp_right_fderiv]
    rfl
  rw [hf]
  simp [b, LinearIsometryEquiv.inner_map_eq_flip]

/-- Translation invariance of `eucDiv`. -/
theorem eucDiv_comp_add (a : EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv (fun q ↦ F (q + a)) p = eucDiv F (p + a) := by
  rw [eucDiv_def, eucDiv_def, fderiv_comp_add_right]

/-- Linearity of `eucDiv` under addition at a point of differentiability. -/
theorem eucDiv_add {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    eucDiv (fun q ↦ F q + G q) p = eucDiv F p + eucDiv G p := by
  rw [eucDiv_def, eucDiv_def, eucDiv_def, fderiv_fun_add hF hG,
    ContinuousLinearMap.toLinearMap_add, map_add]

/-- Linearity of `eucDiv` under subtraction at a point of differentiability. -/
theorem eucDiv_sub {F G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    eucDiv (fun q ↦ F q - G q) p = eucDiv F p - eucDiv G p := by
  rw [eucDiv_def, eucDiv_def, eucDiv_def, fderiv_fun_sub hF hG,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Scalar homogeneity of `eucDiv`. -/
theorem eucDiv_const_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv (fun q ↦ c • F q) p = c * eucDiv F p := by
  rw [eucDiv_def, eucDiv_def]
  change LinearMap.trace ℝ _ (fderiv ℝ (c • F) p).toLinearMap = _
  rw [fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul,
    smul_eq_mul]

/-- Divergence of a constant vector field vanishes. -/
@[simp]
theorem eucDiv_const (v p : EuclideanSpace ℝ (Fin 2)) :
    eucDiv (fun _ ↦ v) p = 0 := by
  rw [eucDiv_def]
  change LinearMap.trace ℝ _ (fderiv ℝ (Function.const _ v) p).toLinearMap = 0
  rw [fderiv_const]
  simp

/-- Unconditional representation of `∇ f p` in Cartesian coordinates. -/
theorem gradient_eq_vec2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ f p = vec2 (fderiv ℝ f p (vec2 1 0)) (fderiv ℝ f p (vec2 0 1)) := by
  ext i
  fin_cases i <;> dsimp
  · rw [← inner_gradient_left, real_inner_comm, vec2_one_zero, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  · rw [← inner_gradient_left, real_inner_comm, vec2_zero_one, EuclideanSpace.inner_single_left,
      map_one, one_mul]

/-- Divergence in polar coordinates at `r • polarRadial θ` for `r ≠ 0` and differentiable `F`. -/
theorem eucDiv_polarFrame {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ r : ℝ} (hr : r ≠ 0) (hF : DifferentiableAt ℝ F (r • polarRadial θ)) :
    eucDiv F (r • polarRadial θ) =
      deriv (fun ρ ↦ ⟪F (ρ • polarRadial θ), polarRadial θ⟫_ℝ) r +
        r⁻¹ * ⟪F (r • polarRadial θ), polarRadial θ⟫_ℝ +
        r⁻¹ * deriv (fun φ ↦ ⟪F (r • polarRadial φ), polarTangent φ⟫_ℝ) θ := by
  have hr_line : HasDerivAt (fun ρ ↦ ρ • polarRadial θ) (polarRadial θ) r := by
    simpa using (hasDerivAt_id r).smul_const (polarRadial θ)
  have hFr : HasDerivAt (fun ρ ↦ F (ρ • polarRadial θ))
      (fderiv ℝ F (r • polarRadial θ) (polarRadial θ)) r :=
    hF.hasFDerivAt.comp_hasDerivAt r hr_line
  have h1 : deriv (fun ρ ↦ ⟪F (ρ • polarRadial θ), polarRadial θ⟫_ℝ) r =
      ⟪fderiv ℝ F (r • polarRadial θ) (polarRadial θ), polarRadial θ⟫_ℝ := by
    have hinner := hFr.inner ℝ (hasDerivAt_const r (polarRadial θ))
    simpa using hinner.deriv
  have hφ_curve : HasDerivAt (fun φ ↦ r • polarRadial φ) (r • polarTangent θ) θ :=
    (hasDerivAt_polarRadial θ).const_smul r
  have hFφ : HasDerivAt (fun φ ↦ F (r • polarRadial φ))
      (fderiv ℝ F (r • polarRadial θ) (r • polarTangent θ)) θ :=
    hF.hasFDerivAt.comp_hasDerivAt θ hφ_curve
  have h2 : deriv (fun φ ↦ ⟪F (r • polarRadial φ), polarTangent φ⟫_ℝ) θ =
      -⟪F (r • polarRadial θ), polarRadial θ⟫_ℝ +
        r * ⟪fderiv ℝ F (r • polarRadial θ) (polarTangent θ), polarTangent θ⟫_ℝ := by
    have hinner := hFφ.inner ℝ (hasDerivAt_polarTangent θ)
    rw [hinner.deriv, map_smul, inner_smul_left, inner_neg_right, conj_trivial]
  rw [h1, h2, eucDiv_eq_sum_orthonormalBasis F (r • polarRadial θ) (polarOrthonormalBasis θ),
    Fin.sum_univ_two, polarOrthonormalBasis_zero, polarOrthonormalBasis_one]
  field_simp
  ring

/-- Gradient in polar coordinates at `r • polarRadial θ` for `r ≠ 0` and differentiable `f`. -/
theorem gradient_polarFrame {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f (r • polarRadial θ)) :
    ∇ f (r • polarRadial θ) =
      deriv (fun ρ ↦ f (ρ • polarRadial θ)) r • polarRadial θ +
        (r⁻¹ * deriv (fun φ ↦ f (r • polarRadial φ)) θ) • polarTangent θ := by
  let b := polarOrthonormalBasis θ
  have hrep := (b.sum_repr' (∇ f (r • polarRadial θ))).symm
  rw [Fin.sum_univ_two] at hrep
  have hb0 : ⟪b 0, ∇ f (r • polarRadial θ)⟫_ℝ = deriv (fun ρ ↦ f (ρ • polarRadial θ)) r := by
    rw [polarOrthonormalBasis_zero, real_inner_comm, inner_gradient_left]
    have hr_line : HasDerivAt (fun ρ ↦ ρ • polarRadial θ) (polarRadial θ) r := by
      simpa using (hasDerivAt_id r).smul_const (polarRadial θ)
    exact (hf.hasFDerivAt.comp_hasDerivAt r hr_line).deriv.symm
  have hb1 : ⟪b 1, ∇ f (r • polarRadial θ)⟫_ℝ =
      r⁻¹ * deriv (fun φ ↦ f (r • polarRadial φ)) θ := by
    rw [polarOrthonormalBasis_one, real_inner_comm, inner_gradient_left]
    have hφ_curve : HasDerivAt (fun φ ↦ r • polarRadial φ) (r • polarTangent θ) θ :=
      (hasDerivAt_polarRadial θ).const_smul r
    have hd : deriv (fun φ ↦ f (r • polarRadial φ)) θ =
        r * fderiv ℝ f (r • polarRadial θ) (polarTangent θ) := by
      change deriv (f ∘ fun φ ↦ r • polarRadial φ) θ = _
      rw [(hf.hasFDerivAt.comp_hasDerivAt θ hφ_curve).deriv, map_smul, smul_eq_mul]
    rw [hd]
    field_simp
  rw [hb0, hb1, polarOrthonormalBasis_zero, polarOrthonormalBasis_one] at hrep
  exact hrep

/-- Laplacian in polar coordinates at `r • polarRadial θ` for `r ≠ 0` and `C²` function `f`. -/
theorem laplacian_polarFrame {f : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f (r • polarRadial θ)) :
    Δ f (r • polarRadial θ) =
      deriv (fun ρ ↦ deriv (fun ρ' ↦ f (ρ' • polarRadial θ)) ρ) r +
        r⁻¹ * deriv (fun ρ ↦ f (ρ • polarRadial θ)) r +
        (r ^ 2)⁻¹ * deriv (fun φ ↦ deriv (fun φ' ↦ f (r • polarRadial φ')) φ) θ := by
  have hgrad_diff : DifferentiableAt ℝ (∇ f) (r • polarRadial θ) :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hf_nhds : ∀ᶠ q in 𝓝 (r • polarRadial θ), DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  rw [← eucDiv_gradient_eq_laplacian, eucDiv_polarFrame hr hgrad_diff]
  have hrad_cont : ContinuousAt (fun ρ ↦ ρ • polarRadial θ) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hrad_ev :
      (fun ρ ↦ ⟪∇ f (ρ • polarRadial θ), polarRadial θ⟫_ℝ) =ᶠ[𝓝 r]
        fun ρ ↦ deriv (fun ρ' ↦ f (ρ' • polarRadial θ)) ρ := by
    filter_upwards [hrad_cont.eventually hf_nhds] with ρ hρ
    rw [inner_gradient_left]
    have hline : HasDerivAt (fun ρ' ↦ ρ' • polarRadial θ) (polarRadial θ) ρ := by
      simpa using (hasDerivAt_id ρ).smul_const (polarRadial θ)
    exact (hρ.hasFDerivAt.comp_hasDerivAt ρ hline).deriv.symm
  have htang_cont : ContinuousAt (fun φ ↦ r • polarRadial φ) θ :=
    (continuousAt_const (y := r)).smul (hasDerivAt_polarRadial θ).continuousAt
  have htang_ev :
      (fun φ ↦ ⟪∇ f (r • polarRadial φ), polarTangent φ⟫_ℝ) =ᶠ[𝓝 θ]
        fun φ ↦ r⁻¹ * deriv (fun φ' ↦ f (r • polarRadial φ')) φ := by
    filter_upwards [htang_cont.eventually hf_nhds] with φ hφ
    rw [inner_gradient_left]
    have hcurve : HasDerivAt (fun φ' ↦ r • polarRadial φ') (r • polarTangent φ) φ :=
      (hasDerivAt_polarRadial φ).const_smul r
    have hd : deriv (fun φ' ↦ f (r • polarRadial φ')) φ =
        r * fderiv ℝ f (r • polarRadial φ) (polarTangent φ) := by
      change deriv (f ∘ fun φ' ↦ r • polarRadial φ') φ = _
      rw [(hφ.hasFDerivAt.comp_hasDerivAt φ hcurve).deriv, map_smul, smul_eq_mul]
    rw [hd]
    field_simp
  have hφ_cd : ContDiffAt ℝ 2 (fun φ ↦ f (r • polarRadial φ)) θ := by
    have hsmul : ContDiff ℝ 2 (fun φ ↦ r • polarRadial φ) :=
      (contDiff_polarRadial.const_smul r).of_le le_top
    exact hf.comp θ hsmul.contDiffAt
  have hφ_deriv_diff :
      DifferentiableAt ℝ (fun φ ↦ deriv (fun φ' ↦ f (r • polarRadial φ')) φ) θ := by
    have heq : (fun φ ↦ fderiv ℝ (fun φ' ↦ f (r • polarRadial φ')) φ (1 : ℝ)) =
        fun φ ↦ deriv (fun φ' ↦ f (r • polarRadial φ')) φ :=
      funext fun φ ↦ by simp [fderiv_eq_smul_deriv]
    rw [← heq]
    exact (hφ_cd.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hrad_at : ⟪∇ f (r • polarRadial θ), polarRadial θ⟫_ℝ =
      deriv (fun ρ' ↦ f (ρ' • polarRadial θ)) r := hrad_ev.self_of_nhds
  rw [hrad_ev.deriv_eq, hrad_at, htang_ev.deriv_eq, deriv_const_mul _ hφ_deriv_diff]
  ring_nf

/-! ### Space--time coordinate partial derivatives -/

/-- Spatial `x`-partial derivative of a space--time function. -/
noncomputable def partialX (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pt : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  deriv (fun ξ ↦ f (vec2 ξ (pt.1 1), pt.2)) (pt.1 0)

/-- Spatial `y`-partial derivative of a space--time function. -/
noncomputable def partialY (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pt : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  deriv (fun η ↦ f (vec2 (pt.1 0) η, pt.2)) (pt.1 1)

/-- Temporal `t`-partial derivative of a space--time function. -/
noncomputable def partialT (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (pt : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  deriv (fun s ↦ f (pt.1, s)) pt.2

@[simp]
theorem partialX_vec2 (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x y t : ℝ) :
    partialX f (vec2 x y, t) = deriv (fun ξ ↦ f (vec2 ξ y, t)) x := rfl

@[simp]
theorem partialY_vec2 (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x y t : ℝ) :
    partialY f (vec2 x y, t) = deriv (fun η ↦ f (vec2 x η, t)) y := rfl

theorem partialT_vec2 (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (x y t : ℝ) :
    partialT f (vec2 x y, t) = deriv (fun s ↦ f (vec2 x y, s)) t := rfl

@[simp]
theorem partialT_apply (f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    partialT f (p, t) = deriv (fun s ↦ f (p, s)) t := rfl

/-- Spatial slice smoothness at a point of an open space--time domain. -/
theorem slice_contDiffAt_space {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    ContDiffAt ℝ 2 (fun q ↦ f (q, t)) p :=
  (hf.contDiffAt (hΩ.mem_nhds hpt)).comp p (contDiff_id.prodMk contDiff_const).contDiffAt

/-- Derivative of the horizontal coordinate line `ξ ↦ vec2 ξ y`. -/
theorem hasDerivAt_vec2_fst (x₀ y : ℝ) :
    HasDerivAt (fun ξ ↦ vec2 ξ y) (vec2 1 0) x₀ := by
  have hfun : (fun ξ ↦ vec2 ξ y) = fun ξ ↦ ξ • vec2 1 0 + y • vec2 0 1 := by
    ext ξ i; fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id x₀).smul_const (vec2 1 0)).add_const (y • vec2 0 1)

/-- Derivative of the vertical coordinate line `η ↦ vec2 x η`. -/
theorem hasDerivAt_vec2_snd (x y₀ : ℝ) :
    HasDerivAt (fun η ↦ vec2 x η) (vec2 0 1) y₀ := by
  have hfun : (fun η ↦ vec2 x η) = fun η ↦ x • vec2 1 0 + η • vec2 0 1 := by
    ext η i; fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id y₀).smul_const (vec2 0 1)).const_add (x • vec2 1 0)

/-- Local equality of `partialX` with the directional Fréchet derivative in `vec2 1 0`. -/
theorem partialX_eq_fderiv_nhds {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    (fun q ↦ partialX f (q, t)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0) := by
  have hcd := slice_contDiffAt_space hΩ hf hpt
  filter_upwards [(hcd.eventually (by simp)).mono fun q hq ↦
    hq.differentiableAt (by norm_num)] with q hq
  have hq' : DifferentiableAt ℝ (fun r ↦ f (r, t)) (vec2 (q 0) (q 1)) := by rwa [vec2_eta]
  dsimp only [partialX]
  change deriv ((fun r ↦ f (r, t)) ∘ fun ξ ↦ vec2 ξ (q 1)) (q 0) = _
  rw [(hq'.hasFDerivAt.comp_hasDerivAt (q 0) (hasDerivAt_vec2_fst (q 0) (q 1))).deriv, vec2_eta]

/-- Local equality of `partialY` with the directional Fréchet derivative in `vec2 0 1`. -/
theorem partialY_eq_fderiv_nhds {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    (fun q ↦ partialY f (q, t)) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1) := by
  have hcd := slice_contDiffAt_space hΩ hf hpt
  filter_upwards [(hcd.eventually (by simp)).mono fun q hq ↦
    hq.differentiableAt (by norm_num)] with q hq
  have hq' : DifferentiableAt ℝ (fun r ↦ f (r, t)) (vec2 (q 0) (q 1)) := by rwa [vec2_eta]
  dsimp only [partialY]
  change deriv ((fun r ↦ f (r, t)) ∘ fun η ↦ vec2 (q 0) η) (q 1) = _
  rw [(hq'.hasFDerivAt.comp_hasDerivAt (q 1) (hasDerivAt_vec2_snd (q 0) (q 1))).deriv, vec2_eta]

/-- Second spatial partial derivatives expressed via iterated Fréchet derivatives. -/
theorem fderiv_partial_coord {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    partialX (partialX f) (p, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0)) p (vec2 1 0) ∧
    partialY (partialY f) (p, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1)) p (vec2 0 1) ∧
    partialX (partialY f) (p, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1)) p (vec2 1 0) ∧
    partialY (partialX f) (p, t) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0)) p (vec2 0 1) := by
  have hcd := slice_contDiffAt_space hΩ hf hpt
  have hx_ev := partialX_eq_fderiv_nhds hΩ hf hpt
  have hy_ev := partialY_eq_fderiv_nhds hΩ hf hpt
  have hx_diff : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0)) p :=
    (hcd.hasFDerivAt_fderiv_apply le_rfl (vec2 1 0)).differentiableAt
  have hy_diff : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1)) p :=
    (hcd.hasFDerivAt_fderiv_apply le_rfl (vec2 0 1)).differentiableAt
  have hx_cont : Filter.Tendsto (fun ξ ↦ vec2 ξ (p 1)) (𝓝 (p 0)) (𝓝 p) := by
    simpa [vec2_eta] using (hasDerivAt_vec2_fst (p 0) (p 1)).continuousAt.tendsto
  have hy_cont : Filter.Tendsto (fun η ↦ vec2 (p 0) η) (𝓝 (p 1)) (𝓝 p) := by
    simpa [vec2_eta] using (hasDerivAt_vec2_snd (p 0) (p 1)).continuousAt.tendsto
  have hx_diff' : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0))
      (vec2 (p 0) (p 1)) := by rwa [vec2_eta]
  have hy_diff' : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1))
      (vec2 (p 0) (p 1)) := by rwa [vec2_eta]
  have hx_line_ev :
      (fun ξ ↦ partialX f (vec2 ξ (p 1), t)) =ᶠ[𝓝 (p 0)]
        fun ξ ↦ fderiv ℝ (fun r ↦ f (r, t)) (vec2 ξ (p 1)) (vec2 1 0) :=
    hx_cont.eventually hx_ev
  have hyx_line_ev :
      (fun η ↦ partialX f (vec2 (p 0) η, t)) =ᶠ[𝓝 (p 1)]
        fun η ↦ fderiv ℝ (fun r ↦ f (r, t)) (vec2 (p 0) η) (vec2 1 0) :=
    hy_cont.eventually hx_ev
  have hxy_line_ev :
      (fun ξ ↦ partialY f (vec2 ξ (p 1), t)) =ᶠ[𝓝 (p 0)]
        fun ξ ↦ fderiv ℝ (fun r ↦ f (r, t)) (vec2 ξ (p 1)) (vec2 0 1) :=
    hx_cont.eventually hy_ev
  have hy_line_ev :
      (fun η ↦ partialY f (vec2 (p 0) η, t)) =ᶠ[𝓝 (p 1)]
        fun η ↦ fderiv ℝ (fun r ↦ f (r, t)) (vec2 (p 0) η) (vec2 0 1) :=
    hy_cont.eventually hy_ev
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun ξ ↦ partialX f (vec2 ξ (p 1), t)) (p 0) = _
    rw [Filter.EventuallyEq.deriv_eq hx_line_ev]
    change deriv ((fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0)) ∘
      fun ξ ↦ vec2 ξ (p 1)) (p 0) = _
    rw [(hx_diff'.hasFDerivAt.comp_hasDerivAt (p 0) (hasDerivAt_vec2_fst (p 0) (p 1))).deriv,
      vec2_eta]
  · change deriv (fun η ↦ partialY f (vec2 (p 0) η, t)) (p 1) = _
    rw [Filter.EventuallyEq.deriv_eq hy_line_ev]
    change deriv ((fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1)) ∘
      fun η ↦ vec2 (p 0) η) (p 1) = _
    rw [(hy_diff'.hasFDerivAt.comp_hasDerivAt (p 1) (hasDerivAt_vec2_snd (p 0) (p 1))).deriv,
      vec2_eta]
  · change deriv (fun ξ ↦ partialY f (vec2 ξ (p 1), t)) (p 0) = _
    rw [Filter.EventuallyEq.deriv_eq hxy_line_ev]
    change deriv ((fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 0 1)) ∘
      fun ξ ↦ vec2 ξ (p 1)) (p 0) = _
    rw [(hy_diff'.hasFDerivAt.comp_hasDerivAt (p 0) (hasDerivAt_vec2_fst (p 0) (p 1))).deriv,
      vec2_eta]
  · change deriv (fun η ↦ partialX f (vec2 (p 0) η, t)) (p 1) = _
    rw [Filter.EventuallyEq.deriv_eq hyx_line_ev]
    change deriv ((fun q ↦ fderiv ℝ (fun r ↦ f (r, t)) q (vec2 1 0)) ∘
      fun η ↦ vec2 (p 0) η) (p 1) = _
    rw [(hx_diff'.hasFDerivAt.comp_hasDerivAt (p 1) (hasDerivAt_vec2_snd (p 0) (p 1))).deriv,
      vec2_eta]

/-- Symmetry of mixed spatial second partial derivatives `∂_y ∂_x f = ∂_x ∂_y f` for `C²` `f`. -/
theorem partialXY_comm {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hpt : (p, t) ∈ Ω) :
    partialY (partialX f) (p, t) = partialX (partialY f) (p, t) := by
  have hvs := slice_contDiffAt_space hΩ hf hpt
  have hvx := fderiv_partial_coord hΩ hf hpt
  rw [hvx.2.2.1, hvx.2.2.2]
  exact TauCeti.fderiv_fderiv_apply_comm hvs (by simp) (vec2 1 0) (vec2 0 1)

end Papers.arxiv_2606_25113
