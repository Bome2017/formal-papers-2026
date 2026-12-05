module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Equivalent Quadratic Lagrangian Systems

This module defines the quadratic Lagrangians, energies, and Euler--Lagrange equations from
Section 2 of Mattia Scomparin, *Spectral separation of variables from equivalent Lagrangian
systems* (`arXiv:2605.15679v1`).

## Main declarations

* `partialDeriv`: coordinate partial derivative `∂_{q_i} U(q)` on `EuclideanSpace ℝ (Fin n)`.
* `mulVecCLM`: continuous linear action `q ↦ M *ᵥ q` of an `n × n` real matrix on Euclidean space.
* `canonicalLagrangian`, `quadraticLagrangian`: the two quadratic Lagrangians `L` and `L̃`.
* `canonicalEnergy`, `quadraticEnergy`: the associated conserved energy functions `E` and `Ẽ`.
* `IsGeneralEL`, `IsCanonicalEL`, `IsQuadraticEL`: trajectory-level Euler--Lagrange equations.
* `SameEulerLagrangeEqs`: dynamical equivalence of the two Euler--Lagrange systems.
* `isGeneralEL_canonicalLagrangian_iff`, `isGeneralEL_quadraticLagrangian_iff`: bridges connecting
  the general variational Euler--Lagrange equation to the explicit second-order ODE systems.

## Source correspondence

* Section 2 (`sec:mmm`), Equations `eq:euler-lagrange`, `eq:energy`, `eq:LtL`, `eq:LtLequations`,
  and `eq:LtLenergy`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

/-! ### Coordinate partial derivatives and Hessian bridge -/

section PartialDeriv

variable {n : ℕ}

/-- The `i`-th coordinate partial derivative `∂_{q_i} U(q)` of a scalar function
`U : EuclideanSpace ℝ (Fin n) → ℝ`, defined as the `i`-th component of its Euclidean gradient. -/
noncomputable def partialDeriv (U : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (gradient U q).ofLp i

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (U : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    partialDeriv U i q = (gradient U q).ofLp i := by
  rfl

@[simp]
theorem partialDeriv_apply (U : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    partialDeriv U i q = (gradient U q).ofLp i := by
  rfl

/-- The `i`-th partial derivative equals the Fréchet derivative evaluated on the `i`-th standard
basis vector `e_i`. -/
theorem partialDeriv_eq_fderiv (U : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin n)) :
    partialDeriv U i q = fderiv ℝ U q (EuclideanSpace.single i (1 : ℝ)) := by
  rw [partialDeriv_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-- The `(j, k)` entry of `Optimization.hessianMatrix U q` equals the `j`-th directional derivative
of the `k`-th partial derivative `partialDeriv U k` whenever `fderiv ℝ U` is differentiable at
`q`. -/
theorem hessianMatrix_eq_fderiv_partialDeriv {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hdiff : DifferentiableAt ℝ (fderiv ℝ U) q) (j k : Fin n) :
    Optimization.hessianMatrix U q j k =
      fderiv ℝ (partialDeriv U k) q (EuclideanSpace.single j (1 : ℝ)) := by
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k]
  let evalK : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj k
  have hcomp : partialDeriv U k = evalK ∘ gradient U := by
    funext y
    rfl
  have hgradDiff : DifferentiableAt ℝ (gradient U) q := by
    have hEq : gradient U =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘
          fderiv ℝ U := by
      funext y
      rfl
    rw [hEq]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      |>.differentiableAt).comp q hdiff
  rw [hcomp, (evalK.hasFDerivAt.comp q hgradDiff.hasFDerivAt).fderiv]
  rfl

/-- If `U` is `C^2`, then each coordinate partial derivative `partialDeriv U k` is `C^1`. -/
theorem contDiff_partialDeriv_of_contDiff_two {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) (k : Fin n) :
    ContDiff ℝ 1 (partialDeriv U k) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hEq : partialDeriv U k =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) ∘ fderiv ℝ U := by
    funext q
    exact partialDeriv_eq_fderiv U k q
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp h1

/-- If `U` is `C^2`, then `gradient U` is `C^1`. -/
theorem contDiff_gradient_of_contDiff_two {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (gradient U) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hEq : gradient U =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘
        fderiv ℝ U := by
    funext q
    rfl
  rw [hEq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    |>.contDiff).comp h1

end PartialDeriv

/-! ### Continuous linear action of a matrix on `EuclideanSpace` -/

section MatrixAction

variable {n : ℕ}

/-- The continuous linear map on `EuclideanSpace ℝ (Fin n)` given by matrix-vector
multiplication `q ↦ M *ᵥ q`. -/
noncomputable def mulVecCLM (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional unfolding of `mulVecCLM`. -/
theorem mulVecCLM_def (M : Matrix (Fin n) (Fin n) ℝ) :
    mulVecCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by
  rfl

@[simp]
theorem mulVecCLM_apply_ofLp (M : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    (mulVecCLM M q).ofLp = M *ᵥ q.ofLp := by
  rfl

@[simp]
theorem mulVecCLM_apply_coord (M : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (mulVecCLM M q).ofLp i = ∑ j : Fin n, M i j * q.ofLp j := by
  simp [mulVecCLM_apply_ofLp, mulVec, dotProduct]

@[simp]
theorem mulVecCLM_one (q : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM (1 : Matrix (Fin n) (Fin n) ℝ) q = q := by
  ext i
  rw [mulVecCLM_apply_ofLp, Matrix.one_mulVec]

theorem mulVecCLM_mul (M N : Matrix (Fin n) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM (M * N) q = mulVecCLM M (mulVecCLM N q) := by
  ext i
  rw [mulVecCLM_apply_ofLp, mulVecCLM_apply_ofLp, mulVecCLM_apply_ofLp, Matrix.mulVec_mulVec]

theorem inner_mulVecCLM (M : Matrix (Fin n) (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (mulVecCLM M v) = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, mulVecCLM_apply_ofLp]
  simp [dotProduct, mul_comm]

theorem mulVecCLM_transpose_mulVecCLM {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM Qᵀ (mulVecCLM Q q) = q := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  rw [← mulVecCLM_mul, hQ, mulVecCLM_one]

theorem mulVecCLM_mulVecCLM_transpose {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    mulVecCLM Q (mulVecCLM Qᵀ q) = q := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ
  rw [← mulVecCLM_mul, hQ, mulVecCLM_one]

/-- An orthogonal matrix preserves the Euclidean inner product. -/
theorem inner_mulVecCLM_orthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (mulVecCLM Q u) (mulVecCLM Q v) = inner ℝ u v := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, mulVecCLM_apply_ofLp]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

/-- An orthogonal matrix preserves squared Euclidean norms. -/
theorem norm_sq_mulVecCLM_orthogonal {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ‖mulVecCLM Q u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_mulVecCLM_orthogonal hQ]

end MatrixAction

/-! ### Quadratic Lagrangians, energies, and Euler--Lagrange equations -/

section Lagrangians

variable {n : ℕ}

/-- The canonical natural quadratic Lagrangian `L(q, v) = (1/2) ‖v‖² - U(q)`. -/
noncomputable def canonicalLagrangian (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖qv.2‖ ^ 2 - U qv.1

/-- Definitional unfolding of `canonicalLagrangian`. -/
theorem canonicalLagrangian_def (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    canonicalLagrangian U = fun qv ↦ (1 / 2 : ℝ) * ‖qv.2‖ ^ 2 - U qv.1 := by
  rfl

@[simp]
theorem canonicalLagrangian_apply (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    canonicalLagrangian U (q, v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 - U q := by
  rfl

/-- Componentwise expansion of `canonicalLagrangian`. -/
theorem canonicalLagrangian_eq_sum (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    canonicalLagrangian U (q, v) = (1 / 2 : ℝ) * ∑ i : Fin n, (v.ofLp i) ^ 2 - U q := by
  simp [canonicalLagrangian_apply, EuclideanSpace.norm_sq_eq]

/-- The quadratic Lagrangian `L̃(q, v) = (1/2) vᵀ A v - Ũ(q)` with constant kinetic matrix `A`. -/
noncomputable def quadraticLagrangian (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (qv.2.ofLp ⬝ᵥ (A *ᵥ qv.2.ofLp)) - Utilde qv.1

/-- Definitional unfolding of `quadraticLagrangian`. -/
theorem quadraticLagrangian_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadraticLagrangian A Utilde =
      fun qv ↦ (1 / 2 : ℝ) * (qv.2.ofLp ⬝ᵥ (A *ᵥ qv.2.ofLp)) - Utilde qv.1 := by
  rfl

@[simp]
theorem quadraticLagrangian_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    quadraticLagrangian A Utilde (q, v) = (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) - Utilde q := by
  rfl

/-- Componentwise expansion of `quadraticLagrangian`. -/
theorem quadraticLagrangian_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    quadraticLagrangian A Utilde (q, v) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * v.ofLp i * v.ofLp j - Utilde q := by
  rw [quadraticLagrangian_apply]
  congr 2
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The canonical mechanical energy `E(q, v) = (1/2) ‖v‖² + U(q)`. -/
noncomputable def canonicalEnergy (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖qv.2‖ ^ 2 + U qv.1

/-- Definitional unfolding of `canonicalEnergy`. -/
theorem canonicalEnergy_def (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    canonicalEnergy U = fun qv ↦ (1 / 2 : ℝ) * ‖qv.2‖ ^ 2 + U qv.1 := by
  rfl

@[simp]
theorem canonicalEnergy_apply (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    canonicalEnergy U (q, v) = (1 / 2 : ℝ) * ‖v‖ ^ 2 + U q := by
  rfl

/-- Componentwise expansion of `canonicalEnergy`. -/
theorem canonicalEnergy_eq_sum (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    canonicalEnergy U (q, v) = (1 / 2 : ℝ) * ∑ i : Fin n, (v.ofLp i) ^ 2 + U q := by
  simp [canonicalEnergy_apply, EuclideanSpace.norm_sq_eq]

/-- The quadratic energy `Ẽ(q, v) = (1/2) vᵀ A v + Ũ(q)`. -/
noncomputable def quadraticEnergy (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (qv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (qv.2.ofLp ⬝ᵥ (A *ᵥ qv.2.ofLp)) + Utilde qv.1

/-- Definitional unfolding of `quadraticEnergy`. -/
theorem quadraticEnergy_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) :
    quadraticEnergy A Utilde =
      fun qv ↦ (1 / 2 : ℝ) * (qv.2.ofLp ⬝ᵥ (A *ᵥ qv.2.ofLp)) + Utilde qv.1 := by
  rfl

@[simp]
theorem quadraticEnergy_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy A Utilde (q, v) = (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) + Utilde q := by
  rfl

/-- Componentwise expansion of `quadraticEnergy`. -/
theorem quadraticEnergy_eq_sum (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy A Utilde (q, v) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * v.ofLp i * v.ofLp j + Utilde q := by
  rw [quadraticEnergy_apply]
  congr 2
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The variational Euler--Lagrange equation `d/dt (∂_v L(q, v)) = ∂_q L(q, v)` for an autonomous
Lagrangian `L` on `EuclideanSpace ℝ (Fin n)`. -/
def IsGeneralEL (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t, HasDerivAt q (v t) t) ∧
    (∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)

/-- Definitional unfolding of `IsGeneralEL`. -/
theorem isGeneralEL_def (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGeneralEL L q v =
      ((∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)) := by
  rfl

@[simp]
theorem isGeneralEL_iff (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsGeneralEL L q v ↔
      (∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t) := by
  exact Iff.rfl

/-- Trajectory-level Euler--Lagrange equation `q̈ + ∇U(q) = 0` for the canonical Lagrangian. -/
def IsCanonicalEL (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t, HasDerivAt q (v t) t) ∧
    (∀ t, HasDerivAt v (a t) t) ∧
    (∀ t, a t + gradient U (q t) = 0)

/-- Definitional unfolding of `IsCanonicalEL`. -/
theorem isCanonicalEL_def (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCanonicalEL U q v a =
      ((∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt v (a t) t) ∧
        (∀ t, a t + gradient U (q t) = 0)) := by
  rfl

@[simp]
theorem isCanonicalEL_iff (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCanonicalEL U q v a ↔
      (∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt v (a t) t) ∧
        (∀ t, a t + gradient U (q t) = 0) := by
  exact Iff.rfl

/-- Trajectory-level second-order equation `A q̈ + ∇Ũ(q) = 0` associated with a kinetic matrix `A`
and potential `Ũ`. -/
def IsQuadraticEL (A : Matrix (Fin n) (Fin n) ℝ) (Utilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t, HasDerivAt q (v t) t) ∧
    (∀ t, HasDerivAt v (a t) t) ∧
    (∀ t, A *ᵥ (a t).ofLp + (gradient Utilde (q t)).ofLp = 0)

/-- Definitional unfolding of `IsQuadraticEL`. -/
theorem isQuadraticEL_def (A : Matrix (Fin n) (Fin n) ℝ) (Utilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsQuadraticEL A Utilde q v a =
      ((∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt v (a t) t) ∧
        (∀ t, A *ᵥ (a t).ofLp + (gradient Utilde (q t)).ofLp = 0)) := by
  rfl

@[simp]
theorem isQuadraticEL_iff (A : Matrix (Fin n) (Fin n) ℝ) (Utilde : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v a : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsQuadraticEL A Utilde q v a ↔
      (∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt v (a t) t) ∧
        (∀ t, A *ᵥ (a t).ofLp + (gradient Utilde (q t)).ofLp = 0) := by
  exact Iff.rfl

/-- Equivalence of the two Euler--Lagrange equations `q̈ + ∇U(q) = 0` and `A q̈ + ∇Ũ(q) = 0`:
for every configuration `q` and acceleration `a`, the two second-order equations have the same
solution locus. -/
def SameEulerLagrangeEqs (A : Matrix (Fin n) (Fin n) ℝ)
    (U Utilde : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ q a : EuclideanSpace ℝ (Fin n),
    a.ofLp + (gradient U q).ofLp = 0 ↔ A *ᵥ a.ofLp + (gradient Utilde q).ofLp = 0

/-- Definitional unfolding of `SameEulerLagrangeEqs`. -/
theorem sameEulerLagrangeEqs_def (A : Matrix (Fin n) (Fin n) ℝ)
    (U Utilde : EuclideanSpace ℝ (Fin n) → ℝ) :
    SameEulerLagrangeEqs A U Utilde =
      (∀ q a : EuclideanSpace ℝ (Fin n),
        a.ofLp + (gradient U q).ofLp = 0 ↔ A *ᵥ a.ofLp + (gradient Utilde q).ofLp = 0) := by
  rfl

@[simp]
theorem sameEulerLagrangeEqs_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (U Utilde : EuclideanSpace ℝ (Fin n) → ℝ) :
    SameEulerLagrangeEqs A U Utilde ↔
      ∀ q a : EuclideanSpace ℝ (Fin n),
        a.ofLp + (gradient U q).ofLp = 0 ↔ A *ᵥ a.ofLp + (gradient Utilde q).ofLp = 0 := by
  exact Iff.rfl

private lemma hasFDerivAt_half_norm_sq (v : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) v := by
  have hfun : (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) =
      fun u ↦ (1 / 2 : ℝ) * inner ℝ u u := by
    funext u
    rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v := hasFDerivAt_id v
  have hcomp := (hid.inner ℝ hid).const_mul (1 / 2 : ℝ)
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_apply,
    smul_eq_mul]
  rw [real_inner_comm w v]
  ring

/-- The velocity derivative of `canonicalLagrangian U` is `innerSL ℝ v`. -/
theorem fderiv_snd_canonicalLagrangian (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ canonicalLagrangian U (q, u)) v = innerSL ℝ v := by
  exact ((hasFDerivAt_half_norm_sq v).sub_const (U q)).fderiv

/-- The position derivative of `canonicalLagrangian U` is `-fderiv ℝ U q`. -/
theorem fderiv_fst_canonicalLagrangian {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hU : DifferentiableAt ℝ U q)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ canonicalLagrangian U (y, v)) q = -(fderiv ℝ U q) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 - U y)
      (-(fderiv ℝ U q)) q :=
    hU.hasFDerivAt.const_sub ((1 / 2 : ℝ) * ‖v‖ ^ 2)
  exact h.fderiv

/-- The velocity derivative of `quadraticLagrangian A Utilde` uses the symmetrized kinetic matrix
`(1/2) (A + Aᵀ)`. -/
theorem fderiv_snd_quadraticLagrangian (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ quadraticLagrangian A Utilde (q, u)) v =
      innerSL ℝ (mulVecCLM ((1 / 2 : ℝ) • (A + Aᵀ)) v) := by
  have hquad : (fun u : EuclideanSpace ℝ (Fin n) ↦
      quadraticLagrangian A Utilde (q, u)) =
      fun u ↦ (1 / 2 : ℝ) * inner ℝ u (mulVecCLM A u) - Utilde q := by
    funext u
    rw [quadraticLagrangian_apply, inner_mulVecCLM]
  rw [hquad]
  have hid : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ u)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) v := hasFDerivAt_id v
  have hA : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) ↦ mulVecCLM A u) (mulVecCLM A) v :=
    (mulVecCLM A).hasFDerivAt
  have hcomp := (hid.inner ℝ hA).const_mul (1 / 2 : ℝ)
  have hsub := hcomp.sub_const (Utilde q)
  refine (hsub.congr_fderiv ?_).fderiv
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_apply,
    smul_eq_mul]
  rw [inner_mulVecCLM, inner_mulVecCLM,
    real_inner_comm w (mulVecCLM ((1 / 2 : ℝ) • (A + Aᵀ)) v), inner_mulVecCLM]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have hT : w.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

/-- For a symmetric matrix `A`, the velocity derivative of `quadraticLagrangian A Utilde` is
`innerSL ℝ (mulVecCLM A v)`. -/
theorem fderiv_snd_quadraticLagrangian_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ quadraticLagrangian A Utilde (q, u)) v = innerSL ℝ (mulVecCLM A v) := by
  rw [fderiv_snd_quadraticLagrangian]
  have hsym : (1 / 2 : ℝ) • (A + Aᵀ) = A := by
    rw [hA.eq]
    ext i j
    simp
    ring
  rw [hsym]

/-- The position derivative of `quadraticLagrangian A Utilde` is `-fderiv ℝ Utilde q`. -/
theorem fderiv_fst_quadraticLagrangian (A : Matrix (Fin n) (Fin n) ℝ)
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hU : DifferentiableAt ℝ Utilde q) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ quadraticLagrangian A Utilde (y, v)) q = -(fderiv ℝ Utilde q) := by
  have h : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) - Utilde y)
      (-(fderiv ℝ Utilde q)) q :=
    hU.hasFDerivAt.const_sub ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)))
  exact h.fderiv

/-- The Legendre energy `∂_v L(q, v)(v) - L(q, v)` of `canonicalLagrangian U` equals
`canonicalEnergy U (q, v)`. -/
theorem legendreEnergy_canonicalLagrangian (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ canonicalLagrangian U (q, u)) v v - canonicalLagrangian U (q, v) =
      canonicalEnergy U (q, v) := by
  rw [fderiv_snd_canonicalLagrangian, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    canonicalLagrangian_apply, canonicalEnergy_apply]
  ring

/-- The Legendre energy `∂_v L̃(q, v)(v) - L̃(q, v)` of `quadraticLagrangian A Utilde` equals
`quadraticEnergy A Utilde (q, v)` for every matrix `A`. -/
theorem legendreEnergy_quadraticLagrangian (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (q v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ quadraticLagrangian A Utilde (q, u)) v v -
        quadraticLagrangian A Utilde (q, v) =
      quadraticEnergy A Utilde (q, v) := by
  rw [fderiv_snd_quadraticLagrangian, innerSL_apply_apply, real_inner_comm, inner_mulVecCLM,
    quadraticLagrangian_apply, quadraticEnergy_apply]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  have hT : v.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  linarith

private lemma innerSL_eq_toDual (v : EuclideanSpace ℝ (Fin n)) :
    innerSL ℝ v = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v := by
  ext w
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

/-- Bridge between the variational Euler--Lagrange equation for `canonicalLagrangian U` and
`IsCanonicalEL U`. -/
theorem isGeneralEL_canonicalLagrangian_iff {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    IsGeneralEL (canonicalLagrangian U) q v ↔ IsCanonicalEL U q v a := by
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hD : ∀ u, innerSL ℝ u = D u := fun u ↦ innerSL_eq_toDual u
  constructor
  · rintro ⟨_, hEL⟩
    refine ⟨hq, hv, fun t ↦ ?_⟩
    have hL : HasDerivAt (fun s ↦ D (v s)) (D (a t)) t :=
      D.hasFDerivAt.comp_hasDerivAt t (hv t)
    have hR := hEL t
    simp only [fderiv_snd_canonicalLagrangian, fderiv_fst_canonicalLagrangian (hU (q t)), hD] at hR
    have heq : D (a t) = -(fderiv ℝ U (q t)) := hL.unique hR
    have hsum : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (a t + gradient U (q t)) =
        0 := by
      rw [map_add, toDual_gradient]
      change D (a t) + fderiv ℝ U (q t) = 0
      rw [heq, neg_add_cancel]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (by simpa using hsum)
  · rintro ⟨_, _, heq⟩
    refine ⟨hq, fun t ↦ ?_⟩
    simp only [fderiv_snd_canonicalLagrangian, fderiv_fst_canonicalLagrangian (hU (q t)), hD]
    have hL : HasDerivAt (fun s ↦ D (v s)) (D (a t)) t :=
      D.hasFDerivAt.comp_hasDerivAt t (hv t)
    refine hL.congr_deriv ?_
    have hsum : D (a t) + fderiv ℝ U (q t) = 0 := by
      rw [← toDual_gradient]
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (a t) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient U (q t)) = 0
      rw [← map_add, heq t, map_zero]
    exact eq_neg_of_add_eq_zero_left hsum

/-- Bridge between the variational Euler--Lagrange equation for `quadraticLagrangian A Utilde` and
`IsQuadraticEL ((1/2) • (A + Aᵀ)) Utilde` for an arbitrary (possibly non-symmetric) matrix `A`. -/
theorem isGeneralEL_quadraticLagrangian_iff (A : Matrix (Fin n) (Fin n) ℝ)
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ Utilde)
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    IsGeneralEL (quadraticLagrangian A Utilde) q v ↔
      IsQuadraticEL ((1 / 2 : ℝ) • (A + Aᵀ)) Utilde q v a := by
  let S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    D.comp (mulVecCLM S)
  have hT : ∀ u, innerSL ℝ (mulVecCLM S u) = T u := fun u ↦ innerSL_eq_toDual (mulVecCLM S u)
  have hfn : (fun s ↦ innerSL ℝ (mulVecCLM S (v s))) = fun s ↦ T (v s) :=
    funext fun s ↦ hT (v s)
  constructor
  · rintro ⟨_, hEL⟩
    refine ⟨hq, hv, fun t ↦ ?_⟩
    have hL : HasDerivAt (fun s ↦ T (v s)) (T (a t)) t := T.hasFDerivAt.comp_hasDerivAt t (hv t)
    have hR := hEL t
    simp only [fderiv_snd_quadraticLagrangian, fderiv_fst_quadraticLagrangian A (hU (q t))] at hR
    have hR' : HasDerivAt (fun s ↦ T (v s)) (-(fderiv ℝ Utilde (q t))) t := by
      rwa [← hfn]
    have heq : T (a t) = -(fderiv ℝ Utilde (q t)) := hL.unique hR'
    have hsum : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (mulVecCLM S (a t) + gradient Utilde (q t)) = 0 := by
      rw [map_add, toDual_gradient]
      change T (a t) + fderiv ℝ Utilde (q t) = 0
      rw [heq, neg_add_cancel]
    have hvec : mulVecCLM S (a t) + gradient Utilde (q t) = 0 :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by simpa using hsum)
    exact congrArg WithLp.ofLp hvec
  · rintro ⟨_, _, heq⟩
    refine ⟨hq, fun t ↦ ?_⟩
    simp only [fderiv_snd_quadraticLagrangian, fderiv_fst_quadraticLagrangian A (hU (q t))]
    have hL : HasDerivAt (fun s ↦ T (v s)) (T (a t)) t := T.hasFDerivAt.comp_hasDerivAt t (hv t)
    have hvec : mulVecCLM S (a t) + gradient Utilde (q t) = 0 := by
      ext i
      exact congrFun (heq t) i
    have hsum : T (a t) + fderiv ℝ Utilde (q t) = 0 := by
      rw [← toDual_gradient]
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (mulVecCLM S (a t)) +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient Utilde (q t)) = 0
      rw [← map_add, hvec, map_zero]
    have hderiv : T (a t) = -(fderiv ℝ Utilde (q t)) := eq_neg_of_add_eq_zero_left hsum
    have hgoal : HasDerivAt (fun s ↦ T (v s)) (-(fderiv ℝ Utilde (q t))) t := hL.congr_deriv hderiv
    rwa [hfn]

/-- For a symmetric matrix `A`, the variational Euler--Lagrange equation for
`quadraticLagrangian A Utilde` is equivalent to `IsQuadraticEL A Utilde`. -/
theorem isGeneralEL_quadraticLagrangian_iff_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ Utilde)
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    IsGeneralEL (quadraticLagrangian A Utilde) q v ↔ IsQuadraticEL A Utilde q v a := by
  have hsym : (1 / 2 : ℝ) • (A + Aᵀ) = A := by
    rw [hA.eq]
    ext i j
    simp
    ring
  rw [isGeneralEL_quadraticLagrangian_iff A hU hq hv, hsym]

/-- Differentiability of `canonicalLagrangian U` along differentiable points of `U`. -/
theorem differentiableAt_canonicalLagrangian {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {q v : EuclideanSpace ℝ (Fin n)} (hU : DifferentiableAt ℝ U q) :
    DifferentiableAt ℝ (canonicalLagrangian U) (q, v) := by
  have h1 : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2)
      (q, v) :=
    (hasFDerivAt_half_norm_sq v).differentiableAt.comp
      (g := fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (q, v) differentiableAt_snd
  have h2 : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ U p.1) (q, v) :=
    hU.comp (q, v) differentiableAt_fst
  exact h1.sub h2

/-- Differentiability of `quadraticLagrangian A Utilde` along differentiable points of `Utilde`. -/
theorem differentiableAt_quadraticLagrangian (A : Matrix (Fin n) (Fin n) ℝ)
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {q v : EuclideanSpace ℝ (Fin n)}
    (hU : DifferentiableAt ℝ Utilde q) :
    DifferentiableAt ℝ (quadraticLagrangian A Utilde) (q, v) := by
  have hEq : quadraticLagrangian A Utilde =
      fun p ↦ (1 / 2 : ℝ) * inner ℝ p.2 (mulVecCLM A p.2) - Utilde p.1 := by
    funext p
    rw [quadraticLagrangian_apply, inner_mulVecCLM]
  rw [hEq]
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun p ↦ (p.2, mulVecCLM A p.2)
  have hg : DifferentiableAt ℝ g (q, v) :=
    differentiableAt_snd.prodMk ((mulVecCLM A).differentiableAt.comp (q, v) differentiableAt_snd)
  have hbil : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ inner ℝ x.1 x.2)
      (g (q, v)) :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt
      (v, mulVecCLM A v) |>.differentiableAt
  have hkin : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * inner ℝ p.2 (mulVecCLM A p.2)) (q, v) :=
    (hbil.comp (q, v) hg).const_mul (1 / 2 : ℝ)
  exact hkin.sub (hU.comp (q, v) differentiableAt_fst)

end Lagrangians

end Papers.arxiv_2605_15679
