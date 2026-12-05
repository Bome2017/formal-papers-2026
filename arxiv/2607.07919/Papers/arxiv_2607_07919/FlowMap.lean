module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07919.EuclideanBox
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Flow Maps, Deformation Gradients, and Mass Conservation

This module formalizes the Lagrangian--Eulerian flow-map kinematics, the continuous normalizing flow
(CNF) instantaneous log-density ordinary differential equation, the Liouville--Euler determinant
expansion identity, integral pushforward mass conservation, and the pointwise derivation of the
continuity equation from `arXiv:2607.07919` (`v1`, Sections 1 and 2.1).

## Main declarations

* `Papers.arxiv_2607_07919.IsClassicalContinuitySolution` and
  `Papers.arxiv_2607_07919.hasDerivAt_log_density_along_trajectory`: classical continuity equation
  `∂_t ρ + ∇ · (ρ u) = 0` and instantaneous CNF log-density ODE `d(ln ρ)/dt = -∇ · u`.
* `Papers.arxiv_2607_07919.IsFlowMap` and `Papers.arxiv_2607_07919.deformationGradient`:
  Lagrangian flow map `x_t = u(x, t)`, `x(X, 0) = X`, and deformation gradient `F(X, t) = ∂x/∂X`.
* `Papers.arxiv_2607_07919.matrix_deriv_deformationGradient_eq_toMatrix_fderiv`,
  `Papers.arxiv_2607_07919.trace_inv_deformationGradient_mul_eq_euclideanDiv`, and
  `Papers.arxiv_2607_07919.hasDerivAt_det_deformationGradient`: commutation `∂_t F = D_X(u ∘ x)`,
  Euler's trace identity `tr(F⁻¹ ∂_t F) = ∇ · u`, and Liouville's formula.
* `Papers.arxiv_2607_07919.integral_image_flowMap_mul_density_eq`,
  `Papers.arxiv_2607_07919.integral_image_flowMap_density_eq`,
  `Papers.arxiv_2607_07919.material_deriv_density_eq_neg_mul_euclideanDiv`, and
  `Papers.arxiv_2607_07919.continuity_eq_of_flowMap_density`: integral pushforward mass
  conservation and pointwise derivation of `∂_t ρ + ∇ · (ρ u) = 0`.
* `Papers.arxiv_2607_07919.nonvacuity_dilatingGaussianFlow`: compressible Gaussian dilation flow
  witnessing joint satisfiability of the flow-map and mass-conservation hypotheses.

## Source correspondence

* Continuity equation and CNF log-density ODE (`arXiv:2607.07919`, `ws-m3as.tex`, Section 1, lines
  79 and 85): `IsClassicalContinuitySolution`, `hasDerivAt_log_density_along_trajectory`.
* Flow map, deformation gradient, integral mass conservation, and Liouville continuity derivation
  (`arXiv:2607.07919`, `ws-m3as.tex`, Section 2.1, lines 105--120): `IsFlowMap`,
  `deformationGradient`, `integral_image_flowMap_density_eq`, `hasDerivAt_det_deformationGradient`,
  `material_deriv_density_eq_neg_mul_euclideanDiv`, `continuity_eq_of_flowMap_density`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix

/-! ### 2. Continuity Equation and CNF Instantaneous Log-Density ODE -/

section ContinuityAndCNF

variable {d : ℕ}

/-- Classical pointwise solution of the continuity equation `∂_t ρ + ∇ · (ρ u) = 0` on a spatial
domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` and time set `I ⊆ ℝ`. -/
def IsClassicalContinuitySolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • u y t) x = 0

/-- Definitional formula for `IsClassicalContinuitySolution`. -/
theorem isClassicalContinuitySolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsClassicalContinuitySolution Ω I ρ u =
      (∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • u y t) x = 0) := by
  rfl

@[simp, grind =]
theorem isClassicalContinuitySolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsClassicalContinuitySolution Ω I ρ u ↔
      ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun s ↦ ρ x s) t + euclideanDiv (fun y ↦ ρ y t • u y t) x = 0 := by
  rfl

private lemma differentiableAt_space_of_uncurry
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ f y t) x := by
  have hinl : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t)) x :=
    differentiableAt_fun_id.prodMk (differentiableAt_const t)
  exact hf.comp x hinl

/-- Material derivative chain rule along a differentiable trajectory `γ`:
`d/ds f(γ(s), s)|_{s=t} = ∂_t f(γ(t), t) + ⟨γ'(t), ∇_x f(γ(t), t)⟩`. -/
theorem hasDerivAt_along_trajectory
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ v t)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (γ t, t)) :
    HasDerivAt (fun s ↦ f (γ s) s)
      (deriv (fun s ↦ f (γ t) s) t + inner ℝ v (gradient (fun y ↦ f y t) (γ t))) t := by
  let L := fderiv ℝ (Function.uncurry f) (γ t, t)
  have htot : HasDerivAt (fun s ↦ f (γ s) s) (L (v, 1)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t (hγ.prodMk (hasDerivAt_id t)) rfl
  have htime : HasDerivAt (fun s ↦ f (γ t) s) (L (0, 1)) t :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (γ t)).prodMk (hasDerivAt_id t)) rfl
  have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) (γ t) :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
      (hasFDerivAt_const t (γ t))
  have hspace : HasFDerivAt (fun y ↦ f y t)
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) (γ t) := by
    change HasFDerivAt (Function.uncurry f ∘ fun y ↦ (y, t)) _ (γ t)
    exact hf.hasFDerivAt.comp (γ t) hinl
  have hsplit : (v, (1 : ℝ)) = (0, 1) + (v, 0) := by simp
  have hval : L (v, 1) =
      deriv (fun s ↦ f (γ t) s) t + inner ℝ v (gradient (fun y ↦ f y t) (γ t)) := by
    rw [hsplit, map_add, ← htime.deriv, real_inner_comm, inner_gradient_left, hspace.fderiv]
    rfl
  rwa [← hval]

/-- **Continuous normalizing flow (CNF) instantaneous change-of-variables ODE**:
along any trajectory `γ` with `γ'(t) = u(γ(t), t)`, if `ρ` is jointly differentiable at `(γ(t), t)`
with `0 < ρ(γ(t), t)` and satisfies the continuity equation `∂_t ρ + ∇ · (ρ u) = 0` at `(γ(t), t)`,
then `d/ds (ln ρ(γ(s), s))|_{s=t} = -(∇ · u(·, t))(γ(t))`. -/
theorem hasDerivAt_log_density_along_trajectory
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ (u (γ t) t) t)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (γ t, t))
    (hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) (γ t))
    (hρ_pos : 0 < ρ (γ t) t)
    (hcont : deriv (fun s ↦ ρ (γ t) s) t + euclideanDiv (fun y ↦ ρ y t • u y t) (γ t) = 0) :
    HasDerivAt (fun s ↦ Real.log (ρ (γ s) s)) (-euclideanDiv (fun y ↦ u y t) (γ t)) t := by
  have hmat := hasDerivAt_along_trajectory hγ hρ_diff
  have hleib := euclideanDiv_smul (differentiableAt_space_of_uncurry hρ_diff) hu_diff
  rw [real_inner_comm] at hleib
  have hdρ : deriv (fun s ↦ ρ (γ t) s) t +
      inner ℝ (u (γ t) t) (gradient (fun y ↦ ρ y t) (γ t)) =
      -ρ (γ t) t * euclideanDiv (fun y ↦ u y t) (γ t) := by
    linarith
  rw [hdρ] at hmat
  have hlog := hmat.log hρ_pos.ne'
  have hsimp : (-ρ (γ t) t * euclideanDiv (fun y ↦ u y t) (γ t)) / ρ (γ t) t =
      -euclideanDiv (fun y ↦ u y t) (γ t) := by
    have hne : ρ (γ t) t ≠ 0 := hρ_pos.ne'
    field_simp [hne]
  rwa [hsimp] at hlog

end ContinuityAndCNF

/-! ### 3. Flow Map, Deformation Gradient, Liouville Formula, and Mass Conservation -/

section FlowMapKinematics

variable {d : ℕ}

/-- Lagrangian flow map `x : Ω₀ × I → EuclideanSpace ℝ (Fin d)` associated with an Eulerian
velocity field `u`, solving `x(X, 0) = X` and `∂_t x(X, t) = u(x(X, t), t)`. -/
def IsFlowMap (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ X ∈ Ω₀, x X 0 = X) ∧ ∀ X ∈ Ω₀, ∀ t ∈ I, HasDerivAt (fun s ↦ x X s) (u (x X t) t) t

/-- Definitional formula for `IsFlowMap`. -/
theorem isFlowMap_def (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsFlowMap Ω₀ I x u =
      ((∀ X ∈ Ω₀, x X 0 = X) ∧ ∀ X ∈ Ω₀, ∀ t ∈ I, HasDerivAt (fun s ↦ x X s) (u (x X t) t) t) := by
  rfl

@[simp, grind =]
theorem isFlowMap_iff {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} {I : Set ℝ}
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsFlowMap Ω₀ I x u ↔
      (∀ X ∈ Ω₀, x X 0 = X) ∧ ∀ X ∈ Ω₀, ∀ t ∈ I, HasDerivAt (fun s ↦ x X s) (u (x X t) t) t := by
  rfl

/-- Deformation gradient matrix `F(X, t) = ∂x(X, t)/∂X` of a flow map `x` in the standard
orthonormal basis of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def deformationGradient
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (fderiv ℝ (fun Y ↦ x Y t) X).toLinearMap

/-- Definitional formula for `deformationGradient`. -/
theorem deformationGradient_def
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deformationGradient x X t =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (fderiv ℝ (fun Y ↦ x Y t) X).toLinearMap := by
  rfl

@[simp, grind =]
theorem deformationGradient_apply
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin d) :
    deformationGradient x X t i j =
      (fderiv ℝ (fun Y ↦ x Y t) X (EuclideanSpace.single j 1)) i := by
  simp [deformationGradient_def, LinearMap.toMatrix_apply]

/-- The determinant of `deformationGradient x X t` equals `(fderiv ℝ (fun Y ↦ x Y t) X).det`. -/
theorem det_deformationGradient
    (x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (deformationGradient x X t).det = (fderiv ℝ (fun Y ↦ x Y t) X).det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (fderiv ℝ (fun Y ↦ x Y t) X).toLinearMap

/-- At `t = 0`, if `x Y 0 = Y` in a neighborhood of `X`, the deformation gradient is the identity
matrix `1`. -/
theorem deformationGradient_zero_eq_one
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ᶠ Y in 𝓝 X, x Y 0 = Y) :
    deformationGradient x X 0 = 1 := by
  have hf : fderiv ℝ (fun Y ↦ x Y 0) X = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [Filter.EventuallyEq.fderiv_eq hx₀]
    exact fderiv_fun_id
  have hlin : (fderiv ℝ (fun Y ↦ x Y 0) X).toLinearMap = LinearMap.id := by
    rw [hf]
    rfl
  rw [deformationGradient_def, hlin, LinearMap.toMatrix_id]

/-- At `t = 0`, if `x Y 0 = Y` in a neighborhood of `X`, `det F(X, 0) = 1`. -/
theorem det_deformationGradient_zero
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ∀ᶠ Y in 𝓝 X, x Y 0 = Y) :
    (deformationGradient x X 0).det = 1 := by
  rw [deformationGradient_zero_eq_one hx₀, Matrix.det_one]

/-- **Euler trace identity** `tr(F(X, t)⁻¹ F') = (∇ · u(·, t))(x(X, t))`: when `F'` is the spatial
derivative matrix of `Y ↦ u(x(Y, t), t)` at `X` and `det F(X, t)` is a unit, conjugation by
`F(X, t)` cancels via the chain rule `D_X(u ∘ x) = D_x u · F`. -/
theorem trace_inv_deformationGradient_mul_eq_euclideanDiv
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ} {F' : Matrix (Fin d) (Fin d) ℝ}
    (hx_diff : DifferentiableAt ℝ (fun Y ↦ x Y t) X)
    (hdet : IsUnit (deformationGradient x X t).det)
    (hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) (x X t))
    (hF' : F' = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap) :
    ((deformationGradient x X t)⁻¹ * F').trace = euclideanDiv (fun y ↦ u y t) (x X t) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let U := LinearMap.toMatrix b b (fderiv ℝ (fun y ↦ u y t) (x X t)).toLinearMap
  have hcomp : fderiv ℝ (fun Y ↦ u (x Y t) t) X =
      (fderiv ℝ (fun y ↦ u y t) (x X t)).comp (fderiv ℝ (fun Y ↦ x Y t) X) := by
    have hc : HasFDerivAt ((fun y ↦ u y t) ∘ fun Y ↦ x Y t)
        ((fderiv ℝ (fun y ↦ u y t) (x X t)).comp (fderiv ℝ (fun Y ↦ x Y t) X)) X :=
      hu_diff.hasFDerivAt.comp X hx_diff.hasFDerivAt
    exact hc.fderiv
  have hlin : (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap =
      (fderiv ℝ (fun y ↦ u y t) (x X t)).toLinearMap.comp
        (fderiv ℝ (fun Y ↦ x Y t) X).toLinearMap := by
    rw [hcomp]
    rfl
  have hF'_mul : F' = U * deformationGradient x X t := by
    rw [hF', hlin, LinearMap.toMatrix_comp b b b]
    rfl
  rw [hF'_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (deformationGradient x X t) hdet, Matrix.mul_one,
    euclideanDiv_def, LinearMap.trace_eq_matrix_trace ℝ b]

/-- Entrywise time derivative of `deformationGradient` for a `C²` flow map: by symmetry of second
derivatives of `(Y, s) ↦ x Y s`, `∂_t F_{ij}(X, t) = ∂_{X_j} (u_i(x(·, t), t))(X)`. -/
theorem hasDerivAt_deformationGradient_apply
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, t))
    (hflow : ∀ᶠ p in 𝓝 (X, t), deriv (fun s ↦ x p.1 s) p.2 = u (x p.1 p.2) p.2)
    (i j : Fin d) :
    HasDerivAt (fun s ↦ deformationGradient x X s i j)
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap i j) t := by
  let g := Function.uncurry x
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hsymm : IsSymmSndFDerivAt ℝ g (X, t) := hx_c2.isSymmSndFDerivAt (by simp)
  have hg_fderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) (X, t) :=
    (hx_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg_ev_diff : ∀ᶠ p in 𝓝 (X, t), DifferentiableAt ℝ g p :=
    (hx_c2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt two_ne_zero
  have htime_emb : ContinuousAt (fun s : ℝ ↦ (X, s)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hspace_emb : ContinuousAt (fun Y : EuclideanSpace ℝ (Fin d) ↦ (Y, t)) X :=
    continuousAt_id.prodMk continuousAt_const
  have hF_ev : (fun s ↦ deformationGradient x X s i j) =ᶠ[𝓝 t]
      fun s ↦ (fderiv ℝ g (X, s) (ej, 0)) i := by
    filter_upwards [htime_emb.eventually hg_ev_diff] with s hs
    have hinl_s : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin d) ↦ (Y, s))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) X :=
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
        (hasFDerivAt_const s X)
    have hx_s : HasFDerivAt (fun Y ↦ x Y s)
        ((fderiv ℝ g (X, s)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) X := by
      change HasFDerivAt (g ∘ fun Y ↦ (Y, s)) _ X
      exact hs.hasFDerivAt.comp X hinl_s
    simp [deformationGradient_apply, hx_s.fderiv, ej]
  have hu_ev : (fun Y ↦ u (x Y t) t) =ᶠ[𝓝 X] fun Y ↦ fderiv ℝ g (Y, t) (0, 1) := by
    filter_upwards [hspace_emb.eventually hg_ev_diff, hspace_emb.eventually hflow] with Y hY hflY
    have ht_Y : HasDerivAt (fun s ↦ x Y s) (fderiv ℝ g (Y, t) (0, 1)) t := by
      change HasDerivAt (g ∘ fun s ↦ (Y, s)) _ t
      exact hY.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t Y).prodMk (hasDerivAt_id t))
    rw [← hflY, ht_Y.deriv]
  have hd_time_vec : HasDerivAt (fun s ↦ fderiv ℝ g (X, s) (ej, 0))
      (fderiv ℝ (fderiv ℝ g) (X, t) (0, 1) (ej, 0)) t := by
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ g (X, s))
        (fderiv ℝ (fderiv ℝ g) (X, t) (0, 1)) t := by
      change HasDerivAt (fderiv ℝ g ∘ fun s ↦ (X, s)) _ t
      exact hg_fderiv_diff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (ej, (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t h1
  have hd_time : HasDerivAt (fun s ↦ (fderiv ℝ g (X, s) (ej, 0)) i)
      ((fderiv ℝ (fderiv ℝ g) (X, t) (0, 1) (ej, 0)) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd_time_vec
  have hd_space_vec : HasFDerivAt (fun Y ↦ fderiv ℝ g (Y, t) (0, 1))
      (((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (0, (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ g) (X, t))).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) X := by
    have hinl_t : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin d) ↦ (Y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) X :=
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt).prodMk
        (hasFDerivAt_const t X)
    have h1 : HasFDerivAt (fun Y ↦ fderiv ℝ g (Y, t))
        ((fderiv ℝ (fderiv ℝ g) (X, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) X := by
      change HasFDerivAt (fderiv ℝ g ∘ fun Y ↦ (Y, t)) _ X
      exact hg_fderiv_diff.hasFDerivAt.comp X hinl_t
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (0, (1 : ℝ))).hasFDerivAt.comp
      X h1
  have hrhs_eq : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap i j =
      (fderiv ℝ (fderiv ℝ g) (X, t) (0, 1) (ej, 0)) i := by
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe]
    rw [hu_ev.fderiv_eq, hd_space_vec.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.apply_apply]
    rw [hsymm.eq (0, 1) (ej, 0)]
  rw [hrhs_eq]
  exact hd_time.congr_of_eventuallyEq hF_ev

/-- Matrix commutation identity `∂_t F(X, t) = D_X(u(x(·, t), t))` for a `C²` flow map. -/
theorem matrix_deriv_deformationGradient_eq_toMatrix_fderiv
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, t))
    (hflow : ∀ᶠ p in 𝓝 (X, t), deriv (fun s ↦ x p.1 s) p.2 = u (x p.1 p.2) p.2) :
    Matrix.of (fun i j ↦ deriv (fun s ↦ deformationGradient x X s i j) t) =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap := by
  ext i j
  exact (hasDerivAt_deformationGradient_apply hx_c2 hflow i j).deriv

/-- **Liouville--Euler expansion formula**: for a `C²` flow map `x` solving `∂_t x = u(x, t)` near
`(X, t)` with invertible deformation gradient determinant `IsUnit (det F(X, t))`,
`d/ds (det F(X, s))|_{s=t} = det F(X, t) * (∇ · u(·, t))(x(X, t))`. -/
theorem hasDerivAt_det_deformationGradient
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, t))
    (hflow : ∀ᶠ p in 𝓝 (X, t), deriv (fun s ↦ x p.1 s) p.2 = u (x p.1 p.2) p.2)
    (hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) (x X t))
    (hdet : IsUnit (deformationGradient x X t).det) :
    HasDerivAt (fun s ↦ (deformationGradient x X s).det)
      ((deformationGradient x X t).det * euclideanDiv (fun y ↦ u y t) (x X t)) t := by
  open scoped Matrix.Norms.Operator in
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let F' : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b b (fderiv ℝ (fun Y ↦ u (x Y t) t) X).toLinearMap
  have hpi : HasDerivAt (fun s ↦ fun i j ↦ deformationGradient x X s i j)
      (fun i j ↦ F' i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_deformationGradient_apply hx_c2 hflow i j
  let rowsToMatrix : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin d → Fin d → ℝ ↦ M)).matrixOf }
  have hmat : HasDerivAt (fun s ↦ deformationGradient x X s) F' t :=
    rowsToMatrix.hasFDerivAt.comp_hasDerivAt t hpi
  have hdet_raw : HasDerivAt (fun s ↦ (deformationGradient x X s).det)
      (fderiv ℝ Matrix.det (deformationGradient x X t) F') t :=
    (Matrix.differentiable_det (deformationGradient x X t)).hasFDerivAt.comp_hasDerivAt t hmat
  have hx_diff : DifferentiableAt ℝ (fun Y ↦ x Y t) X := by
    change DifferentiableAt ℝ (Function.uncurry x ∘ fun Y ↦ (Y, t)) X
    exact (hx_c2.differentiableAt two_ne_zero).comp X
      (differentiableAt_fun_id.prodMk (differentiableAt_const t))
  rw [Matrix.fderiv_det_apply hdet F',
    trace_inv_deformationGradient_mul_eq_euclideanDiv hx_diff hdet hu_diff rfl] at hdet_raw
  exact hdet_raw

end FlowMapKinematics

section MassConservationAndContinuityDerivation

variable {d : ℕ}

/-- Integrability equivalence under Lagrangian--Eulerian pushforward when
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` and `det F(X, t) > 0` on a measurable set `A`. -/
theorem integrableOn_image_flowMap_mul_density_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (φ : EuclideanSpace ℝ (Fin d) → E) {t : ℝ}
    (hx_deriv : ∀ X ∈ A, HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) A X)
    (hx_inj : Set.InjOn (fun X ↦ x X t) A)
    (hdet_pos : ∀ X ∈ A, 0 < (deformationGradient x X t).det)
    (hρ : ∀ X ∈ A, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    IntegrableOn (fun y ↦ ρ y t • φ y) ((fun X ↦ x X t) '' A) volume ↔
      IntegrableOn (fun X ↦ ρ₀ X • φ (x X t)) A volume := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA hx_deriv hx_inj]
  refine integrableOn_congr_fun (fun X hX ↦ ?_) hA
  rw [← det_deformationGradient, abs_of_pos (hdet_pos X hX), smul_smul, hρ X hX,
    mul_div_cancel₀ _ (hdet_pos X hX).ne']

/-- **Lagrangian--Eulerian pushforward change of variables** for vector-valued observables: if
`x(·, t)` is injective and differentiable within a measurable set `A` with `det F(X, t) > 0` and
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` on `A`, then
`∫_{x(A, t)} ρ(y, t) • φ(y) dy = ∫_A ρ₀(X) • φ(x(X, t)) dX`. -/
theorem integral_image_flowMap_mul_density_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (φ : EuclideanSpace ℝ (Fin d) → E) {t : ℝ}
    (hx_deriv : ∀ X ∈ A, HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) A X)
    (hx_inj : Set.InjOn (fun X ↦ x X t) A)
    (hdet_pos : ∀ X ∈ A, 0 < (deformationGradient x X t).det)
    (hρ : ∀ X ∈ A, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    ∫ y in (fun X ↦ x X t) '' A, ρ y t • φ y = ∫ X in A, ρ₀ X • φ (x X t) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hA hx_deriv hx_inj]
  refine setIntegral_congr_fun hA fun X hX ↦ ?_
  rw [← det_deformationGradient, abs_of_pos (hdet_pos X hX), smul_smul, hρ X hX,
    mul_div_cancel₀ _ (hdet_pos X hX).ne']

/-- **Integral mass conservation** `∫_{x(A, t)} ρ(y, t) dy = ∫_A ρ₀(X) dX` under the Lagrangian
determinant density law `ρ(x(X, t), t) = ρ₀(X) / det F(X, t)`. -/
theorem integral_image_flowMap_density_eq
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hx_deriv : ∀ X ∈ A, HasFDerivWithinAt (fun Y ↦ x Y t) (fderiv ℝ (fun Y ↦ x Y t) X) A X)
    (hx_inj : Set.InjOn (fun X ↦ x X t) A)
    (hdet_pos : ∀ X ∈ A, 0 < (deformationGradient x X t).det)
    (hρ : ∀ X ∈ A, ρ (x X t) t = ρ₀ X / (deformationGradient x X t).det) :
    ∫ y in (fun X ↦ x X t) '' A, ρ y t = ∫ X in A, ρ₀ X := by
  simpa using integral_image_flowMap_mul_density_eq hA (fun _ ↦ (1 : ℝ))
    hx_deriv hx_inj hdet_pos hρ

/-- **Material derivative of the Eulerian density** from `ρ(x(X, s), s) = ρ₀(X) / det F(X, s)`:
`∂_t ρ(x(X, t), t) + ⟨u(x(X, t), t), ∇ρ(·, t)(x(X, t))⟩ = -ρ(x(X, t), t) (∇ · u(·, t))(x(X, t))`. -/
theorem material_deriv_density_eq_neg_mul_euclideanDiv
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, t))
    (hflow : ∀ᶠ p in 𝓝 (X, t), deriv (fun s ↦ x p.1 s) p.2 = u (x p.1 p.2) p.2)
    (hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) (x X t))
    (hdet : (deformationGradient x X t).det ≠ 0)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (x X t, t))
    (hρ_eq : ∀ᶠ s in 𝓝 t, ρ (x X s) s = ρ₀ X / (deformationGradient x X s).det) :
    deriv (fun s ↦ ρ (x X t) s) t +
      inner ℝ (u (x X t) t) (gradient (fun y ↦ ρ y t) (x X t)) =
      -ρ (x X t) t * euclideanDiv (fun y ↦ u y t) (x X t) := by
  have hx_time_diff : DifferentiableAt ℝ (fun s ↦ x X s) t := by
    change DifferentiableAt ℝ (Function.uncurry x ∘ fun s ↦ (X, s)) t
    exact (hx_c2.differentiableAt two_ne_zero).comp t
      ((differentiableAt_const X).prodMk differentiableAt_fun_id)
  have hx_deriv : HasDerivAt (fun s ↦ x X s) (u (x X t) t) t := by
    rw [← hflow.self_of_nhds]
    exact hx_time_diff.hasDerivAt
  have hlhs := hasDerivAt_along_trajectory hx_deriv hρ_diff
  have hdet_deriv := hasDerivAt_det_deformationGradient hx_c2 hflow hu_diff (IsUnit.mk0 _ hdet)
  have hquot : HasDerivAt (fun s ↦ ρ₀ X / (deformationGradient x X s).det)
      ((0 * (deformationGradient x X t).det -
          ρ₀ X * ((deformationGradient x X t).det * euclideanDiv (fun y ↦ u y t) (x X t))) /
        (deformationGradient x X t).det ^ 2) t :=
    (hasDerivAt_const t (ρ₀ X)).div hdet_deriv hdet
  have hrhs : HasDerivAt (fun s ↦ ρ (x X s) s)
      (-ρ (x X t) t * euclideanDiv (fun y ↦ u y t) (x X t)) t := by
    refine (hquot.congr_of_eventuallyEq hρ_eq).congr_deriv ?_
    rw [hρ_eq.self_of_nhds]
    field_simp [hdet]
    ring
  exact hlhs.unique hrhs

/-- **Pointwise derivation of the continuity equation** `∂_t ρ + ∇ · (ρ u) = 0` at `(x(X, t), t)`
from the Lagrangian determinant transport relation `ρ(x(X, s), s) = ρ₀(X) / det F(X, s)`. -/
theorem continuity_eq_of_flowMap_density
    {x : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hx_c2 : ContDiffAt ℝ 2 (Function.uncurry x) (X, t))
    (hflow : ∀ᶠ p in 𝓝 (X, t), deriv (fun s ↦ x p.1 s) p.2 = u (x p.1 p.2) p.2)
    (hu_diff : DifferentiableAt ℝ (fun y ↦ u y t) (x X t))
    (hdet : (deformationGradient x X t).det ≠ 0)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (x X t, t))
    (hρ_eq : ∀ᶠ s in 𝓝 t, ρ (x X s) s = ρ₀ X / (deformationGradient x X s).det) :
    deriv (fun s ↦ ρ (x X t) s) t +
      euclideanDiv (fun y ↦ ρ y t • u y t) (x X t) = 0 := by
  have hmat := material_deriv_density_eq_neg_mul_euclideanDiv hx_c2 hflow hu_diff hdet hρ_diff
    hρ_eq
  have hleib := euclideanDiv_smul (differentiableAt_space_of_uncurry hρ_diff) hu_diff
  rw [real_inner_comm] at hleib
  linarith

end MassConservationAndContinuityDerivation

/-! ### 4. Intended-Domain Non-Vacuity Witness: Compressible Gaussian Dilation Flow -/

section NonVacuityWitness

variable {d : ℕ}

/-- Concrete `d`-dimensional dilating Lagrangian flow map `x(X, t) = exp(α t) • X`. -/
noncomputable def dilatingFlowMap (α : ℝ) (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Real.exp (α * t) • X

/-- Concrete linear Eulerian velocity field `u(y, t) = α • y` generating `dilatingFlowMap α`. -/
def dilatingVelocity (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ α • y

/-- Standard unnormalized Gaussian initial density `ρ₀(X) = exp(-‖X‖² / 2)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianInitialDensity (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖X‖ ^ 2 / 2)

/-- Eulerian Gaussian density `ρ(y, t) = exp(-‖exp(-α t) • y‖² / 2) / exp(d α t)` transported
along `dilatingFlowMap α`. -/
noncomputable def dilatingGaussianDensity (α : ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  gaussianInitialDensity (Real.exp (-α * t) • y) / Real.exp ((d : ℝ) * α * t)

/-- `dilatingFlowMap α` is a genuine `IsFlowMap` for `dilatingVelocity α` on all of
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem isFlowMap_dilatingFlowMap (α : ℝ) :
    IsFlowMap (Set.univ : Set (EuclideanSpace ℝ (Fin d))) Set.univ
      (dilatingFlowMap α) (dilatingVelocity α) := by
  refine ⟨fun X _ ↦ by simp [dilatingFlowMap], fun X _ t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul α).exp
  simpa [dilatingFlowMap, dilatingVelocity, smul_smul, mul_comm] using hexp.smul_const X

/-- Deformation gradient of `dilatingFlowMap α`: `F(X, t) = exp(α t) • 1`. -/
theorem deformationGradient_dilatingFlowMap (α : ℝ) (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deformationGradient (dilatingFlowMap α) X t =
      Real.exp (α * t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hf : fderiv ℝ (fun Y : EuclideanSpace ℝ (Fin d) ↦ dilatingFlowMap α Y t) X =
      Real.exp (α * t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    change fderiv ℝ (Real.exp (α * t) • (fun Y : EuclideanSpace ℝ (Fin d) ↦ Y)) X = _
    rw [congrFun (fderiv_const_smul_field (Real.exp (α * t))) X, Pi.smul_apply, fderiv_fun_id]
  have hlin : (fderiv ℝ (fun Y : EuclideanSpace ℝ (Fin d) ↦ dilatingFlowMap α Y t) X).toLinearMap =
      Real.exp (α * t) • LinearMap.id := by
    rw [hf]
    rfl
  rw [deformationGradient_def, hlin, map_smul, LinearMap.toMatrix_id]

/-- Exact Jacobian determinant `det F(X, t) = exp(d α t)` of `dilatingFlowMap α`. -/
theorem det_deformationGradient_dilatingFlowMap (α : ℝ) (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (deformationGradient (dilatingFlowMap α) X t).det = Real.exp ((d : ℝ) * α * t) := by
  rw [deformationGradient_dilatingFlowMap, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, ← Real.exp_nat_mul, mul_assoc]

/-- Strict positivity `0 < det F(X, t)` for `dilatingFlowMap α`. -/
theorem det_deformationGradient_dilatingFlowMap_pos (α : ℝ) (X : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    0 < (deformationGradient (dilatingFlowMap α) X t).det := by
  rw [det_deformationGradient_dilatingFlowMap]
  exact Real.exp_pos _

/-- Exact Lagrangian--Eulerian density relation
`ρ(x(X, t), t) = ρ₀(X) / det F(X, t)` for the dilating Gaussian flow. -/
theorem dilatingGaussianDensity_flowMap_eq (α : ℝ) (X : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dilatingGaussianDensity α (dilatingFlowMap α X t) t =
      gaussianInitialDensity X / (deformationGradient (dilatingFlowMap α) X t).det := by
  have hcancel : Real.exp (-α * t) • Real.exp (α * t) • X = X := by
    rw [smul_smul, ← Real.exp_add]
    have hz : -α * t + α * t = 0 := by ring
    rw [hz, Real.exp_zero, one_smul]
  rw [dilatingGaussianDensity, dilatingFlowMap, hcancel, det_deformationGradient_dilatingFlowMap]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`, `α ≠ 0`): the dilating
Gaussian flow simultaneously satisfies `IsFlowMap`, nontrivial positive Jacobian determinant
`det F(X, 1) = exp(d α) ≠ 1`, the Lagrangian density transport formula, positive-mass integral
conservation on the unit cube `[-1, 1]^d`, and `IsClassicalContinuitySolution` on all of
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem nonvacuity_dilatingGaussianFlow (hd : 1 ≤ d) {α : ℝ} (hα : α ≠ 0) :
    IsFlowMap (Set.univ : Set (EuclideanSpace ℝ (Fin d))) Set.univ
        (dilatingFlowMap α) (dilatingVelocity α) ∧
      (∀ (X : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        (deformationGradient (dilatingFlowMap α) X t).det = Real.exp ((d : ℝ) * α * t) ∧
          0 < (deformationGradient (dilatingFlowMap α) X t).det) ∧
      (∀ X : EuclideanSpace ℝ (Fin d),
        (deformationGradient (dilatingFlowMap α) X 1).det ≠ 1) ∧
      (∀ (X : EuclideanSpace ℝ (Fin d)) (t : ℝ),
        dilatingGaussianDensity α (dilatingFlowMap α X t) t =
          gaussianInitialDensity X / (deformationGradient (dilatingFlowMap α) X t).det) ∧
      (∀ t : ℝ,
        ∫ y in (fun X : EuclideanSpace ℝ (Fin d) ↦ dilatingFlowMap α X t) ''
            euclideanBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1),
          dilatingGaussianDensity α y t =
        ∫ X in euclideanBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1), gaussianInitialDensity X) ∧
      (0 < ∫ X in euclideanBox (fun _ : Fin d ↦ -1) (fun _ ↦ 1), gaussianInitialDensity X) ∧
      IsClassicalContinuitySolution (Set.univ : Set (EuclideanSpace ℝ (Fin d))) Set.univ
        (dilatingGaussianDensity α) (dilatingVelocity α) := by
  have hflowMap := isFlowMap_dilatingFlowMap (d := d) α
  have hx_smooth : ContDiff ℝ ∞ (Function.uncurry (dilatingFlowMap (d := d) α)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul contDiff_fst
  have hρ_smooth : ContDiff ℝ ∞ (Function.uncurry (dilatingGaussianDensity (d := d) α)) := by
    have hpull : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (-α * p.2) • p.1) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul contDiff_fst
    have hnum : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          gaussianInitialDensity (Real.exp (-α * p.2) • p.1)) :=
      Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).comp hpull).neg.div_const 2)
    have hden : ContDiff ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp ((d : ℝ) * α * p.2)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
    exact hnum.div hden fun p ↦ (Real.exp_pos _).ne'
  refine ⟨hflowMap,
    fun X t ↦ ⟨det_deformationGradient_dilatingFlowMap α X t,
      det_deformationGradient_dilatingFlowMap_pos α X t⟩,
    fun X ↦ ?_,
    dilatingGaussianDensity_flowMap_eq α,
    fun t ↦ ?_,
    ?_,
    ?_⟩
  · rw [det_deformationGradient_dilatingFlowMap, mul_one, Ne, Real.exp_eq_one_iff]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
    exact mul_ne_zero hd0 hα
  · refine integral_image_flowMap_density_eq (measurableSet_euclideanBox _ _)
      (fun X _ ↦ ?_) (fun X₁ _ X₂ _ h ↦ ?_)
      (fun X _ ↦ det_deformationGradient_dilatingFlowMap_pos α X t)
      (fun X _ ↦ dilatingGaussianDensity_flowMap_eq α X t)
    · have hdX : DifferentiableAt ℝ (fun Y ↦ dilatingFlowMap α Y t) X := by
        change DifferentiableAt ℝ (Function.uncurry (dilatingFlowMap α) ∘ fun Y ↦ (Y, t)) X
        exact (hx_smooth.differentiable (by simp) (X, t)).comp X
          (differentiableAt_fun_id.prodMk (differentiableAt_const t))
      exact hdX.hasFDerivAt.hasFDerivWithinAt
    · exact smul_right_injective _ (Real.exp_pos (α * t)).ne' h
  · let a : Fin d → ℝ := fun _ ↦ -1
    let b : Fin d → ℝ := fun _ ↦ 1
    have hcont_g : Continuous (gaussianInitialDensity (d := d)) :=
      Real.continuous_exp.comp (((contDiff_norm_sq ℝ (n := 1)).continuous).neg.div_const 2)
    have hint_g : IntegrableOn gaussianInitialDensity (euclideanBox a b) volume :=
      hcont_g.continuousOn.integrableOn_compact (isCompact_euclideanBox a b)
    have hg_pos : ∀ X : EuclideanSpace ℝ (Fin d), 0 < gaussianInitialDensity X :=
      fun _ ↦ Real.exp_pos _
    have hvol_pos : 0 < volume (euclideanBox a b) := by
      rw [volume_euclideanBox, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro _ _
      refine (ENNReal.ofReal_pos.mpr ?_).ne'
      norm_num [a, b]
    change 0 < ∫ X in euclideanBox a b, gaussianInitialDensity X
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun X ↦ (hg_pos X).le) hint_g]
    have hsupp : Function.support (gaussianInitialDensity (d := d)) = Set.univ :=
      Set.eq_univ_of_forall fun X ↦ (hg_pos X).ne'
    simpa [hsupp] using hvol_pos
  · rw [isClassicalContinuitySolution_iff]
    intro y _ t _
    let X : EuclideanSpace ℝ (Fin d) := Real.exp (-α * t) • y
    have hyX : dilatingFlowMap α X t = y := by
      simp only [dilatingFlowMap, X, smul_smul, ← Real.exp_add]
      have hz : α * t + -α * t = 0 := by ring
      rw [hz, Real.exp_zero, one_smul]
    have hc2 : ContDiffAt ℝ 2 (Function.uncurry (dilatingFlowMap (d := d) α)) (X, t) :=
      (hx_smooth.of_le (by simp)).contDiffAt
    have hfl : ∀ᶠ p in 𝓝 (X, t),
        deriv (fun s ↦ dilatingFlowMap α p.1 s) p.2 =
          dilatingVelocity α (dilatingFlowMap α p.1 p.2) p.2 :=
      Eventually.of_forall fun p ↦ (hflowMap.2 p.1 (mem_univ _) p.2 (mem_univ _)).deriv
    have hu_d : DifferentiableAt ℝ (fun z ↦ dilatingVelocity α z t) (dilatingFlowMap α X t) :=
      differentiableAt_fun_id.const_smul α
    have hρ_d : DifferentiableAt ℝ (Function.uncurry (dilatingGaussianDensity (d := d) α))
        (dilatingFlowMap α X t, t) :=
      hρ_smooth.differentiable (by simp) _
    have hcont_at := continuity_eq_of_flowMap_density hc2 hfl hu_d
      (det_deformationGradient_dilatingFlowMap_pos α X t).ne' hρ_d
      (Eventually.of_forall fun s ↦ dilatingGaussianDensity_flowMap_eq α X s)
    rwa [hyX] at hcont_at

end NonVacuityWitness

end Papers.arxiv_2607_07919
