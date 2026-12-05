module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.SpectralEntropy
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2602_01136.FeedforwardJacobian
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Matrix Stability Summary, NTK Spectrum, and Global Stability Index

This module formalizes the parameter-space derivatives, empirical NTK Gram matrix and its
singular-value spectrum, single-example loss Hessian, matrix stability summary, unified operator
family, and global matrix stability index for feedforward neural networks, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2602_01136.ofParameters` and `Papers.arxiv_2602_01136.toParameters` —
  Euclidean coordinate representation of `MLPSpec.Parameters` via `MLPSpec.parameterEquiv`,
  joint parameter–input `C^n` smoothness, and pointwise parameter differentiability.
* `Papers.arxiv_2602_01136.paramJacobian`,
  `Papers.arxiv_2602_01136.stackedParamJacobian`, and `Papers.arxiv_2602_01136.ntkGram` —
  the parameter Jacobian, row-stacked Jacobian `G_\theta`, and empirical NTK Gram matrix
  `K_\theta = G_\theta G_\theta^\top`, with exact spectrum correspondences and operator-norm bounds.
* `Papers.arxiv_2602_01136.exampleLossParam` and `Papers.arxiv_2602_01136.lossHessian` —
  single-example parameter loss and parameter Hessian `H_\theta(x, y)`, with symmetry, `C^2`
  continuity, and a second-order chain-rule operator-norm bound (`l2_opNorm_lossHessian_le`).
* `Papers.arxiv_2602_01136.singularSqMeasure`,
  `Papers.arxiv_2602_01136.MatrixStabilitySummary`, and
  `Papers.arxiv_2602_01136.matrixStabilitySummary` — squared-singular-value empirical measures
  and the matrix stability summary collecting spectral measures and `Matrix.nuclearSpectralEntropy`.
* `Papers.arxiv_2602_01136.UnifiedOperatorFamily`,
  `Papers.arxiv_2602_01136.unifiedOperatorFamily`,
  `Papers.arxiv_2602_01136.symmMaxEigenvalue`,
  `Papers.arxiv_2602_01136.pointwiseStabilityScale`,
  `Papers.arxiv_2602_01136.globalStabilityIndexENN`, and
  `Papers.arxiv_2602_01136.globalStabilityIndex` — unified operator family, largest symmetric
  eigenvalue, and global stability index over `\mathrm{supp}(\mu \otimes \nu)`.

## Source correspondence

Corresponds to the end of Section 2 (`\eqref{eq:ntk-def}`, `\eqref{eq:hessian-def}`,
`\eqref{eq:spectral-entropy1}`), Section 3 (`\label{sec:framework}`, `\eqref{eq:sc-def}`, Matrix
stability profile, Proposition (NTK spectrum)), and
Section 4.1 (`\label{subsec:unified-family}`, `\eqref{eq:unified-operator-family}`,
`\eqref{eq:global-index}`) of `preprint.tex` (`arXiv:2602.01136v1`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Euclidean parameter coordinates and joint parameter/input smoothness -/

/-- Euclidean coordinate vector representing affine MLP parameters `θ : A.Parameters`. -/
noncomputable def ofParameters {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) :
    EuclideanSpace ℝ A.ParameterIndex := WithLp.toLp 2 (A.parameterEquiv.symm θ)

/-- Definitional equation for `ofParameters`. -/
theorem ofParameters_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) :
    ofParameters A θ = WithLp.toLp 2 (A.parameterEquiv.symm θ) := rfl

/-- Affine MLP parameters reconstructed from a Euclidean coordinate vector `η`. -/
noncomputable def toParameters {L : ℕ} (A : MLPSpec ℝ L)
    (η : EuclideanSpace ℝ A.ParameterIndex) : A.Parameters := A.parameterEquiv η.ofLp

/-- Definitional equation for `toParameters`. -/
theorem toParameters_def {L : ℕ} (A : MLPSpec ℝ L) (η : EuclideanSpace ℝ A.ParameterIndex) :
    toParameters A η = A.parameterEquiv η.ofLp := rfl

/-- Roundtrip identity `toParameters A (ofParameters A θ) = θ`. -/
@[simp] theorem toParameters_ofParameters {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) :
    toParameters A (ofParameters A θ) = θ := by simp [toParameters, ofParameters]

/-- Roundtrip identity `ofParameters A (toParameters A η) = η`. -/
@[simp] theorem ofParameters_toParameters {L : ℕ} (A : MLPSpec ℝ L)
    (η : EuclideanSpace ℝ A.ParameterIndex) :
    ofParameters A (toParameters A η) = η := by ext p; simp [toParameters, ofParameters]

/-- `ofParameters A` is injective. -/
theorem ofParameters_injective {L : ℕ} (A : MLPSpec ℝ L) : Function.Injective (ofParameters A) :=
  fun _ _ h ↦ by simpa using congrArg (toParameters A) h

/-- `toParameters A` is injective. -/
theorem toParameters_injective {L : ℕ} (A : MLPSpec ℝ L) : Function.Injective (toParameters A) :=
  fun _ _ h ↦ by simpa using congrArg (ofParameters A) h

/-- Weight-matrix entry of `toParameters A η` read from Euclidean coordinates. -/
@[simp] theorem toParameters_apply_fst {L : ℕ} (A : MLPSpec ℝ L)
    (η : EuclideanSpace ℝ A.ParameterIndex) (i : Fin L) (o : Fin (A.width i.succ))
    (j : Fin (A.width i.castSucc)) :
    (toParameters A η i).1 o j = η ⟨i, .inl (o, j)⟩ := by simp [toParameters]

/-- Bias entry of `toParameters A η` read from Euclidean coordinates. -/
@[simp] theorem toParameters_apply_snd {L : ℕ} (A : MLPSpec ℝ L)
    (η : EuclideanSpace ℝ A.ParameterIndex) (i : Fin L) (o : Fin (A.width i.succ)) :
    (toParameters A η i).2 o = η ⟨i, .inr o⟩ := by simp [toParameters]

/-- Weight-matrix coordinate of `ofParameters A θ`. -/
@[simp] theorem ofParameters_apply_inl {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) (j : Fin (A.width i.castSucc)) :
    ofParameters A θ ⟨i, .inl (o, j)⟩ = (θ i).1 o j := by simp [ofParameters]

/-- Bias coordinate of `ofParameters A θ`. -/
@[simp] theorem ofParameters_apply_inr {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin L)
    (o : Fin (A.width i.succ)) :
    ofParameters A θ ⟨i, .inr o⟩ = (θ i).2 o := by simp [ofParameters]

private theorem contDiff_layerActivation_of_contDiff {L : ℕ} (A : MLPSpec ℝ L)
    {n : WithTop ℕ∞} (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (A.layerActivation i) := by
  by_cases hlt : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hlt]; exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact contDiff_id

private theorem preActivation_toParameters_apply {L : ℕ} (A : MLPSpec ℝ L)
    (η : EuclideanSpace ℝ A.ParameterIndex) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (i : Fin L) (o : Fin (A.width i.succ)) :
    preActivation A (toParameters A η) x i o =
      (∑ j : Fin (A.width i.castSucc),
        η ⟨i, .inl (o, j)⟩ * evalPrefixEuclidean A (toParameters A η) i.castSucc x j) +
      η ⟨i, .inr o⟩ := by
  simp [preActivation_apply, Matrix.mulVec, dotProduct]

/-- Joint `C^n` smoothness of `evalPrefixEuclidean` in `(η, x)` whenever all hidden activations
are `C^n`. -/
theorem contDiff_evalPrefixEuclidean_param_prod {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) (k : Fin (L + 1)) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
      evalPrefixEuclidean A (toParameters A p.1) k p.2) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) 0 p.2) = Prod.snd :=
      funext fun p ↦ evalPrefixEuclidean_zero A (toParameters A p.1) p.2
    rw [h0]; exact contDiff_snd
  | succ i ih =>
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (A.width i.succ) ↦ ℝ)
    let projP (idx) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : A.ParameterIndex ↦ ℝ) idx
    let projH (j) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.castSucc) ↦ ℝ) j
    have hpre : ∀ o : Fin (A.width i.succ),
        ContDiff ℝ n (fun p : EuclideanSpace ℝ A.ParameterIndex ×
            EuclideanSpace ℝ (Fin (A.width 0)) ↦
          preActivation A (toParameters A p.1) p.2 i o) := fun o ↦ by
      have heq : (fun p : EuclideanSpace ℝ A.ParameterIndex ×
            EuclideanSpace ℝ (Fin (A.width 0)) ↦
          preActivation A (toParameters A p.1) p.2 i o) = fun p ↦
            (∑ j : Fin (A.width i.castSucc),
              projP ⟨i, .inl (o, j)⟩ p.1 *
                projH j (evalPrefixEuclidean A (toParameters A p.1) i.castSucc p.2)) +
            projP ⟨i, .inr o⟩ p.1 :=
        funext fun p ↦ preActivation_toParameters_apply A p.1 p.2 i o
      rw [heq]
      refine (ContDiff.sum fun j _ ↦ ?_).add ((projP ⟨i, .inr o⟩).contDiff.comp contDiff_fst)
      exact ((projP ⟨i, .inl (o, j)⟩).contDiff.comp contDiff_fst).mul ((projH j).contDiff.comp ih)
    have hcomp := e.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun o ↦ (contDiff_layerActivation_of_contDiff A hact i).comp (hpre o))
    have heq : (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) i.succ p.2) = fun p ↦
          e.symm (fun o ↦ A.layerActivation i (preActivation A (toParameters A p.1) p.2 i o)) :=
      funext fun p ↦ evalPrefixEuclidean_succ A (toParameters A p.1) p.2 i
    rwa [heq]

/-- Joint `C^n` smoothness of `mlpEuclidean` in `(η, x)` whenever hidden activations are `C^n`. -/
theorem contDiff_mlpEuclidean_param_prod {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) ↦
      mlpEuclidean A (toParameters A p.1) p.2) := by
  simpa [mlpEuclidean_def] using contDiff_evalPrefixEuclidean_param_prod A hact (Fin.last L)

/-- `C^n` smoothness of `η ↦ mlpEuclidean A (toParameters A η) x` when hidden activations are
`C^n`. -/
theorem contDiff_mlpEuclidean_param {L : ℕ} (A : MLPSpec ℝ L) {n : WithTop ℕ∞}
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ContDiff ℝ n (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      mlpEuclidean A (toParameters A η) x) :=
  (contDiff_mlpEuclidean_param_prod A hact).comp (contDiff_id.prodMk contDiff_const)

/-- Pointwise parameter differentiability of `evalPrefixEuclidean` at `ofParameters A θ`. -/
theorem differentiableAt_evalPrefixEuclidean_param_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin (L + 1))
    (hact : ∀ i : Fin L, i.castSucc < k →
      ∀ o, DifferentiableAt ℝ (A.layerActivation i) (preActivation A θ x i o)) :
    DifferentiableAt ℝ (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      evalPrefixEuclidean A (toParameters A η) k x) (ofParameters A θ) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
        evalPrefixEuclidean A (toParameters A η) 0 x) = fun _ ↦ x :=
      funext fun η ↦ evalPrefixEuclidean_zero A (toParameters A η) x
    rw [h0]; exact differentiableAt_const x
  | succ i ih =>
    have hprev := ih fun j hj ↦ hact j (hj.trans Fin.castSucc_lt_succ)
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (A.width i.succ) ↦ ℝ)
    let projP (idx) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : A.ParameterIndex ↦ ℝ) idx
    let projH (j) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.castSucc) ↦ ℝ) j
    have hpre : ∀ o : Fin (A.width i.succ),
        DifferentiableAt ℝ (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
          preActivation A (toParameters A η) x i o) (ofParameters A θ) := fun o ↦ by
      have heq : (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
          preActivation A (toParameters A η) x i o) = fun η ↦
            (∑ j : Fin (A.width i.castSucc), projP ⟨i, .inl (o, j)⟩ η *
              projH j (evalPrefixEuclidean A (toParameters A η) i.castSucc x)) +
            projP ⟨i, .inr o⟩ η :=
        funext fun η ↦ preActivation_toParameters_apply A η x i o
      rw [heq]
      refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).add (projP ⟨i, .inr o⟩).differentiableAt
      exact (projP ⟨i, .inl (o, j)⟩).differentiableAt.mul
        ((projH j).differentiableAt.comp (ofParameters A θ) hprev)
    have hpi : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
        fun o : Fin (A.width i.succ) ↦
          A.layerActivation i (preActivation A (toParameters A η) x i o)) (ofParameters A θ) :=
      differentiableAt_pi.mpr fun o ↦ by
        have hσ : DifferentiableAt ℝ (A.layerActivation i)
            (preActivation A (toParameters A (ofParameters A θ)) x i o) := by
          rw [toParameters_ofParameters]; exact hact i Fin.castSucc_lt_succ o
        exact hσ.comp (ofParameters A θ) (hpre o)
    have hcomp := e.symm.toContinuousLinearMap.differentiableAt.comp (ofParameters A θ) hpi
    have heq : (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
        evalPrefixEuclidean A (toParameters A η) i.succ x) =
        fun η ↦ e.symm (fun o ↦ A.layerActivation i (preActivation A (toParameters A η) x i o)) :=
      funext fun η ↦ evalPrefixEuclidean_succ A (toParameters A η) x i
    rwa [heq]

/-- Pointwise parameter differentiability of `mlpEuclidean` at `ofParameters A θ` when hidden
activations are differentiable at pre-activations. -/
theorem differentiableAt_mlpEuclidean_param_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    DifferentiableAt ℝ
      (fun η : EuclideanSpace ℝ A.ParameterIndex ↦ mlpEuclidean A (toParameters A η) x)
      (ofParameters A θ) := by
  have hpref : ∀ i : Fin L, i.castSucc < Fin.last L →
      ∀ o, DifferentiableAt ℝ (A.layerActivation i) (preActivation A θ x i o) := fun i _ o ↦ by
    by_cases hlt : i.val + 1 < L
    · rw [A.layerActivation_of_lt i hlt]; exact hact i hlt o
    · rw [A.layerActivation_of_val_add_one_eq i (by omega)]; exact differentiableAt_id
  simpa [mlpEuclidean_def] using
    differentiableAt_evalPrefixEuclidean_param_of_differentiableAt A θ x (Fin.last L) hpref

/-! ### Parameter Jacobian and empirical NTK Gram matrix -/

/-- The parameter Jacobian matrix `\nabla_\theta f_\theta(x)` obtained from the Fréchet
derivative of `η ↦ mlpEuclidean A (toParameters A η) x` at `ofParameters A θ` in the standard
orthonormal bases. -/
noncomputable def paramJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Matrix (Fin (A.width (Fin.last L))) A.ParameterIndex ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (A.width (Fin.last L))) ℝ).toBasis
    (fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)).toLinearMap

/-- Defining equation for `paramJacobian`. -/
theorem paramJacobian_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    paramJacobian A θ x =
      LinearMap.toMatrix (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (A.width (Fin.last L))) ℝ).toBasis
        (fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x)
          (ofParameters A θ)).toLinearMap := rfl

/-- Entrywise formula for `paramJacobian` along standard basis vectors in parameter space. -/
theorem paramJacobian_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin (A.width (Fin.last L)))
    (p : A.ParameterIndex) :
    paramJacobian A θ x i p =
      fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)
        (EuclideanSpace.single p 1) i := by
  rw [paramJacobian_def, LinearMap.toMatrix_apply]; simp

/-- `Matrix.toEuclideanLin` sends `paramJacobian A θ x` to the parameter Fréchet derivative. -/
@[simp] theorem toEuclideanLin_paramJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (paramJacobian A θ x).toEuclideanLin =
      (fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, paramJacobian_def, Matrix.toLin_toMatrix]

/-- Continuous linear map induced by `paramJacobian A θ x`. -/
theorem toContinuousLinearMap_toEuclideanLin_paramJacobian {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (paramJacobian A θ x).toEuclideanLin.toContinuousLinearMap =
      fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ) :=
  ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (toEuclideanLin_paramJacobian A θ x) v

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm of `paramJacobian A θ x`. -/
@[simp] theorem l2_opNorm_paramJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ‖paramJacobian A θ x‖ =
      ‖fderiv ℝ (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)‖ := by
  rw [Matrix.l2_opNorm_def]
  exact congrArg norm (toContinuousLinearMap_toEuclideanLin_paramJacobian A θ x)

/-- Under `C^1` hidden activations, `x ↦ paramJacobian A θ x` is continuous. -/
theorem continuous_paramJacobian_of_contDiff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 1 (A.activation j)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ paramJacobian A θ x) := by
  let F : EuclideanSpace ℝ A.ParameterIndex × EuclideanSpace ℝ (Fin (A.width 0)) →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
    fun q ↦ mlpEuclidean A (toParameters A q.1) q.2
  have hF : ContDiff ℝ 1 F := contDiff_mlpEuclidean_param_prod A hact
  have hF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  refine continuous_pi fun i ↦ continuous_pi fun p ↦ ?_
  have heq : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ paramJacobian A θ x i p) =
      fun x ↦ fderiv ℝ F (ofParameters A θ, x) (EuclideanSpace.single p 1, 0) i := by
    ext x; rw [paramJacobian_apply]
    have hdiff : DifferentiableAt ℝ F (ofParameters A θ, x) :=
      (hF.differentiable one_ne_zero) (ofParameters A θ, x)
    have hcomp := hdiff.hasFDerivAt.comp (ofParameters A θ)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (ofParameters A θ) x)
    change fderiv ℝ (F ∘ fun e ↦ (e, x)) (ofParameters A θ) (EuclideanSpace.single p 1) i = _
    rw [hcomp.fderiv]; rfl
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (A.width (Fin.last L))))
      (EuclideanSpace.single p 1, 0)).continuous.comp
      (hF_cont.comp (continuous_const.prodMk continuous_id)))

/-- Row-stacked parameter Jacobian matrix `G_\theta` across a sample `xs`. -/
noncomputable def stackedParamJacobian {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    Matrix (Fin N) (Fin (A.width (Fin.last L)) × A.ParameterIndex) ℝ :=
  Matrix.of fun i cp ↦ paramJacobian A θ (xs i) cp.1 cp.2

/-- Definitional equation for `stackedParamJacobian`. -/
theorem stackedParamJacobian_def {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    stackedParamJacobian A θ xs = Matrix.of fun i cp ↦ paramJacobian A θ (xs i) cp.1 cp.2 := rfl

/-- Entrywise evaluation of `stackedParamJacobian`. -/
@[simp] theorem stackedParamJacobian_apply {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin N)
    (cp : Fin (A.width (Fin.last L)) × A.ParameterIndex) :
    stackedParamJacobian A θ xs i cp = paramJacobian A θ (xs i) cp.1 cp.2 := rfl

/-- Empirical NTK Gram matrix `K_\theta` on `xs`. -/
noncomputable def ntkGram {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (paramJacobian A θ (xs i) * (paramJacobian A θ (xs j))ᵀ).trace

/-- Definitional equation for `ntkGram`. -/
theorem ntkGram_def {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    ntkGram A θ xs =
      Matrix.of fun i j ↦ (paramJacobian A θ (xs i) * (paramJacobian A θ (xs j))ᵀ).trace := rfl

/-- Entrywise evaluation of `ntkGram`. -/
@[simp] theorem ntkGram_apply {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (i j : Fin N) :
    ntkGram A θ xs i j = (paramJacobian A θ (xs i) * (paramJacobian A θ (xs j))ᵀ).trace := rfl

open scoped Matrix.Norms.Frobenius in
/-- Each entry of `ntkGram A θ xs` equals the Frobenius inner product of the parameter
Jacobians at `xs i` and `xs j`. -/
theorem ntkGram_apply_eq_frobenius_inner {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (i j : Fin N) :
    ntkGram A θ xs i j = ⟪paramJacobian A θ (xs i), paramJacobian A θ (xs j)⟫_ℝ := by
  rw [ntkGram_apply, Matrix.trace_mul_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_comm]

/-- Gram factorization `K_\theta = G_\theta G_\theta^\top`. -/
theorem ntkGram_eq_stackedParamJacobian_mul_transpose {L N : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    ntkGram A θ xs = stackedParamJacobian A θ xs * (stackedParamJacobian A θ xs)ᵀ := by
  ext i j; rw [ntkGram_apply, Matrix.mul_apply, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    stackedParamJacobian_apply, Fintype.sum_prod_type]

/-- `ntkGram A θ xs` is symmetric. -/
theorem ntkGram_isSymm {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) : (ntkGram A θ xs).IsSymm := by
  rw [ntkGram_eq_stackedParamJacobian_mul_transpose, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `ntkGram A θ xs` is Hermitian. -/
theorem ntkGram_isHermitian {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) : (ntkGram A θ xs).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (ntkGram_isSymm A θ xs)

/-- `ntkGram A θ xs` is positive semidefinite. -/
theorem ntkGram_posSemidef {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) : (ntkGram A θ xs).PosSemidef := by
  rw [ntkGram_eq_stackedParamJacobian_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Under `C^1` hidden activations, `xs ↦ ntkGram A θ xs` is continuous. -/
theorem continuous_ntkGram_of_contDiff {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 1 (A.activation j)) :
    Continuous (fun xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0)) ↦ ntkGram A θ xs) := by
  have hpj := continuous_paramJacobian_of_contDiff A θ hact
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact ((hpj.comp (continuous_apply i)).matrix_mul
    ((hpj.comp (continuous_apply j)).matrix_transpose)).matrix_trace

/-- **NTK spectrum (sorted eigenvalues)**: the `i`-th decreasing eigenvalue of `K_\theta` equals
the squared `i`-th singular value of `G_\theta` for `i < min N (C * p)`, and `0` above. -/
theorem ntkGram_eigenvalues₀_eq_sq_singularValuesFin {L N : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin N) :
    (ntkGram_isHermitian A θ xs).eigenvalues₀ ⟨i.val, by simp⟩ =
      if h : (i : ℕ) < min N (Fintype.card (Fin (A.width (Fin.last L)) × A.ParameterIndex))
      then (stackedParamJacobian A θ xs).singularValuesFin
        ⟨i.val, by simpa only [Fintype.card_fin] using h⟩ ^ 2
      else 0 := by
  classical
  let G := stackedParamJacobian A θ xs
  let T : EuclideanSpace ℝ (Fin (A.width (Fin.last L)) × A.ParameterIndex) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin N) := G.toEuclideanLin
  have hK : ntkGram A θ xs = G * Gᴴ := by
    rw [ntkGram_eq_stackedParamJacobian_mul_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsymm : (ntkGram A θ xs).toEuclideanLin = T ∘ₗ LinearMap.adjoint T := by
    rw [hK, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; simp [T, Matrix.toEuclideanLin]
  have heig : (ntkGram_isHermitian A θ xs).eigenvalues₀ ⟨i.val, by simp⟩ =
      T.singularValues (i : ℕ) ^ 2 := by
    have hcongr := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hsymm
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (ntkGram_isHermitian A θ xs))
      T.isSymmetric_self_comp_adjoint finrank_euclideanSpace) ⟨i.val, by simp⟩
    exact hcongr.trans (T.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin N)) (i := i.val) (by simp)).symm
  rw [heig]; split_ifs with h
  · rw [Matrix.singularValuesFin_apply G ⟨i.val, by simpa only [Fintype.card_fin] using h⟩]
  · have hge : Fintype.card (Fin (A.width (Fin.last L)) × A.ParameterIndex) ≤ (i : ℕ) := by
      have hi : (i : ℕ) < N := i.isLt; omega
    rw [T.singularValues_of_finrank_le (by simpa [finrank_euclideanSpace] using hge),
      zero_pow two_ne_zero]

/-- **NTK spectrum (positive multiset equality)**: the nonzero eigenvalues of `K_\theta`, counted
with multiplicity, equal the squared nonzero singular values of `G_\theta`. -/
theorem ntkGram_filter_map_eigenvalues_eq_sq_singularValuesFin {L N : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    (Finset.univ.val.map (ntkGram_isHermitian A θ xs).eigenvalues).filter (0 < ·) =
      (Finset.univ.val.map
        fun k ↦ (stackedParamJacobian A θ xs).singularValuesFin k ^ 2).filter (0 < ·) := by
  classical
  let hK := ntkGram_isHermitian A θ xs
  let e' := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  have h1 : Finset.univ.val.map hK.eigenvalues = Finset.univ.val.map hK.eigenvalues₀ := by
    have hfun : (fun j ↦ hK.eigenvalues (e' j)) = hK.eigenvalues₀ :=
      funext fun j ↦ hK.eigenvalues_apply_equivOfCardEq j
    have hσ : (Finset.univ : Finset (Fin (Fintype.card (Fin N)))).val.map e' =
        (Finset.univ : Finset (Fin N)).val := by simp
    rw [← hfun]; change _ = Multiset.map (hK.eigenvalues ∘ e') _; rw [← Multiset.map_map, hσ]
  have h2 : Finset.univ.val.map hK.eigenvalues₀ =
      Finset.univ.val.map (fun i : Fin N ↦ hK.eigenvalues₀ ⟨i.val, by simp⟩) := by
    have hσ : (Finset.univ : Finset (Fin N)).val.map e.symm =
        (Finset.univ : Finset (Fin (Fintype.card (Fin N)))).val := by simp
    rw [← hσ, Multiset.map_map]; rfl
  rw [h1, h2]
  refine Multiset.ext.mpr fun r ↦ ?_
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with hr
  · rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def]
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.val, by
        have heq : hK.eigenvalues₀ ⟨i.val, by simp⟩ = r := (Finset.mem_filter.mp hi).2.symm
        rw [ntkGram_eigenvalues₀_eq_sq_singularValuesFin] at heq
        by_contra hnot
        have hlt : ¬ (i : ℕ) <
            min N (Fintype.card (Fin (A.width (Fin.last L)) × A.ParameterIndex)) := by
          simpa only [Fintype.card_fin] using hnot
        simp only [hlt, ↓reduceDIte] at heq; exact hr.ne heq⟩)
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have heq := hi.symm; rw [ntkGram_eigenvalues₀_eq_sq_singularValuesFin] at heq
      have hlt : (i : ℕ) <
          min N (Fintype.card (Fin (A.width (Fin.last L)) × A.ParameterIndex)) := by
        by_contra hnot; simp only [hnot, ↓reduceDIte] at heq; exact hr.ne heq
      simp only [hlt, ↓reduceDIte] at heq; exact heq.symm
    · have hkN : (k : ℕ) < Fintype.card (Fin N) := k.isLt.trans_le (min_le_left _ _)
      have hkN' : (k : ℕ) < N := by simpa only [Fintype.card_fin] using hkN
      refine ⟨⟨k.val, hkN'⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hKeq : hK.eigenvalues₀ ⟨k.val, hkN⟩ =
          (ntkGram_isHermitian A θ xs).eigenvalues₀
            ⟨(⟨k.val, hkN'⟩ : Fin N).val, by simpa only [Fintype.card_fin] using hkN'⟩ := rfl
      rw [hKeq, ntkGram_eigenvalues₀_eq_sq_singularValuesFin]
      have hlt : (k : ℕ) <
          min N (Fintype.card (Fin (A.width (Fin.last L)) × A.ParameterIndex)) := by
        simpa only [Fintype.card_fin] using k.isLt
      simp only [hlt, ↓reduceDIte]; exact hk
  · rfl

open scoped Matrix.Norms.L2Operator in
/-- `‖ntkGram A θ xs‖ ≤ ∑ i, ‖paramJacobian A θ (xs i)‖_F ^ 2`. -/
theorem l2_opNorm_ntkGram_le_sum_frobenius_sq {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) :
    ‖ntkGram A θ xs‖ ≤
      ∑ i : Fin N, (open scoped Matrix.Norms.Frobenius in ‖paramJacobian A θ (xs i)‖ ^ 2) := by
  let G := stackedParamJacobian A θ xs
  have hnorm : ‖ntkGram A θ xs‖ = ‖G‖ ^ 2 := by
    rw [ntkGram_eq_stackedParamJacobian_mul_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Gᴴ
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at h
  rw [hnorm]
  calc ‖G‖ ^ 2 ≤ ∑ k, G.singularValuesFin k ^ 2 := Matrix.l2_opNorm_sq_le_sum_sq_singularValuesFin G
    _ = ∑ i : Fin N, ∑ cp : Fin (A.width (Fin.last L)) × A.ParameterIndex, G i cp ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq G
    _ = ∑ i : Fin N, (open scoped Matrix.Norms.Frobenius in ‖paramJacobian A θ (xs i)‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Matrix.sum_sq_singularValuesFin_eq_frobenius_norm_sq,
          Matrix.sum_sq_singularValuesFin_eq_sum_norm_sq]
        simp [G, Fintype.sum_prod_type]

open scoped Matrix.Norms.L2Operator in
/-- Uniform `ℓ²` operator-norm bound on `ntkGram A θ xs` when `‖paramJacobian A θ (xs i)‖ ≤ B`. -/
theorem l2_opNorm_ntkGram_le_card_mul_min_mul_sq {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) {B : ℝ}
    (hB : ∀ i : Fin N, ‖paramJacobian A θ (xs i)‖ ≤ B) :
    ‖ntkGram A θ xs‖ ≤
      (N : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 := by
  refine (l2_opNorm_ntkGram_le_sum_frobenius_sq A θ xs).trans ?_
  have hterm : ∀ i : Fin N,
      (open scoped Matrix.Norms.Frobenius in ‖paramJacobian A θ (xs i)‖ ^ 2) ≤
        (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 := by
    intro i; rw [← Matrix.sum_sq_singularValuesFin_eq_frobenius_norm_sq]
    by_cases hmn : 0 < min (Fintype.card (Fin (A.width (Fin.last L))))
        (Fintype.card A.ParameterIndex)
    · have h0 := Matrix.singularValuesFin_zero_eq_l2_opNorm hmn (paramJacobian A θ (xs i))
      have hle : ∀ k, (paramJacobian A θ (xs i)).singularValuesFin k ^ 2 ≤ B ^ 2 := fun k ↦
        pow_le_pow_left₀ (Matrix.singularValuesFin_nonneg _ k)
          (((Matrix.singularValuesFin_antitone _ (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq
            h0).trans (hB i)) 2
      calc ∑ k, (paramJacobian A θ (xs i)).singularValuesFin k ^ 2
          ≤ ∑ _k : Fin (min (Fintype.card (Fin (A.width (Fin.last L))))
              (Fintype.card A.ParameterIndex)), B ^ 2 := Finset.sum_le_sum fun k _ ↦ hle k
        _ = (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    · have hzero : min (Fintype.card (Fin (A.width (Fin.last L))))
          (Fintype.card A.ParameterIndex) = 0 := Nat.eq_zero_of_not_pos hmn
      have : IsEmpty (Fin (min (Fintype.card (Fin (A.width (Fin.last L))))
          (Fintype.card A.ParameterIndex))) := by rw [hzero]; infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  calc ∑ i : Fin N, (open scoped Matrix.Norms.Frobenius in ‖paramJacobian A θ (xs i)‖ ^ 2)
      ≤ ∑ _i : Fin N, (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Scalar-output (`width (Fin.last L) = 1`) specialization: `‖K_\theta‖ ≤ N B^2`. -/
theorem l2_opNorm_ntkGram_le_card_mul_sq_of_width_one {L N : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0)))
    (hw : A.width (Fin.last L) = 1) {B : ℝ}
    (hB : ∀ i : Fin N, ‖paramJacobian A θ (xs i)‖ ≤ B) :
    ‖ntkGram A θ xs‖ ≤ (N : ℝ) * B ^ 2 := by
  refine (l2_opNorm_ntkGram_le_card_mul_min_mul_sq A θ xs hB).trans ?_
  have hmin : (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) ≤ 1 := by
    rw [hw]; exact_mod_cast min_le_left 1 (Fintype.card A.ParameterIndex)
  have hle : (N : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) * B ^ 2 ≤
      (N : ℝ) * 1 * B ^ 2 := by gcongr
  simpa only [mul_one] using hle

/-! ### Single-example loss Hessian -/

/-- Single-example loss as a function of Euclidean parameter coordinates. -/
noncomputable def exampleLossParam {L : ℕ} (A : MLPSpec ℝ L) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y)
    (η : EuclideanSpace ℝ A.ParameterIndex) : ℝ := ℓ (mlpEuclidean A (toParameters A η) x) y

/-- Definitional equation for `exampleLossParam`. -/
theorem exampleLossParam_def {L : ℕ} (A : MLPSpec ℝ L) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y)
    (η : EuclideanSpace ℝ A.ParameterIndex) :
    exampleLossParam A ℓ x y η = ℓ (mlpEuclidean A (toParameters A η) x) y := rfl

/-- Parameter Hessian `H_\theta(x, y) = \nabla_\theta^2 \ell(f_\theta(x), y)` in the standard
orthonormal basis of `EuclideanSpace ℝ A.ParameterIndex`. -/
noncomputable def lossHessian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    Matrix A.ParameterIndex A.ParameterIndex ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
    (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
    (fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)).toLinearMap

/-- Definitional equation for `lossHessian`. -/
theorem lossHessian_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    lossHessian A θ ℓ x y =
      LinearMap.toMatrix (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
        (EuclideanSpace.basisFun A.ParameterIndex ℝ).toBasis
        (fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)).toLinearMap := rfl

/-- Entrywise formula for `lossHessian` along standard basis vectors in parameter space. -/
theorem lossHessian_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) (i j : A.ParameterIndex) :
    lossHessian A θ ℓ x y i j =
      fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)
        (EuclideanSpace.single j 1) i := by
  rw [lossHessian_def, LinearMap.toMatrix_apply]; simp

/-- `Matrix.toEuclideanLin` sends `lossHessian A θ ℓ x y` to the Fréchet derivative of
`gradient (exampleLossParam A ℓ x y)`. -/
@[simp]
theorem toEuclideanLin_lossHessian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    (lossHessian A θ ℓ x y).toEuclideanLin =
      (fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, lossHessian_def, Matrix.toLin_toMatrix]

/-- Continuous linear map induced by `lossHessian A θ ℓ x y`. -/
theorem toContinuousLinearMap_toEuclideanLin_lossHessian {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    (lossHessian A θ ℓ x y).toEuclideanLin.toContinuousLinearMap =
      fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ) :=
  ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (toEuclideanLin_lossHessian A θ ℓ x y) v

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm of `lossHessian A θ ℓ x y`. -/
@[simp]
theorem l2_opNorm_lossHessian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    ‖lossHessian A θ ℓ x y‖ =
      ‖fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)‖ := by
  rw [Matrix.l2_opNorm_def]
  exact congrArg norm (toContinuousLinearMap_toEuclideanLin_lossHessian A θ ℓ x y)

/-- Symmetry of `lossHessian A θ ℓ x y` whenever `exampleLossParam` is differentiable near
`ofParameters A θ` and its gradient is differentiable at `ofParameters A θ`. -/
theorem lossHessian_isSymm {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y)
    (hdiff : ∀ᶠ η in 𝓝 (ofParameters A θ), DifferentiableAt ℝ (exampleLossParam A ℓ x y) η)
    (hgrad : DifferentiableAt ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)) :
    (lossHessian A θ ℓ x y).IsSymm := by
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff hgrad.hasFDerivAt
  rw [← toEuclideanLin_lossHessian] at hsymm
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm)

private theorem fderiv_gradient_eq_comp_toDual_symm {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {f : P → ℝ} {η : P}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) η) :
    fderiv ℝ (gradient f) η =
      (InnerProductSpace.toDual ℝ P).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ f) η) := by
  let L : StrongDual ℝ P →L[ℝ] P :=
    (InnerProductSpace.toDual ℝ P).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : gradient f = fun z ↦ L (fderiv ℝ f z) := funext fun _ ↦ rfl
  rw [heq]; exact (L.hasFDerivAt.comp η hf.hasFDerivAt).fderiv

private theorem norm_fderiv_gradient_apply {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {f : P → ℝ} {η : P}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) η) (v : P) :
    ‖fderiv ℝ (gradient f) η v‖ = ‖fderiv ℝ (fderiv ℝ f) η v‖ := by
  rw [fderiv_gradient_eq_comp_toDual_symm hf]
  exact (InnerProductSpace.toDual ℝ P).symm.norm_map _

/-- Under `C^2` hidden activations and a `C^2` loss, `x ↦ lossHessian A θ ℓ x y` is
continuous. -/
theorem continuous_lossHessian_of_contDiff {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ) (y : Y)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hℓ : ContDiff ℝ 2 (fun yhat ↦ ℓ yhat y)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ lossHessian A θ ℓ x y) := by
  let G : EuclideanSpace ℝ (Fin (A.width 0)) × EuclideanSpace ℝ A.ParameterIndex → ℝ :=
    fun q ↦ exampleLossParam A ℓ q.1 y q.2
  have hG : ContDiff ℝ 2 G := hℓ.comp
    ((contDiff_mlpEuclidean_param_prod A hact).comp (contDiff_snd.prodMk contDiff_fst))
  let Ldual : StrongDual ℝ (EuclideanSpace ℝ A.ParameterIndex) →L[ℝ]
      EuclideanSpace ℝ A.ParameterIndex :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ A.ParameterIndex)
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hslice_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      fderiv ℝ (fderiv ℝ (fun η ↦ G (x, η))) (ofParameters A θ)) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (TauCeti.contDiffAt_fderiv_fderiv_slice_right (n := 0) (hG.contDiffAt)).continuousAt
  have hhess_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
        fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)) =
        fun x ↦ Ldual.comp (fderiv ℝ (fderiv ℝ (fun η ↦ G (x, η))) (ofParameters A θ)) := by
      ext1 x
      have hx : ContDiff ℝ 2 (fun η ↦ G (x, η)) := hG.comp (contDiff_const.prodMk contDiff_id)
      exact fderiv_gradient_eq_comp_toDual_symm
        ((hx.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt)
    rw [heq]
    exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ A.ParameterIndex)
      (StrongDual ℝ (EuclideanSpace ℝ A.ParameterIndex))
      (EuclideanSpace ℝ A.ParameterIndex) Ldual).continuous).comp hslice_cont
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ lossHessian A θ ℓ x y i j) =
      fun x ↦ fderiv ℝ (gradient (exampleLossParam A ℓ x y)) (ofParameters A θ)
        (EuclideanSpace.single j 1) i := funext fun x ↦ lossHessian_apply A θ ℓ x y i j
  rw [heq]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ A.ParameterIndex)
      (EuclideanSpace.single j 1)).continuous.comp hhess_cont)

open scoped Matrix.Norms.L2Operator in
/-- Second-order chain-rule operator-norm bound for `lossHessian A θ ℓ x y`. -/
theorem l2_opNorm_lossHessian_le {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) {Y : Type*}
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y)
    (hℓ : ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x))
    (hmlp : ContDiffAt ℝ 2 (fun η ↦ mlpEuclidean A (toParameters A η) x) (ofParameters A θ)) :
    ‖lossHessian A θ ℓ x y‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ ℓ yhat y)) (mlpEuclidean A θ x)‖ *
        ‖paramJacobian A θ x‖ ^ 2 +
      ‖fderiv ℝ (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x)‖ *
        ‖fderiv ℝ (fun η ↦ fderiv ℝ (fun η' ↦ mlpEuclidean A (toParameters A η') x) η)
          (ofParameters A θ)‖ := by
  let φ : EuclideanSpace ℝ A.ParameterIndex →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) := fun η ↦ mlpEuclidean A (toParameters A η) x
  let g : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → ℝ := fun yhat ↦ ℓ yhat y
  let η₀ := ofParameters A θ
  have hφ0 : φ η₀ = mlpEuclidean A θ x := by simp [φ, η₀]
  have hgφ : ContDiffAt ℝ 2 g (φ η₀) := by rw [hφ0]; exact hℓ
  have hcomp : ContDiffAt ℝ 2 (g ∘ φ) η₀ := hgφ.comp η₀ hmlp
  rw [l2_opNorm_lossHessian]; change ‖fderiv ℝ (gradient (g ∘ φ)) η₀‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [norm_fderiv_gradient_apply (hcomp.hasFDerivAt_fderiv le_rfl).differentiableAt v]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [TauCeti.fderiv_fderiv_comp_apply hgφ hmlp v w]
  have hnorm : ‖fderiv ℝ φ η₀‖ = ‖paramJacobian A θ x‖ := (l2_opNorm_paramJacobian A θ x).symm
  have h1 := (fderiv ℝ (fderiv ℝ g) (φ η₀)).le_opNorm₂ (fderiv ℝ φ η₀ v) (fderiv ℝ φ η₀ w)
  have hv : ‖fderiv ℝ φ η₀ v‖ ≤ ‖paramJacobian A θ x‖ * ‖v‖ := by
    rw [← hnorm]; exact (fderiv ℝ φ η₀).le_opNorm v
  have hw : ‖fderiv ℝ φ η₀ w‖ ≤ ‖paramJacobian A θ x‖ * ‖w‖ := by
    rw [← hnorm]; exact (fderiv ℝ φ η₀).le_opNorm w
  have h2 := (fderiv ℝ g (φ η₀)).le_opNorm (fderiv ℝ (fderiv ℝ φ) η₀ v w)
  have h3 := (fderiv ℝ (fderiv ℝ φ) η₀).le_opNorm₂ v w
  calc ‖fderiv ℝ (fderiv ℝ g) (φ η₀) (fderiv ℝ φ η₀ v) (fderiv ℝ φ η₀ w) +
          fderiv ℝ g (φ η₀) (fderiv ℝ (fderiv ℝ φ) η₀ v w)‖
      ≤ ‖fderiv ℝ (fderiv ℝ g) (φ η₀) (fderiv ℝ φ η₀ v) (fderiv ℝ φ η₀ w)‖ +
          ‖fderiv ℝ g (φ η₀) (fderiv ℝ (fderiv ℝ φ) η₀ v w)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ g) (φ η₀)‖ * ‖fderiv ℝ φ η₀ v‖ * ‖fderiv ℝ φ η₀ w‖ +
          ‖fderiv ℝ g (φ η₀)‖ * ‖fderiv ℝ (fderiv ℝ φ) η₀ v w‖ := add_le_add h1 h2
    _ ≤ ‖fderiv ℝ (fderiv ℝ g) (mlpEuclidean A θ x)‖ *
          (‖paramJacobian A θ x‖ * ‖v‖) * (‖paramJacobian A θ x‖ * ‖w‖) +
          ‖fderiv ℝ g (mlpEuclidean A θ x)‖ * (‖fderiv ℝ (fderiv ℝ φ) η₀‖ * ‖v‖ * ‖w‖) := by
        rw [← hφ0]; gcongr
    _ = (‖fderiv ℝ (fderiv ℝ g) (mlpEuclidean A θ x)‖ * ‖paramJacobian A θ x‖ ^ 2 +
          ‖fderiv ℝ g (mlpEuclidean A θ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) η₀‖) * ‖v‖ * ‖w‖ := by ring

/-! ### Matrix stability summary and unified operator family -/

/-- Empirical squared-singular-value finite measure of a real matrix `A`. -/
noncomputable def singularSqMeasure {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    FiniteMeasure ℝ :=
  TauCeti.Probability.empiricalFiniteMeasure (fun k ↦ A.singularValuesFin k ^ 2)

/-- Definitional equation for `singularSqMeasure`. -/
theorem singularSqMeasure_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    singularSqMeasure A =
      TauCeti.Probability.empiricalFiniteMeasure (fun k ↦ A.singularValuesFin k ^ 2) := rfl

/-- For nonempty index types `m` and `n`, `singularSqMeasure A` is a probability measure. -/
theorem singularSqMeasure_isProbabilityMeasure {m n : Type*} [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] (A : Matrix m n ℝ) :
    IsProbabilityMeasure (singularSqMeasure A : Measure ℝ) := by
  let _ : Nonempty (Fin (min (Fintype.card m) (Fintype.card n))) :=
    ⟨⟨0, lt_min Fintype.card_pos Fintype.card_pos⟩⟩
  rw [singularSqMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure _

/-- When `card n ≤ card m` and `n` is nonempty, `singularSqMeasure A` coincides with the empirical
spectral measure of `Aᵀ * A`. -/
theorem singularSqMeasure_eq_spectralMeasure {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix m n ℝ) (hle : Fintype.card n ≤ Fintype.card m) :
    singularSqMeasure A =
      (Matrix.spectralMeasure (Aᵀ * A) (by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.isHermitian_conjTranspose_mul_self A)).toFiniteMeasure := by
  classical
  let hG : (Aᵀ * A).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A
  let e : Fin (min (Fintype.card m) (Fintype.card n)) ≃ Fin (Fintype.card n) :=
    finCongr (min_eq_right hle)
  have hcomp : (fun k ↦ A.singularValuesFin k ^ 2) = hG.eigenvalues₀ ∘ e := by
    ext k
    have hsymm :
        (Aᵀ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa only [Matrix.toEuclideanLin] using Matrix.toLpLin_mul_same (p := 2) Aᵀ A
    rw [Matrix.singularValuesFin_apply A k]
    have hsq := A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace
      ⟨k.val, k.isLt.trans_le (min_le_right _ _)⟩
    have hcongr := congrFun (LinearMap.IsSymmetric.eigenvalues_congr hsymm
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG) A.toEuclideanLin.isSymmetric_adjoint_comp_self
      finrank_euclideanSpace) (e k)
    change A.toEuclideanLin.singularValues (k : ℕ) ^ 2 =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG).eigenvalues finrank_euclideanSpace (e k)
    exact hsq.trans hcongr.symm
  rw [singularSqMeasure_def, hcomp, TauCeti.Probability.empiricalFiniteMeasure_comp_equiv,
    Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]

/-- The matrix stability summary `MSP(f_\theta, \mathcal{D})` for a finite dataset of size `N`. -/
@[ext] structure MatrixStabilitySummary (N : ℕ) where
  /-- Empirical squared-singular-value measures of `\mathcal{P}(x_i)`. -/
  prodMeasures : Fin N → FiniteMeasure ℝ
  /-- Empirical squared-singular-value measures of `J_f(x_i)`. -/
  jacobianMeasures : Fin N → FiniteMeasure ℝ
  /-- Empirical squared-singular-value measure of `K_\theta`. -/
  ntkMeasure : FiniteMeasure ℝ
  /-- Empirical squared-singular-value measures of `H_\theta(x_i, y_i)`. -/
  hessianMeasures : Fin N → FiniteMeasure ℝ
  /-- Nuclear spectral entropies of `\mathcal{P}(x_i)`. -/
  prodEntropies : Fin N → ℝ
  /-- Nuclear spectral entropies of `J_f(x_i)`. -/
  jacobianEntropies : Fin N → ℝ
  /-- Nuclear spectral entropy of `K_\theta`. -/
  ntkEntropy : ℝ
  /-- Nuclear spectral entropies of `H_\theta(x_i, y_i)`. -/
  hessianEntropies : Fin N → ℝ

/-- Constructor for `MatrixStabilitySummary`. -/
noncomputable def matrixStabilitySummary {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (ys : Fin N → Y) :
    MatrixStabilitySummary N where
  prodMeasures i := singularSqMeasure (productJacobian A θ (xs i))
  jacobianMeasures i := singularSqMeasure (inputJacobian A θ (xs i))
  ntkMeasure := singularSqMeasure (ntkGram A θ xs)
  hessianMeasures i := singularSqMeasure (lossHessian A θ ℓ (xs i) (ys i))
  prodEntropies i := (productJacobian A θ (xs i)).nuclearSpectralEntropy
  jacobianEntropies i := (inputJacobian A θ (xs i)).nuclearSpectralEntropy
  ntkEntropy := (ntkGram A θ xs).nuclearSpectralEntropy
  hessianEntropies i := (lossHessian A θ ℓ (xs i) (ys i)).nuclearSpectralEntropy

/-- Pointwise agreement of `jacobianMeasures`/`jacobianEntropies` with `prodMeasures`/
`prodEntropies` under pointwise differentiability of hidden activations. -/
theorem matrixStabilitySummary_jacobian_eq_prod_of_differentiableAt {L N : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (ys : Fin N → Y)
    (hact : ∀ m : Fin N, ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ (xs m) i o)) :
    (matrixStabilitySummary A θ ℓ xs ys).jacobianMeasures =
        (matrixStabilitySummary A θ ℓ xs ys).prodMeasures ∧
      (matrixStabilitySummary A θ ℓ xs ys).jacobianEntropies =
        (matrixStabilitySummary A θ ℓ xs ys).prodEntropies := by
  have heq : ∀ m : Fin N, inputJacobian A θ (xs m) = productJacobian A θ (xs m) := fun m ↦
    inputJacobian_eq_productJacobian_of_differentiableAt A θ (xs m) (hact m)
  constructor <;> ext m <;> simp [matrixStabilitySummary, heq m]

/-- Almost-everywhere agreement of `jacobianMeasures`/`jacobianEntropies` with `prodMeasures`/
`prodEntropies` under locally Lipschitz hidden activations. -/
theorem ae_matrixStabilitySummary_jacobian_eq_prod {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ) (ys : Fin N → Y)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    ∀ᵐ xs ∂(Measure.pi fun _ : Fin N ↦
        (volume : Measure (EuclideanSpace ℝ (Fin (A.width 0))))),
      (matrixStabilitySummary A θ ℓ xs ys).jacobianMeasures =
          (matrixStabilitySummary A θ ℓ xs ys).prodMeasures ∧
        (matrixStabilitySummary A θ ℓ xs ys).jacobianEntropies =
          (matrixStabilitySummary A θ ℓ xs ys).prodEntropies := by
  have hsingle := ae_inputJacobian_eq_productJacobian A θ hact
  have hcoord : ∀ m : Fin N, ∀ᵐ xs ∂(Measure.pi fun _ : Fin N ↦
      (volume : Measure (EuclideanSpace ℝ (Fin (A.width 0))))),
      inputJacobian A θ (xs m) = productJacobian A θ (xs m) := fun m ↦
    (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin N ↦ (volume : Measure (EuclideanSpace ℝ (Fin (A.width 0))))) m).ae hsingle
  filter_upwards [ae_all_iff.mpr hcoord] with xs hxs
  constructor <;> ext m <;> simp [matrixStabilitySummary, hxs m]

/-- The unified operator family `\mathcal{M}_\theta(x, y)` pairing input Jacobian, parameter
Jacobian, empirical NTK Gram matrix, and single-example loss Hessian. -/
@[ext] structure UnifiedOperatorFamily {L n : ℕ} (A : MLPSpec ℝ L) where
  /-- Input Jacobian `J_f(x)`. -/
  inputJac : Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ
  /-- Parameter Jacobian `\nabla_\theta f_\theta(x)`. -/
  paramJac : Matrix (Fin (A.width (Fin.last L))) A.ParameterIndex ℝ
  /-- Empirical NTK Gram matrix `K_\theta^{(n)}` on a sample of size `n`. -/
  ntkGram : Matrix (Fin n) (Fin n) ℝ
  /-- Single-example parameter loss Hessian `H_\theta(x, y)`. -/
  hessian : Matrix A.ParameterIndex A.ParameterIndex ℝ

/-- Constructor for `UnifiedOperatorFamily`. -/
noncomputable def unifiedOperatorFamily {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) : UnifiedOperatorFamily (n := n) A where
  inputJac := inputJacobian A θ x
  paramJac := paramJacobian A θ x
  ntkGram := ntkGram A θ xs
  hessian := lossHessian A θ ℓ x y

/-! ### Largest symmetric eigenvalue and Global Matrix Stability Index -/

/-- Largest eigenvalue of `Matrix.symmPart M` (guarded to `0` on an empty index type). -/
noncomputable def symmMaxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  let _ := Classical.propDecidable (Nonempty ι)
  if _h : Nonempty ι then
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart M)).eigenvalues₀
      ⟨0, Fintype.card_pos⟩
  else 0

/-- Definitional equation for `symmMaxEigenvalue`. -/
theorem symmMaxEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    symmMaxEigenvalue M =
      let _ := Classical.propDecidable (Nonempty ι)
      if _h : Nonempty ι then
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart M)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩
      else 0 := rfl

/-- For a nonempty Hermitian matrix `M`, `symmMaxEigenvalue M = hM.eigenvalues₀ 0`. -/
theorem symmMaxEigenvalue_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    symmMaxEigenvalue M = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  classical
  have hsp : Matrix.symmPart M = M :=
    Matrix.symmPart_eq_self_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM)
  rw [symmMaxEigenvalue_def]; split_ifs; simp only [hsp]

open scoped Matrix.Norms.L2Operator in
/-- For a positive-semidefinite real matrix `M`, `symmMaxEigenvalue M = ‖M‖`. -/
theorem symmMaxEigenvalue_posSemidef_eq_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : symmMaxEigenvalue M = ‖M‖ := by
  classical
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    rw [symmMaxEigenvalue_eq_eigenvalues₀ hM.isHermitian, hM.l2_opNorm_eq_eigenvalues₀_zero]
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hM0 : M = 0 := Subsingleton.elim M 0
    rw [symmMaxEigenvalue_def]; split_ifs; rw [hM0, norm_zero]

/-- Every eigenvalue of a real Hermitian matrix `M` is at most `symmMaxEigenvalue M`. -/
theorem eigenvalue_le_symmMaxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i ≤ symmMaxEigenvalue M := by
  let _ : Nonempty ι := ⟨i⟩
  rw [symmMaxEigenvalue_eq_eigenvalues₀ hM, Matrix.IsHermitian.eigenvalues]
  exact hM.eigenvalues₀_antitone (Fin.zero_le _)

/-- Quadratic-form bound `⟪v, M.toEuclideanLin v⟫_ℝ ≤ symmMaxEigenvalue M * ‖v‖ ^ 2`. -/
theorem inner_toEuclideanLin_le_symmMaxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ ≤ symmMaxEigenvalue M * ‖v‖ ^ 2 := by
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
    have hT : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    let b := hT.eigenvectorBasis finrank_euclideanSpace
    have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
    have hmax : ∀ k : Fin (Fintype.card ι),
        hT.eigenvalues finrank_euclideanSpace k ≤ symmMaxEigenvalue M := fun k ↦ by
      rw [symmMaxEigenvalue_eq_eigenvalues₀ hH]; exact hH.eigenvalues₀_antitone (Fin.zero_le k)
    have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = RCLike.re ⟪M.toEuclideanLin v, v⟫_ℝ := by
      rw [real_inner_comm, RCLike.re_to_real]
    rw [hinner, hre]
    calc ∑ k : Fin (Fintype.card ι),
          hT.eigenvalues finrank_euclideanSpace k * ‖b.repr v k‖ ^ 2
        ≤ ∑ k : Fin (Fintype.card ι), symmMaxEigenvalue M * ‖b.repr v k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _)
      _ = symmMaxEigenvalue M * ∑ k : Fin (Fintype.card ι), ‖b.repr v k‖ ^ 2 :=
            (Finset.mul_sum ..).symm
      _ = symmMaxEigenvalue M * ‖v‖ ^ 2 := by
            congr 1; simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right v
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hv : v = 0 := Subsingleton.elim v 0; simp [hv]

open scoped Matrix.Norms.L2Operator in
/-- `symmMaxEigenvalue M ≤ ‖M‖`. -/
theorem symmMaxEigenvalue_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : symmMaxEigenvalue M ≤ ‖M‖ := by
  classical
  by_cases hne : Nonempty ι
  · let _ : Nonempty ι := hne
    let S := Matrix.symmPart M
    have hS : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_symmPart M)
    rw [symmMaxEigenvalue_def]; split_ifs
    have heig_le : hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ ‖S‖ := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
      have he : hS.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
          hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by simp [e]
      rw [hS.l2_opNorm_eq_norm_eigenvalues, ← he]
      exact (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm hS.eigenvalues (e ⟨0, Fintype.card_pos⟩))
    have hSmul : ‖S‖ = (1 / 2 : ℝ) * ‖M + Mᵀ‖ := by
      change ‖(1 / 2 : ℝ) • (M + Mᵀ)‖ = _; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hadd : ‖M + Mᵀ‖ ≤ ‖M‖ + ‖Mᵀ‖ := norm_add_le M Mᵀ
    have hT : ‖Mᵀ‖ = ‖M‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose M
    linarith
  · rw [symmMaxEigenvalue_def]; split_ifs; exact norm_nonneg M

open scoped Matrix.Norms.L2Operator in
/-- Pointwise stability scale aggregating `‖J_f(x)‖_2`, `‖\nabla_\theta f_\theta(x)‖_2`,
`\lambda_{\max}(K_\theta)^{1/2}`, and `\lambda_{\max}(H_\theta(x, y))^{1/2}`. -/
noncomputable def pointwiseStabilityScale {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) : ℝ :=
  let M := unifiedOperatorFamily A θ ℓ xs x y
  max (max ‖M.inputJac‖ ‖M.paramJac‖)
    (max (Real.sqrt (symmMaxEigenvalue M.ntkGram)) (Real.sqrt (symmMaxEigenvalue M.hessian)))

open scoped Matrix.Norms.L2Operator in
/-- Definitional equation for `pointwiseStabilityScale`. -/
theorem pointwiseStabilityScale_def {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    pointwiseStabilityScale A θ ℓ xs x y =
      max (max ‖inputJacobian A θ x‖ ‖paramJacobian A θ x‖)
        (max (Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs)))
          (Real.sqrt (symmMaxEigenvalue (lossHessian A θ ℓ x y)))) := rfl

/-- `pointwiseStabilityScale` is always nonnegative. -/
theorem pointwiseStabilityScale_nonneg {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (y : Y) :
    0 ≤ pointwiseStabilityScale A θ ℓ xs x y := by
  open scoped Matrix.Norms.L2Operator in exact le_max_of_le_left (le_max_of_le_left (norm_nonneg _))

/-- Extended-nonnegative Global Matrix Stability Index `\mathfrak{S}(f_\theta; \mu, \nu)`. -/
noncomputable def globalStabilityIndexENN {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) : ℝ≥0∞ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin (A.width 0)) × Y ↦
    ENNReal.ofReal (pointwiseStabilityScale A θ ℓ xs p.1 p.2)) '' (μ.prod ν).support)

/-- Definitional equation for `globalStabilityIndexENN`. -/
theorem globalStabilityIndexENN_def {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) :
    globalStabilityIndexENN A θ ℓ xs μ ν =
      sSup ((fun p : EuclideanSpace ℝ (Fin (A.width 0)) × Y ↦
        ENNReal.ofReal (pointwiseStabilityScale A θ ℓ xs p.1 p.2)) '' (μ.prod ν).support) := rfl

/-- Real-valued Global Matrix Stability Index `\mathfrak{S}(f_\theta; \mu, \nu)`. -/
noncomputable def globalStabilityIndex {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) : ℝ :=
  (globalStabilityIndexENN A θ ℓ xs μ ν).toReal

/-- Definitional equation for `globalStabilityIndex`. -/
theorem globalStabilityIndex_def {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) :
    globalStabilityIndex A θ ℓ xs μ ν = (globalStabilityIndexENN A θ ℓ xs μ ν).toReal := rfl

/-- `globalStabilityIndex` is always nonnegative. -/
theorem globalStabilityIndex_nonneg {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y) :
    0 ≤ globalStabilityIndex A θ ℓ xs μ ν := ENNReal.toReal_nonneg

/-- The topological support of `μ.prod ν` is contained in `μ.support ×ˢ ν.support`. -/
theorem support_prod_subset {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) :
    (μ.prod ν).support ⊆ μ.support ×ˢ ν.support := by
  classical
  by_cases hν : SFinite ν
  · rintro ⟨x, y⟩ hxy; rw [Measure.mem_support_iff_forall] at hxy
    refine ⟨(Measure.mem_support_iff_forall x).mpr fun U hU ↦ ?_,
        (Measure.mem_support_iff_forall y).mpr fun V hV ↦ ?_⟩
    · have hpos := hxy (U ×ˢ Set.univ) (prod_mem_nhds hU Filter.univ_mem)
      rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (ENNReal.mul_pos_iff.mp hpos).1.ne'
    · have hpos := hxy (Set.univ ×ˢ V) (prod_mem_nhds Filter.univ_mem hV)
      rw [Measure.prod_prod] at hpos; exact pos_iff_ne_zero.mpr (ENNReal.mul_pos_iff.mp hpos).2.ne'
  · rw [Measure.prod_eq_zero_of_not_sfinite hν, Measure.support_zero]; exact Set.empty_subset _

/-- For an `SFinite` second factor `ν`, `(μ.prod ν).support = μ.support ×ˢ ν.support`. -/
theorem support_prod_eq_of_sfinite {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  refine Set.Subset.antisymm (support_prod_subset μ ν) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [Measure.mem_support_iff_forall]; intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  have hpos : 0 < μ.prod ν (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx U hU).ne'
      ((Measure.mem_support_iff_forall y).mp hy V hV).ne'
  exact hpos.trans_le (measure_mono hUV)

/-- Pointwise stability scale bound on `(μ.prod ν).support` when `globalStabilityIndexENN < ⊤`. -/
theorem pointwiseStabilityScale_le_globalStabilityIndex {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    pointwiseStabilityScale A θ ℓ xs x y ≤ globalStabilityIndex A θ ℓ xs μ ν := by
  have hle : ENNReal.ofReal (pointwiseStabilityScale A θ ℓ xs x y) ≤
      globalStabilityIndexENN A θ ℓ xs μ ν := by
    rw [globalStabilityIndexENN_def]; exact le_sSup ⟨(x, y), hxy, rfl⟩
  have hreal := ENNReal.toReal_mono hfin.ne hle
  rwa [ENNReal.toReal_ofReal (pointwiseStabilityScale_nonneg A θ ℓ xs x y)] at hreal

open scoped Matrix.Norms.L2Operator in
/-- Input Jacobian norm bound on `(μ.prod ν).support` when `globalStabilityIndexENN < ⊤`. -/
theorem inputJacobian_norm_le_globalStabilityIndex {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    ‖inputJacobian A θ x‖ ≤ globalStabilityIndex A θ ℓ xs μ ν :=
  le_trans (by rw [pointwiseStabilityScale_def]; exact le_max_of_le_left (le_max_left _ _))
    (pointwiseStabilityScale_le_globalStabilityIndex A θ ℓ xs hfin hxy)

open scoped Matrix.Norms.L2Operator in
/-- Parameter Jacobian norm bound on `(μ.prod ν).support` when `globalStabilityIndexENN < ⊤`. -/
theorem paramJacobian_norm_le_globalStabilityIndex {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    ‖paramJacobian A θ x‖ ≤ globalStabilityIndex A θ ℓ xs μ ν :=
  le_trans (by rw [pointwiseStabilityScale_def]; exact le_max_of_le_left (le_max_right _ _))
    (pointwiseStabilityScale_le_globalStabilityIndex A θ ℓ xs hfin hxy)

open scoped Matrix.Norms.L2Operator in
/-- NTK Gram norm bound `‖ntkGram A θ xs‖ ≤ globalStabilityIndex ^ 2`. -/
theorem l2_opNorm_ntkGram_le_globalStabilityIndex_sq {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    ‖ntkGram A θ xs‖ ≤ globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  have hsqrt : Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs)) ≤
      globalStabilityIndex A θ ℓ xs μ ν :=
    le_trans (by rw [pointwiseStabilityScale_def]; exact le_max_of_le_right (le_max_left _ _))
      (pointwiseStabilityScale_le_globalStabilityIndex A θ ℓ xs hfin hxy)
  rw [← symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef A θ xs)]
  have hnn : 0 ≤ symmMaxEigenvalue (ntkGram A θ xs) := by
    rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef A θ xs)]; exact norm_nonneg _
  rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

/-- Loss Hessian largest symmetric eigenvalue bound `symmMaxEigenvalue (lossHessian ...) ≤
globalStabilityIndex ^ 2`. -/
theorem lossHessian_symmMaxEigenvalue_le_globalStabilityIndex_sq {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support) :
    symmMaxEigenvalue (lossHessian A θ ℓ x y) ≤ globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  have hsqrt : Real.sqrt (symmMaxEigenvalue (lossHessian A θ ℓ x y)) ≤
      globalStabilityIndex A θ ℓ xs μ ν :=
    le_trans (by rw [pointwiseStabilityScale_def]; exact le_max_of_le_right (le_max_right _ _))
      (pointwiseStabilityScale_le_globalStabilityIndex A θ ℓ xs hfin hxy)
  rcases le_total (symmMaxEigenvalue (lossHessian A θ ℓ x y)) 0 with hle | hge
  · exact hle.trans (sq_nonneg _)
  · rw [← Real.sq_sqrt hge]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

open scoped Matrix.Norms.L2Operator in
/-- Uniform `ℓ²` operator-norm bound on `ntkGram A θ xs'` for any finite sample `xs'` contained
in `μ.support`, in terms of `globalStabilityIndex`. -/
theorem l2_opNorm_ntkGram_sample_le {L n m : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤) (hν : ν.support.Nonempty)
    (xs' : Fin m → EuclideanSpace ℝ (Fin (A.width 0)))
    (hxs' : ∀ i : Fin m, xs' i ∈ μ.support) :
    ‖ntkGram A θ xs'‖ ≤
      (m : ℝ) * (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ) *
        globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  obtain ⟨y₀, hy₀⟩ := hν
  refine l2_opNorm_ntkGram_le_card_mul_min_mul_sq A θ xs' fun i ↦ ?_
  have hmem : (xs' i, y₀) ∈ (μ.prod ν).support := by
    rw [support_prod_eq_of_sfinite μ ν]; exact ⟨hxs' i, hy₀⟩
  exact paramJacobian_norm_le_globalStabilityIndex A θ ℓ xs hfin hmem

/-! ### Concrete non-degenerate `tanh` MLP witnesses -/

/-- Squared Euclidean error loss `(yhat, y) ↦ (1 / 2) * ‖yhat - y‖ ^ 2`. -/
noncomputable def quadLoss1D (yhat y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖yhat - y‖ ^ 2

/-- First nonzero 2D input `(1, 0)` for the `tanh` stability witnesses. -/
noncomputable def tanhWitnessInput0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (0 : ℝ)]

/-- Second nonzero 2D input `(0, 1)` for the `tanh` stability witnesses. -/
noncomputable def tanhWitnessInput1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, (1 : ℝ)]

/-- Two-point 2D sample `![tanhWitnessInput0, tanhWitnessInput1]`. -/
noncomputable def tanhWitnessSample : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![tanhWitnessInput0, tanhWitnessInput1]

/-- Two-point 1D target vector `![toLp 2 ![1], toLp 2 ![-1]]`. -/
noncomputable def tanhWitnessTargets : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![(1 : ℝ)], WithLp.toLp 2 ![(-1 : ℝ)]]

private lemma tanhWitness_inputs_distinct_nonzero :
    tanhWitnessInput0 ≠ 0 ∧ tanhWitnessInput1 ≠ 0 ∧ tanhWitnessInput0 ≠ tanhWitnessInput1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [tanhWitnessInput0] at h0
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [tanhWitnessInput1] at h1
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [tanhWitnessInput0, tanhWitnessInput1] at h0

private lemma toParameters_tanhWitness_add_bias_smul (t : ℝ) :
    (toParameters tanhWitnessSpec (ofParameters tanhWitnessSpec tanhWitnessParams +
        t • EuclideanSpace.single (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex) 1) 0 =
        tanhWitnessParams 0) ∧
      ((toParameters tanhWitnessSpec (ofParameters tanhWitnessSpec tanhWitnessParams +
        t • EuclideanSpace.single (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex) 1)
          (Fin.last 1)).1 = (tanhWitnessParams (Fin.last 1)).1) ∧
      ((toParameters tanhWitnessSpec (ofParameters tanhWitnessSpec tanhWitnessParams +
        t • EuclideanSpace.single (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex) 1)
          (Fin.last 1)).2 0 = (tanhWitnessParams (Fin.last 1)).2 0 + t) := by
  refine ⟨?_, ?_, ?_⟩
  · ext o j
    · rw [toParameters_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ofParameters_apply_inl,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) (by simp)]; ring
    · rw [toParameters_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ofParameters_apply_inr,
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Sigma.fst h) (by simp)]; ring
  · ext o j
    have hne : (⟨Fin.last 1, Sum.inl (o, j)⟩ : tanhWitnessSpec.ParameterIndex) ≠
        ⟨1, Sum.inr 0⟩ := fun h ↦ by
      have h' : (⟨(1 : Fin 2), Sum.inl (o, j)⟩ : tanhWitnessSpec.ParameterIndex) =
          ⟨1, Sum.inr 0⟩ := h
      simp at h'
    rw [toParameters_apply_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ofParameters_apply_inl, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
  · rw [toParameters_apply_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ofParameters_apply_inr]
    have h1 : (⟨Fin.last 1, Sum.inr 0⟩ : tanhWitnessSpec.ParameterIndex) = ⟨1, Sum.inr 0⟩ := rfl
    simp only [h1, ↓reduceIte, mul_one]

private lemma mlpEuclidean_tanhWitness_add_bias_smul (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let p₀ : tanhWitnessSpec.ParameterIndex := ⟨1, .inr 0⟩
    let η₀ := ofParameters tanhWitnessSpec tanhWitnessParams
    mlpEuclidean tanhWitnessSpec
        (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)) x 0 =
      mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0 + t := by
  intro p₀ η₀
  obtain ⟨h0, h1w, h1b⟩ := toParameters_tanhWitness_add_bias_smul t
  have hpref : evalPrefixEuclidean tanhWitnessSpec
      (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)) (Fin.last 1).castSucc x =
      evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x := by
    ext j; rw [evalPrefixEuclidean_apply, evalPrefixEuclidean_apply]
    have hc := tanhWitnessSpec.evalPrefix_congr x.ofLp (Fin.last 1).castSucc
      (θ := toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1))
      (θ' := tanhWitnessParams) fun i hi ↦ by
        fin_cases i
        · exact h0
        · simp at hi
    exact congrFun hc j
  rw [mlpEuclidean_succ, mlpEuclidean_succ]
  simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hpref]
  dsimp only [η₀, p₀]
  change ((toParameters tanhWitnessSpec (ofParameters tanhWitnessSpec tanhWitnessParams +
      t • EuclideanSpace.single (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex) 1)
      (Fin.last 1)).1 *ᵥ
      (evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x).ofLp) 0 +
      (toParameters tanhWitnessSpec (ofParameters tanhWitnessSpec tanhWitnessParams +
      t • EuclideanSpace.single (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex) 1)
      (Fin.last 1)).2 0 =
    ((tanhWitnessParams (Fin.last 1)).1 *ᵥ
      (evalPrefixEuclidean tanhWitnessSpec tanhWitnessParams (Fin.last 1).castSucc x).ofLp) 0 +
      (tanhWitnessParams (Fin.last 1)).2 0 + t
  rw [h1w, h1b]; ring

private lemma paramJacobian_tanhWitness_bias_entry (x : EuclideanSpace ℝ (Fin 2)) :
    paramJacobian tanhWitnessSpec tanhWitnessParams x 0 ⟨1, .inr 0⟩ = 1 := by
  let p₀ : tanhWitnessSpec.ParameterIndex := ⟨1, .inr 0⟩
  let η₀ := ofParameters tanhWitnessSpec tanhWitnessParams
  have hdiff : DifferentiableAt ℝ
      (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀ :=
    differentiableAt_mlpEuclidean_param_of_differentiableAt tanhWitnessSpec tanhWitnessParams x
      fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • EuclideanSpace.single p₀ 1)
      (EuclideanSpace.single p₀ 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p₀ (1 : ℝ))).const_add η₀
  have hdiff0 : HasFDerivAt
      (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x)
      (fderiv ℝ (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀)
      (η₀ + (0 : ℝ) • EuclideanSpace.single p₀ 1) := by simpa using hdiff.hasFDerivAt
  have hcoord : HasDerivAt
      (fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec
        (toParameters tanhWitnessSpec (η₀ + t • EuclideanSpace.single p₀ 1)) x 0)
      (fderiv ℝ (fun η ↦ mlpEuclidean tanhWitnessSpec (toParameters tanhWitnessSpec η) x) η₀
        (EuclideanSpace.single p₀ 1) 0) 0 := by
    simpa [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt 0
        (hdiff0.comp_hasDerivAt 0 hline)
  have haff : HasDerivAt
      (fun t : ℝ ↦ mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0 + t) 1 0 := by
    simpa using
      (hasDerivAt_id (0 : ℝ)).const_add (mlpEuclidean tanhWitnessSpec tanhWitnessParams x 0)
  rw [funext (mlpEuclidean_tanhWitness_add_bias_smul x)] at hcoord
  rw [paramJacobian_apply]; exact hcoord.unique haff

/-- Non-degeneracy witness for `matrixStabilitySummary` and `unifiedOperatorFamily` on
`tanhWitnessSpec`, `tanhWitnessParams`, `quadLoss1D`, and `tanhWitnessSample`. -/
theorem tanhWitness_stability_nontrivial :
    let summary := matrixStabilitySummary tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample tanhWitnessTargets
    let family0 := unifiedOperatorFamily tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample tanhWitnessInput0 (tanhWitnessTargets 0)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac tanhWitnessInput0 + Measure.dirac tanhWitnessInput1
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      Measure.dirac (tanhWitnessTargets 0) + Measure.dirac (tanhWitnessTargets 1)
    tanhWitnessInput0 ≠ 0 ∧ tanhWitnessInput1 ≠ 0 ∧ tanhWitnessInput0 ≠ tanhWitnessInput1 ∧
      paramJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput0 ≠ 0 ∧
      paramJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput1 ≠ 0 ∧
      family0.inputJac ≠ 0 ∧ family0.ntkGram ≠ 0 ∧ 0 < symmMaxEigenvalue family0.ntkGram ∧
      family0.hessian.IsSymm ∧ summary.jacobianMeasures = summary.prodMeasures ∧
      summary.jacobianEntropies = summary.prodEntropies ∧
      globalStabilityIndexENN tanhWitnessSpec tanhWitnessParams quadLoss1D
        tanhWitnessSample μ ν < ⊤ ∧
      0 < globalStabilityIndex tanhWitnessSpec tanhWitnessParams quadLoss1D
        tanhWitnessSample μ ν := by
  intro summary family0 μ ν
  obtain ⟨hx0, hx1, hne⟩ := tanhWitness_inputs_distinct_nonzero
  have hp0 : paramJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput0 ≠ 0 := by
    intro h; have h0 := congrFun (congrFun h 0) ⟨1, .inr 0⟩
    rw [Matrix.zero_apply, paramJacobian_tanhWitness_bias_entry] at h0; norm_num at h0
  have hp1 : paramJacobian tanhWitnessSpec tanhWitnessParams tanhWitnessInput1 ≠ 0 := by
    intro h; have h0 := congrFun (congrFun h 0) ⟨1, .inr 0⟩
    rw [Matrix.zero_apply, paramJacobian_tanhWitness_bias_entry] at h0; norm_num at h0
  have hin0 : family0.inputJac ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0
    have hjac := (inputJacobian_tanhWitness_apply tanhWitnessInput0).1
    dsimp only [family0, unifiedOperatorFamily] at h00
    rw [Matrix.zero_apply] at h00; rw [h00] at hjac
    have hpos : 0 < 2 / Real.cosh (tanhWitnessInput0 0 + 2 * tanhWitnessInput0 1 + 1) ^ 2 +
        3 / Real.cosh (-tanhWitnessInput0 0 + tanhWitnessInput0 1 - 1) ^ 2 := by positivity
    linarith
  have hntk_00 : 1 ≤ family0.ntkGram 0 0 := by
    change 1 ≤ ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample 0 0
    simp only [ntkGram_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    change 1 ≤ ∑ i : Fin 1, ∑ p : tanhWitnessSpec.ParameterIndex,
      paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) i p *
        paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) i p
    rw [Fin.sum_univ_one]
    have hsingle : (paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0
        ⟨1, .inr 0⟩) ^ 2 ≤ ∑ p : tanhWitnessSpec.ParameterIndex,
          paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p *
            paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p := by
      simpa only [← sq] using Finset.single_le_sum (f := fun p ↦
        paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p *
          paramJacobian tanhWitnessSpec tanhWitnessParams (tanhWitnessSample 0) 0 p)
        (fun p _ ↦ mul_self_nonneg _)
        (Finset.mem_univ (⟨1, .inr 0⟩ : tanhWitnessSpec.ParameterIndex))
    rwa [paramJacobian_tanhWitness_bias_entry, one_pow] at hsingle
  have hntk_ne : family0.ntkGram ≠ 0 := by
    intro h; have h00 := congrFun (congrFun h 0) 0; rw [Matrix.zero_apply] at h00; linarith
  have hntk_max : 0 < symmMaxEigenvalue family0.ntkGram := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hform : ⟪e₀, family0.ntkGram.toEuclideanLin e₀⟫_ℝ = family0.ntkGram 0 0 := by
      simp [e₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec_single]
    have hbound := inner_toEuclideanLin_le_symmMaxEigenvalue
      (ntkGram_isSymm tanhWitnessSpec tanhWitnessParams tanhWitnessSample) e₀
    change ⟪e₀, family0.ntkGram.toEuclideanLin e₀⟫_ℝ ≤
      symmMaxEigenvalue family0.ntkGram * ‖e₀‖ ^ 2 at hbound
    rw [hform, he₀, one_pow, mul_one] at hbound; linarith
  have hquad_c2 : ∀ y : EuclideanSpace ℝ (Fin 1), ContDiff ℝ 2 (fun yhat ↦ quadLoss1D yhat y) :=
    fun y ↦ contDiff_const.mul (by
      have heq : (fun yhat : EuclideanSpace ℝ (Fin 1) ↦ ‖yhat - y‖ ^ 2) =
          fun yhat ↦ ⟪yhat - y, yhat - y⟫_ℝ := funext fun yhat ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const))
  have hloss_c2 : ContDiff ℝ 2 (exampleLossParam tanhWitnessSpec quadLoss1D
      tanhWitnessInput0 (tanhWitnessTargets 0)) :=
    (hquad_c2 _).comp (contDiff_mlpEuclidean_param tanhWitnessSpec
      (fun _ ↦ Real.contDiff_tanh) tanhWitnessInput0)
  have hhess_symm : family0.hessian.IsSymm := lossHessian_isSymm tanhWitnessSpec tanhWitnessParams
    quadLoss1D tanhWitnessInput0 (tanhWitnessTargets 0)
    (Eventually.of_forall fun η ↦ (hloss_c2.differentiable (by norm_num)) η)
    ((hloss_c2.contDiffAt.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hagree := matrixStabilitySummary_jacobian_eq_prod_of_differentiableAt tanhWitnessSpec
    tanhWitnessParams quadLoss1D tanhWitnessSample tanhWitnessTargets
    fun _ _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt
  have hsupp_μ : μ.support = {tanhWitnessInput0, tanhWitnessInput1} := by
    simp [μ, Measure.support_add, Measure.support_dirac, Set.pair_comm]
  have hsupp_ν : ν.support = {tanhWitnessTargets 0, tanhWitnessTargets 1} := by
    simp [ν, Measure.support_add, Measure.support_dirac, Set.pair_comm]
  have hsupp_prod : (μ.prod ν).support =
      ({tanhWitnessInput0, tanhWitnessInput1} : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
      ({tanhWitnessTargets 0, tanhWitnessTargets 1} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [support_prod_eq_of_sfinite μ ν, hsupp_μ, hsupp_ν]
  have hxy0 : (tanhWitnessInput0, tanhWitnessTargets 0) ∈ (μ.prod ν).support := by
    rw [hsupp_prod]; exact ⟨by simp, by simp⟩
  let s := pointwiseStabilityScale tanhWitnessSpec tanhWitnessParams quadLoss1D tanhWitnessSample
  let B := max (max (s tanhWitnessInput0 (tanhWitnessTargets 0))
      (s tanhWitnessInput0 (tanhWitnessTargets 1)))
    (max (s tanhWitnessInput1 (tanhWitnessTargets 0)) (s tanhWitnessInput1 (tanhWitnessTargets 1)))
  have hfin_enn : globalStabilityIndexENN tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν < ⊤ := by
    rw [globalStabilityIndexENN_def]
    refine lt_of_le_of_lt (sSup_le ?_) (ENNReal.ofReal_lt_top (r := B))
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; rw [hsupp_prod] at hxy
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hxy with ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hpos_idx : 0 < globalStabilityIndex tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν := by
    have h0 := l2_opNorm_ntkGram_le_globalStabilityIndex_sq tanhWitnessSpec tanhWitnessParams
      quadLoss1D tanhWitnessSample hfin_enn hxy0
    have hntk_pos : (0 : ℝ) < (open scoped Matrix.Norms.L2Operator in
        ‖ntkGram tanhWitnessSpec tanhWitnessParams tanhWitnessSample‖) := by
      rw [← symmMaxEigenvalue_posSemidef_eq_l2_opNorm
        (ntkGram_posSemidef tanhWitnessSpec tanhWitnessParams tanhWitnessSample)]; exact hntk_max
    have hnn := globalStabilityIndex_nonneg tanhWitnessSpec tanhWitnessParams quadLoss1D
      tanhWitnessSample μ ν
    nlinarith
  exact ⟨hx0, hx1, hne, hp0, hp1, hin0, hntk_ne, hntk_max, hhess_symm, hagree.1, hagree.2,
    hfin_enn, hpos_idx⟩

end Papers.arxiv_2602_01136
