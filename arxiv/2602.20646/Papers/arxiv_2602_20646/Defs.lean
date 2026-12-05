module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boao Kong, Hengrui Zhang, Kun Yuan, "On the
   Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes",
   arXiv:2602.20646 (v1), https://arxiv.org/abs/2602.20646. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20646.Tensors
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Composite Operator Chains, Exact and Perturbed Passes, and Backpropagation Chain Rule

This module formalizes the composite optimization objective, exact and perturbed forward-backward
passes, stochastic gradient descent iterates, backpropagation chain rule, and joint continuity of
intermediate representations and gradients under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2602_20646.WeightSpace`, `Papers.arxiv_2602_20646.OperatorChain`: stacked
  parameter space `ℝ^{d_{w_1}} × ⋯ × ℝ^{d_{w_N}}` and `N`-layer operator chain with regularizer.
* `Papers.arxiv_2602_20646.uncurryOp`, `Papers.arxiv_2602_20646.partialFDeriv₁`,
  `Papers.arxiv_2602_20646.partialFDeriv₂`, `Papers.arxiv_2602_20646.jacobian₁`,
  `Papers.arxiv_2602_20646.jacobian₂`, `Papers.arxiv_2602_20646.fullJacobian`,
  `Papers.arxiv_2602_20646.fullHessian`, `Papers.arxiv_2602_20646.mixedHessian₂₁`,
  `Papers.arxiv_2602_20646.pureHessian₁₁`: local Jacobians and second-order derivative tensors.
* `Papers.arxiv_2602_20646.forwardPass`, `Papers.arxiv_2602_20646.compositeEval`,
  `Papers.arxiv_2602_20646.sampleLoss`, `Papers.arxiv_2602_20646.populationLoss`,
  `Papers.arxiv_2602_20646.backwardPass`, `Papers.arxiv_2602_20646.weightGrad`,
  `Papers.arxiv_2602_20646.regGrad`, `Papers.arxiv_2602_20646.exactSgdStep`: exact passes,
  objectives, gradients, and `hasGradientAt_compositeEval` / `gradient_sampleLoss_eq`.
* `Papers.arxiv_2602_20646.ForwardPert`, `Papers.arxiv_2602_20646.BackwardPert`,
  `Papers.arxiv_2602_20646.pertForwardPass`, `Papers.arxiv_2602_20646.pertBackwardPass`,
  `Papers.arxiv_2602_20646.pertWeightGrad`, `Papers.arxiv_2602_20646.pertSgdStep`,
  `Papers.arxiv_2602_20646.pertSgdIter`: perturbed passes and SGD iterates (Section 1, Eqs. 1–5;
  Section 3.1, `main.tex:218–308, 398–404`).
-/

public section

namespace Papers.arxiv_2602_20646

open MeasureTheory
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### Stacked parameter space and composite operator chains -/

/-- Stacked parameter space `ℝ^{d_{w_1}} × ⋯ × ℝ^{d_{w_N}}` equipped with the `ℓ₂` product norm. -/
abbrev WeightSpace (N : ℕ) (d_w : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d_w i)))

/-- Squared Euclidean norm on `WeightSpace` splits as the sum over layers. -/
theorem norm_weightSpace_sq {N : ℕ} {d_w : Fin N → ℕ} (w : WeightSpace N d_w) :
    ‖w‖ ^ 2 = ∑ i : Fin N, ‖w.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ w

/-- Inner product on `WeightSpace` splits as the sum over layers. -/
theorem inner_weightSpace {N : ℕ} {d_w : Fin N → ℕ} (w w' : WeightSpace N d_w) :
    ⟪w, w'⟫_ℝ = ∑ i : Fin N, ⟪w.ofLp i, w'.ofLp i⟫_ℝ :=
  PiLp.inner_apply w w'

/-- Composite chain of `N` sequential operators `f_i : ℝ^{d_{i-1}} × ℝ^{d_{w_i}} → ℝ^{d_i}`
together with a parameter regularizer `R : WeightSpace N d_w → ℝ`. -/
@[ext]
structure OperatorChain (N : ℕ) (d_y : Fin (N + 1) → ℕ) (d_w : Fin N → ℕ) where
  /-- Component operator `f_i(y_{i-1}, w_i)` for layer `i : Fin N`. -/
  op : (i : Fin N) → EuclideanSpace ℝ (Fin (d_y i.castSucc)) →
    EuclideanSpace ℝ (Fin (d_w i)) → EuclideanSpace ℝ (Fin (d_y i.succ))
  /-- Differentiable regularizer `R(w)` acting on the stacked parameters. -/
  reg : WeightSpace N d_w → ℝ

/-! ### Local Jacobians and second-order derivative tensors -/

/-- Uncurried component operator `f_i : JointInput d_{i-1} d_{w_i} → ℝ^{d_i}`. -/
def uncurryOp {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) :
    JointInput (d_y i.castSucc) (d_w i) → EuclideanSpace ℝ (Fin (d_y i.succ)) :=
  fun z ↦ net.op i z.fst z.snd

/-- Unapplied unfolding equation for `uncurryOp`. -/
theorem uncurryOp_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) :
    uncurryOp net i = fun z ↦ net.op i z.fst z.snd := by rfl

/-- Applying `uncurryOp net i` to `mkJoint y w` equals `net.op i y w`. -/
@[simp] theorem uncurryOp_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    uncurryOp net i (mkJoint y w) = net.op i y w := by simp [uncurryOp_def]

/-- Fréchet derivative of `y ↦ net.op i y w` with respect to the intermediate input `y`. -/
noncomputable def partialFDeriv₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    EuclideanSpace ℝ (Fin (d_y i.castSucc)) →L[ℝ] EuclideanSpace ℝ (Fin (d_y i.succ)) :=
  fderiv ℝ (fun y' ↦ net.op i y' w) y

/-- Unapplied unfolding equation for `partialFDeriv₁`. -/
theorem partialFDeriv₁_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    partialFDeriv₁ net i y w = fderiv ℝ (fun y' ↦ net.op i y' w) y := by rfl

/-- Fréchet derivative of `w ↦ net.op i y w` with respect to the layer parameter `w`. -/
noncomputable def partialFDeriv₂ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    EuclideanSpace ℝ (Fin (d_w i)) →L[ℝ] EuclideanSpace ℝ (Fin (d_y i.succ)) :=
  fderiv ℝ (fun w' ↦ net.op i y w') w

/-- Unapplied unfolding equation for `partialFDeriv₂`. -/
theorem partialFDeriv₂_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    partialFDeriv₂ net i y w = fderiv ℝ (fun w' ↦ net.op i y w') w := by rfl

/-- Jacobian matrix `∇₁ f_i(y, w) ∈ ℝ^{d_i × d_{i-1}}` with respect to input `y`. -/
noncomputable def jacobian₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Matrix (Fin (d_y i.succ)) (Fin (d_y i.castSucc)) ℝ :=
  clmToMatrix (partialFDeriv₁ net i y w)

/-- Unapplied unfolding equation for `jacobian₁`. -/
theorem jacobian₁_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    jacobian₁ net i y w = clmToMatrix (partialFDeriv₁ net i y w) := by rfl

/-- Jacobian matrix `∇₂ f_i(y, w) ∈ ℝ^{d_i × d_{w_i}}` with respect to parameter `w`. -/
noncomputable def jacobian₂ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Matrix (Fin (d_y i.succ)) (Fin (d_w i)) ℝ :=
  clmToMatrix (partialFDeriv₂ net i y w)

/-- Unapplied unfolding equation for `jacobian₂`. -/
theorem jacobian₂_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    jacobian₂ net i y w = clmToMatrix (partialFDeriv₂ net i y w) := by rfl

/-- Standard coordinate basis vector in `JointInput m n` indexed by `Fin (m + n)`. -/
noncomputable def jointBasisVec {m n : ℕ} (k : Fin (m + n)) : JointInput m n :=
  match finSumFinEquiv.symm k with
  | Sum.inl α => mkJoint (EuclideanSpace.single α 1) 0
  | Sum.inr β => mkJoint 0 (EuclideanSpace.single β 1)

/-- Unapplied unfolding equation for `jointBasisVec`. -/
theorem jointBasisVec_def {m n : ℕ} (k : Fin (m + n)) :
    jointBasisVec k = match finSumFinEquiv.symm k with
      | Sum.inl α => mkJoint (EuclideanSpace.single α 1) 0
      | Sum.inr β => mkJoint 0 (EuclideanSpace.single β 1) := by rfl

/-- Full Jacobian matrix `∇ f_i(z) ∈ ℝ^{d_i × (d_{i-1} + d_{w_i})}` at `z = (y, w)`. -/
noncomputable def fullJacobian {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i)) :
    Matrix (Fin (d_y i.succ)) (Fin (d_y i.castSucc + d_w i)) ℝ :=
  Matrix.of fun j k ↦ (fderiv ℝ (uncurryOp net i) z (jointBasisVec k)).ofLp j

/-- Unapplied unfolding equation for `fullJacobian`. -/
theorem fullJacobian_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i)) :
    fullJacobian net i z =
      Matrix.of fun j k ↦ (fderiv ℝ (uncurryOp net i) z (jointBasisVec k)).ofLp j := by rfl

/-- Entrywise formula for `fullJacobian`. -/
@[simp] theorem fullJacobian_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i))
    (j : Fin (d_y i.succ)) (k : Fin (d_y i.castSucc + d_w i)) :
    fullJacobian net i z j k = (fderiv ℝ (uncurryOp net i) z (jointBasisVec k)).ofLp j := by rfl

/-- Full second-order Hessian tensor `∇² f_i(z)` obtained by differentiating `fullJacobian` along
standard basis directions of `JointInput`. -/
noncomputable def fullHessian {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i)) :
    Tensor3 (d_y i.succ) (d_y i.castSucc + d_w i) (d_y i.castSucc + d_w i) :=
  fun j α β ↦ (fderiv ℝ (fullJacobian net i) z (jointBasisVec β)) j α

/-- Unapplied unfolding equation for `fullHessian`. -/
theorem fullHessian_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i)) :
    fullHessian net i z =
      fun j α β ↦ (fderiv ℝ (fullJacobian net i) z (jointBasisVec β)) j α := by rfl

/-- Entrywise formula for `fullHessian`. -/
@[simp] theorem fullHessian_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (z : JointInput (d_y i.castSucc) (d_w i))
    (j : Fin (d_y i.succ)) (α β : Fin (d_y i.castSucc + d_w i)) :
    fullHessian net i z j α β = (fderiv ℝ (fullJacobian net i) z (jointBasisVec β)) j α := by rfl

/-- Mixed second derivative tensor `∇²_{21} f_i(y, w) ∈ ℝ^{d_i × d_{w_i} × d_{i-1}}`, the partial
derivative of `∇₂ f_i(y, w)` with respect to `y`. -/
noncomputable def mixedHessian₂₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Tensor3 (d_y i.succ) (d_w i) (d_y i.castSucc) :=
  fun j α β ↦ (fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y (EuclideanSpace.single β 1)) j α

/-- Unapplied unfolding equation for `mixedHessian₂₁`. -/
theorem mixedHessian₂₁_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    mixedHessian₂₁ net i y w = fun j α β ↦
      (fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y (EuclideanSpace.single β 1)) j α := by rfl

/-- Entrywise formula for `mixedHessian₂₁`. -/
@[simp] theorem mixedHessian₂₁_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (α : Fin (d_w i)) (β : Fin (d_y i.castSucc)) :
    mixedHessian₂₁ net i y w j α β =
      (fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y (EuclideanSpace.single β 1)) j α := by rfl

/-- Pure second derivative tensor `∇²_{11} f_i(y, w) ∈ ℝ^{d_i × d_{i-1} × d_{i-1}}`, the partial
derivative of `∇₁ f_i(y, w)` with respect to `y`. -/
noncomputable def pureHessian₁₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Tensor3 (d_y i.succ) (d_y i.castSucc) (d_y i.castSucc) :=
  fun j α β ↦ (fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y (EuclideanSpace.single β 1)) j α

/-- Unapplied unfolding equation for `pureHessian₁₁`. -/
theorem pureHessian₁₁_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    pureHessian₁₁ net i y w = fun j α β ↦
      (fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y (EuclideanSpace.single β 1)) j α := by rfl

/-- Entrywise formula for `pureHessian₁₁`. -/
@[simp] theorem pureHessian₁₁_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (α β : Fin (d_y i.castSucc)) :
    pureHessian₁₁ net i y w j α β =
      (fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y (EuclideanSpace.single β 1)) j α := by rfl

/-! ### Exact forward/backward passes and chain rule -/

/-- Exact forward pass `y_0 = x`, `y_i = f_i(y_{i-1}, w_i)` through an `OperatorChain`. -/
def forwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) : (k : Fin (N + 1)) → EuclideanSpace ℝ (Fin (d_y k)) :=
  Fin.induction (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun i y ↦ net.op i y (w.ofLp i))

/-- Initial state of the exact forward pass equals `x`. -/
@[simp] theorem forwardPass_zero {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    forwardPass net x w 0 = x :=
  Fin.induction_zero (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun i y ↦ net.op i y (w.ofLp i))

/-- Recursive transition of the exact forward pass at layer `i`. -/
@[simp] theorem forwardPass_succ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (i : Fin N) :
    forwardPass net x w i.succ = net.op i (forwardPass net x w i.castSucc) (w.ofLp i) :=
  Fin.induction_succ (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun j y ↦ net.op j y (w.ofLp j)) i

/-- Scalar composite evaluation `F(x; w) = ⟨y_N, 1⟩`. -/
noncomputable def compositeEval {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    ℝ :=
  ⟪forwardPass net x w (Fin.last N), oneVec (d_y (Fin.last N))⟫_ℝ

/-- Unapplied unfolding equation for `compositeEval`. -/
theorem compositeEval_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    compositeEval net x w = ⟪forwardPass net x w (Fin.last N), oneVec (d_y (Fin.last N))⟫_ℝ := by
  rfl

/-- Sample loss `L(x; w) = F(x; w) + R(w)`. -/
noncomputable def sampleLoss {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    ℝ :=
  compositeEval net x w + net.reg w

/-- Unapplied unfolding equation for `sampleLoss`. -/
theorem sampleLoss_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    sampleLoss net x w = compositeEval net x w + net.reg w := by rfl

/-- Population objective `ℓ(w) = E_{x ~ D}[L(x; w)]`. -/
noncomputable def populationLoss {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (w : WeightSpace N d_w) : ℝ :=
  ∫ x, sampleLoss net x w ∂dataDist

/-- Unapplied unfolding equation for `populationLoss`. -/
theorem populationLoss_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (dataDist : Measure (EuclideanSpace ℝ (Fin (d_y 0))))
    (w : WeightSpace N d_w) :
    populationLoss net dataDist w = ∫ x, sampleLoss net x w ∂dataDist := by rfl

/-- Exact backward adjoint pass `v_N = 1`, `v_{i-1} = ∇₁ f_i(y_{i-1}, w_i)ᵀ v_i`. -/
noncomputable def backwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) : (k : Fin (N + 1)) → EuclideanSpace ℝ (Fin (d_y k)) :=
  Fin.reverseInduction (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    (oneVec (d_y (Fin.last N))) fun i v ↦
      (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i))) v

/-- Terminal condition `v_N = 1` of the exact backward pass. -/
@[simp] theorem backwardPass_last {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    backwardPass net x w (Fin.last N) = oneVec (d_y (Fin.last N)) :=
  Fin.reverseInduction_last

/-- Reverse recurrence of the exact backward pass at layer `i`. -/
@[simp] theorem backwardPass_castSucc {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (i : Fin N) :
    backwardPass net x w i.castSucc =
      (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
        (backwardPass net x w i.succ) :=
  Fin.reverseInduction_castSucc i

/-- Stacked exact weight gradient `u_i = ∇₂ f_i(y_{i-1}, w_i)ᵀ v_i`. -/
noncomputable def weightGrad {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) : WeightSpace N d_w :=
  WithLp.toLp 2 fun i : Fin N ↦
    (ContinuousLinearMap.adjoint
      (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
      (backwardPass net x w i.succ)

/-- Unapplied unfolding equation for `weightGrad`. -/
theorem weightGrad_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    weightGrad net x w = WithLp.toLp 2 fun i : Fin N ↦
      (ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
        (backwardPass net x w i.succ) := by rfl

/-- Layer-`i` coordinate of `weightGrad net x w`. -/
@[simp] theorem weightGrad_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (i : Fin N) :
    (weightGrad net x w).ofLp i =
      (ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
        (backwardPass net x w i.succ) := by rfl

/-- Gradient `r = ∇ R(w)` of the parameter regularizer. -/
noncomputable def regGrad {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (w : WeightSpace N d_w) : WeightSpace N d_w :=
  gradient net.reg w

/-- Unapplied unfolding equation for `regGrad`. -/
theorem regGrad_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (w : WeightSpace N d_w) :
    regGrad net w = gradient net.reg w := by rfl

/-- One step of exact SGD: `w - γ • (u + r)`. -/
noncomputable def exactSgdStep {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) : WeightSpace N d_w :=
  w - γ • (weightGrad net x w + regGrad net w)

/-- Unapplied unfolding equation for `exactSgdStep`. -/
theorem exactSgdStep_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) :
    exactSgdStep net γ x w = w - γ • (weightGrad net x w + regGrad net w) := by rfl

/-- Left coordinate embedding `y ↦ (y, 0)` into `JointInput m n`. -/
noncomputable def jointInlCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] JointInput m n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)

/-- Right coordinate embedding `w ↦ (0, w)` into `JointInput m n`. -/
noncomputable def jointInrCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] JointInput m n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ _ _)

/-- Action of `jointInlCLM` equals `mkJoint y 0`. -/
@[simp] theorem jointInlCLM_apply {m n : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    jointInlCLM m n y = mkJoint y 0 := by rw [mkJoint_def]; rfl

/-- Action of `jointInrCLM` equals `mkJoint 0 w`. -/
@[simp] theorem jointInrCLM_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    jointInrCLM m n w = mkJoint 0 w := by rw [mkJoint_def]; rfl

/-- Joint continuity of `p ↦ mkJoint (f p) (g p)`. -/
theorem continuous_mkJoint {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → EuclideanSpace ℝ (Fin m)} {g : X → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ mkJoint (f x) (g x)) := by
  have heq : (fun x ↦ mkJoint (f x) (g x)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm ∘ fun x ↦ (f x, g x) := by
    ext x; rw [Function.comp_apply, mkJoint_def]; rfl
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp (hf.prodMk hg)

/-- Fréchet derivative of `y' ↦ mkJoint y' w` is `jointInlCLM`. -/
theorem hasFDerivAt_mkJoint_left {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y' ↦ mkJoint y' w) (jointInlCLM m n) y := by
  have hsum : (fun y' ↦ mkJoint y' w) = fun y' ↦ jointInlCLM m n y' + mkJoint 0 w := by
    ext y'; simp [← mkJoint_add]
  rw [hsum]
  simpa using (jointInlCLM m n).hasFDerivAt.add_const (mkJoint 0 w)

/-- Fréchet derivative of `w' ↦ mkJoint y w'` is `jointInrCLM`. -/
theorem hasFDerivAt_mkJoint_right {m n : ℕ}
    (y : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w' ↦ mkJoint y w') (jointInrCLM m n) w := by
  have hsum : (fun w' ↦ mkJoint y w') = fun w' ↦ jointInrCLM m n w' + mkJoint y 0 := by
    ext w'; simp [← mkJoint_add]
  rw [hsum]
  simpa using (jointInrCLM m n).hasFDerivAt.add_const (mkJoint y 0)

/-- `partialFDeriv₁` factors through `fderiv ℝ (uncurryOp net i)` and `jointInlCLM`. -/
theorem partialFDeriv₁_eq_comp {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hdiff : Differentiable ℝ (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    partialFDeriv₁ net i y w =
      (fderiv ℝ (uncurryOp net i) (mkJoint y w)).comp (jointInlCLM _ _) := by
  have hF := (hdiff (mkJoint y w)).hasFDerivAt
  have hcomp : HasFDerivAt (fun y' ↦ net.op i y' w)
      ((fderiv ℝ (uncurryOp net i) (mkJoint y w)).comp (jointInlCLM _ _)) y := by
    have hfun : (fun y' ↦ net.op i y' w) = uncurryOp net i ∘ fun y' ↦ mkJoint y' w := by
      ext y' j; simp [uncurryOp_apply]
    rw [hfun]
    exact hF.comp y (hasFDerivAt_mkJoint_left y w)
  rw [partialFDeriv₁_def, hcomp.fderiv]

/-- `partialFDeriv₂` factors through `fderiv ℝ (uncurryOp net i)` and `jointInrCLM`. -/
theorem partialFDeriv₂_eq_comp {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hdiff : Differentiable ℝ (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    partialFDeriv₂ net i y w =
      (fderiv ℝ (uncurryOp net i) (mkJoint y w)).comp (jointInrCLM _ _) := by
  have hF := (hdiff (mkJoint y w)).hasFDerivAt
  have hcomp : HasFDerivAt (fun w' ↦ net.op i y w')
      ((fderiv ℝ (uncurryOp net i) (mkJoint y w)).comp (jointInrCLM _ _)) w := by
    have hfun : (fun w' ↦ net.op i y w') = uncurryOp net i ∘ fun w' ↦ mkJoint y w' := by
      ext w' j; simp [uncurryOp_apply]
    rw [hfun]
    exact hF.comp w (hasFDerivAt_mkJoint_right y w)
  rw [partialFDeriv₂_def, hcomp.fderiv]

/-- Backpropagation chain rule: for smooth component operators, `weightGrad net x w` is the exact
gradient of `compositeEval net x` at `w`. -/
theorem hasGradientAt_compositeEval {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
    (hdiff : ∀ i : Fin N, Differentiable ℝ (uncurryOp net i)) :
    HasGradientAt (compositeEval net x) (weightGrad net x w) w := by
  have hfwd : ∀ k : Fin (N + 1),
      ∃ D : WeightSpace N d_w →L[ℝ] EuclideanSpace ℝ (Fin (d_y k)),
        HasFDerivAt (fun w' ↦ forwardPass net x w' k) D w ∧
        ∀ dw : WeightSpace N d_w,
          ⟪D dw, backwardPass net x w k⟫_ℝ =
            ∑ i : Fin N, if (i : ℕ) < (k : ℕ) then
              ⟪(weightGrad net x w).ofLp i, dw.ofLp i⟫_ℝ else 0 := by
    intro k
    refine Fin.induction ?_ ?_ k
    · refine ⟨0, by simpa only [forwardPass_zero] using hasFDerivAt_const x w, fun _ ↦ by simp⟩
    · intro i ⟨D_i, hD_i, hinner_i⟩
      let proj_i : WeightSpace N d_w →L[ℝ] EuclideanSpace ℝ (Fin (d_w i)) :=
        (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
      let D_succ : WeightSpace N d_w →L[ℝ] EuclideanSpace ℝ (Fin (d_y i.succ)) :=
        (partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i)).comp D_i +
        (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)).comp proj_i
      refine ⟨D_succ, ?_, ?_⟩
      · have hpair : HasFDerivAt
            (fun w' ↦ mkJoint (forwardPass net x w' i.castSucc) (w'.ofLp i))
            ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
              (D_i.prod proj_i)) w := by
          have h1 : HasFDerivAt (fun w' ↦ (forwardPass net x w' i.castSucc, w'.ofLp i))
              (D_i.prod proj_i) w := hD_i.prodMk proj_i.hasFDerivAt
          have heq : (fun w' ↦ mkJoint (forwardPass net x w' i.castSucc) (w'.ofLp i)) =
              (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘
                fun w' ↦ (forwardPass net x w' i.castSucc, w'.ofLp i) := by
            ext w'; rw [Function.comp_apply, mkJoint_def]; rfl
          rw [heq]
          exact
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.hasFDerivAt.comp
              w h1
        have hF := (hdiff i (mkJoint (forwardPass net x w i.castSucc) (w.ofLp i))).hasFDerivAt
        have hcomp := hF.comp w hpair
        have heq_fun : (fun w' ↦ forwardPass net x w' i.succ) =
            (uncurryOp net i) ∘ fun w' ↦ mkJoint (forwardPass net x w' i.castSucc) (w'.ofLp i) := by
          ext w' j; simp [forwardPass_succ]
        rw [heq_fun]
        convert hcomp using 1
        ext dw j
        have hv : ((WithLp.prodContinuousLinearEquiv 2 ℝ
            (EuclideanSpace ℝ (Fin (d_y i.castSucc)))
            (EuclideanSpace ℝ (Fin (d_w i)))).symm.toContinuousLinearMap
              ((D_i.prod proj_i) dw)) =
            jointInlCLM _ _ (D_i dw) + jointInrCLM _ _ (proj_i dw) := by
          rw [jointInlCLM_apply, jointInrCLM_apply, ← mkJoint_add, add_zero, zero_add, mkJoint_def]
          rfl
        simp only [D_succ, add_apply, ContinuousLinearMap.comp_apply,
          partialFDeriv₁_eq_comp net i (hdiff i), partialFDeriv₂_eq_comp net i (hdiff i)]
        rw [← map_add, ← hv]
      · intro dw
        have hsplit : ⟪D_succ dw, backwardPass net x w i.succ⟫_ℝ =
            ⟪D_i dw, backwardPass net x w i.castSucc⟫_ℝ +
              ⟪(weightGrad net x w).ofLp i, dw.ofLp i⟫_ℝ := by
          simp only [D_succ, add_apply, ContinuousLinearMap.comp_apply,
            inner_add_left, backwardPass_castSucc, weightGrad_apply]
          rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
          congr 1; rw [real_inner_comm]; rfl
        rw [hsplit, hinner_i dw]
        have hsplit_ite : ∀ j : Fin N,
            (if (j : ℕ) < (i.succ : ℕ) then ⟪(weightGrad net x w).ofLp j, dw.ofLp j⟫_ℝ else 0) =
            (if (j : ℕ) < (i.castSucc : ℕ) then
              ⟪(weightGrad net x w).ofLp j, dw.ofLp j⟫_ℝ else 0) +
            (if j = i then ⟪(weightGrad net x w).ofLp j, dw.ofLp j⟫_ℝ else 0) := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp
          · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
            by_cases hlt : (j : ℕ) < (i : ℕ) <;>
              simp [hji, hlt, Fin.val_succ, show (j : ℕ) < i + 1 ↔ (j : ℕ) < i by omega]
        simp_rw [hsplit_ite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨D, hD, hinner⟩ := hfwd (Fin.last N)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (compositeEval net x)
      ((innerSL ℝ (oneVec (d_y (Fin.last N)))).comp D) w := by
    have heq : compositeEval net x =
        fun w' ↦ ⟪oneVec (d_y (Fin.last N)), forwardPass net x w' (Fin.last N)⟫_ℝ := by
      ext w'; rw [compositeEval_def, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ (oneVec (d_y (Fin.last N)))).hasFDerivAt.comp w hD
  convert hcomp using 1
  ext dw
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rw [← backwardPass_last net x w, real_inner_comm (D dw), hinner dw, inner_weightSpace]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  simp [i.isLt]

/-- Exact sample gradient identity `∇ L(x; w) = weightGrad net x w + regGrad net w`. -/
theorem gradient_sampleLoss_eq {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
    (hdiff : ∀ i : Fin N, Differentiable ℝ (uncurryOp net i))
    (hreg : DifferentiableAt ℝ net.reg w) :
    gradient (sampleLoss net x) w = weightGrad net x w + regGrad net w := by
  have hF := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_compositeEval net x w hdiff)
  have hR := hasGradientAt_iff_hasFDerivAt.mp hreg.hasGradientAt
  have hsum : HasGradientAt (sampleLoss net x) (weightGrad net x w + regGrad net w) w := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    have hfun : sampleLoss net x = fun w' ↦ compositeEval net x w' + net.reg w' := by
      ext w'; exact sampleLoss_def net x w'
    rw [hfun]
    exact hF.add hR
  rw [regGrad_def]
  exact hsum.gradient

/-! ### Perturbed forward/backward passes and perturbed SGD iterates -/

/-- Forward perturbation vector family `(δ_1, …, δ_N)` with `δ_i ∈ ℝ^{d_i}`. -/
abbrev ForwardPert (N : ℕ) (d_y : Fin (N + 1) → ℕ) : Type :=
  (i : Fin N) → EuclideanSpace ℝ (Fin (d_y i.succ))

/-- Backward perturbation vector family `(ε_1, …, ε_N)` with `ε_i ∈ ℝ^{d_{i-1}}`. -/
abbrev BackwardPert (N : ℕ) (d_y : Fin (N + 1) → ℕ) : Type :=
  (i : Fin N) → EuclideanSpace ℝ (Fin (d_y i.castSucc))

/-- Perturbed forward pass `ỹ_0 = x`, `ỹ_i = f_i(ỹ_{i-1}, w_i) + δ_i`. -/
def pertForwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) :
    (k : Fin (N + 1)) → EuclideanSpace ℝ (Fin (d_y k)) :=
  Fin.induction (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun i y ↦ net.op i y (w.ofLp i) + δ i)

/-- Initial state of the perturbed forward pass equals `x`. -/
@[simp] theorem pertForwardPass_zero {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) :
    pertForwardPass net x w δ 0 = x :=
  Fin.induction_zero (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun i y ↦ net.op i y (w.ofLp i) + δ i)

/-- Recursive transition of the perturbed forward pass at layer `i`. -/
@[simp] theorem pertForwardPass_succ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (i : Fin N) :
    pertForwardPass net x w δ i.succ =
      net.op i (pertForwardPass net x w δ i.castSucc) (w.ofLp i) + δ i :=
  Fin.induction_succ (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    x (fun j y ↦ net.op j y (w.ofLp j) + δ j) i

/-- Perturbed backward pass `ṽ_N = 1`, `ṽ_{i-1} = ∇₁ f_i(ỹ_{i-1}, w_i)ᵀ ṽ_i + ε_i`. -/
noncomputable def pertBackwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    (k : Fin (N + 1)) → EuclideanSpace ℝ (Fin (d_y k)) :=
  Fin.reverseInduction (motive := fun k ↦ EuclideanSpace ℝ (Fin (d_y k)))
    (oneVec (d_y (Fin.last N))) fun i v ↦
      (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (pertForwardPass net x w δ i.castSucc) (w.ofLp i))) v + ε i

/-- Terminal condition `ṽ_N = 1` of the perturbed backward pass. -/
@[simp] theorem pertBackwardPass_last {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    pertBackwardPass net x w δ ε (Fin.last N) = oneVec (d_y (Fin.last N)) :=
  Fin.reverseInduction_last

/-- Reverse recurrence of the perturbed backward pass at layer `i`. -/
@[simp] theorem pertBackwardPass_castSucc {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) (i : Fin N) :
    pertBackwardPass net x w δ ε i.castSucc =
      (ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (pertForwardPass net x w δ i.castSucc) (w.ofLp i)))
        (pertBackwardPass net x w δ ε i.succ) + ε i :=
  Fin.reverseInduction_castSucc i

/-- Stacked perturbed weight gradient `ũ_i = ∇₂ f_i(ỹ_{i-1}, w_i)ᵀ ṽ_i`. -/
noncomputable def pertWeightGrad {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    WeightSpace N d_w :=
  WithLp.toLp 2 fun i : Fin N ↦
    (ContinuousLinearMap.adjoint
      (partialFDeriv₂ net i (pertForwardPass net x w δ i.castSucc) (w.ofLp i)))
      (pertBackwardPass net x w δ ε i.succ)

/-- Unapplied unfolding equation for `pertWeightGrad`. -/
theorem pertWeightGrad_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    pertWeightGrad net x w δ ε = WithLp.toLp 2 fun i : Fin N ↦
      (ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i (pertForwardPass net x w δ i.castSucc) (w.ofLp i)))
        (pertBackwardPass net x w δ ε i.succ) := by rfl

/-- Layer-`i` coordinate of `pertWeightGrad net x w δ ε`. -/
@[simp] theorem pertWeightGrad_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) (i : Fin N) :
    (pertWeightGrad net x w δ ε).ofLp i =
      (ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i (pertForwardPass net x w δ i.castSucc) (w.ofLp i)))
        (pertBackwardPass net x w δ ε i.succ) := by rfl

/-- One step of perturbed SGD: `w - γ • (ũ + r)`. -/
noncomputable def pertSgdStep {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    WeightSpace N d_w :=
  w - γ • (pertWeightGrad net x w δ ε + regGrad net w)

/-- Unapplied unfolding equation for `pertSgdStep`. -/
theorem pertSgdStep_def {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (δ : ForwardPert N d_y) (ε : BackwardPert N d_y) :
    pertSgdStep net γ x w δ ε = w - γ • (pertWeightGrad net x w δ ε + regGrad net w) := by rfl

/-- Stochastic trajectory `w^(t)` generated by perturbed SGD from initialization `w₀`. -/
noncomputable def pertSgdIter {Ω : Type*} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
    (w₀ : WeightSpace N d_w) : ℕ → Ω → WeightSpace N d_w
  | 0, _ => w₀
  | t + 1, ω => pertSgdStep net γ (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω)

/-- Initial iterate `w^(0) = w₀`. -/
@[simp] theorem pertSgdIter_zero {Ω : Type*} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
    (w₀ : WeightSpace N d_w) (ω : Ω) :
    pertSgdIter net γ x δ ε w₀ 0 ω = w₀ := by rfl

/-- One-step recursion for `pertSgdIter`. -/
@[simp] theorem pertSgdIter_succ {Ω : Type*} {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin (d_y 0)))
    (δ : ℕ → Ω → ForwardPert N d_y) (ε : ℕ → Ω → BackwardPert N d_y)
    (w₀ : WeightSpace N d_w) (t : ℕ) (ω : Ω) :
    pertSgdIter net γ x δ ε w₀ (t + 1) ω =
      pertSgdStep net γ (x t ω) (pertSgdIter net γ x δ ε w₀ t ω) (δ t ω) (ε t ω) := by rfl

/-- Zero forward perturbations recover the exact forward pass. -/
@[simp] theorem pertForwardPass_zero_pert {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (k : Fin (N + 1)) :
    pertForwardPass net x w (fun _ ↦ 0) k = forwardPass net x w k :=
  Fin.induction (by simp) (fun i ih ↦ by simp [ih]) k

/-- Zero forward and backward perturbations recover the exact backward pass. -/
@[simp] theorem pertBackwardPass_zero_pert {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) (k : Fin (N + 1)) :
    pertBackwardPass net x w (fun _ ↦ 0) (fun _ ↦ 0) k = backwardPass net x w k :=
  Fin.reverseInduction (by simp) (fun i ih ↦ by simp [ih]) k

/-- Zero perturbations recover the exact weight gradient. -/
@[simp] theorem pertWeightGrad_zero_pert {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    pertWeightGrad net x w (fun _ ↦ 0) (fun _ ↦ 0) = weightGrad net x w := by
  ext i j; simp

/-- Zero perturbations recover the exact SGD update. -/
@[simp] theorem pertSgdStep_zero_pert {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (γ : ℝ) (x : EuclideanSpace ℝ (Fin (d_y 0)))
    (w : WeightSpace N d_w) :
    pertSgdStep net γ x w (fun _ ↦ 0) (fun _ ↦ 0) = exactSgdStep net γ x w := by
  simp [pertSgdStep_def, exactSgdStep_def]

/-! ### Continuity of derivatives and passes -/

/-- Continuity of `z ↦ partialFDeriv₁ net i z.fst z.snd` for `C^1` component operators. -/
theorem continuous_partialFDeriv₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun z : JointInput (d_y i.castSucc) (d_w i) ↦
      partialFDeriv₁ net i z.fst z.snd) := by
  have heq : (fun z : JointInput (d_y i.castSucc) (d_w i) ↦ partialFDeriv₁ net i z.fst z.snd) =
      fun z ↦ (fderiv ℝ (uncurryOp net i) z).comp (jointInlCLM _ _) := by
    ext z v j
    rw [partialFDeriv₁_eq_comp net i (hc.differentiable one_ne_zero), mkJoint_eta]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ _ _ _).flip (jointInlCLM _ _)).continuous.comp
    (hc.continuous_fderiv one_ne_zero)

/-- Continuity of `z ↦ partialFDeriv₂ net i z.fst z.snd` for `C^1` component operators. -/
theorem continuous_partialFDeriv₂ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun z : JointInput (d_y i.castSucc) (d_w i) ↦
      partialFDeriv₂ net i z.fst z.snd) := by
  have heq : (fun z : JointInput (d_y i.castSucc) (d_w i) ↦ partialFDeriv₂ net i z.fst z.snd) =
      fun z ↦ (fderiv ℝ (uncurryOp net i) z).comp (jointInrCLM _ _) := by
    ext z v j
    rw [partialFDeriv₂_eq_comp net i (hc.differentiable one_ne_zero), mkJoint_eta]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ _ _ _).flip (jointInrCLM _ _)).continuous.comp
    (hc.continuous_fderiv one_ne_zero)

/-- Joint continuity of the exact forward pass in `(x, w)`. -/
theorem continuous_forwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hc : ∀ i : Fin N, Continuous (uncurryOp net i))
    (k : Fin (N + 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      forwardPass net p.1 p.2 k) := by
  refine Fin.induction (by simpa only [forwardPass_zero] using continuous_fst) (fun i ih ↦ ?_) k
  have hpair := continuous_mkJoint ih ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hcomp : Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      uncurryOp net i (mkJoint (forwardPass net p.1 p.2 i.castSucc) (p.2.ofLp i))) :=
    (hc i).comp hpair
  simpa only [forwardPass_succ, uncurryOp_apply] using hcomp

/-- Joint continuity of the exact backward pass in `(x, w)`. -/
theorem continuous_backwardPass {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i))
    (k : Fin (N + 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      backwardPass net p.1 p.2 k) := by
  refine Fin.reverseInduction (by simpa only [backwardPass_last] using continuous_const)
    (fun i ih ↦ ?_) k
  have hfwd := continuous_mkJoint
    (continuous_forwardPass net (fun j ↦ (hc j).continuous) i.castSucc)
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hadj : Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i (forwardPass net p.1 p.2 i.castSucc) (p.2.ofLp i))) := by
    have h1 := ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_partialFDeriv₁ net i (hc i)).comp hfwd)
    simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using h1
  simpa only [backwardPass_castSucc] using hadj.clm_apply ih

/-- Joint continuity of the exact weight gradient in `(x, w)`. -/
theorem continuous_weightGrad {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (hc : ∀ i : Fin N, ContDiff ℝ 1 (uncurryOp net i)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      weightGrad net p.1 p.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hfwd := continuous_mkJoint
    (continuous_forwardPass net (fun j ↦ (hc j).continuous) i.castSucc)
    ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
  have hadj : Continuous (fun p : EuclideanSpace ℝ (Fin (d_y 0)) × WeightSpace N d_w ↦
      ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i (forwardPass net p.1 p.2 i.castSucc) (p.2.ofLp i))) := by
    have h1 := ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_partialFDeriv₂ net i (hc i)).comp hfwd)
    simpa only [Function.comp_def, mkJoint_fst, mkJoint_snd] using h1
  exact hadj.clm_apply (continuous_backwardPass net hc i.succ)

end Papers.arxiv_2602_20646
