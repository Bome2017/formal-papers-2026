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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Feedforward Network Jacobians and Product Linearization

This module formalizes the Jacobian linearization and almost-everywhere product factorization of
deep feedforward neural networks on Euclidean spaces, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01136.evalPrefixEuclidean`, `Papers.arxiv_2602_01136.mlpEuclidean`, and
  `Papers.arxiv_2602_01136.preActivation` — Euclidean realizations of `MLPSpec ℝ L` prefix
  evaluations, full network realizations, and pre-activation vectors.
* `Papers.arxiv_2602_01136.layerDerivDiag`, `Papers.arxiv_2602_01136.prefixProductJacobian`,
  and `Papers.arxiv_2602_01136.productJacobian` — diagonal derivative gating matrices and the
  end-to-end product operator `\mathcal{P}(x) = W_L D_{L-1}(x) W_{L-1} \cdots D_1(x) W_1`.
* `Papers.arxiv_2602_01136.inputJacobian` — coordinate matrix of the Fréchet derivative
  `fderiv ℝ (mlpEuclidean A θ) x`, preserving the `ℓ²` operator norm (`l2_opNorm_inputJacobian`).
* `Papers.arxiv_2602_01136.hasFDerivAt_mlpEuclidean_of_differentiableAt` and
  `Papers.arxiv_2602_01136.inputJacobian_eq_productJacobian_of_differentiableAt` — pointwise
  chain-rule factorization when every hidden activation is differentiable at the pre-activations.
* `Papers.arxiv_2602_01136.contDiff_mlpEuclidean`,
  `Papers.arxiv_2602_01136.locallyLipschitz_mlpEuclidean`, and
  `Papers.arxiv_2602_01136.l2_opNorm_productJacobian_le` — `C^n` smoothness, local Lipschitz
  regularity, and `ℓ²` operator-norm bounds for the product Jacobian.
* `Papers.arxiv_2602_01136.ae_differentiableAt_mlpEuclidean` and
  `Papers.arxiv_2602_01136.ae_inputJacobian_eq_productJacobian` — Rademacher differentiability
  and Lebesgue almost-everywhere equality `J_f(x) = \mathcal{P}(x)` for locally Lipschitz
  activations with no extra non-singularity assumptions on weight matrices or biases.
* `Papers.arxiv_2602_01136.tanhWitnessSpec` and `Papers.arxiv_2602_01136.tanhWitnessParams` —
  a concrete non-degenerate depth-2 `2 → 2 → 1` `tanh` MLP witness.

## Source correspondence

Corresponds to Section 2 (`\label{sec:prelim}`, `\eqref{eq:analytic-decomposition}`,
`\eqref{eq:jacobian-def}`, `\eqref{eq:prod-operator-prelim}`) of
`preprint.tex` (`arXiv:2602.01136v1`). Since every locally
Lipschitz scalar function on `ℝ` is differentiable almost everywhere by Rademacher's theorem,
the almost-everywhere differentiability assumption on activations follows automatically from local
Lipschitzness.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### Euclidean MLP realization and pre-activations -/

/-- The `i`-th prefix evaluation of an `MLPSpec ℝ L` viewed as a map between Euclidean spaces. -/
def evalPrefixEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) : EuclideanSpace ℝ (Fin (A.width i)) :=
  WithLp.toLp 2 (A.evalPrefix θ x.ofLp i)

/-- Defining equation for `evalPrefixEuclidean`. -/
theorem evalPrefixEuclidean_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    evalPrefixEuclidean A θ i x = WithLp.toLp 2 (A.evalPrefix θ x.ofLp i) :=
  rfl

/-- Underlying `Fin`-indexed vector of `evalPrefixEuclidean`. -/
@[simp]
theorem ofLp_evalPrefixEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (evalPrefixEuclidean A θ i x).ofLp = A.evalPrefix θ x.ofLp i :=
  rfl

/-- Coordinatewise evaluation of `evalPrefixEuclidean`. -/
@[simp]
theorem evalPrefixEuclidean_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters) (i : Fin (L + 1))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (j : Fin (A.width i)) :
    evalPrefixEuclidean A θ i x j = A.evalPrefix θ x.ofLp i j :=
  rfl

/-- The zeroth Euclidean prefix evaluation is the identity on the input space. -/
@[simp]
theorem evalPrefixEuclidean_zero {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    evalPrefixEuclidean A θ 0 x = x := by
  ext j
  simp

/-- The pre-activation vector at layer `i : Fin L` for input `x`. -/
def preActivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    EuclideanSpace ℝ (Fin (A.width i.succ)) :=
  WithLp.toLp 2 ((θ i).1 *ᵥ A.evalPrefix θ x.ofLp i.castSucc + (θ i).2)

/-- Defining equation for `preActivation`. -/
theorem preActivation_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    preActivation A θ x i =
      WithLp.toLp 2 ((θ i).1 *ᵥ A.evalPrefix θ x.ofLp i.castSucc + (θ i).2) :=
  rfl

/-- Underlying `Fin`-indexed vector of `preActivation`. -/
@[simp]
theorem ofLp_preActivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    (preActivation A θ x i).ofLp = (θ i).1 *ᵥ A.evalPrefix θ x.ofLp i.castSucc + (θ i).2 :=
  rfl

/-- Coordinatewise evaluation of `preActivation`. -/
@[simp]
theorem preActivation_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (j : Fin (A.width i.succ)) :
    preActivation A θ x i j =
      ((θ i).1 *ᵥ A.evalPrefix θ x.ofLp i.castSucc) j + (θ i).2 j :=
  rfl

/-- Euclidean expression for `preActivation` via `Matrix.toEuclideanLin`. -/
theorem preActivation_eq_toEuclideanLin {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    preActivation A θ x i =
      (θ i).1.toEuclideanLin (evalPrefixEuclidean A θ i.castSucc x) + WithLp.toLp 2 (θ i).2 := by
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Recursive step for `evalPrefixEuclidean` in terms of `preActivation`. -/
@[simp]
theorem evalPrefixEuclidean_succ {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    evalPrefixEuclidean A θ i.succ x =
      WithLp.toLp 2 (fun j ↦ A.layerActivation i (preActivation A θ x i j)) := by
  ext j
  simp

/-- Coordinatewise recursive step for `evalPrefixEuclidean`. -/
theorem evalPrefixEuclidean_succ_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (j : Fin (A.width i.succ)) :
    evalPrefixEuclidean A θ i.succ x j = A.layerActivation i (preActivation A θ x i j) := by
  simp

/-- The full Euclidean realization of an `MLPSpec ℝ L` at parameters `θ`. -/
def mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    EuclideanSpace ℝ (Fin (A.width (Fin.last L))) :=
  evalPrefixEuclidean A θ (Fin.last L) x

/-- Defining equation for `mlpEuclidean`. -/
theorem mlpEuclidean_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpEuclidean A θ x = evalPrefixEuclidean A θ (Fin.last L) x :=
  rfl

/-- Bridge from `mlpEuclidean` to `MLPSpec.realize`. -/
theorem mlpEuclidean_eq_toLp_realize {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpEuclidean A θ x = WithLp.toLp 2 (A.realize θ x.ofLp) := by
  rw [mlpEuclidean_def, evalPrefixEuclidean_def, MLPSpec.realize_def]

/-- Underlying `Fin`-indexed output vector of `mlpEuclidean`. -/
@[simp]
theorem ofLp_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (mlpEuclidean A θ x).ofLp = A.realize θ x.ofLp := by
  rw [mlpEuclidean_eq_toLp_realize]

/-- Coordinatewise evaluation of `mlpEuclidean`. -/
@[simp]
theorem mlpEuclidean_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (j : Fin (A.width (Fin.last L))) :
    mlpEuclidean A θ x j = A.realize θ x.ofLp j := by
  rw [mlpEuclidean_eq_toLp_realize]

/-- A depth-zero Euclidean MLP realizes the identity map. -/
@[simp]
theorem mlpEuclidean_depth_zero (A : MLPSpec ℝ 0) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpEuclidean A θ x = x := by
  ext j
  simp

/-- Positive-depth Euclidean MLP applies an affine output layer to the last hidden prefix. -/
theorem mlpEuclidean_succ {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpEuclidean A θ x =
      (θ (Fin.last L)).1.toEuclideanLin (evalPrefixEuclidean A θ (Fin.last L).castSucc x) +
        WithLp.toLp 2 (θ (Fin.last L)).2 := by
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, MLPSpec.realize_succ]

/-- A depth-one Euclidean MLP realizes a single affine transformation. -/
@[simp]
theorem mlpEuclidean_depth_one (A : MLPSpec ℝ 1) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    mlpEuclidean A θ x = (θ 0).1.toEuclideanLin x + WithLp.toLp 2 (θ 0).2 := by
  simpa using mlpEuclidean_succ A θ x

/-! ### Diagonal activation derivatives, product Jacobian, and coordinate Jacobian -/

/-- The diagonal matrix of activation derivatives at the pre-activations of layer `i`. -/
noncomputable def layerDerivDiag {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    Matrix (Fin (A.width i.succ)) (Fin (A.width i.succ)) ℝ :=
  Matrix.diagonal (fun j ↦ deriv (A.layerActivation i) (preActivation A θ x i j))

/-- Defining equation for `layerDerivDiag`. -/
theorem layerDerivDiag_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    layerDerivDiag A θ x i =
      Matrix.diagonal (fun j ↦ deriv (A.layerActivation i) (preActivation A θ x i j)) :=
  rfl

/-- Entrywise formula for `layerDerivDiag`. -/
@[simp]
theorem layerDerivDiag_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (j k : Fin (A.width i.succ)) :
    layerDerivDiag A θ x i j k =
      if j = k then deriv (A.layerActivation i) (preActivation A θ x i j) else 0 := by
  simp [layerDerivDiag, Matrix.diagonal_apply]

/-- Diagonal entry of `layerDerivDiag`. -/
theorem layerDerivDiag_diag {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (j : Fin (A.width i.succ)) :
    layerDerivDiag A θ x i j j = deriv (A.layerActivation i) (preActivation A θ x i j) := by
  simp

/-- At any layer below the output, `layerDerivDiag` differentiates the hidden activation. -/
theorem layerDerivDiag_of_lt {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (hi : i.val + 1 < L) :
    layerDerivDiag A θ x i = Matrix.diagonal
      (fun j ↦ deriv (A.activation ⟨i.val, by omega⟩) (preActivation A θ x i j)) := by
  simp [layerDerivDiag, A.layerActivation_of_lt i hi]

/-- At the output layer (`i.val + 1 = L`), `layerDerivDiag` is the identity matrix. -/
theorem layerDerivDiag_of_val_add_one_eq {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) (hi : i.val + 1 = L) :
    layerDerivDiag A θ x i = 1 := by
  ext j k
  simp [A.layerActivation_of_val_add_one_eq i hi, Matrix.one_apply]

/-- In depth `L + 1`, `layerDerivDiag` at `i.castSucc` differentiates `A.activation i`. -/
@[simp]
theorem layerDerivDiag_castSucc {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    layerDerivDiag A θ x i.castSucc =
      Matrix.diagonal (fun j ↦ deriv (A.activation i) (preActivation A θ x i.castSucc j)) := by
  simp [layerDerivDiag]

/-- In depth `L + 1`, the output-layer `layerDerivDiag` is the identity matrix. -/
@[simp]
theorem layerDerivDiag_last {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    layerDerivDiag A θ x (Fin.last L) = 1 :=
  layerDerivDiag_of_val_add_one_eq A θ x (Fin.last L) (by simp)

/-- The prefix product Jacobian up to layer `i`, defined inductively by left-multiplying by
`layerDerivDiag A θ x i * (θ i).1`. -/
noncomputable def prefixProductJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (i : Fin (L + 1)) → Matrix (Fin (A.width i)) (Fin (A.width 0)) ℝ :=
  Fin.induction (1 : Matrix (Fin (A.width 0)) (Fin (A.width 0)) ℝ)
    (fun i prev ↦ layerDerivDiag A θ x i * (θ i).1 * prev)

/-- Defining equation for `prefixProductJacobian`. -/
theorem prefixProductJacobian_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    prefixProductJacobian A θ x =
      Fin.induction (1 : Matrix (Fin (A.width 0)) (Fin (A.width 0)) ℝ)
        (fun i prev ↦ layerDerivDiag A θ x i * (θ i).1 * prev) :=
  rfl

/-- At layer `0`, `prefixProductJacobian` is the identity matrix. -/
@[simp]
theorem prefixProductJacobian_zero {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    prefixProductJacobian A θ x 0 = 1 :=
  Fin.induction_zero ..

/-- Recursive step for `prefixProductJacobian`. -/
@[simp]
theorem prefixProductJacobian_succ {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    prefixProductJacobian A θ x i.succ =
      layerDerivDiag A θ x i * (θ i).1 * prefixProductJacobian A θ x i.castSucc :=
  Fin.induction_succ ..

/-- The end-to-end product Jacobian operator `\mathcal{P}(x)` of an `MLPSpec ℝ L`. -/
noncomputable def productJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ :=
  prefixProductJacobian A θ x (Fin.last L)

/-- Defining equation for `productJacobian`. -/
theorem productJacobian_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    productJacobian A θ x = prefixProductJacobian A θ x (Fin.last L) :=
  rfl

/-- At depth `0`, `productJacobian` is the identity matrix. -/
@[simp]
theorem productJacobian_depth_zero (A : MLPSpec ℝ 0) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    productJacobian A θ x = (1 : Matrix (Fin (A.width 0)) (Fin (A.width 0)) ℝ) :=
  prefixProductJacobian_zero A θ x

/-- In positive depth `L + 1`, the final factor in `productJacobian` has no diagonal gating
matrix. -/
theorem productJacobian_succ {L : ℕ} (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    productJacobian A θ x =
      (θ (Fin.last L)).1 * prefixProductJacobian A θ x (Fin.last L).castSucc := by
  rw [productJacobian_def]
  change prefixProductJacobian A θ x (Fin.last L).succ = _
  rw [prefixProductJacobian_succ, layerDerivDiag_last, Matrix.one_mul]

/-- In depth `1`, `productJacobian` is the single layer weight matrix `(θ 0).1`. -/
@[simp]
theorem productJacobian_depth_one (A : MLPSpec ℝ 1) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    productJacobian A θ x = (θ 0).1 := by
  rw [productJacobian_succ]
  simp

/-- The input Jacobian matrix `J_f(x)` obtained from the Fréchet derivative of `mlpEuclidean A θ`
in the standard orthonormal bases of the input and output Euclidean spaces. -/
noncomputable def inputJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Matrix (Fin (A.width (Fin.last L))) (Fin (A.width 0)) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (A.width 0)) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin (A.width (Fin.last L))) ℝ).toBasis
    (fderiv ℝ (mlpEuclidean A θ) x).toLinearMap

/-- Defining equation for `inputJacobian`. -/
theorem inputJacobian_def {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    inputJacobian A θ x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (A.width 0)) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin (A.width (Fin.last L))) ℝ).toBasis
        (fderiv ℝ (mlpEuclidean A θ) x).toLinearMap :=
  rfl

/-- Entrywise formula for `inputJacobian` in terms of directional Fréchet derivatives along
standard basis vectors. -/
theorem inputJacobian_apply {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (i : Fin (A.width (Fin.last L))) (j : Fin (A.width 0)) :
    inputJacobian A θ x i j =
      fderiv ℝ (mlpEuclidean A θ) x (EuclideanSpace.single j 1) i := by
  rw [inputJacobian_def, LinearMap.toMatrix_apply]
  simp

/-- `Matrix.toEuclideanLin` sends `inputJacobian A θ x` back to the Fréchet derivative linear
map. -/
@[simp]
theorem toEuclideanLin_inputJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (inputJacobian A θ x).toEuclideanLin = (fderiv ℝ (mlpEuclidean A θ) x).toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, inputJacobian_def, Matrix.toLin_toMatrix]

/-- The continuous linear map induced by `inputJacobian A θ x` equals
`fderiv ℝ (mlpEuclidean A θ) x`. -/
theorem toContinuousLinearMap_toEuclideanLin_inputJacobian {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    (inputJacobian A θ x).toEuclideanLin.toContinuousLinearMap = fderiv ℝ (mlpEuclidean A θ) x :=
  ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (toEuclideanLin_inputJacobian A θ x) v

open scoped Matrix.Norms.L2Operator in
/-- The `ℓ²` operator norm of `inputJacobian A θ x` equals the operator norm of the Fréchet
derivative `fderiv ℝ (mlpEuclidean A θ) x`. -/
@[simp]
theorem l2_opNorm_inputJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ‖inputJacobian A θ x‖ = ‖fderiv ℝ (mlpEuclidean A θ) x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact congrArg norm (toContinuousLinearMap_toEuclideanLin_inputJacobian A θ x)

/-! ### Helper bridges for matrix continuous linear maps and coordinatewise maps -/

private theorem toContinuousLinearMap_toEuclideanLin_one (d : ℕ) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v i
  simp [Matrix.toEuclideanLin]

private theorem toContinuousLinearMap_toEuclideanLin_mul {p m n : ℕ}
    (M : Matrix (Fin p) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ) :
    (M * N).toEuclideanLin.toContinuousLinearMap =
      (M.toEuclideanLin.toContinuousLinearMap).comp (N.toEuclideanLin.toContinuousLinearMap) := by
  ext v i
  change ((M * N).toEuclideanLin v) i = (M.toEuclideanLin (N.toEuclideanLin v)) i
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rfl

private theorem hasFDerivAt_coordinatewise {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → ℝ}
    {d : ι → ℝ} {z : EuclideanSpace ℝ ι} (hσ : ∀ o, HasDerivAt σ (d o) (z o)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun o ↦ σ (v o)))
      (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap z := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ ι ↦ fun o ↦ σ (v o))
      (ContinuousLinearMap.pi fun o ↦ d o • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) o) z := by
    refine hasFDerivAt_pi.mpr fun o ↦ ?_
    exact (hσ o).comp_hasFDerivAt z (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) o).hasFDerivAt
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp z hpi
  have heq : (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap =
      e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun o ↦ d o • PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) o) := by
    ext w o
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [heq]
  exact hcomp

private theorem hasFDerivAt_affine_toEuclideanLin {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    ∀ y : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun v ↦ W.toEuclideanLin v + WithLp.toLp 2 b)
        W.toEuclideanLin.toContinuousLinearMap y := by
  intro y
  simpa using (W.toEuclideanLin.toContinuousLinearMap.hasFDerivAt (x := y)).add_const
    (WithLp.toLp 2 b)

/-! ### Pointwise chain-rule decomposition -/

/-- Pointwise chain-rule Fréchet derivative for Euclidean prefix evaluations `evalPrefixEuclidean`
whenever every layer below `k` has its activation differentiable at the corresponding
pre-activation. -/
theorem hasFDerivAt_evalPrefixEuclidean_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin (L + 1))
    (hact : ∀ i : Fin L, i.castSucc < k →
      ∀ o, DifferentiableAt ℝ (A.layerActivation i) (preActivation A θ x i o)) :
    HasFDerivAt (evalPrefixEuclidean A θ k)
      (prefixProductJacobian A θ x k).toEuclideanLin.toContinuousLinearMap x := by
  induction k using Fin.induction with
  | zero =>
    rw [prefixProductJacobian_zero, toContinuousLinearMap_toEuclideanLin_one]
    exact (hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  | succ i ih =>
    have hprev := ih fun j hj ↦ hact j (hj.trans Fin.castSucc_lt_succ)
    have hpre : HasFDerivAt (fun y ↦ preActivation A θ y i)
        ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
          (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap) x := by
      have haff := (hasFDerivAt_affine_toEuclideanLin (θ i).1 (θ i).2
        (evalPrefixEuclidean A θ i.castSucc x)).comp x hprev
      exact haff.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp; exact preActivation_eq_toEuclideanLin A θ y i)
    have hdiag : HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
          WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o)))
        (layerDerivDiag A θ x i).toEuclideanLin.toContinuousLinearMap (preActivation A θ x i) :=
      hasFDerivAt_coordinatewise fun o ↦
        (hact i Fin.castSucc_lt_succ o).hasDerivAt
    have hstep : HasFDerivAt (evalPrefixEuclidean A θ i.succ)
        ((layerDerivDiag A θ x i).toEuclideanLin.toContinuousLinearMap.comp
          ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
            (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap))
        x :=
      (hdiag.comp x hpre).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp; exact evalPrefixEuclidean_succ A θ y i)
    convert hstep using 1
    rw [prefixProductJacobian_succ, toContinuousLinearMap_toEuclideanLin_mul,
      toContinuousLinearMap_toEuclideanLin_mul, ContinuousLinearMap.comp_assoc]

/-- Pointwise chain-rule Fréchet derivative for `mlpEuclidean` whenever every hidden activation is
differentiable at the corresponding pre-activation. -/
theorem hasFDerivAt_mlpEuclidean_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    HasFDerivAt (mlpEuclidean A θ)
      (productJacobian A θ x).toEuclideanLin.toContinuousLinearMap x := by
  rw [productJacobian_def]
  refine hasFDerivAt_evalPrefixEuclidean_of_differentiableAt A θ x (Fin.last L) ?_
  intro i _ o
  by_cases hlt : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hlt]
    exact hact i hlt o
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact differentiableAt_id

/-- Pointwise differentiability of `mlpEuclidean` when every hidden activation is differentiable at
the corresponding pre-activation. -/
theorem differentiableAt_mlpEuclidean_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    DifferentiableAt ℝ (mlpEuclidean A θ) x :=
  (hasFDerivAt_mlpEuclidean_of_differentiableAt A θ x hact).differentiableAt

/-- Pointwise Fréchet derivative formula for `mlpEuclidean`. -/
theorem fderiv_mlpEuclidean_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    fderiv ℝ (mlpEuclidean A θ) x =
      (productJacobian A θ x).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_mlpEuclidean_of_differentiableAt A θ x hact).fderiv

/-- Pointwise matrix identity `J_f(x) = \mathcal{P}(x)` whenever every hidden activation is
differentiable at the corresponding pre-activation. -/
theorem inputJacobian_eq_productJacobian_of_differentiableAt {L : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (hact : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, DifferentiableAt ℝ (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩)
        (preActivation A θ x i o)) :
    inputJacobian A θ x = productJacobian A θ x := by
  have hlin : (inputJacobian A θ x).toEuclideanLin = (productJacobian A θ x).toEuclideanLin := by
    rw [toEuclideanLin_inputJacobian, fderiv_mlpEuclidean_of_differentiableAt A θ x hact]
    rfl
  exact Matrix.toEuclideanLin.injective hlin

/-! ### Smoothness, local Lipschitz regularity, and operator-norm bounds -/

private theorem contDiff_layerActivation_of_contDiff {L : ℕ} (A : MLPSpec ℝ L)
    {n : WithTop ℕ∞} (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (A.layerActivation i) := by
  by_cases hlt : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hlt]
    exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact contDiff_id

private theorem contDiff_coordinatewise {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ n σ) :
    ContDiff ℝ n (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun o ↦ σ (v o))) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hpi : ContDiff ℝ n (fun v : EuclideanSpace ℝ ι ↦ fun o ↦ σ (v o)) :=
    contDiff_pi.mpr fun o ↦ hσ.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) o).contDiff
  exact e.symm.toContinuousLinearMap.contDiff.comp hpi

/-- If every hidden activation of `A` is `C^n`, then every prefix evaluation `evalPrefixEuclidean`
is `C^n`. -/
theorem contDiff_evalPrefixEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {n : WithTop ℕ∞} (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j))
    (k : Fin (L + 1)) :
    ContDiff ℝ n (evalPrefixEuclidean A θ k) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : evalPrefixEuclidean A θ 0 = id := funext (evalPrefixEuclidean_zero A θ)
    rw [h0]
    exact contDiff_id
  | succ i ih =>
    have hpre : ContDiff ℝ n (fun x ↦ preActivation A θ x i) := by
      have haff : ContDiff ℝ n (fun x ↦
          (θ i).1.toEuclideanLin.toContinuousLinearMap (evalPrefixEuclidean A θ i.castSucc x) +
            WithLp.toLp 2 (θ i).2) :=
        ((θ i).1.toEuclideanLin.toContinuousLinearMap.contDiff.comp ih).add contDiff_const
      have heq : (fun x ↦ preActivation A θ x i) = fun x ↦
          (θ i).1.toEuclideanLin.toContinuousLinearMap (evalPrefixEuclidean A θ i.castSucc x) +
            WithLp.toLp 2 (θ i).2 :=
        funext fun x ↦ preActivation_eq_toEuclideanLin A θ x i
      rwa [heq]
    have hcomp :=
      (contDiff_coordinatewise (contDiff_layerActivation_of_contDiff A hact i)).comp hpre
    have heq : evalPrefixEuclidean A θ i.succ =
        (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
          WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o))) ∘
          fun x ↦ preActivation A θ x i :=
      funext fun x ↦ evalPrefixEuclidean_succ A θ x i
    rwa [heq]

/-- If every hidden activation of `A` is `C^n`, then every `preActivation` map is `C^n`. -/
theorem contDiff_preActivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {n : WithTop ℕ∞} (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (fun x ↦ preActivation A θ x i) := by
  have haff : ContDiff ℝ n (fun x ↦
      (θ i).1.toEuclideanLin.toContinuousLinearMap (evalPrefixEuclidean A θ i.castSucc x) +
        WithLp.toLp 2 (θ i).2) :=
    ((θ i).1.toEuclideanLin.toContinuousLinearMap.contDiff.comp
      (contDiff_evalPrefixEuclidean A θ hact i.castSucc)).add contDiff_const
  have heq : (fun x ↦ preActivation A θ x i) = fun x ↦
      (θ i).1.toEuclideanLin.toContinuousLinearMap (evalPrefixEuclidean A θ i.castSucc x) +
        WithLp.toLp 2 (θ i).2 :=
    funext fun x ↦ preActivation_eq_toEuclideanLin A θ x i
  rwa [heq]

/-- If every hidden activation of `A` is `C^n`, then `mlpEuclidean A θ` is `C^n`. -/
theorem contDiff_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {n : WithTop ℕ∞} (hact : ∀ j : Fin (L - 1), ContDiff ℝ n (A.activation j)) :
    ContDiff ℝ n (mlpEuclidean A θ) :=
  contDiff_evalPrefixEuclidean A θ hact (Fin.last L)

private theorem locallyLipschitz_layerActivation {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) (i : Fin L) :
    LocallyLipschitz (A.layerActivation i) := by
  by_cases hlt : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hlt]
    exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact LocallyLipschitz.id

private theorem locallyLipschitz_coordinatewise {ι : Type*} [Fintype ι] {σ : ℝ → ℝ}
    (hσ : LocallyLipschitz σ) :
    LocallyLipschitz (fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (fun o ↦ σ (v o))) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)
  have hpi : LocallyLipschitz (fun v : ι → ℝ ↦ fun o ↦ σ (v o)) := by
    intro v
    choose K U hU hLip using fun o ↦ hσ (v o)
    refine ⟨Finset.univ.sup K, Set.pi Set.univ U,
      set_pi_mem_nhds Set.finite_univ fun o _ ↦ hU o, ?_⟩
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    rw [dist_pi_le_iff (mul_nonneg (Finset.univ.sup K).coe_nonneg dist_nonneg)]
    intro o
    have ho := (hLip o).dist_le_mul (x o) (hx o trivial) (y o) (hy o trivial)
    exact ho.trans (mul_le_mul (by exact_mod_cast Finset.le_sup (Finset.mem_univ o))
      (dist_le_pi_dist x y o) dist_nonneg (Finset.univ.sup K).coe_nonneg)
  exact (e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp hpi).comp
    e.toContinuousLinearMap.lipschitzWith.locallyLipschitz

/-- If every hidden activation of `A` is locally Lipschitz, then every prefix evaluation
`evalPrefixEuclidean` is locally Lipschitz. -/
theorem locallyLipschitz_evalPrefixEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) (k : Fin (L + 1)) :
    LocallyLipschitz (evalPrefixEuclidean A θ k) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : evalPrefixEuclidean A θ 0 = id := funext (evalPrefixEuclidean_zero A θ)
    rw [h0]
    exact LocallyLipschitz.id
  | succ i ih =>
    have haff : LocallyLipschitz (fun x ↦ preActivation A θ x i) := by
      have h1 : LocallyLipschitz (fun v : EuclideanSpace ℝ (Fin (A.width i.castSucc)) ↦
          (θ i).1.toEuclideanLin.toContinuousLinearMap v + WithLp.toLp 2 (θ i).2) := by
        have hadd : LipschitzWith 1
            (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦ v + WithLp.toLp 2 (θ i).2) :=
          LipschitzWith.mk_one fun u v ↦ by simp [dist_eq_norm]
        exact hadd.locallyLipschitz.comp
          (θ i).1.toEuclideanLin.toContinuousLinearMap.lipschitzWith.locallyLipschitz
      have heq : (fun x ↦ preActivation A θ x i) =
          (fun v : EuclideanSpace ℝ (Fin (A.width i.castSucc)) ↦
            (θ i).1.toEuclideanLin.toContinuousLinearMap v + WithLp.toLp 2 (θ i).2) ∘
            evalPrefixEuclidean A θ i.castSucc :=
        funext fun x ↦ preActivation_eq_toEuclideanLin A θ x i
      rw [heq]
      exact h1.comp ih
    have hcomp :=
      (locallyLipschitz_coordinatewise (locallyLipschitz_layerActivation A hact i)).comp haff
    have heq : evalPrefixEuclidean A θ i.succ =
        (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦
          WithLp.toLp 2 (fun o ↦ A.layerActivation i (v o))) ∘
          fun x ↦ preActivation A θ x i :=
      funext fun x ↦ evalPrefixEuclidean_succ A θ x i
    rwa [heq]

/-- If every hidden activation of `A` is locally Lipschitz, then every `preActivation` map is
locally Lipschitz. -/
theorem locallyLipschitz_preActivation {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) (i : Fin L) :
    LocallyLipschitz (fun x ↦ preActivation A θ x i) := by
  have hadd : LipschitzWith 1
      (fun v : EuclideanSpace ℝ (Fin (A.width i.succ)) ↦ v + WithLp.toLp 2 (θ i).2) :=
    LipschitzWith.mk_one fun u v ↦ by simp [dist_eq_norm]
  have h1 : LocallyLipschitz (fun v ↦
      (θ i).1.toEuclideanLin.toContinuousLinearMap v + WithLp.toLp 2 (θ i).2) :=
    hadd.locallyLipschitz.comp
      (θ i).1.toEuclideanLin.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have heq : (fun x ↦ preActivation A θ x i) =
      (fun v : EuclideanSpace ℝ (Fin (A.width i.castSucc)) ↦
        (θ i).1.toEuclideanLin.toContinuousLinearMap v + WithLp.toLp 2 (θ i).2) ∘
        evalPrefixEuclidean A θ i.castSucc :=
    funext fun x ↦ preActivation_eq_toEuclideanLin A θ x i
  rw [heq]
  exact h1.comp (locallyLipschitz_evalPrefixEuclidean A θ hact i.castSucc)

/-- If every hidden activation of `A` is locally Lipschitz, then `mlpEuclidean A θ` is locally
Lipschitz. -/
theorem locallyLipschitz_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    LocallyLipschitz (mlpEuclidean A θ) :=
  locallyLipschitz_evalPrefixEuclidean A θ hact (Fin.last L)

/-- If every hidden activation of `A` is locally Lipschitz, then `mlpEuclidean A θ` is locally
Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    LocallyLipschitzOn Set.univ (mlpEuclidean A θ) :=
  (locallyLipschitz_mlpEuclidean A θ hact).locallyLipschitzOn

section L2OpNormBounds

open scoped Matrix.Norms.L2Operator

/-- The `ℓ²` operator norm of `layerDerivDiag A θ x i` is the sup norm of the activation
derivatives along the pre-activations of layer `i`. -/
theorem l2_opNorm_layerDerivDiag {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) :
    ‖layerDerivDiag A θ x i‖ =
      ‖fun j ↦ deriv (A.layerActivation i) (preActivation A θ x i j)‖ := by
  rw [layerDerivDiag_def, Matrix.l2_opNorm_diagonal]

/-- If every coordinate derivative of `layerDerivDiag A θ x i` has absolute value at most `C`, then
`‖layerDerivDiag A θ x i‖ ≤ C`. -/
theorem l2_opNorm_layerDerivDiag_le {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (i : Fin L) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, |deriv (A.layerActivation i) (preActivation A θ x i j)| ≤ C) :
    ‖layerDerivDiag A θ x i‖ ≤ C := by
  rw [l2_opNorm_layerDerivDiag]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun j ↦ by simpa [Real.norm_eq_abs] using hbound j

/-- Submultiplicative `ℓ²` operator-norm bound on `prefixProductJacobian A θ x k`. -/
theorem l2_opNorm_prefixProductJacobian_le {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (k : Fin (L + 1)) :
    ‖prefixProductJacobian A θ x k‖ ≤
      ∏ j : Fin L, if j.castSucc < k then ‖layerDerivDiag A θ x j‖ * ‖(θ j).1‖ else 1 := by
  induction k using Fin.induction with
  | zero =>
    simp [Matrix.l2_opNorm_one_le]
  | succ i ih =>
    rw [prefixProductJacobian_succ]
    have hmul : ‖layerDerivDiag A θ x i * (θ i).1 * prefixProductJacobian A θ x i.castSucc‖ ≤
        (‖layerDerivDiag A θ x i‖ * ‖(θ i).1‖) * ‖prefixProductJacobian A θ x i.castSucc‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    refine hmul.trans ?_
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Fin.castSucc_lt_succ, ↓reduceIte]
    congr 1
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_irrefl, ↓reduceIte, mul_one]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hiff : j.castSucc < i.succ ↔ j.castSucc < i.castSucc := by
      rw [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff, lt_iff_le_and_ne]
      simp [hne]
    simp [hiff]

/-- Unconditional `ℓ²` operator-norm bound on `productJacobian A θ x` as the product of layer
weight operator norms and hidden diagonal gating norms. -/
theorem l2_opNorm_productJacobian_le {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    ‖productJacobian A θ x‖ ≤
      (∏ i : Fin L, ‖(θ i).1‖) *
        ∏ j : Fin (L - 1), ‖layerDerivDiag A θ x ⟨j.val, j.isLt.trans_le (Nat.sub_le L 1)⟩‖ := by
  cases L with
  | zero =>
    simp [Matrix.l2_opNorm_one_le]
  | succ L =>
    rw [productJacobian_succ]
    have hmul := Matrix.l2_opNorm_mul (θ (Fin.last L)).1
      (prefixProductJacobian A θ x (Fin.last L).castSucc)
    have hprev := l2_opNorm_prefixProductJacobian_le A θ x (Fin.last L).castSucc
    have hite :
        (∏ j : Fin (L + 1),
          if j.castSucc < (Fin.last L).castSucc then
            ‖layerDerivDiag A θ x j‖ * ‖(θ j).1‖
          else 1) =
          (∏ j : Fin L, ‖layerDerivDiag A θ x j.castSucc‖) *
            ∏ i : Fin L, ‖(θ i.castSucc).1‖ := by
      rw [Fin.prod_univ_castSucc]
      simp only [lt_irrefl, ↓reduceIte, mul_one, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hlt : j.castSucc.castSucc < (Fin.last L).castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff]
        exact Fin.castSucc_lt_last j
      simp [hlt]
    calc
      ‖(θ (Fin.last L)).1 * prefixProductJacobian A θ x (Fin.last L).castSucc‖ ≤
          ‖(θ (Fin.last L)).1‖ * ‖prefixProductJacobian A θ x (Fin.last L).castSucc‖ := hmul
      _ ≤ ‖(θ (Fin.last L)).1‖ *
            ((∏ j : Fin L, ‖layerDerivDiag A θ x j.castSucc‖) *
              ∏ i : Fin L, ‖(θ i.castSucc).1‖) :=
        mul_le_mul_of_nonneg_left (hprev.trans_eq hite) (norm_nonneg _)
      _ = (∏ i : Fin (L + 1), ‖(θ i).1‖) *
            ∏ j : Fin (L + 1 - 1),
              ‖layerDerivDiag A θ x ⟨j.val, j.isLt.trans_le (Nat.sub_le (L + 1) 1)⟩‖ := by
        rw [Fin.prod_univ_castSucc]
        have hcong : ∏ j : Fin L, ‖layerDerivDiag A θ x j.castSucc‖ =
            ∏ j : Fin (L + 1 - 1),
              ‖layerDerivDiag A θ x ⟨j.val, j.isLt.trans_le (Nat.sub_le (L + 1) 1)⟩‖ :=
          Finset.prod_congr rfl fun j _ ↦ rfl
        rw [hcong]
        ring

/-- `ℓ²` operator-norm bound on `productJacobian A θ x` under per-layer activation derivative
bounds `M j`. -/
theorem l2_opNorm_productJacobian_le_of_bound {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) (M : Fin (L - 1) → ℝ)
    (hM_nonneg : ∀ j, 0 ≤ M j)
    (hbound : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, |deriv (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩) (preActivation A θ x i o)| ≤
        M ⟨i.val, Nat.lt_pred_iff.mpr hi⟩) :
    ‖productJacobian A θ x‖ ≤ (∏ i : Fin L, ‖(θ i).1‖) * ∏ j : Fin (L - 1), M j := by
  refine (l2_opNorm_productJacobian_le A θ x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
  gcongr with j _
  refine l2_opNorm_layerDerivDiag_le A θ x ⟨j.val, j.isLt.trans_le (Nat.sub_le L 1)⟩
    (hM_nonneg j) fun o ↦ ?_
  have hlt : (⟨j.val, j.isLt.trans_le (Nat.sub_le L 1)⟩ : Fin L).val + 1 < L :=
    Nat.lt_pred_iff.mp j.isLt
  rw [A.layerActivation_of_lt ⟨j.val, j.isLt.trans_le (Nat.sub_le L 1)⟩ hlt]
  exact hbound ⟨j.val, j.isLt.trans_le (Nat.sub_le L 1)⟩ hlt o

/-- `ℓ²` operator-norm bound on `productJacobian A θ x` under a uniform activation derivative
bound `M`. -/
theorem l2_opNorm_productJacobian_le_of_const {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i : Fin L) (hi : i.val + 1 < L),
      ∀ o, |deriv (A.activation ⟨i.val, Nat.lt_pred_iff.mpr hi⟩) (preActivation A θ x i o)| ≤ M) :
    ‖productJacobian A θ x‖ ≤ M ^ (L - 1) * ∏ i : Fin L, ‖(θ i).1‖ := by
  have h := l2_opNorm_productJacobian_le_of_bound A θ x (fun _ ↦ M) (fun _ ↦ hM) hbound
  simpa [Finset.prod_const, Finset.card_fin, mul_comm] using h

/-- `ℓ²` operator-norm bound on `productJacobian A θ x` under a global uniform bound `M` on
all hidden activation derivatives. -/
theorem l2_opNorm_productJacobian_le_of_global_bound {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (x : EuclideanSpace ℝ (Fin (A.width 0))) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ j : Fin (L - 1), ∀ t : ℝ, |deriv (A.activation j) t| ≤ M) :
    ‖productJacobian A θ x‖ ≤ M ^ (L - 1) * ∏ i : Fin L, ‖(θ i).1‖ :=
  l2_opNorm_productJacobian_le_of_const A θ x hM fun i hi o ↦
    hbound ⟨i.val, Nat.lt_pred_iff.mpr hi⟩ (preActivation A θ x i o)

end L2OpNormBounds

/-! ### Measure-theoretic almost-everywhere equality `J_f(x) = \mathcal{P}(x)` -/

/-- Almost-everywhere differentiability of `mlpEuclidean A θ` for locally Lipschitz activations. -/
theorem ae_differentiableAt_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
      DifferentiableAt ℝ (mlpEuclidean A θ) x := by
  filter_upwards [(locallyLipschitzOn_mlpEuclidean A θ hact).ae_differentiableAt_of_mem
    isOpen_univ] with x hx
  exact hx (Set.mem_univ x)

private theorem ae_deriv_eq_zero_of_mem_null {γ : ℝ → ℝ} (hγ : LocallyLipschitz γ)
    {E : Set ℝ} (hE : volume E = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), γ t ∈ E → DifferentiableAt ℝ γ t → deriv γ t = 0 := by
  let E' : Set ℝ := toMeasurable volume E
  have hEE' : E ⊆ E' := subset_toMeasurable volume E
  have hE'_meas : MeasurableSet E' := measurableSet_toMeasurable volume E
  have hE'_vol : volume E' = 0 := (measure_toMeasurable E).trans hE
  let S : Set ℝ := γ ⁻¹' E'
  have hS_meas : MeasurableSet S := hE'_meas.preimage hγ.continuous.measurable
  have hdens :=
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hS_meas
  filter_upwards [hdens] with t ht htE hdiff
  have htS : t ∈ S := hEE' htE
  have ht1 : Tendsto (fun r ↦ volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Set.indicator_of_mem htS] using ht
  obtain ⟨K, U, hU, hLipU⟩ := hγ t
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.mem_nhds_iff.mp hU
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hLip₁ : LipschitzOnWith K γ (Metric.closedBall t r₁) :=
    hLipU.mono ((Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hballU)
  have hbound : ∀ r ∈ Set.Ioc 0 r₁,
      |γ (t + r) - γ (t - r)| / (2 * r) ≤
        (K : ℝ) *
          (volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal := by
    rintro r ⟨hr_pos, hr_le⟩
    have hr_vol : volume (Metric.closedBall t r) = ENNReal.ofReal (2 * r) := by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]
      congr 1
      ring
    have hsplit : Metric.closedBall t r =
        (S ∩ Metric.closedBall t r) ∪ (Sᶜ ∩ Metric.closedBall t r) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hy]
    have hnull_im : volume (γ '' (S ∩ Metric.closedBall t r)) = 0 := by
      refine measure_mono_null ?_ hE'_vol
      rintro _ ⟨y, ⟨hyS, _⟩, rfl⟩
      exact hyS
    have hLip_im : volume (γ '' (Sᶜ ∩ Metric.closedBall t r)) ≤
        (K : ℝ≥0∞) * volume (Sᶜ ∩ Metric.closedBall t r) := by
      have hsub : Sᶜ ∩ Metric.closedBall t r ⊆ Metric.closedBall t r₁ :=
        (Set.inter_subset_right (s := Sᶜ)).trans (Metric.closedBall_subset_closedBall hr_le)
      have hH := (hLip₁.mono hsub).hausdorffMeasure_image_le zero_le_one
      simpa [hausdorffMeasure_real, ENNReal.rpow_one] using hH
    have him_le : volume (γ '' Metric.closedBall t r) ≤
        (K : ℝ≥0∞) * volume (Sᶜ ∩ Metric.closedBall t r) := by
      conv_lhs => rw [hsplit, Set.image_union]
      refine (measure_union_le _ _).trans ?_
      rw [hnull_im, zero_add]
      exact hLip_im
    have hivt : Set.uIcc (γ (t - r)) (γ (t + r)) ⊆ γ '' Metric.closedBall t r := by
      have huIcc : Set.uIcc (t - r) (t + r) = Metric.closedBall t r := by
        rw [Set.uIcc_of_le (by linarith), Real.closedBall_eq_Icc]
      rw [← huIcc]
      exact intermediate_value_uIcc hγ.continuous.continuousOn
    have hlen_le : ENNReal.ofReal |γ (t + r) - γ (t - r)| ≤
        (K : ℝ≥0∞) * volume (Sᶜ ∩ Metric.closedBall t r) := by
      have hvol_uIcc : volume (Set.uIcc (γ (t - r)) (γ (t + r))) =
          ENNReal.ofReal |γ (t + r) - γ (t - r)| := by
        rcases le_total (γ (t - r)) (γ (t + r)) with hle | hle
        · rw [Set.uIcc_of_le hle, Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [Set.uIcc_of_ge hle, Real.volume_Icc, abs_of_nonpos (sub_nonpos.mpr hle)]
          ring_nf
      rw [← hvol_uIcc]
      exact (measure_mono hivt).trans him_le
    have hSc_lt : volume (Sᶜ ∩ Metric.closedBall t r) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt
        (hr_vol.symm ▸ ENNReal.ofReal_lt_top)).ne
    have hreal_le : |γ (t + r) - γ (t - r)| ≤
        (K : ℝ) * (volume (Sᶜ ∩ Metric.closedBall t r)).toReal := by
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hSc_lt) hlen_le
      simpa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul] using htoReal
    have hdiv : |γ (t + r) - γ (t - r)| / (2 * r) ≤
        (K : ℝ) * ((volume (Sᶜ ∩ Metric.closedBall t r)).toReal / (2 * r)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hreal_le (by positivity)
    refine hdiv.trans_eq ?_
    congr 2
    rw [ENNReal.toReal_div, hr_vol, ENNReal.toReal_ofReal (by positivity)]
  have hSc_tendsto :
      Tendsto
        (fun r ↦ (volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
    have ht1_real :
        Tendsto
          (fun r ↦ (volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal)
          (𝓝[>] 0) (𝓝 1) := by
      have hc := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht1
      simpa [Function.comp_def] using hc
    have hsum : ∀ᶠ r in 𝓝[>] 0,
        (volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal =
          1 - (volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal := by
      filter_upwards [self_mem_nhdsWithin] with r (hr_pos : 0 < r)
      have hr_vol : volume (Metric.closedBall t r) = ENNReal.ofReal (2 * r) := by
        rw [Real.closedBall_eq_Icc, Real.volume_Icc]
        congr 1
        ring
      have hr_ne_zero : volume (Metric.closedBall t r) ≠ 0 := by
        rw [hr_vol]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hr_ne_top : volume (Metric.closedBall t r) ≠ ⊤ := by
        rw [hr_vol]
        exact ENNReal.ofReal_ne_top
      have hadd := measure_inter_add_sdiff (Metric.closedBall t r) hS_meas (μ := volume)
      have hadd' : volume (S ∩ Metric.closedBall t r) + volume (Sᶜ ∩ Metric.closedBall t r) =
          volume (Metric.closedBall t r) := by
        simpa [Set.inter_comm, Set.sdiff_eq] using hadd
      have hdiv_add : volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r) +
          volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r) = 1 := by
        rw [← ENNReal.add_div, hadd', ENNReal.div_self hr_ne_zero hr_ne_top]
      have hle_one (A_set : Set ℝ) :
          volume (A_set ∩ Metric.closedBall t r) / volume (Metric.closedBall t r) ≤ 1 :=
        ENNReal.div_le_of_le_mul <| by
          simpa only [one_mul] using
            measure_mono (Set.inter_subset_right (s := A_set) (t := Metric.closedBall t r))
      have hS_lt : volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one S)
      have hSc_lt : volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one Sᶜ)
      have hreal_add := congrArg ENNReal.toReal hdiv_add
      rw [ENNReal.toReal_add hS_lt hSc_lt, ENNReal.toReal_one] at hreal_add
      linarith
    have h1sub : Tendsto (fun r ↦
        1 - (volume (S ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal)
        (𝓝[>] 0) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ht1_real
    rw [sub_self] at h1sub
    exact h1sub.congr' (hsum.mono fun _ h ↦ h.symm)
  have hslope_r : Tendsto (fun r ↦ (γ (t + r) - γ t) / r) (𝓝[>] 0) (𝓝 (deriv γ t)) := by
    simpa [slope, vadd_eq_add, add_comm, div_eq_inv_mul] using
      hdiff.hasDerivAt.tendsto_slope_zero_right
  have hslope_l : Tendsto (fun r ↦ (γ (t - r) - γ t) / (-r)) (𝓝[>] 0) (𝓝 (deriv γ t)) := by
    have hleft : Tendsto (fun s ↦ (γ (t + s) - γ t) / s) (𝓝[<] 0) (𝓝 (deriv γ t)) := by
      simpa [slope, vadd_eq_add, add_comm, div_eq_inv_mul] using
        hdiff.hasDerivAt.tendsto_slope_zero_left
    have hneg : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp),
          eventually_nhdsWithin_of_forall fun r hr ↦ neg_lt_zero.mpr hr⟩
    simpa [Function.comp_def, sub_eq_add_neg] using hleft.comp hneg
  have hsym_slope : Tendsto (fun r ↦ |γ (t + r) - γ (t - r)| / (2 * r))
      (𝓝[>] 0) (𝓝 |deriv γ t|) := by
    have havg : Tendsto (fun r ↦ ((γ (t + r) - γ t) / r + (γ (t - r) - γ t) / (-r)) / 2)
        (𝓝[>] 0) (𝓝 ((deriv γ t + deriv γ t) / 2)) :=
      (hslope_r.add hslope_l).div_const 2
    have hcongr : (fun r ↦ ((γ (t + r) - γ t) / r + (γ (t - r) - γ t) / (-r)) / 2) =ᶠ[𝓝[>] 0]
        fun r ↦ (γ (t + r) - γ (t - r)) / (2 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring
    have hder : Tendsto (fun r ↦ (γ (t + r) - γ (t - r)) / (2 * r)) (𝓝[>] 0) (𝓝 (deriv γ t)) := by
      have havg' := havg.congr' hcongr
      simpa [add_halves] using havg'
    refine hder.abs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [abs_div, abs_of_pos (mul_pos zero_lt_two hr)]
  have hrhs_tendsto :
      Tendsto (fun r ↦
        (K : ℝ) * (volume (Sᶜ ∩ Metric.closedBall t r) / volume (Metric.closedBall t r)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hSc_tendsto
  have hle0 : |deriv γ t| ≤ 0 :=
    le_of_tendsto_of_tendsto hsym_slope hrhs_tendsto
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT hr₁) hbound)
  exact abs_nonpos_iff.mp hle0

private theorem ae_fderiv_eq_zero_of_mem_null {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyLipschitz u) {E : Set ℝ} (hE : volume E = 0) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ u x → u x ∈ E → fderiv ℝ u x = 0 := by
  let E' : Set ℝ := toMeasurable volume E
  have hEE' : E ⊆ E' := subset_toMeasurable volume E
  have hE'_meas : MeasurableSet E' := measurableSet_toMeasurable volume E
  have hE'_vol : volume E' = 0 := (measure_toMeasurable E).trans hE
  have hcoord : ∀ k : Fin d,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        DifferentiableAt ℝ u x → u x ∈ E →
          fderiv ℝ u x (EuclideanSpace.single k (1 : ℝ)) = 0 := by
    intro k
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    let B : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | DifferentiableAt ℝ u x ∧ u x ∈ E' ∧ fderiv ℝ u x e ≠ 0}
    have hB_meas : MeasurableSet B := by
      have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | DifferentiableAt ℝ u x} :=
        measurableSet_of_differentiableAt ℝ u
      have h2 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | u x ∈ E'} :=
        hE'_meas.preimage hu.continuous.measurable
      have h3 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | fderiv ℝ u x e ≠ 0} :=
        (measurableSet_singleton (0 : ℝ)).compl.preimage
          (measurable_fderiv_apply_const ℝ u e)
      exact h1.inter (h2.inter h3)
    have hB_vol : volume B = 0 := by
      rw [TauCeti.volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he hB_meas.nullMeasurableSet]
      refine ae_of_all _ fun y ↦ ?_
      let γ : ℝ → ℝ := fun t ↦ u ((y : EuclideanSpace ℝ (Fin d)) + t • e)
      have hline_lip : LipschitzWith 1 (fun t : ℝ ↦ (y : EuclideanSpace ℝ (Fin d)) + t • e) :=
        LipschitzWith.mk_one fun t₁ t₂ ↦ by
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
            Real.norm_eq_abs, Real.dist_eq]
      have hγ_lip : LocallyLipschitz γ := hu.comp hline_lip.locallyLipschitz
      have hγ_ae := ae_deriv_eq_zero_of_mem_null hγ_lip hE'_vol
      refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hγ_ae)
      rcases ht with ⟨hdiff_u, hmem_E', hfderiv_ne⟩
      have hline_deriv : HasDerivAt (fun s : ℝ ↦ (y : EuclideanSpace ℝ (Fin d)) + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add (y : EuclideanSpace ℝ (Fin d))
      have hγ_deriv : HasDerivAt γ (fderiv ℝ u ((y : EuclideanSpace ℝ (Fin d)) + t • e) e) t :=
        hdiff_u.hasFDerivAt.comp_hasDerivAt t hline_deriv
      intro himp
      exact hfderiv_ne ((himp hmem_E' hγ_deriv.differentiableAt).symm.trans hγ_deriv.deriv).symm
    have hnotB : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), x ∉ B :=
      ae_iff.mpr (by simpa [B] using hB_vol)
    filter_upwards [hnotB] with x hx hdiff_u hmem_E
    by_contra hne
    exact hx ⟨hdiff_u, hEE' hmem_E, hne⟩
  filter_upwards [ae_all_iff.mpr hcoord] with x hx hdiff_u hmem_E
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun k ↦ ?_
  simpa using hx k hdiff_u hmem_E

private theorem ae_hasFDerivAt_comp_locallyLipschitz {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyLipschitz u)
    {ϕ : ℝ → ℝ} (hϕ : LocallyLipschitz ϕ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ u x → HasFDerivAt (ϕ ∘ u) ((deriv ϕ (u x)) • fderiv ℝ u x) x := by
  let E : Set ℝ := {t : ℝ | ¬ DifferentiableAt ℝ ϕ t}
  have hE : volume E = 0 := by
    have hrad := hϕ.locallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume) isOpen_univ
    exact ae_iff.mp (hrad.mono fun t ht ↦ ht (Set.mem_univ t))
  filter_upwards [ae_fderiv_eq_zero_of_mem_null hu hE] with x hx hdiff_u
  by_cases hmem : u x ∈ E
  · have hf0 : fderiv ℝ u x = 0 := hx hdiff_u hmem
    rw [hf0, smul_zero]
    have hu0 : HasFDerivAt u (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x := by
      simpa [hf0] using hdiff_u.hasFDerivAt
    obtain ⟨K, U, hU, hLip⟩ := hϕ (u x)
    have hxU : u ⁻¹' U ∈ 𝓝 x := hdiff_u.continuousAt.preimage_mem_nhds hU
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hε' : 0 < ε / ((K : ℝ) + 1) := div_pos hε (by positivity)
    have hu_small : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
        ‖u (x + h) - u x - (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) h‖ ≤
          (ε / ((K : ℝ) + 1)) * ‖h‖ :=
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp hu0).bound hε'
    have hxU0 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), x + h ∈ u ⁻¹' U := by
      have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin d) ↦ x + h) (𝓝 0) (𝓝 x) := by
        simpa using
          ((continuous_const_add x).continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto
      exact htend.eventually hxU
    filter_upwards [hu_small, hxU0] with h hh hhU
    have hux : u x ∈ U := mem_of_mem_nhds hU
    have hdiff_le : ‖ϕ (u (x + h)) - ϕ (u x)‖ ≤ (K : ℝ) * ‖u (x + h) - u x‖ := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hLip.dist_le_mul (u (x + h)) hhU (u x) hux
    have hh' : ‖u (x + h) - u x‖ ≤ (ε / ((K : ℝ) + 1)) * ‖h‖ := by simpa using hh
    have hK_le : (K : ℝ) * (ε / ((K : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [K.coe_nonneg]
    calc
      ‖(ϕ ∘ u) (x + h) - (ϕ ∘ u) x - (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) h‖
          = ‖ϕ (u (x + h)) - ϕ (u x)‖ := by simp
      _ ≤ (K : ℝ) * ‖u (x + h) - u x‖ := hdiff_le
      _ ≤ (K : ℝ) * ((ε / ((K : ℝ) + 1)) * ‖h‖) := mul_le_mul_of_nonneg_left hh' K.coe_nonneg
      _ = ((K : ℝ) * (ε / ((K : ℝ) + 1))) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg h)
  · have hdiff_ϕ : DifferentiableAt ℝ ϕ (u x) := by
      by_contra hnot
      exact hmem hnot
    exact hdiff_ϕ.hasDerivAt.comp_hasFDerivAt x hdiff_u.hasFDerivAt

/-- Almost-everywhere Fréchet derivative factorization for every Euclidean prefix
`evalPrefixEuclidean` when hidden activations are locally Lipschitz. -/
theorem ae_hasFDerivAt_evalPrefixEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) (k : Fin (L + 1)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
      HasFDerivAt (evalPrefixEuclidean A θ k)
        (prefixProductJacobian A θ x k).toEuclideanLin.toContinuousLinearMap x := by
  induction k using Fin.induction with
  | zero =>
    refine ae_of_all _ fun x ↦ ?_
    rw [prefixProductJacobian_zero, toContinuousLinearMap_toEuclideanLin_one]
    exact (hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  | succ i ih =>
    let ϕ : ℝ → ℝ := A.layerActivation i
    have hϕ : LocallyLipschitz ϕ := locallyLipschitz_layerActivation A hact i
    have hpre_lip : LocallyLipschitz (fun x ↦ preActivation A θ x i) :=
      locallyLipschitz_preActivation A θ hact i
    have hcoord_ae : ∀ o : Fin (A.width i.succ),
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
          DifferentiableAt ℝ (fun y ↦ preActivation A θ y i o) x →
            HasFDerivAt (ϕ ∘ fun y ↦ preActivation A θ y i o)
              ((deriv ϕ (preActivation A θ x i o)) •
                fderiv ℝ (fun y ↦ preActivation A θ y i o) x) x := by
      intro o
      have hproj_lip : LipschitzWith 1
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o) :=
        LipschitzWith.mk_one fun u v ↦ by
          simpa [PiLp.proj_apply, dist_eq_norm] using PiLp.norm_apply_le (u - v) o
      exact ae_hasFDerivAt_comp_locallyLipschitz (hproj_lip.locallyLipschitz.comp hpre_lip) hϕ
    filter_upwards [ih, ae_all_iff.mpr hcoord_ae] with x hx_ih hx_coord
    have hpre : HasFDerivAt (fun y ↦ preActivation A θ y i)
        ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
          (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap) x := by
      have haff := (hasFDerivAt_affine_toEuclideanLin (θ i).1 (θ i).2
        (evalPrefixEuclidean A θ i.castSucc x)).comp x hx_ih
      exact haff.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp; exact preActivation_eq_toEuclideanLin A θ y i)
    have hpi : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin (A.width 0)) ↦
          fun o : Fin (A.width i.succ) ↦ A.layerActivation i (preActivation A θ y i o))
        (ContinuousLinearMap.pi fun o ↦
          (deriv (A.layerActivation i) (preActivation A θ x i o)) •
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o).comp
              ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
                (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap)))
        x := by
      refine hasFDerivAt_pi.mpr fun o ↦ ?_
      have hproj_o : HasFDerivAt (fun y ↦ preActivation A θ y i o)
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o).comp
            ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
              (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap))
          x := by
        simpa [Function.comp_def, PiLp.proj_apply] using
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o).hasFDerivAt.comp x hpre
      have ho := hx_coord o hproj_o.differentiableAt
      rwa [hproj_o.fderiv] at ho
    let e : EuclideanSpace ℝ (Fin (A.width i.succ)) ≃L[ℝ] (Fin (A.width i.succ) → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)
    have hsucc : HasFDerivAt (evalPrefixEuclidean A θ i.succ)
        (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun o ↦
          (deriv (A.layerActivation i) (preActivation A θ x i o)) •
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o).comp
              ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
                (prefixProductJacobian A θ x i.castSucc).toEuclideanLin.toContinuousLinearMap))))
        x :=
      (e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by dsimp; exact evalPrefixEuclidean_succ A θ y i)
    have heq :
        (prefixProductJacobian A θ x i.succ).toEuclideanLin.toContinuousLinearMap =
          e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun o ↦
            (deriv (A.layerActivation i) (preActivation A θ x i o)) •
              ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (A.width i.succ) ↦ ℝ) o).comp
                ((θ i).1.toEuclideanLin.toContinuousLinearMap.comp
                  (prefixProductJacobian A θ x
                    i.castSucc).toEuclideanLin.toContinuousLinearMap))) := by
      rw [prefixProductJacobian_succ, Matrix.mul_assoc]
      ext v o
      change ((layerDerivDiag A θ x i * ((θ i).1 * prefixProductJacobian A θ x i.castSucc)) *ᵥ
          v.ofLp) o =
        deriv (A.layerActivation i) (preActivation A θ x i o) *
          (((θ i).1 *ᵥ (prefixProductJacobian A θ x i.castSucc *ᵥ v.ofLp)) o)
      rw [← Matrix.mulVec_mulVec, layerDerivDiag_def, Matrix.mulVec_diagonal,
        ← Matrix.mulVec_mulVec]
    rw [heq]
    exact hsucc

/-- Almost-everywhere Fréchet derivative factorization for `mlpEuclidean A θ` when hidden
activations are locally Lipschitz. -/
theorem ae_hasFDerivAt_mlpEuclidean {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
      HasFDerivAt (mlpEuclidean A θ)
        (productJacobian A θ x).toEuclideanLin.toContinuousLinearMap x := by
  have hfun : mlpEuclidean A θ = evalPrefixEuclidean A θ (Fin.last L) :=
    funext (mlpEuclidean_def A θ)
  rw [hfun]
  simpa [productJacobian_def] using
    ae_hasFDerivAt_evalPrefixEuclidean A θ hact (Fin.last L)

/-- Lebesgue almost-everywhere equality `J_f(x) = \mathcal{P}(x)` between the input Jacobian
matrix and the end-to-end product operator for any locally Lipschitz activations and arbitrary
parameters. -/
theorem ae_inputJacobian_eq_productJacobian {L : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hact : ∀ j : Fin (L - 1), LocallyLipschitz (A.activation j)) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (A.width 0)))),
      inputJacobian A θ x = productJacobian A θ x := by
  filter_upwards [ae_hasFDerivAt_mlpEuclidean A θ hact] with x hx
  have hlin : (inputJacobian A θ x).toEuclideanLin = (productJacobian A θ x).toEuclideanLin := by
    rw [toEuclideanLin_inputJacobian, hx.fderiv]
    rfl
  exact Matrix.toEuclideanLin.injective hlin

/-! ### Concrete non-degenerate depth-2 `tanh` MLP witness -/

/-- A concrete depth-2 `2 → 2 → 1` `MLPSpec` with `Real.tanh` hidden activation. -/
noncomputable abbrev tanhWitnessSpec : MLPSpec ℝ 2 where
  width i := (if i.val < 2 then 1 else 0) + 1
  activation _ := Real.tanh

/-- Non-zero weights and biases for `tanhWitnessSpec`. -/
def tanhWitnessParams : tanhWitnessSpec.Parameters :=
  fun i ↦ match i with
  | ⟨0, _⟩ => (!![1, 2; -1, 1], ![1, -1])
  | ⟨1, _⟩ => (!![2, -3], ![1])

/-- Both layer weight matrices of `tanhWitnessParams` are non-zero. -/
theorem tanhWitnessParams_weights_ne_zero :
    (tanhWitnessParams 0).1 ≠ 0 ∧ (tanhWitnessParams 1).1 ≠ 0 := by
  constructor
  · intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    norm_num [tanhWitnessParams] at h00
  · intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    norm_num [tanhWitnessParams] at h00

/-- Both layer bias vectors of `tanhWitnessParams` are non-zero. -/
theorem tanhWitnessParams_biases_ne_zero :
    (tanhWitnessParams 0).2 ≠ 0 ∧ (tanhWitnessParams 1).2 ≠ 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    norm_num [tanhWitnessParams] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num [tanhWitnessParams] at h0

/-- `mlpEuclidean tanhWitnessSpec tanhWitnessParams` is everywhere `C^∞`. -/
theorem contDiff_mlpEuclidean_tanhWitness {n : WithTop ℕ∞} :
    ContDiff ℝ n (mlpEuclidean tanhWitnessSpec tanhWitnessParams) :=
  contDiff_mlpEuclidean tanhWitnessSpec tanhWitnessParams fun _ ↦ Real.contDiff_tanh

/-- `mlpEuclidean tanhWitnessSpec tanhWitnessParams` is locally Lipschitz. -/
theorem locallyLipschitz_mlpEuclidean_tanhWitness :
    LocallyLipschitz (mlpEuclidean tanhWitnessSpec tanhWitnessParams) :=
  locallyLipschitz_mlpEuclidean tanhWitnessSpec tanhWitnessParams fun _ ↦
    (Real.contDiff_tanh (n := 1)).locallyLipschitz

/-- `mlpEuclidean tanhWitnessSpec tanhWitnessParams` is everywhere differentiable. -/
theorem differentiableAt_mlpEuclidean_tanhWitness (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (mlpEuclidean tanhWitnessSpec tanhWitnessParams) x :=
  differentiableAt_mlpEuclidean_of_differentiableAt tanhWitnessSpec tanhWitnessParams x
    fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt

/-- Everywhere equality `inputJacobian = productJacobian` for the depth-2 `tanh` MLP witness. -/
theorem inputJacobian_eq_productJacobian_tanhWitness (x : EuclideanSpace ℝ (Fin 2)) :
    inputJacobian tanhWitnessSpec tanhWitnessParams x =
      productJacobian tanhWitnessSpec tanhWitnessParams x :=
  inputJacobian_eq_productJacobian_of_differentiableAt tanhWitnessSpec tanhWitnessParams x
    fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt

/-- Explicit entrywise computation of the `1 × 2` Jacobian of `tanhWitnessSpec` at `x`. -/
theorem inputJacobian_tanhWitness_apply (x : EuclideanSpace ℝ (Fin 2)) :
    let z₀ : ℝ := x 0 + 2 * x 1 + 1
    let z₁ : ℝ := -x 0 + x 1 - 1
    inputJacobian tanhWitnessSpec tanhWitnessParams x 0 0 =
        2 / Real.cosh z₀ ^ 2 + 3 / Real.cosh z₁ ^ 2 ∧
      inputJacobian tanhWitnessSpec tanhWitnessParams x 0 1 =
        4 / Real.cosh z₀ ^ 2 - 3 / Real.cosh z₁ ^ 2 := by
  rw [inputJacobian_eq_productJacobian_tanhWitness, productJacobian_def]
  have hpre0 : preActivation tanhWitnessSpec tanhWitnessParams x 0 0 = x 0 + 2 * x 1 + 1 := by
    simp [tanhWitnessParams, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpre1 : preActivation tanhWitnessSpec tanhWitnessParams x 0 1 = -x 0 + x 1 - 1 := by
    simp [tanhWitnessParams, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hdiag1 : layerDerivDiag tanhWitnessSpec tanhWitnessParams x 1 = 1 :=
    layerDerivDiag_of_val_add_one_eq tanhWitnessSpec tanhWitnessParams x 1 rfl
  have hdiag0 :
      layerDerivDiag tanhWitnessSpec tanhWitnessParams x 0 =
        Matrix.diagonal (fun j ↦
          deriv Real.tanh (preActivation tanhWitnessSpec tanhWitnessParams x 0 j)) := by
    simpa using layerDerivDiag_castSucc tanhWitnessSpec tanhWitnessParams x 0
  change prefixProductJacobian tanhWitnessSpec tanhWitnessParams x (Fin.succ 1) 0 0 = _ ∧
    prefixProductJacobian tanhWitnessSpec tanhWitnessParams x (Fin.succ 1) 0 1 = _
  rw [prefixProductJacobian_succ, hdiag1, Matrix.one_mul]
  constructor
  · rw [Matrix.mul_apply]
    change (∑ k : Fin 2, !![2, -3] 0 k *
      prefixProductJacobian tanhWitnessSpec tanhWitnessParams x (Fin.succ 0) k 0) = _
    rw [prefixProductJacobian_succ, hdiag0]
    simp_rw [Matrix.mul_apply]
    change (∑ k : Fin 2, !![2, -3] 0 k *
      ∑ j : Fin 2, (∑ l : Fin 2,
        Matrix.diagonal (fun m ↦
          deriv Real.tanh (preActivation tanhWitnessSpec tanhWitnessParams x 0 m)) k l *
          !![1, 2; -1, 1] l j) *
        prefixProductJacobian tanhWitnessSpec tanhWitnessParams x 0 j 0) = _
    rw [prefixProductJacobian_zero]
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply, Real.deriv_tanh,
      hpre0, hpre1]
    norm_num
    ring
  · rw [Matrix.mul_apply]
    change (∑ k : Fin 2, !![2, -3] 0 k *
      prefixProductJacobian tanhWitnessSpec tanhWitnessParams x (Fin.succ 0) k 1) = _
    rw [prefixProductJacobian_succ, hdiag0]
    simp_rw [Matrix.mul_apply]
    change (∑ k : Fin 2, !![2, -3] 0 k *
      ∑ j : Fin 2, (∑ l : Fin 2,
        Matrix.diagonal (fun m ↦
          deriv Real.tanh (preActivation tanhWitnessSpec tanhWitnessParams x 0 m)) k l *
          !![1, 2; -1, 1] l j) *
        prefixProductJacobian tanhWitnessSpec tanhWitnessParams x 0 j 1) = _
    rw [prefixProductJacobian_zero]
    simp only [Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.one_apply, Real.deriv_tanh,
      hpre0, hpre1]
    norm_num
    ring

end Papers.arxiv_2602_01136
