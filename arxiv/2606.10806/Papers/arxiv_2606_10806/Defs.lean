module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Chen, Xiang Jiang, "Moonshine: An
   Autonomous Mathematical Research Agent Centered on Conjecture Generation", arXiv:2606.10806
   (v1), https://arxiv.org/abs/2606.10806v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Neural Jacobian Conjecture: Definitions, Geometric Reformulation, and the Equal-Width Case

This module formalizes the foundational definitions, conjecture, geometric reformulation, and
equal-width injectivity theorem from Sections 2 and 3.1 of Xiaoyang Chen and Xiang Jiang,
*Moonshine: An Autonomous Mathematical Research Agent Centered on Conjecture Generation*
(`arXiv:2606.10806v1`).

## Main declarations

* `vecSigmoid`, `vecLogit`: componentwise logistic sigmoid `ℝ^N → ℝ^N` and its inverse
  componentwise logit on `(0, 1)^N`.
* `jacobianMatrix`: the `m × n` Jacobian matrix `DF(x)` of a map `F : (Fin n → ℝ) → (Fin m → ℝ)`.
* `AffineRidgeSigmoidNet`: one-hidden-layer affine-ridge sigmoid network
  `F(x) = W⁽²⁾ σ(W⁽¹⁾ x + b⁽¹⁾) + b⁽²⁾` of input/output dimension `n` and width `N`.
* `AffineRidgeSigmoidNet.IsPositiveJacobian`, `positiveJacobianNetworks`: the positive-Jacobian
  subclass `𝓝_{n,N}^+ = { F ∈ 𝓝_{n,N} : det DF(x) > 0 for all x ∈ ℝ^n }`.
* `NeuralJacobianConjectureFor`, `NeuralJacobianConjecture`: formal statement of the Neural
  Jacobian Conjecture (NJC).
* `AffineRidgeSigmoidNet.hiddenManifold`, `AffineRidgeSigmoidNet.outputKernel`,
  `AffineRidgeSigmoidNet.geometricFiberUnique`,
  `AffineRidgeSigmoidNet.injective_iff_geometricFiberUnique_of_injective_inputWeights`,
  `AffineRidgeSigmoidNet.det_jacobianMatrix_ne_zero_iff_transversal`: hidden-layer geometric
  reformulation of global injectivity and transversality.
* `AffineRidgeSigmoidNet.injective_of_eq_width`: global injectivity in the equal-width case
  `N = n`.

## Source correspondence

* Section 2.1 (`arXiv:2606.10806v1`, Definitions 2.1–2.2) -> `vecSigmoid`, `jacobianMatrix`,
  `AffineRidgeSigmoidNet`, `AffineRidgeSigmoidNet.IsPositiveJacobian`,
  `positiveJacobianNetworks`.
* Section 2.2 (`arXiv:2606.10806v1`, Conjecture 2.3) -> `NeuralJacobianConjectureFor`,
  `NeuralJacobianConjecture`.
* Section 2.3 (`arXiv:2606.10806v1`) -> `AffineRidgeSigmoidNet.hiddenManifold`,
  `AffineRidgeSigmoidNet.outputKernel`, `AffineRidgeSigmoidNet.geometricFiberUnique`,
  `AffineRidgeSigmoidNet.injective_iff_geometricFiberUnique_of_injective_inputWeights`,
  `AffineRidgeSigmoidNet.det_jacobianMatrix_ne_zero_iff_transversal`.
  * Section 3.1 (`arXiv:2606.10806v1`, Proposition 3.1) ->
    `AffineRidgeSigmoidNet.injective_of_eq_width`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_10806

open scoped Matrix

/-! ### Componentwise sigmoid, componentwise logit, and Jacobian matrices -/

/-- Componentwise logistic sigmoid `σ : (Fin N → ℝ) → (Fin N → ℝ)`,
`σ(z)_i = (1 + exp (-z_i))⁻¹`. -/
noncomputable def vecSigmoid {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.sigmoid (z i)

lemma vecSigmoid_def {N : ℕ} (z : Fin N → ℝ) :
    vecSigmoid z = fun i ↦ Real.sigmoid (z i) :=
  rfl

@[simp]
lemma vecSigmoid_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    vecSigmoid z i = Real.sigmoid (z i) :=
  rfl

/-- Componentwise sigmoid is globally injective. -/
theorem vecSigmoid_injective {N : ℕ} : Function.Injective (vecSigmoid (N := N)) := by
  intro u v huv
  ext i
  exact Real.sigmoid_injective (congrFun huv i)

/-- Every coordinate of `vecSigmoid z` lies in the open unit interval `(0, 1)`. -/
theorem vecSigmoid_mem_Ioo {N : ℕ} (z : Fin N → ℝ) (i : Fin N) :
    vecSigmoid z i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.sigmoid_pos (z i), Real.sigmoid_lt_one (z i)⟩

/-- Componentwise sigmoid is smooth (`C^ω`, hence `C^∞`). -/
theorem contDiff_vecSigmoid {N : ℕ} : ContDiff ℝ ⊤ (vecSigmoid (N := N)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  exact (contDiff_sigmoid.of_le le_top).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff

/-- Componentwise sigmoid is differentiable everywhere. -/
theorem differentiable_vecSigmoid {N : ℕ} : Differentiable ℝ (vecSigmoid (N := N)) :=
  contDiff_vecSigmoid.differentiable (by simp)

/-- Componentwise logit `logit : (Fin N → ℝ) → (Fin N → ℝ)`,
`logit(u)_i = log (u_i / (1 - u_i))`. -/
noncomputable def vecLogit {N : ℕ} (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ Real.log (u i / (1 - u i))

lemma vecLogit_def {N : ℕ} (u : Fin N → ℝ) :
    vecLogit u = fun i ↦ Real.log (u i / (1 - u i)) :=
  rfl

@[simp]
lemma vecLogit_apply {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    vecLogit u i = Real.log (u i / (1 - u i)) :=
  rfl

/-- Componentwise logit is a right inverse of `vecSigmoid` on `(0, 1)^N`. -/
theorem vecSigmoid_vecLogit {N : ℕ} {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) :
    vecSigmoid (vecLogit u) = u := by
  ext i
  exact Real.sigmoid_log_div_one_sub (hu i).1 (hu i).2

/-- Componentwise logit is a left inverse of `vecSigmoid` on `ℝ^N`. -/
@[simp]
theorem vecLogit_vecSigmoid {N : ℕ} (z : Fin N → ℝ) :
    vecLogit (vecSigmoid z) = z := by
  ext i
  exact Real.log_sigmoid_div_one_sub (z i)

/-- The `m × n` Jacobian matrix `DF(x)` of a map `F : (Fin n → ℝ) → (Fin m → ℝ)` at `x`,
defined as the matrix of the Fréchet derivative `fderiv ℝ F x` in the standard bases. -/
noncomputable def jacobianMatrix {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

lemma jacobianMatrix_def {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) :
    jacobianMatrix F x = LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap :=
  rfl

@[simp]
lemma jacobianMatrix_apply {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  simp [jacobianMatrix, LinearMap.toMatrix'_apply]

/-- Compute `jacobianMatrix` from an explicit `HasFDerivAt` witness. -/
theorem jacobianMatrix_eq_toMatrix'_of_hasFDerivAt {n m : ℕ}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} {f' : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)}
    {x : Fin n → ℝ} (hf : HasFDerivAt F f' x) :
    jacobianMatrix F x = LinearMap.toMatrix' f'.toLinearMap := by
  rw [jacobianMatrix_def, hf.fderiv]

/-- Chain rule for Jacobian matrices: `D(G ∘ F)(x) = DG(F(x)) · DF(x)`. -/
theorem jacobianMatrix_comp {n k m : ℕ} {G : (Fin k → ℝ) → (Fin m → ℝ)}
    {F : (Fin n → ℝ) → (Fin k → ℝ)} {x : Fin n → ℝ}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jacobianMatrix (G ∘ F) x = jacobianMatrix G (F x) * jacobianMatrix F x := by
  rw [jacobianMatrix_def, fderiv_comp x hG hF, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix'_comp, jacobianMatrix_def, jacobianMatrix_def]

/-- The Jacobian matrix of an affine map `x ↦ A *ᵥ x + b` is `A`. -/
theorem jacobianMatrix_mulVec_add {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) :
    jacobianMatrix (fun y ↦ A *ᵥ y + b) x = A := by
  have hlin : HasFDerivAt (fun y : Fin n → ℝ ↦ A.mulVecLin y)
      A.mulVecLin.toContinuousLinearMap x :=
    A.mulVecLin.toContinuousLinearMap.hasFDerivAt
  have haff : HasFDerivAt (fun y : Fin n → ℝ ↦ A *ᵥ y + b)
      A.mulVecLin.toContinuousLinearMap x :=
    hlin.add_const b
  rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt haff]
  ext i j
  simp [LinearMap.toMatrix'_apply]

/-- The Jacobian matrix of `vecSigmoid` at `z` is `diag(σ'(z_1), ..., σ'(z_N))`. -/
theorem jacobianMatrix_vecSigmoid {N : ℕ} (z : Fin N → ℝ) :
    jacobianMatrix vecSigmoid z =
      Matrix.diagonal (fun i ↦ Real.sigmoid (z i) * (1 - Real.sigmoid (z i))) := by
  have hpi : HasFDerivAt (vecSigmoid (N := N))
      (ContinuousLinearMap.pi fun i ↦
        (Real.sigmoid (z i) * (1 - Real.sigmoid (z i))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i) z := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    exact (Real.hasDerivAt_sigmoid (z i)).comp_hasFDerivAt z
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt
  rw [jacobianMatrix_eq_toMatrix'_of_hasFDerivAt hpi]
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-! ### Affine-ridge sigmoid networks and the Neural Jacobian Conjecture -/

/-- A one-hidden-layer affine-ridge sigmoid network `F : ℝ^n → ℝ^n` of hidden-layer width `N`,
given by `F(x) = W⁽²⁾ σ(W⁽¹⁾ x + b⁽¹⁾) + b⁽²⁾`. -/
@[ext]
structure AffineRidgeSigmoidNet (n N : ℕ) where
  /-- Input-to-hidden weight matrix `W⁽¹⁾ ∈ ℝ^{N × n}`. -/
  inputWeights : Matrix (Fin N) (Fin n) ℝ
  /-- Hidden-to-output weight matrix `W⁽²⁾ ∈ ℝ^{n × N}`. -/
  outputWeights : Matrix (Fin n) (Fin N) ℝ
  /-- Hidden-layer bias vector `b⁽¹⁾ ∈ ℝ^N`. -/
  hiddenBias : Fin N → ℝ
  /-- Output-layer bias vector `b⁽²⁾ ∈ ℝ^n`. -/
  outputBias : Fin n → ℝ

namespace AffineRidgeSigmoidNet

/-- Hidden-layer activation map `h(x) = σ(W⁽¹⁾ x + b⁽¹⁾) ∈ (0, 1)^N`. -/
noncomputable def hiddenLayer {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) : Fin N → ℝ :=
  vecSigmoid (net.inputWeights *ᵥ x + net.hiddenBias)

lemma hiddenLayer_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) (x : Fin n → ℝ) :
    net.hiddenLayer x = vecSigmoid (net.inputWeights *ᵥ x + net.hiddenBias) :=
  rfl

@[simp]
lemma hiddenLayer_apply {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) (i : Fin N) :
    net.hiddenLayer x i = Real.sigmoid ((net.inputWeights *ᵥ x + net.hiddenBias) i) :=
  rfl

/-- Evaluation map `F(x) = W⁽²⁾ σ(W⁽¹⁾ x + b⁽¹⁾) + b⁽²⁾` of an affine-ridge sigmoid network. -/
noncomputable def eval {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  net.outputWeights *ᵥ net.hiddenLayer x + net.outputBias

noncomputable instance {n N : ℕ} :
    CoeFun (AffineRidgeSigmoidNet n N) (fun _ ↦ (Fin n → ℝ) → (Fin n → ℝ)) where
  coe := eval

lemma eval_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) (x : Fin n → ℝ) :
    net x = net.outputWeights *ᵥ net.hiddenLayer x + net.outputBias :=
  rfl

@[simp]
lemma eval_apply {n N : ℕ} (net : AffineRidgeSigmoidNet n N) (x : Fin n → ℝ) :
    net x =
      net.outputWeights *ᵥ vecSigmoid (net.inputWeights *ᵥ x + net.hiddenBias) +
        net.outputBias :=
  rfl

/-- Diagonal matrix `D(x) = diag(σ'((W⁽¹⁾ x + b⁽¹⁾)_1), ..., σ'((W⁽¹⁾ x + b⁽¹⁾)_N))` of hidden
unit derivatives at `x`. -/
noncomputable def sigmoidDerivDiag {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i ↦
    let z := (net.inputWeights *ᵥ x + net.hiddenBias) i
    Real.sigmoid z * (1 - Real.sigmoid z)

lemma sigmoidDerivDiag_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) (x : Fin n → ℝ) :
    net.sigmoidDerivDiag x =
      Matrix.diagonal fun i ↦
        let z := (net.inputWeights *ᵥ x + net.hiddenBias) i
        Real.sigmoid z * (1 - Real.sigmoid z) :=
  rfl

@[simp]
lemma sigmoidDerivDiag_apply {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) (i j : Fin N) :
    net.sigmoidDerivDiag x i j =
      if i = j then
        let z := (net.inputWeights *ᵥ x + net.hiddenBias) i
        Real.sigmoid z * (1 - Real.sigmoid z)
      else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [sigmoidDerivDiag_def]
  · simp [sigmoidDerivDiag_def, hij]

/-- Every diagonal entry of `net.sigmoidDerivDiag x` is strictly positive. -/
theorem sigmoidDerivDiag_diag_pos {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) (i : Fin N) :
    0 < net.sigmoidDerivDiag x i i := by
  simp only [sigmoidDerivDiag_def, Matrix.diagonal_apply_eq]
  have h1 := Real.sigmoid_pos ((net.inputWeights *ᵥ x + net.hiddenBias) i)
  have h2 := sub_pos.mpr (Real.sigmoid_lt_one ((net.inputWeights *ᵥ x + net.hiddenBias) i))
  exact mul_pos h1 h2

/-- The determinant of `net.sigmoidDerivDiag x` is strictly positive. -/
theorem det_sigmoidDerivDiag_pos {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) :
    0 < (net.sigmoidDerivDiag x).det := by
  rw [sigmoidDerivDiag_def, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ by
    simpa [sigmoidDerivDiag_def] using net.sigmoidDerivDiag_diag_pos x i

/-- The evaluation map of an affine-ridge sigmoid network is smooth (`C^∞`). -/
theorem contDiff_eval {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    ContDiff ℝ ⊤ (net : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have h1 : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ net.inputWeights *ᵥ x + net.hiddenBias) :=
    (net.inputWeights.mulVecLin.toContinuousLinearMap.contDiff).add contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ net.hiddenLayer x) :=
    contDiff_vecSigmoid.comp h1
  exact (net.outputWeights.mulVecLin.toContinuousLinearMap.contDiff.comp h2).add contDiff_const

/-- The evaluation map of an affine-ridge sigmoid network is differentiable everywhere. -/
theorem differentiable_eval {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    Differentiable ℝ (net : (Fin n → ℝ) → (Fin n → ℝ)) :=
  net.contDiff_eval.differentiable (by simp)

/-- Chain-rule factorization of the network Jacobian:
`DF(x) = W⁽²⁾ · D(x) · W⁽¹⁾`. -/
theorem jacobianMatrix_eval {n N : ℕ} (net : AffineRidgeSigmoidNet n N)
    (x : Fin n → ℝ) :
    jacobianMatrix net x =
      net.outputWeights * net.sigmoidDerivDiag x * net.inputWeights := by
  let aff1 : (Fin n → ℝ) → (Fin N → ℝ) := fun y ↦ net.inputWeights *ᵥ y + net.hiddenBias
  let aff2 : (Fin N → ℝ) → (Fin n → ℝ) := fun w ↦ net.outputWeights *ᵥ w + net.outputBias
  have haff1 : Differentiable ℝ aff1 :=
    (net.inputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
  have haff2 : Differentiable ℝ aff2 :=
    (net.outputWeights.mulVecLin.toContinuousLinearMap.differentiable).add_const _
  have hcomp : (net : (Fin n → ℝ) → (Fin n → ℝ)) = aff2 ∘ (vecSigmoid ∘ aff1) := rfl
  rw [hcomp, jacobianMatrix_comp (haff2 _) (differentiable_vecSigmoid.comp haff1 x),
    jacobianMatrix_comp (differentiable_vecSigmoid _) (haff1 x),
    jacobianMatrix_mulVec_add, jacobianMatrix_vecSigmoid, jacobianMatrix_mulVec_add,
    Matrix.mul_assoc]
  rfl

/-- Positive-Jacobian condition `det DF(x) > 0` for all `x ∈ ℝ^n`. -/
def IsPositiveJacobian {n N : ℕ} (net : AffineRidgeSigmoidNet n N) : Prop :=
  ∀ x : Fin n → ℝ, 0 < (jacobianMatrix net x).det

@[simp]
lemma isPositiveJacobian_iff {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    net.IsPositiveJacobian ↔ ∀ x : Fin n → ℝ, 0 < (jacobianMatrix net x).det :=
  Iff.rfl

end AffineRidgeSigmoidNet

/-- The positive-Jacobian subclass `𝓝_{n,N}^+ = { F ∈ 𝓝_{n,N} : det DF(x) > 0 for all x }`
(Definition 2.2 of `arXiv:2606.10806v1`). -/
def positiveJacobianNetworks (n N : ℕ) : Set (AffineRidgeSigmoidNet n N) :=
  {net | net.IsPositiveJacobian}

@[simp]
lemma mem_positiveJacobianNetworks_iff {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    net ∈ positiveJacobianNetworks n N ↔ net.IsPositiveJacobian :=
  Iff.rfl

/-- The Neural Jacobian Conjecture at fixed dimensions `(n, N)`: every network in
`𝓝_{n,N}^+` is globally injective (Conjecture 2.3 of `arXiv:2606.10806v1`). -/
def NeuralJacobianConjectureFor (n N : ℕ) : Prop :=
  ∀ net ∈ positiveJacobianNetworks n N, Function.Injective net

/-- The **Neural Jacobian Conjecture (NJC)** (Conjecture 2.3 of `arXiv:2606.10806v1`):
for all `n, N ≥ 1`, every one-hidden-layer affine-ridge sigmoid network `F : ℝ^n → ℝ^n` of width
`N` satisfying `det DF(x) > 0` for all `x ∈ ℝ^n` is globally injective. -/
def NeuralJacobianConjecture : Prop :=
  ∀ n N : ℕ, 1 ≤ n → 1 ≤ N → NeuralJacobianConjectureFor n N

/-! ### Geometric reformulation in hidden-layer space (Section 2.3) -/

namespace AffineRidgeSigmoidNet

/-- The hidden-layer image `X_1 = h(ℝ^n) ⊂ (0, 1)^N`. -/
noncomputable def hiddenManifold {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    Set (Fin N → ℝ) :=
  Set.range net.hiddenLayer

lemma hiddenManifold_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    net.hiddenManifold = Set.range net.hiddenLayer :=
  rfl

/-- The output kernel subspace `X_2 = ker W⁽²⁾ ⊂ ℝ^N`. -/
def outputKernel {n N : ℕ} (net : AffineRidgeSigmoidNet n N) : Submodule ℝ (Fin N → ℝ) :=
  LinearMap.ker net.outputWeights.mulVecLin

lemma outputKernel_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    net.outputKernel = LinearMap.ker net.outputWeights.mulVecLin :=
  rfl

/-- Every affine fiber `p + X_2` through `p ∈ X_1` meets `X_1` only at `p`. -/
def geometricFiberUnique {n N : ℕ} (net : AffineRidgeSigmoidNet n N) : Prop :=
  ∀ p ∈ net.hiddenManifold, ({v | v - p ∈ net.outputKernel} ∩ net.hiddenManifold) = {p}

lemma geometricFiberUnique_def {n N : ℕ} (net : AffineRidgeSigmoidNet n N) :
    net.geometricFiberUnique =
      ∀ p ∈ net.hiddenManifold, ({v | v - p ∈ net.outputKernel} ∩ net.hiddenManifold) = {p} :=
  rfl

/-- Injectivity of the hidden-layer map `h(x) = σ(W⁽¹⁾ x + b⁽¹⁾)` when `W⁽¹⁾` has injective
matrix-vector multiplication. -/
theorem hiddenLayer_injective_of_injective_inputWeights {n N : ℕ}
    {net : AffineRidgeSigmoidNet n N} (hinj : Function.Injective net.inputWeights.mulVecLin) :
    Function.Injective net.hiddenLayer := by
  intro x y hxy
  have hlin : net.inputWeights *ᵥ x + net.hiddenBias =
      net.inputWeights *ᵥ y + net.hiddenBias :=
    vecSigmoid_injective hxy
  exact hinj (add_right_cancel hlin)

/-- Geometric reformulation of global injectivity (Section 2.3 of `arXiv:2606.10806v1`):
when `W⁽¹⁾` has full column rank (so `h` is injective), `F` is globally injective if and only
if `(p + X_2) ∩ X_1 = {p}` for every `p ∈ X_1`. -/
theorem injective_iff_geometricFiberUnique_of_injective_inputWeights {n N : ℕ}
    {net : AffineRidgeSigmoidNet n N} (hinj : Function.Injective net.inputWeights.mulVecLin) :
    Function.Injective net ↔ net.geometricFiberUnique := by
  have hh : Function.Injective net.hiddenLayer :=
    net.hiddenLayer_injective_of_injective_inputWeights hinj
  constructor
  · intro hF p hp
    rcases hp with ⟨x, rfl⟩
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hiddenManifold, Set.mem_range,
      outputKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hker, ⟨y, rfl⟩⟩
      have heq : net y = net x := by
        simp only [eval_def]
        rw [← sub_eq_zero, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
        exact hker
      rw [hF heq]
    · rintro rfl
      exact ⟨by simp, ⟨x, rfl⟩⟩
  · intro hgeom x y hxy
    have hp : net.hiddenLayer y ∈ net.hiddenManifold := ⟨y, rfl⟩
    have hmem : net.hiddenLayer x ∈
        ({v | v - net.hiddenLayer y ∈ net.outputKernel} ∩ net.hiddenManifold) := by
      refine ⟨?_, ⟨x, rfl⟩⟩
      simp only [Set.mem_ofPred_eq, outputKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.mulVec_sub, sub_eq_zero]
      have hxy' : net.outputWeights *ᵥ net.hiddenLayer x + net.outputBias =
          net.outputWeights *ᵥ net.hiddenLayer y + net.outputBias := hxy
      exact add_right_cancel hxy'
    rw [hgeom (net.hiddenLayer y) hp, Set.mem_singleton_iff] at hmem
    exact hh hmem

private lemma bijective_mulVecLin_iff_isUnit_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Function.Bijective M.mulVecLin ↔ IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hbij
    let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    have hN : ∀ v : Fin n → ℝ, N *ᵥ v = e.symm v := fun v ↦ by
      simp [N]
    refine ⟨⟨M, N, ?_, ?_⟩, rfl⟩
    · ext i j
      have h1 : M *ᵥ (N *ᵥ Pi.single j 1) = Pi.single j 1 := by
        rw [hN]
        exact e.apply_symm_apply (Pi.single j 1)
      have h2 := congrFun h1 i
      change (M *ᵥ N.col j) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
    · ext i j
      have h1 : N *ᵥ (M *ᵥ Pi.single j 1) = Pi.single j 1 := by
        rw [hN]
        exact e.symm_apply_apply (Pi.single j 1)
      have h2 := congrFun h1 i
      change (N *ᵥ M.col j) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h2
  · rintro ⟨u, rfl⟩
    refine ⟨fun v w hvw ↦ ?_, fun v ↦ ⟨(↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v, ?_⟩⟩
    · have hvw' : (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := hvw
      calc v = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑u) *ᵥ v := by simp
        _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((u : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
        _ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
          rw [hvw']
        _ = ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑u) *ᵥ w := by
          rw [Matrix.mulVec_mulVec]
        _ = w := by simp
    · calc (u : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)
          = ((u : Matrix (Fin n) (Fin n) ℝ) * ↑u⁻¹) *ᵥ v :=
            Matrix.mulVec_mulVec v _ _
        _ = v := by simp

private lemma injective_mulVecLin_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M.det) : Function.Injective M.mulVecLin :=
  ((bijective_mulVecLin_iff_isUnit_det M).mpr hM).1

/-- Transversality characterization of nondegenerate Jacobian determinant (Section 2.3):
for full-rank weight matrices `W⁽¹⁾, W⁽²⁾` (`rank W⁽¹⁾ = rank W⁽²⁾ = n`), `det DF(x) ≠ 0` if and
only if `D(x)(Im W⁽¹⁾)` and `ker W⁽²⁾` are complementary subspaces of `ℝ^N`. -/
theorem det_jacobianMatrix_ne_zero_iff_transversal {n N : ℕ}
    (net : AffineRidgeSigmoidNet n N)
    (hinjB : Function.Injective net.inputWeights.mulVecLin)
    (hsurjA : Function.Surjective net.outputWeights.mulVecLin)
    (x : Fin n → ℝ) :
    (jacobianMatrix net x).det ≠ 0 ↔
      IsCompl (Submodule.map (net.sigmoidDerivDiag x).mulVecLin
        (LinearMap.range net.inputWeights.mulVecLin)) net.outputKernel := by
  have hcomp :
      Submodule.map (net.sigmoidDerivDiag x).mulVecLin
        (LinearMap.range net.inputWeights.mulVecLin) =
      LinearMap.range ((net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [hcomp, jacobianMatrix_eval, ← isUnit_iff_ne_zero,
    ← bijective_mulVecLin_iff_isUnit_det]
  have hlin : (net.outputWeights * (net.sigmoidDerivDiag x * net.inputWeights)).mulVecLin =
      net.outputWeights.mulVecLin.comp
        ((net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) := by
    rw [Matrix.mulVecLin_mul]
  rw [Matrix.mul_assoc, hlin]
  constructor
  · intro hbij
    have hker : LinearMap.ker (net.outputWeights.mulVecLin.comp
        (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hbij.1
    have hrange : LinearMap.range (net.outputWeights.mulVecLin.comp
        (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) = ⊤ :=
      LinearMap.range_eq_top.mpr hbij.2
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, outputKernel, LinearMap.mem_ker,
        Submodule.mem_bot]
      refine ⟨?_, fun hv ↦ ⟨⟨0, by simp [hv]⟩, by simp [hv]⟩⟩
      rintro ⟨⟨u, rfl⟩, h0⟩
      have hu : u ∈ LinearMap.ker (net.outputWeights.mulVecLin.comp
          (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) := by
        simpa [LinearMap.mem_ker] using h0
      rw [hker, Submodule.mem_bot] at hu
      simp [hu]
    · ext v
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨u, hu⟩ : net.outputWeights.mulVecLin v ∈
          LinearMap.range (net.outputWeights.mulVecLin.comp
            (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) := by
        rw [hrange]
        trivial
      have hsub : v - (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin u ∈
          net.outputKernel := by
        simp only [outputKernel, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hu.symm
      have heq : (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin u +
          (v - (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin u) = v :=
        add_sub_cancel _ _
      rw [← heq]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ u) hsub
  · intro hcompl
    have hdisj : Disjoint (LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin)
        net.outputKernel := hcompl.disjoint
    have hcodisj :
        Codisjoint (LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin)
          net.outputKernel := hcompl.codisjoint
    have hsum_top : LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin ⊔
        net.outputKernel = ⊤ := codisjoint_iff.mp hcodisj
    have hD_inj : Function.Injective (net.sigmoidDerivDiag x).mulVecLin :=
      injective_mulVecLin_of_isUnit_det
        (IsUnit.mk0 _ (net.det_sigmoidDerivDiag_pos x).ne')
    have hDB_inj : Function.Injective (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.coe_comp]
      exact hD_inj.comp hinjB
    refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp ?_⟩
    · ext u
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mem_bot]
      refine ⟨fun hu ↦ ?_, fun hu ↦ by simp [hu]⟩
      have hmem : (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin u ∈
          LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin ⊓
            net.outputKernel :=
        ⟨LinearMap.mem_range_self _ u, hu⟩
      rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
      exact hDB_inj (by simpa using hmem)
    · have hmap_top : Submodule.map net.outputWeights.mulVecLin
          (LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin) =
          LinearMap.range net.outputWeights.mulVecLin := by
        have h1 : Submodule.map net.outputWeights.mulVecLin
            (LinearMap.range (net.sigmoidDerivDiag x * net.inputWeights).mulVecLin ⊔
              net.outputKernel) =
            Submodule.map net.outputWeights.mulVecLin ⊤ := congrArg _ hsum_top
        rw [Submodule.map_sup, Submodule.map_top] at h1
        have hker0 : Submodule.map net.outputWeights.mulVecLin net.outputKernel = ⊥ :=
          Submodule.map_le_iff_le_comap.mpr le_rfl |> le_bot_iff.mp
        rw [hker0, sup_bot_eq] at h1
        exact h1
      rw [LinearMap.range_comp, hmap_top]
      exact LinearMap.range_eq_top.mpr hsurjA

/-! ### The equal-width case `N = n` (Section 3.1, Proposition 3.1) -/

/-- **Proposition 3.1 (`arXiv:2606.10806v1`, Section 3.1)**:
In the equal-width case `N = n`, every network `F ∈ 𝓝_{n,n}^+` has invertible weight matrices
`W⁽¹⁾, W⁽²⁾ ∈ GL_n(ℝ)` and is globally injective. -/
theorem injective_of_eq_width {n : ℕ} {net : AffineRidgeSigmoidNet n n}
    (hpos : net.IsPositiveJacobian) :
    Function.Injective net := by
  have hdet0 : (jacobianMatrix net 0).det ≠ 0 := (hpos 0).ne'
  rw [jacobianMatrix_eval, Matrix.det_mul, Matrix.det_mul] at hdet0
  have hA : IsUnit net.outputWeights.det :=
    IsUnit.mk0 _ (left_ne_zero_of_mul (left_ne_zero_of_mul hdet0))
  have hB : IsUnit net.inputWeights.det :=
    IsUnit.mk0 _ (right_ne_zero_of_mul hdet0)
  have hA_inj : Function.Injective net.outputWeights.mulVecLin :=
    injective_mulVecLin_of_isUnit_det hA
  have hB_inj : Function.Injective net.inputWeights.mulVecLin :=
    injective_mulVecLin_of_isUnit_det hB
  intro x y hxy
  have h1 : net.outputWeights *ᵥ net.hiddenLayer x + net.outputBias =
      net.outputWeights *ᵥ net.hiddenLayer y + net.outputBias := hxy
  have h2 : net.hiddenLayer x = net.hiddenLayer y := hA_inj (add_right_cancel h1)
  have h3 : net.inputWeights *ᵥ x + net.hiddenBias =
      net.inputWeights *ᵥ y + net.hiddenBias := vecSigmoid_injective h2
  exact hB_inj (add_right_cancel h3)

end AffineRidgeSigmoidNet

end Papers.arxiv_2606_10806
