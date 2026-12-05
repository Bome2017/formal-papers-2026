module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao
   Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu, "efficient matrix-free gauss-newton
   traveltime tomography on full-metric deformed grids", arXiv:2609.14982,
   https://arxiv.org/abs/2609.14982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_14982.BlockTriangularTransport
public import Papers.arxiv_2609_14982.DependencyGraph
public import Papers.arxiv_2609_14982.LocalBlockMMatrix

import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix-Free Gauss-Newton-Krylov Tomography and Reusable SCC/BTF Workflow

Formalization of Sections 4.4, 4.5, and 4.7 (Algorithm 1) of Huang et al., *Efficient Matrix-Free
Gauss-Newton Traveltime Tomography on Full-Metric Deformed Grids* (`arXiv:2609.14982v1`):

1. **Paired matrix-free Jacobian and transpose actions (§4.4, Eqs. 22–24)**:
   `sourceJacobianAction`, `sourceJacobianTransposeAction`,
   `sourceJacobianAction_eq_explicit_mulVec`, `sourceJacobianAction_of_direct_zero`,
   `sourceJacobian_adjoint_pairing`, `multiSourceJacobianAction`,
   `multiSourceJacobianTransposeAction`, and `multiSourceJacobian_adjoint_pairing`.
2. **Regularized Gauss-Newton and augmented Krylov least-squares operator (§4.5, Eqs. 25–30)**:
   `dataResidual`, `relativeDampingMatrix`, `gnQuadraticObjective`, `augmentedKrylovAction`,
   `augmentedKrylovTransposeAction`, `augmentedKrylov_adjoint_pairing`,
   `gnQuadraticObjective_eq_half_augmented_residual_sq`, `gnNormalEquations_iff_isMinOn`, and
   `gnNormalEquations_strict_descent`.
3. **End-to-end matrix-free Gauss-Newton tomography (`\label{alg:overall-gn}`, §4.7)**:
   `weightedDataMisfit`, `armijoCondition`, `modelUpdate`, `FrozenSourceLinearization`,
   `gaussNewtonOuterIteration`, `runGaussNewtonTomography`,
   `runGaussNewtonTomography_misfit_antitone`, and `exists_endToEnd_gaussNewton_tomography_witness`.

## Main declarations

* `Papers.arxiv_2609_14982.sourceJacobianAction`,
  `Papers.arxiv_2609_14982.sourceJacobianTransposeAction`,
  `Papers.arxiv_2609_14982.sourceJacobianAction_eq_explicit_mulVec`,
  `Papers.arxiv_2609_14982.sourceJacobianAction_of_direct_zero`,
  `Papers.arxiv_2609_14982.sourceJacobian_adjoint_pairing`,
  `Papers.arxiv_2609_14982.multiSourceJacobianAction`,
  `Papers.arxiv_2609_14982.multiSourceJacobianTransposeAction`,
  `Papers.arxiv_2609_14982.multiSourceJacobian_adjoint_pairing`.
* `Papers.arxiv_2609_14982.dataResidual`, `Papers.arxiv_2609_14982.relativeDampingMatrix`,
  `Papers.arxiv_2609_14982.gnQuadraticObjective`,
  `Papers.arxiv_2609_14982.augmentedKrylovAction`,
  `Papers.arxiv_2609_14982.augmentedKrylovTransposeAction`,
  `Papers.arxiv_2609_14982.augmentedKrylov_adjoint_pairing`,
  `Papers.arxiv_2609_14982.gnQuadraticObjective_eq_half_augmented_residual_sq`,
  `Papers.arxiv_2609_14982.gnNormalEquations_iff_isMinOn`,
  `Papers.arxiv_2609_14982.gnNormalEquations_strict_descent`.
* `Papers.arxiv_2609_14982.weightedDataMisfit`, `Papers.arxiv_2609_14982.armijoCondition`,
  `Papers.arxiv_2609_14982.modelUpdate`, `Papers.arxiv_2609_14982.FrozenSourceLinearization`,
  `Papers.arxiv_2609_14982.gaussNewtonOuterIteration`,
  `Papers.arxiv_2609_14982.runGaussNewtonTomography`,
  `Papers.arxiv_2609_14982.runGaussNewtonTomography_misfit_antitone`,
  `Papers.arxiv_2609_14982.exists_endToEnd_gaussNewton_tomography_witness`.

## Source correspondence

Corresponds to `METRIC_SISC_final_submission.tex`
(`arXiv:2609.14982v1`), Section 4:
* Section 4.4 (`\label{paired-matrix-free-jacobian-and-transpose-actions}`, Eqs. 22–24):
  `sourceJacobianAction`, `sourceJacobianTransposeAction`,
  `sourceJacobianAction_eq_explicit_mulVec`, `sourceJacobianAction_of_direct_zero`,
  `sourceJacobian_adjoint_pairing`, `multiSourceJacobianAction`,
  `multiSourceJacobianTransposeAction`, `multiSourceJacobian_adjoint_pairing`.
* Section 4.5
  (`\label{regularized-gauss-newton-and-the-augmented-krylov-least-squares-operator}`,
  Eqs. 25–30): `dataResidual`, `relativeDampingMatrix`, `gnQuadraticObjective`,
  `augmentedKrylovAction`, `augmentedKrylovTransposeAction`, `augmentedKrylov_adjoint_pairing`,
  `gnQuadraticObjective_eq_half_augmented_residual_sq`, `gnNormalEquations_iff_isMinOn`,
  `gnNormalEquations_strict_descent`, `modelUpdate`.
* Section 4.7 (`\label{overall-algorithm}`, Algorithm 1 `\label{alg:overall-gn}`):
  `weightedDataMisfit`, `armijoCondition`, `FrozenSourceLinearization`,
  `gaussNewtonOuterIteration`, `runGaussNewtonTomography`,
  `runGaussNewtonTomography_misfit_antitone`, `exists_endToEnd_gaussNewton_tomography_witness`.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2609_14982

private lemma dotProduct_mulVec_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-! ### Section 4.4: Paired matrix-free Jacobian and transpose actions -/

section MatrixFreeJacobian

/-- Matrix-free source Jacobian action
`J_α p = P_α *ᵥ ℬ_α (C_α *ᵥ (M_α *ᵥ p)) + D_α *ᵥ (M_α *ᵥ p)` (Equation 22). -/
@[expose] noncomputable def sourceJacobianAction {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype P]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α D_α : Matrix Y_α V_α ℝ) (p : P → ℝ) : Y_α → ℝ :=
  let δs_α := M_α *ᵥ p
  P_α *ᵥ applyPrimalTraversal S_α (C_α *ᵥ δs_α) + D_α *ᵥ δs_α

/-- Matrix-free source transpose-Jacobian action
`J_αᵀ y_α = M_αᵀ *ᵥ (C_αᵀ *ᵥ ℬ_αᵀ (P_αᵀ *ᵥ y_α) + D_αᵀ *ᵥ y_α)` (Equation 23). -/
@[expose] noncomputable def sourceJacobianTransposeAction {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype Y_α]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α D_α : Matrix Y_α V_α ℝ) (y_α : Y_α → ℝ) : P → ℝ :=
  let lam_α := applyTransposeTraversal S_α (P_αᵀ *ᵥ y_α)
  M_αᵀ *ᵥ (C_αᵀ *ᵥ lam_α + D_αᵀ *ᵥ y_α)

/-- Operator identity for Equation 22:
`J_α p = ((P_α * S_α.A⁻¹ * C_α + D_α) * M_α) *ᵥ p`. -/
theorem sourceJacobianAction_eq_explicit_mulVec {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype P]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α D_α : Matrix Y_α V_α ℝ) (p : P → ℝ) :
    sourceJacobianAction S_α M_α C_α P_α D_α p =
      ((P_α * S_α.A⁻¹ * C_α + D_α) * M_α) *ᵥ p := by
  dsimp only [sourceJacobianAction]
  rw [applyPrimalTraversal_eq_inv_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Off-grid source special case (`D_α = 0`): `J_α p = P_α *ᵥ ℬ_α (C_α *ᵥ (M_α *ᵥ p))`. -/
@[simp] theorem sourceJacobianAction_of_direct_zero {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype P]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α : Matrix Y_α V_α ℝ) (p : P → ℝ) :
    sourceJacobianAction S_α M_α C_α P_α 0 p =
      P_α *ᵥ applyPrimalTraversal S_α (C_α *ᵥ (M_α *ᵥ p)) := by
  simp [sourceJacobianAction]

/-- Off-grid source special case (`D_α = 0`):
`J_αᵀ y_α = M_αᵀ *ᵥ (C_αᵀ *ᵥ ℬ_αᵀ (P_αᵀ *ᵥ y_α))`. -/
@[simp] theorem sourceJacobianTransposeAction_of_direct_zero {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype Y_α]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α : Matrix Y_α V_α ℝ) (y_α : Y_α → ℝ) :
    sourceJacobianTransposeAction S_α M_α C_α P_α 0 y_α =
      M_αᵀ *ᵥ (C_αᵀ *ᵥ applyTransposeTraversal S_α (P_αᵀ *ᵥ y_α)) := by
  simp [sourceJacobianTransposeAction]

/-- Exact discrete inner-product pairing `⟨J_α p, y_α⟩ = ⟨p, J_αᵀ y_α⟩` (Equations 22–23). -/
theorem sourceJacobian_adjoint_pairing {V_α P Y_α : Type*}
    [Fintype V_α] [DecidableEq V_α] [Fintype P] [Fintype Y_α]
    (S_α : SourceTransportSetup V_α) (M_α : Matrix V_α P ℝ)
    (C_α : Matrix V_α V_α ℝ) (P_α D_α : Matrix Y_α V_α ℝ)
    (p : P → ℝ) (y_α : Y_α → ℝ) :
    dotProduct (sourceJacobianAction S_α M_α C_α P_α D_α p) y_α =
      dotProduct p (sourceJacobianTransposeAction S_α M_α C_α P_α D_α y_α) := by
  dsimp only [sourceJacobianAction, sourceJacobianTransposeAction]
  rw [add_dotProduct, dotProduct_mulVec_eq P_α, applyTraversal_adjoint_pairing,
    dotProduct_mulVec_eq C_α, dotProduct_mulVec_eq D_α, ← dotProduct_add,
    dotProduct_mulVec_eq M_α]

/-- Global multi-source Jacobian action `(J p)_α = J_α p` (Equation 24). -/
@[expose] noncomputable def multiSourceJacobianAction {ι_s P : Type*} {V Y : ι_s → Type*}
    [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P]
    (S : ∀ α, SourceTransportSetup (V α)) (M : ∀ α, Matrix (V α) P ℝ)
    (C : ∀ α, Matrix (V α) (V α) ℝ) (P_op D : ∀ α, Matrix (Y α) (V α) ℝ)
    (p : P → ℝ) (α : ι_s) : Y α → ℝ :=
  sourceJacobianAction (S α) (M α) (C α) (P_op α) (D α) p

/-- Global multi-source transpose-Jacobian action `Jᵀ y = ∑ α, J_αᵀ y_α` (Equation 24). -/
@[expose] noncomputable def multiSourceJacobianTransposeAction {ι_s P : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [∀ α, Fintype (Y α)]
    (S : ∀ α, SourceTransportSetup (V α)) (M : ∀ α, Matrix (V α) P ℝ)
    (C : ∀ α, Matrix (V α) (V α) ℝ) (P_op D : ∀ α, Matrix (Y α) (V α) ℝ)
    (y : ∀ α, Y α → ℝ) : P → ℝ :=
  ∑ α : ι_s, sourceJacobianTransposeAction (S α) (M α) (C α) (P_op α) (D α) (y α)

/-- Global multi-source discrete inner-product pairing
`∑ α, ⟨(J p)_α, y_α⟩ = ⟨p, Jᵀ y⟩` (Equation 24). -/
theorem multiSourceJacobian_adjoint_pairing {ι_s P : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P]
    [∀ α, Fintype (Y α)]
    (S : ∀ α, SourceTransportSetup (V α)) (M : ∀ α, Matrix (V α) P ℝ)
    (C : ∀ α, Matrix (V α) (V α) ℝ) (P_op D : ∀ α, Matrix (Y α) (V α) ℝ)
    (p : P → ℝ) (y : ∀ α, Y α → ℝ) :
    ∑ α : ι_s, dotProduct (multiSourceJacobianAction S M C P_op D p α) (y α) =
      dotProduct p (multiSourceJacobianTransposeAction S M C P_op D y) := by
  simp_rw [multiSourceJacobianAction, multiSourceJacobianTransposeAction,
    sourceJacobian_adjoint_pairing, dotProduct_sum]

/-- Flatten source-indexed receiver vectors `∀ α, Y α → ℝ` into `(Σ α, Y α) → ℝ`. -/
@[expose] def packMultiSource {ι_s : Type*} {Y : ι_s → Type*}
    (f : ∀ α, Y α → ℝ) (idx : Σ α, Y α) : ℝ := f idx.1 idx.2

/-- Unflatten a concatenated receiver vector `(Σ α, Y α) → ℝ` by source index `α`. -/
@[expose] def unpackMultiSource {ι_s : Type*} {Y : ι_s → Type*}
    (y : (Σ α, Y α) → ℝ) (α : ι_s) (i : Y α) : ℝ := y ⟨α, i⟩

theorem multiSourceJacobian_sigma_adjoint_pairing {ι_s P : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P]
    [∀ α, Fintype (Y α)]
    (S : ∀ α, SourceTransportSetup (V α)) (M : ∀ α, Matrix (V α) P ℝ)
    (C : ∀ α, Matrix (V α) (V α) ℝ) (P_op D : ∀ α, Matrix (Y α) (V α) ℝ)
    (p : P → ℝ) (y : (Σ α, Y α) → ℝ) :
    dotProduct (packMultiSource (multiSourceJacobianAction S M C P_op D p)) y =
      dotProduct p (multiSourceJacobianTransposeAction S M C P_op D (unpackMultiSource y)) := by
  rw [← multiSourceJacobian_adjoint_pairing]
  simp only [dotProduct, Fintype.sum_sigma, packMultiSource, unpackMultiSource]

end MatrixFreeJacobian

/-! ### Section 4.5: Regularized Gauss-Newton and augmented Krylov least-squares operator -/

section GaussNewtonKrylov

/-- Nonlinear traveltime data residual `r_k = F(v_k) - dObs` (Equation 25). -/
@[expose] def dataResidual {P Y : Type*} (F : (P → ℝ) → (Y → ℝ))
    (dObs : Y → ℝ) (v : P → ℝ) : Y → ℝ := F v - dObs

@[simp] theorem dataResidual_apply {P Y : Type*} (F : (P → ℝ) → (Y → ℝ))
    (dObs : Y → ℝ) (v : P → ℝ) (i : Y) : dataResidual F dObs v i = F v i - dObs i := rfl

/-- Relative increment damping operator `S_k = γ * diag(v_k⁻¹)` (Equation 26). -/
@[expose] noncomputable def relativeDampingMatrix {P : Type*} [DecidableEq P]
    (γ : ℝ) (v : P → ℝ) : Matrix P P ℝ :=
  γ • Matrix.diagonal (fun i ↦ (v i)⁻¹)

@[simp] theorem relativeDampingMatrix_apply {P : Type*} [DecidableEq P]
    (γ : ℝ) (v : P → ℝ) (i j : P) :
    relativeDampingMatrix γ v i j = if i = j then γ * (v i)⁻¹ else 0 := by
  simp only [relativeDampingMatrix, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    mul_ite, mul_zero]

@[simp] theorem relativeDampingMatrix_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (γ : ℝ) (v δv : P → ℝ) (i : P) :
    (relativeDampingMatrix γ v *ᵥ δv) i = γ * ((v i)⁻¹ * δv i) := by
  simp [relativeDampingMatrix, Matrix.smul_mulVec, Matrix.mulVec_diagonal]

/-- Stabilized Gauss-Newton quadratic subproblem objective
`Φ_k(δv) = (1/2) ‖W_d (J_k δv + r_k)‖₂² + (λ²/2) ‖R δv‖₂² + (λ²/2) ‖S_k δv‖₂²` (Equation 27). -/
@[expose] noncomputable def gnQuadraticObjective {P Y M : Type*}
    [Fintype P] [Fintype Y] [Fintype M]
    (J_action : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ)
    (S_k : Matrix P P ℝ) (r_k : Y → ℝ) (lam : ℝ) (δv : P → ℝ) : ℝ :=
  let resData := W_d *ᵥ (J_action δv + r_k)
  (1 / 2 : ℝ) * dotProduct resData resData +
    (lam ^ 2 / 2) * dotProduct (R *ᵥ δv) (R *ᵥ δv) +
    (lam ^ 2 / 2) * dotProduct (S_k *ᵥ δv) (S_k *ᵥ δv)

/-- Discrete Euclidean inner product on `(Y → ℝ) × (M → ℝ) × (P → ℝ)`. -/
@[expose] def augmentedDotProduct {Y M P : Type*} [Fintype Y] [Fintype M] [Fintype P]
    (u v : (Y → ℝ) × (M → ℝ) × (P → ℝ)) : ℝ :=
  dotProduct u.1 v.1 + dotProduct u.2.1 v.2.1 + dotProduct u.2.2 v.2.2

@[simp] theorem augmentedDotProduct_apply {Y M P : Type*} [Fintype Y] [Fintype M] [Fintype P]
    (u v : (Y → ℝ) × (M → ℝ) × (P → ℝ)) :
    augmentedDotProduct u v =
      dotProduct u.1 v.1 + dotProduct u.2.1 v.2.1 + dotProduct u.2.2 v.2.2 := rfl

private lemma augmentedDotProduct_self_nonneg {Y M P : Type*} [Fintype Y] [Fintype M] [Fintype P]
    (u : (Y → ℝ) × (M → ℝ) × (P → ℝ)) : 0 ≤ augmentedDotProduct u u :=
  add_nonneg (add_nonneg (dotProduct_self_nonneg u.1) (dotProduct_self_nonneg u.2.1))
    (dotProduct_self_nonneg u.2.2)

/-- Matrix-free augmented Krylov forward operator
`𝒦_k p = (W_d *ᵥ J_k p, λ • (R *ᵥ p), λ • (S_k *ᵥ p))` (Equation 29). -/
@[expose] def augmentedKrylovAction {P Y M : Type*} [Fintype P] [Fintype Y]
    (J_action : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ)
    (S_k : Matrix P P ℝ) (lam : ℝ) (p : P → ℝ) : (Y → ℝ) × (M → ℝ) × (P → ℝ) :=
  (W_d *ᵥ J_action p, lam • (R *ᵥ p), lam • (S_k *ᵥ p))

/-- Matrix-free augmented Krylov transpose operator
`𝒦_kᵀ (y, z_R, z_S) = J_kᵀ (W_dᵀ *ᵥ y) + λ • (Rᵀ *ᵥ z_R) + λ • (S_kᵀ *ᵥ z_S)` (Equation 29). -/
@[expose] def augmentedKrylovTransposeAction {P Y M : Type*} [Fintype P] [Fintype Y] [Fintype M]
    (J_adj : (Y → ℝ) → (P → ℝ)) (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ)
    (S_k : Matrix P P ℝ) (lam : ℝ) (u : (Y → ℝ) × (M → ℝ) × (P → ℝ)) : P → ℝ :=
  J_adj (W_dᵀ *ᵥ u.1) + lam • (Rᵀ *ᵥ u.2.1) + lam • (S_kᵀ *ᵥ u.2.2)

private lemma augmentedKrylovAction_add {P Y M : Type*} [Fintype P] [Fintype Y]
    {J_action : (P → ℝ) → (Y → ℝ)}
    (hJ_add : ∀ u w, J_action (u + w) = J_action u + J_action w)
    (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ) (S_k : Matrix P P ℝ) (lam : ℝ) (u w : P → ℝ) :
    augmentedKrylovAction J_action W_d R S_k lam (u + w) =
      augmentedKrylovAction J_action W_d R S_k lam u +
        augmentedKrylovAction J_action W_d R S_k lam w := by
  ext <;> simp [augmentedKrylovAction, hJ_add, Matrix.mulVec_add, smul_add]

private lemma augmentedKrylovAction_smul {P Y M : Type*} [Fintype P] [Fintype Y]
    {J_action : (P → ℝ) → (Y → ℝ)}
    (hJ_smul : ∀ (c : ℝ) u, J_action (c • u) = c • J_action u)
    (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ) (S_k : Matrix P P ℝ) (lam c : ℝ) (u : P → ℝ) :
    augmentedKrylovAction J_action W_d R S_k lam (c • u) =
      c • augmentedKrylovAction J_action W_d R S_k lam u := by
  ext <;> simp [augmentedKrylovAction, hJ_smul, Matrix.mulVec_smul, smul_comm lam c]

/-- Exact discrete inner-product pairing `⟨𝒦_k p, u⟩ = ⟨p, 𝒦_kᵀ u⟩` (Equation 29). -/
theorem augmentedKrylov_adjoint_pairing {P Y M : Type*} [Fintype P] [Fintype Y] [Fintype M]
    {J_action : (P → ℝ) → (Y → ℝ)} {J_adj : (Y → ℝ) → (P → ℝ)}
    (hJ_adj : ∀ p y, dotProduct (J_action p) y = dotProduct p (J_adj y))
    (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ) (S_k : Matrix P P ℝ) (lam : ℝ)
    (p : P → ℝ) (u : (Y → ℝ) × (M → ℝ) × (P → ℝ)) :
    augmentedDotProduct (augmentedKrylovAction J_action W_d R S_k lam p) u =
      dotProduct p (augmentedKrylovTransposeAction J_adj W_d R S_k lam u) := by
  simp only [augmentedDotProduct_apply, augmentedKrylovAction, augmentedKrylovTransposeAction]
  rw [dotProduct_mulVec_eq W_d, hJ_adj, smul_dotProduct, dotProduct_mulVec_eq R, ← dotProduct_smul,
    smul_dotProduct, dotProduct_mulVec_eq S_k, ← dotProduct_smul, dotProduct_add, dotProduct_add]

/-- Equivalence of the regularized Gauss-Newton quadratic objective (Equation 27) and the
augmented least-squares objective (Equation 28):
`Φ_k(δv) = (1 / 2) * ‖𝒦_k δv - (-W_d *ᵥ r_k, 0, 0)‖₂²`. -/
theorem gnQuadraticObjective_eq_half_augmented_residual_sq {P Y M : Type*}
    [Fintype P] [Fintype Y] [Fintype M]
    (J_action : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ)
    (S_k : Matrix P P ℝ) (r_k : Y → ℝ) (lam : ℝ) (δv : P → ℝ) :
    gnQuadraticObjective J_action W_d R S_k r_k lam δv =
      (1 / 2 : ℝ) * augmentedDotProduct
        (augmentedKrylovAction J_action W_d R S_k lam δv - (-(W_d *ᵥ r_k), 0, 0))
        (augmentedKrylovAction J_action W_d R S_k lam δv - (-(W_d *ᵥ r_k), 0, 0)) := by
  simp only [gnQuadraticObjective, augmentedDotProduct_apply, augmentedKrylovAction,
    Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, sub_zero, ← Matrix.mulVec_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private lemma augmentedDotProduct_add_sq {Y M P : Type*} [Fintype Y] [Fintype M] [Fintype P]
    (a b : (Y → ℝ) × (M → ℝ) × (P → ℝ)) :
    augmentedDotProduct (a + b) (a + b) =
      augmentedDotProduct a a + 2 * augmentedDotProduct b a + augmentedDotProduct b b := by
  simp only [augmentedDotProduct_apply, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
  rw [dotProduct_comm a.1 b.1, dotProduct_comm a.2.1 b.2.1, dotProduct_comm a.2.2 b.2.2]
  ring

/-- Characterization of global minimizers of `Φ_k` on `P → ℝ`: `δv` minimizes `Φ_k` globally iff
it satisfies the augmented normal equations `𝒦_kᵀ (𝒦_k δv - (-W_d *ᵥ r_k, 0, 0)) = 0`. -/
theorem gnNormalEquations_iff_isMinOn {P Y M : Type*} [Fintype P] [Fintype Y] [Fintype M]
    {J_action : (P → ℝ) → (Y → ℝ)} {J_adj : (Y → ℝ) → (P → ℝ)}
    (hJ_add : ∀ u w, J_action (u + w) = J_action u + J_action w)
    (hJ_smul : ∀ (c : ℝ) u, J_action (c • u) = c • J_action u)
    (hJ_adj : ∀ p y, dotProduct (J_action p) y = dotProduct p (J_adj y))
    (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ) (S_k : Matrix P P ℝ) (r_k : Y → ℝ)
    (lam : ℝ) (δv : P → ℝ) :
    augmentedKrylovTransposeAction J_adj W_d R S_k lam
        (augmentedKrylovAction J_action W_d R S_k lam δv - (-(W_d *ᵥ r_k), 0, 0)) = 0 ↔
      IsMinOn (gnQuadraticObjective J_action W_d R S_k r_k lam) Set.univ δv := by
  set b_k : (Y → ℝ) × (M → ℝ) × (P → ℝ) := (-(W_d *ᵥ r_k), 0, 0)
  set res0 := augmentedKrylovAction J_action W_d R S_k lam δv - b_k
  constructor
  · intro hnorm w _
    change gnQuadraticObjective J_action W_d R S_k r_k lam δv ≤
      gnQuadraticObjective J_action W_d R S_k r_k lam w
    have hshift : augmentedKrylovAction J_action W_d R S_k lam w - b_k =
        res0 + augmentedKrylovAction J_action W_d R S_k lam (w - δv) := by
      have hw : w = δv + (w - δv) := (add_sub_cancel δv w).symm
      calc augmentedKrylovAction J_action W_d R S_k lam w - b_k
          = augmentedKrylovAction J_action W_d R S_k lam (δv + (w - δv)) - b_k := by rw [← hw]
        _ = res0 + augmentedKrylovAction J_action W_d R S_k lam (w - δv) := by
            rw [augmentedKrylovAction_add hJ_add, add_sub_right_comm]
    rw [gnQuadraticObjective_eq_half_augmented_residual_sq,
      gnQuadraticObjective_eq_half_augmented_residual_sq, hshift, augmentedDotProduct_add_sq,
      augmentedKrylov_adjoint_pairing hJ_adj, hnorm, dotProduct_zero, mul_zero, add_zero]
    linarith [augmentedDotProduct_self_nonneg
      (augmentedKrylovAction J_action W_d R S_k lam (w - δv))]
  · intro hmin
    by_contra hne
    set g := augmentedKrylovTransposeAction J_adj W_d R S_k lam res0
    have hg_pos : 0 < dotProduct g g :=
      lt_of_le_of_ne (dotProduct_self_nonneg g) fun h0 ↦ hne (dotProduct_self_eq_zero.mp h0.symm)
    set Kg := augmentedKrylovAction J_action W_d R S_k lam g
    have hKg_nn : 0 ≤ augmentedDotProduct Kg Kg := augmentedDotProduct_self_nonneg Kg
    let t : ℝ := dotProduct g g / (augmentedDotProduct Kg Kg + 1)
    have ht_pos : 0 < t := div_pos hg_pos (by linarith)
    have hle : gnQuadraticObjective J_action W_d R S_k r_k lam δv ≤
        gnQuadraticObjective J_action W_d R S_k r_k lam (δv + (-t) • g) :=
      hmin (Set.mem_univ (δv + (-t) • g))
    have hshift : augmentedKrylovAction J_action W_d R S_k lam (δv + (-t) • g) - b_k =
        res0 + (-t) • Kg := by
      rw [augmentedKrylovAction_add hJ_add, augmentedKrylovAction_smul hJ_smul,
        add_sub_right_comm]
    rw [gnQuadraticObjective_eq_half_augmented_residual_sq,
      gnQuadraticObjective_eq_half_augmented_residual_sq, hshift, augmentedDotProduct_add_sq]
      at hle
    have hpair : augmentedDotProduct ((-t) • Kg) res0 = -t * dotProduct g g := by
      have heq : (-t) • Kg = augmentedKrylovAction J_action W_d R S_k lam ((-t) • g) :=
        (augmentedKrylovAction_smul hJ_smul _ _ _ _ _ _).symm
      rw [heq, augmentedKrylov_adjoint_pairing hJ_adj, smul_dotProduct, smul_eq_mul, neg_mul]
    have hquad : augmentedDotProduct ((-t) • Kg) ((-t) • Kg) =
        t ^ 2 * augmentedDotProduct Kg Kg := by
      simp only [augmentedDotProduct_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      ring
    rw [hpair, hquad] at hle
    have hbound : t * augmentedDotProduct Kg Kg ≤ dotProduct g g := by
      have hmul : t * (augmentedDotProduct Kg Kg + 1) = dotProduct g g :=
        div_mul_cancel₀ _ (by linarith)
      linarith
    have hneg : 2 * (-t * dotProduct g g) + t ^ 2 * augmentedDotProduct Kg Kg < 0 := by
      have h1 : t ^ 2 * augmentedDotProduct Kg Kg = t * (t * augmentedDotProduct Kg Kg) := by ring
      have h2 : t * (t * augmentedDotProduct Kg Kg) ≤ t * dotProduct g g :=
        mul_le_mul_of_nonneg_left hbound ht_pos.le
      nlinarith [mul_pos ht_pos hg_pos]
    change (1 / 2 : ℝ) * augmentedDotProduct res0 res0 ≤ _ at hle
    linarith

private lemma adj_add_of_pairing {P Y : Type*} [Fintype P] [Fintype Y]
    {J_action : (P → ℝ) → (Y → ℝ)} {J_adj : (Y → ℝ) → (P → ℝ)}
    (hJ_adj : ∀ p y, dotProduct (J_action p) y = dotProduct p (J_adj y))
    (y₁ y₂ : Y → ℝ) : J_adj (y₁ + y₂) = J_adj y₁ + J_adj y₂ := by
  classical
  ext i
  have h := hJ_adj (Pi.single i 1) (y₁ + y₂)
  rw [dotProduct_add, hJ_adj, hJ_adj, ← dotProduct_add] at h
  simpa using h.symm

/-- Strict descent direction property: when `lam ≠ 0`, `γ ≠ 0`, and `∀ i, v_k i ≠ 0`, any
nonzero solution `δv_k` of the stabilized Gauss-Newton normal equations has `𝒦_k δv_k ≠ 0` and
satisfies `⟨J_kᵀ (W_dᵀ *ᵥ (W_d *ᵥ r_k)), δv_k⟩ = -‖𝒦_k δv_k‖₂² < 0`. -/
theorem gnNormalEquations_strict_descent {P Y M : Type*}
    [Fintype P] [DecidableEq P] [Fintype Y] [Fintype M]
    {J_action : (P → ℝ) → (Y → ℝ)} {J_adj : (Y → ℝ) → (P → ℝ)}
    (hJ_adj : ∀ p y, dotProduct (J_action p) y = dotProduct p (J_adj y))
    (W_d : Matrix Y Y ℝ) (R : Matrix M P ℝ) (r_k : Y → ℝ)
    {lam γ : ℝ} (hlam : lam ≠ 0) (hγ : γ ≠ 0)
    {v_k : P → ℝ} (hv : ∀ i : P, v_k i ≠ 0)
    {δv_k : P → ℝ} (hδv_ne : δv_k ≠ 0)
    (hnorm : augmentedKrylovTransposeAction J_adj W_d R (relativeDampingMatrix γ v_k) lam
      (augmentedKrylovAction J_action W_d R (relativeDampingMatrix γ v_k) lam δv_k -
        (-(W_d *ᵥ r_k), 0, 0)) = 0) :
    augmentedKrylovAction J_action W_d R (relativeDampingMatrix γ v_k) lam δv_k ≠ 0 ∧
      dotProduct (J_adj (W_dᵀ *ᵥ (W_d *ᵥ r_k))) δv_k =
        -augmentedDotProduct
          (augmentedKrylovAction J_action W_d R (relativeDampingMatrix γ v_k) lam δv_k)
          (augmentedKrylovAction J_action W_d R (relativeDampingMatrix γ v_k) lam δv_k) ∧
      dotProduct (J_adj (W_dᵀ *ᵥ (W_d *ᵥ r_k))) δv_k < 0 := by
  set S_k := relativeDampingMatrix γ v_k
  set Kδ := augmentedKrylovAction J_action W_d R S_k lam δv_k
  have hKδ_ne : Kδ ≠ 0 := by
    intro hzero; apply hδv_ne; ext i
    have hi : (Kδ.2.2) i = 0 := congrFun (congrArg (fun u ↦ u.2.2) hzero) i
    simp only [Kδ, augmentedKrylovAction, S_k, Pi.smul_apply, smul_eq_mul,
      relativeDampingMatrix_mulVec_apply] at hi
    rcases mul_eq_zero.mp hi with h1 | h2
    · exact absurd h1 hlam
    · rcases mul_eq_zero.mp h2 with h2a | h2b
      · exact absurd h2a hγ
      · rcases mul_eq_zero.mp h2b with h2c | hδi
        · exact absurd (inv_eq_zero.mp h2c) (hv i)
        · exact hδi
  have hKδ_pos : 0 < augmentedDotProduct Kδ Kδ := by
    refine lt_of_le_of_ne (augmentedDotProduct_self_nonneg Kδ) fun h0 ↦ hKδ_ne ?_
    have hsum := h0.symm; simp only [augmentedDotProduct_apply] at hsum
    have h1 : Kδ.1 = 0 := dotProduct_self_eq_zero.mp (by
      linarith [dotProduct_self_nonneg Kδ.1, dotProduct_self_nonneg Kδ.2.1,
        dotProduct_self_nonneg Kδ.2.2])
    have h2 : Kδ.2.1 = 0 := dotProduct_self_eq_zero.mp (by
      linarith [dotProduct_self_nonneg Kδ.1, dotProduct_self_nonneg Kδ.2.1,
        dotProduct_self_nonneg Kδ.2.2])
    have h3 : Kδ.2.2 = 0 := dotProduct_self_eq_zero.mp (by
      linarith [dotProduct_self_nonneg Kδ.1, dotProduct_self_nonneg Kδ.2.1,
        dotProduct_self_nonneg Kδ.2.2])
    ext <;> simp [h1, h2, h3]
  have hgrad_eq : J_adj (W_dᵀ *ᵥ (W_d *ᵥ r_k)) =
      -(augmentedKrylovTransposeAction J_adj W_d R S_k lam Kδ) := by
    ext i; have hi := congrFun hnorm i
    simp only [augmentedKrylovTransposeAction, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add,
      sub_zero, Matrix.mulVec_add, adj_add_of_pairing hJ_adj, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply] at hi ⊢
    linarith
  have hdot : dotProduct (J_adj (W_dᵀ *ᵥ (W_d *ᵥ r_k))) δv_k = -augmentedDotProduct Kδ Kδ := by
    rw [hgrad_eq, neg_dotProduct, dotProduct_comm, ← augmentedKrylov_adjoint_pairing hJ_adj]
  exact ⟨hKδ_ne, hdot, by linarith⟩

end GaussNewtonKrylov

/-! ### Section 4.7: Overall algorithm and end-to-end witness -/

section OverallAlgorithm

/-- Nonlinear weighted data misfit `ψ(v) = (1 / 2) * ‖W_d *ᵥ (F v - dObs)‖₂²`. -/
@[expose] noncomputable def weightedDataMisfit {P Y : Type*} [Fintype Y]
    (F : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (dObs : Y → ℝ) (v : P → ℝ) : ℝ :=
  let wr := W_d *ᵥ dataResidual F dObs v
  (1 / 2 : ℝ) * dotProduct wr wr

theorem weightedDataMisfit_nonneg {P Y : Type*} [Fintype Y]
    (F : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (dObs : Y → ℝ) (v : P → ℝ) :
    0 ≤ weightedDataMisfit F W_d dObs v :=
  mul_nonneg (by norm_num) (dotProduct_self_nonneg _)

/-- Armijo sufficient decrease condition along direction `δv` at step length `t > 0` with
sufficient-decrease parameter `c₁` and directional derivative `dirDeriv`. -/
@[expose] def armijoCondition {P Y : Type*} [Fintype Y]
    (F : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (dObs : Y → ℝ)
    (v δv : P → ℝ) (c₁ dirDeriv t : ℝ) : Prop :=
  0 < t ∧
    weightedDataMisfit F W_d dObs (v + t • δv) ≤
      weightedDataMisfit F W_d dObs v + c₁ * t * dirDeriv

@[simp] theorem armijoCondition_iff {P Y : Type*} [Fintype Y]
    (F : (P → ℝ) → (Y → ℝ)) (W_d : Matrix Y Y ℝ) (dObs : Y → ℝ)
    (v δv : P → ℝ) (c₁ dirDeriv t : ℝ) :
    armijoCondition F W_d dObs v δv c₁ dirDeriv t ↔
      0 < t ∧
        weightedDataMisfit F W_d dObs (v + t • δv) ≤
          weightedDataMisfit F W_d dObs v + c₁ * t * dirDeriv := .rfl

theorem weightedDataMisfit_lt_of_armijo {P Y : Type*} [Fintype Y]
    {F : (P → ℝ) → (Y → ℝ)} {W_d : Matrix Y Y ℝ} {dObs : Y → ℝ}
    {v δv : P → ℝ} {c₁ dirDeriv t : ℝ}
    (hc₁ : 0 < c₁) (hdir : dirDeriv < 0)
    (harm : armijoCondition F W_d dObs v δv c₁ dirDeriv t) :
    weightedDataMisfit F W_d dObs (v + t • δv) < weightedDataMisfit F W_d dObs v := by
  have hprod : c₁ * t * dirDeriv < 0 := mul_neg_of_pos_of_neg (mul_pos hc₁ harm.1) hdir
  linarith [harm.2]

/-- Nonlinear velocity model update `v_{k+1} = v_k + t_k • δv_k` (Equation 30). -/
@[expose] def modelUpdate {P : Type*} (v δv : P → ℝ) (t : ℝ) : P → ℝ := v + t • δv

@[simp] theorem modelUpdate_apply {P : Type*} (v δv : P → ℝ) (t : ℝ) (i : P) :
    modelUpdate v δv t i = v i + t * δv i := rfl

@[simp] theorem modelUpdate_zero {P : Type*} (v δv : P → ℝ) :
    modelUpdate v δv 0 = v := by simp [modelUpdate]

/-- Frozen state-dependent source setups `𝒮_{α,k}` and frozen maps `(M, C, P, D)_{α,k}`
assembled once per outer iteration `k` in Phase I of Algorithm 1. -/
structure FrozenSourceLinearization {ι_s : Type*} (P : Type*) (V Y : ι_s → Type*)
    [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] where
  /-- Frozen per-source SCC/BTF transport setup `𝒮_{α,k}` (Equation 21b). -/
  setup : ∀ α, SourceTransportSetup (V α)
  /-- Frozen model-to-slowness map `M_{α,k}`. -/
  M_map : ∀ α, Matrix (V α) P ℝ
  /-- Frozen slowness-to-RHS calibration map `C_{α,k}`. -/
  C_map : ∀ α, Matrix (V α) (V α) ℝ
  /-- Frozen receiver interpolation map `P_{α,k}`. -/
  P_map : ∀ α, Matrix (Y α) (V α) ℝ
  /-- Frozen source-local direct data map `D_{α,k}`. -/
  D_map : ∀ α, Matrix (Y α) (V α) ℝ

/-- Multi-source forward Jacobian action `J_k p` built from `L` (Phase III of Algorithm 1). -/
noncomputable def FrozenSourceLinearization.jacobianAction {ι_s P : Type*} {V Y : ι_s → Type*}
    [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P]
    (L : FrozenSourceLinearization P V Y) (p : P → ℝ) : (Σ α, Y α) → ℝ :=
  packMultiSource (multiSourceJacobianAction L.setup L.M_map L.C_map L.P_map L.D_map p)

/-- Multi-source transpose-Jacobian action `J_kᵀ y` built from `L` (Phase III of Algorithm 1). -/
noncomputable def FrozenSourceLinearization.jacobianTransposeAction
    {ι_s P : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [∀ α, Fintype (Y α)]
    (L : FrozenSourceLinearization P V Y) (y : (Σ α, Y α) → ℝ) : P → ℝ :=
  multiSourceJacobianTransposeAction L.setup L.M_map L.C_map L.P_map L.D_map (unpackMultiSource y)

/-- Augmented Krylov forward operator `𝒦_k` built from `L` (Phase III, line 19). -/
noncomputable def FrozenSourceLinearization.krylovAction
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)]
    (L : FrozenSourceLinearization P V Y) (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ)
    (R : Matrix M P ℝ) (lam γ : ℝ) (v_k p : P → ℝ) :
    ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ) :=
  augmentedKrylovAction L.jacobianAction W_d R (relativeDampingMatrix γ v_k) lam p

/-- Augmented Krylov transpose operator `𝒦_kᵀ` built from `L` (Phase III, line 19). -/
noncomputable def FrozenSourceLinearization.krylovTransposeAction
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)] [Fintype M]
    (L : FrozenSourceLinearization P V Y) (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ)
    (R : Matrix M P ℝ) (lam γ : ℝ) (v_k : P → ℝ)
    (u : ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) : P → ℝ :=
  augmentedKrylovTransposeAction L.jacobianTransposeAction W_d R (relativeDampingMatrix γ v_k) lam u

/-- Exact discrete adjoint pairing `⟨𝒦_k p, u⟩ = ⟨p, 𝒦_kᵀ u⟩` for `L`. -/
theorem FrozenSourceLinearization.krylov_adjoint_pairing
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)] [Fintype M]
    (L : FrozenSourceLinearization P V Y) (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ)
    (R : Matrix M P ℝ) (lam γ : ℝ) (v_k p : P → ℝ)
    (u : ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) :
    augmentedDotProduct (L.krylovAction W_d R lam γ v_k p) u =
      dotProduct p (L.krylovTransposeAction W_d R lam γ v_k u) :=
  augmentedKrylov_adjoint_pairing
    (multiSourceJacobian_sigma_adjoint_pairing L.setup L.M_map L.C_map L.P_map L.D_map)
    W_d R (relativeDampingMatrix γ v_k) lam p u

/-- One outer iteration (Phases I–IV, lines 4–23) of Algorithm 1. -/
noncomputable def gaussNewtonOuterIteration
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)] [Fintype M]
    (F : (P → ℝ) → ((Σ α, Y α) → ℝ)) (dObs : (Σ α, Y α) → ℝ)
    (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ) (R : Matrix M P ℝ) (lam γ : ℝ)
    (phaseISetup : (P → ℝ) → FrozenSourceLinearization P V Y)
    (outerStop : (P → ℝ) → ((Σ α, Y α) → ℝ) → Bool)
    (krylovSolve :
      ((P → ℝ) → ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ) → (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) → (P → ℝ))
    (armijoStep : (P → ℝ) → (P → ℝ) → ℝ) (v_k : P → ℝ) : P → ℝ :=
  let L_k := phaseISetup v_k
  let r_k := dataResidual F dObs v_k
  if outerStop v_k r_k then v_k
  else
    let δv_k := krylovSolve (L_k.krylovAction W_d R lam γ v_k)
      (L_k.krylovTransposeAction W_d R lam γ v_k) (-(W_d *ᵥ r_k), 0, 0)
    modelUpdate v_k δv_k (armijoStep v_k δv_k)

/-- End-to-end Algorithm 1 executing `k_max + 1` outer iterations
`k = 0, 1, …, k_max` starting from `v₀`. -/
noncomputable def runGaussNewtonTomography
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)] [Fintype M]
    (F : (P → ℝ) → ((Σ α, Y α) → ℝ)) (dObs : (Σ α, Y α) → ℝ)
    (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ) (R : Matrix M P ℝ) (lam γ : ℝ)
    (phaseISetup : (P → ℝ) → FrozenSourceLinearization P V Y)
    (outerStop : (P → ℝ) → ((Σ α, Y α) → ℝ) → Bool)
    (krylovSolve :
      ((P → ℝ) → ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ) → (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) → (P → ℝ))
    (armijoStep : (P → ℝ) → (P → ℝ) → ℝ) (k_max : ℕ) (v₀ : P → ℝ) : P → ℝ :=
  (gaussNewtonOuterIteration F dObs W_d R lam γ phaseISetup outerStop krylovSolve armijoStep)^[
    k_max + 1] v₀

/-- Global monotonicity and strict descent of the nonlinear weighted data misfit across
Algorithm 1. -/
theorem runGaussNewtonTomography_misfit_antitone
    {ι_s P M : Type*} {V Y : ι_s → Type*}
    [Fintype ι_s] [∀ α, Fintype (V α)] [∀ α, DecidableEq (V α)] [Fintype P] [DecidableEq P]
    [∀ α, Fintype (Y α)] [Fintype M]
    (F : (P → ℝ) → ((Σ α, Y α) → ℝ)) (dObs : (Σ α, Y α) → ℝ)
    (W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ) (R : Matrix M P ℝ) (lam γ : ℝ)
    (phaseISetup : (P → ℝ) → FrozenSourceLinearization P V Y)
    (outerStop : (P → ℝ) → ((Σ α, Y α) → ℝ) → Bool)
    (krylovSolve :
      ((P → ℝ) → ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ) → (P → ℝ)) →
      (((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) → (P → ℝ))
    (armijoStep : (P → ℝ) → (P → ℝ) → ℝ)
    (harm_all : ∀ v δv,
      weightedDataMisfit F W_d dObs (modelUpdate v δv (armijoStep v δv)) ≤
        weightedDataMisfit F W_d dObs v)
    (k_max : ℕ) (v₀ : P → ℝ) :
    weightedDataMisfit F W_d dObs
        (runGaussNewtonTomography F dObs W_d R lam γ phaseISetup outerStop krylovSolve
          armijoStep k_max v₀) ≤
      weightedDataMisfit F W_d dObs v₀ ∧
      (∀ {c₁ : ℝ}, 0 < c₁ → lam ≠ 0 → γ ≠ 0 → (∀ i : P, v₀ i ≠ 0) →
        outerStop v₀ (dataResidual F dObs v₀) = false →
        let L₀ := phaseISetup v₀
        let r₀ := dataResidual F dObs v₀
        let δv₀ := krylovSolve (L₀.krylovAction W_d R lam γ v₀)
          (L₀.krylovTransposeAction W_d R lam γ v₀) (-(W_d *ᵥ r₀), 0, 0)
        δv₀ ≠ 0 →
        L₀.krylovTransposeAction W_d R lam γ v₀
          (L₀.krylovAction W_d R lam γ v₀ δv₀ - (-(W_d *ᵥ r₀), 0, 0)) = 0 →
        armijoCondition F W_d dObs v₀ δv₀ c₁
          (dotProduct (L₀.jacobianTransposeAction (W_dᵀ *ᵥ (W_d *ᵥ r₀))) δv₀)
          (armijoStep v₀ δv₀) →
        weightedDataMisfit F W_d dObs
          (runGaussNewtonTomography F dObs W_d R lam γ phaseISetup outerStop krylovSolve
            armijoStep k_max v₀) <
          weightedDataMisfit F W_d dObs v₀) := by
  let step := gaussNewtonOuterIteration F dObs W_d R lam γ phaseISetup outerStop krylovSolve
    armijoStep
  have hstep_le : ∀ v : P → ℝ,
      weightedDataMisfit F W_d dObs (step v) ≤ weightedDataMisfit F W_d dObs v := by
    intro v; dsimp only [step, gaussNewtonOuterIteration]; split_ifs
    · exact le_rfl
    · exact harm_all v _
  have hiter_le : ∀ n : ℕ, ∀ v : P → ℝ,
      weightedDataMisfit F W_d dObs (step^[n] v) ≤ weightedDataMisfit F W_d dObs v := by
    intro n; induction n with
    | zero => intro v; exact le_rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply]; exact (ih (step v)).trans (hstep_le v)
  refine ⟨hiter_le (k_max + 1) v₀, ?_⟩
  intro c₁ hc₁ hlam hγ hv₀ hnot_stop L₀ r₀ δv₀ hδv₀ hnorm harm₀
  have hstep₀ : step v₀ = modelUpdate v₀ δv₀ (armijoStep v₀ δv₀) := by
    simp only [step, gaussNewtonOuterIteration, hnot_stop, Bool.false_eq_true, ↓reduceIte,
      L₀, r₀, δv₀]
  have hdir : dotProduct (L₀.jacobianTransposeAction (W_dᵀ *ᵥ (W_d *ᵥ r₀))) δv₀ < 0 :=
    (gnNormalEquations_strict_descent
      (multiSourceJacobian_sigma_adjoint_pairing L₀.setup L₀.M_map L₀.C_map L₀.P_map L₀.D_map)
      W_d R r₀ hlam hγ hv₀ hδv₀ hnorm).2.2
  have hlt₀ : weightedDataMisfit F W_d dObs (step v₀) < weightedDataMisfit F W_d dObs v₀ := by
    rw [hstep₀, modelUpdate]; exact weightedDataMisfit_lt_of_armijo hc₁ hdir harm₀
  have htail : weightedDataMisfit F W_d dObs (step^[k_max + 1] v₀) ≤
      weightedDataMisfit F W_d dObs (step v₀) := by
    rw [Function.iterate_succ_apply]; exact hiter_le k_max (step v₀)
  exact htail.trans_lt hlt₀

/-- Concrete 3-node transport setup with source node `0` and an irreducible 2-node cyclic SCC
`{1, 2}` parameterized by cross-coupling weight `w12 ∈ (0, 1)`. -/
@[expose] noncomputable def cyclicTwoNodeSetup (w12 : ℝ) (hw12 : 0 < w12 ∧ w12 < 1)
    (tShift : ℝ) : SourceTransportSetup (Fin 3) := by
  let c : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = 1 ∧ j = 0 then 1 - w12 else if i = 1 ∧ j = 2 then w12
    else if i = 2 ∧ j = 1 then 1 else 0
  let W := normalizeUpwindWeights c (· = (0 : Fin 3))
  let A := upwindTransportMatrix W
  let G := dependencyDigraph A
  have hW_vals : W 0 0 = 0 ∧ W 0 1 = 0 ∧ W 0 2 = 0 ∧
      W 1 0 = 1 - w12 ∧ W 1 1 = 0 ∧ W 1 2 = w12 ∧
      W 2 0 = 0 ∧ W 2 1 = 1 ∧ W 2 2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [W, normalizeUpwindWeights_def]
    · simp [W, normalizeUpwindWeights_def]
    · simp [W, normalizeUpwindWeights_def]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
    · simp [W, normalizeUpwindWeights_def, Fin.sum_univ_three, c]
  have hW_nn : ∀ i j, 0 ≤ W i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hW_vals] <;> linarith [hw12.1, hw12.2]
  have hW_diag : ∀ i, W i i = 0 := fun i ↦ by fin_cases i <;> simp [hW_vals]
  have hrow_le : ∀ i, ∑ j, W i j ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three, hW_vals]
  have hG_adj : ∀ j i : Fin 3,
      G.Adj j i ↔ (j = 0 ∧ i = 1) ∨ (j = 2 ∧ i = 1) ∨ (j = 1 ∧ i = 2) := by
    intro j i; change (dependencyDigraph (upwindTransportMatrix W)).Adj j i ↔ _
    rw [dependencyDigraph_one_sub hW_nn]
    fin_cases j <;> fin_cases i <;> simp [hW_vals] <;> linarith [hw12.1, hw12.2]
  have h12 : G.toSCC 1 = G.toSCC 2 :=
    Digraph.toSCC_eq_iff.mpr
      ⟨.single ((hG_adj 1 2).mpr (.inr (.inr ⟨rfl, rfl⟩))),
       .single ((hG_adj 2 1).mpr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  have h01 : G.toSCC 0 ≠ G.toSCC 1 := by
    intro heq
    have hno : ∀ v : Fin 3, Relation.ReflTransGen G.Adj 1 v → v ≠ 0 := by
      intro v hv; induction hv with
      | refl => decide
      | @tail x y _ hxy ih =>
        rcases (hG_adj x y).mp hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hno 0 (Digraph.toSCC_eq_iff.mp heq).2 rfl
  have hfin0 : (G.toSCC 0).finset = {0} := by
    ext v; rw [Digraph.SCC.mem_finset, Finset.mem_singleton]
    fin_cases v <;> simp [h01.symm, ← h12]
  have hfin1 : (G.toSCC 1).finset = {1, 2} := by
    ext v; rw [Digraph.SCC.mem_finset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> simp [h01, ← h12]
  have hrow_lt : ∀ C : G.SCC, 2 ≤ C.finset.card →
      ∃ i : C.finset, ∑ j : C.finset, sccSubmatrix W C i j < 1 := by
    intro C hcard
    have hC1 : C = G.toSCC 1 := by
      obtain ⟨v, hv⟩ := C.finset_nonempty
      have hvC : G.toSCC v = C := Digraph.SCC.mem_finset.mp hv
      fin_cases v <;> dsimp at hvC
      · rw [← hvC, hfin0] at hcard; simp at hcard
      · exact hvC.symm
      · rw [← hvC, h12]
    subst hC1
    refine exists_sccSubmatrix_rowSum_lt_one_of_incoming hW_nn hrow_le (G.toSCC 1)
      ⟨1, by rw [hfin1]; simp, 0, by rw [hfin1]; simp, by linarith [hW_vals.2.2.2.1, hw12.2]⟩
  exact buildSourceTransportSetup (fun i : Fin 3 ↦ (i.1 : ℝ) + tShift) A
    (isUnit_sccSubmatrix_of_upwind hW_nn hW_diag hrow_le hrow_lt)

private lemma cyclicTwoNodeSetup_A_eq (w12 : ℝ) (hw12 : 0 < w12 ∧ w12 < 1) (tShift : ℝ) :
    (cyclicTwoNodeSetup w12 hw12 tShift).A =
      upwindTransportMatrix (normalizeUpwindWeights
        (fun i j : Fin 3 ↦
          if i = 1 ∧ j = 0 then 1 - w12 else if i = 1 ∧ j = 2 then w12
          else if i = 2 ∧ j = 1 then 1 else 0) (· = (0 : Fin 3))) := rfl

/-- Reusable cyclic-SCC transport setup for the 2-source deformed-grid benchmark. -/
@[expose] noncomputable def twoSourceCyclicTransportSetup (α : Fin 2) :
    SourceTransportSetup (Fin 3) :=
  if α = 0 then cyclicTwoNodeSetup (1 / 2) (by norm_num) 0
  else cyclicTwoNodeSetup (1 / 3) (by norm_num) 1

/-- End-to-end witness for Algorithm 1 on a 2-source deformed-grid
inversion problem with cyclic 2-node SCCs `{1, 2}`: Phase I builds reusable
`SourceTransportSetup`s, Phase III preserves exact discrete adjoint consistency, and Phase IV
accepts a positive Armijo step `t₀ > 0` that strictly decreases the nonlinear weighted misfit. -/
theorem exists_endToEnd_gaussNewton_tomography_witness :
    let ι_s := Fin 2
    let V : ι_s → Type := fun _ ↦ Fin 3
    let Y : ι_s → Type := fun _ ↦ Fin 1
    let P := Fin 2
    let M := Fin 2
    let F : (P → ℝ) → ((Σ α, Y α) → ℝ) := fun v idx ↦
      if idx.1 = 0 then (v 0)⁻¹ else (v 1)⁻¹
    let dObs : (Σ α, Y α) → ℝ := fun _ ↦ 1
    let W_d : Matrix (Σ α, Y α) (Σ α, Y α) ℝ := 1
    let R : Matrix M P ℝ := 1
    let lam : ℝ := 1
    let γ : ℝ := 1
    let phaseISetup : (P → ℝ) → FrozenSourceLinearization P V Y := fun v ↦
      { setup := twoSourceCyclicTransportSetup
        M_map := fun α ↦ Matrix.of fun i j ↦ if i = 1 ∧ j = α then -(v α)⁻¹ ^ 2 else 0
        C_map := fun _ ↦ 1
        P_map := fun _ ↦ Matrix.of fun _ j ↦ if j = 1 then 1 else 0
        D_map := fun _ ↦ 0 }
    let outerStop : (P → ℝ) → ((Σ α, Y α) → ℝ) → Bool := fun _ r ↦
      decide (dotProduct r r ≤ (1 / 100 : ℝ))
    let krylovSolve := fun (_ : (P → ℝ) → ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ))
        (_ : ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ) → (P → ℝ))
        (_ : ((Σ α, Y α) → ℝ) × (M → ℝ) × (P → ℝ)) ↦ (fun _ : P ↦ (-2 / 9 : ℝ))
    let armijoStep : (P → ℝ) → (P → ℝ) → ℝ := fun v δv ↦
      if v = (fun _ ↦ 2) ∧ δv = (fun _ ↦ -2 / 9) then 1 else 0
    let v₀ : P → ℝ := fun _ ↦ 2
    let v_out := runGaussNewtonTomography F dObs W_d R lam γ phaseISetup outerStop
      krylovSolve armijoStep 0 v₀
    (∀ α : ι_s, ¬ ((phaseISetup v₀).setup α).G.IsAcyclic) ∧
      (∀ p u, augmentedDotProduct ((phaseISetup v₀).krylovAction W_d R lam γ v₀ p) u =
        dotProduct p ((phaseISetup v₀).krylovTransposeAction W_d R lam γ v₀ u)) ∧
      weightedDataMisfit F W_d dObs v_out < weightedDataMisfit F W_d dObs v₀ := by
  intro ι_s V Y P M F dObs W_d R lam γ phaseISetup outerStop krylovSolve armijoStep v₀ v_out
  dsimp only [ι_s, V, Y, P, M] at *
  have hacyc : ∀ α : Fin 2, ¬ ((phaseISetup v₀).setup α).G.IsAcyclic := by
    intro α hacyc
    let S := (phaseISetup v₀).setup α
    have h12 : S.G.Adj 1 2 := by
      refine ⟨by decide, ?_⟩
      fin_cases α <;>
        simp [S, phaseISetup, twoSourceCyclicTransportSetup, cyclicTwoNodeSetup_A_eq,
          normalizeUpwindWeights_def, Fin.sum_univ_three, (by decide : (2 : Fin 3) ≠ 1)]
    have h21 : S.G.Adj 2 1 := by
      refine ⟨by decide, ?_⟩
      fin_cases α <;>
        simp [S, phaseISetup, twoSourceCyclicTransportSetup, cyclicTwoNodeSetup_A_eq,
          normalizeUpwindWeights_def, Fin.sum_univ_three, (by decide : (1 : Fin 3) ≠ 2)]
    exact hacyc 1 ((Relation.TransGen.single h12).tail h21)
  have hpair : ∀ p u,
      augmentedDotProduct ((phaseISetup v₀).krylovAction W_d R lam γ v₀ p) u =
        dotProduct p ((phaseISetup v₀).krylovTransposeAction W_d R lam γ v₀ u) :=
    fun p u ↦ (phaseISetup v₀).krylov_adjoint_pairing W_d R lam γ v₀ p u
  have hstop : outerStop v₀ (dataResidual F dObs v₀) = false := by
    have hdot : dotProduct (dataResidual F dObs v₀) (dataResidual F dObs v₀) = 1 / 2 := by
      simp only [dotProduct, Fintype.sum_sigma, ι_s, dataResidual_apply, F, dObs, v₀]; norm_num
    simp only [outerStop, hdot, decide_eq_false_iff_not, not_le]; norm_num
  have hv_out : v_out = fun _ : Fin 2 ↦ 16 / 9 := by
    have hstep : gaussNewtonOuterIteration F dObs W_d R lam γ phaseISetup outerStop krylovSolve
        armijoStep v₀ = fun _ : Fin 2 ↦ 16 / 9 := by
      rw [gaussNewtonOuterIteration, ite_eq_right_iff.mpr (by simp [hstop])]
      dsimp only [krylovSolve, armijoStep]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h)]
      ext i; simp [modelUpdate, v₀]; norm_num
    simpa [v_out, runGaussNewtonTomography] using hstep
  have hmisfit_v₀ : weightedDataMisfit F W_d dObs v₀ = 1 / 4 := by
    simp only [weightedDataMisfit, W_d, Matrix.one_mulVec, dotProduct, Fintype.sum_sigma,
      ι_s, dataResidual_apply, F, dObs, v₀]; norm_num
  have hmisfit_vout : weightedDataMisfit F W_d dObs v_out = 49 / 256 := by
    rw [hv_out]
    simp only [weightedDataMisfit, W_d, Matrix.one_mulVec, dotProduct, Fintype.sum_sigma,
      ι_s, dataResidual_apply, F, dObs]; norm_num
  exact ⟨hacyc, hpair, by linarith⟩

end OverallAlgorithm

end Papers.arxiv_2609_14982
