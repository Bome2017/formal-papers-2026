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

public import Papers.arxiv_2602_20646.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Operator Smoothness, Block Jacobian/Hessian Decompositions, and Taylor Remainders

This module formalizes Assumption 3 (`HasOperatorSmoothness`) of `arXiv:2602.20646v1` together with
the orthogonal block decompositions of `fullJacobian` and `fullHessian`, joint adjoint Lipschitz
bounds, mode-3 Hessian contraction bounds, second-order Taylor remainder bounds, and uniform exact
backward-pass and weight-gradient norm bounds under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2602_20646.fwdIdx`, `Papers.arxiv_2602_20646.bwdIdx`: canonical embeddings of
  `k : Fin (N - 1)` into `Fin N` indexing `δ_1, …, δ_{N-1}` and `ε_2, …, ε_N`.
* `Papers.arxiv_2602_20646.HasOperatorSmoothness`: Assumption 3 (`main.tex:460–470`).
* `Papers.arxiv_2602_20646.norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq`,
  `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_adjoint_partialFDeriv_blocks_sq_le`:
  orthogonal Frobenius split of `fullJacobian` and joint adjoint block Lipschitz bound.
* `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_op_taylor_remainder_le`,
  `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_jacobian₁_taylor_remainder_le`,
  `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_jacobian₂_taylor_remainder_le`:
  quadratic Taylor remainder bounds for operators and local Jacobians.
* `Papers.arxiv_2602_20646.constCv`,
  `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_backwardPass_le`,
  `Papers.arxiv_2602_20646.HasOperatorSmoothness.norm_weightGrad_le`: uniform bounds on exact
  backward adjoints (`C_v = max(1, C_{∇f}^N)`) and exact sample weight gradients.
-/

public section

namespace Papers.arxiv_2602_20646

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

/-! ### Perturbation index embeddings -/

/-- Embedding `k ↦ ⟨k, _⟩` mapping `k : Fin (N - 1)` to forward perturbation layers
`1, …, N - 1`. -/
def fwdIdx {N : ℕ} (k : Fin (N - 1)) : Fin N := ⟨k.1, by omega⟩

/-- Underlying natural index of `fwdIdx k`. -/
@[simp] theorem val_fwdIdx {N : ℕ} (k : Fin (N - 1)) : (fwdIdx k : ℕ) = k.1 := by rfl

/-- Embedding `k ↦ ⟨k + 1, _⟩` mapping `k : Fin (N - 1)` to backward perturbation layers
`2, …, N` (corresponding to `ε_{i+1}` for `i = 1, …, N - 1`). -/
def bwdIdx {N : ℕ} (k : Fin (N - 1)) : Fin N := ⟨k.1 + 1, by omega⟩

/-- Underlying natural index of `bwdIdx k`. -/
@[simp] theorem val_bwdIdx {N : ℕ} (k : Fin (N - 1)) : (bwdIdx k : ℕ) = k.1 + 1 := by rfl

/-- `fwdIdx` and `bwdIdx` connect via `(fwdIdx k).succ = (bwdIdx k).castSucc`. -/
@[simp] theorem fwdIdx_succ_eq_bwdIdx_castSucc {N : ℕ} (k : Fin (N - 1)) :
    (fwdIdx k).succ = (bwdIdx k).castSucc := by
  ext; simp

/-! ### Assumption 3: Operator smoothness -/

/-- Assumption 3 (`main.tex:460–470`): twice continuously differentiable component operators with
bounded partial Jacobians (`C_{∇f}`) and mixed Hessian operator norm (`C_{∇²f}`), input-Lipschitz
component maps (`L_f`), and Frobenius-Lipschitz full Jacobians (`L_{∇f}`) and Hessians
(`L_{∇²f}`). -/
structure HasOperatorSmoothness {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (C_df C_d2f L_f L_df L_d2f : ℝ) : Prop where
  /-- Positivity of the Jacobian operator-norm bound `C_{∇f} > 0`. -/
  c_df_pos : 0 < C_df
  /-- Positivity of the mixed-Hessian operator-norm bound `C_{∇²f} > 0`. -/
  c_d2f_pos : 0 < C_d2f
  /-- Positivity of the operator Lipschitz constant `L_f > 0`. -/
  l_f_pos : 0 < L_f
  /-- Positivity of the Jacobian Frobenius-Lipschitz constant `L_{∇f} > 0`. -/
  l_df_pos : 0 < L_df
  /-- Positivity of the Hessian Frobenius-Lipschitz constant `L_{∇²f} > 0`. -/
  l_d2f_pos : 0 < L_d2f
  /-- Each uncurried component operator `f_i` is `C²`. -/
  contDiff : ∀ i : Fin N, ContDiff ℝ 2 (uncurryOp net i)
  /-- Operator-norm bound `‖∇₁ f_i(y, w)‖_op ≤ C_{∇f}`. -/
  opNorm_partialFDeriv₁_le : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin (d_y i.castSucc)))
    (w : EuclideanSpace ℝ (Fin (d_w i))), ‖partialFDeriv₁ net i y w‖ ≤ C_df
  /-- Operator-norm bound `‖∇₂ f_i(y, w)‖_op ≤ C_{∇f}`. -/
  opNorm_partialFDeriv₂_le : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin (d_y i.castSucc)))
    (w : EuclideanSpace ℝ (Fin (d_w i))), ‖partialFDeriv₂ net i y w‖ ≤ C_df
  /-- Induced operator-norm bound `‖∇²_{21} f_i(y, w)‖_op ≤ C_{∇²f}`. -/
  opNorm_mixedHessian₂₁_le : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin (d_y i.castSucc)))
    (w : EuclideanSpace ℝ (Fin (d_w i))), tensorOpNorm (mixedHessian₂₁ net i y w) ≤ C_d2f
  /-- Euclidean Lipschitz continuity of `y ↦ f_i(y, w)` with constant `L_f`. -/
  lip_op : ∀ (i : Fin N) (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc)))
    (w : EuclideanSpace ℝ (Fin (d_w i))), ‖net.op i y₁ w - net.op i y₂ w‖ ≤ L_f * ‖y₁ - y₂‖
  /-- Frobenius Lipschitz continuity of `∇ f_i` on `JointInput` with constant `L_{∇f}`. -/
  lip_fullJacobian : ∀ (i : Fin N) (z₁ z₂ : JointInput (d_y i.castSucc) (d_w i)),
    ‖fullJacobian net i z₁ - fullJacobian net i z₂‖ ≤ L_df * ‖z₁ - z₂‖
  /-- Frobenius Lipschitz continuity of `∇² f_i` on `JointInput` with constant `L_{∇²f}`. -/
  lip_fullHessian : ∀ (i : Fin N) (z₁ z₂ : JointInput (d_y i.castSucc) (d_w i)),
    tensorFrobeniusNorm (fullHessian net i z₁ - fullHessian net i z₂) ≤ L_d2f * ‖z₁ - z₂‖

/-- Every component operator is `C¹` under `HasOperatorSmoothness`. -/
theorem HasOperatorSmoothness.contDiff_one {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N) :
    ContDiff ℝ 1 (uncurryOp net i) :=
  (hs.contDiff i).of_le one_le_two

/-- Every component operator is differentiable under `HasOperatorSmoothness`. -/
theorem HasOperatorSmoothness.differentiable {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N) :
    Differentiable ℝ (uncurryOp net i) :=
  (hs.contDiff_one i).differentiable one_ne_zero

/-- Operator norm of `matrixToCLM (jacobian₁ net i y w)` equals `‖partialFDeriv₁ net i y w‖`. -/
@[simp] theorem opNorm_matrixToCLM_jacobian₁ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖matrixToCLM (jacobian₁ net i y w)‖ = ‖partialFDeriv₁ net i y w‖ := by
  rw [jacobian₁_def, matrixToCLM_clmToMatrix]

/-- Operator norm of `matrixToCLM (jacobian₂ net i y w)` equals `‖partialFDeriv₂ net i y w‖`. -/
@[simp] theorem opNorm_matrixToCLM_jacobian₂ {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖matrixToCLM (jacobian₂ net i y w)‖ = ‖partialFDeriv₂ net i y w‖ := by
  rw [jacobian₂_def, matrixToCLM_clmToMatrix]

/-! ### Block decompositions of `fullJacobian` and joint adjoint bounds -/

/-- Left-block basis vector formula for `jointBasisVec`. -/
theorem jointBasisVec_inl {m n : ℕ} (α : Fin m) :
    jointBasisVec (finSumFinEquiv (Sum.inl α) : Fin (m + n)) =
      mkJoint (EuclideanSpace.single α 1) 0 := by
  simp [jointBasisVec_def]

/-- Right-block basis vector formula for `jointBasisVec`. -/
theorem jointBasisVec_inr {m n : ℕ} (β : Fin n) :
    jointBasisVec (finSumFinEquiv (Sum.inr β) : Fin (m + n)) =
      mkJoint 0 (EuclideanSpace.single β 1) := by
  simp [jointBasisVec_def]

/-- Left block of `fullJacobian net i (mkJoint y w)` equals `jacobian₁ net i y w`. -/
theorem fullJacobian_inl {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hdiff : Differentiable ℝ (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (α : Fin (d_y i.castSucc)) :
    fullJacobian net i (mkJoint y w) j (finSumFinEquiv (Sum.inl α)) = jacobian₁ net i y w j α := by
  rw [fullJacobian_apply, jointBasisVec_inl, jacobian₁_def, clmToMatrix_apply,
    partialFDeriv₁_eq_comp net i hdiff, ContinuousLinearMap.comp_apply, jointInlCLM_apply]

/-- Right block of `fullJacobian net i (mkJoint y w)` equals `jacobian₂ net i y w`. -/
theorem fullJacobian_inr {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hdiff : Differentiable ℝ (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (β : Fin (d_w i)) :
    fullJacobian net i (mkJoint y w) j (finSumFinEquiv (Sum.inr β)) = jacobian₂ net i y w j β := by
  rw [fullJacobian_apply, jointBasisVec_inr, jacobian₂_def, clmToMatrix_apply,
    partialFDeriv₂_eq_comp net i hdiff, ContinuousLinearMap.comp_apply, jointInrCLM_apply]

/-- Orthogonal Frobenius norm decomposition of `fullJacobian` into `jacobian₁` and `jacobian₂`. -/
theorem norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq {N : ℕ} {d_y : Fin (N + 1) → ℕ}
    {d_w : Fin N → ℕ} (net : OperatorChain N d_y d_w) (i : Fin N)
    (hdiff : Differentiable ℝ (uncurryOp net i))
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w₁ w₂ : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₁ net i y₁ w₁ - jacobian₁ net i y₂ w₂‖ ^ 2 +
      ‖jacobian₂ net i y₁ w₁ - jacobian₂ net i y₂ w₂‖ ^ 2 =
      ‖fullJacobian net i (mkJoint y₁ w₁) - fullJacobian net i (mkJoint y₂ w₂)‖ ^ 2 := by
  rw [frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.sub_apply]
    rw [fullJacobian_inl net i hdiff, fullJacobian_inl net i hdiff]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Matrix.sub_apply]
    rw [fullJacobian_inr net i hdiff, fullJacobian_inr net i hdiff]

/-- Joint Frobenius Lipschitz bound for `(jacobian₁, jacobian₂)` in `y` at fixed `w`. -/
theorem HasOperatorSmoothness.norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ ^ 2 +
      ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ ^ 2 ≤ L_df ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
  rw [norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq net i (hs.differentiable i)]
  have hlip := hs.lip_fullJacobian i (mkJoint y₁ w) (mkJoint y₂ w)
  have hsq : ‖fullJacobian net i (mkJoint y₁ w) - fullJacobian net i (mkJoint y₂ w)‖ ^ 2 ≤
      (L_df * ‖mkJoint y₁ w - mkJoint y₂ w‖) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.l_df_pos.le (norm_nonneg _)) |>.mpr hlip
  simpa [mul_pow, norm_mkJoint_sub_mkJoint_sq] using hsq

/-- Frobenius Lipschitz continuity of `y ↦ jacobian₁ net i y w`. -/
theorem HasOperatorSmoothness.norm_jacobian₁_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ ≤ L_df * ‖y₁ - y₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.l_df_pos.le (norm_nonneg _)), mul_pow]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (hs.norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq_le i y₁ y₂ w)

/-- Operator-norm Lipschitz continuity of `y ↦ partialFDeriv₁ net i y w`. -/
theorem HasOperatorSmoothness.opNorm_partialFDeriv₁_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w‖ ≤ L_df * ‖y₁ - y₂‖ := by
  calc ‖partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w‖
    _ ≤ ‖clmToMatrix (partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w)‖ :=
        opNorm_le_frobeniusNorm _
    _ = ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ := by
        rw [clmToMatrix_sub, jacobian₁_def, jacobian₁_def]
    _ ≤ L_df * ‖y₁ - y₂‖ := hs.norm_jacobian₁_sub_le i y₁ y₂ w

/-- Frobenius Lipschitz continuity of `y ↦ jacobian₂ net i y w`. -/
theorem HasOperatorSmoothness.norm_jacobian₂_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ ≤ L_df * ‖y₁ - y₂‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs.l_df_pos.le (norm_nonneg _)), mul_pow]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (hs.norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq_le i y₁ y₂ w)

/-- Operator-norm Lipschitz continuity of `y ↦ partialFDeriv₂ net i y w`. -/
theorem HasOperatorSmoothness.opNorm_partialFDeriv₂_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w‖ ≤ L_df * ‖y₁ - y₂‖ := by
  calc ‖partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w‖
    _ ≤ ‖clmToMatrix (partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w)‖ :=
        opNorm_le_frobeniusNorm _
    _ = ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ := by
        rw [clmToMatrix_sub, jacobian₂_def, jacobian₂_def]
    _ ≤ L_df * ‖y₁ - y₂‖ := hs.norm_jacobian₂_sub_le i y₁ y₂ w

/-- Joint squared norm bound for the two adjoint Jacobian difference blocks applied to `v`:
`‖(∂₁f(y₁) - ∂₁f(y₂))^* v‖² + ‖(∂₂f(y₁) - ∂₂f(y₂))^* v‖² ≤ L_{∇f}² ‖v‖² ‖y₁ - y₂‖²`. -/
theorem HasOperatorSmoothness.norm_adjoint_partialFDeriv_blocks_sq_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (v : EuclideanSpace ℝ (Fin (d_y i.succ))) :
    ‖(ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₁ w) -
        ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₂ w)) v‖ ^ 2 +
      ‖(ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₁ w) -
        ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₂ w)) v‖ ^ 2 ≤
      L_df ^ 2 * ‖v‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
  have hb₁ : ‖(ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₁ w) -
      ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₂ w)) v‖ ^ 2 ≤
      ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← map_sub]
    have hle : ‖(ContinuousLinearMap.adjoint
        (partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w)) v‖ ≤
        ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ * ‖v‖ := by
      calc ‖(ContinuousLinearMap.adjoint
            (partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w)) v‖
        _ ≤ ‖ContinuousLinearMap.adjoint
              (partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ = ‖partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w‖ * ‖v‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ * ‖v‖ := by
            gcongr
            simpa [clmToMatrix_sub, jacobian₁_def] using
              opNorm_le_frobeniusNorm
                (partialFDeriv₁ net i y₁ w - partialFDeriv₁ net i y₂ w)
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle |>.trans_eq (mul_pow _ _ _)
  have hb₂ : ‖(ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₁ w) -
      ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₂ w)) v‖ ^ 2 ≤
      ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← map_sub]
    have hle : ‖(ContinuousLinearMap.adjoint
        (partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w)) v‖ ≤
        ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ * ‖v‖ := by
      calc ‖(ContinuousLinearMap.adjoint
            (partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w)) v‖
        _ ≤ ‖ContinuousLinearMap.adjoint
              (partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ = ‖partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w‖ * ‖v‖ := by
            rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ * ‖v‖ := by
            gcongr
            simpa [clmToMatrix_sub, jacobian₂_def] using
              opNorm_le_frobeniusNorm
                (partialFDeriv₂ net i y₁ w - partialFDeriv₂ net i y₂ w)
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hle |>.trans_eq (mul_pow _ _ _)
  calc ‖(ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₁ w) -
          ContinuousLinearMap.adjoint (partialFDeriv₁ net i y₂ w)) v‖ ^ 2 +
        ‖(ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₁ w) -
          ContinuousLinearMap.adjoint (partialFDeriv₂ net i y₂ w)) v‖ ^ 2
    _ ≤ (‖jacobian₁ net i y₁ w - jacobian₁ net i y₂ w‖ ^ 2 +
          ‖jacobian₂ net i y₁ w - jacobian₂ net i y₂ w‖ ^ 2) * ‖v‖ ^ 2 := by linarith
    _ ≤ (L_df ^ 2 * ‖y₁ - y₂‖ ^ 2) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hs.norm_jacobian₁_sub_sq_add_norm_jacobian₂_sub_sq_le i y₁ y₂ w) (sq_nonneg _)
    _ = L_df ^ 2 * ‖v‖ ^ 2 * ‖y₁ - y₂‖ ^ 2 := by ring

/-! ### Subtensor decompositions of `fullHessian` and contraction bounds -/

/-- Continuous linear map extracting entry `(j, k)` of a Frobenius-normed matrix. -/
private noncomputable def matrixEntryCLM (p q : ℕ) (j : Fin p) (k : Fin q) :
    Matrix (Fin p) (Fin q) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq]
      have hj : (M j k) ^ 2 ≤ ∑ k' : Fin q, (M j k') ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [Real.norm_eq_abs, sq_abs]
      exact hj.trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j))

/-- Linear map embedding `Matrix (Fin p) (Fin q) ℝ` into `EuclideanSpace ℝ (Fin p × Fin q)`. -/
private def matrixToEucLM (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin q) where
  toFun M := WithLp.toLp 2 fun r : Fin p × Fin q ↦ M r.1 r.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_matrixToEucLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖matrixToEucLM p q M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    frobenius_norm_sq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- Continuous linear map embedding `Matrix (Fin p) (Fin q) ℝ` isometrically into
`EuclideanSpace ℝ (Fin p × Fin q)`. -/
private noncomputable def matrixToEucCLM (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p × Fin q) :=
  LinearMap.mkContinuous (matrixToEucLM p q) 1 fun M ↦ by
    rw [one_mul, norm_matrixToEucLM]

private theorem matrixToEucCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matrixToEucCLM p q M = WithLp.toLp 2 fun r : Fin p × Fin q ↦ M r.1 r.2 := rfl

private theorem norm_matrixToEucCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖matrixToEucCLM p q M‖ = ‖M‖ :=
  norm_matrixToEucLM M

/-- Continuous linear map extracting the left `p × m` block of a `p × (m + n)` matrix. -/
private noncomputable def matrixBlock₁CLM (p m n : ℕ) :
    Matrix (Fin p) (Fin (m + n)) ℝ →L[ℝ] Matrix (Fin p) (Fin m) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Matrix.of fun j α ↦ M j (finSumFinEquiv (Sum.inl α))
      map_add' := fun _ _ ↦ by ext j α; simp
      map_smul' := fun _ _ ↦ by ext j α; simp }
    1 fun M ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq,
        frobenius_norm_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem matrixBlock₁CLM_apply {p m n : ℕ} (M : Matrix (Fin p) (Fin (m + n)) ℝ)
    (j : Fin p) (α : Fin m) :
    matrixBlock₁CLM p m n M j α = M j (finSumFinEquiv (Sum.inl α)) := rfl

/-- Continuous linear map extracting the right `p × n` block of a `p × (m + n)` matrix. -/
private noncomputable def matrixBlock₂CLM (p m n : ℕ) :
    Matrix (Fin p) (Fin (m + n)) ℝ →L[ℝ] Matrix (Fin p) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Matrix.of fun j β ↦ M j (finSumFinEquiv (Sum.inr β))
      map_add' := fun _ _ ↦ by ext j β; simp
      map_smul' := fun _ _ ↦ by ext j β; simp }
    1 fun M ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq,
        frobenius_norm_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem matrixBlock₂CLM_apply {p m n : ℕ} (M : Matrix (Fin p) (Fin (m + n)) ℝ)
    (j : Fin p) (β : Fin n) :
    matrixBlock₂CLM p m n M j β = M j (finSumFinEquiv (Sum.inr β)) := rfl

/-- `fullJacobian net i` is differentiable when `uncurryOp net i` is `C²`. -/
theorem differentiable_fullJacobian {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 2 (uncurryOp net i)) :
    Differentiable ℝ (fullJacobian net i) := by
  let p := d_y i.succ
  let q := d_y i.castSucc + d_w i
  let eucToMatLM : EuclideanSpace ℝ (Fin p × Fin q) →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ :=
    { toFun := fun v ↦ Matrix.of fun j k ↦ v.ofLp (j, k)
      map_add' := fun _ _ ↦ by ext j k; simp
      map_smul' := fun _ _ ↦ by ext j k; simp }
  let eucToMat : EuclideanSpace ℝ (Fin p × Fin q) →L[ℝ] Matrix (Fin p) (Fin q) ℝ :=
    LinearMap.mkContinuous eucToMatLM 1 fun v ↦ by
      rw [one_mul]
      refine le_of_eq ?_
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_norm_sq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp [eucToMatLM, Real.norm_eq_abs, sq_abs]
  have hdf : Differentiable ℝ (fderiv ℝ (uncurryOp net i)) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hvec : Differentiable ℝ (fun z : JointInput (d_y i.castSucc) (d_w i) ↦
      (WithLp.toLp 2 fun r : Fin p × Fin q ↦
        (fderiv ℝ (uncurryOp net i) z (jointBasisVec r.2)).ofLp r.1 :
        EuclideanSpace ℝ (Fin p × Fin q))) := by
    let g : JointInput (d_y i.castSucc) (d_w i) → (Fin p × Fin q → ℝ) := fun z r ↦
      (fderiv ℝ (uncurryOp net i) z (jointBasisVec r.2)).ofLp r.1
    have hg : Differentiable ℝ g := differentiable_pi.mpr fun r ↦ by
      let coord : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) r.1).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p ↦ ℝ)).toContinuousLinearMap
      let heval :
          (JointInput (d_y i.castSucc) (d_w i) →L[ℝ] EuclideanSpace ℝ (Fin p)) →L[ℝ] ℝ :=
        coord.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin p)) (jointBasisVec r.2))
      exact heval.differentiable.comp hdf
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin p × Fin q ↦ ℝ)).symm.toContinuousLinearMap.differentiable.comp hg
  have heq : fullJacobian net i = eucToMat ∘ fun z ↦
      WithLp.toLp 2 fun r : Fin p × Fin q ↦
        (fderiv ℝ (uncurryOp net i) z (jointBasisVec r.2)).ofLp r.1 := by
    ext z j k
    change fullJacobian net i z j k =
      ((fderiv ℝ (uncurryOp net i) z) (jointBasisVec k)).ofLp j
    rw [fullJacobian_apply]
  rw [heq]
  exact eucToMat.differentiable.comp hvec

/-- Differentiability of `y' ↦ jacobian₁ net i y' w` for `C²` component operators. -/
theorem differentiable_jacobian₁_left {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 2 (uncurryOp net i))
    (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Differentiable ℝ (fun y' ↦ jacobian₁ net i y' w) := by
  have hdiff : Differentiable ℝ (uncurryOp net i) :=
    (hc.of_le one_le_two).differentiable one_ne_zero
  have heq : (fun y' ↦ jacobian₁ net i y' w) =
      matrixBlock₁CLM _ _ _ ∘ fullJacobian net i ∘ fun y' ↦ mkJoint y' w := by
    ext y' j α
    rw [Function.comp_apply, Function.comp_apply, matrixBlock₁CLM_apply,
      fullJacobian_inl net i hdiff]
  rw [heq]
  exact (matrixBlock₁CLM _ _ _).differentiable.comp
    ((differentiable_fullJacobian net i hc).comp fun y' ↦
      (hasFDerivAt_mkJoint_left y' w).differentiableAt)

/-- Differentiability of `y' ↦ jacobian₂ net i y' w` for `C²` component operators. -/
theorem differentiable_jacobian₂_left {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 2 (uncurryOp net i))
    (w : EuclideanSpace ℝ (Fin (d_w i))) :
    Differentiable ℝ (fun y' ↦ jacobian₂ net i y' w) := by
  have hdiff : Differentiable ℝ (uncurryOp net i) :=
    (hc.of_le one_le_two).differentiable one_ne_zero
  have heq : (fun y' ↦ jacobian₂ net i y' w) =
      matrixBlock₂CLM _ _ _ ∘ fullJacobian net i ∘ fun y' ↦ mkJoint y' w := by
    ext y' j β
    rw [Function.comp_apply, Function.comp_apply, matrixBlock₂CLM_apply,
      fullJacobian_inr net i hdiff]
  rw [heq]
  exact (matrixBlock₂CLM _ _ _).differentiable.comp
    ((differentiable_fullJacobian net i hc).comp fun y' ↦
      (hasFDerivAt_mkJoint_left y' w).differentiableAt)

/-- `pureHessian₁₁` is the `(inl, inl)` subtensor of `fullHessian`. -/
theorem pureHessian₁₁_eq_fullHessian {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 2 (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (α β : Fin (d_y i.castSucc)) :
    pureHessian₁₁ net i y w j α β =
      fullHessian net i (mkJoint y w) j
        (finSumFinEquiv (Sum.inl α)) (finSumFinEquiv (Sum.inl β)) := by
  have hdiff : Differentiable ℝ (uncurryOp net i) :=
    (hc.of_le one_le_two).differentiable one_ne_zero
  have heq : (fun y' ↦ jacobian₁ net i y' w) =
      matrixBlock₁CLM _ _ _ ∘ fullJacobian net i ∘ fun y' ↦ mkJoint y' w := by
    ext y' j' α'
    rw [Function.comp_apply, Function.comp_apply, matrixBlock₁CLM_apply,
      fullJacobian_inl net i hdiff]
  have hcomp : HasFDerivAt (fun y' ↦ jacobian₁ net i y' w)
      ((matrixBlock₁CLM _ _ _).comp
        ((fderiv ℝ (fullJacobian net i) (mkJoint y w)).comp (jointInlCLM _ _))) y := by
    rw [heq]
    exact (matrixBlock₁CLM _ _ _).hasFDerivAt.comp y
      (((differentiable_fullJacobian net i hc) (mkJoint y w)).hasFDerivAt.comp y
        (hasFDerivAt_mkJoint_left y w))
  rw [pureHessian₁₁_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, matrixBlock₁CLM_apply, jointInlCLM_apply,
    fullHessian_apply, jointBasisVec_inl]

/-- `mixedHessian₂₁` is the `(inr, inl)` subtensor of `fullHessian`. -/
theorem mixedHessian₂₁_eq_fullHessian {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N) (hc : ContDiff ℝ 2 (uncurryOp net i))
    (y : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i)))
    (j : Fin (d_y i.succ)) (α : Fin (d_w i)) (β : Fin (d_y i.castSucc)) :
    mixedHessian₂₁ net i y w j α β =
      fullHessian net i (mkJoint y w) j
        (finSumFinEquiv (Sum.inr α)) (finSumFinEquiv (Sum.inl β)) := by
  have hdiff : Differentiable ℝ (uncurryOp net i) :=
    (hc.of_le one_le_two).differentiable one_ne_zero
  have heq : (fun y' ↦ jacobian₂ net i y' w) =
      matrixBlock₂CLM _ _ _ ∘ fullJacobian net i ∘ fun y' ↦ mkJoint y' w := by
    ext y' j' α'
    rw [Function.comp_apply, Function.comp_apply, matrixBlock₂CLM_apply,
      fullJacobian_inr net i hdiff]
  have hcomp : HasFDerivAt (fun y' ↦ jacobian₂ net i y' w)
      ((matrixBlock₂CLM _ _ _).comp
        ((fderiv ℝ (fullJacobian net i) (mkJoint y w)).comp (jointInlCLM _ _))) y := by
    rw [heq]
    exact (matrixBlock₂CLM _ _ _).hasFDerivAt.comp y
      (((differentiable_fullJacobian net i hc) (mkJoint y w)).hasFDerivAt.comp y
        (hasFDerivAt_mkJoint_left y w))
  rw [mixedHessian₂₁_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, matrixBlock₂CLM_apply, jointInlCLM_apply,
    fullHessian_apply, jointBasisVec_inl]

/-- Directional derivative of `y' ↦ jacobian₁ net i y' w` along `v` equals
`tensorVecContract (pureHessian₁₁ net i y w) v`. -/
theorem fderiv_jacobian₁_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y v : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y v =
      tensorVecContract (pureHessian₁₁ net i y w) v := by
  have hv : v = ∑ β : Fin (d_y i.castSucc), v.ofLp β • EuclideanSpace.single β (1 : ℝ) := by
    ext β; simp [Finset.sum_apply, Pi.single_apply]
  ext j α
  change matrixEntryCLM _ _ j α (fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y v) = _
  conv_lhs => rw [hv]
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, tensorVecContract_apply, pureHessian₁₁_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_comm]; rfl

/-- Directional derivative of `y' ↦ jacobian₂ net i y' w` along `v` equals
`tensorVecContract (mixedHessian₂₁ net i y w) v`. -/
theorem fderiv_jacobian₂_apply {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    (net : OperatorChain N d_y d_w) (i : Fin N)
    (y v : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y v =
      tensorVecContract (mixedHessian₂₁ net i y w) v := by
  have hv : v = ∑ β : Fin (d_y i.castSucc), v.ofLp β • EuclideanSpace.single β (1 : ℝ) := by
    ext β; simp [Finset.sum_apply, Pi.single_apply]
  ext j α
  change matrixEntryCLM _ _ j α (fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y v) = _
  conv_lhs => rw [hv]
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, tensorVecContract_apply, mixedHessian₂₁_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mul_comm]; rfl

/-- Frobenius Lipschitz bound for `pureHessian₁₁` in `y`. -/
theorem HasOperatorSmoothness.tensorFrobeniusNorm_pureHessian₁₁_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    tensorFrobeniusNorm (pureHessian₁₁ net i y₁ w - pureHessian₁₁ net i y₂ w) ≤
      L_d2f * ‖y₁ - y₂‖ := by
  rw [← sq_le_sq₀ (tensorFrobeniusNorm_nonneg _) (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _)),
    tensorFrobeniusNorm_sq]
  have hle : (∑ j, ∑ α, ∑ β, (pureHessian₁₁ net i y₁ w - pureHessian₁₁ net i y₂ w) j α β ^ 2) ≤
      tensorFrobeniusNorm
        (fullHessian net i (mkJoint y₁ w) - fullHessian net i (mkJoint y₂ w)) ^ 2 := by
    rw [tensorFrobeniusNorm_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
      (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine (Finset.sum_le_sum fun β _ ↦ ?_).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [Pi.sub_apply, pureHessian₁₁_eq_fullHessian net i (hs.contDiff i), le_refl]
  have hlip := hs.lip_fullHessian i (mkJoint y₁ w) (mkJoint y₂ w)
  have hsq : tensorFrobeniusNorm
      (fullHessian net i (mkJoint y₁ w) - fullHessian net i (mkJoint y₂ w)) ^ 2 ≤
      (L_d2f * ‖mkJoint y₁ w - mkJoint y₂ w‖) ^ 2 :=
    (sq_le_sq₀ (tensorFrobeniusNorm_nonneg _)
      (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _))).mpr hlip
  exact hle.trans (by simpa [mul_pow, norm_mkJoint_sub_mkJoint_sq] using hsq)

/-- Frobenius Lipschitz bound for `mixedHessian₂₁` in `y`. -/
theorem HasOperatorSmoothness.tensorFrobeniusNorm_mixedHessian₂₁_sub_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    tensorFrobeniusNorm (mixedHessian₂₁ net i y₁ w - mixedHessian₂₁ net i y₂ w) ≤
      L_d2f * ‖y₁ - y₂‖ := by
  rw [← sq_le_sq₀ (tensorFrobeniusNorm_nonneg _) (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _)),
    tensorFrobeniusNorm_sq]
  have hle : (∑ j, ∑ α, ∑ β, (mixedHessian₂₁ net i y₁ w - mixedHessian₂₁ net i y₂ w) j α β ^ 2) ≤
      tensorFrobeniusNorm
        (fullHessian net i (mkJoint y₁ w) - fullHessian net i (mkJoint y₂ w)) ^ 2 := by
    rw [tensorFrobeniusNorm_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine (Finset.sum_le_sum fun α _ ↦ ?_).trans
      (le_add_of_nonneg_left
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    refine (Finset.sum_le_sum fun β _ ↦ ?_).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    simp only [Pi.sub_apply, mixedHessian₂₁_eq_fullHessian net i (hs.contDiff i), le_refl]
  have hlip := hs.lip_fullHessian i (mkJoint y₁ w) (mkJoint y₂ w)
  have hsq : tensorFrobeniusNorm
      (fullHessian net i (mkJoint y₁ w) - fullHessian net i (mkJoint y₂ w)) ^ 2 ≤
      (L_d2f * ‖mkJoint y₁ w - mkJoint y₂ w‖) ^ 2 :=
    (sq_le_sq₀ (tensorFrobeniusNorm_nonneg _)
      (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _))).mpr hlip
  exact hle.trans (by simpa [mul_pow, norm_mkJoint_sub_mkJoint_sq] using hsq)

/-- Frobenius norm bound `‖∇²_{11} f_i(y, w) v‖ ≤ L_{∇f} ‖v‖` via Lipschitz `jacobian₁`. -/
theorem HasOperatorSmoothness.frobeniusNorm_tensorVecContract_pureHessian₁₁_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y v : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖tensorVecContract (pureHessian₁₁ net i y w) v‖ ≤ L_df * ‖v‖ := by
  rw [← fderiv_jacobian₁_apply]
  have hlip : LipschitzWith ⟨L_df, hs.l_df_pos.le⟩ (fun y' ↦ jacobian₁ net i y' w) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm]
      exact hs.norm_jacobian₁_sub_le i y₁ y₂ w
  exact ((fderiv ℝ (fun y' ↦ jacobian₁ net i y' w) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg v))

/-- Frobenius norm bound `‖∇²_{21} f_i(y, w) v‖ ≤ L_{∇f} ‖v‖` via Lipschitz `jacobian₂`. -/
theorem HasOperatorSmoothness.frobeniusNorm_tensorVecContract_mixedHessian₂₁_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y v : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖tensorVecContract (mixedHessian₂₁ net i y w) v‖ ≤ L_df * ‖v‖ := by
  rw [← fderiv_jacobian₂_apply]
  have hlip : LipschitzWith ⟨L_df, hs.l_df_pos.le⟩ (fun y' ↦ jacobian₂ net i y' w) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm]
      exact hs.norm_jacobian₂_sub_le i y₁ y₂ w
  exact ((fderiv ℝ (fun y' ↦ jacobian₂ net i y' w) y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg v))

/-- Induced operator-norm bound `‖∇²_{21} f_i(y, w) v‖_op ≤ C_{∇²f} ‖v‖`. -/
theorem HasOperatorSmoothness.opNorm_tensorVecContract_mixedHessian₂₁_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y v : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖matrixToCLM (tensorVecContract (mixedHessian₂₁ net i y w) v)‖ ≤ C_d2f * ‖v‖ :=
  (opNorm_matrixToCLM_tensorVecContract_le _ v).trans
    (mul_le_mul_of_nonneg_right (hs.opNorm_mixedHessian₂₁_le i y w) (norm_nonneg v))

/-! ### Quadratic Taylor remainder bounds -/

/-- General Euclidean Taylor remainder bound from
`TauCeti.HasLipschitzGrad.abs_sub_sub_inner_le`. -/
private theorem norm_euc_taylor_remainder_le {m : ℕ} {ι : Type} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ ι} {L : ℝ} (hL : 0 ≤ L)
    (hdiff : Differentiable ℝ F)
    (hlip : ∀ y₁ y₂, ‖fderiv ℝ F y₁ - fderiv ℝ F y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y y' : EuclideanSpace ℝ (Fin m)) :
    ‖F y' - F y - fderiv ℝ F y (y' - y)‖ ≤ L / 2 * ‖y' - y‖ ^ 2 := by
  set u := F y' - F y - fderiv ℝ F y (y' - y)
  by_cases hu : u = 0
  · simp only [hu, norm_zero]; positivity
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let fu : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ ⟪u, F z⟫_ℝ
    let gu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun z ↦ (ContinuousLinearMap.adjoint (fderiv ℝ F z)) u
    have hLG : TauCeti.HasLipschitzGrad (L * ‖u‖) fu gu := by
      rw [TauCeti.hasLipschitzGrad_iff]
      refine ⟨mul_nonneg hL hu_pos.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · have hcomp : HasFDerivAt fu ((innerSL ℝ u).comp (fderiv ℝ F z)) z :=
          (innerSL ℝ u).hasFDerivAt.comp z (hdiff z).hasFDerivAt
        convert hcomp using 1
        ext v
        simp only [gu, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact ContinuousLinearMap.adjoint_inner_left (fderiv ℝ F z) v u
      · calc ‖gu z₁ - gu z₂‖
          _ = ‖(ContinuousLinearMap.adjoint (fderiv ℝ F z₁ - fderiv ℝ F z₂)) u‖ := by
              simp [gu, map_sub]
          _ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ F z₁ - fderiv ℝ F z₂)‖ * ‖u‖ :=
              ContinuousLinearMap.le_opNorm _ u
          _ = ‖fderiv ℝ F z₁ - fderiv ℝ F z₂‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ L * ‖z₁ - z₂‖ * ‖u‖ := mul_le_mul_of_nonneg_right (hlip z₁ z₂) hu_pos.le
          _ = L * ‖u‖ * ‖z₁ - z₂‖ := by ring
    have habs := hLG.abs_sub_sub_inner_le y y'
    have hinner : fu y' - fu y - ⟪gu y, y' - y⟫_ℝ = ‖u‖ ^ 2 := by
      have hadj : ⟪gu y, y' - y⟫_ℝ = ⟪u, fderiv ℝ F y (y' - y)⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_left (fderiv ℝ F y) (y' - y) u
      rw [hadj]
      simp only [fu, ← inner_sub_right]
      exact real_inner_self_eq_norm_sq u
    rw [hinner, abs_of_nonneg (sq_nonneg _)] at habs
    have hsq : ‖u‖ * ‖u‖ ≤ (L / 2 * ‖y' - y‖ ^ 2) * ‖u‖ := by
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq _).symm
        _ ≤ L * ‖u‖ / 2 * ‖y' - y‖ ^ 2 := habs
        _ = (L / 2 * ‖y' - y‖ ^ 2) * ‖u‖ := by ring
    exact le_of_mul_le_mul_right hsq hu_pos

/-- Quadratic Taylor remainder bound for component operator `y' ↦ net.op i y' w`. -/
theorem HasOperatorSmoothness.norm_op_taylor_remainder_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y y' : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖net.op i y' w - net.op i y w - partialFDeriv₁ net i y w (y' - y)‖ ≤
      L_df / 2 * ‖y' - y‖ ^ 2 := by
  let F : EuclideanSpace ℝ (Fin (d_y i.castSucc)) → EuclideanSpace ℝ (Fin (d_y i.succ)) :=
    fun z ↦ net.op i z w
  have hdiff_left : Differentiable ℝ F := fun z ↦ by
    have hfun : F = uncurryOp net i ∘ fun z' ↦ mkJoint z' w := by
      ext z' j; simp [F]
    rw [hfun]
    exact (hs.differentiable i (mkJoint z w)).comp z (hasFDerivAt_mkJoint_left z w).differentiableAt
  have hlipF : ∀ z₁ z₂, ‖fderiv ℝ F z₁ - fderiv ℝ F z₂‖ ≤ L_df * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    have h := hs.opNorm_partialFDeriv₁_sub_le i z₁ z₂ w
    rwa [partialFDeriv₁_def, partialFDeriv₁_def] at h
  have hrem := @norm_euc_taylor_remainder_le (d_y i.castSucc) (Fin (d_y i.succ)) _ F L_df
    hs.l_df_pos.le hdiff_left hlipF y y'
  change ‖net.op i y' w - net.op i y w - fderiv ℝ (fun z ↦ net.op i z w) y (y' - y)‖ ≤
    L_df / 2 * ‖y' - y‖ ^ 2 at hrem
  rwa [← partialFDeriv₁_def] at hrem

/-- Quadratic Taylor remainder bound for `y' ↦ jacobian₁ net i y' w` in Frobenius norm. -/
theorem HasOperatorSmoothness.norm_jacobian₁_taylor_remainder_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y y' : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₁ net i y' w - jacobian₁ net i y w -
        tensorVecContract (pureHessian₁₁ net i y w) (y' - y)‖ ≤ L_d2f / 2 * ‖y' - y‖ ^ 2 := by
  let emb := matrixToEucCLM (d_y i.succ) (d_y i.castSucc)
  let F : EuclideanSpace ℝ (Fin (d_y i.castSucc)) →
      EuclideanSpace ℝ (Fin (d_y i.succ) × Fin (d_y i.castSucc)) :=
    fun z ↦ emb (jacobian₁ net i z w)
  have hdiffJ := differentiable_jacobian₁_left net i (hs.contDiff i) w
  have hfderivF : ∀ z, fderiv ℝ F z = emb.comp (fderiv ℝ (fun z' ↦ jacobian₁ net i z' w) z) :=
    fun z ↦ (emb.hasFDerivAt.comp z (hdiffJ z).hasFDerivAt).fderiv
  have hlipF : ∀ z₁ z₂, ‖fderiv ℝ F z₁ - fderiv ℝ F z₂‖ ≤ L_d2f * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _)) fun v ↦ ?_
    rw [sub_apply, hfderivF, hfderivF, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_sub, norm_matrixToEucCLM,
      fderiv_jacobian₁_apply, fderiv_jacobian₁_apply, ← tensorVecContract_sub_left]
    exact (frobeniusNorm_tensorVecContract_le_frobeniusNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hs.tensorFrobeniusNorm_pureHessian₁₁_sub_le i z₁ z₂ w)
        (norm_nonneg v))
  have hrem := norm_euc_taylor_remainder_le hs.l_d2f_pos.le (emb.differentiable.comp hdiffJ)
    hlipF y y'
  change ‖F y' - F y - fderiv ℝ F y (y' - y)‖ ≤ L_d2f / 2 * ‖y' - y‖ ^ 2 at hrem
  rw [hfderivF y, ContinuousLinearMap.comp_apply] at hrem
  rw [← norm_matrixToEucCLM, map_sub, map_sub, ← fderiv_jacobian₁_apply]
  exact hrem

/-- Quadratic Taylor remainder bound for `y' ↦ jacobian₂ net i y' w` in Frobenius norm. -/
theorem HasOperatorSmoothness.norm_jacobian₂_taylor_remainder_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f) (i : Fin N)
    (y y' : EuclideanSpace ℝ (Fin (d_y i.castSucc))) (w : EuclideanSpace ℝ (Fin (d_w i))) :
    ‖jacobian₂ net i y' w - jacobian₂ net i y w -
        tensorVecContract (mixedHessian₂₁ net i y w) (y' - y)‖ ≤ L_d2f / 2 * ‖y' - y‖ ^ 2 := by
  let emb := matrixToEucCLM (d_y i.succ) (d_w i)
  let F : EuclideanSpace ℝ (Fin (d_y i.castSucc)) →
      EuclideanSpace ℝ (Fin (d_y i.succ) × Fin (d_w i)) :=
    fun z ↦ emb (jacobian₂ net i z w)
  have hdiffJ := differentiable_jacobian₂_left net i (hs.contDiff i) w
  have hfderivF : ∀ z, fderiv ℝ F z = emb.comp (fderiv ℝ (fun z' ↦ jacobian₂ net i z' w) z) :=
    fun z ↦ (emb.hasFDerivAt.comp z (hdiffJ z).hasFDerivAt).fderiv
  have hlipF : ∀ z₁ z₂, ‖fderiv ℝ F z₁ - fderiv ℝ F z₂‖ ≤ L_d2f * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hs.l_d2f_pos.le (norm_nonneg _)) fun v ↦ ?_
    rw [sub_apply, hfderivF, hfderivF, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_sub, norm_matrixToEucCLM,
      fderiv_jacobian₂_apply, fderiv_jacobian₂_apply, ← tensorVecContract_sub_left]
    exact (frobeniusNorm_tensorVecContract_le_frobeniusNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hs.tensorFrobeniusNorm_mixedHessian₂₁_sub_le i z₁ z₂ w)
        (norm_nonneg v))
  have hrem := norm_euc_taylor_remainder_le hs.l_d2f_pos.le (emb.differentiable.comp hdiffJ)
    hlipF y y'
  change ‖F y' - F y - fderiv ℝ F y (y' - y)‖ ≤ L_d2f / 2 * ‖y' - y‖ ^ 2 at hrem
  rw [hfderivF y, ContinuousLinearMap.comp_apply] at hrem
  rw [← norm_matrixToEucCLM, map_sub, map_sub, ← fderiv_jacobian₂_apply]
  exact hrem

/-! ### Backward-pass constant `C_v` and uniform exact backward/gradient bounds -/

/-- Backward-pass norm bound constant `C_v = max(1, C_{∇f}^N)` (`main.tex:527`). -/
def constCv (N : ℕ) (C_df : ℝ) : ℝ := max 1 (C_df ^ N)

/-- Unapplied unfolding equation for `constCv`. -/
theorem constCv_def (N : ℕ) (C_df : ℝ) : constCv N C_df = max 1 (C_df ^ N) := by rfl

/-- `1 ≤ C_v`. -/
theorem one_le_constCv (N : ℕ) (C_df : ℝ) : 1 ≤ constCv N C_df := by
  rw [constCv_def]; exact le_max_left _ _

/-- `0 < C_v`. -/
theorem constCv_pos (N : ℕ) (C_df : ℝ) : 0 < constCv N C_df :=
  zero_lt_one.trans_le (one_le_constCv N C_df)

/-- `1 ≤ C_v ^ 2`. -/
theorem one_le_constCv_sq (N : ℕ) (C_df : ℝ) : 1 ≤ constCv N C_df ^ 2 := by
  nlinarith [one_le_constCv N C_df]

/-- For `0 ≤ C_df` and `m ≤ N`, `C_df ^ m ≤ constCv N C_df`. -/
theorem pow_le_constCv {N m : ℕ} {C_df : ℝ} (hC : 0 ≤ C_df) (hm : m ≤ N) :
    C_df ^ m ≤ constCv N C_df := by
  rw [constCv_def]
  rcases le_or_gt C_df 1 with hle | hgt
  · exact (pow_le_one₀ hC hle).trans (le_max_left _ _)
  · exact (pow_le_pow_right₀ hgt.le hm).trans (le_max_right _ _)

/-- Layer-wise exponential bound `‖v_k‖ ≤ C_{∇f}^{N - k}` on the exact backward pass when
`d_N = 1`. -/
theorem HasOperatorSmoothness.norm_backwardPass_le_pow
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (hdN : d_y (Fin.last N) = 1) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
    (k : Fin (N + 1)) :
    ‖backwardPass net x w k‖ ≤ C_df ^ (N - (k : ℕ)) := by
  refine Fin.reverseInduction ?_ (fun i ih ↦ ?_) k
  · simp [norm_oneVec_eq_one hdN]
  · rw [backwardPass_castSucc]
    have hexp : N - (i.castSucc : ℕ) = (N - (i.succ : ℕ)) + 1 := by
      have hi := i.isLt; simp [Fin.val_succ]; omega
    calc ‖(ContinuousLinearMap.adjoint
            (partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
            (backwardPass net x w i.succ)‖
      _ ≤ ‖ContinuousLinearMap.adjoint
            (partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i))‖ *
          ‖backwardPass net x w i.succ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖partialFDeriv₁ net i (forwardPass net x w i.castSucc) (w.ofLp i)‖ *
          ‖backwardPass net x w i.succ‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ C_df * C_df ^ (N - (i.succ : ℕ)) :=
          mul_le_mul (hs.opNorm_partialFDeriv₁_le i _ _) ih (norm_nonneg _) hs.c_df_pos.le
      _ = C_df ^ (N - (i.castSucc : ℕ)) := by rw [hexp, pow_succ']

/-- Uniform norm bound `‖v_k‖ ≤ C_v` on the exact backward pass when `d_N = 1`. -/
theorem HasOperatorSmoothness.norm_backwardPass_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (hdN : d_y (Fin.last N) = 1) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
    (k : Fin (N + 1)) :
    ‖backwardPass net x w k‖ ≤ constCv N C_df :=
  (hs.norm_backwardPass_le_pow hdN x w k).trans (pow_le_constCv hs.c_df_pos.le (Nat.sub_le N k))

/-- Uniform squared-norm bound `‖v_k‖² ≤ C_v²` on the exact backward pass when `d_N = 1`. -/
theorem HasOperatorSmoothness.norm_backwardPass_sq_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (hdN : d_y (Fin.last N) = 1) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w)
    (k : Fin (N + 1)) :
    ‖backwardPass net x w k‖ ^ 2 ≤ constCv N C_df ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (constCv_pos N C_df).le).mpr (hs.norm_backwardPass_le hdN x w k)

/-- Uniform norm bound `‖weightGrad net x w‖ ≤ √N * C_{∇f} * C_v` across all `(x, w)`. -/
theorem HasOperatorSmoothness.norm_weightGrad_le
    {N : ℕ} {d_y : Fin (N + 1) → ℕ} {d_w : Fin N → ℕ}
    {net : OperatorChain N d_y d_w} {C_df C_d2f L_f L_df L_d2f : ℝ}
    (hs : HasOperatorSmoothness net C_df C_d2f L_f L_df L_d2f)
    (hdN : d_y (Fin.last N) = 1) (x : EuclideanSpace ℝ (Fin (d_y 0))) (w : WeightSpace N d_w) :
    ‖weightGrad net x w‖ ≤ Real.sqrt N * C_df * constCv N C_df := by
  have hnonneg : 0 ≤ Real.sqrt N * C_df * constCv N C_df :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs.c_df_pos.le) (constCv_pos N C_df).le
  rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, norm_weightSpace_sq]
  have hcoord : ∀ i : Fin N, ‖(weightGrad net x w).ofLp i‖ ^ 2 ≤ (C_df * constCv N C_df) ^ 2 :=
    fun i ↦ by
      rw [weightGrad_apply]
      have hle : ‖(ContinuousLinearMap.adjoint
          (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
          (backwardPass net x w i.succ)‖ ≤ C_df * constCv N C_df := by
        calc ‖(ContinuousLinearMap.adjoint
              (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)))
              (backwardPass net x w i.succ)‖
          _ ≤ ‖ContinuousLinearMap.adjoint
                (partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i))‖ *
              ‖backwardPass net x w i.succ‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖partialFDeriv₂ net i (forwardPass net x w i.castSucc) (w.ofLp i)‖ *
              ‖backwardPass net x w i.succ‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ C_df * constCv N C_df :=
              mul_le_mul (hs.opNorm_partialFDeriv₂_le i _ _)
                (hs.norm_backwardPass_le hdN x w i.succ) (norm_nonneg _) hs.c_df_pos.le
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hs.c_df_pos.le (constCv_pos N C_df).le)).mpr hle
  calc ∑ i : Fin N, ‖(weightGrad net x w).ofLp i‖ ^ 2
    _ ≤ ∑ _i : Fin N, (C_df * constCv N C_df) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (N : ℝ) * (C_df * constCv N C_df) ^ 2 := by simp
    _ = (Real.sqrt N ^ 2) * (C_df * constCv N C_df) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    _ = (Real.sqrt N * C_df * constCv N C_df) ^ 2 := by ring

end Papers.arxiv_2602_20646
