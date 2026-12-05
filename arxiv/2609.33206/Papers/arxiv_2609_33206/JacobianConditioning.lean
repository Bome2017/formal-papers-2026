module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33206.CalculusBounds

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniform Constraint Jacobian Conditioning and Stage-Block Matrix Helpers

Establishes the uniform lower bound on the smallest row singular value of global and local
dynamics constraint Jacobians (Lemma 4.1 of Na et al., cited in Section 4.1 of `arXiv:2609.33206`),
together with stage-level matrix action helpers for `dynamicsJacobian` and `blockDiagHessian`.

## Main declarations

- `norm_stateTrans_le`
- `dualStage_dynamicsJacobian_zero`, `dualStage_dynamicsJacobian_succ`
- `primalState_dynamicsJacobian_transpose_last`, `primalState_dynamicsJacobian_transpose_castSucc`,
  `primalCtrl_dynamicsJacobian_transpose`
- `stagePrimal_blockDiagHessian`, `primalState_blockDiagHessian_last`, `inner_blockDiagHessian_eq`
- `sigmaMinLower`, `sigmaMinLower_pos`, `sigmaMinLower_le_dynamicsJacobian`,
  `sigmaMinLower_le_constraintJac`, `sigmaMinLower_le_localConstraintJac`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### Private Matrix and Dynamics Jacobian Helpers -/

section Helpers

variable {L n_x n_u : ℕ}

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖M.transpose‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

theorem l2_opNorm_one_le {m : Type*} [Fintype m] [DecidableEq m] :
    ‖(1 : Matrix m m ℝ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(1 : Matrix m m ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

theorem norm_stateTrans_le
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) {Υ_U : ℝ} (hΥ : 1 ≤ Υ_U)
    (hA : ∀ k : Fin L, ‖A k‖ ≤ Υ_U) {a d : ℕ} (had : a + d ≤ L) :
    ‖stateTrans A a d‖ ≤ Υ_U ^ d := by
  induction d with
  | zero => rw [stateTrans_zero, pow_zero]; exact l2_opNorm_one_le
  | succ d ih =>
    rw [stateTrans_succ_of_lt A (by omega), pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hA ⟨a + d, by omega⟩) (ih (by omega)) (norm_nonneg _) (by positivity))

theorem dualStage_dynamicsJacobian_zero
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) :
    dualStage ((dynamicsJacobian A B).toEuclideanLin v) 0 = primalState v 0 := by
  ext jr; rw [dualStage_ofLp]
  change ((dynamicsJacobian A B).mulVec v.ofLp) (0, jr) = (primalState v 0).ofLp jr
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single 0 (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hkc.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp), add_zero]
  rw [Finset.sum_eq_single jr] <;> simp (config := { contextual := true }) [eq_comm]

theorem dualStage_dynamicsJacobian_succ
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) (k : Fin L) :
    dualStage ((dynamicsJacobian A B).toEuclideanLin v) k.succ =
      primalState v k.succ - (A k).toEuclideanLin (primalState v k.castSucc) -
        (B k).toEuclideanLin (primalCtrl v k) := by
  ext jr; rw [dualStage_ofLp]; simp only [WithLp.ofLp_sub, Pi.sub_apply]
  change ((dynamicsJacobian A B).mulVec v.ofLp) (k.succ, jr) =
    (primalState v k.succ).ofLp jr - ((A k).mulVec (primalState v k.castSucc).ofLp) jr -
      ((B k).mulVec (primalCtrl v k).ofLp) jr
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h1 : (∑ kc : Fin (L + 1), ∑ jc : Fin n_x,
      dynamicsJacobian A B (k.succ, jr) (Sum.inl (kc, jc)) * v.ofLp (Sum.inl (kc, jc))) =
      (primalState v k.succ).ofLp jr - ((A k).mulVec (primalState v k.castSucc).ofLp) jr := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero (fun kc hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have h1' : k.succ ≠ kc := (Finset.mem_erase.mp (Finset.mem_erase.mp hkc).2).1.symm
        have h2' : kc.val ≠ k.val := fun heq ↦
          (Finset.mem_erase.mp hkc).1 (Fin.ext (by simpa using heq))
        simp [h1', h2']), add_zero,
      show (∑ jc : Fin n_x, dynamicsJacobian A B (k.succ, jr) (Sum.inl (k.succ, jc)) *
          v.ofLp (Sum.inl (k.succ, jc))) = (primalState v k.succ).ofLp jr by
        rw [Finset.sum_eq_single jr] <;> simp (config := { contextual := true }) [eq_comm],
      show (∑ jc : Fin n_x, dynamicsJacobian A B (k.succ, jr) (Sum.inl (k.castSucc, jc)) *
          v.ofLp (Sum.inl (k.castSucc, jc))) = -((A k).mulVec (primalState v k.castSucc).ofLp) jr by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [hne]]; ring
  have h2 : (∑ kc : Fin L, ∑ jc : Fin n_u,
      dynamicsJacobian A B (k.succ, jr) (Sum.inr (kc, jc)) * v.ofLp (Sum.inr (kc, jc))) =
      -((B k).mulVec (primalCtrl v k).ofLp) jr := by
    rw [Finset.sum_eq_single k (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hne' : kc.val ≠ k.val := fun heq ↦ hkc (Fin.ext heq); simp [hne'])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2]; ring

theorem primalState_dynamicsJacobian_transpose_last
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (y : EuclideanSpace ℝ (DualIdx L n_x)) :
    primalState ((dynamicsJacobian A B).transpose.toEuclideanLin y) (Fin.last L) =
      dualStage y (Fin.last L) := by
  ext jc; rw [primalState_ofLp]
  change ((dynamicsJacobian A B).transpose.mulVec y.ofLp) (Sum.inl (Fin.last L, jc)) =
    (dualStage y (Fin.last L)).ofLp jc
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last L)
    (fun kr _ hkr ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hstep : L + 1 ≠ kr.val := by have := kr.isLt; omega
      simp [Matrix.transpose_apply, hkr, hstep]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [Finset.sum_eq_single jc] <;>
    simp (config := { contextual := true }) [Matrix.transpose_apply]

theorem primalState_dynamicsJacobian_transpose_castSucc
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (y : EuclideanSpace ℝ (DualIdx L n_x)) (k : Fin L) :
    primalState ((dynamicsJacobian A B).transpose.toEuclideanLin y) k.castSucc =
      dualStage y k.castSucc - (A k).transpose.toEuclideanLin (dualStage y k.succ) := by
  ext jc; rw [primalState_ofLp]; simp only [WithLp.ofLp_sub, Pi.sub_apply]
  change ((dynamicsJacobian A B).transpose.mulVec y.ofLp) (Sum.inl (k.castSucc, jc)) =
    (dualStage y k.castSucc).ofLp jc - ((A k).transpose.mulVec (dualStage y k.succ).ofLp) jc
  have hne : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.sum_eq_zero (fun kr hkr ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have h1 : kr ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hkr).2).1
      have h2 : k.val + 1 ≠ kr.val := fun heq ↦
        (Finset.mem_erase.mp hkr).1 (Fin.ext (by simpa using heq.symm))
      simp [Matrix.transpose_apply, h1, h2]), add_zero,
    show (∑ jr : Fin n_x, (dynamicsJacobian A B).transpose (Sum.inl (k.castSucc, jc))
        (k.castSucc, jr) * y.ofLp (k.castSucc, jr)) = (dualStage y k.castSucc).ofLp jc by
      rw [Finset.sum_eq_single jc] <;>
        simp (config := { contextual := true }) [Matrix.transpose_apply],
    show (∑ jr : Fin n_x, (dynamicsJacobian A B).transpose (Sum.inl (k.castSucc, jc))
        (k.succ, jr) * y.ofLp (k.succ, jr)) = -((A k).transpose.mulVec (dualStage y k.succ).ofLp) jc
      by rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
         exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.transpose_apply, hne]]; ring

theorem primalCtrl_dynamicsJacobian_transpose
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (y : EuclideanSpace ℝ (DualIdx L n_x)) (k : Fin L) :
    primalCtrl ((dynamicsJacobian A B).transpose.toEuclideanLin y) k =
      -((B k).transpose.toEuclideanLin (dualStage y k.succ)) := by
  ext jc; rw [primalCtrl_ofLp]; simp only [WithLp.ofLp_neg, Pi.neg_apply]
  change ((dynamicsJacobian A B).transpose.mulVec y.ofLp) (Sum.inr (k, jc)) =
    -((B k).transpose.mulVec (dualStage y k.succ).ofLp) jc
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k.succ
    (fun kr _ hkr ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hne : k.val + 1 ≠ kr.val := fun heq ↦ hkr (Fin.ext (by simpa using heq.symm))
      simp [Matrix.transpose_apply, hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.transpose_apply]

theorem stagePrimal_blockDiagHessian
    (B : StageHessianBlocks L n_x n_u) (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) (k : Fin L) :
    stagePrimal ((blockDiagHessian B).toEuclideanLin v) k =
      (B.stage k).toEuclideanLin (stagePrimal v k) := by
  ext c; rcases c with jr | jr
  · simp only [stagePrimal_ofLp_inl, primalState_ofLp]
    change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inl (k.castSucc, jr)) =
      ((B.stage k).mulVec (stagePrimal v k).ofLp) (Sum.inl jr)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single k.castSucc (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hkc.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · rw [Finset.sum_eq_single k (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hne : k.val ≠ kc.val := fun heq ↦ hkc (Fin.ext heq.symm); simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · simp only [stagePrimal_ofLp_inr, primalCtrl_ofLp]
    change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inr (k, jr)) =
      ((B.stage k).mulVec (stagePrimal v k).ofLp) (Sum.inr jr)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single k.castSucc (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hne : k.val ≠ kc.val := fun heq ↦ hkc (Fin.ext heq.symm); simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · rw [Finset.sum_eq_single k (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hkc.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem primalState_blockDiagHessian_last
    (B : StageHessianBlocks L n_x n_u) (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) :
    primalState ((blockDiagHessian B).toEuclideanLin v) (Fin.last L) =
      B.term.toEuclideanLin (primalState v (Fin.last L)) := by
  ext jr; rw [primalState_ofLp]
  change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inl (Fin.last L, jr)) =
    (B.term.mulVec (primalState v (Fin.last L)).ofLp) jr
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (Fin.last L) (fun kc _ hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [hkc.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_zero (fun kc _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hne : L ≠ kc.val := Nat.ne_of_gt kc.isLt; simp [hne]), add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

theorem inner_blockDiagHessian_eq
    (B : StageHessianBlocks L n_x n_u) (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) :
    ⟪v, (blockDiagHessian B).toEuclideanLin v⟫_ℝ =
      (∑ k : Fin L, ⟪stagePrimal v k, (B.stage k).toEuclideanLin (stagePrimal v k)⟫_ℝ) +
        ⟪primalState v (Fin.last L), B.term.toEuclideanLin (primalState v (Fin.last L))⟫_ℝ := by
  rw [inner_primal, Fin.sum_univ_castSucc, ← primalState_blockDiagHessian_last B v]
  have hstage : ∀ k : Fin L,
      ⟪stagePrimal v k, (B.stage k).toEuclideanLin (stagePrimal v k)⟫_ℝ =
        ⟪primalState v k.castSucc,
          primalState ((blockDiagHessian B).toEuclideanLin v) k.castSucc⟫_ℝ +
        ⟪primalCtrl v k, primalCtrl ((blockDiagHessian B).toEuclideanLin v) k⟫_ℝ := fun k ↦ by
    rw [← stagePrimal_blockDiagHessian B v k]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type, stagePrimal_ofLp_inl, stagePrimal_ofLp_inr]
  simp_rw [hstage, Finset.sum_add_distrib]; ring

theorem l2_opNorm_topLeft_stage_le
    (S : Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    ‖Matrix.of (fun r c : Fin n_x ↦ S (Sum.inl r) (Sum.inl c))‖ ≤ ‖S‖ := by
  let Q : Matrix (Fin n_x) (Fin n_x) ℝ := Matrix.of fun r c ↦ S (Sum.inl r) (Sum.inl c)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  change ‖Q.toEuclideanLin x‖ ≤ ‖S‖ * ‖x‖
  let z : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hz : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hQ : ‖Q.toEuclideanLin x‖ ≤ ‖S.toEuclideanLin z‖ := (sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hm : ∀ r : Fin n_x, (Q.toEuclideanLin x).ofLp r = (S.toEuclideanLin z).ofLp (Sum.inl r) :=
      fun r ↦ by change (Q.mulVec x.ofLp) r = (S.mulVec z.ofLp) (Sum.inl r); simp [Q, z,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp_rw [hm]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin n_u) _ ↦
      sq_nonneg ‖(S.toEuclideanLin z).ofLp (Sum.inr j)‖])
  exact hQ.trans ((norm_toEuclideanLin_le S z).trans_eq (by rw [hz]))

theorem l2_opNorm_localStageTerm_le {N M : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) {μ Υ_U : ℝ} (hμ : 0 ≤ μ)
    (B : StageHessianBlocks N n_x n_u)
    (hS : ∀ k : Fin N, ‖B.stage k‖ ≤ Υ_U) (hT : ‖B.term‖ ≤ Υ_U) :
    ‖(localStageHessianBlocks P i b μ B).term‖ ≤ Υ_U + μ := by
  rw [localStageHessianBlocks_term]
  split_ifs with hlt
  · refine (norm_add_le _ _).trans (add_le_add ((l2_opNorm_topLeft_stage_le _).trans (hS _)) ?_)
    rw [norm_smul, Real.norm_of_nonneg hμ]; nlinarith [l2_opNorm_one_le (m := Fin n_x)]
  · linarith

end Helpers

/-! ### 1. Uniform Jacobian Conditioning (naFOTD Lemma 4.1) -/

section UniformJacobianConditioning

/-- Explicit horizon-independent positive lower bound on the smallest row singular value of
`dynamicsJacobian A B` under uniform controllability `(γ_C, t_C)` and uniform boundedness `Υ_U`. -/
noncomputable def sigmaMinLower (γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) : ℝ :=
  Real.sqrt (γ_C / (6 * (t_C : ℝ) ^ 2 * ((t_C : ℝ) + 1) * Υ_U ^ (4 * t_C)))

theorem sigmaMinLower_def (γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    sigmaMinLower γ_C t_C Υ_U =
      Real.sqrt (γ_C / (6 * (t_C : ℝ) ^ 2 * ((t_C : ℝ) + 1) * Υ_U ^ (4 * t_C))) := by rfl

theorem sigmaMinLower_pos {γ_C Υ_U : ℝ} {t_C : ℕ}
    (hγ : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) : 0 < sigmaMinLower γ_C t_C Υ_U := by
  rw [sigmaMinLower_def]
  have htR : (0 : ℝ) < (t_C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΥ_pos : 0 < Υ_U := by linarith
  exact Real.sqrt_pos.mpr (by positivity)

private lemma stateTrans_dual_telescope {L n_x n_u : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (y : EuclideanSpace ℝ (DualIdx L n_x)) (s d : ℕ) (hsd : s + d ≤ L) :
    dualStage y ⟨s, by omega⟩ =
      (∑ j : Fin d, (stateTrans A s j.val).transpose.toEuclideanLin
        (primalState ((dynamicsJacobian A B).transpose.toEuclideanLin y) ⟨s + j.val, by omega⟩)) +
      (stateTrans A s d).transpose.toEuclideanLin (dualStage y ⟨s + d, by omega⟩) := by
  induction d with
  | zero => simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, add_assoc]
    have hlt : s + d < L := by omega
    let k : Fin L := ⟨s + d, hlt⟩
    have hy_eq : dualStage y ⟨s + d, by omega⟩ =
        primalState ((dynamicsJacobian A B).transpose.toEuclideanLin y) ⟨s + d, by omega⟩ +
          (A k).transpose.toEuclideanLin (dualStage y ⟨s + (d + 1), by omega⟩) := by
      have hc1 : (⟨s + d, by omega⟩ : Fin (L + 1)) = k.castSucc := Fin.ext rfl
      have hc2 : (⟨s + (d + 1), by omega⟩ : Fin (L + 1)) = k.succ := Fin.ext (by simp [k]; omega)
      rw [hc1, hc2, primalState_dynamicsJacobian_transpose_castSucc A B y k]; abel
    rw [ih (by omega), hy_eq, map_add]; congr 2
    rw [stateTrans_succ_of_lt A hlt, Matrix.transpose_mul]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, k]

private lemma sq_sum_fin_state_le_window {L n_x n_u : ℕ}
    (r : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) {m : Fin (L + 1)} {t_C s d : ℕ}
    (hd : d ≤ t_C) (hlo : m.val ≤ s) (hhi : s + d ≤ m.val + t_C + 1) (hL : s + d ≤ L + 1) :
    (∑ l : Fin d, ‖primalState r ⟨s + l.val, by omega⟩‖) ^ 2 ≤
      (t_C : ℝ) * ∑ p : Fin (L + 1),
        if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalState r p‖ ^ 2 else 0 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun l : Fin d ↦ ‖primalState r ⟨s + l.val, by omega⟩‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans (mul_le_mul (Nat.cast_le.mpr hd) ?_
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  let emb : Fin d → Fin (L + 1) := fun l ↦ ⟨s + l.val, by omega⟩
  have hinj : Function.Injective emb := fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [emb] at this; omega)
  calc ∑ l : Fin d, ‖primalState r (emb l)‖ ^ 2
      = ∑ p ∈ Finset.univ.image emb,
          if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalState r p‖ ^ 2 else 0 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        exact Finset.sum_congr rfl fun l _ ↦ by
          have hc : m.val ≤ (emb l).val ∧ (emb l).val ≤ m.val + t_C := by dsimp [emb]; omega
          simp [hc]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun p ↦ by split_ifs <;> positivity

private lemma norm_sum_stateTrans_transpose_le {L n_x n_u : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) {Υ_U : ℝ} (hΥ : 1 ≤ Υ_U)
    (hA : ∀ k : Fin L, ‖A k‖ ≤ Υ_U) (r : EuclideanSpace ℝ (PrimalIdx L n_x n_u))
    {s d t_C : ℕ} (hd : d ≤ t_C) (hL : s + d ≤ L + 1) (hstep : ∀ l : Fin d, s + l.val ≤ L) :
    ‖∑ l : Fin d, (stateTrans A s l.val).transpose.toEuclideanLin
        (primalState r ⟨s + l.val, by omega⟩)‖ ≤
      Υ_U ^ t_C * ∑ l : Fin d, ‖primalState r ⟨s + l.val, by omega⟩‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  calc _ ≤ ‖(stateTrans A s l.val).transpose‖ * ‖primalState r ⟨s + l.val, by omega⟩‖ :=
        norm_toEuclideanLin_le _ _
    _ ≤ Υ_U ^ l.val * ‖primalState r ⟨s + l.val, by omega⟩‖ := by
        rw [l2_opNorm_transpose_eq]
        exact mul_le_mul_of_nonneg_right (norm_stateTrans_le A hΥ hA (hstep l)) (norm_nonneg _)
    _ ≤ Υ_U ^ t_C * ‖primalState r ⟨s + l.val, by omega⟩‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΥ (by omega)) (norm_nonneg _)

/-- Uniform horizon-independent lower bound on `(dynamicsJacobian A B).minRowSingularValue`
(naFOTD Lemma 4.1). -/
theorem sigmaMinLower_le_dynamicsJacobian {L n_x n_u : ℕ} [NeZero n_x]
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    {γ_C Υ_U : ℝ} {t_C : ℕ}
    (hγ0 : 0 < γ_C) (hγ1 : γ_C ≤ 1) (ht1 : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U)
    (hAB : ∀ k : Fin L, ‖A k‖ ≤ Υ_U ∧ ‖B k‖ ≤ Υ_U)
    (hCtrl : ∀ (k : ℕ) (hk : k + t_C ≤ L),
      ∃ (t : ℕ) (_ : 1 ≤ t) (ht2 : t ≤ t_C), ∀ y : EuclideanSpace ℝ (Fin n_x),
        γ_C * ‖y‖ ^ 2 ≤ ⟪y, (controllabilityMatrix A B k t (by omega) *
          (controllabilityMatrix A B k t (by omega)).transpose).toEuclideanLin y⟫_ℝ) :
    sigmaMinLower γ_C t_C Υ_U ≤ (dynamicsJacobian A B).minRowSingularValue := by
  have hσ_pos := sigmaMinLower_pos hγ0 ht1 hΥ
  have hΥ1 : 1 ≤ Υ_U := by linarith
  have htR : (1 : ℝ) ≤ (t_C : ℝ) := Nat.one_le_cast.mpr ht1
  have hΥ_pos : 0 < Υ_U := by linarith
  refine Matrix.le_minRowSingularValue_of_forall hσ_pos.le fun y ↦ ?_
  set r := (dynamicsJacobian A B).transpose.toEuclideanLin y
  set C_step : ℝ := 6 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C
  have hC_pos : 0 < C_step := by positivity
  have hpow2 : (Υ_U ^ t_C) ^ 2 = Υ_U ^ (2 * t_C) := by rw [← pow_mul, mul_comm]
  have hpow4 : Υ_U ^ (2 * t_C) * Υ_U ^ (2 * t_C) = Υ_U ^ (4 * t_C) := by
    rw [← pow_add]; congr 1; omega
  have hmono_coeff : (t_C : ℝ) * Υ_U ^ (2 * t_C) ≤ (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C := by
    rw [le_div_iff₀ hγ0]
    have h1 : (t_C : ℝ) * Υ_U ^ (2 * t_C) ≤ (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) :=
      mul_le_mul (by nlinarith) (pow_le_pow_right₀ hΥ1 (by omega)) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hγ1 (show 0 ≤ (t_C : ℝ) * Υ_U ^ (2 * t_C) by positivity)
    linarith
  have hstage_bound : ∀ m : Fin (L + 1),
      ‖dualStage y m‖ ^ 2 ≤ C_step * ((∑ p : Fin (L + 1),
          if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalState r p‖ ^ 2 else 0) +
        ∑ p : Fin L,
          if m.val ≤ p.val ∧ p.val < m.val + t_C then ‖primalCtrl r p‖ ^ 2 else 0) := by
    intro m
    set S_x : ℝ := ∑ p : Fin (L + 1),
      if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalState r p‖ ^ 2 else 0
    set S_u : ℝ := ∑ p : Fin L,
      if m.val ≤ p.val ∧ p.val < m.val + t_C then ‖primalCtrl r p‖ ^ 2 else 0
    have hSx_nn : 0 ≤ S_x := Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
    have hSu_nn : 0 ≤ S_u := Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity
    by_cases hwin : m.val + t_C ≤ L
    · obtain ⟨t, ht_ge, ht_le, hctrl_m⟩ := hCtrl m.val hwin
      let Ξ := controllabilityMatrix A B m.val t (by omega)
      let y_end : EuclideanSpace ℝ (Fin n_x) := dualStage y ⟨m.val + t, by omega⟩
      have hgram_sq : γ_C * ‖y_end‖ ^ 2 ≤ ‖Ξ.transpose.toEuclideanLin y_end‖ ^ 2 := by
        have h2 : ‖Ξ.transpose.toEuclideanLin y_end‖ ^ 2 =
            ⟪y_end, (Ξ * Ξ.transpose).toEuclideanLin y_end⟫_ℝ := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            dotProduct_comm]
          have hdot : ∑ i, ‖(Ξ.transpose.toEuclideanLin y_end).ofLp i‖ ^ 2 =
              (Ξ.transpose.mulVec y_end.ofLp) ⬝ᵥ (Ξ.transpose.mulVec y_end.ofLp) := by
            simp [dotProduct, Real.norm_eq_abs, sq]
          rw [hdot]
          change (Ξ.transpose.mulVec y_end.ofLp) ⬝ᵥ (Ξ.transpose.mulVec y_end.ofLp) =
            y_end.ofLp ⬝ᵥ ((Ξ * Ξ.transpose).mulVec y_end.ofLp)
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose, dotProduct_comm]
        exact h2 ▸ hctrl_m y_end
      have hblock_norm : ∀ j : Fin t,
          (∑ c : Fin n_u, ‖(Ξ.transpose.toEuclideanLin y_end).ofLp (j, c)‖ ^ 2) ≤
            2 * ‖primalCtrl r ⟨m.val + t - 1 - j.val, by omega⟩‖ ^ 2 +
            2 * (t_C : ℝ) * Υ_U ^ (2 * t_C) * S_x := by
        intro j
        set s := m.val + t - j.val
        let bvec : EuclideanSpace ℝ (Fin n_u) :=
          WithLp.toLp 2 fun c ↦ (Ξ.transpose.toEuclideanLin y_end).ofLp (j, c)
        have hb_eq : bvec = (B ⟨s - 1, by omega⟩).transpose.toEuclideanLin
            ((stateTrans A s j.val).transpose.toEuclideanLin y_end) := by
          ext c
          change (Ξ.transpose.mulVec y_end.ofLp) (j, c) = ((B ⟨s - 1, by omega⟩).transpose.mulVec
            ((stateTrans A s j.val).transpose.mulVec y_end.ofLp)) c
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mulVec, Matrix.mulVec,
            dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply, Ξ, controllabilityMatrix_apply, s]
          have hidx : (⟨m.val + t - 1 - j.val, by omega⟩ : Fin L) =
              ⟨m.val + t - j.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
        have htele := stateTrans_dual_telescope A B y s j.val (by omega)
        rw [show dualStage y ⟨s + j.val, by omega⟩ = y_end by
          congr 1; ext; simp [s]; omega] at htele
        have hBu : (B ⟨s - 1, by omega⟩).transpose.toEuclideanLin (dualStage y ⟨s, by omega⟩) =
            -primalCtrl r ⟨s - 1, by omega⟩ := by
          have hpc := primalCtrl_dynamicsJacobian_transpose A B y ⟨s - 1, by omega⟩
          rw [show (⟨s - 1, by omega⟩ : Fin L).succ = ⟨s, by omega⟩ by ext; simp [s]; omega] at hpc
          change _ =
            -primalCtrl ((dynamicsJacobian A B).transpose.toEuclideanLin y) ⟨s - 1, by omega⟩
          rw [hpc, neg_neg]
        have hb_le : ‖bvec‖ ≤ ‖primalCtrl r ⟨s - 1, by omega⟩‖ +
            Υ_U ^ t_C * ∑ l : Fin j.val, ‖primalState r ⟨s + l.val, by omega⟩‖ := by
          have hst : (stateTrans A s j.val).transpose.toEuclideanLin y_end =
              dualStage y ⟨s, by omega⟩ - ∑ l : Fin j.val,
                (stateTrans A s l.val).transpose.toEuclideanLin
                  (primalState r ⟨s + l.val, by omega⟩) := by rw [htele]; abel
          rw [hb_eq, hst, map_sub, hBu]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]; refine add_le_add le_rfl ?_
          calc _ ≤ ‖(B ⟨s - 1, by omega⟩).transpose‖ *
                ‖∑ l : Fin j.val, (stateTrans A s l.val).transpose.toEuclideanLin
                  (primalState r ⟨s + l.val, by omega⟩)‖ := norm_toEuclideanLin_le _ _
            _ ≤ Υ_U * (Υ_U ^ (t_C - 1) *
                  ∑ l : Fin j.val, ‖primalState r ⟨s + l.val, by omega⟩‖) := by
                rw [l2_opNorm_transpose_eq]
                exact mul_le_mul (hAB _).2 (norm_sum_stateTrans_transpose_le A hΥ1
                  (fun k ↦ (hAB k).1) r (by omega) (by omega) (fun l ↦ by omega))
                  (norm_nonneg _) (by positivity)
            _ = _ := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ht1]
        have hsum_sq := sq_sum_fin_state_le_window r (m := m) (t_C := t_C) (s := s) (d := j.val)
          (by omega) (by omega) (by omega) (by omega)
        rw [show ∑ c : Fin n_u, ‖(Ξ.transpose.toEuclideanLin y_end).ofLp (j, c)‖ ^ 2 = ‖bvec‖ ^ 2 by
              simp [bvec, EuclideanSpace.norm_sq_eq],
            show (⟨m.val + t - 1 - j.val, by omega⟩ : Fin L) = ⟨s - 1, by omega⟩ by
              ext; simp [s]; omega]
        have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb_le
        have hsq2 : (‖primalCtrl r ⟨s - 1, by omega⟩‖ +
            Υ_U ^ t_C * ∑ l : Fin j.val, ‖primalState r ⟨s + l.val, by omega⟩‖) ^ 2 ≤
            2 * ‖primalCtrl r ⟨s - 1, by omega⟩‖ ^ 2 +
            2 * Υ_U ^ (2 * t_C) * (∑ l : Fin j.val, ‖primalState r ⟨s + l.val, by omega⟩‖) ^ 2 := by
          rw [← hpow2]
          nlinarith [sq_nonneg (‖primalCtrl r ⟨s - 1, by omega⟩‖ -
            Υ_U ^ t_C * ∑ l : Fin j.val, ‖primalState r ⟨s + l.val, by omega⟩‖)]
        have h3 := mul_le_mul_of_nonneg_left hsum_sq (show 0 ≤ 2 * Υ_U ^ (2 * t_C) by positivity)
        have hring : 2 * Υ_U ^ (2 * t_C) * ((t_C : ℝ) * S_x) =
            2 * (t_C : ℝ) * Υ_U ^ (2 * t_C) * S_x := by ring
        linarith
      have hΞ_norm_sq : ‖Ξ.transpose.toEuclideanLin y_end‖ ^ 2 ≤
          2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) * (S_x + S_u) := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ j : Fin t, ∑ c : Fin n_u, ‖(Ξ.transpose.toEuclideanLin y_end).ofLp (j, c)‖ ^ 2
            ≤ 2 * (∑ j : Fin t, ‖primalCtrl r ⟨m.val + t - 1 - j.val, by omega⟩‖ ^ 2) +
              (t : ℝ) * (2 * (t_C : ℝ) * Υ_U ^ (2 * t_C) * S_x) := by
              refine (Finset.sum_le_sum fun j _ ↦ hblock_norm j).trans_eq ?_
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 2 * S_u + 2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) * S_x := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) ?_
              · let emb : Fin t → Fin L := fun j ↦ ⟨m.val + t - 1 - j.val, by omega⟩
                have hinj : Function.Injective emb := fun a b h ↦ Fin.ext (by
                  have := congrArg Fin.val h; dsimp [emb] at this; omega)
                calc ∑ j : Fin t, ‖primalCtrl r (emb j)‖ ^ 2
                    = ∑ p ∈ Finset.univ.image emb,
                        if m.val ≤ p.val ∧ p.val < m.val + t_C then
                          ‖primalCtrl r p‖ ^ 2 else 0 := by
                      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
                      exact Finset.sum_congr rfl fun j _ ↦ by
                        have hc : m.val ≤ (emb j).val ∧ (emb j).val < m.val + t_C := by
                          dsimp [emb]; omega
                        simp [hc]
                  _ ≤ S_u := Finset.sum_le_univ_sum_of_nonneg fun p ↦ by split_ifs <;> positivity
              · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_le) (by positivity)).trans_eq
                  (by ring)
          _ ≤ _ := by
              have h1 : (1 : ℝ) ≤ (t_C : ℝ) ^ 2 := by nlinarith
              have h2 : (1 : ℝ) ≤ Υ_U ^ (2 * t_C) := one_le_pow₀ hΥ1
              have h12 : (1 : ℝ) ≤ (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_right h12 hSu_nn]
      have hy_end_sq : ‖y_end‖ ^ 2 ≤
          (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) / γ_C) * (S_x + S_u) := by
        rw [show (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) / γ_C) * (S_x + S_u) =
            (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) * (S_x + S_u)) / γ_C by ring, le_div_iff₀ hγ0]
        linarith
      have htele_m := stateTrans_dual_telescope A B y m.val t (by omega)
      rw [show (⟨m.val, by omega⟩ : Fin (L + 1)) = m from Fin.ext rfl] at htele_m
      have hym_le : ‖dualStage y m‖ ≤
          Υ_U ^ t_C * (∑ l : Fin t, ‖primalState r ⟨m.val + l.val, by omega⟩‖) +
          Υ_U ^ t_C * ‖y_end‖ := by
        rw [htele_m]
        refine (norm_add_le _ _).trans (add_le_add
          (norm_sum_stateTrans_transpose_le A hΥ1 (fun k ↦ (hAB k).1) r ht_le (by omega)
            (fun l ↦ by omega)) ?_)
        calc _ ≤ ‖(stateTrans A m.val t).transpose‖ * ‖y_end‖ := norm_toEuclideanLin_le _ _
          _ ≤ Υ_U ^ t_C * ‖y_end‖ := by
              rw [l2_opNorm_transpose_eq]
              exact mul_le_mul_of_nonneg_right
                ((norm_stateTrans_le A hΥ1 (fun k ↦ (hAB k).1) (by omega)).trans
                  (pow_le_pow_right₀ hΥ1 ht_le)) (norm_nonneg _)
      have hsum_rx := sq_sum_fin_state_le_window r (m := m) (t_C := t_C) (s := m.val) (d := t)
        ht_le le_rfl (by omega) (by omega)
      have hsq_m : ‖dualStage y m‖ ^ 2 ≤
          2 * Υ_U ^ (2 * t_C) * ((t_C : ℝ) * S_x) + 2 * Υ_U ^ (2 * t_C) * ‖y_end‖ ^ 2 := by
        have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hym_le
        have h2 : (Υ_U ^ t_C * (∑ l : Fin t, ‖primalState r ⟨m.val + l.val, by omega⟩‖) +
            Υ_U ^ t_C * ‖y_end‖) ^ 2 ≤
            2 * Υ_U ^ (2 * t_C) * (∑ l : Fin t, ‖primalState r ⟨m.val + l.val, by omega⟩‖) ^ 2 +
            2 * Υ_U ^ (2 * t_C) * ‖y_end‖ ^ 2 := by
          rw [← hpow2]
          nlinarith [sq_nonneg (Υ_U ^ t_C *
            (∑ l : Fin t, ‖primalState r ⟨m.val + l.val, by omega⟩‖) - Υ_U ^ t_C * ‖y_end‖)]
        have h3 := mul_le_mul_of_nonneg_left hsum_rx (show 0 ≤ 2 * Υ_U ^ (2 * t_C) by positivity)
        linarith
      have h4 : 2 * Υ_U ^ (2 * t_C) * ‖y_end‖ ^ 2 ≤
          (4 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * (S_x + S_u) :=
        (mul_le_mul_of_nonneg_left hy_end_sq (by positivity)).trans_eq (by
          calc 2 * Υ_U ^ (2 * t_C) * ((2 * (t_C : ℝ) ^ 2 * Υ_U ^ (2 * t_C) / γ_C) * (S_x + S_u))
              = (4 * (t_C : ℝ) ^ 2 * (Υ_U ^ (2 * t_C) * Υ_U ^ (2 * t_C)) / γ_C) * (S_x + S_u) := by
                ring
            _ = _ := by rw [hpow4])
      have h5 : 2 * Υ_U ^ (2 * t_C) * ((t_C : ℝ) * S_x) ≤
          (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * (S_x + S_u) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmono_coeff zero_le_two) hSx_nn
        have hm2 := mul_le_mul_of_nonneg_left (show S_x ≤ S_x + S_u by linarith)
          (show 0 ≤ 2 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C by positivity)
        have hr1 : 2 * Υ_U ^ (2 * t_C) * ((t_C : ℝ) * S_x) =
            2 * ((t_C : ℝ) * Υ_U ^ (2 * t_C)) * S_x := by ring
        have hr2 : 2 * ((t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * S_x =
            (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * S_x := by ring
        linarith
      have hsum_c : (2 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * (S_x + S_u) +
          (4 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) * (S_x + S_u) = C_step * (S_x + S_u) := by
        dsimp only [C_step]; ring
      linarith
    · push Not at hwin
      set d := L - m.val
      have htele := stateTrans_dual_telescope A B y m.val d (by omega)
      have hlast : (⟨m.val + d, by omega⟩ : Fin (L + 1)) = Fin.last L :=
        Fin.ext (by simp [d]; omega)
      rw [show (⟨m.val, by omega⟩ : Fin (L + 1)) = m from Fin.ext rfl, hlast,
        ← primalState_dynamicsJacobian_transpose_last A B y] at htele
      have hym_le : ‖dualStage y m‖ ≤
          Υ_U ^ t_C * ∑ l : Fin (d + 1), ‖primalState r ⟨m.val + l.val, by omega⟩‖ := by
        have hcomb : dualStage y m = ∑ l : Fin (d + 1),
            (stateTrans A m.val l.val).transpose.toEuclideanLin
              (primalState r ⟨m.val + l.val, by omega⟩) := by
          rw [Fin.sum_univ_castSucc, htele]; congr 2; exact congrArg (primalState r) hlast.symm
        rw [hcomb]
        exact norm_sum_stateTrans_transpose_le A hΥ1 (fun k ↦ (hAB k).1) r
          (by omega) (by omega) (fun l ↦ by omega)
      have hsum_rx := sq_sum_fin_state_le_window r (m := m) (t_C := t_C) (s := m.val) (d := d + 1)
        (by omega) le_rfl (by omega) (by omega)
      have hcoeff : (t_C : ℝ) * Υ_U ^ (2 * t_C) ≤ C_step := hmono_coeff.trans (by
        dsimp only [C_step]
        have hnn : 0 ≤ (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C := by positivity
        have heq : 6 * (t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C =
            6 * ((t_C : ℝ) ^ 2 * Υ_U ^ (4 * t_C) / γ_C) := by ring
        linarith)
      calc ‖dualStage y m‖ ^ 2
          ≤ Υ_U ^ (2 * t_C) *
              (∑ l : Fin (d + 1), ‖primalState r ⟨m.val + l.val, by omega⟩‖) ^ 2 := by
            rw [← hpow2, ← mul_pow]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hym_le
        _ ≤ ((t_C : ℝ) * Υ_U ^ (2 * t_C)) * S_x := by
            have := mul_le_mul_of_nonneg_left hsum_rx (show 0 ≤ Υ_U ^ (2 * t_C) by positivity)
            linarith [show Υ_U ^ (2 * t_C) * ((t_C : ℝ) * S_x) =
              ((t_C : ℝ) * Υ_U ^ (2 * t_C)) * S_x by ring]
        _ ≤ C_step * (S_x + S_u) :=
            (mul_le_mul_of_nonneg_right hcoeff hSx_nn).trans
              (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le)
  have hcount : ∀ pv : ℕ,
      ((Finset.univ.filter fun m : Fin (L + 1) ↦ m.val ≤ pv ∧ pv ≤ m.val + t_C).card : ℝ) ≤
        (t_C : ℝ) + 1 := fun pv ↦ by
    have hsub : (Finset.univ.filter fun m : Fin (L + 1) ↦ m.val ≤ pv ∧ pv ≤ m.val + t_C).image
        Fin.val ⊆ Finset.Icc (pv - t_C) pv := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      have := (Finset.mem_filter.mp hm).2; rw [Finset.mem_Icc]; omega
    exact_mod_cast ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)))
  have hy_sq : ‖y‖ ^ 2 ≤ C_step * ((t_C : ℝ) + 1) * ‖r‖ ^ 2 := by
    rw [norm_sq_dual]
    calc ∑ m : Fin (L + 1), ‖dualStage y m‖ ^ 2
        ≤ C_step * ((∑ p : Fin (L + 1), ∑ m : Fin (L + 1),
              if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalState r p‖ ^ 2 else 0) +
            (∑ p : Fin L, ∑ m : Fin (L + 1),
              if m.val ≤ p.val ∧ p.val < m.val + t_C then ‖primalCtrl r p‖ ^ 2 else 0)) := by
          refine (Finset.sum_le_sum fun m _ ↦ hstage_bound m).trans_eq ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          exact congrArg (C_step * ·) (congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm)
      _ ≤ C_step * ((∑ p : Fin (L + 1), ((t_C : ℝ) + 1) * ‖primalState r p‖ ^ 2) +
            ∑ p : Fin L, ((t_C : ℝ) + 1) * ‖primalCtrl r p‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_pos.le
          · refine Finset.sum_le_sum fun p _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcount p.val) (sq_nonneg _)
          · refine Finset.sum_le_sum fun p _ ↦ ?_
            calc (∑ m : Fin (L + 1),
                    if m.val ≤ p.val ∧ p.val < m.val + t_C then ‖primalCtrl r p‖ ^ 2 else 0)
                ≤ ∑ m : Fin (L + 1),
                    if m.val ≤ p.val ∧ p.val ≤ m.val + t_C then ‖primalCtrl r p‖ ^ 2 else 0 :=
                  Finset.sum_le_sum fun m _ ↦ by
                    split_ifs <;> first | exact le_rfl | exact sq_nonneg _ | omega
              _ ≤ ((t_C : ℝ) + 1) * ‖primalCtrl r p‖ ^ 2 := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hcount p.val) (sq_nonneg _)
      _ = C_step * ((t_C : ℝ) + 1) * ‖r‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← norm_sq_primal]; ring
  refine (sq_le_sq₀ (mul_nonneg hσ_pos.le (norm_nonneg y)) (norm_nonneg r)).mp ?_
  rw [mul_pow, sigmaMinLower_def, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hy_sq hγ0.le
  rw [show C_step * ((t_C : ℝ) + 1) =
    (6 * (t_C : ℝ) ^ 2 * ((t_C : ℝ) + 1) * Υ_U ^ (4 * t_C)) / γ_C by dsimp only [C_step]; ring,
    ← mul_assoc, mul_div_cancel₀ _ hγ0.ne'] at hmul
  linarith

/-- Uniform lower bound on `(ocp.constraintJac (kktPrimal (w τ))).minRowSingularValue`
(naFOTD Lemma 4.1). -/
theorem sigmaMinLower_le_constraintJac {N n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_C Υ_U : ℝ} {t_C : ℕ}
    (hCtrl : UniformControllability ocp w γ_C t_C) (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    sigmaMinLower γ_C t_C Υ_U ≤ (ocp.constraintJac (kktPrimal (w τ))).minRowSingularValue := by
  rw [ocp.constraintJac_eq_dynamicsJacobian hDyn]
  obtain ⟨hγ0, hγ1, ht1, _, hC⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  exact sigmaMinLower_le_dynamicsJacobian _ _ hγ0 hγ1 ht1 hΥ
    (fun k ↦ ⟨((hB τ).1 k).2.1, ((hB τ).1 k).2.2⟩) (fun k hk ↦ hC τ k hk)

/-- Uniform lower bound on `(localConstraintJac ocp P i b (kktPrimal (w τ))).minRowSingularValue`
(naFOTD Lemma 4.1). -/
theorem sigmaMinLower_le_localConstraintJac {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_C Υ_U : ℝ} {t_C : ℕ}
    (hCtrl : UniformControllability ocp w γ_C t_C) (hBdd : UniformBoundedness ocp w B Υ_U)
    (τ : ℕ) (i : Fin M) (b : ℕ) :
    sigmaMinLower γ_C t_C Υ_U ≤
      (localConstraintJac ocp P i b (kktPrimal (w τ))).minRowSingularValue := by
  rw [localConstraintJac_def]
  obtain ⟨hγ0, hγ1, ht1, _, hC⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hlen := P.windowStart_add_windowLen i b
  have hwe := P.windowEnd_le i b
  let m₁ := P.windowStart i b
  let Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ := fun k ↦
    ocp.stageA k (primalState (kktPrimal (w τ)) k.castSucc) (primalCtrl (kktPrimal (w τ)) k)
  let Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ := fun k ↦
    ocp.stageB k (primalState (kktPrimal (w τ)) k.castSucc) (primalCtrl (kktPrimal (w τ)) k)
  let Aloc : Fin (P.windowLen i b) → Matrix (Fin n_x) (Fin n_x) ℝ :=
    fun k ↦ Aglob ⟨m₁ + k.val, by omega⟩
  let Bloc : Fin (P.windowLen i b) → Matrix (Fin n_x) (Fin n_u) ℝ :=
    fun k ↦ Bglob ⟨m₁ + k.val, by omega⟩
  have hst_eq : ∀ a d : ℕ, a + d ≤ P.windowLen i b →
      stateTrans Aloc a d = stateTrans Aglob (m₁ + a) d := by
    intro a d had
    induction d with
    | zero => simp [stateTrans_zero]
    | succ d ih =>
      rw [stateTrans_succ_of_lt Aloc (by omega), stateTrans_succ_of_lt Aglob (by omega),
        ih (by omega)]
      congr 1; dsimp only [Aloc]
      exact congrArg Aglob (Fin.ext (by dsimp; omega))
  refine sigmaMinLower_le_dynamicsJacobian Aloc Bloc hγ0 hγ1 ht1 hΥ
    (fun k ↦ ⟨((hB τ).1 _).2.1, ((hB τ).1 _).2.2⟩) (fun k hk ↦ ?_)
  obtain ⟨t, ht_ge, ht_le, hctrl_k⟩ := hC τ (m₁ + k) (by omega)
  refine ⟨t, ht_ge, ht_le, fun y ↦ ?_⟩
  have hΞ_eq : controllabilityMatrix Aloc Bloc k t (by omega) =
      controllabilityMatrix Aglob Bglob (m₁ + k) t (by omega) := by
    ext r ⟨j, c⟩; simp only [controllabilityMatrix_apply]
    have hst := hst_eq (k + t - j.val) j.val (by omega)
    rw [show m₁ + (k + t - j.val) = m₁ + k + t - j.val by omega] at hst
    rw [hst]; dsimp only [Bloc]
    rw [show (⟨m₁ + (k + t - 1 - j.val), by omega⟩ : Fin N) =
      ⟨m₁ + k + t - 1 - j.val, by omega⟩ from Fin.ext (by dsimp; omega)]
  rw [hΞ_eq]; exact hctrl_k y

end UniformJacobianConditioning

end Papers.arxiv_2609_33206
