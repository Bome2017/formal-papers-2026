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

public import Papers.arxiv_2609_33206.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Second-Order Lagrangian Calculus, Augmented-Lagrangian Identities, and Operator-Norm Bounds

Block operator-norm bounds, second-order Lagrangian Hessian identities, exact augmented-Lagrangian
gradient/Hessian formulas, compact-domain Taylor bounds, and local Lipschitz estimates for
`arXiv:2609.33206`, Sections 2.1, 4.1, and 5.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator BigOperators ContDiff
open Filter Set Topology

namespace Papers.arxiv_2609_33206

/-! ### 1. Block-Matrix L2 Operator Norm Bounds -/

section BlockNormBounds

variable {N L n_x n_u : ℕ}

private lemma l2_opNorm_le_of_mul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ n, ‖M.toEuclideanLin v‖ ≤ C * ‖v‖) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  Matrix.l2_opNorm_mulVec M v

private lemma sq_norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {C : ℝ} (hM : ‖M‖ ≤ C) (u : EuclideanSpace ℝ n) :
    ‖M.toEuclideanLin u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
  have h := (norm_toEuclideanLin_le M u).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg u))
  nlinarith [norm_nonneg (M.toEuclideanLin u), norm_nonneg M, norm_nonneg u]

private lemma sum_prod_single {α β : Type*} [Fintype α] [Fintype β]
    (a₀ : α) (f : α → β → ℝ) (h0 : ∀ a ≠ a₀, ∀ b, f a b = 0) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, f a₀ b :=
  Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ h0 a ha b)
    (fun h ↦ (h (Finset.mem_univ a₀)).elim)

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
  ext i; change ((1 : Matrix ι ι ℝ).mulVec u.ofLp) i = u.ofLp i; simp

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; change ((A * B).mulVec v.ofLp) i = (A.mulVec (B.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_sub_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i; change ((A - B).mulVec v.ofLp) i = (A.mulVec v.ofLp) i - (B.mulVec v.ofLp) i
  rw [Matrix.sub_mulVec]; rfl

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma norm_sq_primal_eq_sum_stagePrimal (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ‖z‖ ^ 2 = (∑ k : Fin N, ‖stagePrimal z k‖ ^ 2) + ‖primalState z (Fin.last N)‖ ^ 2 := by
  rw [norm_sq_primal, Fin.sum_univ_castSucc]; simp_rw [norm_sq_stagePrimal, Finset.sum_add_distrib]
  ring

private lemma stagePrimal_blockDiagHessian_mul (B : StageHessianBlocks N n_x n_u)
    (v : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    stagePrimal ((blockDiagHessian B).toEuclideanLin v) k =
      (B.stage k).toEuclideanLin (stagePrimal v k) := by
  ext (jr | jr)
  · simp only [stagePrimal_ofLp_inl, primalState_ofLp]
    change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inl (k.castSucc, jr)) =
      ((B.stage k).mulVec (stagePrimal v k).ofLp) (Sum.inl jr)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · rw [sum_prod_single k.castSucc _ fun _ h _ ↦ by simp [h.symm]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [k.isLt]
    · rw [sum_prod_single k _ fun kc h _ ↦ by
        have hne : k.val ≠ kc.val := fun e ↦ h (Fin.ext e.symm); simp [hne]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · simp only [stagePrimal_ofLp_inr, primalCtrl_ofLp]
    change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inr (k, jr)) =
      ((B.stage k).mulVec (stagePrimal v k).ofLp) (Sum.inr jr)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]; congr 1
    · rw [sum_prod_single k.castSucc _ fun kc h _ ↦ by
        have hne : k.val ≠ kc.val := fun e ↦ h (Fin.ext (by simpa using e.symm)); simp [hne]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · rw [sum_prod_single k _ fun _ h _ ↦ by simp [h.symm]]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp

private lemma termState_blockDiagHessian_mul (B : StageHessianBlocks N n_x n_u)
    (v : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    primalState ((blockDiagHessian B).toEuclideanLin v) (Fin.last N) =
      B.term.toEuclideanLin (primalState v (Fin.last N)) := by
  ext jr; simp only [primalState_ofLp]
  change ((blockDiagHessian B).mulVec v.ofLp) (Sum.inl (Fin.last N, jr)) =
    (B.term.mulVec (primalState v (Fin.last N)).ofLp) jr
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [sum_prod_single (Fin.last N) _ fun _ h _ ↦ by simp [h.symm],
    Finset.sum_eq_zero fun kc _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hne : N ≠ kc.val := ne_of_gt kc.isLt; simp [hne], add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Operator-norm bound for `blockDiagHessian B` when every block has norm at most `C ≥ 0`. -/
theorem l2_opNorm_blockDiagHessian_le (B : StageHessianBlocks N n_x n_u) {C : ℝ} (hC : 0 ≤ C)
    (hstage : ∀ k : Fin N, ‖B.stage k‖ ≤ C) (hterm : ‖B.term‖ ≤ C) :
    ‖blockDiagHessian B‖ ≤ C := by
  refine l2_opNorm_le_of_mul_le (blockDiagHessian B) hC fun v ↦ ?_
  have hsq : ‖(blockDiagHessian B).toEuclideanLin v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [norm_sq_primal_eq_sum_stagePrimal]
    simp_rw [stagePrimal_blockDiagHessian_mul, termState_blockDiagHessian_mul]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      sq_norm_toEuclideanLin_le (hstage k) (stagePrimal v k)
    have ht := sq_norm_toEuclideanLin_le hterm (primalState v (Fin.last N))
    rw [← Finset.mul_sum] at hsum
    linarith [show C ^ 2 * ((∑ k : Fin N, ‖stagePrimal v k‖ ^ 2) +
      ‖primalState v (Fin.last N)‖ ^ 2) = (C * ‖v‖) ^ 2 by
      rw [← norm_sq_primal_eq_sum_stagePrimal]; ring]
  nlinarith [norm_nonneg ((blockDiagHessian B).toEuclideanLin v), mul_nonneg hC (norm_nonneg v)]

private lemma dualStage_dynamicsJacobian_mul
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) :
    dualStage ((dynamicsJacobian A B).toEuclideanLin v) 0 = primalState v 0 ∧
      ∀ k : Fin L,
        dualStage ((dynamicsJacobian A B).toEuclideanLin v) k.succ =
          primalState v k.succ - (A k).toEuclideanLin (primalState v k.castSucc) -
            (B k).toEuclideanLin (primalCtrl v k) := by
  refine ⟨by ext jr; simp only [dualStage_ofLp, primalState_ofLp]
             change ((dynamicsJacobian A B).mulVec v.ofLp) (0, jr) = v.ofLp (Sum.inl (0, jr))
             simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
             rw [sum_prod_single 0 _ fun _ h _ ↦ by simp [h.symm],
               Finset.sum_eq_single jr (fun _ _ h ↦ by simp [h.symm])
                 (fun h ↦ (h (Finset.mem_univ _)).elim),
               Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp]; simp,
          fun k ↦ ?_⟩
  ext jr; simp only [dualStage_ofLp, WithLp.ofLp_sub, Pi.sub_apply]
  change ((dynamicsJacobian A B).mulVec v.ofLp) (k.succ, jr) =
    (primalState v k.succ).ofLp jr - ((A k).mulVec (primalState v k.castSucc).ofLp) jr -
      ((B k).mulVec (primalCtrl v k).ofLp) jr
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hsplit : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h1 : (∑ kc : Fin (L + 1), ∑ jc : Fin n_x,
      dynamicsJacobian A B (k.succ, jr) (Sum.inl (kc, jc)) * v.ofLp (Sum.inl (kc, jc))) =
      (primalState v k.succ).ofLp jr -
        ∑ jc : Fin n_x, A k jr jc * (primalState v k.castSucc).ofLp jc := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsplit.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun kc hkc ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have h1' : k.succ ≠ kc := (Finset.mem_erase.mp (Finset.mem_erase.mp hkc).2).1.symm
        have h2' : kc.val ≠ k.val := fun e ↦
          (Finset.mem_erase.mp hkc).1 (Fin.ext (by simpa using e))
        simp [h1', h2'], add_zero,
      show (∑ jc, dynamicsJacobian A B (k.succ, jr) (Sum.inl (k.succ, jc)) *
          v.ofLp (Sum.inl (k.succ, jc))) = (primalState v k.succ).ofLp jr by
        rw [Finset.sum_eq_single jr (fun _ _ h ↦ by simp [h.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp,
      show (∑ jc, dynamicsJacobian A B (k.succ, jr) (Sum.inl (k.castSucc, jc)) *
          v.ofLp (Sum.inl (k.castSucc, jc))) =
          -(∑ jc, A k jr jc * (primalState v k.castSucc).ofLp jc) by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [hsplit]]; ring
  have h2 : (∑ kc : Fin L, ∑ jc : Fin n_u,
      dynamicsJacobian A B (k.succ, jr) (Sum.inr (kc, jc)) * v.ofLp (Sum.inr (kc, jc))) =
      -(∑ jc : Fin n_u, B k jr jc * (primalCtrl v k).ofLp jc) := by
    rw [sum_prod_single k _ fun kc h _ ↦ by
        have hne : kc.val ≠ k.val := fun e ↦ h (Fin.ext e); simp [hne], ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, h2]; ring

private lemma norm_dualOf_succ_le {m : ℕ}
    (M : Fin L → Matrix (Fin n_x) (Fin m) ℝ) (u : Fin L → EuclideanSpace ℝ (Fin m))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hM : ∀ k : Fin L, ‖M k‖ ≤ C)
    (hu : (∑ k : Fin L, ‖u k‖ ^ 2) ≤ R ^ 2) :
    ‖dualOf (Fin.cases (0 : EuclideanSpace ℝ (Fin n_x)) fun k ↦ (M k).toEuclideanLin (u k))‖ ≤
      C * R := by
  set y := dualOf (Fin.cases (0 : EuclideanSpace ℝ (Fin n_x)) fun k ↦ (M k).toEuclideanLin (u k))
  have hsq : ‖y‖ ^ 2 ≤ (C * R) ^ 2 := by
    rw [norm_sq_dual, Fin.sum_univ_succ]
    simp only [y, dualStage_dualOf, Fin.cases_zero, Fin.cases_succ, norm_zero, zero_pow two_ne_zero,
      zero_add]
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      sq_norm_toEuclideanLin_le (hM k) (u k)
    rw [← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg C), show C ^ 2 * R ^ 2 = (C * R) ^ 2 by ring]
  nlinarith [norm_nonneg y, mul_nonneg hC hR]

private lemma sum_primal_parts_le (v : EuclideanSpace ℝ (PrimalIdx L n_x n_u)) :
    (∑ k : Fin L, ‖primalState v k.castSucc‖ ^ 2) ≤ ‖v‖ ^ 2 ∧
      (∑ k : Fin L, ‖primalCtrl v k‖ ^ 2) ≤ ‖v‖ ^ 2 :=
  ⟨by rw [norm_sq_primal, Fin.sum_univ_castSucc]
      linarith [sq_nonneg ‖primalState v (Fin.last L)‖,
        Finset.sum_nonneg (s := Finset.univ) fun (k : Fin L) _ ↦ sq_nonneg ‖primalCtrl v k‖],
   by rw [norm_sq_primal]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (k : Fin (L + 1)) _ ↦
        sq_nonneg ‖primalState v k‖]⟩

/-- Operator-norm bound `‖dynamicsJacobian A B‖ ≤ 1 + 2 * C` when `‖A k‖ ≤ C` and `‖B k‖ ≤ C`. -/
theorem l2_opNorm_dynamicsJacobian_le
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hAB : ∀ k : Fin L, ‖A k‖ ≤ C ∧ ‖B k‖ ≤ C) :
    ‖dynamicsJacobian A B‖ ≤ 1 + 2 * C := by
  refine l2_opNorm_le_of_mul_le (dynamicsJacobian A B) (by linarith) fun v ↦ ?_
  let y₁ : EuclideanSpace ℝ (DualIdx L n_x) := dualOf (primalState v)
  let y₂ := dualOf (Fin.cases 0 fun k ↦ (A k).toEuclideanLin (primalState v k.castSucc))
  let y₃ := dualOf (Fin.cases 0 fun k ↦ (B k).toEuclideanLin (primalCtrl v k))
  have hy_eq : (dynamicsJacobian A B).toEuclideanLin v = y₁ - y₂ - y₃ := by
    have hmul := dualStage_dynamicsJacobian_mul A B v; ext ⟨k, j⟩; rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun k' ↦ ?_) k <;> simp [y₁, y₂, y₃, hmul.1, hmul.2]
  have hy₁ : ‖y₁‖ ≤ ‖v‖ := by
    have hsq : ‖y₁‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [norm_sq_dual, norm_sq_primal]; simp only [y₁, dualStage_dualOf]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (k : Fin L) _ ↦ sq_nonneg ‖primalCtrl v k‖]
    nlinarith [norm_nonneg y₁, norm_nonneg v]
  rw [hy_eq]; linarith [norm_sub_le (y₁ - y₂) y₃, norm_sub_le y₁ y₂,
    norm_dualOf_succ_le A (fun k ↦ primalState v k.castSucc) hC (norm_nonneg v)
      (fun k ↦ (hAB k).1) (sum_primal_parts_le v).1,
    norm_dualOf_succ_le B (primalCtrl v) hC (norm_nonneg v)
      (fun k ↦ (hAB k).2) (sum_primal_parts_le v).2]

private lemma l2_opNorm_dynamicsJacobian_sub_le
    (A A' : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ) (B B' : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hAB : ∀ k : Fin L, ‖A k - A' k‖ ≤ C ∧ ‖B k - B' k‖ ≤ C) :
    ‖dynamicsJacobian A B - dynamicsJacobian A' B'‖ ≤ 2 * C := by
  refine l2_opNorm_le_of_mul_le _ (by linarith) fun v ↦ ?_
  let y₂ := dualOf (Fin.cases 0 fun k ↦ (A k - A' k).toEuclideanLin (primalState v k.castSucc))
  let y₃ := dualOf (Fin.cases 0 fun k ↦ (B k - B' k).toEuclideanLin (primalCtrl v k))
  have hy_eq : (dynamicsJacobian A B - dynamicsJacobian A' B').toEuclideanLin v = -y₂ - y₃ := by
    have hmul1 := dualStage_dynamicsJacobian_mul A B v
    have hmul2 := dualStage_dynamicsJacobian_mul A' B' v
    rw [toEuclideanLin_sub_apply]; ext ⟨k, j⟩; rw [← dualStage_ofLp]
    refine Fin.cases (by simp [dualStage_sub, hmul1.1, hmul2.1, y₂, y₃]) (fun k' ↦ by
      simp only [dualStage_sub, hmul1.2 k', hmul2.2 k', WithLp.ofLp_sub, WithLp.ofLp_neg,
        Pi.sub_apply, Pi.neg_apply, y₂, y₃, dualOf_ofLp, Fin.cases_succ, toEuclideanLin_sub_apply]
      ring) k
  rw [hy_eq]; linarith [norm_sub_le (-y₂) y₃, norm_neg y₂,
    norm_dualOf_succ_le (fun k ↦ A k - A' k) (fun k ↦ primalState v k.castSucc)
      hC (norm_nonneg v) (fun k ↦ (hAB k).1) (sum_primal_parts_le v).1,
    norm_dualOf_succ_le (fun k ↦ B k - B' k) (primalCtrl v) hC (norm_nonneg v)
      (fun k ↦ (hAB k).2) (sum_primal_parts_le v).2]

/-- Under `UniformBoundedness` and $C^3$ dynamics, `‖G(z^τ)‖ ≤ 1 + 2 * Υ_U`. -/
theorem l2_opNorm_constraintJac_le_of_uniformBoundedness
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {Υ_U : ℝ}
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hUB : UniformBoundedness ocp w B Υ_U) (τ : ℕ) :
    ‖ocp.constraintJac (kktPrimal (w τ))‖ ≤ 1 + 2 * Υ_U := by
  rw [uniformBoundedness_iff] at hUB
  rw [ocp.constraintJac_eq_dynamicsJacobian hDyn (kktPrimal (w τ))]
  exact l2_opNorm_dynamicsJacobian_le _ _ (by linarith [hUB.1]) fun k ↦
    ⟨((hUB.2 τ).1 k).2.1, ((hUB.2 τ).1 k).2.2⟩

/-- Under `UniformBoundedness`, `‖blockDiagHessian (B τ)‖ ≤ Υ_U`. -/
theorem l2_opNorm_blockDiagHessian_le_of_uniformBoundedness
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {Υ_U : ℝ}
    (hUB : UniformBoundedness ocp w B Υ_U) (τ : ℕ) :
    ‖blockDiagHessian (B τ)‖ ≤ Υ_U := by
  rw [uniformBoundedness_iff] at hUB
  exact l2_opNorm_blockDiagHessian_le (B τ) (by linarith [hUB.1])
    (fun k ↦ ((hUB.2 τ).1 k).1) (hUB.2 τ).2

end BlockNormBounds

/-! ### 2. Second-Order Lagrangian Hessian and `fderiv` of `ocp.gradL` -/

section SecondOrderHelpers

private lemma isometry_linearMapToMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] :
    Isometry (linearMapToMatrix (ι := ι) (κ := κ)) := by
  rw [isometry_iff_dist_eq]; intro L₁ L₂
  rw [dist_eq_norm, dist_eq_norm, show linearMapToMatrix L₁ - linearMapToMatrix L₂ =
    linearMapToMatrix (L₁ - L₂) by ext i j; simp [linearMapToMatrix_apply],
    l2_opNorm_linearMapToMatrix]

private lemma isometry_toEuclideanCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] :
    Isometry (fun M : Matrix κ ι ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) := by
  rw [isometry_iff_dist_eq]; intro M₁ M₂
  rw [dist_eq_norm, dist_eq_norm, show M₁.toEuclideanLin.toContinuousLinearMap -
    M₂.toEuclideanLin.toContinuousLinearMap = (M₁ - M₂).toEuclideanLin.toContinuousLinearMap by
    ext v i; exact congrArg (fun u ↦ u.ofLp i) (toEuclideanLin_sub_apply M₁ M₂ v).symm]
  exact (Matrix.l2_opNorm_def (M₁ - M₂)).symm

private lemma isSymm_linearMapToMatrix_fderiv_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ ι) :
    (linearMapToMatrix (fderiv ℝ (gradient f) x)).IsSymm := by
  have hsym : ((fderiv ℝ (gradient f) x :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Filter.Eventually.of_forall fun y ↦ hf.differentiable (by norm_num) y)
      ((hf.gradient_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  ext i j; rw [Matrix.transpose_apply, linearMapToMatrix_apply, linearMapToMatrix_apply]
  simpa [ContinuousLinearMap.coe_coe, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    PiLp.ofLp_single, Pi.single_apply] using
    hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix κ ι ℝ) (u : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) : ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (M.mulVec v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (Mᵀ.mulVec u.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma fromBlocks_sub_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    (A₁ A₂ : Matrix m₁ n₁ ℝ) (B₁ B₂ : Matrix m₁ n₂ ℝ)
    (C₁ C₂ : Matrix m₂ n₁ ℝ) (D₁ D₂ : Matrix m₂ n₂ ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by ext (_ | _) (_ | _) <;> simp

private lemma kktPrimal_fromBlocks_toEuclideanLin {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ) (v : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal ((Matrix.fromBlocks A B C D).toEuclideanLin v) =
      A.toEuclideanLin (kktPrimal v) + B.toEuclideanLin (kktDual v) := by
  ext i; simp only [kktPrimal_ofLp, WithLp.ofLp_add, Pi.add_apply]
  change ((Matrix.fromBlocks A B C D).mulVec v.ofLp) (Sum.inl i) =
    (A.mulVec (kktPrimal v).ofLp) i + (B.mulVec (kktDual v).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, kktPrimal_ofLp, kktDual_ofLp]

private lemma kktDual_fromBlocks_toEuclideanLin {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ) (v : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual ((Matrix.fromBlocks A B C D).toEuclideanLin v) =
      C.toEuclideanLin (kktPrimal v) + D.toEuclideanLin (kktDual v) := by
  ext i; simp only [kktDual_ofLp, WithLp.ofLp_add, Pi.add_apply]
  change ((Matrix.fromBlocks A B C D).mulVec v.ofLp) (Sum.inr i) =
    (C.mulVec (kktPrimal v).ofLp) i + (D.mulVec (kktDual v).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, kktPrimal_ofLp, kktDual_ofLp]

private lemma norm_fromBlocks_zero_le {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    ‖Matrix.fromBlocks A B C (0 : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)‖ ≤
      ‖A‖ + ‖B‖ + ‖C‖ := by
  refine l2_opNorm_le_of_mul_le _ (by positivity) fun v ↦ ?_
  set u := (Matrix.fromBlocks A B C 0).toEuclideanLin v
  have hu : ‖u‖ ≤ ‖kktPrimal u‖ + ‖kktDual u‖ := by
    have h1 : ‖u‖ ^ 2 ≤ (‖kktPrimal u‖ + ‖kktDual u‖) ^ 2 := by
      rw [norm_sq_kkt]; nlinarith [norm_nonneg (kktPrimal u), norm_nonneg (kktDual u)]
    nlinarith [norm_nonneg u, norm_nonneg (kktPrimal u), norm_nonneg (kktDual u)]
  have hp : ‖kktPrimal u‖ ≤ (‖A‖ + ‖B‖) * ‖v‖ := by
    simp only [u, kktPrimal_fromBlocks_toEuclideanLin]
    linarith [norm_add_le (A.toEuclideanLin (kktPrimal v)) (B.toEuclideanLin (kktDual v)),
      (norm_toEuclideanLin_le A (kktPrimal v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktPrimal_le v) (norm_nonneg A)),
      (norm_toEuclideanLin_le B (kktDual v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktDual_le v) (norm_nonneg B))]
  have hd : ‖kktDual u‖ ≤ ‖C‖ * ‖v‖ := by
    simp only [u, kktDual_fromBlocks_toEuclideanLin, map_zero, LinearMap.zero_apply, add_zero]
    exact (norm_toEuclideanLin_le C _).trans
      (mul_le_mul_of_nonneg_left (norm_kktPrimal_le v) (norm_nonneg C))
  linarith

private noncomputable def stagePrimalCLM {N n_x n_u : ℕ} (k : Fin N) :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ stagePrimal z k, map_add' := fun _ _ ↦ by ext (_ | _) <;> simp
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp }

private noncomputable def kktPairInlCLM {N n_x n_u : ℕ} :
    EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ kktPair z 0, map_add' := fun _ _ ↦ by rw [← kktPair_add, add_zero]
      map_smul' := fun _ _ ↦ by simp [← kktPair_smul] }

private lemma inner_primal_eq_sum_stagePrimal {N n_x n_u : ℕ}
    (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    ⟪z₁, z₂⟫_ℝ = (∑ k : Fin N, ⟪stagePrimal z₁ k, stagePrimal z₂ k⟫_ℝ) +
      ⟪primalState z₁ (Fin.last N), primalState z₂ (Fin.last N)⟫_ℝ := by
  rw [inner_primal, Fin.sum_univ_castSucc]
  have hst : ∀ k : Fin N, ⟪stagePrimal z₁ k, stagePrimal z₂ k⟫_ℝ =
      ⟪primalState z₁ k.castSucc, primalState z₂ k.castSucc⟫_ℝ +
        ⟪primalCtrl z₁ k, primalCtrl z₂ k⟫_ℝ := fun k ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type, stagePrimal_ofLp_inl, stagePrimal_ofLp_inr]
  simp_rw [hst, Finset.sum_add_distrib]; ring

private lemma hasFDerivAt_inner_grad_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : F → ℝ} (hf : ContDiff ℝ 3 f) (L : E →L[ℝ] F) (z : E) (w : F) :
    HasFDerivAt (fun z' ↦ ⟪gradient f (L z'), w⟫_ℝ)
      (((InnerProductSpace.toDual ℝ F w).comp (fderiv ℝ (gradient f) (L z))).comp L) z := by
  rw [show (fun z' ↦ ⟪gradient f (L z'), w⟫_ℝ) = (InnerProductSpace.toDual ℝ F w) ∘ gradient f ∘ L
    from funext fun _ ↦ by simp [InnerProductSpace.toDual_apply_apply]]
  simpa [ContinuousLinearMap.comp_assoc] using (InnerProductSpace.toDual ℝ F w).hasFDerivAt.comp z
    (((hf.gradient_right (m := 2) (by norm_num)).differentiable (by norm_num)
      (L z)).hasFDerivAt.comp z L.hasFDerivAt)

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (fun r : ℝ ↦ x + r • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

private lemma hasFDerivAt_half_mul_norm_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : E → F} {x : E} (hg : DifferentiableAt ℝ g x) (c : ℝ) :
    HasFDerivAt (fun y ↦ (c / 2) * ‖g y‖ ^ 2)
      ((c / 2) • ((2 : ℝ) • ((InnerProductSpace.toDual ℝ F (g x)).comp (fderiv ℝ g x)))) x := by
  rw [show (fun y ↦ (c / 2) * ‖g y‖ ^ 2) = fun y ↦ (c / 2) • ⟪g y, g y⟫_ℝ from
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq, smul_eq_mul]]
  refine HasFDerivAt.const_smul ?_ (c / 2)
  convert HasFDerivAt.inner ℝ hg.hasFDerivAt hg.hasFDerivAt using 1
  ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ g x v)]; ring

private lemma hasFDerivAt_continuous_clm_apply_of_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → (F →L[ℝ] G)} {g : E → F} {x₀ : E} {G' : E →L[ℝ] F}
    (hP : ContinuousAt P x₀) (hg0 : g x₀ = 0) (hg : HasFDerivAt g G' x₀) :
    HasFDerivAt (fun x ↦ P x (g x)) ((P x₀).comp G') x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hg_o := hasFDerivAt_iff_isLittleO_nhds_zero.mp hg; simp only [hg0, sub_zero] at hg_o
  have hP0 : Tendsto (fun h ↦ P (x₀ + h) - P x₀) (nhds 0) (nhds 0) := by
    simpa using (hP.tendsto.comp (by
      simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (x := nhds (0 : E))))).sub
      (tendsto_const_nhds (x := P x₀))
  filter_upwards [Asymptotics.isLittleO_iff.mp hg_o (c := min 1 (c / (2 * (‖P x₀‖ + 1))))
      (lt_min zero_lt_one (div_pos hc (by positivity))),
    Metric.tendsto_nhds.mp hP0 (c / (2 * (‖G'‖ + 1))) (div_pos hc (by positivity))] with h hh1 hh2
  rw [hg0, map_zero, sub_zero, ContinuousLinearMap.comp_apply,
    show P (x₀ + h) (g (x₀ + h)) - P x₀ (G' h) =
      (P (x₀ + h) - P x₀) (g (x₀ + h)) + P x₀ (g (x₀ + h) - G' h) by simp [map_sub]]
  have hgb : ‖g (x₀ + h)‖ ≤ (‖G'‖ + 1) * ‖h‖ := by
    linarith [hh1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg h)),
      show ‖g (x₀ + h)‖ ≤ ‖g (x₀ + h) - G' h‖ + ‖G' h‖ by
        simpa using norm_add_le (g (x₀ + h) - G' h) (G' h), G'.le_opNorm h]
  have ht1 : ‖(P (x₀ + h) - P x₀) (g (x₀ + h))‖ ≤ (c / 2) * ‖h‖ :=
    ((P (x₀ + h) - P x₀).le_opNorm _).trans
      ((mul_le_mul (by simpa [dist_zero_right] using le_of_lt hh2) hgb (norm_nonneg _)
        (by positivity)).trans (by field_simp [ne_of_gt (by positivity : 0 < ‖G'‖ + 1)]; rfl))
  have ht2 : ‖P x₀ (g (x₀ + h) - G' h)‖ ≤ (c / 2) * ‖h‖ :=
    ((P x₀).le_opNorm _).trans ((mul_le_mul (show ‖P x₀‖ ≤ ‖P x₀‖ + 1 by linarith)
      (hh1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg h))) (norm_nonneg _)
      (by positivity)).trans (by field_simp [ne_of_gt (by positivity : 0 < ‖P x₀‖ + 1)]; rfl))
  linarith [norm_add_le ((P (x₀ + h) - P x₀) (g (x₀ + h))) (P x₀ (g (x₀ + h) - G' h))]

private lemma norm_stagePrimal_le {N n_x n_u : ℕ}
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) : ‖stagePrimal z k‖ ≤ ‖z‖ := by
  have hsq : ‖stagePrimal z k‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_sq_primal_eq_sum_stagePrimal]
    linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖stagePrimal z j‖) (Finset.mem_univ k),
      sq_nonneg ‖primalState z (Fin.last N)‖]
  nlinarith [norm_nonneg (stagePrimal z k), norm_nonneg z]

private lemma stagePrimal_sub {N n_x n_u : ℕ}
    (z₁ z₂ : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    stagePrimal (z₁ - z₂) k = stagePrimal z₁ k - stagePrimal z₂ k := by ext (_ | _) <;> simp

end SecondOrderHelpers

/-! ### 3. Augmented-Lagrangian Gradient & Hessian Matrices -/

section AugLMatrices

variable {N n_x n_u : ℕ}

/-- Preconditioning matrix $P(\eta_1, \eta_2, H, G)$ relating $\nabla\mathcal{L}_{\bm{\eta}}$ to
$\nabla\mathcal{L}$. -/
def augGradMatrix (η₁ η₂ : ℝ) (H : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    Matrix (KKTIdx N n_x n_u) (KKTIdx N n_x n_u) ℝ :=
  Matrix.fromBlocks (1 + η₂ • H) (η₁ • Gᵀ) (η₂ • G) 1

theorem augGradMatrix_def (η₁ η₂ : ℝ) (H : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    augGradMatrix η₁ η₂ H G = Matrix.fromBlocks (1 + η₂ • H) (η₁ • Gᵀ) (η₂ • G) 1 := by rfl

/-- Asymptotic augmented-Lagrangian Hessian approximation $\mathcal{H}(\eta_1, \eta_2, H, G)$. -/
def augHessApprox (η₁ η₂ : ℝ) (H : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    Matrix (KKTIdx N n_x n_u) (KKTIdx N n_x n_u) ℝ :=
  augGradMatrix η₁ η₂ H G * Matrix.fromBlocks H Gᵀ G 0

theorem augHessApprox_def (η₁ η₂ : ℝ) (H : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    augHessApprox η₁ η₂ H G = augGradMatrix η₁ η₂ H G * Matrix.fromBlocks H Gᵀ G 0 := by rfl

/-- Explicit four-block expansion of `augHessApprox`. -/
theorem augHessApprox_eq_fromBlocks (η₁ η₂ : ℝ)
    (H : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    augHessApprox η₁ η₂ H G =
      Matrix.fromBlocks (H + η₁ • (Gᵀ * G) + η₂ • (H * H)) ((1 + η₂ • H) * Gᵀ)
        (G * (1 + η₂ • H)) (η₂ • (G * Gᵀ)) := by
  rw [augHessApprox_def, augGradMatrix_def, Matrix.fromBlocks_multiply]; congr 1
  · simp only [add_mul, one_mul, Matrix.smul_mul]; abel
  · simp only [Matrix.mul_zero, add_zero]
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_comm]
  · simp only [Matrix.smul_mul, Matrix.mul_zero, add_zero]

/-- Block formula for $\mathcal{H} - P \Gamma$. -/
theorem augHessApprox_sub_augGradMatrix_mul_globalKKT (η₁ η₂ : ℝ)
    (H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    augHessApprox η₁ η₂ H G - augGradMatrix η₁ η₂ H G * globalKKT Hhat G =
      Matrix.fromBlocks ((1 + η₂ • H) * (H - Hhat)) 0 (η₂ • (G * (H - Hhat))) 0 := by
  rw [augHessApprox_def, globalKKT_def, ← mul_sub, fromBlocks_sub_fromBlocks,
    sub_self, sub_self, sub_self, augGradMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, Matrix.smul_mul]

end AugLMatrices

/-! ### 4. Second-Order OCP Identities, Taylor Bounds, and Local Lipschitz Estimates -/

namespace NonlinearOCP

variable {N n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)

private lemma contDiff_stageLagrangian
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (k : Fin N) (lamNext : EuclideanSpace ℝ (Fin n_x)) :
    ContDiff ℝ 3 (ocp.stageLagrangian k lamNext) := by
  rw [show ocp.stageLagrangian k lamNext = fun zu ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)) -
      ⟪lamNext, ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))⟫_ℝ from
    funext (ocp.stageLagrangian_def k lamNext)]
  exact (hStage k).sub (ContDiff.inner ℝ contDiff_const (hDyn k))

/-- Each stage Hessian block $H_k(\bm{z}_k, \bm{\lambda}_{k+1})$ is symmetric under $C^3$ data. -/
theorem isSymm_stageHessian
    (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (k : Fin N) (zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u))
    (lamNext : EuclideanSpace ℝ (Fin n_x)) : (ocp.stageHessian k zu lamNext).IsSymm := by
  rw [stageHessian_def]
  exact isSymm_linearMapToMatrix_fderiv_gradient
    ((ocp.contDiff_stageLagrangian hStage hDyn k lamNext).of_le (by norm_num)) zu

/-- The terminal Hessian block $H_N(\bm{x}_N)$ is symmetric under $C^3$ terminal cost. -/
theorem isSymm_termHessian (hTerm : ContDiff ℝ 3 ocp.termCost) (xN : EuclideanSpace ℝ (Fin n_x)) :
    (ocp.termHessian xN).IsSymm := by
  rw [termHessian_def]
  exact isSymm_linearMapToMatrix_fderiv_gradient (hTerm.of_le (by norm_num)) xN

/-- Continuity of `z ↦ ocp.constraintJac z` under $C^3$ dynamics. -/
theorem continuous_constraintJac
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) : Continuous ocp.constraintJac := by
  rw [show ocp.constraintJac = linearMapToMatrix ∘ fderiv ℝ ocp.constraint from
    funext ocp.constraintJac_def]
  exact isometry_linearMapToMatrix.continuous.comp
    ((ocp.contDiff_constraint hDyn).continuous_fderiv (by norm_num))

/-- Under `LocalLipschitzRegularity` and $C^3$ dynamics, `‖G(z) - G(z')‖ ≤ 2 * Υ_L * ‖z - z'‖`. -/
theorem l2_opNorm_constraintJac_sub_le_of_localLipschitz
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))} {Υ_L : ℝ}
    (hLip : LocalLipschitzRegularity ocp wStar U Υ_L)
    {w w' : EuclideanSpace ℝ (KKTIdx N n_x n_u)} (hw : w ∈ U) (hw' : w' ∈ U) :
    ‖ocp.constraintJac (kktPrimal w) - ocp.constraintJac (kktPrimal w')‖ ≤
      2 * Υ_L * ‖kktPrimal w - kktPrimal w'‖ := by
  rw [localLipschitzRegularity_iff] at hLip; rcases hLip with ⟨_, _, hΥpos, hL⟩
  have hLw := hL w hw w' hw'
  rw [ocp.constraintJac_eq_dynamicsJacobian hDyn (kktPrimal w),
    ocp.constraintJac_eq_dynamicsJacobian hDyn (kktPrimal w')]
  have hbound := l2_opNorm_dynamicsJacobian_sub_le
    (fun k ↦ ocp.stageA k (primalState (kktPrimal w) k.castSucc) (primalCtrl (kktPrimal w) k))
    (fun k ↦ ocp.stageA k (primalState (kktPrimal w') k.castSucc) (primalCtrl (kktPrimal w') k))
    (fun k ↦ ocp.stageB k (primalState (kktPrimal w) k.castSucc) (primalCtrl (kktPrimal w) k))
    (fun k ↦ ocp.stageB k (primalState (kktPrimal w') k.castSucc) (primalCtrl (kktPrimal w') k))
    (C := Υ_L * ‖kktPrimal w - kktPrimal w'‖) (mul_nonneg (le_of_lt hΥpos) (norm_nonneg _))
    fun k ↦ by
      have hzk : ‖stagePrimal (kktPrimal w) k - stagePrimal (kktPrimal w') k‖ ≤
          ‖kktPrimal w - kktPrimal w'‖ := by rw [← stagePrimal_sub]; exact norm_stagePrimal_le _ k
      exact ⟨(hLw.1 k).1.trans (mul_le_mul_of_nonneg_left hzk (le_of_lt hΥpos)),
        (hLw.1 k).2.1.trans (mul_le_mul_of_nonneg_left hzk (le_of_lt hΥpos))⟩
  linarith [show 2 * (Υ_L * ‖kktPrimal w - kktPrimal w'‖) =
    2 * Υ_L * ‖kktPrimal w - kktPrimal w'‖ by ring]

section FullSmooth

variable
  (hStage : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
    ocp.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
      (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
  (hTerm : ContDiff ℝ 3 ocp.termCost)
  (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
    ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
      (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))

include hStage hTerm hDyn

private lemma contDiff_gradL : ContDiff ℝ 2 ocp.gradL := by
  rw [show ocp.gradL = gradient ocp.lagrangian from funext ocp.gradL_def]
  exact (ocp.contDiff_lagrangian hStage hTerm hDyn).gradient_right (m := 2) (by norm_num)

private lemma contDiff_gradAugL (η₁ η₂ : ℝ) : ContDiff ℝ 1 (ocp.gradAugL η₁ η₂) := by
  rw [show ocp.gradAugL η₁ η₂ = gradient (ocp.augLagrangian η₁ η₂) from
    funext (ocp.gradAugL_def η₁ η₂)]
  exact (ocp.contDiff_augLagrangian hStage hTerm hDyn η₁ η₂).gradient_right (m := 1) (by norm_num)

private lemma hasFDerivAt_augLagrangian (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    HasFDerivAt (ocp.augLagrangian η₁ η₂)
      (InnerProductSpace.toDual ℝ _ (ocp.gradAugL η₁ η₂ w)) w := by
  rw [ocp.gradAugL_def]
  exact hasGradientAt_iff_hasFDerivAt.mp
    ((ocp.contDiff_augLagrangian hStage hTerm hDyn η₁ η₂).differentiable (by norm_num)
      w).hasGradientAt

/-- Block-diagonal formula for the primal Lagrangian Hessian $H(\bm{z}, \bm{\lambda})$. -/
theorem hessianL_eq_blockDiag (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.hessianL w = blockDiagHessian
      { stage := fun k ↦
          ocp.stageHessian k (stagePrimal (kktPrimal w) k) (dualStage (kktDual w) k.succ)
        term := ocp.termHessian (primalState (kktPrimal w) (Fin.last N))
        stage_symm := fun k ↦ ocp.isSymm_stageHessian hStage hDyn k _ _
        term_symm := ocp.isSymm_termHessian hTerm _ } := by
  let B : StageHessianBlocks N n_x n_u :=
    { stage := fun k ↦
        ocp.stageHessian k (stagePrimal (kktPrimal w) k) (dualStage (kktDual w) k.succ)
      term := ocp.termHessian (primalState (kktPrimal w) (Fin.last N))
      stage_symm := fun k ↦ ocp.isSymm_stageHessian hStage hDyn k _ _
      term_symm := ocp.isSymm_termHessian hTerm _ }
  have hinner : ∀ u v : EuclideanSpace ℝ (PrimalIdx N n_x n_u),
      ⟪(ocp.hessianL w).toEuclideanLin u, v⟫_ℝ = ⟪(blockDiagHessian B).toEuclideanLin u, v⟫_ℝ := by
    intro u v; let z := kktPrimal w; let lam := kktDual w
    have hslice_diff : DifferentiableAt ℝ (fun z' ↦ ocp.gradLPrimal (kktPair z' lam)) z := by
      rw [show (fun z' ↦ ocp.gradLPrimal (kktPair z' lam)) =
          kktPrimalCLM ∘ ocp.gradL ∘ fun z' ↦ kktPairInlCLM z' + kktPair 0 lam from
        funext fun z' ↦ by
          simp only [Function.comp_apply, kktPrimalCLM_apply, ocp.gradLPrimal_def]
          congr 2; change kktPair z' lam = kktPair z' 0 + kktPair 0 lam
          rw [← kktPair_add, add_zero, zero_add]]
      exact kktPrimalCLM.differentiableAt.comp z
        (((ocp.contDiff_gradL hStage hTerm hDyn).differentiable (by norm_num) _).comp z
          (kktPairInlCLM.differentiableAt.add_const _))
    have hlhs : HasFDerivAt (fun z' ↦ ⟪ocp.gradLPrimal (kktPair z' lam), v⟫_ℝ)
        ((InnerProductSpace.toDual ℝ _ v).comp
          (fderiv ℝ (fun z' ↦ ocp.gradLPrimal (kktPair z' lam)) z)) z := by
      rw [show (fun z' ↦ ⟪ocp.gradLPrimal (kktPair z' lam), v⟫_ℝ) =
          (InnerProductSpace.toDual ℝ _ v) ∘ fun z' ↦ ocp.gradLPrimal (kktPair z' lam) from
        funext fun _ ↦ by simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]]
      exact (InnerProductSpace.toDual ℝ _ v).hasFDerivAt.comp z hslice_diff.hasFDerivAt
    have heq_fun : (fun z' ↦ ⟪ocp.gradLPrimal (kktPair z' lam), v⟫_ℝ) = fun z' ↦
        (∑ k : Fin N, ⟪gradient (ocp.stageLagrangian k (dualStage lam k.succ))
            (stagePrimalCLM k z'), stagePrimal v k⟫_ℝ) +
        ⟪gradient ocp.termCost (primalStateCLM (Fin.last N) z'), primalState v (Fin.last N)⟫_ℝ +
        ∑ k : Fin (N + 1), ⟪dualStage lam k, primalState v k⟫_ℝ := by
      funext z'; rw [ocp.inner_gradLPrimal_eq_sum_stage hStage hTerm hDyn z' v lam]; congr 2
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(hasGradientAt_iff_hasFDerivAt.mp ((ocp.contDiff_stageLagrangian hStage hDyn k
          (dualStage lam k.succ)).differentiable (by norm_num) _).hasGradientAt).fderiv,
          InnerProductSpace.toDual_apply_apply]; rfl
      · rw [(hasGradientAt_iff_hasFDerivAt.mp
          (hTerm.differentiable (by norm_num) _).hasGradientAt).fderiv,
          InnerProductSpace.toDual_apply_apply, primalStateCLM_apply]
    have hrhs := ((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        hasFDerivAt_inner_grad_comp_clm
          (ocp.contDiff_stageLagrangian hStage hDyn k (dualStage lam k.succ))
          (stagePrimalCLM k) z (stagePrimal v k)).fun_add
      (hasFDerivAt_inner_grad_comp_clm hTerm (primalStateCLM (Fin.last N)) z
        (primalState v (Fin.last N)))).add_const
          (∑ k : Fin (N + 1), ⟪dualStage lam k, primalState v k⟫_ℝ)
    rw [← heq_fun] at hrhs
    have huniq := DFunLike.congr_fun (hlhs.unique hrhs) u
    simp only [ContinuousLinearMap.comp_apply, add_apply, sum_apply,
      InnerProductSpace.toDual_apply_apply, primalStateCLM_apply] at huniq
    rw [ocp.hessianL_def, toEuclideanLin_linearMapToMatrix, real_inner_comm, huniq,
      inner_primal_eq_sum_stagePrimal]
    simp_rw [stagePrimal_blockDiagHessian_mul, termState_blockDiagHessian_mul]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm]; simp [B, ocp.stageHessian_def, stagePrimalCLM, z, lam]
    · rw [real_inner_comm]; simp [B, ocp.termHessian_def, z]
  ext r c
  have h1 := hinner (EuclideanSpace.single c 1) (EuclideanSpace.single r 1)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.ofLp_single, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h1
  change ((ocp.hessianL w).mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r =
    ((blockDiagHessian B).mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r at h1
  simpa [Matrix.mulVec, dotProduct, PiLp.ofLp_single] using h1

/-- Symmetry of the primal Lagrangian Hessian $H(\bm{w})$ under $C^3$ problem data. -/
theorem isSymm_hessianL (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) : (ocp.hessianL w).IsSymm := by
  rw [ocp.hessianL_eq_blockDiag hStage hTerm hDyn w]; exact isSymm_blockDiagHessian _

/-- Full Fréchet derivative of $\nabla\mathcal{L}$ as a saddle-point block matrix. -/
theorem fderiv_gradL_apply (w v : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    fderiv ℝ ocp.gradL w v =
      (Matrix.fromBlocks (ocp.hessianL w) (ocp.constraintJac (kktPrimal w))ᵀ
        (ocp.constraintJac (kktPrimal w)) 0).toEuclideanLin v := by
  have hgL_eq : ocp.gradL = gradient ocp.lagrangian := funext ocp.gradL_def
  have hgL_diff := (ocp.contDiff_gradL hStage hTerm hDyn).differentiable (by norm_num) w
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦
      (ocp.contDiff_lagrangian hStage hTerm hDyn).differentiable (by norm_num) y)
    (by rw [← hgL_eq]; exact hgL_diff.hasFDerivAt)
  have hdual : ∀ u, kktDual (fderiv ℝ ocp.gradL w u) =
      (ocp.constraintJac (kktPrimal w)).toEuclideanLin (kktPrimal u) := fun u ↦ by
    have hcomp2 : HasFDerivAt (kktDualCLM ∘ ocp.gradL)
        ((fderiv ℝ ocp.constraint (kktPrimalCLM w)).comp kktPrimalCLM) w := by
      rw [show kktDualCLM ∘ ocp.gradL = ocp.constraint ∘ kktPrimalCLM from funext fun x ↦ by
        simp only [Function.comp_apply, kktDualCLM_apply, kktPrimalCLM_apply, kktDual_gradL]
        exact ocp.gradLDual_eq_constraint hStage hTerm hDyn x]
      exact ((ocp.contDiff_constraint hDyn).differentiable (by norm_num) _).hasFDerivAt.comp w
        kktPrimalCLM.hasFDerivAt
    have huniq := DFunLike.congr_fun ((kktDualCLM.hasFDerivAt.comp w hgL_diff.hasFDerivAt).unique
      hcomp2) u
    simp only [ContinuousLinearMap.comp_apply, kktDualCLM_apply, kktPrimalCLM_apply] at huniq
    rw [huniq, ocp.constraintJac_def, toEuclideanLin_linearMapToMatrix]
  have hprim_inl : ∀ vz, kktPrimal (fderiv ℝ ocp.gradL w (kktPair vz 0)) =
      (ocp.hessianL w).toEuclideanLin vz := fun vz ↦ by
    have haff : HasFDerivAt (fun z' ↦ kktPair z' (kktDual w)) kktPairInlCLM (kktPrimal w) := by
      rw [show (fun z' ↦ kktPair z' (kktDual w)) = fun z' ↦ kktPairInlCLM z' + kktPair 0 (kktDual w)
        from funext fun z' ↦ by
          change kktPair z' (kktDual w) = kktPair z' 0 + kktPair 0 (kktDual w)
          rw [← kktPair_add, add_zero, zero_add]]
      exact kktPairInlCLM.hasFDerivAt.add_const _
    have hcomp : HasFDerivAt (fun z' ↦ ocp.gradLPrimal (kktPair z' (kktDual w)))
        (kktPrimalCLM.comp ((fderiv ℝ ocp.gradL w).comp kktPairInlCLM)) (kktPrimal w) := by
      rw [show (fun z' ↦ ocp.gradLPrimal (kktPair z' (kktDual w))) =
          kktPrimalCLM ∘ ocp.gradL ∘ fun z' ↦ kktPair z' (kktDual w) from
        funext fun _ ↦ by simp only [Function.comp_apply, kktPrimalCLM_apply, ocp.gradLPrimal_def]]
      exact kktPrimalCLM.hasFDerivAt.comp _ ((by rw [kktPair_kktPrimal_kktDual]; exact
        hgL_diff.hasFDerivAt : HasFDerivAt ocp.gradL _ _).comp _ haff)
    rw [ocp.hessianL_def, toEuclideanLin_linearMapToMatrix, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, kktPrimalCLM_apply]; rfl
  have hprim_inr : ∀ vl, kktPrimal (fderiv ℝ ocp.gradL w (kktPair 0 vl)) =
      (ocp.constraintJac (kktPrimal w))ᵀ.toEuclideanLin vl := fun vl ↦ by
    refine ext_inner_right ℝ fun uz ↦ ?_
    rw [show ⟪kktPrimal (fderiv ℝ ocp.gradL w (kktPair 0 vl)), uz⟫_ℝ =
        ⟪fderiv ℝ ocp.gradL w (kktPair 0 vl), kktPair uz 0⟫_ℝ by
      rw [inner_kkt, kktPrimal_kktPair, kktDual_kktPair, inner_zero_right, add_zero],
      show ⟪fderiv ℝ ocp.gradL w (kktPair 0 vl), kktPair uz 0⟫_ℝ =
        ⟪kktPair 0 vl, fderiv ℝ ocp.gradL w (kktPair uz 0)⟫_ℝ by
        simpa [ContinuousLinearMap.coe_coe] using hsym (kktPair 0 vl) (kktPair uz 0),
      inner_kkt, kktPrimal_kktPair, kktDual_kktPair, inner_zero_left, zero_add,
      hdual (kktPair uz 0), kktPrimal_kktPair, inner_toEuclideanLin_transpose]
  have hprim : kktPrimal (fderiv ℝ ocp.gradL w v) = (ocp.hessianL w).toEuclideanLin (kktPrimal v) +
      (ocp.constraintJac (kktPrimal w))ᵀ.toEuclideanLin (kktDual v) := by
    conv_lhs => rw [show v = kktPair (kktPrimal v) 0 + kktPair 0 (kktDual v) by
      rw [← kktPair_add, add_zero, zero_add, kktPair_kktPrimal_kktDual]]
    rw [map_add, kktPrimal_add, hprim_inl, hprim_inr]
  rw [← kktPair_kktPrimal_kktDual (fderiv ℝ ocp.gradL w v),
    ← kktPair_kktPrimal_kktDual ((Matrix.fromBlocks (ocp.hessianL w)
      (ocp.constraintJac (kktPrimal w))ᵀ (ocp.constraintJac (kktPrimal w)) 0).toEuclideanLin v),
    kktPrimal_fromBlocks_toEuclideanLin, kktDual_fromBlocks_toEuclideanLin, hprim, hdual v]; simp

/-- Continuity of `w ↦ ocp.gradL w` under $C^3$ problem data. -/
theorem continuous_gradL : Continuous ocp.gradL :=
  (ocp.contDiff_gradL hStage hTerm hDyn).continuous

/-- Continuity of `w ↦ ocp.hessianL w` under $C^3$ problem data. -/
theorem continuous_hessianL : Continuous ocp.hessianL := by
  let extractLin : (EuclideanSpace ℝ (KKTIdx N n_x n_u) →L[ℝ]
      EuclideanSpace ℝ (KKTIdx N n_x n_u)) →ₗ[ℝ]
      (EuclideanSpace ℝ (PrimalIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :=
    { toFun := fun L ↦ kktPrimalCLM.comp (L.comp kktPairInlCLM)
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  rw [show ocp.hessianL = fun w ↦ linearMapToMatrix (extractLin (fderiv ℝ ocp.gradL w)) from by
    funext w; ext r c; rw [linearMapToMatrix_apply]
    simp only [extractLin, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
      kktPrimalCLM_apply, ocp.fderiv_gradL_apply hStage hTerm hDyn w,
      kktPrimal_fromBlocks_toEuclideanLin]
    change ocp.hessianL w r c =
      ((ocp.hessianL w).toEuclideanLin (kktPrimal (kktPair (EuclideanSpace.single c 1) 0)) +
        (ocp.constraintJac (kktPrimal w))ᵀ.toEuclideanLin
          (kktDual (kktPair (EuclideanSpace.single c 1) 0))).ofLp r
    simp only [kktPrimal_kktPair, kktDual_kktPair, map_zero, add_zero]
    change ocp.hessianL w r c = ((ocp.hessianL w).mulVec (EuclideanSpace.single c (1 : ℝ)).ofLp) r
    simp [Matrix.mulVec, dotProduct]]
  exact isometry_linearMapToMatrix.continuous.comp (extractLin.continuous_of_finiteDimensional.comp
    ((ocp.contDiff_gradL hStage hTerm hDyn).continuous_fderiv (by norm_num)))

/-- Exact factorization $\nabla\mathcal{L}_{\bm{\eta}}(\bm{w}) = P \nabla\mathcal{L}(\bm{w})$. -/
theorem gradAugL_eq_mul_gradL (η₁ η₂ : ℝ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ocp.gradAugL η₁ η₂ w =
      (augGradMatrix η₁ η₂ (ocp.hessianL w)
        (ocp.constraintJac (kktPrimal w))).toEuclideanLin (ocp.gradL w) := by
  have hgL_diff := (ocp.contDiff_gradL hStage hTerm hDyn).differentiable (by norm_num) w
  have hP_eq : ocp.gradLPrimal = kktPrimalCLM ∘ ocp.gradL :=
    funext fun _ ↦ by simp only [Function.comp_apply, kktPrimalCLM_apply, ocp.gradLPrimal_def]
  have hD_eq : ocp.gradLDual = kktDualCLM ∘ ocp.gradL :=
    funext fun _ ↦ by simp only [Function.comp_apply, kktDualCLM_apply, ocp.gradLDual_def]
  have hfD : ∀ v, fderiv ℝ ocp.gradLDual w v =
      (ocp.constraintJac (kktPrimal w)).toEuclideanLin (kktPrimal v) := fun v ↦ by
    have hcomp : HasFDerivAt ocp.gradLDual (kktDualCLM.comp (fderiv ℝ ocp.gradL w)) w := by
      rw [hD_eq]; exact kktDualCLM.hasFDerivAt.comp w hgL_diff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, kktDualCLM_apply,
      ocp.fderiv_gradL_apply hStage hTerm hDyn w v, kktDual_fromBlocks_toEuclideanLin]; simp
  have hfP : ∀ v, fderiv ℝ ocp.gradLPrimal w v =
      (ocp.hessianL w).toEuclideanLin (kktPrimal v) +
        (ocp.constraintJac (kktPrimal w))ᵀ.toEuclideanLin (kktDual v) := fun v ↦ by
    have hcomp : HasFDerivAt ocp.gradLPrimal (kktPrimalCLM.comp (fderiv ℝ ocp.gradL w)) w := by
      rw [hP_eq]; exact kktPrimalCLM.hasFDerivAt.comp w hgL_diff.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, kktPrimalCLM_apply,
      ocp.fderiv_gradL_apply hStage hTerm hDyn w v, kktPrimal_fromBlocks_toEuclideanLin]
  have hL_fd : HasFDerivAt ocp.lagrangian (InnerProductSpace.toDual ℝ _ (ocp.gradL w)) w := by
    rw [ocp.gradL_def]; exact hasGradientAt_iff_hasFDerivAt.mp
      ((ocp.contDiff_lagrangian hStage hTerm hDyn).differentiable (by norm_num) w).hasGradientAt
  have htot := (hL_fd.fun_add (hasFDerivAt_half_mul_norm_sq (g := ocp.gradLDual)
      (by rw [hD_eq]; exact kktDualCLM.differentiableAt.comp w hgL_diff) η₁)).fun_add
    (hasFDerivAt_half_mul_norm_sq (g := ocp.gradLPrimal)
      (by rw [hP_eq]; exact kktPrimalCLM.differentiableAt.comp w hgL_diff) η₂)
  rw [show (fun x ↦ ocp.lagrangian x + (η₁ / 2) * ‖ocp.gradLDual x‖ ^ 2 +
      (η₂ / 2) * ‖ocp.gradLPrimal x‖ ^ 2) = ocp.augLagrangian η₁ η₂ from
    (funext (ocp.augLagrangian_def η₁ η₂)).symm] at htot
  refine ext_inner_right ℝ fun v ↦ ?_
  have happ := DFunLike.congr_fun ((ocp.hasFDerivAt_augLagrangian hStage hTerm hDyn η₁ η₂ w).unique
    htot) v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul] at happ
  rw [happ, hfD v, hfP v, inner_add_right,
    inner_toEuclideanLin_transpose (ocp.constraintJac (kktPrimal w)),
    inner_toEuclideanLin_transpose (ocp.hessianL w), (ocp.isSymm_hessianL hStage hTerm hDyn w).eq,
    inner_toEuclideanLin_transpose (ocp.constraintJac (kktPrimal w))ᵀ, Matrix.transpose_transpose,
    inner_kkt (ocp.gradL w) v, kktPrimal_gradL, kktDual_gradL,
    inner_kkt ((augGradMatrix η₁ η₂ (ocp.hessianL w)
      (ocp.constraintJac (kktPrimal w))).toEuclideanLin (ocp.gradL w)) v,
    augGradMatrix_def, kktPrimal_fromBlocks_toEuclideanLin, kktDual_fromBlocks_toEuclideanLin]
  simp only [kktPrimal_gradL, kktDual_gradL, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]; ring

/-- Continuity of $\nabla\mathcal{L}_{\bm{\eta}}$. -/
theorem continuous_gradAugL (η₁ η₂ : ℝ) : Continuous (ocp.gradAugL η₁ η₂) :=
  (ocp.contDiff_gradAugL hStage hTerm hDyn η₁ η₂).continuous

/-- Continuity of $D(\nabla\mathcal{L}_{\bm{\eta}})$. -/
theorem continuous_fderiv_gradAugL (η₁ η₂ : ℝ) : Continuous (fderiv ℝ (ocp.gradAugL η₁ η₂)) :=
  (ocp.contDiff_gradAugL hStage hTerm hDyn η₁ η₂).continuous_fderiv (by norm_num)

private lemma continuous_augGradMatrix_map (η₁ η₂ : ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (KKTIdx N n_x n_u) ↦
      augGradMatrix η₁ η₂ (ocp.hessianL w) (ocp.constraintJac (kktPrimal w))) := by
  let linPart : (Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ ×
      Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) →ₗ[ℝ]
      Matrix (KKTIdx N n_x n_u) (KKTIdx N n_x n_u) ℝ :=
    { toFun := fun p ↦ Matrix.fromBlocks (η₂ • p.1) (η₁ • p.2ᵀ) (η₂ • p.2) 0
      map_add' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp
      map_smul' := fun _ _ ↦ by ext (i | i) (j | j) <;> simp [smul_eq_mul] <;> ring }
  rw [show (fun w ↦ augGradMatrix η₁ η₂ (ocp.hessianL w) (ocp.constraintJac (kktPrimal w))) =
      fun w ↦ (1 : Matrix (KKTIdx N n_x n_u) (KKTIdx N n_x n_u) ℝ) +
        linPart (ocp.hessianL w, ocp.constraintJac (kktPrimal w)) from funext fun w ↦ by
    ext (i | i) (j | j) <;> simp [augGradMatrix_def, linPart, Matrix.one_apply]]
  exact continuous_const.add (linPart.continuous_of_finiteDimensional.comp
    ((ocp.continuous_hessianL hStage hTerm hDyn).prodMk ((ocp.continuous_constraintJac hDyn).comp
      (by rw [show kktPrimal = kktPrimalCLM from funext fun w ↦ (kktPrimalCLM_apply w).symm]
          exact kktPrimalCLM.continuous))))

/-- Exact Fréchet derivative of $\nabla\mathcal{L}_{\bm{\eta}}$ at a KKT point `wStar`. -/
theorem fderiv_gradAugL_at_kkt (η₁ η₂ : ℝ) {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hKKT : ocp.gradL wStar = 0) :
    fderiv ℝ (ocp.gradAugL η₁ η₂) wStar =
      (augHessApprox η₁ η₂ (ocp.hessianL wStar)
        (ocp.constraintJac (kktPrimal wStar))).toEuclideanLin.toContinuousLinearMap := by
  let P := fun w ↦ (augGradMatrix η₁ η₂ (ocp.hessianL w)
    (ocp.constraintJac (kktPrimal w))).toEuclideanLin.toContinuousLinearMap
  have hPcont : Continuous P := isometry_toEuclideanCLM.continuous.comp
    (ocp.continuous_augGradMatrix_map hStage hTerm hDyn η₁ η₂)
  let Kstar := Matrix.fromBlocks (ocp.hessianL wStar) (ocp.constraintJac (kktPrimal wStar))ᵀ
    (ocp.constraintJac (kktPrimal wStar)) 0
  have hfd_gL : HasFDerivAt ocp.gradL Kstar.toEuclideanLin.toContinuousLinearMap wStar := by
    convert ((ocp.contDiff_gradL hStage hTerm hDyn).differentiable (by norm_num)
      wStar).hasFDerivAt using 1
    ext v i; exact (congrArg (fun u ↦ u.ofLp i)
      (ocp.fderiv_gradL_apply hStage hTerm hDyn wStar v)).symm
  rw [show ocp.gradAugL η₁ η₂ = fun w ↦ P w (ocp.gradL w) from
    funext fun w ↦ ocp.gradAugL_eq_mul_gradL hStage hTerm hDyn η₁ η₂ w,
    (hasFDerivAt_continuous_clm_apply_of_zero hPcont.continuousAt hKKT hfd_gL).fderiv]
  ext v i; exact congrArg (fun u ↦ u.ofLp i) (toEuclideanLin_mul_apply
    (augGradMatrix η₁ η₂ (ocp.hessianL wStar) (ocp.constraintJac (kktPrimal wStar))) Kstar v).symm

/-- Uniform quadratic Taylor upper bound for `ocp.augLagrangian` on segments in `D.toSet`. -/
theorem exists_augL_taylor_bound_on_compact (D : CompactDomain N n_x n_u) (η₁ η₂ : ℝ) :
    ∃ Υ_η > 0, ∀ (w d : EuclideanSpace ℝ (KKTIdx N n_x n_u)),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, w + t • d ∈ D.toSet) →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ocp.augLagrangian η₁ η₂ (w + α • d) ≤
          ocp.augLagrangian η₁ η₂ w + α * ⟪ocp.gradAugL η₁ η₂ w, d⟫_ℝ +
            (α ^ 2 * Υ_η / 2) * ‖d‖ ^ 2 := by
  have hAug := ocp.contDiff_augLagrangian hStage hTerm hDyn η₁ η₂
  have hgAug := ocp.contDiff_gradAugL hStage hTerm hDyn η₁ η₂
  obtain ⟨M, hM⟩ := D.isCompact_toSet.exists_bound_of_continuousOn
    (continuous_norm.comp (ocp.continuous_fderiv_gradAugL hStage hTerm hDyn η₁ η₂)).continuousOn
  let Υ_η : ℝ := max M 1
  have hbound_D : ∀ x ∈ D.toSet, ‖fderiv ℝ (ocp.gradAugL η₁ η₂) x‖ ≤ Υ_η := fun x hx ↦
    (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM x hx : _ ≤ M).trans (le_max_left M 1)
  refine ⟨Υ_η, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun w d hseg α hα ↦ ?_⟩
  have hfd_bound : ∀ t ∈ Set.Icc (0 : ℝ) α,
      ‖fderiv ℝ (ocp.augLagrangian η₁ η₂) (w + t • d) -
        fderiv ℝ (ocp.augLagrangian η₁ η₂) w‖ ≤ Υ_η * t * ‖d‖ := fun t ht ↦ by
    rw [(ocp.hasFDerivAt_augLagrangian hStage hTerm hDyn η₁ η₂ (w + t • d)).fderiv,
      (ocp.hasFDerivAt_augLagrangian hStage hTerm hDyn η₁ η₂ w).fderiv,
      ← map_sub, LinearIsometryEquiv.norm_map]
    let φ := fun s : ℝ ↦ ocp.gradAugL η₁ η₂ (w + s • d)
    have hφ_d : ∀ s, HasDerivAt φ (fderiv ℝ (ocp.gradAugL η₁ η₂) (w + s • d) d) s := fun s ↦
      (hgAug.differentiable (by norm_num) (w + s • d)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_line w d s)
    have hmv := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le (f := φ)
      (C := Υ_η * ‖d‖) (fun s _ ↦ (hφ_d s).differentiableAt) (fun s hs ↦ by
        rw [(hφ_d s).deriv]
        exact ((fderiv ℝ (ocp.gradAugL η₁ η₂) (w + s • d)).le_opNorm d).trans
          (mul_le_mul_of_nonneg_right
            (hbound_D _ (hseg s ⟨hs.1, hs.2.trans (ht.2.trans hα.2)⟩)) (norm_nonneg d)))
      (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [show φ 0 = ocp.gradAugL η₁ η₂ w by simp [φ], sub_zero, Real.norm_of_nonneg ht.1] at hmv
    linarith [show (Υ_η * ‖d‖) * t = Υ_η * t * ‖d‖ by ring]
  have habs := Optimization.abs_sub_fderiv_le_of_fderiv_bound_segment hα.1
    (fun t _ ↦ hAug.differentiable (by norm_num) (w + t • d)) hfd_bound
  rw [(ocp.hasFDerivAt_augLagrangian hStage hTerm hDyn η₁ η₂ w).fderiv,
    InnerProductSpace.toDual_apply_apply] at habs
  linarith [(abs_le.mp habs).2, show Υ_η / 2 * α ^ 2 * ‖d‖ ^ 2 = (α ^ 2 * Υ_η / 2) * ‖d‖ ^ 2 by
    ring]

/-- Lower bound for `ocp.augLagrangian` on any nonempty compact domain `D`. -/
theorem exists_min_augL_on_compact (D : CompactDomain N n_x n_u) (hne : D.toSet.Nonempty)
    (η₁ η₂ : ℝ) : ∃ m : ℝ, ∀ w ∈ D.toSet, m ≤ ocp.augLagrangian η₁ η₂ w := by
  obtain ⟨w₀, _, hw₀⟩ := D.isCompact_toSet.exists_isMinOn hne
    (ocp.contDiff_augLagrangian hStage hTerm hDyn η₁ η₂).continuous.continuousOn
  exact ⟨ocp.augLagrangian η₁ η₂ w₀, fun w hw ↦ hw₀ hw⟩

private lemma continuous_augHessApprox_map (η₁ η₂ : ℝ) :
    Continuous (fun w : EuclideanSpace ℝ (KKTIdx N n_x n_u) ↦
      (augHessApprox η₁ η₂ (ocp.hessianL w)
        (ocp.constraintJac (kktPrimal w))).toEuclideanLin.toContinuousLinearMap) := by
  rw [show (fun w ↦ (augHessApprox η₁ η₂ (ocp.hessianL w)
      (ocp.constraintJac (kktPrimal w))).toEuclideanLin.toContinuousLinearMap) =
      fun w ↦ ((augGradMatrix η₁ η₂ (ocp.hessianL w)
        (ocp.constraintJac (kktPrimal w))).toEuclideanLin.toContinuousLinearMap).comp
          (fderiv ℝ ocp.gradL w) from funext fun w ↦ by
    ext v i; simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      ocp.fderiv_gradL_apply hStage hTerm hDyn w v, augHessApprox_def]
    exact congrArg (fun u ↦ u.ofLp i) (toEuclideanLin_mul_apply
      (augGradMatrix η₁ η₂ (ocp.hessianL w) (ocp.constraintJac (kktPrimal w)))
      (Matrix.fromBlocks (ocp.hessianL w) (ocp.constraintJac (kktPrimal w))ᵀ
        (ocp.constraintJac (kktPrimal w)) 0) v)]
  exact ((ContinuousLinearMap.compL ℝ _ _ _).continuous₂).comp
    ((isometry_toEuclideanCLM.continuous.comp
      (ocp.continuous_augGradMatrix_map hStage hTerm hDyn η₁ η₂)).prodMk
      ((ocp.contDiff_gradL hStage hTerm hDyn).continuous_fderiv (by norm_num)))

/-- Local asymptotic second-order Taylor expansion of `ocp.augLagrangian` at a KKT limit point. -/
theorem augL_taylor_littleO_at_limit (η₁ η₂ : ℝ)
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)} (hKKT : ocp.gradL wStar = 0)
    {w s : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hw : Tendsto w atTop (nhds wStar)) (hs : Tendsto s atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in atTop,
      |ocp.augLagrangian η₁ η₂ (w τ + s τ) - ocp.augLagrangian η₁ η₂ (w τ) -
        ⟪ocp.gradAugL η₁ η₂ (w τ), s τ⟫_ℝ -
        (1 / 2) * ⟪s τ, (augHessApprox η₁ η₂ (ocp.hessianL (w τ))
          (ocp.constraintJac (kktPrimal (w τ)))).toEuclideanLin (s τ)⟫_ℝ| ≤
        ε * ‖s τ‖ ^ 2 := by
  have hgAug := ocp.contDiff_gradAugL hStage hTerm hDyn η₁ η₂
  let Hexact := fderiv ℝ (ocp.gradAugL η₁ η₂)
  let Happ : EuclideanSpace ℝ (KKTIdx N n_x n_u) →
      (EuclideanSpace ℝ (KKTIdx N n_x n_u) →L[ℝ] EuclideanSpace ℝ (KKTIdx N n_x n_u)) :=
    fun x ↦ (augHessApprox η₁ η₂ (ocp.hessianL x)
      (ocp.constraintJac (kktPrimal x))).toEuclideanLin.toContinuousLinearMap
  have hEqStar : Hexact wStar = Happ wStar :=
    ocp.fderiv_gradAugL_at_kkt hStage hTerm hDyn η₁ η₂ hKKT
  obtain ⟨δ₁, hδ₁, hEball⟩ := Metric.continuousAt_iff.mp
    (ocp.continuous_fderiv_gradAugL hStage hTerm hDyn η₁ η₂).continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hAball⟩ := Metric.continuousAt_iff.mp
    (ocp.continuous_augHessApprox_map hStage hTerm hDyn η₁ η₂).continuousAt (ε / 2) (half_pos hε)
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  filter_upwards [Metric.tendsto_nhds.mp hw (δ / 2) (half_pos hδ),
    show ∀ᶠ τ in atTop, ‖s τ‖ < δ / 2 by
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp hs (δ / 2) (half_pos hδ)] with τ hwτ hsτ
  let x := w τ; let v := s τ; let A := Happ x
  have hseg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Hexact (x + t • v) - A‖ ≤ ε := fun t ht ↦ by
    have hdist_xt : dist (x + t • v) wStar < δ₁ := by
      rw [dist_eq_norm] at hwτ ⊢; rw [show x + t • v - wStar = (x - wStar) + t • v by abel]
      have h1 : ‖(x - wStar) + t • v‖ ≤ ‖x - wStar‖ + t * ‖v‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using
          norm_add_le (x - wStar) (t • v)
      linarith [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v), min_le_left δ₁ δ₂]
    rw [show Hexact (x + t • v) - A = (Hexact (x + t • v) - Hexact wStar) -
        (Happ x - Happ wStar) by rw [hEqStar]; abel]
    linarith [norm_sub_le (Hexact (x + t • v) - Hexact wStar) (Happ x - Happ wStar),
      (by simpa [dist_eq_norm] using hEball hdist_xt : ‖Hexact (x + t • v) - Hexact wStar‖ < ε / 2),
      (by simpa [dist_eq_norm] using hAball (lt_of_lt_of_le (lt_trans hwτ (half_lt_self hδ))
        (min_le_right _ _)) : ‖Happ x - Happ wStar‖ < ε / 2)]
  let φ : ℝ → EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
    fun t ↦ ocp.gradAugL η₁ η₂ (x + t • v) - ocp.gradAugL η₁ η₂ x - t • A v
  have hφ_d : ∀ t, HasDerivAt φ ((Hexact (x + t • v) - A) v) t := fun t ↦
    (((hgAug.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_line x v t)).sub_const _).sub (by simpa using (hasDerivAt_id t).smul_const (A v))
  have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖φ t‖ ≤ ε * ‖v‖ := fun t ht ↦ by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := ε * ‖v‖)
      (fun r _ ↦ (hφ_d r).differentiableAt)
      (fun r hr ↦ by
        rw [(hφ_d r).deriv]
        exact ((Hexact (x + r • v) - A).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hseg_bound r hr) (norm_nonneg v)))
      (Set.left_mem_Icc.mpr zero_le_one) ht
    rw [show φ 0 = 0 by simp [φ], sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmv
    exact hmv.trans (by simpa using mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ ε * ‖v‖))
  let ψ : ℝ → ℝ := fun t ↦ ocp.augLagrangian η₁ η₂ (x + t • v) - ocp.augLagrangian η₁ η₂ x -
    t * ⟪ocp.gradAugL η₁ η₂ x, v⟫_ℝ - (t ^ 2 / 2) * ⟪v, A v⟫_ℝ
  have hψ_d : ∀ t, HasDerivAt ψ ⟪φ t, v⟫_ℝ t := fun t ↦ by
    have hf1 := (ocp.hasFDerivAt_augLagrangian hStage hTerm hDyn η₁ η₂ (x + t • v)).comp_hasDerivAt
      t (hasDerivAt_line x v t)
    rw [InnerProductSpace.toDual_apply_apply] at hf1
    have hf3 : HasDerivAt (fun r : ℝ ↦ (r ^ 2 / 2) * ⟪v, A v⟫_ℝ) (t * ⟪v, A v⟫_ℝ) t := by
      simpa using (show HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring).mul_const ⟪v, A v⟫_ℝ
    exact (((hf1.sub_const _).sub
      (by simpa using (hasDerivAt_id t).mul_const ⟪ocp.gradAugL η₁ η₂ x, v⟫_ℝ)).sub
      hf3).congr_deriv (by
        simp only [φ, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
          real_inner_comm v (A v)])
  have hmv_ψ := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := ψ)
    (C := ε * ‖v‖ ^ 2) (fun t _ ↦ (hψ_d t).differentiableAt)
    (fun t ht ↦ by
      rw [(hψ_d t).deriv, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (hφ_bound t ht) (norm_nonneg v)).trans (by ring_nf; rfl)))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [show ψ 0 = 0 by simp [ψ], show ψ 1 = ocp.augLagrangian η₁ η₂ (x + v) -
      ocp.augLagrangian η₁ η₂ x - ⟪ocp.gradAugL η₁ η₂ x, v⟫_ℝ - (1 / 2) * ⟪v, A v⟫_ℝ by simp [ψ],
    sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hmv_ψ
  exact hmv_ψ

/-- Under `LocalLipschitzRegularity`, the primal Lagrangian Hessian is `Υ_L`-Lipschitz on `U`. -/
theorem l2_opNorm_hessianL_sub_le_of_localLipschitz
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))} {Υ_L : ℝ}
    (hLip : LocalLipschitzRegularity ocp wStar U Υ_L)
    {w w' : EuclideanSpace ℝ (KKTIdx N n_x n_u)} (hw : w ∈ U) (hw' : w' ∈ U) :
    ‖ocp.hessianL w - ocp.hessianL w'‖ ≤ Υ_L * ‖w - w'‖ := by
  rw [localLipschitzRegularity_iff] at hLip; rcases hLip with ⟨_, _, hΥpos, hL⟩
  have hLw := hL w hw w' hw'
  let Bdiff : StageHessianBlocks N n_x n_u :=
    { stage := fun k ↦
        ocp.stageHessian k (stagePrimal (kktPrimal w) k) (dualStage (kktDual w) k.succ) -
          ocp.stageHessian k (stagePrimal (kktPrimal w') k) (dualStage (kktDual w') k.succ)
      term := ocp.termHessian (primalState (kktPrimal w) (Fin.last N)) -
        ocp.termHessian (primalState (kktPrimal w') (Fin.last N))
      stage_symm := fun k ↦
        (ocp.isSymm_stageHessian hStage hDyn k _ _).sub (ocp.isSymm_stageHessian hStage hDyn k _ _)
      term_symm := (ocp.isSymm_termHessian hTerm _).sub (ocp.isSymm_termHessian hTerm _) }
  rw [show ocp.hessianL w - ocp.hessianL w' = blockDiagHessian Bdiff by
    rw [ocp.hessianL_eq_blockDiag hStage hTerm hDyn w,
      ocp.hessianL_eq_blockDiag hStage hTerm hDyn w']
    ext (⟨kr, jr⟩ | ⟨kr, jr⟩) (⟨kc, jc⟩ | ⟨kc, jc⟩) <;>
      simp only [Matrix.sub_apply, blockDiagHessian_apply_inl_inl, blockDiagHessian_apply_inl_inr,
        blockDiagHessian_apply_inr_inl, blockDiagHessian_apply_inr_inr, Bdiff] <;>
      split_ifs <;> simp]
  refine l2_opNorm_blockDiagHessian_le Bdiff (mul_nonneg (le_of_lt hΥpos) (norm_nonneg _))
    (fun k ↦ ?_) (hLw.2.trans (mul_le_mul_of_nonneg_left (by
      rw [← primalState_sub, ← kktPrimal_sub]
      exact (norm_primalState_le _ _).trans (norm_kktPrimal_le _)) (le_of_lt hΥpos)))
  set dz := stagePrimal (kktPrimal w) k - stagePrimal (kktPrimal w') k
  set dl := dualStage (kktDual w) k.succ - dualStage (kktDual w') k.succ
  have h1 : ‖dz‖ ≤ ‖kktPrimal (w - w')‖ := by
    simp only [dz, kktPrimal_sub, ← stagePrimal_sub]; exact norm_stagePrimal_le _ k
  have h2 : ‖dl‖ ≤ ‖kktDual (w - w')‖ := by
    simp only [dl, kktDual_sub, ← dualStage_sub]; exact norm_dualStage_le _ k.succ
  have hsq : ‖dz‖ ^ 2 + ‖dl‖ ^ 2 ≤ ‖w - w'‖ ^ 2 := by
    rw [norm_sq_kkt]; nlinarith [norm_nonneg dz, norm_nonneg (kktPrimal (w - w')),
      norm_nonneg dl, norm_nonneg (kktDual (w - w'))]
  exact (hLw.1 k).2.2.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (norm_nonneg _)])) (le_of_lt hΥpos))

/-- Global KKT linearization error bound near `wStar` under `LocalLipschitzRegularity`. -/
theorem norm_globalKKT_mul_sub_gradL_le_of_localLipschitz
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))} {Υ_L : ℝ}
    (hLip : LocalLipschitzRegularity ocp wStar U Υ_L) (hKKT : ocp.gradL wStar = 0)
    {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, wStar + t • (w - wStar) ∈ U)
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ) :
    ‖(globalKKT Hhat (ocp.constraintJac (kktPrimal w))).toEuclideanLin (w - wStar) -
        ocp.gradL w‖ ≤
      (‖Hhat - ocp.hessianL w‖ + 5 * Υ_L * ‖w - wStar‖) * ‖w - wStar‖ := by
  have hΥpos : 0 < Υ_L := ((localLipschitzRegularity_iff _ _ _ _).mp hLip).2.2.1
  have hgL := ocp.contDiff_gradL hStage hTerm hDyn
  set Δ := w - wStar; set Gw := ocp.constraintJac (kktPrimal w)
  let Kw := globalKKT (ocp.hessianL w) Gw
  have hwU : w ∈ U := by simpa [Δ] using hseg 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hterm1 : ‖(globalKKT Hhat Gw - Kw).toEuclideanLin Δ‖ ≤ ‖Hhat - ocp.hessianL w‖ * ‖Δ‖ := by
    rw [show globalKKT Hhat Gw - Kw = Matrix.fromBlocks (Hhat - ocp.hessianL w) 0 0 0 by
      dsimp only [Kw]; rw [globalKKT_def, globalKKT_def, fromBlocks_sub_fromBlocks]; simp]
    exact (norm_toEuclideanLin_le _ Δ).trans (mul_le_mul_of_nonneg_right
      (by simpa using norm_fromBlocks_zero_le (Hhat - ocp.hessianL w) 0 0) (norm_nonneg Δ))
  let φ : ℝ → EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
    fun t ↦ ocp.gradL (wStar + t • Δ) - t • Kw.toEuclideanLin Δ
  have hφ_d : ∀ t, HasDerivAt φ ((globalKKT (ocp.hessianL (wStar + t • Δ))
      (ocp.constraintJac (kktPrimal (wStar + t • Δ))) - Kw).toEuclideanLin Δ) t := fun t ↦
    (((hgL.differentiable (by norm_num) (wStar + t • Δ)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_line wStar Δ t)).sub
      (by simpa using (hasDerivAt_id t).smul_const (Kw.toEuclideanLin Δ))).congr_deriv (by
        rw [toEuclideanLin_sub_apply, globalKKT_def,
          ocp.fderiv_gradL_apply hStage hTerm hDyn (wStar + t • Δ) Δ])
  have hterm2 : ‖Kw.toEuclideanLin Δ - ocp.gradL w‖ ≤ 5 * Υ_L * ‖Δ‖ ^ 2 := by
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := φ)
      (C := 5 * Υ_L * ‖Δ‖ ^ 2) (fun t _ ↦ (hφ_d t).differentiableAt)
      (fun t ht ↦ by
        rw [(hφ_d t).deriv]; set xt := wStar + t • Δ; have hxtU : xt ∈ U := hseg t ht
        have hnorm_xt : ‖xt - w‖ ≤ ‖Δ‖ := by
          rw [show xt - w = -(1 - t) • Δ by simp only [xt, Δ, neg_smul, sub_smul, one_smul]; abel,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [ht.2])]
          nlinarith [ht.1, norm_nonneg Δ]
        set dH := ocp.hessianL xt - ocp.hessianL w; set dG := ocp.constraintJac (kktPrimal xt) - Gw
        have hH_lip : ‖dH‖ ≤ Υ_L * ‖Δ‖ :=
          (ocp.l2_opNorm_hessianL_sub_le_of_localLipschitz hStage hTerm hDyn hLip hxtU hwU).trans
            (mul_le_mul_of_nonneg_left hnorm_xt (le_of_lt hΥpos))
        have hG_lip : ‖dG‖ ≤ 2 * Υ_L * ‖Δ‖ :=
          (ocp.l2_opNorm_constraintJac_sub_le_of_localLipschitz hDyn hLip hxtU hwU).trans
            (mul_le_mul_of_nonneg_left (by
              rw [← kktPrimal_sub]; exact (norm_kktPrimal_le _).trans hnorm_xt) (by linarith))
        rw [show globalKKT (ocp.hessianL xt) (ocp.constraintJac (kktPrimal xt)) - Kw =
            Matrix.fromBlocks dH dGᵀ dG 0 by
          dsimp only [Kw, dH, dG]
          rw [globalKKT_def, globalKKT_def, fromBlocks_sub_fromBlocks, Matrix.transpose_sub,
            sub_self]]
        have hKnorm : ‖Matrix.fromBlocks dH dGᵀ dG 0‖ ≤ 5 * Υ_L * ‖Δ‖ := by
          have hb := norm_fromBlocks_zero_le dH dGᵀ dG; rw [l2_opNorm_transpose_eq] at hb; linarith
        exact (norm_toEuclideanLin_le _ Δ).trans
          ((mul_le_mul_of_nonneg_right hKnorm (norm_nonneg Δ)).trans (by ring_nf; rfl)))
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [show φ 0 = 0 by simp [φ, hKKT], show φ 1 = ocp.gradL w - Kw.toEuclideanLin Δ by simp [φ, Δ],
      sub_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one, norm_sub_rev] at hmv
    exact hmv
  rw [show (globalKKT Hhat Gw).toEuclideanLin Δ - ocp.gradL w =
      (globalKKT Hhat Gw - Kw).toEuclideanLin Δ + (Kw.toEuclideanLin Δ - ocp.gradL w) by
    rw [toEuclideanLin_sub_apply]; abel]
  linarith [norm_add_le ((globalKKT Hhat Gw - Kw).toEuclideanLin Δ)
    (Kw.toEuclideanLin Δ - ocp.gradL w), show (‖Hhat - ocp.hessianL w‖ + 5 * Υ_L * ‖Δ‖) * ‖Δ‖ =
      ‖Hhat - ocp.hessianL w‖ * ‖Δ‖ + 5 * Υ_L * ‖Δ‖ ^ 2 by ring]

end FullSmooth

/-- Under `CompactnessRegularity`, `‖ocp.hessianL w'‖ ≤ Υ_U` for every `w' ∈ D.toSet`. -/
theorem l2_opNorm_hessianL_le_on_compact
    {w d : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)} {D : CompactDomain N n_x n_u} {Υ_U : ℝ}
    (hCR : CompactnessRegularity ocp w d D Υ_U) (hΥ : 0 ≤ Υ_U)
    {w' : EuclideanSpace ℝ (KKTIdx N n_x n_u)} (hw' : w' ∈ D.toSet) :
    ‖ocp.hessianL w'‖ ≤ Υ_U := by
  rw [compactnessRegularity_iff] at hCR; rw [CompactDomain.mem_toSet_iff] at hw'
  rcases hCR with ⟨_, hStage, hTerm, hDyn, hHStage, _, hHTerm⟩
  rw [ocp.hessianL_eq_blockDiag hStage hTerm hDyn w']
  exact l2_opNorm_blockDiagHessian_le _ hΥ
    (fun k ↦ hHStage k (stagePrimal (kktPrimal w') k) (hw'.1 k)
      (dualStage (kktDual w') k.succ) (hw'.2.2 k.succ))
    (hHTerm (primalState (kktPrimal w') (Fin.last N)) hw'.2.1)

end NonlinearOCP

end Papers.arxiv_2609_33206
