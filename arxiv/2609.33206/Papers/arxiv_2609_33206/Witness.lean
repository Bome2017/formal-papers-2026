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

public import Papers.arxiv_2609_33206.SubproblemWellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Concrete Non-Vacuous Instance for AOTD Standing Assumptions and Algorithm 1

Constructs a concrete, non-degenerate finite-horizon linear-quadratic optimal control problem
($N = 2$ stages, $M = 2$ subproblems, $n_x = n_u = 1$) together with a complete Algorithm 1
execution (`witnessExec`) starting away from the unique nonzero KKT point `witnessKKTPoint` and
converging in one exact unit Newton step under standard Lean axioms.

## Main declarations

- `witnessOCP`, `witnessPartition`, `witnessTuning`, `witnessDomain`, `witnessKKTPoint`,
  `witnessExec`
- `exists_nonvacuous_aotd_instance`
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator BigOperators
open Filter Topology

namespace Papers.arxiv_2609_33206

/-! ### 1. Concrete Optimal Control Problem, Partition, Tuning, and Compact Domain -/

/-- Concrete two-stage scalar-state, scalar-control linear-quadratic optimal control problem:
stage cost $\frac{1}{2}(\|x_k\|^2 + \|u_k\|^2)$, terminal cost $\frac{1}{2}\|x_2\|^2$,
dynamics $x_{k+1} = u_k$, and nonzero initial state $\bar{x}_0 = 1$. -/
noncomputable def witnessOCP : NonlinearOCP 2 1 1 where
  xBar0 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  stageCost _ x u := (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖u‖ ^ 2)
  termCost x := (1 / 2 : ℝ) * ‖x‖ ^ 2
  dyn _ _ u := u

/-- Two-subproblem partition $0 < 1 < 2$ of the horizon $[0, 2]$. -/
def witnessPartition : HorizonPartition 2 2 where
  knots i := i.val
  knot_zero := rfl
  knot_last := rfl
  strictMono _ _ h := h

/-- Concrete Algorithm 1 tuning constants satisfying $\beta \in (0, 1/2)$, $\delta \in (0, 1)$,
$\varrho_b, \varrho_\epsilon > 0$, $\nu > 1$, and $\mu = 1024 = \bar{\mu}(1, 1, 2)$. -/
noncomputable def witnessTuning : AOTDTuning where
  β := 1 / 4
  δ := 1 / 2
  ϱ_b := 1
  ϱ_ε := 1
  ν := 2
  μ := 1024
  β_pos := by norm_num
  β_lt_half := by norm_num
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  ϱ_b_pos := by norm_num
  ϱ_ε_pos := by norm_num
  one_lt_ν := by norm_num
  μ_pos := by norm_num

/-- Compact product domain consisting of closed balls of radius $2$ around the origin. -/
noncomputable def witnessDomain : CompactDomain 2 1 1 where
  ZStage _ := Metric.closedBall 0 2
  ZTerm := Metric.closedBall 0 2
  LamStage _ := Metric.closedBall 0 2
  compact_ZStage _ := isCompact_closedBall 0 2
  compact_ZTerm := isCompact_closedBall 0 2
  compact_LamStage _ := isCompact_closedBall 0 2

/-- Unique nonzero KKT point of `witnessOCP`: $x_0 = 1$, $\lambda_0 = -1$, and all other primal
and dual coordinates equal to $0$. -/
noncomputable def witnessKKTPoint : EuclideanSpace ℝ (KKTIdx 2 1 1) :=
  EuclideanSpace.single (Sum.inl (Sum.inl ((0 : Fin 3), (0 : Fin 1)))) (1 : ℝ) -
    EuclideanSpace.single (Sum.inr ((0 : Fin 3), (0 : Fin 1))) (1 : ℝ)

/-! ### 2. Private Smoothness, Derivative, and Matrix Helpers for `witnessOCP` -/

section WitnessCalculus

private def witnessHessianBlocks : StageHessianBlocks 2 1 1 where
  stage _ := 1
  term := 1
  stage_symm _ := Matrix.isSymm_one
  term_symm := Matrix.isSymm_one

private def witnessConstraintJac : Matrix (DualIdx 2 1) (PrimalIdx 2 1 1) ℝ :=
  dynamicsJacobian (L := 2) (n_x := 1) (n_u := 1) (fun _ ↦ 0) (fun _ ↦ 1)

private lemma norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i)).elim
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι)]

private lemma kktPrimal_fromBlocks {L n_x n_u : ℕ}
    (A : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (B : Matrix (PrimalIdx L n_x n_u) (DualIdx L n_x) ℝ)
    (C : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ)
    (D : Matrix (DualIdx L n_x) (DualIdx L n_x) ℝ)
    (w : EuclideanSpace ℝ (KKTIdx L n_x n_u)) :
    kktPrimal ((Matrix.fromBlocks A B C D).toEuclideanLin w) =
      A.toEuclideanLin (kktPrimal w) + B.toEuclideanLin (kktDual w) := by
  ext p
  rw [kktPrimal_ofLp, WithLp.ofLp_add, Pi.add_apply]
  have hw : w.ofLp = Sum.elim (kktPrimal w).ofLp (kktDual w).ofLp := by
    funext idx; rcases idx with q | q <;> simp
  change ((Matrix.fromBlocks A B C D).mulVec w.ofLp) (Sum.inl p) =
    (A.mulVec (kktPrimal w).ofLp) p + (B.mulVec (kktDual w).ofLp) p
  rw [hw, Matrix.fromBlocks_mulVec]; rfl

private lemma kktDual_fromBlocks {L n_x n_u : ℕ}
    (A : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (B : Matrix (PrimalIdx L n_x n_u) (DualIdx L n_x) ℝ)
    (C : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ)
    (D : Matrix (DualIdx L n_x) (DualIdx L n_x) ℝ)
    (w : EuclideanSpace ℝ (KKTIdx L n_x n_u)) :
    kktDual ((Matrix.fromBlocks A B C D).toEuclideanLin w) =
      C.toEuclideanLin (kktPrimal w) + D.toEuclideanLin (kktDual w) := by
  ext d
  rw [kktDual_ofLp, WithLp.ofLp_add, Pi.add_apply]
  have hw : w.ofLp = Sum.elim (kktPrimal w).ofLp (kktDual w).ofLp := by
    funext idx; rcases idx with q | q <;> simp
  change ((Matrix.fromBlocks A B C D).mulVec w.ofLp) (Sum.inr d) =
    (C.mulVec (kktPrimal w).ofLp) d + (D.mulVec (kktDual w).ofLp) d
  rw [hw, Matrix.fromBlocks_mulVec]; rfl

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin v = v := by
  ext j; change ((1 : Matrix ι ι ℝ).mulVec v.ofLp) j = v.ofLp j; simp

private lemma witnessOCP_stageCost_eq (k : Fin 2) :
    (fun zu : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      witnessOCP.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) =
      fun zu ↦ (1 / 2 : ℝ) * ⟪zu, zu⟫_ℝ := by
  funext zu
  rw [real_inner_self_eq_norm_sq]
  change (1 / 2 : ℝ) * (‖(WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j) :
      EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
    ‖(WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) =
    (1 / 2 : ℝ) * ‖zu‖ ^ 2
  congr 1; simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

private lemma witnessOCP_termCost_eq :
    witnessOCP.termCost = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
  funext x; rw [real_inner_self_eq_norm_sq]; rfl

private noncomputable def stageProjRCLM :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun zu ↦ WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }

private lemma witnessOCP_contDiff_stage :
    ∀ k : Fin 2, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      witnessOCP.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) := fun k ↦ by
  rw [witnessOCP_stageCost_eq k]
  exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)

private lemma witnessOCP_contDiff_term : ContDiff ℝ 3 witnessOCP.termCost := by
  rw [witnessOCP_termCost_eq]
  exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id contDiff_id)

private lemma witnessOCP_contDiff_dyn :
    ∀ k : Fin 2, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      witnessOCP.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))) := fun _ ↦ stageProjRCLM.contDiff

private lemma witnessOCP_stageA (k : Fin 2) (x u : EuclideanSpace ℝ (Fin 1)) :
    witnessOCP.stageA k x u = 0 := by
  rw [NonlinearOCP.stageA_def, show (fun x' ↦ witnessOCP.dyn k x' u) = fun _ ↦ u from rfl,
    (hasFDerivAt_const (𝕜 := ℝ) u x).fderiv]
  ext i j; rw [linearMapToMatrix_apply]; simp

private lemma witnessOCP_stageB (k : Fin 2) (x u : EuclideanSpace ℝ (Fin 1)) :
    witnessOCP.stageB k x u = 1 := by
  rw [NonlinearOCP.stageB_def, show (fun u' ↦ witnessOCP.dyn k x u') = id from rfl, fderiv_id]
  ext i j; rw [linearMapToMatrix_apply]; fin_cases i; fin_cases j; simp

private lemma hasFDerivAt_half_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ) (InnerProductSpace.toDual ℝ E x) x := by
  have hi := (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have hlin : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id x, id x)).comp
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) =
      InnerProductSpace.toDual ℝ E x := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm v x]
    ring
  rwa [hlin] at hi

private lemma gradient_termCost (x : EuclideanSpace ℝ (Fin 1)) :
    gradient witnessOCP.termCost x = x := by
  have h : HasFDerivAt witnessOCP.termCost (InnerProductSpace.toDual ℝ _ x) x := by
    rw [witnessOCP_termCost_eq]; exact hasFDerivAt_half_inner_self x
  exact (hasGradientAt_iff_hasFDerivAt.mpr h).gradient

private lemma witnessOCP_termHessian (x : EuclideanSpace ℝ (Fin 1)) :
    witnessOCP.termHessian x = 1 := by
  rw [NonlinearOCP.termHessian_def, show gradient witnessOCP.termCost = id from
    funext gradient_termCost, fderiv_id]
  ext i j; rw [linearMapToMatrix_apply]; fin_cases i; fin_cases j; simp

private def embedInrStage (lam : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 fun | Sum.inl _ => 0 | Sum.inr j => lam.ofLp j

private lemma gradient_stageLagrangian (k : Fin 2) (lamNext : EuclideanSpace ℝ (Fin 1))
    (zu : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    gradient (witnessOCP.stageLagrangian k lamNext) zu = zu - embedInrStage lamNext := by
  have heq : witnessOCP.stageLagrangian k lamNext = fun y ↦
      (1 / 2 : ℝ) * ⟪y, y⟫_ℝ - ⟪embedInrStage lamNext, y⟫_ℝ := by
    funext y; rw [NonlinearOCP.stageLagrangian_def]
    have h1 := congrFun (witnessOCP_stageCost_eq k) y; dsimp only at h1; rw [h1]; congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      embedInrStage, witnessOCP]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      ⟪embedInrStage lamNext, y⟫_ℝ) (InnerProductSpace.toDual ℝ _ (embedInrStage lamNext)) zu := by
    rw [show (fun y ↦ ⟪embedInrStage lamNext, y⟫_ℝ) =
        InnerProductSpace.toDual ℝ _ (embedInrStage lamNext) from
      funext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply]]
    exact (InnerProductSpace.toDual ℝ _ (embedInrStage lamNext)).hasFDerivAt
  have hfd : HasFDerivAt (witnessOCP.stageLagrangian k lamNext)
      (InnerProductSpace.toDual ℝ _ (zu - embedInrStage lamNext)) zu := by
    rw [heq]; convert (hasFDerivAt_half_inner_self zu).sub hlin using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma witnessOCP_stageHessian (k : Fin 2) (zu : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (lamNext : EuclideanSpace ℝ (Fin 1)) : witnessOCP.stageHessian k zu lamNext = 1 := by
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ y - embedInrStage lamNext)
      (ContinuousLinearMap.id ℝ _) zu := (hasFDerivAt_id zu).sub_const _
  rw [NonlinearOCP.stageHessian_def, show gradient (witnessOCP.stageLagrangian k lamNext) =
      fun y ↦ y - embedInrStage lamNext from funext (gradient_stageLagrangian k lamNext),
    hfd.fderiv]
  ext i j; rw [linearMapToMatrix_apply]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp

private lemma blockDiagHessian_eq_one {L n_x n_u : ℕ} (B : StageHessianBlocks L n_x n_u)
    (hStage : ∀ k, B.stage k = 1) (hTerm : B.term = 1) : blockDiagHessian B = 1 := by
  ext r c
  rcases r with ⟨kr, jr⟩ | ⟨kr, jr⟩ <;> rcases c with ⟨kc, jc⟩ | ⟨kc, jc⟩
  · simp only [blockDiagHessian_apply_inl_inl, hStage, hTerm, Matrix.one_apply, Sum.inl.injEq,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  · simp [hStage]
  · simp [hStage]
  · simp only [blockDiagHessian_apply_inr_inr, hStage, Matrix.one_apply, Sum.inr.injEq,
      Prod.mk.injEq]
    split_ifs <;> simp_all

private lemma blockDiagHessian_witnessHessianBlocks :
    blockDiagHessian witnessHessianBlocks = 1 :=
  blockDiagHessian_eq_one witnessHessianBlocks (fun _ ↦ rfl) rfl

private lemma witnessOCP_hessianL (w : EuclideanSpace ℝ (KKTIdx 2 1 1)) :
    witnessOCP.hessianL w = 1 := by
  rw [witnessOCP.hessianL_eq_blockDiag witnessOCP_contDiff_stage witnessOCP_contDiff_term
    witnessOCP_contDiff_dyn w]
  exact blockDiagHessian_eq_one _ (fun k ↦ witnessOCP_stageHessian k _ _) (witnessOCP_termHessian _)

private lemma witnessOCP_constraintJac (z : EuclideanSpace ℝ (PrimalIdx 2 1 1)) :
    witnessOCP.constraintJac z = witnessConstraintJac := by
  rw [witnessOCP.constraintJac_eq_dynamicsJacobian witnessOCP_contDiff_dyn z]
  dsimp only [witnessConstraintJac]
  congr 1 <;> funext k
  · exact witnessOCP_stageA k _ _
  · exact witnessOCP_stageB k _ _

private lemma inner_gradLPrimal_witness (z v : EuclideanSpace ℝ (PrimalIdx 2 1 1))
    (lam : EuclideanSpace ℝ (DualIdx 2 1)) :
    ⟪witnessOCP.gradLPrimal (kktPair z lam), v⟫_ℝ =
      (∑ k : Fin 2, ⟪stagePrimal z k - embedInrStage (dualStage lam k.succ),
        stagePrimal v k⟫_ℝ) +
      ⟪primalState z (Fin.last 2), primalState v (Fin.last 2)⟫_ℝ +
      ∑ k : Fin 3, ⟪dualStage lam k, primalState v k⟫_ℝ := by
  rw [witnessOCP.inner_gradLPrimal_eq_sum_stage witnessOCP_contDiff_stage
    witnessOCP_contDiff_term witnessOCP_contDiff_dyn z v lam]
  congr 2
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ContDiff ℝ 3 (witnessOCP.stageLagrangian k (dualStage lam k.succ)) := by
      rw [show witnessOCP.stageLagrangian k (dualStage lam k.succ) = fun zu ↦
          witnessOCP.stageCost k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)) -
          ⟪dualStage lam k.succ, witnessOCP.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
            (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))⟫_ℝ from
        funext (witnessOCP.stageLagrangian_def k (dualStage lam k.succ))]
      exact (witnessOCP_contDiff_stage k).sub
        (ContDiff.inner ℝ contDiff_const (witnessOCP_contDiff_dyn k))
    rw [(hasGradientAt_iff_hasFDerivAt.mp
      (hc.differentiable (by norm_num) _).hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply, gradient_stageLagrangian]
  · rw [(hasGradientAt_iff_hasFDerivAt.mp
      (witnessOCP_contDiff_term.differentiable (by norm_num) _).hasGradientAt).fderiv,
      InnerProductSpace.toDual_apply_apply, gradient_termCost]

private lemma witnessOCP_gradL_zero :
    witnessOCP.gradL 0 = -(EuclideanSpace.single (Sum.inr ((0 : Fin 3), (0 : Fin 1))) (1 : ℝ)) := by
  have hst0 : ∀ k : Fin 2, stagePrimal (0 : EuclideanSpace ℝ (PrimalIdx 2 1 1)) k = 0 :=
    fun k ↦ by ext (j | j) <;> simp
  have hemb0 : embedInrStage (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext (j | j) <;> simp [embedInrStage]
  have hprim : witnessOCP.gradLPrimal 0 = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [show (0 : EuclideanSpace ℝ (KKTIdx 2 1 1)) = kktPair 0 0 from kktPair_zero.symm,
      inner_gradLPrimal_witness]
    simp [hst0, hemb0]
  have hdual : witnessOCP.gradLDual 0 =
      -(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)) := by
    rw [witnessOCP.gradLDual_eq_constraint witnessOCP_contDiff_stage witnessOCP_contDiff_term
      witnessOCP_contDiff_dyn 0]
    ext ⟨k, j⟩; fin_cases j; rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun m ↦ ?_) k
    · rw [NonlinearOCP.dualStage_constraint_zero]; simp [witnessOCP]
    · rw [NonlinearOCP.dualStage_constraint_succ]; simp [witnessOCP, Fin.succ_ne_zero]
  rw [← kktPair_kktPrimal_kktDual (witnessOCP.gradL 0), NonlinearOCP.kktPrimal_gradL,
    NonlinearOCP.kktDual_gradL, hprim, hdual]
  ext idx; rcases idx with p | d <;> simp

private lemma witnessOCP_gradL_kktPoint : witnessOCP.gradL witnessKKTPoint = 0 := by
  have hkkt_st : ∀ k : Fin 3, primalState (kktPrimal witnessKKTPoint) k =
      if k = 0 then WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) else 0 := fun k ↦ by
    ext j; fin_cases j; fin_cases k <;> simp [witnessKKTPoint]
  have hkkt_ct : ∀ k : Fin 2, primalCtrl (kktPrimal witnessKKTPoint) k = 0 := fun k ↦ by
    ext j; fin_cases j; fin_cases k <;> simp [witnessKKTPoint]
  have hkkt_dl : ∀ k : Fin 3, dualStage (kktDual witnessKKTPoint) k =
      if k = 0 then WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) else 0 := fun k ↦ by
    ext j; fin_cases j; fin_cases k <;> simp [witnessKKTPoint]
  have hprim : witnessOCP.gradLPrimal witnessKKTPoint = 0 := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [← kktPair_kktPrimal_kktDual witnessKKTPoint, inner_gradLPrimal_witness]
    simp only [inner_zero_left, Fin.sum_univ_two, Fin.sum_univ_three, Fin.last, Fin.isValue,
      hkkt_dl, hkkt_st, ↓reduceIte, Fin.succ_ne_zero]
    have hst0 : stagePrimal (kktPrimal witnessKKTPoint) 0 =
        WithLp.toLp 2 (fun c : Fin 1 ⊕ Fin 1 ↦ match c with | Sum.inl _ => 1 | Sum.inr _ => 0) := by
      ext (j | j) <;> fin_cases j <;> simp [witnessKKTPoint]
    have hst1 : stagePrimal (kktPrimal witnessKKTPoint) 1 = 0 := by
      ext (j | j) <;> fin_cases j <;> simp [witnessKKTPoint]
    have hemb0 : embedInrStage (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext (j | j) <;> simp [embedInrStage]
    rw [hst0, hst1, hemb0]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  have hdual : witnessOCP.gradLDual witnessKKTPoint = 0 := by
    rw [witnessOCP.gradLDual_eq_constraint witnessOCP_contDiff_stage witnessOCP_contDiff_term
      witnessOCP_contDiff_dyn witnessKKTPoint]
    ext ⟨k, j⟩; fin_cases j; rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun m ↦ ?_) k
    · rw [NonlinearOCP.dualStage_constraint_zero, hkkt_st 0]; simp [witnessOCP]
    · rw [NonlinearOCP.dualStage_constraint_succ, hkkt_st, hkkt_ct]
      simp [witnessOCP, Fin.succ_ne_zero]
  rw [← kktPair_kktPrimal_kktDual (witnessOCP.gradL witnessKKTPoint), NonlinearOCP.kktPrimal_gradL,
    NonlinearOCP.kktDual_gradL, hprim, hdual, kktPair_zero]

end WitnessCalculus

/-! ### 3. Partition Window Geometry, Local/Global Residuals, Descent, and Armijo Step -/

section WitnessAlgorithm

private lemma witnessPartition_coreMem_knot (i : Fin 2) :
    witnessPartition.coreMem i (witnessPartition.knots i.castSucc) := by
  rw [HorizonPartition.coreMem_iff]; fin_cases i <;> simp [witnessPartition]

private lemma witnessPartition_windowStart_two (i : Fin 2) :
    witnessPartition.windowStart i 2 = 0 := by
  by_contra hne
  have hdist := witnessPartition.coreMem_dist_left (witnessPartition_coreMem_knot i)
    (Nat.pos_of_ne_zero hne)
  have hk : witnessPartition.knots i.castSucc ≤ 1 := by fin_cases i <;> simp [witnessPartition]
  omega

private lemma witnessPartition_windowEnd_two (i : Fin 2) :
    witnessPartition.windowEnd i 2 = 2 := by
  have hle := witnessPartition.windowEnd_le i 2
  by_contra hne
  have hdist := witnessPartition.coreMem_dist_right (witnessPartition_coreMem_knot i) (b := 2)
    (by omega)
  omega

private noncomputable def unitKktStep (L : ℕ) : EuclideanSpace ℝ (KKTIdx L 1 1) :=
  EuclideanSpace.single (Sum.inl (Sum.inl ((0 : Fin (L + 1)), (0 : Fin 1)))) (1 : ℝ) -
    EuclideanSpace.single (Sum.inr ((0 : Fin (L + 1)), (0 : Fin 1))) (1 : ℝ)

private noncomputable def unitKktRhs (L : ℕ) : EuclideanSpace ℝ (KKTIdx L 1 1) :=
  -(EuclideanSpace.single (Sum.inr ((0 : Fin (L + 1)), (0 : Fin 1))) (1 : ℝ))

private lemma dynamicsJacobian_transpose_neg_single_zero (L : ℕ) :
    (dynamicsJacobian (L := L) (n_x := 1) (n_u := 1)
        (fun _ ↦ 0) (fun _ ↦ 1)).transpose.toEuclideanLin
      (-(EuclideanSpace.single ((0 : Fin (L + 1)), (0 : Fin 1)) (1 : ℝ))) =
      -(EuclideanSpace.single (Sum.inl ((0 : Fin (L + 1)), (0 : Fin 1))) (1 : ℝ)) := by
  ext idx
  rcases idx with ⟨k, j⟩ | ⟨k, j⟩
  · fin_cases j; rw [← primalState_ofLp]
    refine Fin.lastCases ?_ (fun m ↦ ?_) k
    · rw [primalState_dynamicsJacobian_transpose_last]; simp
    · rw [primalState_dynamicsJacobian_transpose_castSucc]; simp
  · fin_cases j; rw [← primalCtrl_ofLp, primalCtrl_dynamicsJacobian_transpose]
    have hz : dualStage (-(EuclideanSpace.single ((0 : Fin (L + 1)), (0 : Fin 1)) (1 : ℝ)))
        k.succ = 0 := by ext r; fin_cases r; simp [Fin.succ_ne_zero]
    rw [hz, map_zero, neg_zero]; simp

private lemma globalKKT_unitKktStep_add_rhs (L : ℕ) :
    (globalKKT (1 : Matrix (PrimalIdx L 1 1) (PrimalIdx L 1 1) ℝ)
      (dynamicsJacobian (L := L) (n_x := 1) (n_u := 1) (fun _ ↦ 0) (fun _ ↦ 1))).toEuclideanLin
        (unitKktStep L) + unitKktRhs L = 0 := by
  let G := dynamicsJacobian (L := L) (n_x := 1) (n_u := 1) (fun _ ↦ 0) (fun _ ↦ 1)
  have hprim_d : kktPrimal (unitKktStep L) =
      EuclideanSpace.single (Sum.inl ((0 : Fin (L + 1)), (0 : Fin 1))) (1 : ℝ) := by
    ext idx; rcases idx with ⟨k, j⟩ | ⟨k, j⟩ <;> simp [unitKktStep]
  have hdual_d : kktDual (unitKktStep L) =
      -(EuclideanSpace.single ((0 : Fin (L + 1)), (0 : Fin 1)) (1 : ℝ)) := by
    ext ⟨k, j⟩; simp [unitKktStep]
  have hG_d : G.toEuclideanLin (kktPrimal (unitKktStep L)) =
      EuclideanSpace.single ((0 : Fin (L + 1)), (0 : Fin 1)) (1 : ℝ) := by
    ext ⟨k, j⟩; fin_cases j; rw [← dualStage_ofLp]
    refine Fin.cases ?_ (fun m ↦ ?_) k
    · rw [dualStage_dynamicsJacobian_zero, hprim_d]; simp
    · rw [dualStage_dynamicsJacobian_succ, hprim_d]; simp [Fin.succ_ne_zero]
  have hGt_d : G.transpose.toEuclideanLin (kktDual (unitKktStep L)) =
      -(EuclideanSpace.single (Sum.inl ((0 : Fin (L + 1)), (0 : Fin 1))) (1 : ℝ)) := by
    rw [hdual_d]; exact dynamicsJacobian_transpose_neg_single_zero L
  have hprim_r : kktPrimal (unitKktRhs L) = 0 := by ext p; simp [unitKktRhs]
  have hdual_r : kktDual (unitKktRhs L) =
      -(EuclideanSpace.single ((0 : Fin (L + 1)), (0 : Fin 1)) (1 : ℝ)) := by
    ext d; simp [unitKktRhs]
  rw [← kktPair_kktPrimal_kktDual ((globalKKT 1 G).toEuclideanLin (unitKktStep L) + unitKktRhs L),
    kktPrimal_add, kktDual_add, globalKKT_def, kktPrimal_fromBlocks, kktDual_fromBlocks,
    toEuclideanLin_one, hG_d, hprim_d, hGt_d, add_neg_cancel, hprim_r, add_zero, hdual_r,
    map_zero, LinearMap.zero_apply, add_zero, add_neg_cancel, kktPair_zero]

private lemma globalResidual_witness_zero :
    globalResidual (blockDiagHessian witnessHessianBlocks)
      (witnessOCP.constraintJac (kktPrimal 0)) (witnessOCP.gradL 0) witnessKKTPoint = 0 := by
  rw [globalResidual_def, blockDiagHessian_witnessHessianBlocks, witnessOCP_constraintJac,
    witnessOCP_gradL_zero]
  exact globalKKT_unitKktStep_add_rhs 2

private lemma localResidual_witness_zero (i : Fin 2) :
    localResidual witnessOCP witnessPartition i 2 witnessTuning.μ witnessHessianBlocks 0
      (decomposeSubproblem witnessPartition i 2 witnessKKTPoint) = 0 := by
  have hStart := witnessPartition_windowStart_two i
  have hdec : decomposeSubproblem witnessPartition i 2 witnessKKTPoint =
      unitKktStep (witnessPartition.windowLen i 2) := by
    ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
    · rw [decomposeSubproblem_state]
      simp only [witnessKKTPoint, unitKktStep, WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, sub_zero, Sum.inl.injEq, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_zero, hStart, zero_add]
    · rw [decomposeSubproblem_ctrl]; simp [witnessKKTPoint, unitKktStep]
    · rw [decomposeSubproblem_dual]
      simp only [witnessKKTPoint, unitKktStep, WithLp.ofLp_sub, Pi.sub_apply, PiLp.ofLp_single,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_sub, Sum.inr.injEq, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_zero, hStart, zero_add]
  have hrhs : localQPRhs witnessPartition i 2 (witnessOCP.gradL 0) =
      unitKktRhs (witnessPartition.windowLen i 2) := by
    rw [witnessOCP_gradL_zero]; ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
    · rw [localQPRhs_primal, decomposeSubproblem_state]; simp [unitKktRhs]
    · rw [localQPRhs_primal, decomposeSubproblem_ctrl]; simp [unitKktRhs]
    · rw [localQPRhs_dual, decomposeSubproblem_dual]
      simp only [hStart, lt_self_iff_false, and_false, ↓reduceIte, unitKktRhs, WithLp.ofLp_neg,
        Pi.neg_apply, PiLp.ofLp_single, Pi.single_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_zero, zero_add]
  rw [localResidual_def, localKKT_def, localModifiedHessian_def, localConstraintJac_def, hdec, hrhs]
  have hH : blockDiagHessian
      (localStageHessianBlocks witnessPartition i 2 witnessTuning.μ witnessHessianBlocks) = 1 := by
    refine blockDiagHessian_eq_one _ (fun k ↦ by simp [witnessHessianBlocks]) ?_
    rw [localStageHessianBlocks_term]
    have hnot : ¬ witnessPartition.windowEnd i 2 < 2 := by
      rw [witnessPartition_windowEnd_two i]; omega
    simp [hnot, witnessHessianBlocks]
  rw [hH]
  simp only [witnessOCP_stageA, witnessOCP_stageB]
  exact globalKKT_unitKktStep_add_rhs (witnessPartition.windowLen i 2)

private lemma localResidual_witness_kktPoint (i : Fin 2) :
    localResidual witnessOCP witnessPartition i 2 witnessTuning.μ witnessHessianBlocks
      witnessKKTPoint (decomposeSubproblem witnessPartition i 2 0) = 0 := by
  have hd0 : decomposeSubproblem witnessPartition i 2
      (0 : EuclideanSpace ℝ (KKTIdx 2 1 1)) = 0 := by
    ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩ <;> simp
  have hr0 : localQPRhs witnessPartition i 2 (witnessOCP.gradL witnessKKTPoint) = 0 := by
    rw [witnessOCP_gradL_kktPoint]; ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
    · rw [localQPRhs_primal, decomposeSubproblem_state]; simp
    · rw [localQPRhs_primal, decomposeSubproblem_ctrl]; simp
    · rw [localQPRhs_dual, decomposeSubproblem_dual]; simp
  rw [localResidual_def, hd0, hr0, map_zero, add_zero]

private lemma witnessOCP_inner_gradAugL_zero :
    ⟪witnessOCP.gradAugL 2 1 0, witnessKKTPoint⟫_ℝ = -1 := by
  rw [witnessOCP.gradAugL_eq_mul_gradL witnessOCP_contDiff_stage witnessOCP_contDiff_term
    witnessOCP_contDiff_dyn 2 1 0, witnessOCP_hessianL, witnessOCP_constraintJac,
    witnessOCP_gradL_zero, augGradMatrix_def]
  have hg_prim : kktPrimal (-(EuclideanSpace.single (Sum.inr ((0 : Fin 3), (0 : Fin 1)))
      (1 : ℝ) : EuclideanSpace ℝ (KKTIdx 2 1 1))) = 0 := by ext p; simp
  have hg_dual : kktDual (-(EuclideanSpace.single (Sum.inr ((0 : Fin 3), (0 : Fin 1)))
      (1 : ℝ) : EuclideanSpace ℝ (KKTIdx 2 1 1))) =
      -(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)) := by ext d; simp
  have hsmul : ((2 : ℝ) • witnessConstraintJac.transpose).toEuclideanLin
      (-(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ))) =
      (2 : ℝ) • (witnessConstraintJac.transpose.toEuclideanLin
        (-(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)))) := by
    ext j; change (((2 : ℝ) • witnessConstraintJac.transpose).mulVec _) j = _
    rw [Matrix.smul_mulVec]; rfl
  have hGt_lam : witnessConstraintJac.transpose.toEuclideanLin
      (-(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ))) =
      -(EuclideanSpace.single (Sum.inl ((0 : Fin 3), (0 : Fin 1))) (1 : ℝ)) :=
    dynamicsJacobian_transpose_neg_single_zero 2
  have hw_prim : kktPrimal witnessKKTPoint =
      EuclideanSpace.single (Sum.inl ((0 : Fin 3), (0 : Fin 1))) (1 : ℝ) := by
    ext p; rcases p with ⟨k, j⟩ | ⟨k, j⟩ <;> simp [witnessKKTPoint]
  have hw_dual : kktDual witnessKKTPoint =
      -(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)) := by
    ext d; simp [witnessKKTPoint]
  rw [inner_kkt, kktPrimal_fromBlocks, kktDual_fromBlocks, hg_prim, hg_dual, map_zero, map_zero,
    zero_add, zero_add, toEuclideanLin_one, hsmul, hGt_lam, hw_prim, hw_dual, inner_smul_left,
    inner_neg_left, inner_neg_left, inner_neg_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  simp; norm_num

private lemma witnessOCP_armijoStepSize_zero :
    armijoStepSize witnessOCP 2 1 witnessTuning.β witnessTuning.δ 0 witnessKKTPoint = 1 := by
  have haug0 : witnessOCP.augLagrangian 2 1 0 = 1 := by
    rw [NonlinearOCP.augLagrangian_def, NonlinearOCP.lagrangian_def, NonlinearOCP.obj_def]
    have hp : witnessOCP.gradLPrimal 0 = 0 := by
      rw [NonlinearOCP.gradLPrimal_def, witnessOCP_gradL_zero]; ext p; simp
    have hd : witnessOCP.gradLDual 0 =
        -(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)) := by
      rw [NonlinearOCP.gradLDual_def, witnessOCP_gradL_zero]; ext d; simp
    rw [hp, hd, norm_zero, norm_neg, norm_single_one]; simp [witnessOCP]
  have haug1 : witnessOCP.augLagrangian 2 1 witnessKKTPoint = 1 / 2 := by
    rw [NonlinearOCP.augLagrangian_def, NonlinearOCP.lagrangian_def, NonlinearOCP.obj_def]
    have hp : witnessOCP.gradLPrimal witnessKKTPoint = 0 := by
      rw [NonlinearOCP.gradLPrimal_def, witnessOCP_gradL_kktPoint, kktPrimal_zero]
    have hd : witnessOCP.gradLDual witnessKKTPoint = 0 := by
      rw [NonlinearOCP.gradLDual_def, witnessOCP_gradL_kktPoint, kktDual_zero]
    have hc : witnessOCP.constraint (kktPrimal witnessKKTPoint) = 0 := by
      rw [← witnessOCP.gradLDual_eq_constraint witnessOCP_contDiff_stage witnessOCP_contDiff_term
        witnessOCP_contDiff_dyn witnessKKTPoint, hd]
    have hst : ∀ k : Fin 3, ‖primalState (kktPrimal witnessKKTPoint) k‖ ^ 2 =
        if k = 0 then 1 else 0 := fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases k <;> simp [witnessKKTPoint]
    have hct : ∀ k : Fin 2, ‖primalCtrl (kktPrimal witnessKKTPoint) k‖ ^ 2 = 0 := fun k ↦ by
      rw [EuclideanSpace.norm_sq_eq]; fin_cases k <;> simp [witnessKKTPoint]
    rw [hp, hd, hc, inner_zero_right, add_zero, norm_zero]
    simp only [Fin.sum_univ_two, Fin.isValue, witnessOCP, Fin.castSucc_zero, Fin.castSucc_one,
      hst, hct, ↓reduceIte, Fin.one_eq_zero_iff, Fin.last_eq_zero_iff, OfNat.ofNat_ne_zero,
      Nat.reduceEqDiff]
    norm_num
  rw [armijoStepSize_def]
  have hexp : Optimization.backtrackArmijoExp
      (fun α ↦ witnessOCP.augLagrangian 2 1 (0 + α • witnessKKTPoint))
      witnessTuning.δ witnessTuning.β ⟪witnessOCP.gradAugL 2 1 0, witnessKKTPoint⟫_ℝ = 0 := by
    apply Optimization.backtrackArmijoExp_eq_zero
    simp only [one_smul, zero_add, zero_smul, haug0, haug1, witnessOCP_inner_gradAugL_zero,
      witnessTuning]
    norm_num
  rw [hexp, pow_zero]

private lemma controllabilityMatrix_witness_mul_transpose (k : ℕ) (hk : k + 1 ≤ 2) :
    controllabilityMatrix (L := 2) (n_x := 1) (n_u := 1) (fun _ ↦ 0) (fun _ ↦ 1) k 1 hk *
      (controllabilityMatrix (L := 2) (n_x := 1) (n_u := 1)
        (fun _ ↦ 0) (fun _ ↦ 1) k 1 hk).transpose = 1 := by
  ext r c; fin_cases r; fin_cases c; simp [Matrix.mul_apply, Fintype.sum_prod_type]

private lemma witnessConstraintJac_minRowSingularValue_pos :
    0 < witnessConstraintJac.minRowSingularValue := by
  have hpos : 0 < sigmaMinLower 1 1 2 := sigmaMinLower_pos one_pos (by decide) (by norm_num)
  refine lt_of_lt_of_le hpos ?_
  refine sigmaMinLower_le_dynamicsJacobian (L := 2) (n_x := 1) (n_u := 1)
    (fun _ ↦ 0) (fun _ ↦ 1) one_pos le_rfl le_rfl (by norm_num)
    (fun _ ↦ ⟨by simp, l2_opNorm_one_le.trans (by norm_num)⟩) (fun k hk ↦ ⟨1, le_rfl, le_rfl,
      fun y ↦ by
        rw [controllabilityMatrix_witness_mul_transpose k hk, toEuclideanLin_one,
          real_inner_self_eq_norm_sq, one_mul]⟩)

private noncomputable def witnessEps : ℝ :=
  epsMax 1 witnessConstraintJac 1 witnessTuning.β 2 1

private lemma witnessEps_pos : 0 < witnessEps :=
  epsMax_pos 1 witnessConstraintJac one_pos witnessConstraintJac_minRowSingularValue_pos
    witnessTuning.β_lt_half (by norm_num) one_pos

private noncomputable def witnessSeq : ℕ → EuclideanSpace ℝ (KKTIdx 2 1 1)
  | 0 => 0
  | _ + 1 => witnessKKTPoint

private noncomputable def witnessDirSeq : ℕ → EuclideanSpace ℝ (KKTIdx 2 1 1)
  | 0 => witnessKKTPoint
  | _ + 1 => 0

private lemma witness_cap_eq (τ : ℕ) :
    capGlobalTol witnessEps
      (epsMax (blockDiagHessian witnessHessianBlocks)
        (witnessOCP.constraintJac (kktPrimal (witnessSeq τ))) 1 witnessTuning.β 2 1)
      witnessTuning.ν = witnessEps := by
  rw [blockDiagHessian_witnessHessianBlocks, witnessOCP_constraintJac, capGlobalTol_def]
  change (if witnessEps < witnessEps then witnessEps / witnessTuning.ν else witnessEps) = witnessEps
  simp

private noncomputable def witnessAccTrace (τ : ℕ) :
    AccuracyLoopTrace witnessOCP witnessPartition Nat.zero_lt_two witnessTuning 1
      witnessHessianBlocks (witnessSeq τ)
      (capGlobalTol witnessEps
        (epsMax (blockDiagHessian witnessHessianBlocks)
          (witnessOCP.constraintJac (kktPrimal (witnessSeq τ))) 1 witnessTuning.β 2 1)
        witnessTuning.ν)
      (fun _ ↦ 1) (fun _ ↦ 2) where
  numFails := 0
  εLoc _ _ := 1
  bLoc _ _ := 2
  dLoc _ i := decomposeSubproblem witnessPartition i 2 (witnessDirSeq τ)
  εLoc_zero := rfl
  bLoc_zero := rfl
  local_res _ i := by
    rw [localResidualCond_iff]
    cases τ with
    | zero =>
      simp only [witnessSeq, witnessDirSeq]
      rw [localResidual_witness_zero i, norm_zero, one_mul]; exact norm_nonneg _
    | succ _ =>
      simp only [witnessSeq, witnessDirSeq]
      rw [localResidual_witness_kktPoint i, norm_zero, one_mul]; exact norm_nonneg _
  fail_before k := Fin.elim0 k
  εLoc_step k := Fin.elim0 k
  bLoc_step k := Fin.elim0 k
  pass_last := by
    rw [globalAccuracyCond_iff, witness_cap_eq τ, composeDirections_decomposeSubproblem]
    have hpsi_pos : 0 < psiConst (blockDiagHessian witnessHessianBlocks)
        (witnessOCP.constraintJac (kktPrimal (witnessSeq τ))) 1 := by
      rw [blockDiagHessian_witnessHessianBlocks, witnessOCP_constraintJac]
      exact lt_of_lt_of_le (by norm_num) (twenty_le_psiConst 1 witnessConstraintJac one_pos
        witnessConstraintJac_minRowSingularValue_pos)
    cases τ with
    | zero =>
      simp only [witnessSeq, witnessDirSeq]
      rw [globalResidual_witness_zero, norm_zero]
      exact div_nonneg (mul_nonneg (le_of_lt witnessEps_pos) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (le_of_lt hpsi_pos))
    | succ _ =>
      simp only [witnessSeq, witnessDirSeq]
      rw [globalResidual_def, witnessOCP_gradL_kktPoint, map_zero, add_zero, norm_zero]; simp

private lemma witnessAccTrace_outDir (τ : ℕ) : (witnessAccTrace τ).outDir = witnessDirSeq τ := by
  rw [AccuracyLoopTrace.outDir_def]
  exact composeDirections_decomposeSubproblem witnessPartition Nat.zero_lt_two
    (fun _ ↦ 2) (witnessDirSeq τ)

private noncomputable def witnessDescentTrace (τ : ℕ) :
    DescentLoopTrace witnessOCP witnessPartition Nat.zero_lt_two witnessTuning 1
      witnessHessianBlocks (witnessSeq τ) 2 1
      (capGlobalTol witnessEps
        (epsMax (blockDiagHessian witnessHessianBlocks)
          (witnessOCP.constraintJac (kktPrimal (witnessSeq τ))) 1 witnessTuning.β 2 1)
        witnessTuning.ν)
      (fun _ ↦ 1) (fun _ ↦ 2) where
  numDescentFails := 0
  η₁ _ := 2
  η₂ _ := 1
  ε _ := capGlobalTol witnessEps
    (epsMax (blockDiagHessian witnessHessianBlocks)
      (witnessOCP.constraintJac (kktPrimal (witnessSeq τ))) 1 witnessTuning.β 2 1)
    witnessTuning.ν
  εLocStart _ _ := 1
  bLocStart _ _ := 2
  inner _ := witnessAccTrace τ
  η₁_zero := rfl
  η₂_zero := rfl
  ε_zero := rfl
  εLocStart_zero := rfl
  bLocStart_zero := rfl
  εLocStart_step j := Fin.elim0 j
  bLocStart_step j := Fin.elim0 j
  descent_fail j := Fin.elim0 j
  η₁_step j := Fin.elim0 j
  η₂_step j := Fin.elim0 j
  ε_step j := Fin.elim0 j
  descent_pass := by
    rw [globalDescentCond_iff]
    change ⟪witnessOCP.gradAugL 2 1 (witnessSeq τ), (witnessAccTrace τ).outDir⟫_ℝ ≤
      -(1 / 2) * ‖witnessOCP.gradL (witnessSeq τ)‖ ^ 2
    rw [witnessAccTrace_outDir τ]
    cases τ with
    | zero =>
      simp only [witnessSeq, witnessDirSeq]
      rw [witnessOCP_inner_gradAugL_zero, witnessOCP_gradL_zero, norm_neg, norm_single_one]
      norm_num
    | succ _ =>
      simp only [witnessSeq, witnessDirSeq]
      rw [witnessOCP_gradL_kktPoint, inner_zero_right, norm_zero]; norm_num

/-- Complete Algorithm 1 execution on `witnessOCP` starting at $w^0 = 0 \ne w^\ast$ and reaching
$w^1 = w^\ast$ in one exact unit Armijo step, then staying at $w^\tau = w^\ast$ for $\tau \ge 1$.
-/
noncomputable def witnessExec :
    AOTDExecution witnessOCP witnessPartition Nat.zero_lt_two witnessTuning 1 where
  w := witnessSeq
  B _ := witnessHessianBlocks
  η₁In _ := 2
  η₂In _ := 1
  εIn _ := witnessEps
  εLocIn _ _ := 1
  bLocIn _ _ := 2
  η₁_zero_pos := by norm_num
  η₂_zero_pos := by norm_num
  ε_zero_pos := witnessEps_pos
  εLoc_zero_pos _ := by norm_num
  bLoc_zero_pos _ := by decide
  loop := witnessDescentTrace
  η₁_carry _ := rfl
  η₂_carry _ := rfl
  ε_carry τ := (witness_cap_eq τ).symm
  εLoc_carry _ := rfl
  bLoc_carry _ := rfl
  w_step τ := by
    change witnessSeq (τ + 1) = witnessSeq τ +
      armijoStepSize witnessOCP 2 1 witnessTuning.β witnessTuning.δ (witnessSeq τ)
        (witnessAccTrace τ).outDir • (witnessAccTrace τ).outDir
    rw [witnessAccTrace_outDir τ]
    cases τ with
    | zero =>
      simp only [witnessSeq, witnessDirSeq]
      rw [witnessOCP_armijoStepSize_zero, one_smul, zero_add]
    | succ _ =>
      simp only [witnessSeq, witnessDirSeq, smul_zero, add_zero]

end WitnessAlgorithm

/-! ### 4. Verification of All Standing Assumptions 1--6 and Non-Degeneracy -/

section WitnessTheorem

private lemma norm_witnessKKTPoint_le_two : ‖witnessKKTPoint‖ ≤ 2 := by
  have hsq : ‖witnessKKTPoint‖ ^ 2 = 2 := by
    rw [norm_sq_kkt]
    have hp : kktPrimal witnessKKTPoint =
        EuclideanSpace.single (Sum.inl ((0 : Fin 3), (0 : Fin 1))) (1 : ℝ) := by
      ext p; rcases p with ⟨k, j⟩ | ⟨k, j⟩ <;> simp [witnessKKTPoint]
    have hd : kktDual witnessKKTPoint =
        -(EuclideanSpace.single ((0 : Fin 3), (0 : Fin 1)) (1 : ℝ)) := by
      ext d; simp [witnessKKTPoint]
    rw [hp, hd, norm_neg, norm_single_one, norm_single_one]; norm_num
  nlinarith [norm_nonneg witnessKKTPoint]

private lemma mem_witnessDomain_of_norm_le {w : EuclideanSpace ℝ (KKTIdx 2 1 1)}
    (hw : ‖w‖ ≤ 2) : w ∈ witnessDomain.toSet := by
  rw [CompactDomain.mem_toSet_iff]
  refine ⟨fun k ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [witnessDomain, Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖stagePrimal (kktPrimal w) k‖ ^ 2 ≤ ‖kktPrimal w‖ ^ 2 := by
      rw [norm_sq_stagePrimal, norm_sq_primal]
      linarith [Finset.single_le_sum (f := fun j : Fin 3 ↦ ‖primalState (kktPrimal w) j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k.castSucc),
        Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖primalCtrl (kktPrimal w) j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)]
    have h2 : ‖stagePrimal (kktPrimal w) k‖ ≤ ‖kktPrimal w‖ := by
      nlinarith [norm_nonneg (stagePrimal (kktPrimal w) k), norm_nonneg (kktPrimal w)]
    exact (h2.trans (norm_kktPrimal_le w)).trans hw
  · rw [witnessDomain, Metric.mem_closedBall, dist_zero_right]
    exact ((norm_primalState_le (kktPrimal w) (Fin.last 2)).trans (norm_kktPrimal_le w)).trans hw
  · rw [witnessDomain, Metric.mem_closedBall, dist_zero_right]
    exact ((norm_dualStage_le (kktDual w) k).trans (norm_kktDual_le w)).trans hw

/-- Concrete non-vacuity witness showing that all standing assumptions (Assumptions 1--6),
the terminal regularization threshold $\bar{\mu} \le \mu$, Algorithm 1 execution (`witnessExec`),
asymptotic convergence to a stationary KKT point, and non-degeneracy ($w^0 \ne w^\ast$,
$\nabla\mathcal{L}(w^0) \ne 0$) are jointly satisfiable on a two-stage, two-subproblem optimal
control problem. -/
theorem exists_nonvacuous_aotd_instance :
    UniformReducedHessian witnessOCP witnessExec.w witnessExec.B 1 ∧
    UniformControllability witnessOCP witnessExec.w 1 1 ∧
    UniformBoundedness witnessOCP witnessExec.w witnessExec.B 2 ∧
    CompactnessRegularity witnessOCP witnessExec.w witnessExec.dir witnessDomain 2 ∧
    ModifiedHessianVanishes witnessOCP witnessExec.w witnessExec.B ∧
    LocalLipschitzRegularity witnessOCP witnessKKTPoint Set.univ 1 ∧
    muBar 1 1 2 ≤ witnessTuning.μ ∧
    Tendsto witnessExec.w atTop (nhds witnessKKTPoint) ∧
    witnessOCP.gradL witnessKKTPoint = 0 ∧
    witnessExec.w 0 ≠ witnessKKTPoint ∧
    witnessOCP.gradL (witnessExec.w 0) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, witnessOCP_gradL_kktPoint, ?_, ?_⟩
  · -- Assumption 1: Uniform reduced-Hessian lower bound with γ_RH = 1.
    rw [uniformReducedHessian_iff]
    refine ⟨one_pos, fun _ ↦ (reducedHessianLowerBound_iff _ _ _).mpr fun v _ ↦ ?_⟩
    change 1 * ‖v‖ ^ 2 ≤ ⟪v, (blockDiagHessian witnessHessianBlocks).toEuclideanLin v⟫_ℝ
    rw [blockDiagHessian_witnessHessianBlocks, toEuclideanLin_one, real_inner_self_eq_norm_sq,
      one_mul]
  · -- Assumption 2: Uniform controllability with γ_C = 1, t_C = 1.
    rw [uniformControllability_iff]
    refine ⟨one_pos, le_rfl, le_rfl, by decide, fun τ k hk ↦ ⟨1, le_rfl, le_rfl, fun y ↦ ?_⟩⟩
    have hA : (fun j : Fin 2 ↦ witnessOCP.stageA j
        (primalState (kktPrimal (witnessExec.w τ)) j.castSucc)
        (primalCtrl (kktPrimal (witnessExec.w τ)) j)) = fun _ ↦ 0 :=
      funext fun j ↦ witnessOCP_stageA j _ _
    have hB : (fun j : Fin 2 ↦ witnessOCP.stageB j
        (primalState (kktPrimal (witnessExec.w τ)) j.castSucc)
        (primalCtrl (kktPrimal (witnessExec.w τ)) j)) = fun _ ↦ 1 :=
      funext fun j ↦ witnessOCP_stageB j _ _
    dsimp only
    rw [hA, hB, controllabilityMatrix_witness_mul_transpose k hk, toEuclideanLin_one,
      real_inner_self_eq_norm_sq, one_mul]
  · -- Assumption 3: Uniform boundedness with Υ_U = 2.
    rw [uniformBoundedness_iff]
    refine ⟨le_rfl, fun _ ↦ ⟨fun _ ↦ ⟨l2_opNorm_one_le.trans (by norm_num),
      by rw [witnessOCP_stageA, norm_zero]; norm_num,
      by rw [witnessOCP_stageB]; exact l2_opNorm_one_le.trans (by norm_num)⟩,
      l2_opNorm_one_le.trans (by norm_num)⟩⟩
  · -- Assumption 4: Compactness and C³ regularity on witnessDomain.
    rw [compactnessRegularity_iff]
    refine ⟨fun τ α hα ↦ ?_, witnessOCP_contDiff_stage, witnessOCP_contDiff_term,
      witnessOCP_contDiff_dyn,
      fun _ _ _ _ _ ↦ by rw [witnessOCP_stageHessian]; exact l2_opNorm_one_le.trans (by norm_num),
      fun _ _ _ ↦ ⟨by rw [witnessOCP_stageA, norm_zero]; norm_num,
        by rw [witnessOCP_stageB]; exact l2_opNorm_one_le.trans (by norm_num)⟩,
      fun _ _ ↦ by rw [witnessOCP_termHessian]; exact l2_opNorm_one_le.trans (by norm_num)⟩
    rw [AOTDExecution.dir_def]
    change witnessSeq τ + α • (witnessAccTrace τ).outDir ∈ witnessDomain.toSet
    rw [witnessAccTrace_outDir τ]
    refine mem_witnessDomain_of_norm_le ?_
    cases τ with
    | zero =>
      simp only [witnessSeq, witnessDirSeq, zero_add, norm_smul, Real.norm_of_nonneg hα.1]
      linarith [mul_le_mul_of_nonneg_right hα.2 (norm_nonneg witnessKKTPoint),
        norm_witnessKKTPoint_le_two]
    | succ _ =>
      simp only [witnessSeq, witnessDirSeq, smul_zero, add_zero]
      exact norm_witnessKKTPoint_le_two
  · -- Assumption 5: Vanishing Hessian modification error.
    rw [modifiedHessianVanishes_iff]
    have hzero : (fun τ ↦ ‖witnessOCP.hessianL (witnessExec.w τ) -
        blockDiagHessian (witnessExec.B τ)‖) = fun _ ↦ (0 : ℝ) := funext fun τ ↦ by
      change ‖witnessOCP.hessianL (witnessSeq τ) - blockDiagHessian witnessHessianBlocks‖ = 0
      rw [witnessOCP_hessianL, blockDiagHessian_witnessHessianBlocks, sub_self, norm_zero]
    rw [hzero]; exact tendsto_const_nhds
  · -- Assumption 6: Local Lipschitz regularity on Set.univ with Υ_L = 1.
    rw [localLipschitzRegularity_iff]
    refine ⟨isOpen_univ, Set.mem_univ _, one_pos, fun _ _ _ _ ↦ ⟨fun _ ↦ ⟨
      by rw [witnessOCP_stageA, witnessOCP_stageA, sub_self, norm_zero, one_mul]
         exact norm_nonneg _,
      by rw [witnessOCP_stageB, witnessOCP_stageB, sub_self, norm_zero, one_mul]
         exact norm_nonneg _,
      by rw [witnessOCP_stageHessian, witnessOCP_stageHessian, sub_self, norm_zero, one_mul]
         exact Real.sqrt_nonneg _⟩,
      by rw [witnessOCP_termHessian, witnessOCP_termHessian, sub_self, norm_zero, one_mul]
         exact norm_nonneg _⟩⟩
  · -- Regularization threshold: muBar 1 1 2 = 1024 ≤ witnessTuning.μ.
    rw [muBar_def]; change 32 * (2 : ℝ) ^ (4 * 1 + 1) / 1 ≤ 1024; norm_num
  · -- Convergence of iterates to witnessKKTPoint.
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun τ hτ ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hτ; rfl
  · -- Non-degeneracy: initial iterate differs from witnessKKTPoint.
    intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (KKTIdx 2 1 1) ↦
      u.ofLp (Sum.inl (Sum.inl ((0 : Fin 3), (0 : Fin 1))))) heq
    change (0 : ℝ) = witnessKKTPoint.ofLp (Sum.inl (Sum.inl ((0 : Fin 3), (0 : Fin 1)))) at h0
    simp [witnessKKTPoint] at h0
  · -- Non-degeneracy: initial Lagrangian gradient is nonzero.
    change witnessOCP.gradL 0 ≠ 0
    rw [witnessOCP_gradL_zero]
    intro heq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (KKTIdx 2 1 1) ↦
      u.ofLp (Sum.inr ((0 : Fin 3), (0 : Fin 1)))) heq
    simp at h0

end WitnessTheorem

end Papers.arxiv_2609_33206
