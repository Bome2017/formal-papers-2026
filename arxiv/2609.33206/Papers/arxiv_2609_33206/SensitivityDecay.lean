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

public import PaperLib.NumericalAnalysis.LinearAlgebra.BandedInverseDecay
public import Papers.arxiv_2609_33206.SubproblemWellPosedness

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stage Bandwidth, Symmetry, and Exponential Boundary Sensitivity Decay

Formalizes the local KKT structural properties and exponential boundary sensitivity decay
(Theorem 4.1 of Na et al., used in Lemma 1 of `arXiv:2609.33206`), proved under standard Lean
axioms:

1. **Stage bandwidth and symmetry**: `localKKT` is symmetric and has stage bandwidth `1` with
   respect to `kktStage`.
2. **Exact boundary perturbation identity**: `localKKT` applied to the difference between the
   exact local direction `exactLocalDir` and the window restriction of `exactNewtonDir` is
   supported solely on stage `0` (vanishing when $m_1^i = 0$) and stage $L$ (vanishing when
   $m_2^i = N$).
3. **Exponential sensitivity decay**: via `Matrix.norm_stageProj_inv_mulVec_le_of_isSymm`, we
   establish `local_sensitivity_stage_bound` with uniform horizon-, subproblem-, and
   iteration-independent constants `sensitivityConst` and `sensitivityRate`.

## Main declarations

- `kktStage`, `isSymm_localKKT`, `hasStageBandwidth_localKKT`
- `exactLocalDir`, `exactLocalDir_def`, `localKKT_exactLocalDir`, `localResidual_exactLocalDir`,
  `localResidualCond_exactLocalDir`, `globalKKT_exactNewtonDir`, `globalResidual_eq_globalKKT_sub`,
  `localResidual_eq_localKKT_sub`, `bdry_norm_sq_add_le`
- `sensitivityRate`, `sensitivityRate_pos`, `sensitivityRate_lt_one`,
  `sensitivityConst`, `sensitivityConst_pos`, `local_sensitivity_stage_bound`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### 1. Stage Bandwidth, Symmetry, and Exact Local Direction -/

section StageBandwidthAndExactLocal

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖M.transpose‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma l2_opNorm_topRight_stage_le {n_x n_u : ℕ}
    (S : Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ) :
    ‖Matrix.of (fun (r : Fin n_x) (c : Fin n_u) ↦ S (Sum.inl r) (Sum.inr c))‖ ≤ ‖S‖ := by
  let Q : Matrix (Fin n_x) (Fin n_u) ℝ := Matrix.of fun r c ↦ S (Sum.inl r) (Sum.inr c)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun u ↦ ?_
  change ‖Q.toEuclideanLin u‖ ≤ ‖S‖ * ‖u‖
  let zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) := WithLp.toLp 2 (Sum.elim 0 u.ofLp)
  have hzu : ‖zu‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [zu, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hle : ‖Q.toEuclideanLin u‖ ≤ ‖S.toEuclideanLin zu‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hmatch : ∀ r : Fin n_x,
        (Q.toEuclideanLin u).ofLp r = (S.toEuclideanLin zu).ofLp (Sum.inl r) := fun r ↦ by
      change (Q.mulVec u.ofLp) r = (S.mulVec zu.ofLp) (Sum.inl r)
      simp [Q, zu, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    simp_rw [hmatch]
    have hnn : 0 ≤ ∑ j : Fin n_u, ‖(S.toEuclideanLin zu).ofLp (Sum.inr j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact hle.trans ((norm_toEuclideanLin_le S zu).trans_eq (by rw [hzu]))

private lemma toEuclideanLin_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hcomp : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = (A * A⁻¹).toEuclideanLin v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hcomp : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = (A⁻¹ * A).toEuclideanLin v := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma kktPrimal_globalKKT_toEuclideanLin {L n_x n_u : ℕ}
    (Hhat : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (G : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ)
    (v : EuclideanSpace ℝ (KKTIdx L n_x n_u)) :
    kktPrimal ((globalKKT Hhat G).toEuclideanLin v) =
      Hhat.toEuclideanLin (kktPrimal v) + G.transpose.toEuclideanLin (kktDual v) := by
  ext i; rw [kktPrimal_ofLp, WithLp.ofLp_add, Pi.add_apply]
  change ((globalKKT Hhat G).mulVec v.ofLp) (Sum.inl i) =
    (Hhat.mulVec (kktPrimal v).ofLp) i + (G.transpose.mulVec (kktDual v).ofLp) i
  rw [globalKKT_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]

private lemma kktDual_globalKKT_toEuclideanLin {L n_x n_u : ℕ}
    (Hhat : Matrix (PrimalIdx L n_x n_u) (PrimalIdx L n_x n_u) ℝ)
    (G : Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ)
    (v : EuclideanSpace ℝ (KKTIdx L n_x n_u)) :
    kktDual ((globalKKT Hhat G).toEuclideanLin v) = G.toEuclideanLin (kktPrimal v) := by
  ext i; rw [kktDual_ofLp]
  change ((globalKKT Hhat G).mulVec v.ofLp) (Sum.inr i) = (G.mulVec (kktPrimal v).ofLp) i
  rw [globalKKT_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

/-- Every local saddle-point KKT matrix `localKKT` is symmetric. -/
theorem isSymm_localKKT {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    (localKKT ocp P i b μ B z).IsSymm := by
  rw [localKKT_def, globalKKT_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_transpose, Matrix.transpose_zero,
    localModifiedHessian_def, (isSymm_blockDiagHessian _).eq]

private lemma not_one_lt_dist_of_succ {a b : ℕ} (h : a + 1 = b) : ¬ 1 < Nat.dist a b := by
  rw [Nat.dist_eq_sub_of_le (by omega)]; omega

/-- Every local saddle-point KKT matrix `localKKT` has stage bandwidth `1` relative to
`kktStage`. -/
theorem hasStageBandwidth_localKKT {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    (localKKT ocp P i b μ B z).HasStageBandwidth kktStage 1 := by
  rw [Matrix.hasStageBandwidth_iff]; intro r c hdist
  rw [localKKT_def, globalKKT_def]
  rcases r with (⟨kr, jr⟩ | ⟨kr, jr⟩) | ⟨kr, jr⟩ <;>
    rcases c with (⟨kc, jc⟩ | ⟨kc, jc⟩) | ⟨kc, jc⟩ <;>
    simp only [kktStage_state, kktStage_ctrl, kktStage_dual] at hdist <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, localModifiedHessian_def,
      localConstraintJac_def, blockDiagHessian_apply_inl_inl, blockDiagHessian_apply_inl_inr,
      blockDiagHessian_apply_inr_inl, blockDiagHessian_apply_inr_inr, dynamicsJacobian_apply_inl,
      dynamicsJacobian_apply_inr, Matrix.zero_apply]
  · by_cases h1 : kr = kc
    · subst h1; simp at hdist
    · simp [h1]
  · by_cases h1 : kr.val = kc.val
    · rw [h1, Nat.dist_self] at hdist; omega
    · simp [h1]
  · by_cases h1 : kc = kr
    · subst h1; simp at hdist
    · by_cases h2 : kr.val + 1 = kc.val
      · exact (not_one_lt_dist_of_succ h2 hdist).elim
      · simp [h1, h2]
  · by_cases h1 : kr.val = kc.val
    · rw [h1, Nat.dist_self] at hdist; omega
    · simp [h1]
  · by_cases h1 : kr = kc
    · subst h1; simp at hdist
    · simp [h1]
  · by_cases h1 : kr.val + 1 = kc.val
    · exact (not_one_lt_dist_of_succ h1 hdist).elim
    · simp [h1]
  · by_cases h1 : kr = kc
    · subst h1; simp at hdist
    · by_cases h2 : kc.val + 1 = kr.val
      · rw [Nat.dist_comm] at hdist; exact (not_one_lt_dist_of_succ h2 hdist).elim
      · simp [h1, h2]
  · by_cases h1 : kc.val + 1 = kr.val
    · rw [Nat.dist_comm] at hdist; exact (not_one_lt_dist_of_succ h1 hdist).elim
    · simp [h1]

/-- Exact solution $(\Delta\tilde{\bm{\omega}}_i^\ast, \Delta\tilde{\bm{\zeta}}_i^\ast) =
-(\Gamma_i^\tau)^{-1}\nabla\mathcal{L}_{\mathrm{QP}}^{(i),\tau}$ of the local quadratic
subproblem on window $[m_1^i, m_2^i]$ with zero interface boundary perturbations. -/
noncomputable def exactLocalDir {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  -((localKKT ocp P i b μ B (kktPrimal w))⁻¹.toEuclideanLin (localQPRhs P i b (ocp.gradL w)))

theorem exactLocalDir_def {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    exactLocalDir ocp P i b μ B w =
      -((localKKT ocp P i b μ B (kktPrimal w))⁻¹.toEuclideanLin
        (localQPRhs P i b (ocp.gradL w))) := by rfl

/-- Exact global Newton system identity $\Gamma (\Delta\bm{z}, \Delta\bm{\lambda}) =
-\nabla\mathcal{L}$. -/
theorem globalKKT_exactNewtonDir {N n_x n_u : ℕ}
    {Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    {G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ}
    (hU : IsUnit (globalKKT Hhat G)) (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    (globalKKT Hhat G).toEuclideanLin (exactNewtonDir Hhat G gL) = -gL := by
  rw [exactNewtonDir_def, map_neg, toEuclideanLin_mul_inv hU]

/-- Residual difference identity $\bm{r}(\tilde{\bm{d}}) = \Gamma (\tilde{\bm{d}} - \bm{s})$. -/
theorem globalResidual_eq_globalKKT_sub {N n_x n_u : ℕ}
    {Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    {G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ}
    (hU : IsUnit (globalKKT Hhat G)) (gL d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    globalResidual Hhat G gL d =
      (globalKKT Hhat G).toEuclideanLin (d - exactNewtonDir Hhat G gL) := by
  rw [globalResidual_def, map_sub, globalKKT_exactNewtonDir hU, sub_neg_eq_add]

/-- Exact local KKT system identity $\Gamma_i \bm{d}_i^\ast =
-\nabla\mathcal{L}_{\mathrm{QP}}^{(i)}$. -/
theorem localKKT_exactLocalDir {N M n_x n_u : ℕ} {ocp : NonlinearOCP N n_x n_u}
    {P : HorizonPartition N M} {i : Fin M} {b : ℕ} {μ : ℝ}
    {B : StageHessianBlocks N n_x n_u} {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hU : IsUnit (localKKT ocp P i b μ B (kktPrimal w))) :
    (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin (exactLocalDir ocp P i b μ B w) =
      -(localQPRhs P i b (ocp.gradL w)) := by
  rw [exactLocalDir_def, map_neg, toEuclideanLin_mul_inv hU]

/-- The exact local solution has zero local KKT residual. -/
theorem localResidual_exactLocalDir {N M n_x n_u : ℕ} {ocp : NonlinearOCP N n_x n_u}
    {P : HorizonPartition N M} {i : Fin M} {b : ℕ} {μ : ℝ}
    {B : StageHessianBlocks N n_x n_u} {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hU : IsUnit (localKKT ocp P i b μ B (kktPrimal w))) :
    localResidual ocp P i b μ B w (exactLocalDir ocp P i b μ B w) = 0 := by
  rw [localResidual_def, localKKT_exactLocalDir hU, neg_add_cancel]

/-- The exact local solution satisfies `localResidualCond` for every tolerance `ε_i ≥ 0`. -/
theorem localResidualCond_exactLocalDir {N M n_x n_u : ℕ} {ocp : NonlinearOCP N n_x n_u}
    {P : HorizonPartition N M} {i : Fin M} {b : ℕ} {μ : ℝ}
    {B : StageHessianBlocks N n_x n_u} {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hU : IsUnit (localKKT ocp P i b μ B (kktPrimal w))) {ε_i : ℝ} (hε : 0 ≤ ε_i) :
    localResidualCond ocp P i b μ B w (exactLocalDir ocp P i b μ B w) ε_i := by
  rw [localResidualCond_iff, localResidual_exactLocalDir hU, norm_zero]
  exact mul_nonneg hε (norm_nonneg _)

/-- Local residual difference identity $\tilde{\bm{r}}_i(\bm{d}_i) =
\Gamma_i (\bm{d}_i - \bm{d}_i^\ast)$. -/
theorem localResidual_eq_localKKT_sub {N M n_x n_u : ℕ} {ocp : NonlinearOCP N n_x n_u}
    {P : HorizonPartition N M} {i : Fin M} {b : ℕ} {μ : ℝ}
    {B : StageHessianBlocks N n_x n_u} {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hU : IsUnit (localKKT ocp P i b μ B (kktPrimal w)))
    (d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u)) :
    localResidual ocp P i b μ B w d =
      (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin
        (d - exactLocalDir ocp P i b μ B w) := by
  rw [localResidual_def, map_sub, localKKT_exactLocalDir hU, sub_neg_eq_add]

end StageBandwidthAndExactLocal

/-! ### 2. Boundary Perturbation Identity and Exponential Sensitivity Decay -/

section SensitivityDecay

private def bdryLeft {N M n_x n_u : ℕ} (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (s : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  WithLp.toLp 2 fun
    | Sum.inr (k, j) =>
        if k = 0 ∧ 0 < P.windowStart i b then
          (primalState (kktPrimal s) ⟨P.windowStart i b, by
            have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩).ofLp j
        else 0
    | Sum.inl _ => 0

private noncomputable def bdryRight {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w s : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inl (k, j)) =>
        if k = Fin.last (P.windowLen i b) then
          if hlt : P.windowEnd i b < N then
            let gm₂ : Fin N := ⟨P.windowEnd i b, hlt⟩
            let S_TR : Matrix (Fin n_x) (Fin n_u) ℝ :=
              Matrix.of fun r c ↦ B.stage gm₂ (Sum.inl r) (Sum.inr c)
            let Am₂ := ocp.stageA gm₂ (primalState (kktPrimal w) gm₂.castSucc)
              (primalCtrl (kktPrimal w) gm₂)
            (μ • primalState (kktPrimal s) gm₂.castSucc -
              S_TR.toEuclideanLin (primalCtrl (kktPrimal s) gm₂) +
              Am₂.transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ)).ofLp j
          else 0
        else 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr _ => 0

private lemma bdryLeft_eq_zero_of_windowStart_eq_zero {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (s : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (h0 : P.windowStart i b = 0) : bdryLeft P i b s = 0 := by
  ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩ <;> simp [bdryLeft, h0]

private lemma bdryLeft_support {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (s : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (idx : KKTIdx (P.windowLen i b) n_x n_u) (h : kktStage idx ≠ 0) :
    (bdryLeft P i b s).ofLp idx = 0 := by
  rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
  · rfl
  · rfl
  · have hk : k ≠ 0 := fun h0 ↦ h (by simp [h0])
    simp [bdryLeft, hk]

private lemma norm_bdryLeft_le {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (s : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖bdryLeft P i b s‖ ≤
      ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
        have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h01 : (∑ k : Fin (P.windowLen i b + 1), ∑ j : Fin n_x,
      ‖(bdryLeft P i b s).ofLp (Sum.inl (Sum.inl (k, j)))‖ ^ 2) = 0 := by simp [bdryLeft]
  have h02 : (∑ k : Fin (P.windowLen i b), ∑ j : Fin n_u,
      ‖(bdryLeft P i b s).ofLp (Sum.inl (Sum.inr (k, j)))‖ ^ 2) = 0 := by simp [bdryLeft]
  rw [h01, h02, zero_add, zero_add, Finset.sum_eq_single (0 : Fin (P.windowLen i b + 1))]
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [bdryLeft, true_and]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
  · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [bdryLeft, hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma bdryRight_eq_zero_of_windowEnd_eq {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w s : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (hN : P.windowEnd i b = N) : bdryRight ocp P i b μ B w s = 0 := by
  ext idx; rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩ <;> simp [bdryRight, hN]

private lemma bdryRight_support {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w s : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (idx : KKTIdx (P.windowLen i b) n_x n_u) (h : kktStage idx ≠ P.windowLen i b) :
    (bdryRight ocp P i b μ B w s).ofLp idx = 0 := by
  rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
  · have hk : k ≠ Fin.last (P.windowLen i b) := fun hL ↦ h (by simp [hL])
    simp [bdryRight, hk]
  · rfl
  · rfl

private lemma norm_bdryRight_le {N M n_x n_u : ℕ} (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) {μ Υ_U : ℝ}
    (hμ : 0 ≤ μ) (hΥ : 0 ≤ Υ_U) (B : StageHessianBlocks N n_x n_u)
    (w s : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (hlt : P.windowEnd i b < N)
    (hStage : ‖B.stage ⟨P.windowEnd i b, hlt⟩‖ ≤ Υ_U)
    (hA : ‖ocp.stageA ⟨P.windowEnd i b, hlt⟩
      (primalState (kktPrimal w) (⟨P.windowEnd i b, hlt⟩ : Fin N).castSucc)
      (primalCtrl (kktPrimal w) ⟨P.windowEnd i b, hlt⟩)‖ ≤ Υ_U) :
    ‖bdryRight ocp P i b μ B w s‖ ≤
      (μ + 2 * Υ_U) *
        Real.sqrt (‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
          ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
          ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2) := by
  let gm₂ : Fin N := ⟨P.windowEnd i b, hlt⟩
  let S_TR : Matrix (Fin n_x) (Fin n_u) ℝ :=
    Matrix.of fun r c ↦ B.stage gm₂ (Sum.inl r) (Sum.inr c)
  let Am₂ := ocp.stageA gm₂ (primalState (kktPrimal w) gm₂.castSucc) (primalCtrl (kktPrimal w) gm₂)
  let v : EuclideanSpace ℝ (Fin n_x) :=
    μ • primalState (kktPrimal s) gm₂.castSucc -
      S_TR.toEuclideanLin (primalCtrl (kktPrimal s) gm₂) +
      Am₂.transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ)
  have hnorm_eq : ‖bdryRight ocp P i b μ B w s‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h02 : (∑ k : Fin (P.windowLen i b), ∑ j : Fin n_u,
        ‖(bdryRight ocp P i b μ B w s).ofLp (Sum.inl (Sum.inr (k, j)))‖ ^ 2) = 0 := by
      simp [bdryRight]
    have h03 : (∑ k : Fin (P.windowLen i b + 1), ∑ j : Fin n_x,
        ‖(bdryRight ocp P i b μ B w s).ofLp (Sum.inr (k, j))‖ ^ 2) = 0 := by simp [bdryRight]
    rw [h02, h03, add_zero, add_zero, Finset.sum_eq_single (Fin.last (P.windowLen i b))]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [bdryRight, hlt, gm₂, S_TR, Am₂, v]
    · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [bdryRight, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hnorm_eq]
  set nx := ‖primalState (kktPrimal s) gm₂.castSucc‖
  set nu := ‖primalCtrl (kktPrimal s) gm₂‖
  set nl := ‖dualStage (kktDual s) gm₂.succ‖
  set R := Real.sqrt (nx ^ 2 + nu ^ 2 + nl ^ 2)
  have hxR : nx ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg nu, sq_nonneg nl])
  have huR : nu ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg nx, sq_nonneg nl])
  have hlR : nl ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg nx, sq_nonneg nu])
  have hv1 : ‖μ • primalState (kktPrimal s) gm₂.castSucc‖ ≤ μ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]; exact mul_le_mul_of_nonneg_left hxR hμ
  have hv2 : ‖S_TR.toEuclideanLin (primalCtrl (kktPrimal s) gm₂)‖ ≤ Υ_U * R :=
    (norm_toEuclideanLin_le S_TR _).trans
      (mul_le_mul ((l2_opNorm_topRight_stage_le (B.stage gm₂)).trans hStage) huR (norm_nonneg _) hΥ)
  have hv3 : ‖Am₂.transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ)‖ ≤ Υ_U * R :=
    (norm_toEuclideanLin_le Am₂.transpose _).trans
      (mul_le_mul (by rw [l2_opNorm_transpose_eq]; exact hA) hlR (norm_nonneg _) hΥ)
  have htri := (norm_add_le (μ • primalState (kktPrimal s) gm₂.castSucc -
      S_TR.toEuclideanLin (primalCtrl (kktPrimal s) gm₂))
      (Am₂.transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  exact (by linarith : ‖v‖ ≤ (μ + 2 * Υ_U) * R)

private lemma primalState_blockDiagHessian_castSucc {N n_x n_u : ℕ}
    (B : StageHessianBlocks N n_x n_u) (v : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) (k : Fin N) :
    primalState ((blockDiagHessian B).toEuclideanLin v) k.castSucc =
      (Matrix.of fun r c : Fin n_x ↦ B.stage k (Sum.inl r) (Sum.inl c)).toEuclideanLin
          (primalState v k.castSucc) +
        (Matrix.of fun (r : Fin n_x) (c : Fin n_u) ↦
          B.stage k (Sum.inl r) (Sum.inr c)).toEuclideanLin (primalCtrl v k) := by
  ext jr
  have hs := congrArg (fun x : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦ x.ofLp (Sum.inl jr))
    (stagePrimal_blockDiagHessian B v k)
  simp only [stagePrimal_ofLp_inl] at hs
  rw [hs, WithLp.ofLp_add, Pi.add_apply]
  change ((B.stage k).mulVec (stagePrimal v k).ofLp) (Sum.inl jr) =
    ((Matrix.of fun r c : Fin n_x ↦ B.stage k (Sum.inl r) (Sum.inl c)).mulVec
      (primalState v k.castSucc).ofLp) jr +
    ((Matrix.of fun (r : Fin n_x) (c : Fin n_u) ↦ B.stage k (Sum.inl r) (Sum.inr c)).mulVec
      (primalCtrl v k).ofLp) jr
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma localKKT_exactLocalDir_sub_decomposeSubproblem {N M n_x n_u : ℕ}
    (ocp : NonlinearOCP N n_x n_u) (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hUg : IsUnit (globalKKT (blockDiagHessian B) (ocp.constraintJac (kktPrimal w))))
    (hUl : IsUnit (localKKT ocp P i b μ B (kktPrimal w))) :
    let s := exactNewtonDir (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) (ocp.gradL w)
    (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin
        (exactLocalDir ocp P i b μ B w - decomposeSubproblem P i b s) =
      -(bdryLeft P i b s + bdryRight ocp P i b μ B w s) := by
  intro s
  have hlen := P.windowStart_add_windowLen i b; have hwe := P.windowEnd_le i b
  have hlt_we := P.windowStart_lt_windowEnd i b
  set m₁ := P.windowStart i b with hm₁_def
  set m₂ := P.windowEnd i b with hm₂_def
  set L := P.windowLen i b with hL_def
  let Aglob : Fin N → Matrix (Fin n_x) (Fin n_x) ℝ := fun k ↦
    ocp.stageA k (primalState (kktPrimal w) k.castSucc) (primalCtrl (kktPrimal w) k)
  let Bglob : Fin N → Matrix (Fin n_x) (Fin n_u) ℝ := fun k ↦
    ocp.stageB k (primalState (kktPrimal w) k.castSucc) (primalCtrl (kktPrimal w) k)
  let Aloc : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ := fun k ↦ Aglob ⟨m₁ + k.val, by omega⟩
  let Bloc : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ := fun k ↦ Bglob ⟨m₁ + k.val, by omega⟩
  have hGglob : ocp.constraintJac (kktPrimal w) = dynamicsJacobian Aglob Bglob :=
    ocp.constraintJac_eq_dynamicsJacobian hDyn (kktPrimal w)
  have hGloc : localConstraintJac ocp P i b (kktPrimal w) = dynamicsJacobian Aloc Bloc := by
    rw [localConstraintJac_def]
  have hglob_eq : (globalKKT (blockDiagHessian B) (dynamicsJacobian Aglob Bglob)).toEuclideanLin s +
      ocp.gradL w = 0 := by
    rw [← hGglob]; exact (congrArg (· + ocp.gradL w) (globalKKT_exactNewtonDir hUg _)).trans
      (neg_add_cancel _)
  have hglob_p : (blockDiagHessian B).toEuclideanLin (kktPrimal s) +
      (dynamicsJacobian Aglob Bglob).transpose.toEuclideanLin (kktDual s) +
      kktPrimal (ocp.gradL w) = 0 := by
    simpa [kktPrimal_globalKKT_toEuclideanLin] using congrArg kktPrimal hglob_eq
  have hglob_d : (dynamicsJacobian Aglob Bglob).toEuclideanLin (kktPrimal s) +
      kktDual (ocp.gradL w) = 0 := by
    simpa [kktDual_globalKKT_toEuclideanLin] using congrArg kktDual hglob_eq
  let sLoc := decomposeSubproblem P i b s
  have hps_loc : ∀ t : Fin (L + 1), primalState (kktPrimal sLoc) t =
      primalState (kktPrimal s) ⟨m₁ + t.val, by omega⟩ := fun t ↦ by
    ext j; simp only [primalState_ofLp, kktPrimal_ofLp, sLoc, decomposeSubproblem_state, hm₁_def]
  have hpc_loc : ∀ t : Fin L, primalCtrl (kktPrimal sLoc) t =
      primalCtrl (kktPrimal s) ⟨m₁ + t.val, by omega⟩ := fun t ↦ by
    ext j; simp only [primalCtrl_ofLp, kktPrimal_ofLp, sLoc, decomposeSubproblem_ctrl, hm₁_def]
  have hd_loc : ∀ t : Fin (L + 1), dualStage (kktDual sLoc) t =
      dualStage (kktDual s) ⟨m₁ + t.val, by omega⟩ := fun t ↦ by
    ext j; simp only [dualStage_ofLp, kktDual_ofLp, sLoc, decomposeSubproblem_dual, hm₁_def]
  have hH_stage : ∀ k' : Fin L,
      stagePrimal ((localModifiedHessian P i b μ B).toEuclideanLin (kktPrimal sLoc)) k' =
        stagePrimal ((blockDiagHessian B).toEuclideanLin (kktPrimal s))
          ⟨m₁ + k'.val, by omega⟩ := fun k' ↦ by
    have hst : stagePrimal (kktPrimal sLoc) k' =
        stagePrimal (kktPrimal s) ⟨m₁ + k'.val, by omega⟩ := by
      ext c; rcases c with j | j
      · simp only [stagePrimal_ofLp_inl, primalState_ofLp, kktPrimal_ofLp, sLoc,
          decomposeSubproblem_state, hm₁_def]; rfl
      · simp only [stagePrimal_ofLp_inr, primalCtrl_ofLp, kktPrimal_ofLp, sLoc,
          decomposeSubproblem_ctrl, hm₁_def]
    rw [localModifiedHessian_def, stagePrimal_blockDiagHessian, localStageHessianBlocks_stage, hst,
      stagePrimal_blockDiagHessian]
  rw [map_sub, localKKT_exactLocalDir hUl, show -(localQPRhs P i b (ocp.gradL w)) -
      (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin sLoc =
      -((localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin sLoc +
        localQPRhs P i b (ocp.gradL w)) by abel]
  congr 1; ext idx
  rcases idx with (⟨k, jr⟩ | ⟨k, jr⟩) | ⟨k, jr⟩
  · have hlhs : ((localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin sLoc +
        localQPRhs P i b (ocp.gradL w)).ofLp (Sum.inl (Sum.inl (k, jr))) =
        (primalState ((localModifiedHessian P i b μ B).toEuclideanLin (kktPrimal sLoc)) k +
          primalState ((dynamicsJacobian Aloc Bloc).transpose.toEuclideanLin (kktDual sLoc)) k +
          primalState (kktPrimal (ocp.gradL w)) ⟨m₁ + k.val, by omega⟩).ofLp jr := by
      rw [WithLp.ofLp_add, Pi.add_apply, localKKT_def, hGloc, ← kktPrimal_ofLp,
        kktPrimal_globalKKT_toEuclideanLin, localQPRhs_primal]
      simp only [WithLp.ofLp_add, Pi.add_apply, primalState_ofLp, kktPrimal_ofLp,
        decomposeSubproblem_state, hm₁_def]
    rw [hlhs]
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · rw [localModifiedHessian_def, primalState_blockDiagHessian_last,
        primalState_dynamicsJacobian_transpose_last, hps_loc, hd_loc, localStageHessianBlocks_term]
      have hbl : (bdryLeft P i b s + bdryRight ocp P i b μ B w s).ofLp
          (Sum.inl (Sum.inl (Fin.last L, jr))) =
          (bdryRight ocp P i b μ B w s).ofLp (Sum.inl (Sum.inl (Fin.last L, jr))) := by
        rw [WithLp.ofLp_add, Pi.add_apply]; change 0 + _ = _; rw [zero_add]
      rw [hbl]
      by_cases hlt : P.windowEnd i b < N
      · simp only [hlt, ↓reduceDIte]
        let gm₂ : Fin N := ⟨P.windowEnd i b, hlt⟩
        have hidx : (⟨m₁ + (Fin.last L).val, by omega⟩ : Fin (N + 1)) = gm₂.castSucc :=
          Fin.ext (by simp [gm₂, m₁, L]; omega)
        rw [hidx]
        have hgp := congrArg (fun v ↦ primalState v gm₂.castSucc) hglob_p
        simp only [primalState_add, primalState_zero, primalState_blockDiagHessian_castSucc,
          primalState_dynamicsJacobian_transpose_castSucc] at hgp
        have hterm : ((Matrix.of fun r c : Fin n_x ↦ B.stage gm₂ (Sum.inl r) (Sum.inl c)) +
            μ • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)).toEuclideanLin
              (primalState (kktPrimal s) gm₂.castSucc) =
          (Matrix.of fun r c : Fin n_x ↦ B.stage gm₂ (Sum.inl r) (Sum.inl c)).toEuclideanLin
              (primalState (kktPrimal s) gm₂.castSucc) +
            μ • primalState (kktPrimal s) gm₂.castSucc := by
          rw [Matrix.toEuclideanLin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            Matrix.toLpLin_one, LinearMap.id_apply]
        have hbr : (bdryRight ocp P i b μ B w s).ofLp (Sum.inl (Sum.inl (Fin.last L, jr))) =
            (μ • primalState (kktPrimal s) gm₂.castSucc -
              (Matrix.of fun (r : Fin n_x) (c : Fin n_u) ↦
                B.stage gm₂ (Sum.inl r) (Sum.inr c)).toEuclideanLin (primalCtrl (kktPrimal s) gm₂) +
              (Aglob gm₂).transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ)).ofLp jr := by
          simp only [bdryRight, hlt, ↓reduceDIte, gm₂, Aglob]
          split_ifs with h
          · rfl
          · exact (h rfl).elim
        rw [hterm, hbr]
        have hvec : (Matrix.of fun r c : Fin n_x ↦
              B.stage gm₂ (Sum.inl r) (Sum.inl c)).toEuclideanLin
              (primalState (kktPrimal s) gm₂.castSucc) +
            μ • primalState (kktPrimal s) gm₂.castSucc +
            dualStage (kktDual s) gm₂.castSucc +
            primalState (kktPrimal (ocp.gradL w)) gm₂.castSucc =
            μ • primalState (kktPrimal s) gm₂.castSucc -
              (Matrix.of fun (r : Fin n_x) (c : Fin n_u) ↦
                B.stage gm₂ (Sum.inl r) (Sum.inr c)).toEuclideanLin (primalCtrl (kktPrimal s) gm₂) +
              (Aglob gm₂).transpose.toEuclideanLin (dualStage (kktDual s) gm₂.succ) := by
          rw [← sub_zero (_ + _ + _ + _), ← hgp]; abel
        exact congrArg (fun v : EuclideanSpace ℝ (Fin n_x) ↦ v.ofLp jr) hvec
      · simp only [hlt, ↓reduceDIte]
        rw [show (⟨m₁ + (Fin.last L).val, by omega⟩ : Fin (N + 1)) = Fin.last N from
          Fin.ext (by simp [m₁, L]; omega)]
        have hgp := congrArg (fun v ↦ (primalState v (Fin.last N)).ofLp jr) hglob_p
        simp only [primalState_add, primalState_zero, primalState_blockDiagHessian_last,
          primalState_dynamicsJacobian_transpose_last] at hgp
        rw [hgp]; simp [bdryRight, hlt]
    · let gk : Fin N := ⟨m₁ + k'.val, by omega⟩
      have hH_eq : primalState ((localModifiedHessian P i b μ B).toEuclideanLin (kktPrimal sLoc))
          k'.castSucc = primalState ((blockDiagHessian B).toEuclideanLin (kktPrimal s))
          gk.castSucc := by
        ext j; simpa [gk, stagePrimal_ofLp_inl] using
          congrArg (fun v : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦ v.ofLp (Sum.inl j))
            (hH_stage k')
      rw [hH_eq, primalState_dynamicsJacobian_transpose_castSucc, hd_loc, hd_loc,
        show (⟨m₁ + k'.castSucc.val, by omega⟩ : Fin (N + 1)) = gk.castSucc from Fin.ext rfl,
        show (⟨m₁ + k'.succ.val, by omega⟩ : Fin (N + 1)) = gk.succ from
          Fin.ext (by simp [gk]; omega), show Aloc k' = Aglob gk from rfl]
      have hgp := congrArg (fun v ↦ (primalState v gk.castSucc).ofLp jr) hglob_p
      simp only [primalState_add, primalState_zero,
        primalState_dynamicsJacobian_transpose_castSucc] at hgp
      rw [hgp]; simp [bdryLeft, bdryRight, Fin.castSucc_ne_last]
  · let gk : Fin N := ⟨m₁ + k.val, by omega⟩
    have hH_eq : primalCtrl ((localModifiedHessian P i b μ B).toEuclideanLin (kktPrimal sLoc)) k =
        primalCtrl ((blockDiagHessian B).toEuclideanLin (kktPrimal s)) gk := by
      ext j; simpa [gk, stagePrimal_ofLp_inr] using
        congrArg (fun v : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦ v.ofLp (Sum.inr j)) (hH_stage k)
    have hlhs : ((localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin sLoc +
        localQPRhs P i b (ocp.gradL w)).ofLp (Sum.inl (Sum.inr (k, jr))) =
        (primalCtrl ((localModifiedHessian P i b μ B).toEuclideanLin (kktPrimal sLoc)) k +
          primalCtrl ((dynamicsJacobian Aloc Bloc).transpose.toEuclideanLin (kktDual sLoc)) k +
          primalCtrl (kktPrimal (ocp.gradL w)) gk).ofLp jr := by
      rw [WithLp.ofLp_add, Pi.add_apply, localKKT_def, hGloc, ← kktPrimal_ofLp,
        kktPrimal_globalKKT_toEuclideanLin, localQPRhs_primal]
      simp only [WithLp.ofLp_add, Pi.add_apply, primalCtrl_ofLp, kktPrimal_ofLp,
        decomposeSubproblem_ctrl, gk, hm₁_def]
    rw [hlhs, hH_eq, primalCtrl_dynamicsJacobian_transpose, hd_loc,
      show (⟨m₁ + k.succ.val, by omega⟩ : Fin (N + 1)) = gk.succ from
        Fin.ext (by simp [gk]; omega), show Bloc k = Bglob gk from rfl]
    have hgp := congrArg (fun v ↦ (primalCtrl v gk).ofLp jr) hglob_p
    simp only [primalCtrl_add, primalCtrl_zero, primalCtrl_dynamicsJacobian_transpose] at hgp
    rw [hgp]; simp [bdryLeft, bdryRight]
  · have hrhs : (bdryLeft P i b s + bdryRight ocp P i b μ B w s).ofLp (Sum.inr (k, jr)) =
        (bdryLeft P i b s).ofLp (Sum.inr (k, jr)) := by
      rw [WithLp.ofLp_add, Pi.add_apply]; change _ + 0 = _; rw [add_zero]
    rw [hrhs, WithLp.ofLp_add, Pi.add_apply, localKKT_def, hGloc, ← kktDual_ofLp,
      kktDual_globalKKT_toEuclideanLin, ← dualStage_ofLp, localQPRhs_dual]
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · rw [dualStage_dynamicsJacobian_zero, hps_loc 0]
      by_cases hm₁ : 0 < P.windowStart i b
      · simp [bdryLeft, hm₁, m₁]
      · have hm₁_eq : P.windowStart i b = 0 := by omega
        have hidx0 : (⟨m₁ + 0, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext (by simp [m₁, hm₁_eq])
        have hm₁' : ¬ 0 < m₁ := by rw [hm₁_def]; exact hm₁
        simp only [Fin.val_zero, hm₁', and_false, ↓reduceIte, decomposeSubproblem_dual,
          ← hm₁_def, hidx0]
        have hgd := congrArg (fun v ↦ (dualStage v 0).ofLp jr) hglob_d
        simp only [dualStage_add, dualStage_zero, dualStage_dynamicsJacobian_zero,
          WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
          dualStage_ofLp, kktDual_ofLp] at hgd
        rw [show (bdryLeft P i b s).ofLp (Sum.inr (0, jr)) = 0 by simp [bdryLeft, hm₁]]
        exact hgd
    · let gk : Fin N := ⟨m₁ + k'.val, by omega⟩
      have hidx2 : (⟨m₁ + k'.succ.val, by omega⟩ : Fin (N + 1)) = gk.succ :=
        Fin.ext (by simp [gk]; omega)
      rw [dualStage_dynamicsJacobian_succ, hps_loc, hps_loc, hpc_loc,
        show (⟨m₁ + k'.castSucc.val, by omega⟩ : Fin (N + 1)) = gk.castSucc from Fin.ext rfl,
        hidx2, show Aloc k' = Aglob gk from rfl, show Bloc k' = Bglob gk from rfl]
      have hne0 : k'.succ.val ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, false_and, ↓reduceIte, decomposeSubproblem_dual, ← hm₁_def, hidx2]
      have hgd := congrArg (fun v ↦ (dualStage v gk.succ).ofLp jr) hglob_d
      simp only [dualStage_add, dualStage_zero, dualStage_dynamicsJacobian_succ,
        WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply,
        dualStage_ofLp, kktDual_ofLp] at hgd
      rw [show (bdryLeft P i b s).ofLp (Sum.inr (k'.succ, jr)) = 0 by
        simp [bdryLeft, Fin.succ_ne_zero]]
      exact hgd

theorem bdry_norm_sq_add_le {N M n_x n_u : ℕ}
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (s : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    (if P.windowStart i b = 0 then (0 : ℝ) else
      ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
        have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖ ^ 2) +
    (if hlt : P.windowEnd i b < N then
      ‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
        ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
        ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2
     else 0) ≤ ‖s‖ ^ 2 := by
  have hm₁_lt := P.windowStart_lt_windowEnd i b; have hm₂_le := P.windowEnd_le i b
  rw [norm_sq_kkt, norm_sq_primal, norm_sq_dual]
  let idx1 : Fin (N + 1) := ⟨P.windowStart i b, by omega⟩
  have h1_le : (if P.windowStart i b = 0 then (0 : ℝ) else ‖primalState (kktPrimal s) idx1‖ ^ 2) ≤
      ‖primalState (kktPrimal s) idx1‖ ^ 2 := by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  by_cases hlt : P.windowEnd i b < N
  · simp only [hlt, ↓reduceDIte]
    let idx2 : Fin (N + 1) := ⟨P.windowEnd i b, by omega⟩
    let gm₂ : Fin N := ⟨P.windowEnd i b, hlt⟩
    let idx3 : Fin (N + 1) := ⟨P.windowEnd i b + 1, by omega⟩
    have hne : idx1 ≠ idx2 := fun h ↦ by
      have := congrArg Fin.val h; simp [idx1, idx2] at this; omega
    have hstates : ‖primalState (kktPrimal s) idx1‖ ^ 2 + ‖primalState (kktPrimal s) idx2‖ ^ 2 ≤
        ∑ k : Fin (N + 1), ‖primalState (kktPrimal s) k‖ ^ 2 := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({idx1, idx2} : Finset (Fin (N + 1))))
        (fun k _ _ ↦ sq_nonneg (‖primalState (kktPrimal s) k‖))
      rwa [Finset.sum_pair hne] at hsum
    have hctrl : ‖primalCtrl (kktPrimal s) gm₂‖ ^ 2 ≤
        ∑ k : Fin N, ‖primalCtrl (kktPrimal s) k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖primalCtrl (kktPrimal s) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ gm₂)
    have hdual : ‖dualStage (kktDual s) idx3‖ ^ 2 ≤
        ∑ k : Fin (N + 1), ‖dualStage (kktDual s) k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖dualStage (kktDual s) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx3)
    linarith
  · simp only [hlt, ↓reduceDIte, add_zero]
    have hstate : ‖primalState (kktPrimal s) idx1‖ ^ 2 ≤
        ∑ k : Fin (N + 1), ‖primalState (kktPrimal s) k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖primalState (kktPrimal s) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx1)
    have hctrl0 : (0 : ℝ) ≤ ∑ k : Fin N, ‖primalCtrl (kktPrimal s) k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdual0 : (0 : ℝ) ≤ ∑ k : Fin (N + 1), ‖dualStage (kktDual s) k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Uniform exponential sensitivity decay rate $\rho_d \in (0, 1)$, independent of horizon,
subproblem index, overlap, and iteration. -/
noncomputable def sensitivityRate (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  Matrix.expDecayRate 1 (1 + 3 * Υ_U + μ) (localKKTInvBound γ_RH γ_C t_C Υ_U μ)

theorem sensitivityRate_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    sensitivityRate γ_RH γ_C t_C Υ_U μ =
      Matrix.expDecayRate 1 (1 + 3 * Υ_U + μ) (localKKTInvBound γ_RH γ_C t_C Υ_U μ) := by rfl

theorem sensitivityRate_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < sensitivityRate γ_RH γ_C t_C Υ_U μ :=
  Matrix.expDecayRate_pos 1 _ (localKKTInvBound_pos hγRH hγC ht hΥ hμ)

theorem sensitivityRate_lt_one {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    sensitivityRate γ_RH γ_C t_C Υ_U μ < 1 :=
  Matrix.expDecayRate_lt_one one_pos _ (localKKTInvBound_pos hγRH hγC ht hΥ hμ)

/-- Uniform exponential sensitivity decay prefactor $C_d > 0$, independent of horizon, subproblem
index, overlap, and iteration. -/
noncomputable def sensitivityConst (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  Matrix.expDecayConst 1 (1 + 3 * Υ_U + μ) (localKKTInvBound γ_RH γ_C t_C Υ_U μ) * (μ + 2 * Υ_U)

theorem sensitivityConst_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    sensitivityConst γ_RH γ_C t_C Υ_U μ =
      Matrix.expDecayConst 1 (1 + 3 * Υ_U + μ) (localKKTInvBound γ_RH γ_C t_C Υ_U μ) *
        (μ + 2 * Υ_U) := by rfl

theorem sensitivityConst_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < sensitivityConst γ_RH γ_C t_C Υ_U μ := by
  rw [sensitivityConst_def]
  exact mul_pos (Matrix.expDecayConst_pos 1 (by linarith)
    (localKKTInvBound_pos hγRH hγC ht hΥ hμ)) (by linarith)

/-- Exponential decay of boundary sensitivity at every local stage `k ∈ [0, L]` (`naFOTD`
Theorem 4.1, equation \eqref{eq:lemma-1-estimate}). -/
theorem local_sensitivity_stage_bound {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ)
    (k : Fin (P.windowLen i b + 1)) :
    let s := exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ))
    let C_d := sensitivityConst γ_RH γ_C t_C Υ_U μ
    let ρ_d := sensitivityRate γ_RH γ_C t_C Υ_U μ
    ‖Matrix.stageProj kktStage k.val
        (exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s)‖ ≤
      C_d *
        ((if P.windowStart i b = 0 then 0 else
            ρ_d ^ k.val *
              ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
                have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖) +
         (if hlt : P.windowEnd i b < N then
            ρ_d ^ (P.windowLen i b - k.val) *
              Real.sqrt (‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
                ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
                ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2)
          else 0)) := by
  intro s C_d ρ_d
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, hB⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  have hUg := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hUl := isUnit_localKKT P hRH hCtrl hBdd hDyn hμ τ i b
  have hSymm := isSymm_localKKT ocp P i b μ (B τ) (kktPrimal (w τ))
  have hBw := hasStageBandwidth_localKKT ocp P i b μ (B τ) (kktPrimal (w τ))
  have hM := l2_opNorm_localKKT_le P hBdd hμ0 τ i b
  have hK := l2_opNorm_inv_localKKT_le P hRH hCtrl hBdd hDyn hμ τ i b
  have hKpos := localKKTInvBound_pos hγRH hγC ht1 hΥ hμ0
  have hMpos : (0 : ℝ) < 1 + 3 * Υ_U + μ := by linarith
  have hCexp_pos : 0 < Matrix.expDecayConst 1 (1 + 3 * Υ_U + μ)
      (localKKTInvBound γ_RH γ_C t_C Υ_U μ) := Matrix.expDecayConst_pos 1 hMpos hKpos
  have hid := localKKT_exactLocalDir_sub_decomposeSubproblem ocp P i b μ (B τ) (w τ) hDyn hUg hUl
  set A := localKKT ocp P i b μ (B τ) (kktPrimal (w τ))
  set vL := bdryLeft P i b s
  set vR := bdryRight ocp P i b μ (B τ) (w τ) s
  have hdiff_eq : exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s =
      A⁻¹.toEuclideanLin (-vL) + A⁻¹.toEuclideanLin (-vR) := by
    have h1 := congrArg A⁻¹.toEuclideanLin hid
    rw [toEuclideanLin_inv_mul hUl] at h1; rw [h1, neg_add, map_add]
  have hleft : ‖Matrix.stageProj kktStage k.val (A⁻¹.toEuclideanLin (-vL))‖ ≤
      C_d * (if P.windowStart i b = 0 then 0 else
        ρ_d ^ k.val * ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
          have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖) := by
    by_cases hm₁ : P.windowStart i b = 0
    · simp [hm₁, vL, bdryLeft_eq_zero_of_windowStart_eq_zero P i b s hm₁]
    · simp only [hm₁, ↓reduceIte]
      have hdec := Matrix.norm_stageProj_inv_mulVec_le_of_isSymm one_pos hSymm hUl hBw
        hMpos hKpos hM hK k.val 0 (v := -vL)
        (fun idx hidx ↦ by simp [vL, bdryLeft_support P i b s idx hidx])
      rw [Nat.dist_zero_right, norm_neg] at hdec
      have hρ_nn : 0 ≤ ρ_d ^ k.val := pow_nonneg (sensitivityRate_pos hγRH hγC ht1 hΥ hμ0).le _
      have h1 : Matrix.expDecayConst 1 (1 + 3 * Υ_U + μ)
          (localKKTInvBound γ_RH γ_C t_C Υ_U μ) ≤ C_d := by
        simpa [C_d, sensitivityConst_def] using
          mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ μ + 2 * Υ_U) hCexp_pos.le
      have h2 := mul_le_mul_of_nonneg_left (norm_bdryLeft_le P i b s)
        (mul_nonneg hCexp_pos.le hρ_nn)
      have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hρ_nn
        (norm_nonneg (primalState (kktPrimal s) ⟨P.windowStart i b, by
          have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩)))
      have hdec' : ‖Matrix.stageProj kktStage k.val (A⁻¹.toEuclideanLin (-vL))‖ ≤
          Matrix.expDecayConst 1 (1 + 3 * Υ_U + μ) (localKKTInvBound γ_RH γ_C t_C Υ_U μ) *
            ρ_d ^ k.val * ‖bdryLeft P i b s‖ := by
        simpa only [← sensitivityRate_def, vL] using hdec
      exact hdec'.trans (h2.trans (by rw [mul_assoc]; exact h3))
  have hright : ‖Matrix.stageProj kktStage k.val (A⁻¹.toEuclideanLin (-vR))‖ ≤
      C_d * (if hlt : P.windowEnd i b < N then
        ρ_d ^ (P.windowLen i b - k.val) *
          Real.sqrt (‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
            ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
            ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2)
      else 0) := by
    by_cases hlt : P.windowEnd i b < N
    · simp only [hlt, ↓reduceDIte]
      have hdec := Matrix.norm_stageProj_inv_mulVec_le_of_isSymm one_pos hSymm hUl hBw
        hMpos hKpos hM hK k.val (P.windowLen i b) (v := -vR)
        (fun idx hidx ↦ by simp [vR, bdryRight_support ocp P i b μ (B τ) (w τ) s idx hidx])
      rw [Nat.dist_eq_sub_of_le (Nat.lt_succ_iff.mp k.isLt), norm_neg] at hdec
      have hvR := norm_bdryRight_le ocp P i b hμ0 (by linarith) (B τ) (w τ) s hlt
        ((hB τ).1 ⟨P.windowEnd i b, hlt⟩).1 ((hB τ).1 ⟨P.windowEnd i b, hlt⟩).2.1
      have hρ_nn : 0 ≤ ρ_d ^ (P.windowLen i b - k.val) :=
        pow_nonneg (sensitivityRate_pos hγRH hγC ht1 hΥ hμ0).le _
      exact hdec.trans ((mul_le_mul_of_nonneg_left hvR (mul_nonneg hCexp_pos.le hρ_nn)).trans_eq
        (by simp only [C_d, sensitivityConst_def]; ring))
    · have hN : P.windowEnd i b = N := by have := P.windowEnd_le i b; omega
      simp [hlt, vR, bdryRight_eq_zero_of_windowEnd_eq ocp P i b μ (B τ) (w τ) s hN]
  rw [hdiff_eq, map_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

end SensitivityDecay


end Papers.arxiv_2609_33206
