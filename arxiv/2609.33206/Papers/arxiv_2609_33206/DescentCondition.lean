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

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Inexact Error Bounds and Sufficient Descent Condition (Lemma 3)

Formalizes the global inexact Newton error estimates, the augmented-Lagrangian directional
derivative decomposition $\mathcal{I}_1 + \mathcal{I}_2$, Lemma 3 (sufficient parameter
conditions for a global descent direction), and the iterate-independent floor on the adaptive
accuracy cap $\epsilon_{\max}^\tau$ for Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive,
Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control*
(`arXiv:2609.33206`), proved under standard Lean axioms.

## Main declarations

- `globalKKT_toEuclideanLin_exactNewtonDir`, `norm_gradL_le_mul_norm_exactNewtonDir`,
  `norm_exactNewtonDir_le_inv_mul_gradL`, `norm_exactNewtonDir_le_globalKKTInvBound`,
  `norm_sub_exactNewtonDir_le_of_globalAccuracyCond`,
  `norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir`,
  `norm_le_one_add_mul_norm_exactNewtonDir`
- `inner_gradAugL_exactNewtonDir_le`, `inner_gradAugL_perturbation_le`
- `descentThreshold`, `one_le_descentThreshold`, `globalDescentCond_of_descentThreshold`,
  `lemma_wellposed_global_descent`
- `epsCapFloor`, `epsCapFloor_pos`, `epsMax_ge_capFloor`
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### Private Matrix and Block-Action Helpers -/

section PrivateHelpers

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma toEuclideanLin_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) (i : m) :
    (M.toEuclideanLin v).ofLp i = (M.mulVec v.ofLp) i := rfl

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by
  ext i; rw [toEuclideanLin_ofLp]; simp

private lemma toEuclideanLin_zero_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : (0 : Matrix m n ℝ).toEuclideanLin v = 0 := by
  ext i; rw [toEuclideanLin_ofLp]; simp

private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (v : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; change ((A * B).mulVec v.ofLp) i = (A.mulVec (B.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (G : Matrix m n ℝ)
    (y : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ⟪Gᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, G.toEuclideanLin x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change x.ofLp ⬝ᵥ (Gᵀ.mulVec y.ofLp) = (G.mulVec x.ofLp) ⬝ᵥ y.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ n) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  have h := inner_toEuclideanLin_transpose A x y; rwa [hA.eq] at h

private lemma abs_inner_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  have h1 := abs_real_inner_le_norm u (A.toEuclideanLin v)
  have h2 := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A v) (norm_nonneg u)
  linarith [show ‖u‖ * (‖A‖ * ‖v‖) = ‖A‖ * ‖u‖ * ‖v‖ by ring]

private lemma neg_inner_toEuclideanLin_le_of_norm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) : -⟪A.toEuclideanLin v, u⟫_ℝ ≤ ‖A‖ * a * b := by
  have h1 : -⟪A.toEuclideanLin v, u⟫_ℝ ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
    rw [real_inner_comm]; exact (neg_le_abs _).trans (abs_inner_toEuclideanLin_le A u v)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul hu hv (norm_nonneg v) ((norm_nonneg u).trans hu)) (norm_nonneg A)
  linarith [show ‖A‖ * (‖u‖ * ‖v‖) = ‖A‖ * ‖u‖ * ‖v‖ by ring,
    show ‖A‖ * (a * b) = ‖A‖ * a * b by ring]

private lemma toEuclideanLin_fromBlocks_primal {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktPrimal ((Matrix.fromBlocks A B C D).toEuclideanLin w) =
      A.toEuclideanLin (kktPrimal w) + B.toEuclideanLin (kktDual w) := by
  ext i
  rw [kktPrimal_ofLp, PiLp.add_apply, toEuclideanLin_ofLp, toEuclideanLin_ofLp,
    toEuclideanLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, kktPrimal_ofLp, kktDual_ofLp]

private lemma toEuclideanLin_fromBlocks_dual {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual ((Matrix.fromBlocks A B C D).toEuclideanLin w) =
      C.toEuclideanLin (kktPrimal w) + D.toEuclideanLin (kktDual w) := by
  ext i
  rw [kktDual_ofLp, PiLp.add_apply, toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, kktPrimal_ofLp, kktDual_ofLp]

private lemma l2_opNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B)) ?_
  intro v
  change ‖(A * B).toEuclideanLin v‖ ≤ ‖A‖ * ‖B‖ * ‖v‖
  rw [toEuclideanLin_mul_apply]
  have h1 := norm_toEuclideanLin_le A (B.toEuclideanLin v)
  have h2 := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v) (norm_nonneg A)
  linarith [show ‖A‖ * (‖B‖ * ‖v‖) = ‖A‖ * ‖B‖ * ‖v‖ by ring]

private lemma l2_opNorm_mul_le_sq {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix l m ℝ} {B : Matrix m n ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) : ‖A * B‖ ≤ C ^ 2 :=
  (l2_opNorm_mul_le A B).trans
    (by linarith [mul_le_mul hA hB (norm_nonneg B) hC, show C * C = C ^ 2 by ring])

end PrivateHelpers

/-! ### 1. Global Inexact Error Bounds from the Accuracy Condition -/

section GlobalErrorBounds

variable {N n_x n_u : ℕ}

/-- When $\Gamma$ is invertible, the exact global Newton direction solves
$\Gamma s = -\nabla\mathcal{L}$. -/
theorem globalKKT_toEuclideanLin_exactNewtonDir
    {Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    {G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ}
    (hUnit : IsUnit (globalKKT Hhat G))
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    (globalKKT Hhat G).toEuclideanLin (exactNewtonDir Hhat G gL) = -gL := by
  rw [exactNewtonDir_def, map_neg, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
    toEuclideanLin_one_apply]

/-- Norm of the Lagrangian gradient bounded by $\|\Gamma\|$ times the exact Newton step norm. -/
theorem norm_gradL_le_mul_norm_exactNewtonDir
    {Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    {G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ}
    (hUnit : IsUnit (globalKKT Hhat G))
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖gL‖ ≤ ‖globalKKT Hhat G‖ * ‖exactNewtonDir Hhat G gL‖ := by
  have hEq : gL = -((globalKKT Hhat G).toEuclideanLin (exactNewtonDir Hhat G gL)) := by
    rw [globalKKT_toEuclideanLin_exactNewtonDir hUnit gL, neg_neg]
  calc
    ‖gL‖ = ‖-((globalKKT Hhat G).toEuclideanLin (exactNewtonDir Hhat G gL))‖ := by rw [← hEq]
    _ = ‖(globalKKT Hhat G).toEuclideanLin (exactNewtonDir Hhat G gL)‖ := norm_neg _
    _ ≤ ‖globalKKT Hhat G‖ * ‖exactNewtonDir Hhat G gL‖ :=
      norm_toEuclideanLin_le (globalKKT Hhat G) (exactNewtonDir Hhat G gL)

/-- Exact Newton step norm bounded by $\|\Gamma^{-1}\| \|\nabla\mathcal{L}\|$. -/
theorem norm_exactNewtonDir_le_inv_mul_gradL
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖exactNewtonDir Hhat G gL‖ ≤ ‖(globalKKT Hhat G)⁻¹‖ * ‖gL‖ := by
  rw [exactNewtonDir_def, norm_neg]
  exact norm_toEuclideanLin_le (globalKKT Hhat G)⁻¹ gL

/-- Uniform norm bound on the exact global Newton step under Assumptions 1--3. -/
theorem norm_exactNewtonDir_le_globalKKTInvBound [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j)))) (τ : ℕ) :
    ‖exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
        (ocp.gradL (w τ))‖ ≤
      globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (w τ)‖ := by
  exact (norm_exactNewtonDir_le_inv_mul_gradL _ _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_inv_globalKKT_le hRH hCtrl hBdd hDyn τ)
      (norm_nonneg _))

/-- Global direction error bound in terms of the gradient norm from `globalAccuracyCond`. -/
theorem norm_sub_exactNewtonDir_le_of_globalAccuracyCond [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (τ : ℕ) {d : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH ε (ocp.gradL (w τ)) d) :
    ‖d - exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
        (ocp.gradL (w τ))‖ ≤
      (7 / 20 : ℝ) * ε * ‖ocp.gradL (w τ)‖ /
        ‖globalKKT (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))‖ := by
  set Hhat := blockDiagHessian (B τ)
  set G := ocp.constraintJac (kktPrimal (w τ))
  set Γ := globalKKT Hhat G
  set gL := ocp.gradL (w τ)
  set s := exactNewtonDir Hhat G gL
  have hUnit : IsUnit Γ := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hDiff : d - s = Γ⁻¹.toEuclideanLin (globalResidual Hhat G gL d) := by
    have hRes : globalResidual Hhat G gL d = Γ.toEuclideanLin (d - s) := by
      rw [globalResidual_def, map_sub, globalKKT_toEuclideanLin_exactNewtonDir hUnit gL,
        sub_neg_eq_add]
    rw [hRes, ← toEuclideanLin_mul_apply,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
      toEuclideanLin_one_apply]
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hσ : 0 < G.minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
      (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hPsiPos : 0 < psiConst Hhat G γ_RH :=
    lt_of_lt_of_le (by norm_num) (twenty_le_psiConst Hhat G hγRH hσ)
  have hΓPos : 0 < ‖Γ‖ := l2_opNorm_globalKKT_pos hCtrl hBdd hDyn τ
  have hInv : ‖Γ⁻¹‖ ≤ (7 / 20 : ℝ) * psiConst Hhat G γ_RH :=
    l2_opNorm_inv_globalKKT_le_seven_twentieths_psi hRH hCtrl hBdd hDyn τ
  have hAcc' : ‖globalResidual Hhat G gL d‖ ≤ ε * ‖gL‖ / (‖Γ‖ * psiConst Hhat G γ_RH) :=
    (globalAccuracyCond_iff Hhat G γ_RH ε gL d).mp hAcc
  rw [hDiff]
  calc
    ‖Γ⁻¹.toEuclideanLin (globalResidual Hhat G gL d)‖
        ≤ ‖Γ⁻¹‖ * ‖globalResidual Hhat G gL d‖ := norm_toEuclideanLin_le Γ⁻¹ _
    _ ≤ ((7 / 20 : ℝ) * psiConst Hhat G γ_RH) * (ε * ‖gL‖ / (‖Γ‖ * psiConst Hhat G γ_RH)) :=
      mul_le_mul hInv hAcc' (norm_nonneg _) (by positivity)
    _ = (7 / 20 : ℝ) * ε * ‖gL‖ / ‖Γ‖ := by
      field_simp [hPsiPos.ne', hΓPos.ne']

/-- Relative direction error bound $\|\tilde{s}^\tau - s^\tau\| \le \epsilon^\tau \|s^\tau\|$
from `globalAccuracyCond` (eq. (A.19)). -/
theorem norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (τ : ℕ) (hε : 0 ≤ ε) {d : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH ε (ocp.gradL (w τ)) d) :
    ‖d - exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
        (ocp.gradL (w τ))‖ ≤
      ε * ‖exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
        (ocp.gradL (w τ))‖ := by
  set Hhat := blockDiagHessian (B τ)
  set G := ocp.constraintJac (kktPrimal (w τ))
  set Γ := globalKKT Hhat G
  set gL := ocp.gradL (w τ)
  set s := exactNewtonDir Hhat G gL
  have hUnit : IsUnit Γ := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hΓPos : 0 < ‖Γ‖ := l2_opNorm_globalKKT_pos hCtrl hBdd hDyn τ
  have h1 := norm_sub_exactNewtonDir_le_of_globalAccuracyCond hRH hCtrl hBdd hDyn τ hAcc
  have h2 : ‖gL‖ ≤ ‖Γ‖ * ‖s‖ := norm_gradL_le_mul_norm_exactNewtonDir hUnit gL
  calc
    ‖d - s‖ ≤ (7 / 20 : ℝ) * ε * ‖gL‖ / ‖Γ‖ := h1
    _ ≤ (7 / 20 : ℝ) * ε * (‖Γ‖ * ‖s‖) / ‖Γ‖ := by
      gcongr
    _ = (7 / 20 : ℝ) * (ε * ‖s‖) := by
      field_simp [hΓPos.ne']
    _ ≤ 1 * (ε * ‖s‖) := by
      gcongr; norm_num
    _ = ε * ‖s‖ := one_mul _

/-- Inexact direction norm bound $\|\tilde{s}^\tau\| \le (1 + \epsilon^\tau) \|s^\tau\|$
from `globalAccuracyCond` (eq. (A.27)). -/
theorem norm_le_one_add_mul_norm_exactNewtonDir [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (τ : ℕ) (hε : 0 ≤ ε) {d : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH ε (ocp.gradL (w τ)) d) :
    ‖d‖ ≤ (1 + ε) * ‖exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ))‖ := by
  set s := exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
    (ocp.gradL (w τ))
  have hDiff := norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ hε hAcc
  have hTri : ‖d‖ ≤ ‖d - s‖ + ‖s‖ := by
    simpa [sub_add_cancel] using norm_add_le (d - s) s
  linarith

end GlobalErrorBounds

/-! ### 2. Augmented-Lagrangian Inner Product Bounds ($\mathcal{I}_1$ and $\mathcal{I}_2$) -/

section InnerProductBounds

variable {N n_x n_u : ℕ}

private lemma inner_gradAugL_exactNewtonDir_eq
    {H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    (hH : H.IsSymm) (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (η₁ η₂ : ℝ) {gL s : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL) :
    let dz := kktPrimal s
    let dLam := kktDual s
    ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, s⟫_ℝ =
      -(η₁ / 2) * ‖kktDual gL‖ ^ 2 - (η₂ / 2) * ‖kktPrimal gL‖ ^ 2
        - ⟪dz, Hhat.toEuclideanLin dz⟫_ℝ - (η₁ / 2) * ‖G.toEuclideanLin dz‖ ^ 2
        - η₂ * ⟪H.toEuclideanLin dz, Hhat.toEuclideanLin dz⟫_ℝ
        + (η₂ / 2) * ‖Hhat.toEuclideanLin dz‖ ^ 2
        - 2 * ⟪dLam, G.toEuclideanLin dz⟫_ℝ
        - η₂ * ⟪Gᵀ.toEuclideanLin dLam, H.toEuclideanLin dz⟫_ℝ
        - (η₂ / 2) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 := by
  intro dz dLam
  set gz := kktPrimal gL
  set gl := kktDual gL
  have hgz : gz = -(Hhat.toEuclideanLin dz + Gᵀ.toEuclideanLin dLam) := by
    have h1 := congrArg kktPrimal hNewton
    rw [globalKKT_def, toEuclideanLin_fromBlocks_primal] at h1
    have hneg : kktPrimal (-gL) = -gz := by
      ext i; simp [kktPrimal_ofLp, gz]
    rw [hneg] at h1
    rw [← neg_neg gz, ← h1]
  have hgl : gl = -(G.toEuclideanLin dz) := by
    have h2 := congrArg kktDual hNewton
    rw [globalKKT_def, toEuclideanLin_fromBlocks_dual, toEuclideanLin_zero_apply, add_zero] at h2
    have hneg : kktDual (-gL) = -gl := by
      ext i; simp [kktDual_ofLp, gl]
    rw [hneg] at h2
    rw [← neg_neg gl, ← h2]
  have hP : kktPrimal ((augGradMatrix η₁ η₂ H G).toEuclideanLin gL) =
      gz + η₂ • H.toEuclideanLin gz + η₁ • Gᵀ.toEuclideanLin gl := by
    rw [augGradMatrix_def, toEuclideanLin_fromBlocks_primal]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, toEuclideanLin_ofLp, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gz, gl]
  have hD : kktDual ((augGradMatrix η₁ η₂ H G).toEuclideanLin gL) =
      η₂ • G.toEuclideanLin gz + gl := by
    rw [augGradMatrix_def, toEuclideanLin_fromBlocks_dual]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, toEuclideanLin_ofLp, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, gz, gl]
  rw [inner_kkt, hP, hD]
  have h1 : ⟪gz, dz⟫_ℝ = -⟪dz, Hhat.toEuclideanLin dz⟫_ℝ - ⟪dLam, G.toEuclideanLin dz⟫_ℝ := by
    rw [hgz, inner_neg_left, inner_add_left, real_inner_comm (Hhat.toEuclideanLin dz) dz,
      inner_toEuclideanLin_transpose]
    ring
  have h2 : ⟪H.toEuclideanLin gz, dz⟫_ℝ =
      -⟪H.toEuclideanLin dz, Hhat.toEuclideanLin dz⟫_ℝ -
        ⟪Gᵀ.toEuclideanLin dLam, H.toEuclideanLin dz⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hH, hgz, inner_neg_left, inner_add_left,
      real_inner_comm (Hhat.toEuclideanLin dz)]
    ring
  have h3 : ⟪Gᵀ.toEuclideanLin gl, dz⟫_ℝ = -‖G.toEuclideanLin dz‖ ^ 2 := by
    rw [inner_toEuclideanLin_transpose, hgl, inner_neg_left, real_inner_self_eq_norm_sq]
  have h4 : ⟪G.toEuclideanLin gz, dLam⟫_ℝ =
      -⟪Hhat.toEuclideanLin dz, Gᵀ.toEuclideanLin dLam⟫_ℝ - ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm, hgz, inner_neg_left,
      inner_add_left, real_inner_self_eq_norm_sq]
    ring
  have h5 : ⟪gl, dLam⟫_ℝ = -⟪dLam, G.toEuclideanLin dz⟫_ℝ := by
    rw [hgl, inner_neg_left, real_inner_comm]
  have hnorm_gl : ‖gl‖ ^ 2 = ‖G.toEuclideanLin dz‖ ^ 2 := by
    rw [hgl, norm_neg]
  have hnorm_gz : ‖gz‖ ^ 2 =
      ‖Hhat.toEuclideanLin dz‖ ^ 2 + 2 * ⟪Hhat.toEuclideanLin dz, Gᵀ.toEuclideanLin dLam⟫_ℝ +
        ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 := by
    rw [hgz, norm_neg, norm_add_sq_real]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [h1, h2, h3, h4, h5, hnorm_gl, hnorm_gz]
  ring

private lemma inner_gradAugL_exactNewtonDir_le_intermediate [NeZero n_x]
    {H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    (hH : H.IsSymm) (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {η₁ η₂ Υ_U : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hΥ : 0 ≤ Υ_U)
    (hHnorm : ‖H‖ ≤ Υ_U) (hHhatnorm : ‖Hhat‖ ≤ Υ_U) (hσ : 0 < G.minRowSingularValue)
    {gL s : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL) :
    let dz := kktPrimal s
    let dLam := kktDual s
    let σ := G.minRowSingularValue
    ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, s⟫_ℝ ≤
      -(η₂ / 2) * ‖gL‖ ^ 2 + 3 * η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2
        - ⟪dz, Hhat.toEuclideanLin dz⟫_ℝ
        - (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2
        - (η₂ * σ ^ 2 / 8) * ‖dLam‖ ^ 2 := by
  intro dz dLam σ
  have hEq := inner_gradAugL_exactNewtonDir_eq hH G η₁ η₂ hNewton
  dsimp only at hEq
  rw [hEq]
  have hGrad : -(η₁ / 2) * ‖kktDual gL‖ ^ 2 - (η₂ / 2) * ‖kktPrimal gL‖ ^ 2 ≤
      -(η₂ / 2) * ‖gL‖ ^ 2 := by
    rw [norm_sq_kkt]
    have hmul : (η₂ / 2) * ‖kktDual gL‖ ^ 2 ≤ (η₁ / 2) * ‖kktDual gL‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hHz : ‖H.toEuclideanLin dz‖ ≤ Υ_U * ‖dz‖ :=
    (norm_toEuclideanLin_le H dz).trans (mul_le_mul_of_nonneg_right hHnorm (norm_nonneg dz))
  have hHhatz : ‖Hhat.toEuclideanLin dz‖ ≤ Υ_U * ‖dz‖ :=
    (norm_toEuclideanLin_le Hhat dz).trans
      (mul_le_mul_of_nonneg_right hHhatnorm (norm_nonneg dz))
  have hCross1 : -⟪H.toEuclideanLin dz, Hhat.toEuclideanLin dz⟫_ℝ ≤ Υ_U ^ 2 * ‖dz‖ ^ 2 := by
    have h1 : -⟪H.toEuclideanLin dz, Hhat.toEuclideanLin dz⟫_ℝ ≤
        ‖H.toEuclideanLin dz‖ * ‖Hhat.toEuclideanLin dz‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : ‖H.toEuclideanLin dz‖ * ‖Hhat.toEuclideanLin dz‖ ≤ (Υ_U * ‖dz‖) * (Υ_U * ‖dz‖) :=
      mul_le_mul hHz hHhatz (norm_nonneg _) (mul_nonneg hΥ (norm_nonneg dz))
    linarith [show (Υ_U * ‖dz‖) * (Υ_U * ‖dz‖) = Υ_U ^ 2 * ‖dz‖ ^ 2 by ring]
  have hHhatSq : ‖Hhat.toEuclideanLin dz‖ ^ 2 ≤ Υ_U ^ 2 * ‖dz‖ ^ 2 := by
    have h := mul_le_mul hHhatz hHhatz (norm_nonneg _) (mul_nonneg hΥ (norm_nonneg dz))
    linarith [show ‖Hhat.toEuclideanLin dz‖ * ‖Hhat.toEuclideanLin dz‖ =
        ‖Hhat.toEuclideanLin dz‖ ^ 2 by ring,
      show (Υ_U * ‖dz‖) * (Υ_U * ‖dz‖) = Υ_U ^ 2 * ‖dz‖ ^ 2 by ring]
  have hCross2 : -⟪Gᵀ.toEuclideanLin dLam, H.toEuclideanLin dz⟫_ℝ ≤
      (1 / 4 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 + Υ_U ^ 2 * ‖dz‖ ^ 2 := by
    have h1 : -⟪Gᵀ.toEuclideanLin dLam, H.toEuclideanLin dz⟫_ℝ ≤
        ‖Gᵀ.toEuclideanLin dLam‖ * ‖H.toEuclideanLin dz‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : ‖Gᵀ.toEuclideanLin dLam‖ * ‖H.toEuclideanLin dz‖ ≤
        ‖Gᵀ.toEuclideanLin dLam‖ * (Υ_U * ‖dz‖) :=
      mul_le_mul_of_nonneg_left hHz (norm_nonneg _)
    have hsq : 0 ≤ ((1 / 2 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ - Υ_U * ‖dz‖) ^ 2 := sq_nonneg _
    linarith [show ((1 / 2 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ - Υ_U * ‖dz‖) ^ 2 =
      (1 / 4 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 -
        ‖Gᵀ.toEuclideanLin dLam‖ * (Υ_U * ‖dz‖) + Υ_U ^ 2 * ‖dz‖ ^ 2 by ring]
  have hSing : σ ^ 2 * ‖dLam‖ ^ 2 ≤ ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 := by
    have h := Matrix.minRowSingularValue_mul_norm_le_norm_transpose_mulVec G dLam
    have h' := mul_le_mul h h (mul_nonneg hσ.le (norm_nonneg dLam)) (norm_nonneg _)
    linarith [show (σ * ‖dLam‖) * (σ * ‖dLam‖) = σ ^ 2 * ‖dLam‖ ^ 2 by ring,
      show ‖Gᵀ.toEuclideanLin dLam‖ * ‖Gᵀ.toEuclideanLin dLam‖ =
        ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 by ring]
  have hCross3 : -2 * ⟪dLam, G.toEuclideanLin dz⟫_ℝ ≤
      (η₂ * σ ^ 2 / 8) * ‖dLam‖ ^ 2 + (8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 := by
    have h1 : -⟪dLam, G.toEuclideanLin dz⟫_ℝ ≤ ‖dLam‖ * ‖G.toEuclideanLin dz‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hSq : 0 ≤ (η₂ * σ ^ 2 / 8) * (‖dLam‖ - 8 / (η₂ * σ ^ 2) * ‖G.toEuclideanLin dz‖) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hAlg : (η₂ * σ ^ 2 / 8) * (‖dLam‖ - 8 / (η₂ * σ ^ 2) * ‖G.toEuclideanLin dz‖) ^ 2 =
        (η₂ * σ ^ 2 / 8) * ‖dLam‖ ^ 2 + (8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 -
          2 * (‖dLam‖ * ‖G.toEuclideanLin dz‖) := by
      have hσne : σ ≠ 0 := hσ.ne'
      field_simp [hη₂.ne', hσne]
      ring
    linarith
  have hT1 : -(η₂ * ⟪H.toEuclideanLin dz, Hhat.toEuclideanLin dz⟫_ℝ) ≤
      η₂ * (Υ_U ^ 2 * ‖dz‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hCross1 hη₂.le
    linarith
  have hT2 : (η₂ / 2) * ‖Hhat.toEuclideanLin dz‖ ^ 2 ≤ (η₂ / 2) * (Υ_U ^ 2 * ‖dz‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hHhatSq (by linarith)
  have hT3 : -(η₂ * ⟪Gᵀ.toEuclideanLin dLam, H.toEuclideanLin dz⟫_ℝ) ≤
      η₂ * ((1 / 4 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 + Υ_U ^ 2 * ‖dz‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hCross2 hη₂.le
    linarith
  have hT4 : (η₂ / 4) * (σ ^ 2 * ‖dLam‖ ^ 2) ≤ (η₂ / 4) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hSing (by linarith)
  have hT5 : 0 ≤ (η₂ / 2) * (Υ_U ^ 2 * ‖dz‖ ^ 2) := by positivity
  linarith [show η₂ * (Υ_U ^ 2 * ‖dz‖ ^ 2) = η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2 by ring,
    show (η₂ / 2) * (Υ_U ^ 2 * ‖dz‖ ^ 2) = (1 / 2 : ℝ) * (η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2) by ring,
    show η₂ * ((1 / 4 : ℝ) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 + Υ_U ^ 2 * ‖dz‖ ^ 2) =
      (η₂ / 4) * ‖Gᵀ.toEuclideanLin dLam‖ ^ 2 + η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2 by ring,
    show (η₂ / 4) * (σ ^ 2 * ‖dLam‖ ^ 2) = 2 * ((η₂ * σ ^ 2 / 8) * ‖dLam‖ ^ 2) by ring,
    show (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 =
      (η₁ / 2) * ‖G.toEuclideanLin dz‖ ^ 2 -
        (8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 by ring]

/-- Bound on the exact-Newton directional derivative $\mathcal{I}_1$ (eq. (A.18)). -/
theorem inner_gradAugL_exactNewtonDir_le [NeZero n_x]
    {H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    (hH : H.IsSymm) (hHhat : Hhat.IsSymm)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {γ_RH η₁ η₂ Υ_U σ₀ Υ_c : ℝ}
    (hγRH : 0 < γ_RH) (hRH : ReducedHessianLowerBound Hhat G γ_RH)
    (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1) (hη : η₂ ≤ η₁)
    (hΥ : 0 ≤ Υ_U) (hHnorm : ‖H‖ ≤ Υ_U) (hHhatnorm : ‖Hhat‖ ≤ Υ_U)
    (hσ₀ : 0 < σ₀) (hσ_lo : σ₀ ≤ G.minRowSingularValue) (hσ_hi : G.minRowSingularValue ≤ Υ_c)
    (hCond1 : η₂ ≤ γ_RH / (6 * Υ_U ^ 2 + Υ_c ^ 2 / 4))
    (hCond2 : (2 / σ₀ ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤ η₁ * η₂)
    {gL s : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL) :
    ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, s⟫_ℝ ≤
      -(η₂ / 2) * ‖gL‖ ^ 2 - (η₂ * G.minRowSingularValue ^ 2 / 8) * ‖s‖ ^ 2 := by
  set dz := kktPrimal s
  set dLam := kktDual s
  set σ := G.minRowSingularValue
  have hσ : 0 < σ := lt_of_lt_of_le hσ₀ hσ_lo
  have hInter := inner_gradAugL_exactNewtonDir_le_intermediate hH G hη₂ hη hΥ hHnorm hHhatnorm hσ
    hNewton
  dsimp only at hInter
  -- Orthogonal splitting dz = du + dv with du ∈ range(Gᵀ) and dv ∈ ker(G)
  have hGGt : IsUnit (G * Gᵀ) := Matrix.isUnit_mul_transpose_of_minRowSingularValue_pos hσ
  set uBar : EuclideanSpace ℝ (DualIdx N n_x) := (G * Gᵀ)⁻¹.toEuclideanLin (G.toEuclideanLin dz)
  set du : EuclideanSpace ℝ (PrimalIdx N n_x n_u) := Gᵀ.toEuclideanLin uBar
  set dv : EuclideanSpace ℝ (PrimalIdx N n_x n_u) := dz - du
  have hSplit : dz = du + dv := by simp [dv]
  have hGdu : G.toEuclideanLin du = G.toEuclideanLin dz := by
    change G.toEuclideanLin (Gᵀ.toEuclideanLin uBar) = _
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGGt),
      toEuclideanLin_one_apply]
  have hGdv : G.toEuclideanLin dv = 0 := by
    simp [dv, map_sub, hGdu]
  have hOrth : ⟪du, dv⟫_ℝ = 0 := by
    change ⟪Gᵀ.toEuclideanLin uBar, dv⟫_ℝ = 0
    rw [inner_toEuclideanLin_transpose, hGdv, inner_zero_right]
  have hPyth : ‖dz‖ ^ 2 = ‖du‖ ^ 2 + ‖dv‖ ^ 2 := by
    rw [hSplit, norm_add_sq_real, hOrth]
    ring
  have hQuad : ⟪dz, Hhat.toEuclideanLin dz⟫_ℝ =
      ⟪dv, Hhat.toEuclideanLin dv⟫_ℝ + 2 * ⟪dv, Hhat.toEuclideanLin du⟫_ℝ +
        ⟪du, Hhat.toEuclideanLin du⟫_ℝ := by
    have hSym : ⟪du, Hhat.toEuclideanLin dv⟫_ℝ = ⟪dv, Hhat.toEuclideanLin du⟫_ℝ := by
      rw [← inner_toEuclideanLin_symm hHhat du dv, real_inner_comm]
    rw [hSplit, map_add, inner_add_left, inner_add_right, inner_add_right, hSym]
    ring
  have hRHv : γ_RH * ‖dv‖ ^ 2 ≤ ⟪dv, Hhat.toEuclideanLin dv⟫_ℝ :=
    (reducedHessianLowerBound_iff Hhat G γ_RH).mp hRH dv hGdv
  have hCrossUV : -2 * ⟪dv, Hhat.toEuclideanLin du⟫_ℝ ≤
      (γ_RH / 2) * ‖dv‖ ^ 2 + (2 * Υ_U ^ 2 / γ_RH) * ‖du‖ ^ 2 := by
    have h1 : -⟪dv, Hhat.toEuclideanLin du⟫_ℝ ≤ ‖Hhat‖ * ‖dv‖ * ‖du‖ :=
      (neg_le_abs _).trans (abs_inner_toEuclideanLin_le Hhat dv du)
    have h2 : ‖Hhat‖ * ‖dv‖ * ‖du‖ ≤ Υ_U * ‖dv‖ * ‖du‖ := by gcongr
    have hSq : 0 ≤ (γ_RH / 2) * (‖dv‖ - 2 * Υ_U / γ_RH * ‖du‖) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hAlg : (γ_RH / 2) * (‖dv‖ - 2 * Υ_U / γ_RH * ‖du‖) ^ 2 =
        (γ_RH / 2) * ‖dv‖ ^ 2 + (2 * Υ_U ^ 2 / γ_RH) * ‖du‖ ^ 2 - 2 * (Υ_U * ‖dv‖ * ‖du‖) := by
      field_simp [hγRH.ne']
      ring
    linarith
  have hQuadU : -⟪du, Hhat.toEuclideanLin du⟫_ℝ ≤ Υ_U * ‖du‖ ^ 2 := by
    have h1 : -⟪du, Hhat.toEuclideanLin du⟫_ℝ ≤ ‖Hhat‖ * ‖du‖ * ‖du‖ :=
      (neg_le_abs _).trans (abs_inner_toEuclideanLin_le Hhat du du)
    have h2 : ‖Hhat‖ * ‖du‖ * ‖du‖ ≤ Υ_U * ‖du‖ * ‖du‖ := by gcongr
    linarith [show Υ_U * ‖du‖ * ‖du‖ = Υ_U * ‖du‖ ^ 2 by ring]
  have hσ_sq : σ₀ ^ 2 ≤ σ ^ 2 := (sq_le_sq₀ hσ₀.le hσ.le).mpr hσ_lo
  have hCoeffNonneg : 0 ≤ η₁ / 2 - 8 / (η₂ * σ ^ 2) := by
    have h16 : 16 / σ₀ ^ 2 ≤ η₁ * η₂ := by
      have hpos : 0 ≤ γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH := by positivity
      have hmul : (2 / σ₀ ^ 2) * 8 ≤ (2 / σ₀ ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show (2 / σ₀ ^ 2) * 8 = 16 / σ₀ ^ 2 by ring]
    have h16σ : 16 / σ ^ 2 ≤ η₁ * η₂ :=
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hσ₀) hσ_sq).trans h16
    have hden : 0 < η₂ * σ ^ 2 := mul_pos hη₂ (sq_pos_of_pos hσ)
    rw [sub_nonneg, div_le_iff₀ hden]
    have h16' : 16 ≤ η₁ * η₂ * σ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hσ)).mp h16σ
    linarith [show (η₁ / 2) * (η₂ * σ ^ 2) = η₁ * η₂ * σ ^ 2 / 2 by ring]
  have hGdz_sq : σ ^ 2 * ‖du‖ ^ 2 ≤ ‖G.toEuclideanLin dz‖ ^ 2 := by
    have h := Matrix.minRowSingularValue_sq_mul_norm_sq_le_norm_mul_transpose_mulVec G uBar
    rw [toEuclideanLin_mul_apply] at h
    simpa only [du, hGdu] using h
  have hPenaltyTerm : -(η₁ / 2 - 8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 ≤
      -(η₁ * σ ^ 2 / 2 - 8 / η₂) * ‖du‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hGdz_sq hCoeffNonneg
    have hEqC : (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * σ ^ 2 = η₁ * σ ^ 2 / 2 - 8 / η₂ := by
      field_simp [hη₂.ne', hσ.ne']
    have hAssoc : (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * (σ ^ 2 * ‖du‖ ^ 2) =
        ((η₁ / 2 - 8 / (η₂ * σ ^ 2)) * σ ^ 2) * ‖du‖ ^ 2 := by ring
    rw [hAssoc, hEqC] at hmul
    linarith
  -- Condition 1 gives 3 * η₂ * Υ_U^2 - γ_RH / 2 ≤ -(η₂ * σ^2 / 8)
  have hZCoeff : 3 * η₂ * Υ_U ^ 2 - γ_RH / 2 ≤ -(η₂ * σ ^ 2 / 8) := by
    have hσ_hi_sq : σ ^ 2 ≤ Υ_c ^ 2 := (sq_le_sq₀ hσ.le (hσ.le.trans hσ_hi)).mpr hσ_hi
    have hDenPos : 0 < 6 * Υ_U ^ 2 + Υ_c ^ 2 / 4 := by
      have hpos : 0 < Υ_c ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hσ) hσ_hi_sq
      positivity
    have h1 : η₂ * (6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) ≤ γ_RH := (le_div_iff₀ hDenPos).mp hCond1
    have h2 : η₂ * (6 * Υ_U ^ 2 + σ ^ 2 / 4) ≤ η₂ * (6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hη₂.le
    linarith
  -- Condition 2 gives γ_RH + Υ_U + 2 * Υ_U^2 / γ_RH - η₁ * σ^2 / 2 + 8 / η₂ ≤ 0
  have hUCoeff : γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH - η₁ * σ ^ 2 / 2 + 8 / η₂ ≤ 0 := by
    have hMnonneg : 0 ≤ γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH := by positivity
    have hC2' : 2 * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤ η₁ * η₂ * σ₀ ^ 2 := by
      have h := (div_mul_eq_mul_div 2 (σ₀ ^ 2) _).symm.trans_le hCond2
      exact (div_le_iff₀ (sq_pos_of_pos hσ₀)).mp h
    have hη₁η₂_pos : 0 ≤ η₁ * η₂ := mul_nonneg (hη₂.le.trans hη) hη₂.le
    have hC2σ : 2 * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤ η₁ * η₂ * σ ^ 2 :=
      hC2'.trans (mul_le_mul_of_nonneg_left hσ_sq hη₁η₂_pos)
    have hMulη₂ : η₂ * (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH - η₁ * σ ^ 2 / 2 + 8 / η₂) ≤ 0 := by
      have hRing : η₂ * (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH - η₁ * σ ^ 2 / 2 + 8 / η₂) =
          η₂ * (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) + 8 - η₁ * η₂ * σ ^ 2 / 2 := by
        field_simp [hη₂.ne']
        ring
      have hη₂M : η₂ * (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤
          1 * (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) :=
        mul_le_mul_of_nonneg_right hη₂1 hMnonneg
      rw [hRing]
      linarith
    exact nonpos_of_mul_nonpos_right hMulη₂ hη₂
  have hMain :
      3 * η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2 - ⟪dz, Hhat.toEuclideanLin dz⟫_ℝ -
          (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 ≤
        -(η₂ * σ ^ 2 / 8) * ‖dz‖ ^ 2 := by
    have hVleZ : (γ_RH / 2) * ‖dv‖ ^ 2 ≤ (γ_RH / 2) * ‖dz‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖du‖]) (by linarith)
    have hRHsplit : -(γ_RH * ‖dv‖ ^ 2) = -(γ_RH * ‖dz‖ ^ 2) + γ_RH * ‖du‖ ^ 2 := by
      rw [hPyth]; ring
    have hStep1 :
        3 * η₂ * Υ_U ^ 2 * ‖dz‖ ^ 2 - ⟪dz, Hhat.toEuclideanLin dz⟫_ℝ -
            (η₁ / 2 - 8 / (η₂ * σ ^ 2)) * ‖G.toEuclideanLin dz‖ ^ 2 ≤
          (3 * η₂ * Υ_U ^ 2 - γ_RH / 2) * ‖dz‖ ^ 2 +
            (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH - η₁ * σ ^ 2 / 2 + 8 / η₂) * ‖du‖ ^ 2 := by
      linarith [hQuad, hRHv, hCrossUV, hQuadU, hPenaltyTerm, hVleZ, hRHsplit]
    have hTermZ : (3 * η₂ * Υ_U ^ 2 - γ_RH / 2) * ‖dz‖ ^ 2 ≤ -(η₂ * σ ^ 2 / 8) * ‖dz‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hZCoeff (sq_nonneg _)
    have hTermU : (γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH - η₁ * σ ^ 2 / 2 + 8 / η₂) * ‖du‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hUCoeff (sq_nonneg _)
    linarith
  rw [norm_sq_kkt s]
  linarith

/-- Bound on the perturbation inner product $\mathcal{I}_2$ (eq. (A.20)). -/
theorem inner_gradAugL_perturbation_le
    (H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {η₁ η₂ ε Υ_c : ℝ} (hη₁ : 1 ≤ η₁) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁)
    (hΥ_c : 1 ≤ Υ_c)
    (hH : ‖H‖ ≤ Υ_c) (hHhat : ‖Hhat‖ ≤ Υ_c) (hG : ‖G‖ ≤ Υ_c)
    {gL s d : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL)
    (hErr : ‖d - s‖ ≤ ε * ‖s‖) :
    ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, d - s⟫_ℝ ≤
      10 * ε * η₁ * Υ_c ^ 2 * ‖s‖ ^ 2 := by
  set e := d - s
  set P := augGradMatrix η₁ η₂ H G
  set Γ := globalKKT Hhat G
  set M := P * Γ
  have hgL : gL = -(Γ.toEuclideanLin s) := by
    rw [hNewton, neg_neg]
  have hRewrite : ⟪P.toEuclideanLin gL, e⟫_ℝ = -⟪M.toEuclideanLin s, e⟫_ℝ := by
    rw [hgL, map_neg, inner_neg_left, ← toEuclideanLin_mul_apply]
  rw [hRewrite]
  -- Explicit four-block form of M = P * Γ (eq. A.19 / line 1382)
  have hM : M = Matrix.fromBlocks
      ((1 + η₂ • H) * Hhat + η₁ • (Gᵀ * G)) ((1 + η₂ • H) * Gᵀ)
      (η₂ • (G * Hhat) + G) (η₂ • (G * Gᵀ)) := by
    simp only [M, P, Γ, augGradMatrix_def, globalKKT_def, Matrix.fromBlocks_multiply]
    congr 1
    · simp [Matrix.smul_mul]
    · simp [Matrix.mul_zero]
    · simp [Matrix.smul_mul]
    · simp [Matrix.smul_mul]
  set M₁₁ : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ :=
    (1 + η₂ • H) * Hhat + η₁ • (Gᵀ * G)
  set M₁₂ : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ := (1 + η₂ • H) * Gᵀ
  set M₂₁ : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ := η₂ • (G * Hhat) + G
  set M₂₂ : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ := η₂ • (G * Gᵀ)
  have hGT : ‖Gᵀ‖ ≤ Υ_c := by rwa [l2_opNorm_transpose_eq]
  have hΥ_nn : 0 ≤ Υ_c := by linarith
  have hM₁₁ : ‖M₁₁‖ ≤ Υ_c + η₂ * Υ_c ^ 2 + η₁ * Υ_c ^ 2 := by
    have h1 : M₁₁ = Hhat + η₂ • (H * Hhat) + η₁ • (Gᵀ * G) := by simp [M₁₁, add_mul]
    rw [h1]
    have hHHhat : ‖H * Hhat‖ ≤ Υ_c ^ 2 := l2_opNorm_mul_le_sq hΥ_nn hH hHhat
    have hGTG : ‖Gᵀ * G‖ ≤ Υ_c ^ 2 := l2_opNorm_mul_le_sq hΥ_nn hGT hG
    have hTri1 := norm_add_le (Hhat + η₂ • (H * Hhat)) (η₁ • (Gᵀ * G))
    have hTri2 := norm_add_le Hhat (η₂ • (H * Hhat))
    have hS1 : ‖η₂ • (H * Hhat)‖ = η₂ * ‖H * Hhat‖ := by simp [norm_smul, abs_of_pos hη₂]
    have hS2 : ‖η₁ • (Gᵀ * G)‖ = η₁ * ‖Gᵀ * G‖ := by
      simp [norm_smul, abs_of_pos (by linarith : 0 < η₁)]
    have hB1 := mul_le_mul_of_nonneg_left hHHhat hη₂.le
    have hB2 := mul_le_mul_of_nonneg_left hGTG (by linarith : 0 ≤ η₁)
    linarith
  have hM₁₂ : ‖M₁₂‖ ≤ Υ_c + η₂ * Υ_c ^ 2 := by
    have h1 : M₁₂ = Gᵀ + η₂ • (H * Gᵀ) := by
      change (1 + η₂ • H) * Gᵀ = Gᵀ + η₂ • (H * Gᵀ)
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [h1]
    have hTri := norm_add_le Gᵀ (η₂ • (H * Gᵀ))
    have hS : ‖η₂ • (H * Gᵀ)‖ = η₂ * ‖H * Gᵀ‖ := by simp [norm_smul, abs_of_pos hη₂]
    have hB := mul_le_mul_of_nonneg_left (l2_opNorm_mul_le_sq hΥ_nn hH hGT) hη₂.le
    linarith
  have hM₂₁ : ‖M₂₁‖ ≤ Υ_c + η₂ * Υ_c ^ 2 := by
    have hTri := norm_add_le (η₂ • (G * Hhat)) G
    have hS : ‖η₂ • (G * Hhat)‖ = η₂ * ‖G * Hhat‖ := by simp [norm_smul, abs_of_pos hη₂]
    have hB := mul_le_mul_of_nonneg_left (l2_opNorm_mul_le_sq hΥ_nn hG hHhat) hη₂.le
    linarith
  have hM₂₂ : ‖M₂₂‖ ≤ η₂ * Υ_c ^ 2 := by
    have hS : ‖η₂ • (G * Gᵀ)‖ = η₂ * ‖G * Gᵀ‖ := by simp [norm_smul, abs_of_pos hη₂]
    have hB := mul_le_mul_of_nonneg_left (l2_opNorm_mul_le_sq hΥ_nn hG hGT) hη₂.le
    linarith
  have hBlock : -⟪M.toEuclideanLin s, e⟫_ℝ ≤ (‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖) * ‖e‖ * ‖s‖ := by
    rw [hM, inner_kkt, toEuclideanLin_fromBlocks_primal, toEuclideanLin_fromBlocks_dual,
      inner_add_left, inner_add_left]
    have hb1 := neg_inner_toEuclideanLin_le_of_norm_le M₁₁ (kktPrimal e) (kktPrimal s)
      (norm_kktPrimal_le e) (norm_kktPrimal_le s)
    have hb2 := neg_inner_toEuclideanLin_le_of_norm_le M₁₂ (kktPrimal e) (kktDual s)
      (norm_kktPrimal_le e) (norm_kktDual_le s)
    have hb3 := neg_inner_toEuclideanLin_le_of_norm_le M₂₁ (kktDual e) (kktPrimal s)
      (norm_kktDual_le e) (norm_kktPrimal_le s)
    have hb4 := neg_inner_toEuclideanLin_le_of_norm_le M₂₂ (kktDual e) (kktDual s)
      (norm_kktDual_le e) (norm_kktDual_le s)
    have hAdd := add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)
    linarith [show -(⟪M₁₁.toEuclideanLin (kktPrimal s), kktPrimal e⟫_ℝ +
        ⟪M₁₂.toEuclideanLin (kktDual s), kktPrimal e⟫_ℝ +
        (⟪M₂₁.toEuclideanLin (kktPrimal s), kktDual e⟫_ℝ +
          ⟪M₂₂.toEuclideanLin (kktDual s), kktDual e⟫_ℝ)) =
        -⟪M₁₁.toEuclideanLin (kktPrimal s), kktPrimal e⟫_ℝ +
        -⟪M₁₂.toEuclideanLin (kktDual s), kktPrimal e⟫_ℝ +
        (-⟪M₂₁.toEuclideanLin (kktPrimal s), kktDual e⟫_ℝ +
          -⟪M₂₂.toEuclideanLin (kktDual s), kktDual e⟫_ℝ) by ring,
      show ‖M₁₁‖ * ‖e‖ * ‖s‖ + ‖M₁₂‖ * ‖e‖ * ‖s‖ +
        (‖M₂₁‖ * ‖e‖ * ‖s‖ + ‖M₂₂‖ * ‖e‖ * ‖s‖) =
        (‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖) * ‖e‖ * ‖s‖ by ring]
  have hSum : ‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖ ≤ 10 * η₁ * Υ_c ^ 2 := by
    have hΥle : Υ_c ≤ η₁ * Υ_c ^ 2 :=
      (by nlinarith : Υ_c ≤ Υ_c ^ 2).trans (le_mul_of_one_le_left (sq_nonneg Υ_c) hη₁)
    have hηΥ : η₂ * Υ_c ^ 2 ≤ η₁ * Υ_c ^ 2 := mul_le_mul_of_nonneg_right hη (sq_nonneg Υ_c)
    have hPos : 0 ≤ η₁ * Υ_c ^ 2 := by positivity
    linarith
  have h1 : (‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖) * (‖e‖ * ‖s‖) ≤
      (10 * η₁ * Υ_c ^ 2) * (ε * ‖s‖ * ‖s‖) :=
    mul_le_mul hSum (mul_le_mul_of_nonneg_right hErr (norm_nonneg s))
      (mul_nonneg (norm_nonneg e) (norm_nonneg s)) (by positivity)
  linarith [show (‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖) * ‖e‖ * ‖s‖ =
      (‖M₁₁‖ + ‖M₁₂‖ + ‖M₂₁‖ + ‖M₂₂‖) * (‖e‖ * ‖s‖) by ring,
    show (10 * η₁ * Υ_c ^ 2) * (ε * ‖s‖ * ‖s‖) = 10 * ε * η₁ * Υ_c ^ 2 * ‖s‖ ^ 2 by ring]

end InnerProductBounds

/-! ### 3. Sufficient Condition for a Global Descent Direction (Lemma 3) -/

section Lemma3

variable {N n_x n_u : ℕ}

/-- Explicit iterate-independent threshold $\varpi \ge 1$ for Lemma 3
(`lem:wellposed-global-descent`). -/
noncomputable def descentThreshold (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) : ℝ :=
  let σ₀ := sigmaMinLower γ_C t_C Υ_U
  let Υ_c := 1 + 2 * Υ_U
  max 1 (max ((6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) / γ_RH)
    (max ((2 / σ₀ ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH))
      (80 * Υ_c ^ 2 / σ₀ ^ 2)))

theorem descentThreshold_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    descentThreshold γ_RH γ_C t_C Υ_U =
      max 1 (max ((6 * Υ_U ^ 2 + (1 + 2 * Υ_U) ^ 2 / 4) / γ_RH)
        (max ((2 / sigmaMinLower γ_C t_C Υ_U ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH))
          (80 * (1 + 2 * Υ_U) ^ 2 / sigmaMinLower γ_C t_C Υ_U ^ 2))) := by
  rfl

/-- The descent threshold satisfies $\varpi \ge 1$. -/
theorem one_le_descentThreshold (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U : ℝ) :
    1 ≤ descentThreshold γ_RH γ_C t_C Υ_U :=
  le_max_left _ _

/-- Explicit-threshold form of Lemma 3 (`lem:wellposed-global-descent`): under Assumptions 1--4,
any direction satisfying the global accuracy condition is a global descent direction whenever
$\eta_1 \eta_2 \ge \varpi$, $\eta_2 \le 1/\varpi$, and $\epsilon \eta_1 / \eta_2 \le 1/\varpi$
with $\varpi = \mathrm{descentThreshold}(\gamma_{\mathrm{RH}}, \gamma_C, t_C,
\Upsilon_{\mathrm{Upper}})$. -/
theorem globalDescentCond_of_descentThreshold [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w dSeq : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {D : CompactDomain N n_x n_u}
    {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U) (hComp : CompactnessRegularity ocp w dSeq D Υ_U)
    (τ : ℕ) {η₁ η₂ ε : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hε : 0 ≤ ε)
    {dTilde : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH ε (ocp.gradL (w τ)) dTilde)
    (hProd : descentThreshold γ_RH γ_C t_C Υ_U ≤ η₁ * η₂)
    (hη₂Le : η₂ ≤ 1 / descentThreshold γ_RH γ_C t_C Υ_U)
    (hRatio : ε * η₁ / η₂ ≤ 1 / descentThreshold γ_RH γ_C t_C Υ_U) :
    globalDescentCond ocp η₁ η₂ (w τ) dTilde := by
  set ϖ := descentThreshold γ_RH γ_C t_C Υ_U
  set σ₀ := sigmaMinLower γ_C t_C Υ_U
  set Υ_c := 1 + 2 * Υ_U
  set H := ocp.hessianL (w τ)
  set Hhat := blockDiagHessian (B τ)
  set G := ocp.constraintJac (kktPrimal (w τ))
  set gL := ocp.gradL (w τ)
  set s := exactNewtonDir Hhat G gL
  obtain ⟨hγRH, hRH_all⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hCR := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  rcases hCR with ⟨hSeg, hStage, hTerm, hDyn, _, _, _⟩
  have hwτ : w τ ∈ D.toSet := by
    have h0 := hSeg τ 0 ⟨le_refl 0, zero_le_one⟩
    simpa using h0
  have hϖ1 : 1 ≤ ϖ := one_le_descentThreshold γ_RH γ_C t_C Υ_U
  have hϖPos : 0 < ϖ := lt_of_lt_of_le zero_lt_one hϖ1
  have hη₂1 : η₂ ≤ 1 := hη₂Le.trans ((div_le_one hϖPos).mpr hϖ1)
  have hη₁1 : 1 ≤ η₁ := by
    have h1 : 1 ≤ η₁ * η₂ := hϖ1.trans hProd
    have h2 : η₁ * η₂ ≤ η₁ * 1 := mul_le_mul_of_nonneg_left hη₂1 hη₁.le
    linarith
  have hη : η₂ ≤ η₁ := hη₂1.trans hη₁1
  have hσ₀Pos : 0 < σ₀ := sigmaMinLower_pos hγC ht1 hΥ
  have hσ_lo : σ₀ ≤ G.minRowSingularValue := sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ
  have hGnorm : ‖G‖ ≤ Υ_c := l2_opNorm_constraintJac_le_of_uniformBoundedness hDyn hBdd τ
  have hσ_hi : G.minRowSingularValue ≤ Υ_c :=
    (Matrix.minRowSingularValue_le_l2_opNorm G).trans hGnorm
  have hHnorm : ‖H‖ ≤ Υ_U := ocp.l2_opNorm_hessianL_le_on_compact hComp (by linarith) hwτ
  have hHhatnorm : ‖Hhat‖ ≤ Υ_U := l2_opNorm_blockDiagHessian_le_of_uniformBoundedness hBdd τ
  have hHsymm : H.IsSymm := ocp.isSymm_hessianL hStage hTerm hDyn (w τ)
  have hHhatsymm : Hhat.IsSymm := isSymm_blockDiagHessian (B τ)
  have hUnit : IsUnit (globalKKT Hhat G) := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL :=
    globalKKT_toEuclideanLin_exactNewtonDir hUnit gL
  have hErr : ‖dTilde - s‖ ≤ ε * ‖s‖ :=
    norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ hε hAcc
  -- Extract the three threshold inequalities from ϖ = descentThreshold ...
  have hB1 : (6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) / γ_RH ≤ ϖ := by
    rw [show ϖ = descentThreshold γ_RH γ_C t_C Υ_U from rfl, descentThreshold_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB2 : (2 / σ₀ ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤ ϖ := by
    rw [show ϖ = descentThreshold γ_RH γ_C t_C Υ_U from rfl, descentThreshold_def]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB3 : 80 * Υ_c ^ 2 / σ₀ ^ 2 ≤ ϖ := by
    rw [show ϖ = descentThreshold γ_RH γ_C t_C Υ_U from rfl, descentThreshold_def]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCond1 : η₂ ≤ γ_RH / (6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) := by
    have hNumPos : 0 < 6 * Υ_U ^ 2 + Υ_c ^ 2 / 4 := by positivity
    have hInv : 1 / ϖ ≤ 1 / ((6 * Υ_U ^ 2 + Υ_c ^ 2 / 4) / γ_RH) :=
      one_div_le_one_div_of_le (div_pos hNumPos hγRH) hB1
    rw [one_div_div] at hInv
    exact hη₂Le.trans hInv
  have hCond2 : (2 / σ₀ ^ 2) * (8 + γ_RH + Υ_U + 2 * Υ_U ^ 2 / γ_RH) ≤ η₁ * η₂ :=
    hB2.trans hProd
  have hCond3 : ε * η₁ / η₂ ≤ σ₀ ^ 2 / (80 * Υ_c ^ 2) := by
    have hNumPos : 0 < 80 * Υ_c ^ 2 := by positivity
    have hInv : 1 / ϖ ≤ 1 / (80 * Υ_c ^ 2 / σ₀ ^ 2) :=
      one_div_le_one_div_of_le (div_pos hNumPos (sq_pos_of_pos hσ₀Pos)) hB3
    rw [one_div_div] at hInv
    exact hRatio.trans hInv
  -- Bound I₁ and I₂
  have hI1 : ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, s⟫_ℝ ≤
      -(η₂ / 2) * ‖gL‖ ^ 2 - (η₂ * G.minRowSingularValue ^ 2 / 8) * ‖s‖ ^ 2 :=
    inner_gradAugL_exactNewtonDir_le hHsymm hHhatsymm G hγRH (hRH_all τ) hη₂ hη₂1 hη
      (by linarith) hHnorm hHhatnorm hσ₀Pos hσ_lo hσ_hi hCond1 hCond2 hNewton
  have hI2 : ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, dTilde - s⟫_ℝ ≤
      10 * ε * η₁ * Υ_c ^ 2 * ‖s‖ ^ 2 :=
    inner_gradAugL_perturbation_le H Hhat G hη₁1 hη₂ hη (by linarith)
      (hHnorm.trans (by linarith)) (hHhatnorm.trans (by linarith)) hGnorm hNewton hErr
  -- Combine I₁ + I₂ and apply hCond3
  rw [globalDescentCond_iff, ocp.gradAugL_eq_mul_gradL hStage hTerm hDyn η₁ η₂ (w τ)]
  have hSplitInner : ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, dTilde⟫_ℝ =
      ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, s⟫_ℝ +
        ⟪(augGradMatrix η₁ η₂ H G).toEuclideanLin gL, dTilde - s⟫_ℝ := by
    rw [← inner_add_right, add_sub_cancel]
  have hCancel : 10 * ε * η₁ * Υ_c ^ 2 ≤ η₂ * G.minRowSingularValue ^ 2 / 8 := by
    have h1 : ε * η₁ * (80 * Υ_c ^ 2) ≤ η₂ * σ₀ ^ 2 := by
      have h := (div_le_div_iff₀ hη₂ (by positivity : 0 < 80 * Υ_c ^ 2)).mp hCond3
      linarith
    have hσ_sq : σ₀ ^ 2 ≤ G.minRowSingularValue ^ 2 :=
      (sq_le_sq₀ hσ₀Pos.le (hσ₀Pos.le.trans hσ_lo)).mpr hσ_lo
    have h2 : η₂ * σ₀ ^ 2 ≤ η₂ * G.minRowSingularValue ^ 2 :=
      mul_le_mul_of_nonneg_left hσ_sq hη₂.le
    linarith
  have hSsq : (10 * ε * η₁ * Υ_c ^ 2) * ‖s‖ ^ 2 ≤
      (η₂ * G.minRowSingularValue ^ 2 / 8) * ‖s‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hCancel (sq_nonneg ‖s‖)
  rw [hSplitInner]
  linarith [show 10 * ε * η₁ * Υ_c ^ 2 * ‖s‖ ^ 2 = (10 * ε * η₁ * Υ_c ^ 2) * ‖s‖ ^ 2 by ring]

/-- **Lemma 3** (`lem:wellposed-global-descent`, sufficient condition for a descent direction):
under Assumptions 1--4, there exists an iterate-independent constant $\varpi \ge 1$ such that
whenever $\eta_1 \eta_2 \ge \varpi$ and $\max\{\eta_2, \epsilon \eta_1 / \eta_2\} \le 1/\varpi$,
any direction satisfying the global accuracy condition satisfies the global descent condition. -/
theorem lemma_wellposed_global_descent [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w dSeq : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {D : CompactDomain N n_x n_u}
    {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U) (hComp : CompactnessRegularity ocp w dSeq D Υ_U) :
    ∃ ϖ : ℝ, 1 ≤ ϖ ∧
      ∀ (τ : ℕ) (η₁ η₂ ε : ℝ) (dTilde : EuclideanSpace ℝ (KKTIdx N n_x n_u)),
        0 < η₁ → 0 < η₂ → 0 ≤ ε →
        globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
          γ_RH ε (ocp.gradL (w τ)) dTilde →
        ϖ ≤ η₁ * η₂ → max η₂ (ε * η₁ / η₂) ≤ 1 / ϖ →
        globalDescentCond ocp η₁ η₂ (w τ) dTilde := by
  refine ⟨descentThreshold γ_RH γ_C t_C Υ_U, one_le_descentThreshold γ_RH γ_C t_C Υ_U, ?_⟩
  intro τ η₁ η₂ ε dTilde hη₁ hη₂ hε hAcc hProd hMax
  exact globalDescentCond_of_descentThreshold hRH hCtrl hBdd hComp τ hη₁ hη₂ hε hAcc hProd
    ((le_max_left _ _).trans hMax) ((le_max_right _ _).trans hMax)

end Lemma3

/-! ### 4. Uniform Floor on the Adaptive Accuracy Cap (eq. (A.23)) -/

section CapFloor

variable {N n_x n_u : ℕ}

/-- Iterate-independent lower bound $\epsilon_{\mathrm{cap}}$ on the adaptive accuracy cap
$\epsilon_{\max}^\tau$ for fixed penalty parameters $(\eta_1, \eta_2)$ (eq. (A.23)). -/
noncomputable def epsCapFloor (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U β η₁ η₂ : ℝ) : ℝ :=
  (1 / 2 - β) * η₂ /
    ((1 + η₁ + η₂) * (psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U) ^ 2)

theorem epsCapFloor_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U β η₁ η₂ : ℝ) :
    epsCapFloor γ_RH γ_C t_C Υ_U β η₁ η₂ =
      (1 / 2 - β) * η₂ /
        ((1 + η₁ + η₂) * (psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U) ^ 2) := by
  rfl

/-- Strict positivity of the uniform cap floor $\epsilon_{\mathrm{cap}} > 0$. -/
theorem epsCapFloor_pos {γ_RH γ_C Υ_U β η₁ η₂ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U)
    (hβ : β < 1 / 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 < epsCapFloor γ_RH γ_C t_C Υ_U β η₁ η₂ := by
  rw [epsCapFloor_def]
  have hPsi := psiUpperBound_pos hγRH hγC ht hΥ
  have hUps := upsilonUpperBound_pos hΥ
  have hNum : 0 < (1 / 2 - β) * η₂ := mul_pos (by linarith) hη₂
  have hDen :
      0 < (1 + η₁ + η₂) * (psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U) ^ 2 := by
    positivity
  exact div_pos hNum hDen

/-- Uniform lower bound $\epsilon_{\max}^\tau \ge \epsilon_{\mathrm{cap}}$ for every iteration
$\tau$ when $(\eta_1, \eta_2)$ are held fixed under Assumptions 1--3 (eq. (A.23)). -/
theorem epsMax_ge_capFloor [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U β η₁ η₂ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hβ : β < 1 / 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (τ : ℕ) :
    epsCapFloor γ_RH γ_C t_C Υ_U β η₁ η₂ ≤
      epsMax (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))) γ_RH β η₁ η₂ := by
  set Hhat := blockDiagHessian (B τ)
  set G := ocp.constraintJac (kktPrimal (w τ))
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hσ : 0 < G.minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
      (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hPsiPos : 0 < psiConst Hhat G γ_RH :=
    lt_of_lt_of_le (by norm_num) (twenty_le_psiConst Hhat G hγRH hσ)
  have hUpsPos : 0 < upsilonConst Hhat G :=
    lt_of_lt_of_le zero_lt_one (one_le_upsilonConst Hhat G)
  have hPsiLe : psiConst Hhat G γ_RH ≤ psiUpperBound γ_RH γ_C t_C Υ_U :=
    psiConst_le_psiUpperBound hγRH hCtrl hBdd hDyn τ
  have hUpsLe : upsilonConst Hhat G ≤ upsilonUpperBound Υ_U :=
    upsilonConst_le_upsilonUpperBound hBdd hDyn τ
  have hProdLe : psiConst Hhat G γ_RH * upsilonConst Hhat G ≤
      psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U :=
    mul_le_mul hPsiLe hUpsLe hUpsPos.le (le_of_lt (psiUpperBound_pos hγRH hγC ht1 hΥ))
  have hSqLe : (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 ≤
      (psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hPsiPos.le hUpsPos.le)
      (mul_nonneg (psiUpperBound_pos hγRH hγC ht1 hΥ).le (upsilonUpperBound_pos hΥ).le)).mpr
      hProdLe
  have hDenPos : 0 < (1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 := by
    positivity
  have hDenLe : (1 + η₁ + η₂) * (psiConst Hhat G γ_RH * upsilonConst Hhat G) ^ 2 ≤
      (1 + η₁ + η₂) * (psiUpperBound γ_RH γ_C t_C Υ_U * upsilonUpperBound Υ_U) ^ 2 :=
    mul_le_mul_of_nonneg_left hSqLe (by linarith)
  rw [epsCapFloor_def, epsMax_def]
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) hη₂.le) hDenPos hDenLe

end CapFloor

end Papers.arxiv_2609_33206
