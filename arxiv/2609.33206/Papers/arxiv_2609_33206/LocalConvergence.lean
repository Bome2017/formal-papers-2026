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

public import Papers.arxiv_2609_33206.Stabilization

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Eventual Unit Step Size and Local Linear Convergence (Lemma 5 and Theorem 2)

Formalizes Section 5 and Appendix B of Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive,
Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`),
proved under standard Lean axioms:

1. **Lemma 5** (`lem:unit-step-size`, `lemma_unit_step_size`): under Assumptions 1--6 with
   $\mu \ge \bar{\mu}$, if the primal--dual iterates converge to a KKT point
   $(z^\ast, \lambda^\ast)$, then the Armijo backtracking line search eventually accepts the unit
   step size $\alpha^\tau = 1$.
2. **Theorem 2** (`thm:local-linear`, `theorem_local_linear_convergence` and
   `theorem_local_linear_convergence_exists`): under the same assumptions, for any stabilized
   accuracy tolerance $\epsilon^{\bar{\tau}} \in (0, 1)$ and any
   $\varphi \in (0, 1 / \epsilon^{\bar{\tau}} - 1)$, the primal--dual error contracts linearly
   with rate $(1 + \varphi)\,\epsilon^{\bar{\tau}} < 1$ for all sufficiently large $\tau$.

## Main declarations

- `tendsto_dir_zero_of_tendsto_kkt`
- `eventually_armijoCond_unit_step`
- `lemma_unit_step_size`
- `theorem_local_linear_convergence`
- `theorem_local_linear_convergence_exists`
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### 1. Private Matrix-Norm and Algebraic Helpers -/

section PrivateHelpers

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma l2_opNorm_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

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

private lemma abs_inner_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  have h1 := abs_real_inner_le_norm u (A.toEuclideanLin v)
  have h2 := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A v) (norm_nonneg u)
  linarith [show ‖u‖ * (‖A‖ * ‖v‖) = ‖A‖ * ‖u‖ * ‖v‖ by ring]

private lemma kktPrimal_fromBlocks_toEuclideanLin {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)
    (v : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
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
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)
    (v : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    kktDual ((Matrix.fromBlocks A B C D).toEuclideanLin v) =
      C.toEuclideanLin (kktPrimal v) + D.toEuclideanLin (kktDual v) := by
  ext i; simp only [kktDual_ofLp, WithLp.ofLp_add, Pi.add_apply]
  change ((Matrix.fromBlocks A B C D).mulVec v.ofLp) (Sum.inr i) =
    (C.mulVec (kktPrimal v).ofLp) i + (D.mulVec (kktDual v).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, kktPrimal_ofLp, kktDual_ofLp]

private lemma l2_opNorm_fromBlocks_le {N n_x n_u : ℕ}
    (A : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (B : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)
    (C : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (D : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set u := (Matrix.fromBlocks A B C D).toEuclideanLin v
  change ‖u‖ ≤ (‖A‖ + ‖B‖ + ‖C‖ + ‖D‖) * ‖v‖
  have hu : ‖u‖ ≤ ‖kktPrimal u‖ + ‖kktDual u‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (‖kktPrimal u‖ + ‖kktDual u‖) ^ 2 := by
      rw [norm_sq_kkt]; nlinarith [norm_nonneg (kktPrimal u), norm_nonneg (kktDual u)]
    nlinarith [norm_nonneg u, norm_nonneg (kktPrimal u), norm_nonneg (kktDual u)]
  have hp : ‖kktPrimal u‖ ≤ (‖A‖ + ‖B‖) * ‖v‖ := by
    simp only [u, kktPrimal_fromBlocks_toEuclideanLin]
    linarith [norm_add_le (A.toEuclideanLin (kktPrimal v)) (B.toEuclideanLin (kktDual v)),
      (norm_toEuclideanLin_le A (kktPrimal v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktPrimal_le v) (norm_nonneg A)),
      (norm_toEuclideanLin_le B (kktDual v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktDual_le v) (norm_nonneg B))]
  have hd : ‖kktDual u‖ ≤ (‖C‖ + ‖D‖) * ‖v‖ := by
    simp only [u, kktDual_fromBlocks_toEuclideanLin]
    linarith [norm_add_le (C.toEuclideanLin (kktPrimal v)) (D.toEuclideanLin (kktDual v)),
      (norm_toEuclideanLin_le C (kktPrimal v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktPrimal_le v) (norm_nonneg C)),
      (norm_toEuclideanLin_le D (kktDual v)).trans
        (mul_le_mul_of_nonneg_left (norm_kktDual_le v) (norm_nonneg D))]
  linarith

private lemma l2_opNorm_smul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {c : ℝ} (hc : 0 ≤ c) (M : Matrix m n ℝ) :
    ‖c • M‖ ≤ c * ‖M‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc]

private lemma l2_opNorm_augHessApprox_sub_le {N n_x n_u : ℕ}
    {η₁ η₂ Υ_U : ℝ} (hη₂ : 0 ≤ η₂)
    {H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ}
    {G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ}
    (hH : ‖H‖ ≤ Υ_U) (hG : ‖G‖ ≤ 1 + 2 * Υ_U) :
    ‖augHessApprox η₁ η₂ H G - augGradMatrix η₁ η₂ H G * globalKKT Hhat G‖ ≤
      (1 + η₂ * (1 + 3 * Υ_U)) * ‖H - Hhat‖ := by
  rw [augHessApprox_sub_augGradMatrix_mul_globalKKT]
  have h0 : ‖(0 : Matrix (PrimalIdx N n_x n_u) (DualIdx N n_x) ℝ)‖ = 0 := norm_zero
  have h0' : ‖(0 : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)‖ = 0 := norm_zero
  have hblk := l2_opNorm_fromBlocks_le ((1 + η₂ • H) * (H - Hhat)) 0 (η₂ • (G * (H - Hhat))) 0
  rw [h0, h0', add_zero, add_zero] at hblk
  have h1 : ‖(1 + η₂ • H) * (H - Hhat)‖ ≤ (1 + η₂ * Υ_U) * ‖H - Hhat‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hadd := norm_add_le (1 : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ) (η₂ • H)
    have h1n : ‖(1 : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)‖ ≤ 1 := l2_opNorm_one_le
    have h2n : ‖η₂ • H‖ ≤ η₂ * Υ_U :=
      (l2_opNorm_smul_le hη₂ H).trans (mul_le_mul_of_nonneg_left hH hη₂)
    linarith
  have h2 : ‖η₂ • (G * (H - Hhat))‖ ≤ η₂ * (1 + 2 * Υ_U) * ‖H - Hhat‖ := by
    refine (l2_opNorm_smul_le hη₂ _).trans ?_
    have hm := (Matrix.l2_opNorm_mul G (H - Hhat)).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    have hm' := mul_le_mul_of_nonneg_left hm hη₂
    linarith [show η₂ * ((1 + 2 * Υ_U) * ‖H - Hhat‖) = η₂ * (1 + 2 * Υ_U) * ‖H - Hhat‖ by ring]
  linarith [show (1 + η₂ * Υ_U) * ‖H - Hhat‖ + η₂ * (1 + 2 * Υ_U) * ‖H - Hhat‖ =
    (1 + η₂ * (1 + 3 * Υ_U)) * ‖H - Hhat‖ by ring]

private lemma l2_opNorm_augHessApprox_le {N n_x n_u : ℕ}
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    let Υ := upsilonConst Hhat G
    let ρ := ‖H - Hhat‖
    ‖augHessApprox η₁ η₂ H G‖ ≤
      4 * Υ ^ 2 * (1 + η₁ + η₂) + ρ + η₂ * (4 * Υ * ρ + ρ ^ 2) := by
  intro Υ ρ
  have hΥ1 : 1 ≤ Υ := one_le_upsilonConst Hhat G
  have hΥ_pos : 0 < Υ := lt_of_lt_of_le zero_lt_one hΥ1
  have hG : ‖G‖ ≤ Υ := norm_G_le_upsilonConst Hhat G
  have hGT : ‖Gᵀ‖ ≤ Υ := by rw [l2_opNorm_transpose_eq]; exact hG
  have hHhat : ‖Hhat‖ ≤ Υ := norm_Hhat_le_upsilonConst Hhat G
  have hH : ‖H‖ ≤ Υ + ρ := by
    have htri : ‖H‖ ≤ ‖H - Hhat‖ + ‖Hhat‖ := by
      simpa [sub_add_cancel] using norm_add_le (H - Hhat) Hhat
    linarith
  have hρ : 0 ≤ ρ := norm_nonneg _
  have h1n : ‖(1 : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)‖ ≤ 1 := l2_opNorm_one_le
  have hIηH : ‖1 + η₂ • H‖ ≤ 1 + η₂ * (Υ + ρ) := by
    have hadd := norm_add_le (1 : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ) (η₂ • H)
    have hs : ‖η₂ • H‖ ≤ η₂ * (Υ + ρ) :=
      (l2_opNorm_smul_le hη₂.le H).trans (mul_le_mul_of_nonneg_left hH hη₂.le)
    linarith
  have hGTG : ‖Gᵀ * G‖ ≤ Υ ^ 2 :=
    (Matrix.l2_opNorm_mul Gᵀ G).trans
      ((mul_le_mul hGT hG (norm_nonneg G) hΥ_pos.le).trans_eq (sq Υ).symm)
  have hGGT : ‖G * Gᵀ‖ ≤ Υ ^ 2 :=
    (Matrix.l2_opNorm_mul G Gᵀ).trans
      ((mul_le_mul hG hGT (norm_nonneg Gᵀ) hΥ_pos.le).trans_eq (sq Υ).symm)
  have hHH : ‖H * H‖ ≤ (Υ + ρ) ^ 2 :=
    (Matrix.l2_opNorm_mul H H).trans
      ((mul_le_mul hH hH (norm_nonneg H) (by positivity)).trans_eq (sq (Υ + ρ)).symm)
  have hb11 : ‖H + η₁ • (Gᵀ * G) + η₂ • (H * H)‖ ≤
      (Υ + ρ) + η₁ * Υ ^ 2 + η₂ * (Υ + ρ) ^ 2 := by
    have h1 := norm_add_le (H + η₁ • (Gᵀ * G)) (η₂ • (H * H))
    have h2 := norm_add_le H (η₁ • (Gᵀ * G))
    have h3 : ‖η₁ • (Gᵀ * G)‖ ≤ η₁ * Υ ^ 2 :=
      (l2_opNorm_smul_le hη₁.le _).trans (mul_le_mul_of_nonneg_left hGTG hη₁.le)
    have h4 : ‖η₂ • (H * H)‖ ≤ η₂ * (Υ + ρ) ^ 2 :=
      (l2_opNorm_smul_le hη₂.le _).trans (mul_le_mul_of_nonneg_left hHH hη₂.le)
    linarith
  have hb12 : ‖(1 + η₂ • H) * Gᵀ‖ ≤ (1 + η₂ * (Υ + ρ)) * Υ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hIηH hGT (norm_nonneg Gᵀ) (by positivity))
  have hb21 : ‖G * (1 + η₂ • H)‖ ≤ Υ * (1 + η₂ * (Υ + ρ)) :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hG hIηH (norm_nonneg _) hΥ_pos.le)
  have hb22 : ‖η₂ • (G * Gᵀ)‖ ≤ η₂ * Υ ^ 2 :=
    (l2_opNorm_smul_le hη₂.le _).trans (mul_le_mul_of_nonneg_left hGGT hη₂.le)
  rw [augHessApprox_eq_fromBlocks]
  have hsum := l2_opNorm_fromBlocks_le (H + η₁ • (Gᵀ * G) + η₂ • (H * H))
    ((1 + η₂ • H) * Gᵀ) (G * (1 + η₂ • H)) (η₂ • (G * Gᵀ))
  have hΥle : Υ ≤ Υ ^ 2 := by nlinarith
  have h1 : 3 * Υ + (η₁ + 4 * η₂) * Υ ^ 2 ≤ 4 * Υ ^ 2 * (1 + η₁ + η₂) := by
    nlinarith [sq_nonneg Υ]
  nlinarith

private lemma quadratic_expansion_identity {N n_x n_u : ℕ}
    (η₁ η₂ : ℝ)
    (H Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {gL gAug s sTilde : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hgAug : gAug = (augGradMatrix η₁ η₂ H G).toEuclideanLin gL)
    (hNewton : (globalKKT Hhat G).toEuclideanLin s = -gL) :
    ⟪gAug, sTilde⟫_ℝ + (1 / 2) * ⟪sTilde, (augHessApprox η₁ η₂ H G).toEuclideanLin sTilde⟫_ℝ =
      (1 / 2) * ⟪gAug, sTilde⟫_ℝ +
        (1 / 2) * ⟪sTilde, (augHessApprox η₁ η₂ H G).toEuclideanLin (sTilde - s)⟫_ℝ +
        (1 / 2) * ⟪sTilde,
          (augHessApprox η₁ η₂ H G - augGradMatrix η₁ η₂ H G * globalKKT Hhat G).toEuclideanLin
            s⟫_ℝ := by
  have hgAug_s : gAug = -((augGradMatrix η₁ η₂ H G * globalKKT Hhat G).toEuclideanLin s) := by
    rw [hgAug, toEuclideanLin_mul_apply, hNewton, map_neg, neg_neg]
  have hsTilde : (augHessApprox η₁ η₂ H G).toEuclideanLin sTilde =
      (augHessApprox η₁ η₂ H G).toEuclideanLin s +
        (augHessApprox η₁ η₂ H G).toEuclideanLin (sTilde - s) := by
    rw [← map_add, add_sub_cancel]
  rw [hsTilde, inner_add_right, toEuclideanLin_sub_apply, inner_sub_right]
  have hcomm : ⟪gAug, sTilde⟫_ℝ =
      -⟪sTilde, (augGradMatrix η₁ η₂ H G * globalKKT Hhat G).toEuclideanLin s⟫_ℝ := by
    rw [real_inner_comm, hgAug_s, inner_neg_right]
  linarith

end PrivateHelpers

/-! ### 2. Convergence of Directions and Eventual Unit Step Size (Lemma 5) -/

section Lemma5

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}

/-- Under Assumptions 1--4 and convergence $w^\tau \to w^\ast$ to a KKT point
($\nabla\mathcal{L}(w^\ast) = 0$), the inexact directions satisfy $\tilde{s}^\tau \to 0$. -/
theorem tendsto_dir_zero_of_tendsto_kkt
    (E : AOTDExecution ocp P hM T γ_RH)
    {D : CompactDomain N n_x n_u}
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hLim : Tendsto E.w atTop (nhds wStar))
    (hKKT : ocp.gradL wStar = 0) :
    Tendsto E.dir atTop (nhds 0) := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  obtain ⟨_, hStage, hTerm, hDyn, _, _, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  have hContGradL : Continuous ocp.gradL := ocp.continuous_gradL hStage hTerm hDyn
  have hGradZero : Tendsto (fun τ ↦ ‖ocp.gradL (E.w τ)‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun τ ↦ ocp.gradL (E.w τ)) atTop (nhds (ocp.gradL wStar)) :=
      (hContGradL.tendsto wStar).comp hLim
    rw [hKKT] at h1
    simpa [norm_zero] using h1.norm
  have hBoundZero : Tendsto
      (fun τ ↦ (2 * globalKKTInvBound γ_RH γ_C t_C Υ_U) * ‖ocp.gradL (E.w τ)‖) atTop (nhds 0) := by
    simpa using hGradZero.const_mul (2 * globalKKTInvBound γ_RH γ_C t_C Υ_U)
  refine squeeze_zero_norm (fun τ ↦ ?_) hBoundZero
  have hσ : 0 < (ocp.constraintJac (kktPrimal (E.w τ))).minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
      (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hεlt : E.ε τ < 1 := E.ε_lt_one τ hγRH hσ
  have h1 := norm_le_one_add_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ
    (E.ε_nonneg τ) (E.accuracy_holds τ)
  have h2 := norm_exactNewtonDir_le_globalKKTInvBound hRH hCtrl hBdd hDyn τ
  have h3 : (1 + E.ε τ) * ‖exactNewtonDir (blockDiagHessian (E.B τ))
      (ocp.constraintJac (kktPrimal (E.w τ))) (ocp.gradL (E.w τ))‖ ≤
      2 * ‖exactNewtonDir (blockDiagHessian (E.B τ))
        (ocp.constraintJac (kktPrimal (E.w τ))) (ocp.gradL (E.w τ))‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
  linarith [show 2 * (globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (E.w τ)‖) =
    (2 * globalKKTInvBound γ_RH γ_C t_C Υ_U) * ‖ocp.gradL (E.w τ)‖ by ring]

/-- Under Assumptions 1--5 with $\mu \ge \bar{\mu}$ and convergence $w^\tau \to w^\ast$ to a KKT
point, the unit step size $\alpha = 1$ satisfies the Armijo line-search condition for all
sufficiently large $\tau$. -/
theorem eventually_armijoCond_unit_step
    (E : AOTDExecution ocp P hM T γ_RH)
    {D : CompactDomain N n_x n_u}
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hMod : ModifiedHessianVanishes ocp E.w E.B)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ)
    (hLim : Tendsto E.w atTop (nhds wStar))
    (hKKT : ocp.gradL wStar = 0) :
    ∀ᶠ τ in atTop, armijoCond ocp (E.η₁ τ) (E.η₂ τ) T.β (E.w τ) (E.dir τ) 1 := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  obtain ⟨hSeg, hStage, hTerm, hDyn, _, _, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  obtain ⟨τBar, hStab, hεBar, _⟩ := lemma_parameter_stabilization E hRH hCtrl hBdd hComp hμ
  set η₁Star := E.η₁ τBar
  set η₂Star := E.η₂ τBar
  set εStar := E.ε τBar
  have hη₁Pos : 0 < η₁Star := E.η₁_pos τBar
  have hη₂Pos : 0 < η₂Star := E.η₂_pos τBar
  have hεPos : 0 < εStar := hεBar.1
  have hεLt1 : εStar < 1 := hεBar.2
  have hDirZero : Tendsto E.dir atTop (nhds 0) :=
    tendsto_dir_zero_of_tendsto_kkt E hRH hCtrl hBdd hComp hLim hKKT
  set cSurplus : ℝ := (1 / 20 : ℝ) * εStar * (1 + η₁Star + η₂Star)
  have hcSurplusPos : 0 < cSurplus := by positivity
  have hTaylor := ocp.augL_taylor_littleO_at_limit hStage hTerm hDyn η₁Star η₂Star hKKT
    hLim hDirZero (show (0 : ℝ) < cSurplus / 12 by positivity)
  have hModTendsto : Tendsto
      (fun τ ↦ ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖) atTop (nhds 0) :=
    (modifiedHessianVanishes_iff _ _ _).mp hMod
  set cDiff : ℝ := 1 + η₂Star * (1 + 3 * Υ_U)
  have hcDiffZero : Tendsto
      (fun τ ↦ cDiff * ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖) atTop (nhds 0) := by
    simpa using hModTendsto.const_mul cDiff
  set ΥMax : ℝ := upsilonUpperBound Υ_U
  have hHessErrZero : Tendsto (fun τ ↦
      let ρ := ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖
      εStar * (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2))) atTop (nhds 0) := by
    have hsq : Tendsto (fun τ ↦ ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ ^ 2)
        atTop (nhds 0) := by simpa using hModTendsto.pow 2
    have hinner : Tendsto (fun τ ↦
        4 * ΥMax * ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ +
          ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ ^ 2) atTop (nhds 0) := by
      simpa using (hModTendsto.const_mul (4 * ΥMax)).add hsq
    simpa using (hModTendsto.add (hinner.const_mul η₂Star)).const_mul εStar
  have hEvDiff : ∀ᶠ τ in atTop,
      cDiff * ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ < cSurplus / 3 := by
    have h := Metric.tendsto_nhds.mp hcDiffZero (cSurplus / 3) (by positivity)
    filter_upwards [h] with τ hτ
    rw [Real.dist_eq, sub_zero] at hτ
    exact (le_abs_self _).trans_lt hτ
  have hEvHess : ∀ᶠ τ in atTop,
      let ρ := ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖
      εStar * (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2)) < cSurplus / 3 := by
    have h := Metric.tendsto_nhds.mp hHessErrZero (cSurplus / 3) (by positivity)
    filter_upwards [h] with τ hτ
    rw [Real.dist_eq, sub_zero] at hτ
    exact (le_abs_self _).trans_lt hτ
  filter_upwards [eventually_ge_atTop τBar, hTaylor, hEvDiff, hEvHess] with τ hτ hTay hDiffB hHessB
  obtain ⟨hη₁Eq, hη₂Eq, hεEq, _, hDesc⟩ := hStab τ hτ
  rw [armijoCond_iff, one_smul, one_mul, hη₁Eq, hη₂Eq]
  rw [hη₁Eq, hη₂Eq, globalDescentCond_iff] at hDesc
  set w := E.w τ
  set H := ocp.hessianL w
  set Hhat := blockDiagHessian (E.B τ)
  set G := ocp.constraintJac (kktPrimal w)
  set Γ := globalKKT Hhat G
  set gL := ocp.gradL w
  set gAug := ocp.gradAugL η₁Star η₂Star w
  set s := exactNewtonDir Hhat G gL
  set sTilde := E.dir τ
  set Υ := upsilonConst Hhat G
  set Ψ := psiConst Hhat G γ_RH
  set ρ := ‖H - Hhat‖
  have hUnit : IsUnit Γ := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hNewton : Γ.toEuclideanLin s = -gL := globalKKT_toEuclideanLin_exactNewtonDir hUnit gL
  have hgAugEq : gAug = (augGradMatrix η₁Star η₂Star H G).toEuclideanLin gL :=
    ocp.gradAugL_eq_mul_gradL hStage hTerm hDyn η₁Star η₂Star w
  have hAcc : globalAccuracyCond Hhat G γ_RH εStar gL sTilde := by
    rw [← hεEq]; exact E.accuracy_holds τ
  have hsErr : ‖sTilde - s‖ ≤ εStar * ‖s‖ :=
    norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ hεPos.le hAcc
  have hsTildeLe : ‖sTilde‖ ≤ 2 * ‖s‖ := by
    have h1 := norm_le_one_add_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ hεPos.le hAcc
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hεLt1]) (norm_nonneg s))
  have hsTildeSq : ‖sTilde‖ ^ 2 ≤ 4 * ‖s‖ ^ 2 := by
    nlinarith only [hsTildeLe, norm_nonneg sTilde, norm_nonneg s]
  have hwD : w ∈ D.toSet := by
    simpa [w] using hSeg τ 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hHle : ‖H‖ ≤ Υ_U := ocp.l2_opNorm_hessianL_le_on_compact hComp (by linarith only [hΥ]) hwD
  have hGle : ‖G‖ ≤ 1 + 2 * Υ_U := l2_opNorm_constraintJac_le_of_uniformBoundedness hDyn hBdd τ
  have hΥ1 : 1 ≤ Υ := one_le_upsilonConst Hhat G
  have hΥleMax : Υ ≤ ΥMax := upsilonConst_le_upsilonUpperBound hBdd hDyn τ
  have hσ : 0 < G.minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
      (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hΨPos : 0 < Ψ := lt_of_lt_of_le (by norm_num) (twenty_le_psiConst Hhat G hγRH hσ)
  have hTermA : (cSurplus / 12) * ‖sTilde‖ ^ 2 ≤ (cSurplus / 3) * ‖s‖ ^ 2 := by
    nlinarith only [hcSurplusPos, hsTildeSq]
  have hTermB : (1 / 2) * ⟪sTilde,
      (augHessApprox η₁Star η₂Star H G -
        augGradMatrix η₁Star η₂Star H G * Γ).toEuclideanLin s⟫_ℝ ≤
      (cSurplus / 3) * ‖s‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_inner_toEuclideanLin_le
      (augHessApprox η₁Star η₂Star H G - augGradMatrix η₁Star η₂Star H G * Γ) sTilde s)
    have h2 : ‖augHessApprox η₁Star η₂Star H G - augGradMatrix η₁Star η₂Star H G * Γ‖ ≤
        cDiff * ρ :=
      l2_opNorm_augHessApprox_sub_le (η₁ := η₁Star) (Hhat := Hhat) hη₂Pos.le hHle hGle
    have h3 : ‖augHessApprox η₁Star η₂Star H G - augGradMatrix η₁Star η₂Star H G * Γ‖ *
        ‖sTilde‖ * ‖s‖ ≤ (cDiff * ρ) * (2 * ‖s‖) * ‖s‖ := by
      have hm1 := mul_le_mul h2 hsTildeLe (norm_nonneg sTilde)
        (mul_nonneg (by positivity) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right hm1 (norm_nonneg s)
    have h4 : (1 / 2) * ((cDiff * ρ) * (2 * ‖s‖) * ‖s‖) = (cDiff * ρ) * ‖s‖ ^ 2 := by ring
    have h5 : (cDiff * ρ) * ‖s‖ ^ 2 ≤ (cSurplus / 3) * ‖s‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hDiffB.le (sq_nonneg ‖s‖)
    linarith only [h1, h3, h4, h5]
  have hTermC : (1 / 2) * ⟪sTilde, (augHessApprox η₁Star η₂Star H G).toEuclideanLin
      (sTilde - s)⟫_ℝ ≤
      (4 * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) + cSurplus / 3) * ‖s‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_inner_toEuclideanLin_le
      (augHessApprox η₁Star η₂Star H G) sTilde (sTilde - s))
    have hHcal : ‖augHessApprox η₁Star η₂Star H G‖ ≤
        4 * Υ ^ 2 * (1 + η₁Star + η₂Star) + ρ + η₂Star * (4 * Υ * ρ + ρ ^ 2) :=
      l2_opNorm_augHessApprox_le hη₁Pos hη₂Pos H Hhat G
    have hρ : 0 ≤ ρ := norm_nonneg _
    have hHcalMax : ‖augHessApprox η₁Star η₂Star H G‖ ≤
        4 * Υ ^ 2 * (1 + η₁Star + η₂Star) + (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2)) := by
      have hm : 4 * Υ * ρ ≤ 4 * ΥMax * ρ :=
        mul_le_mul_of_nonneg_right (by linarith only [hΥleMax]) hρ
      nlinarith only [hHcal, hm, hη₂Pos]
    have hProd : ‖sTilde‖ * ‖sTilde - s‖ ≤ 2 * εStar * ‖s‖ ^ 2 := by
      have hm := mul_le_mul hsTildeLe hsErr (norm_nonneg _) (by positivity)
      linarith only [hm, show 2 * ‖s‖ * (εStar * ‖s‖) = 2 * εStar * ‖s‖ ^ 2 by ring]
    have h2 : (1 / 2) * (‖augHessApprox η₁Star η₂Star H G‖ * ‖sTilde‖ * ‖sTilde - s‖) ≤
        εStar * ‖augHessApprox η₁Star η₂Star H G‖ * ‖s‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hProd (norm_nonneg (augHessApprox η₁Star η₂Star H G))
      linarith only [hm, show ‖augHessApprox η₁Star η₂Star H G‖ * (‖sTilde‖ * ‖sTilde - s‖) =
        ‖augHessApprox η₁Star η₂Star H G‖ * ‖sTilde‖ * ‖sTilde - s‖ by ring]
    have hHessB' : εStar * (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2)) ≤ cSurplus / 3 := hHessB.le
    have h3 : εStar * ‖augHessApprox η₁Star η₂Star H G‖ ≤
        4 * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) + cSurplus / 3 := by
      have hm := mul_le_mul_of_nonneg_left hHcalMax hεPos.le
      linarith only [hm, hHessB',
        show εStar * (4 * Υ ^ 2 * (1 + η₁Star + η₂Star) + (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2))) =
          4 * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) +
            εStar * (ρ + η₂Star * (4 * ΥMax * ρ + ρ ^ 2)) by ring]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖s‖)
    linarith only [h1, h2, h4]
  have hCapBound : (405 / 100 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) * ‖s‖ ^ 2 ≤
      -(1 / 2 - T.β) * ⟪gAug, sTilde⟫_ℝ := by
    have hεCap : εStar ≤ epsMax Hhat G γ_RH T.β η₁Star η₂Star := by
      rw [← hεEq, ← hη₁Eq, ← hη₂Eq]; exact E.ε_le_epsMax τ
    rw [epsMax_def] at hεCap
    have h1 : (405 / 100 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) ≤
        (405 / 100 : ℝ) * (1 / 2 - T.β) * η₂Star / Ψ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hεCap
        (show (0 : ℝ) ≤ (405 / 100 : ℝ) * Υ ^ 2 * (1 + η₁Star + η₂Star) by positivity)
      have halg : (405 / 100 : ℝ) * Υ ^ 2 * (1 + η₁Star + η₂Star) *
          ((1 / 2 - T.β) * η₂Star / ((1 + η₁Star + η₂Star) * (Ψ * Υ) ^ 2)) =
          (405 / 100 : ℝ) * (1 / 2 - T.β) * η₂Star / Ψ ^ 2 := by
        have hΥne : Υ ≠ 0 := (lt_of_lt_of_le zero_lt_one hΥ1).ne'
        have hsumNe : 1 + η₁Star + η₂Star ≠ 0 := by linarith only [hη₁Pos, hη₂Pos]
        have hΨne : Ψ ≠ 0 := hΨPos.ne'
        field_simp
      linarith only [hmul, halg,
        show (405 / 100 : ℝ) * Υ ^ 2 * (1 + η₁Star + η₂Star) * εStar =
          (405 / 100 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) by ring]
    have h2 : ‖s‖ ^ 2 ≤ (49 / 400 : ℝ) * Ψ ^ 2 * ‖gL‖ ^ 2 := by
      have hs1 : ‖s‖ ≤ ‖Γ⁻¹‖ * ‖gL‖ := norm_exactNewtonDir_le_inv_mul_gradL Hhat G gL
      have hΓinv : ‖Γ⁻¹‖ ≤ (7 / 20 : ℝ) * Ψ :=
        l2_opNorm_inv_globalKKT_le_seven_twentieths_psi hRH hCtrl hBdd hDyn τ
      have hs2 : ‖s‖ ≤ (7 / 20 : ℝ) * Ψ * ‖gL‖ :=
        hs1.trans (mul_le_mul_of_nonneg_right hΓinv (norm_nonneg gL))
      nlinarith only [hs2, norm_nonneg s, norm_nonneg gL, hΨPos]
    have hβPos : 0 < 1 / 2 - T.β := by linarith only [T.β_lt_half]
    have hcoeffPos : 0 ≤ (405 / 100 : ℝ) * (1 / 2 - T.β) * η₂Star / Ψ ^ 2 := by positivity
    have h3 : (405 / 100 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) * ‖s‖ ^ 2 ≤
        ((405 / 100 : ℝ) * (1 / 2 - T.β) * η₂Star / Ψ ^ 2) *
          ((49 / 400 : ℝ) * Ψ ^ 2 * ‖gL‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖s‖)).trans
        (mul_le_mul_of_nonneg_left h2 hcoeffPos)
    have h4 : ((405 / 100 : ℝ) * (1 / 2 - T.β) * η₂Star / Ψ ^ 2) *
        ((49 / 400 : ℝ) * Ψ ^ 2 * ‖gL‖ ^ 2) =
        (3969 / 8000 : ℝ) * (1 / 2 - T.β) * η₂Star * ‖gL‖ ^ 2 := by
      have hΨne : Ψ ≠ 0 := hΨPos.ne'
      field_simp; ring
    have h5 : (3969 / 8000 : ℝ) * (1 / 2 - T.β) * η₂Star * ‖gL‖ ^ 2 ≤
        (1 / 2 - T.β) * ((η₂Star / 2) * ‖gL‖ ^ 2) := by
      have hnn : 0 ≤ (1 / 2 - T.β) * η₂Star * ‖gL‖ ^ 2 := by positivity
      linarith only [hnn, show (1 / 2 - T.β) * ((η₂Star / 2) * ‖gL‖ ^ 2) =
        (1 / 2 : ℝ) * ((1 / 2 - T.β) * η₂Star * ‖gL‖ ^ 2) by ring]
    have h6 : (1 / 2 - T.β) * ((η₂Star / 2) * ‖gL‖ ^ 2) ≤ -(1 / 2 - T.β) * ⟪gAug, sTilde⟫_ℝ := by
      nlinarith only [hDesc, hβPos]
    linarith only [h3, h4, h5, h6]
  have hSurplusLe : cSurplus ≤ (1 / 20 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) := by
    have hsq : 1 ≤ Υ ^ 2 := by nlinarith only [hΥ1]
    have hpos : 0 ≤ (1 / 20 : ℝ) * εStar * (1 + η₁Star + η₂Star) := by positivity
    have hm := mul_le_mul_of_nonneg_left hsq hpos
    linarith only [hm, show (1 / 20 : ℝ) * εStar * (1 + η₁Star + η₂Star) * 1 = cSurplus by
      dsimp only [cSurplus]; ring,
      show (1 / 20 : ℝ) * εStar * (1 + η₁Star + η₂Star) * Υ ^ 2 =
        (1 / 20 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) by ring]
  have hTayUp : ocp.augLagrangian η₁Star η₂Star (w + sTilde) ≤
      ocp.augLagrangian η₁Star η₂Star w + ⟪gAug, sTilde⟫_ℝ +
        (1 / 2) * ⟪sTilde, (augHessApprox η₁Star η₂Star H G).toEuclideanLin sTilde⟫_ℝ +
        (cSurplus / 12) * ‖sTilde‖ ^ 2 := by
    linarith only [(abs_le.mp hTay).2]
  have hQuadId := quadratic_expansion_identity η₁Star η₂Star H Hhat G hgAugEq hNewton
    (sTilde := sTilde)
  have hSumCoeff : 4 * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) + cSurplus ≤
      (405 / 100 : ℝ) * εStar * Υ ^ 2 * (1 + η₁Star + η₂Star) := by
    linarith only [hSurplusLe]
  have hSumMul := mul_le_mul_of_nonneg_right hSumCoeff (sq_nonneg ‖s‖)
  linarith only [hTayUp, hQuadId, hTermA, hTermB, hTermC, hSumMul, hCapBound]

/-- **Lemma 5** (`lem:unit-step-size`, Eventual unit step size): under Assumptions 1--5 with
$\mu \ge \bar{\mu}$, if $w^\tau \to w^\ast$ with $\nabla\mathcal{L}(w^\ast) = 0$, then the
backtracking Armijo line search accepts $\alpha^\tau = 1$ for all sufficiently large $\tau$
(strictly generalizing the statement of Lemma 5, since Assumption 6 is not required here once
Assumption 4 provides $C^3$ regularity on the compact domain). -/
theorem lemma_unit_step_size
    (E : AOTDExecution ocp P hM T γ_RH)
    {D : CompactDomain N n_x n_u}
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hMod : ModifiedHessianVanishes ocp E.w E.B)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ)
    (hLim : Tendsto E.w atTop (nhds wStar))
    (hKKT : ocp.gradL wStar = 0) :
    ∀ᶠ τ in atTop, E.stepSize τ = 1 := by
  filter_upwards [eventually_armijoCond_unit_step E hRH hCtrl hBdd hComp hMod hμ hLim hKKT] with
    τ hArm
  rw [E.stepSize_def τ, armijoStepSize_def]
  have h0 : (fun α : ℝ ↦ ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ)) 1 ≤
      (fun α : ℝ ↦ ocp.augLagrangian (E.η₁ τ) (E.η₂ τ) (E.w τ + α • E.dir τ)) 0 +
        T.β * ⟪ocp.gradAugL (E.η₁ τ) (E.η₂ τ) (E.w τ), E.dir τ⟫_ℝ := by
    simpa [armijoCond_iff, one_smul, zero_smul, add_zero, one_mul] using hArm
  rw [Optimization.backtrackArmijoExp_eq_zero h0, pow_zero]

end Lemma5

/-! ### 3. Local Linear Convergence (Theorem 2) -/

section Theorem2

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH γ_C Υ_U Υ_L : ℝ} {t_C : ℕ}

/-- **Theorem 2** (`thm:local-linear`, Local linear convergence): under Assumptions 1--6 with
$\mu \ge \bar{\mu}$, given any stabilization index $\bar{\tau}$ where the accuracy tolerance
freezes at $\epsilon^{\bar{\tau}} \in (0, 1)$, for every
$\varphi \in (0, 1 / \epsilon^{\bar{\tau}} - 1)$ we have $(1 + \varphi)\,\epsilon^{\bar{\tau}} < 1$
and $\|w^{\tau+1} - w^\ast\| \le (1 + \varphi)\,\epsilon^{\bar{\tau}} \|w^\tau - w^\ast\|$ for
all sufficiently large $\tau$. -/
theorem theorem_local_linear_convergence
    (E : AOTDExecution ocp P hM T γ_RH)
    {D : CompactDomain N n_x n_u}
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hMod : ModifiedHessianVanishes ocp E.w E.B)
    (hLip : LocalLipschitzRegularity ocp wStar U Υ_L)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ)
    (hLim : Tendsto E.w atTop (nhds wStar))
    (hKKT : ocp.gradL wStar = 0)
    {τBar : ℕ} (hStab : ∀ τ ≥ τBar, E.ε τ = E.ε τBar)
    (hεBar : E.ε τBar ∈ Set.Ioo 0 1) :
    ∀ φ ∈ Set.Ioo 0 (1 / E.ε τBar - 1),
      (1 + φ) * E.ε τBar < 1 ∧
      ∀ᶠ τ in atTop, ‖E.w (τ + 1) - wStar‖ ≤ (1 + φ) * E.ε τBar * ‖E.w τ - wStar‖ := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  obtain ⟨_, hStage, hTerm, hDyn, _, _, _⟩ := (compactnessRegularity_iff _ _ _ _ _).mp hComp
  obtain ⟨hOpenU, hwStarU, _, _⟩ := (localLipschitzRegularity_iff _ _ _ _).mp hLip
  obtain ⟨r, hrPos, hBallSub⟩ := Metric.isOpen_iff.mp hOpenU wStar hwStarU
  have hUnitStep : ∀ᶠ τ in atTop, E.stepSize τ = 1 :=
    lemma_unit_step_size E hRH hCtrl hBdd hComp hMod hμ hLim hKKT
  set Cinv : ℝ := globalKKTInvBound γ_RH γ_C t_C Υ_U
  have hCinvPos : 0 < Cinv := globalKKTInvBound_pos hγRH hγC ht1 hΥ
  have hErrNormZero : Tendsto (fun τ ↦ ‖E.w τ - wStar‖) atTop (nhds 0) := by
    have hsub : Tendsto (fun τ ↦ E.w τ - wStar) atTop (nhds 0) := by
      simpa [sub_self] using hLim.sub (tendsto_const_nhds (x := wStar))
    simpa [norm_zero] using hsub.norm
  have hModZero : Tendsto
      (fun τ ↦ ‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖) atTop (nhds 0) :=
    (modifiedHessianVanishes_iff _ _ _).mp hMod
  have hFactorZero : Tendsto (fun τ ↦
      Cinv * (‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ +
        5 * Υ_L * ‖E.w τ - wStar‖)) atTop (nhds 0) := by
    simpa using (hModZero.add (hErrNormZero.const_mul (5 * Υ_L))).const_mul Cinv
  have hEvBall : ∀ᶠ τ in atTop, ‖E.w τ - wStar‖ < r := by
    filter_upwards [Metric.tendsto_nhds.mp hLim r hrPos] with τ hτ
    rwa [dist_eq_norm] at hτ
  intro φ hφ
  set εBar := E.ε τBar
  have hεPos : 0 < εBar := hεBar.1
  have hRateLt : (1 + φ) * εBar < 1 := by
    have h1 : 1 + φ < 1 / εBar := by linarith only [hφ.2]
    have h2 := (lt_div_iff₀ hεPos).mp h1
    linarith only [h2]
  refine ⟨hRateLt, ?_⟩
  set δ : ℝ := φ * εBar / (1 + εBar)
  have hδPos : 0 < δ := by
    have hφPos : 0 < φ := hφ.1
    positivity
  have hEvFactor : ∀ᶠ τ in atTop,
      Cinv * (‖ocp.hessianL (E.w τ) - blockDiagHessian (E.B τ)‖ +
        5 * Υ_L * ‖E.w τ - wStar‖) < δ := by
    have h := Metric.tendsto_nhds.mp hFactorZero δ hδPos
    filter_upwards [h] with τ hτ
    rw [Real.dist_eq, sub_zero] at hτ
    exact (le_abs_self _).trans_lt hτ
  filter_upwards [hUnitStep, eventually_ge_atTop τBar, hEvBall, hEvFactor] with
    τ hStep hτ hBall hFac
  have hεEq : E.ε τ = εBar := hStab τ hτ
  have hNext : E.w (τ + 1) = E.w τ + E.dir τ := by rw [E.w_succ τ, hStep, one_smul]
  have hSegU : ∀ t ∈ Set.Icc (0 : ℝ) 1, wStar + t • (E.w τ - wStar) ∈ U := fun t ht ↦ by
    apply hBallSub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hBall
  set Hhat := blockDiagHessian (E.B τ)
  set G := ocp.constraintJac (kktPrimal (E.w τ))
  set Γ := globalKKT Hhat G
  set gL := ocp.gradL (E.w τ)
  set s := exactNewtonDir Hhat G gL
  have hUnit : IsUnit Γ := isUnit_globalKKT hRH hCtrl hBdd hDyn τ
  have hExactEq : E.w τ + s - wStar =
      Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin (E.w τ - wStar) - gL) := by
    have hId : Γ⁻¹.toEuclideanLin (Γ.toEuclideanLin (E.w τ - wStar)) = E.w τ - wStar := by
      rw [← toEuclideanLin_mul_apply,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
        toEuclideanLin_one_apply]
    rw [map_sub, hId, show s = -(Γ⁻¹.toEuclideanLin gL) from exactNewtonDir_def Hhat G gL]
    abel
  have hExactBound : ‖E.w τ + s - wStar‖ ≤ δ * ‖E.w τ - wStar‖ := by
    rw [hExactEq]
    have h1 := norm_toEuclideanLin_le Γ⁻¹ (Γ.toEuclideanLin (E.w τ - wStar) - gL)
    have h2 : ‖Γ⁻¹‖ ≤ Cinv := l2_opNorm_inv_globalKKT_le hRH hCtrl hBdd hDyn τ
    have h3 := ocp.norm_globalKKT_mul_sub_gradL_le_of_localLipschitz hStage hTerm hDyn
      hLip hKKT hSegU Hhat
    rw [norm_sub_rev Hhat (ocp.hessianL (E.w τ))] at h3
    have h4 : ‖Γ⁻¹‖ * ‖Γ.toEuclideanLin (E.w τ - wStar) - gL‖ ≤
        Cinv * ((‖ocp.hessianL (E.w τ) - Hhat‖ + 5 * Υ_L * ‖E.w τ - wStar‖) * ‖E.w τ - wStar‖) :=
      mul_le_mul h2 h3 (norm_nonneg _) hCinvPos.le
    have h5 : Cinv * ((‖ocp.hessianL (E.w τ) - Hhat‖ + 5 * Υ_L * ‖E.w τ - wStar‖) *
        ‖E.w τ - wStar‖) =
        (Cinv * (‖ocp.hessianL (E.w τ) - Hhat‖ + 5 * Υ_L * ‖E.w τ - wStar‖)) * ‖E.w τ - wStar‖ := by
      ring
    exact h1.trans (h4.trans (h5.le.trans (mul_le_mul_of_nonneg_right hFac.le (norm_nonneg _))))
  have hAcc : globalAccuracyCond Hhat G γ_RH εBar gL (E.dir τ) := by
    rw [← hεEq]; exact E.accuracy_holds τ
  have hInexactErr : ‖E.dir τ - s‖ ≤ εBar * ‖s‖ :=
    norm_sub_exactNewtonDir_le_mul_norm_exactNewtonDir hRH hCtrl hBdd hDyn τ hεPos.le hAcc
  have hsBound : ‖s‖ ≤ ‖E.w τ + s - wStar‖ + ‖E.w τ - wStar‖ := by
    simpa [show (E.w τ + s - wStar) - (E.w τ - wStar) = s by abel] using
      norm_sub_le (E.w τ + s - wStar) (E.w τ - wStar)
  have hTri : ‖E.w (τ + 1) - wStar‖ ≤ ‖E.w τ + s - wStar‖ + ‖E.dir τ - s‖ := by
    rw [hNext, show E.w τ + E.dir τ - wStar = (E.w τ + s - wStar) + (E.dir τ - s) by abel]
    exact norm_add_le _ _
  have hComb : ‖E.w (τ + 1) - wStar‖ ≤
      (1 + εBar) * ‖E.w τ + s - wStar‖ + εBar * ‖E.w τ - wStar‖ := by
    have hm := mul_le_mul_of_nonneg_left hsBound hεPos.le
    linarith only [hTri, hInexactErr, hm]
  have hFinalCoeff : (1 + εBar) * δ + εBar = (1 + φ) * εBar := by
    have hden : 1 + εBar ≠ 0 := by linarith only [hεPos]
    dsimp only [δ]; field_simp; ring
  have hMulDelta :=
    mul_le_mul_of_nonneg_left hExactBound (by linarith only [hεPos] : (0 : ℝ) ≤ 1 + εBar)
  calc
    ‖E.w (τ + 1) - wStar‖
        ≤ (1 + εBar) * ‖E.w τ + s - wStar‖ + εBar * ‖E.w τ - wStar‖ := hComb
    _ ≤ (1 + εBar) * (δ * ‖E.w τ - wStar‖) + εBar * ‖E.w τ - wStar‖ := by
        linarith only [hMulDelta]
    _ = ((1 + εBar) * δ + εBar) * ‖E.w τ - wStar‖ := by ring
    _ = (1 + φ) * εBar * ‖E.w τ - wStar‖ := by rw [hFinalCoeff]

/-- **Theorem 2** (`thm:local-linear`, existential form): combines Lemma 4 and Theorem 2 to assert
the existence of a stabilization threshold $\bar{\tau}$ with frozen tolerance
$\epsilon^{\bar{\tau}} \in (0, 1)$ yielding local linear convergence at rate
$(1 + \varphi)\,\epsilon^{\bar{\tau}} < 1$ for every
$\varphi \in (0, 1 / \epsilon^{\bar{\tau}} - 1)$. -/
theorem theorem_local_linear_convergence_exists
    (E : AOTDExecution ocp P hM T γ_RH)
    {D : CompactDomain N n_x n_u}
    {wStar : EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {U : Set (EuclideanSpace ℝ (KKTIdx N n_x n_u))}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hMod : ModifiedHessianVanishes ocp E.w E.B)
    (hLip : LocalLipschitzRegularity ocp wStar U Υ_L)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ)
    (hLim : Tendsto E.w atTop (nhds wStar))
    (hKKT : ocp.gradL wStar = 0) :
    ∃ τBar : ℕ,
      (∀ τ ≥ τBar, E.ε τ = E.ε τBar) ∧
      E.ε τBar ∈ Set.Ioo 0 1 ∧
      ∀ φ ∈ Set.Ioo 0 (1 / E.ε τBar - 1),
        (1 + φ) * E.ε τBar < 1 ∧
        ∀ᶠ τ in atTop, ‖E.w (τ + 1) - wStar‖ ≤ (1 + φ) * E.ε τBar * ‖E.w τ - wStar‖ := by
  obtain ⟨τBar, hStab, hεBar, _⟩ := lemma_parameter_stabilization E hRH hCtrl hBdd hComp hμ
  exact ⟨τBar, fun τ hτ ↦ (hStab τ hτ).2.2.1, hεBar,
    theorem_local_linear_convergence E hRH hCtrl hBdd hComp hMod hLip hμ hLim hKKT
      (fun τ hτ ↦ (hStab τ hτ).2.2.1) hεBar⟩

end Theorem2

end Papers.arxiv_2609_33206
