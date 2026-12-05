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

public import Papers.arxiv_2609_33206.SensitivityDecay

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Direction-Error Bound (Lemma 1) and Accuracy-Loop Termination (Lemma 2)

Formalizes Lemmas 1 and 2 (`lem:global-residual-error`, `lem:global-adaptive-well-posed`) of Luke
Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel, and Inexact Newton Method for
Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`), Section 4.2 and Appendix A, under
standard Lean axioms.

## Main declarations

- `dirErrRate`, `dirErrConst1`, `dirErrConst2`
- `lemma_global_direction_error_bound`, `norm_globalResidual_le_of_localResidualCond`
- `globalAccuracyCond_of_local_thresholds`, `accuracyLoopMaxFails`,
  `accuracyLoopTrace_numFails_le`, `lemma_accuracy_loop_finite_termination`,
  `exists_accuracyLoopTrace`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v

private lemma toEuclideanLin_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ ι) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  ext i
  change (A⁻¹.mulVec (A.mulVec v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

/-! ### 3. Lemma 1: Global Direction-Error Bound (`lem:global-residual-error`) -/

section GlobalDirectionError

private lemma sum_pow_le_div_of_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℕ)
    (S : Finset ℕ) (hS : ∀ j ∈ S, b ≤ j) : ∑ j ∈ S, r ^ j ≤ r ^ b / (1 - r) := by
  by_cases hne : S.Nonempty
  · let M := S.max' hne
    have hbM : b ≤ M := hS M (Finset.max'_mem S hne)
    calc
      ∑ j ∈ S, r ^ j ≤ ∑ j ∈ Finset.Icc b M, r ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨hS j hj, Finset.le_max' S j hj⟩)
          fun _ _ _ ↦ pow_nonneg hr0 _
      _ = ∑ t ∈ Finset.range (M - b + 1), r ^ (b + t) :=
        Finset.sum_nbij (fun j ↦ j - b)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp at heq; omega)
          (fun t ht ↦ by
            rw [Finset.mem_coe, Finset.mem_range] at ht
            exact ⟨b + t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by simp⟩)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Nat.add_sub_of_le hj.1])
      _ = r ^ b * ∑ t ∈ Finset.range (M - b + 1), r ^ t := by
        simp_rw [pow_add]; rw [← Finset.mul_sum]
      _ = r ^ b * ((1 - r ^ (M - b + 1)) / (1 - r)) := by
        rw [geom_sum_eq (ne_of_lt hr1)]
        have : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
        have : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
        congr 1; field_simp; ring
      _ ≤ r ^ b * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by linarith [pow_nonneg hr0 (M - b + 1)]) (by linarith)) (pow_nonneg hr0 b)
      _ = r ^ b / (1 - r) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 b) (by linarith)

/-- Exponential overlap decay rate $\rho \in (0, 1)$ in Lemma 1 (`lem:global-residual-error`). -/
noncomputable def dirErrRate (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  sensitivityRate γ_RH γ_C t_C Υ_U μ

theorem dirErrRate_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    dirErrRate γ_RH γ_C t_C Υ_U μ = sensitivityRate γ_RH γ_C t_C Υ_U μ := by rfl

theorem dirErrRate_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < dirErrRate γ_RH γ_C t_C Υ_U μ := sensitivityRate_pos hγRH hγC ht hΥ hμ

theorem dirErrRate_lt_one {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    dirErrRate γ_RH γ_C t_C Υ_U μ < 1 := sensitivityRate_lt_one hγRH hγC ht hΥ hμ

/-- Uniform overlap error prefactor $C_1 = 2 C_d / \sqrt{1 - \rho_d^2} > 0$ in Lemma 1
(`lem:global-residual-error`). -/
noncomputable def dirErrConst1 (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  2 * sensitivityConst γ_RH γ_C t_C Υ_U μ /
    Real.sqrt (1 - (sensitivityRate γ_RH γ_C t_C Υ_U μ) ^ 2)

theorem dirErrConst1_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    dirErrConst1 γ_RH γ_C t_C Υ_U μ =
      2 * sensitivityConst γ_RH γ_C t_C Υ_U μ /
        Real.sqrt (1 - (sensitivityRate γ_RH γ_C t_C Υ_U μ) ^ 2) := by rfl

theorem dirErrConst1_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < dirErrConst1 γ_RH γ_C t_C Υ_U μ := by
  rw [dirErrConst1_def]
  have hC := sensitivityConst_pos hγRH hγC ht hΥ hμ
  have hρ0 := sensitivityRate_pos hγRH hγC ht hΥ hμ
  have hρ1 := sensitivityRate_lt_one hγRH hγC ht hΥ hμ
  exact div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))

/-- Uniform inexactness error prefactor $C_2 = C_{\rm sub} > 0$ in Lemma 1
(`lem:global-residual-error`). -/
noncomputable def dirErrConst2 (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) : ℝ :=
  localKKTInvBound γ_RH γ_C t_C Υ_U μ * (1 + 3 * Υ_U + μ) *
    (1 + dirErrConst1 γ_RH γ_C t_C Υ_U μ)

theorem dirErrConst2_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ : ℝ) :
    dirErrConst2 γ_RH γ_C t_C Υ_U μ =
      localKKTInvBound γ_RH γ_C t_C Υ_U μ * (1 + 3 * Υ_U + μ) *
        (1 + dirErrConst1 γ_RH γ_C t_C Υ_U μ) := by rfl

theorem dirErrConst2_pos {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ) :
    0 < dirErrConst2 γ_RH γ_C t_C Υ_U μ := by
  rw [dirErrConst2_def]
  have hK := localKKTInvBound_pos hγRH hγC ht hΥ hμ
  have hC1 := dirErrConst1_pos hγRH hγC ht hΥ hμ
  have hM : (0 : ℝ) < 1 + 3 * Υ_U + μ := by linarith
  positivity

private lemma local_stage_sq_sum_le {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ)
    (S : Finset ℕ) (hS_le : ∀ j ∈ S, j ≤ P.windowLen i b) (dL dR : ℕ)
    (hdL : P.windowStart i b ≠ 0 → ∀ j ∈ S, dL ≤ j)
    (hdR : P.windowEnd i b < N → ∀ j ∈ S, dR ≤ P.windowLen i b - j) :
    let s := exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ))
    ∑ j ∈ S, ‖Matrix.stageProj kktStage j
        (exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s)‖ ^ 2 ≤
      if P.windowStart i b = 0 ∧ P.windowEnd i b = N then 0
      else dirErrConst1 γ_RH γ_C t_C Υ_U μ ^ 2 *
        max (dirErrRate γ_RH γ_C t_C Υ_U μ ^ (2 * dL))
          (dirErrRate γ_RH γ_C t_C Υ_U μ ^ (2 * dR)) * ‖s‖ ^ 2 := by
  intro s
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  set C_d := sensitivityConst γ_RH γ_C t_C Υ_U μ
  set ρ := sensitivityRate γ_RH γ_C t_C Υ_U μ
  have hCd_pos : 0 < C_d := sensitivityConst_pos hγRH hγC ht1 hΥ hμ0
  have hρ0 : 0 < ρ := sensitivityRate_pos hγRH hγC ht1 hΥ hμ0
  have hρ1 : ρ < 1 := sensitivityRate_lt_one hγRH hγC ht1 hΥ hμ0
  have hρsq1 : ρ ^ 2 < 1 := by nlinarith
  set xL := if P.windowStart i b = 0 then (0 : ℝ) else
    ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
      have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖
  set xR := if hlt : P.windowEnd i b < N then
    Real.sqrt (‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
      ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
      ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2) else 0
  have hterm : ∀ j ∈ S,
      ‖Matrix.stageProj kktStage j
          (exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s)‖ ^ 2 ≤
        2 * C_d ^ 2 *
          ((if P.windowStart i b = 0 then 0 else (ρ ^ 2) ^ j * xL ^ 2) +
           (if P.windowEnd i b < N then (ρ ^ 2) ^ (P.windowLen i b - j) * xR ^ 2 else 0)) := by
    intro j hj
    have hst := local_sensitivity_stage_bound P hRH hCtrl hBdd hDyn hμ τ i b
      ⟨j, Nat.lt_succ_of_le (hS_le j hj)⟩
    set a := if P.windowStart i b = 0 then (0 : ℝ) else ρ ^ j * xL
    set c := if P.windowEnd i b < N then ρ ^ (P.windowLen i b - j) * xR else 0
    have hst' : ‖Matrix.stageProj kktStage j
        (exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s)‖ ≤ C_d * (a + c) := by
      refine hst.trans_eq (congrArg (C_d * ·) ?_)
      congr 1 <;> [ (dsimp only [a, xL]; split_ifs <;> rfl);
                    (dsimp only [c, xR]; split_ifs <;> rfl) ]
    have ha_nn : 0 ≤ a := by dsimp only [a, xL]; split_ifs <;> positivity
    have hc_nn : 0 ≤ c := by dsimp only [c, xR]; split_ifs <;> positivity
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hCd_pos.le (add_nonneg ha_nn hc_nn))).mpr hst'
    have ha_sq : a ^ 2 = if P.windowStart i b = 0 then 0 else (ρ ^ 2) ^ j * xL ^ 2 := by
      dsimp only [a]; split_ifs
      · ring
      · rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    have hc_sq : c ^ 2 = if P.windowEnd i b < N then
        (ρ ^ 2) ^ (P.windowLen i b - j) * xR ^ 2 else 0 := by
      dsimp only [c]; split_ifs
      · rw [mul_pow, ← pow_mul, mul_comm (P.windowLen i b - j) 2, pow_mul]
      · ring
    rw [← ha_sq, ← hc_sq]; nlinarith [sq_nonneg (a - c), sq_nonneg C_d]
  split_ifs with hfull
  · refine (Finset.sum_le_sum hterm).trans ?_
    have hnotlt : ¬ P.windowEnd i b < N := by omega
    simp [hfull.1, hnotlt]
  · have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
    have hL_sum : (∑ j ∈ S, if P.windowStart i b = 0 then (0 : ℝ) else (ρ ^ 2) ^ j * xL ^ 2) ≤
        (ρ ^ (2 * dL) / (1 - ρ ^ 2)) * xL ^ 2 := by
      by_cases hm₁ : P.windowStart i b = 0
      · simp [hm₁, xL]
      · simp only [hm₁, ↓reduceIte, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg xL)
        have hg := sum_pow_le_div_of_ge (sq_nonneg ρ) hρsq1 dL S (hdL hm₁)
        rwa [← pow_mul] at hg
    have hR_sum : (∑ j ∈ S, if P.windowEnd i b < N then
          (ρ ^ 2) ^ (P.windowLen i b - j) * xR ^ 2 else 0) ≤
        (ρ ^ (2 * dR) / (1 - ρ ^ 2)) * xR ^ 2 := by
      by_cases hlt : P.windowEnd i b < N
      · simp only [hlt, ↓reduceIte, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg xR)
        let f : ℕ → ℕ := fun j ↦ P.windowLen i b - j
        have hinj : Set.InjOn f S := fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := hS_le j₁ hj₁; have := hS_le j₂ hj₂; dsimp only [f] at heq; omega
        rw [← Finset.sum_image (f := fun t ↦ (ρ ^ 2) ^ t) hinj]
        have hg := sum_pow_le_div_of_ge (sq_nonneg ρ) hρsq1 dR (S.image f) (fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩; exact hdR hlt j hj)
        rwa [← pow_mul] at hg
      · simp [hlt, xR]
    have hxsq : xL ^ 2 + xR ^ 2 ≤ ‖s‖ ^ 2 := by
      have hxL : xL ^ 2 = if P.windowStart i b = 0 then (0 : ℝ) else
          ‖primalState (kktPrimal s) ⟨P.windowStart i b, by
            have := P.windowStart_lt_windowEnd i b; have := P.windowEnd_le i b; omega⟩‖ ^ 2 := by
        dsimp only [xL]; split_ifs <;> simp
      have hxR : xR ^ 2 = if hlt : P.windowEnd i b < N then
          ‖primalState (kktPrimal s) ⟨P.windowEnd i b, by omega⟩‖ ^ 2 +
            ‖primalCtrl (kktPrimal s) ⟨P.windowEnd i b, hlt⟩‖ ^ 2 +
            ‖dualStage (kktDual s) ⟨P.windowEnd i b + 1, by omega⟩‖ ^ 2 else 0 := by
        dsimp only [xR]; split_ifs <;> [exact Real.sq_sqrt (by positivity); simp]
      rw [hxL, hxR]; exact bdry_norm_sq_add_le P i b s
    set Mpow := max (ρ ^ (2 * dL)) (ρ ^ (2 * dR))
    have hden_pos : 0 < 1 - ρ ^ 2 := by linarith
    have hM_nn : 0 ≤ Mpow := le_trans (pow_nonneg hρ0.le _) (le_max_left _ _)
    have hLR : (ρ ^ (2 * dL) / (1 - ρ ^ 2)) * xL ^ 2 + (ρ ^ (2 * dR) / (1 - ρ ^ 2)) * xR ^ 2 ≤
        (Mpow / (1 - ρ ^ 2)) * ‖s‖ ^ 2 := by
      have h1 : (ρ ^ (2 * dL) / (1 - ρ ^ 2)) * xL ^ 2 ≤ (Mpow / (1 - ρ ^ 2)) * xL ^ 2 := by
        gcongr; exact le_max_left _ _
      have h2 : (ρ ^ (2 * dR) / (1 - ρ ^ 2)) * xR ^ 2 ≤ (Mpow / (1 - ρ ^ 2)) * xR ^ 2 := by
        gcongr; exact le_max_right _ _
      have hsum_eq : (Mpow / (1 - ρ ^ 2)) * xL ^ 2 + (Mpow / (1 - ρ ^ 2)) * xR ^ 2 =
          (Mpow / (1 - ρ ^ 2)) * (xL ^ 2 + xR ^ 2) := by ring
      exact (add_le_add h1 h2).trans (hsum_eq.trans_le
        (mul_le_mul_of_nonneg_left hxsq (div_nonneg hM_nn hden_pos.le)))
    have hC1_sq : dirErrConst1 γ_RH γ_C t_C Υ_U μ ^ 2 = 4 * C_d ^ 2 / (1 - ρ ^ 2) := by
      rw [dirErrConst1_def, div_pow, mul_pow, Real.sq_sqrt hden_pos.le]; norm_num; rfl
    rw [dirErrRate_def, hC1_sq]
    have hnn : 0 ≤ C_d ^ 2 * Mpow * ‖s‖ ^ 2 / (1 - ρ ^ 2) := by positivity
    have hstep := hsum_le.trans
      (mul_le_mul_of_nonneg_left ((add_le_add hL_sum hR_sum).trans hLR) (by positivity))
    have hL_eq : 2 * C_d ^ 2 * (Mpow / (1 - ρ ^ 2) * ‖s‖ ^ 2) =
        2 * (C_d ^ 2 * Mpow * ‖s‖ ^ 2 / (1 - ρ ^ 2)) := by ring
    have hR_eq : 4 * C_d ^ 2 / (1 - ρ ^ 2) * Mpow * ‖s‖ ^ 2 =
        4 * (C_d ^ 2 * Mpow * ‖s‖ ^ 2 / (1 - ρ ^ 2)) := by ring
    rw [hL_eq] at hstep; rw [hR_eq]; linarith

private lemma norm_exactLocalDir_sub_decomposeSubproblem_le {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (i : Fin M) (b : ℕ) :
    let s := exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ))
    ‖exactLocalDir ocp P i b μ (B τ) (w τ) - decomposeSubproblem P i b s‖ ≤
      dirErrConst1 γ_RH γ_C t_C Υ_U μ * ‖s‖ := by
  intro s
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  have hC1_pos := dirErrConst1_pos hγRH hγC ht1 hΥ hμ0
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC1_pos.le (norm_nonneg _))).mp ?_
  rw [← Matrix.sum_norm_sq_stageProj_eq kktStage (Finset.Icc 0 (P.windowLen i b))
    (fun idx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, kktStage_le idx⟩)]
  have h := local_stage_sq_sum_le P hRH hCtrl hBdd hDyn hμ τ i b
    (Finset.Icc 0 (P.windowLen i b)) (fun j hj ↦ (Finset.mem_Icc.mp hj).2) 0 0
    (fun _ _ _ ↦ Nat.zero_le _) (fun _ _ _ ↦ Nat.zero_le _)
  refine h.trans ?_
  split_ifs
  · positivity
  · simp [mul_pow, s]

/-- **Lemma 1 (`lem:global-residual-error`, Global direction-error bound)**:
for $\mu \ge \bar{\mu}$, the composed inexact direction
$\tilde{\bm{d}} = \mathcal{C}(\{\tilde{\bm{d}}_i\})$ approximates the exact global Newton step
$\bm{s}$ with uniform horizon-, subproblem-, and iteration-independent constants `dirErrConst1`,
`dirErrConst2`, and `dirErrRate`. -/
theorem lemma_global_direction_error_bound {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M) (hM : 0 < M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (b : Fin M → ℕ)
    (εLoc : Fin M → ℝ) (hε_nn : ∀ i : Fin M, 0 ≤ εLoc i)
    (dLoc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    (hLoc : ∀ i : Fin M, localResidualCond ocp P i (b i) μ (B τ) (w τ) (dLoc i) (εLoc i)) :
    let s := exactNewtonDir (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ))
    let dTilde := composeDirections P hM b dLoc
    ‖dTilde - s‖ ≤
      (dirErrConst1 γ_RH γ_C t_C Υ_U μ *
          Real.sqrt (∑ i : Fin M,
            if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
            else (dirErrRate γ_RH γ_C t_C Υ_U μ) ^ (2 * b i)) +
        dirErrConst2 γ_RH γ_C t_C Υ_U μ *
          Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2)) * ‖s‖ := by
  intro s dTilde
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  set C1 := dirErrConst1 γ_RH γ_C t_C Υ_U μ; set C2 := dirErrConst2 γ_RH γ_C t_C Υ_U μ
  set ρ := dirErrRate γ_RH γ_C t_C Υ_U μ
  have hC1_pos : 0 < C1 := dirErrConst1_pos hγRH hγC ht1 hΥ hμ0
  have hC2_pos : 0 < C2 := dirErrConst2_pos hγRH hγC ht1 hΥ hμ0
  have hρ0 : 0 < ρ := dirErrRate_pos hγRH hγC ht1 hΥ hμ0
  let dStar : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u) :=
    fun i ↦ exactLocalDir ocp P i (b i) μ (B τ) (w τ)
  let dTildeStar := composeDirections P hM b dStar
  have hinexact_i : ∀ i : Fin M, ‖dLoc i - dStar i‖ ≤ εLoc i * C2 * ‖s‖ := by
    intro i
    have hUl := isUnit_localKKT P hRH hCtrl hBdd hDyn hμ τ i (b i)
    have hKinv := l2_opNorm_inv_localKKT_le P hRH hCtrl hBdd hDyn hμ τ i (b i)
    have hK := l2_opNorm_localKKT_le P hBdd hμ0 τ i (b i)
    have hdiff : dLoc i - dStar i =
        (localKKT ocp P i (b i) μ (B τ) (kktPrimal (w τ)))⁻¹.toEuclideanLin
          (localResidual ocp P i (b i) μ (B τ) (w τ) (dLoc i)) := by
      have h1 := congrArg (localKKT ocp P i (b i) μ (B τ) (kktPrimal (w τ)))⁻¹.toEuclideanLin
        (localResidual_eq_localKKT_sub hUl (dLoc i))
      rw [toEuclideanLin_inv_mul hUl] at h1; exact h1.symm
    have hrhs_le : ‖localQPRhs P i (b i) (ocp.gradL (w τ))‖ ≤ (1 + 3 * Υ_U + μ) * ‖dStar i‖ := by
      rw [show localQPRhs P i (b i) (ocp.gradL (w τ)) =
          -((localKKT ocp P i (b i) μ (B τ) (kktPrimal (w τ))).toEuclideanLin (dStar i)) by
        rw [localKKT_exactLocalDir hUl, neg_neg], norm_neg]
      exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    have hdStar_le : ‖dStar i‖ ≤ (1 + C1) * ‖s‖ := by
      have h1 : ‖dStar i‖ ≤ ‖decomposeSubproblem P i (b i) s‖ +
          ‖dStar i - decomposeSubproblem P i (b i) s‖ := by
        simpa [add_sub_cancel] using norm_add_le (decomposeSubproblem P i (b i) s)
          (dStar i - decomposeSubproblem P i (b i) s)
      have h2 := norm_decomposeSubproblem_le P i (b i) s
      have h3 := norm_exactLocalDir_sub_decomposeSubproblem_le P hRH hCtrl hBdd hDyn hμ τ i (b i)
      linarith
    have hcond := (localResidualCond_iff _ _ _ _ _ _ _ _ _).mp (hLoc i)
    have hKinv_nn := (localKKTInvBound_pos hγRH hγC ht1 hΥ hμ0).le
    have hrhs_s : ‖localQPRhs P i (b i) (ocp.gradL (w τ))‖ ≤ (1 + 3 * Υ_U + μ) * ((1 + C1) * ‖s‖) :=
      hrhs_le.trans (mul_le_mul_of_nonneg_left hdStar_le (by linarith))
    calc
      ‖dLoc i - dStar i‖
          ≤ ‖(localKKT ocp P i (b i) μ (B τ) (kktPrimal (w τ)))⁻¹‖ *
              ‖localResidual ocp P i (b i) μ (B τ) (w τ) (dLoc i)‖ := by
        rw [hdiff]; exact norm_toEuclideanLin_le _ _
      _ ≤ localKKTInvBound γ_RH γ_C t_C Υ_U μ *
            (εLoc i * ‖localQPRhs P i (b i) (ocp.gradL (w τ))‖) :=
        mul_le_mul hKinv hcond (norm_nonneg _) hKinv_nn
      _ ≤ localKKTInvBound γ_RH γ_C t_C Υ_U μ *
            (εLoc i * ((1 + 3 * Υ_U + μ) * ((1 + C1) * ‖s‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs_s (hε_nn i)) hKinv_nn
      _ = εLoc i * C2 * ‖s‖ := by simp only [C2, dirErrConst2_def, C1]; ring
  have hterm1 : ‖dTilde - dTildeStar‖ ≤ C2 * Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2) * ‖s‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [show dTilde - dTildeStar = composeDirections P hM b (fun i ↦ dLoc i - dStar i) from
      (composeDirections_sub P hM b dLoc dStar).symm]
    have hsum_nn : 0 ≤ ∑ i : Fin M, (εLoc i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      ‖composeDirections P hM b (fun i ↦ dLoc i - dStar i)‖ ^ 2
          ≤ ∑ i : Fin M, ‖dLoc i - dStar i‖ ^ 2 := norm_sq_composeDirections_le_sum P hM b _
      _ ≤ ∑ i : Fin M, (εLoc i * C2 * ‖s‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (hε_nn i) hC2_pos.le)
            (norm_nonneg _))).mpr (hinexact_i i)
      _ = (C2 * Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2) * ‖s‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm2 : ‖dTildeStar - s‖ ≤
      C1 * Real.sqrt (∑ i : Fin M,
        if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
        else ρ ^ (2 * b i)) * ‖s‖ := by
    have hsum_nn : 0 ≤ ∑ i : Fin M,
        if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then (0 : ℝ) else ρ ^ (2 * b i) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hρ0.le _]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [show dTildeStar - s = composeDirections P hM b (fun i ↦ dStar i - decomposeSubproblem P i
        (b i) s) by rw [composeDirections_sub, composeDirections_decomposeSubproblem],
      norm_sq_composeDirections]
    have hper_i : ∀ i : Fin M,
        (∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
          if P.coreMem i k then
            ‖Matrix.stageProj kktStage (k - P.windowStart i (b i))
              (dStar i - decomposeSubproblem P i (b i) s)‖ ^ 2 else 0) ≤
        if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
        else C1 ^ 2 * ρ ^ (2 * b i) * ‖s‖ ^ 2 := by
      intro i
      have hlen := P.windowStart_add_windowLen i (b i)
      let Kfin := (Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i))).filter
        (fun k ↦ P.coreMem i k)
      let S := Kfin.image (fun k ↦ k - P.windowStart i (b i))
      have hinj : Set.InjOn (fun k ↦ k - P.windowStart i (b i)) Kfin := fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).1
        dsimp at heq; omega
      rw [← Finset.sum_filter, ← Finset.sum_image (f := fun j ↦ ‖Matrix.stageProj kktStage j
          (dStar i - decomposeSubproblem P i (b i) s)‖ ^ 2) hinj]
      have hbound := local_stage_sq_sum_le P hRH hCtrl hBdd hDyn hμ τ i (b i) S
        (fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1; omega)
        (b i) (b i)
        (fun hne j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          exact P.coreMem_dist_left (Finset.mem_filter.mp hk).2 (Nat.pos_of_ne_zero hne))
        (fun hlt j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have := P.coreMem_dist_right (Finset.mem_filter.mp hk).2 hlt; omega)
      simpa [max_self, C1, ρ, dStar, s] using hbound
    calc
      (∑ i : Fin M, ∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
          if P.coreMem i k then ‖Matrix.stageProj kktStage (k - P.windowStart i (b i))
            (dStar i - decomposeSubproblem P i (b i) s)‖ ^ 2 else 0)
          ≤ ∑ i : Fin M, if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
            else C1 ^ 2 * ρ ^ (2 * b i) * ‖s‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hper_i i
      _ = (C1 * Real.sqrt (∑ i : Fin M,
            if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
            else ρ ^ (2 * b i)) * ‖s‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have htri : ‖dTilde - s‖ ≤ ‖dTilde - dTildeStar‖ + ‖dTildeStar - s‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (dTilde - dTildeStar) (dTildeStar - s)
  linarith

/-- Global KKT residual corollary of Lemma 1 (equation \eqref{eq:lemma2-per-subproblem-residual}
in the proof of Lemma 2). -/
theorem norm_globalResidual_le_of_localResidualCond {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M) (hM : 0 < M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (τ : ℕ) (b : Fin M → ℕ)
    (εLoc : Fin M → ℝ) (hε_nn : ∀ i : Fin M, 0 ≤ εLoc i)
    (dLoc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    (hLoc : ∀ i : Fin M, localResidualCond ocp P i (b i) μ (B τ) (w τ) (dLoc i) (εLoc i)) :
    let Hhat := blockDiagHessian (B τ)
    let G := ocp.constraintJac (kktPrimal (w τ))
    let s := exactNewtonDir Hhat G (ocp.gradL (w τ))
    let dTilde := composeDirections P hM b dLoc
    ‖globalResidual Hhat G (ocp.gradL (w τ)) dTilde‖ ≤
      ‖globalKKT Hhat G‖ *
        (dirErrConst1 γ_RH γ_C t_C Υ_U μ *
            Real.sqrt (∑ i : Fin M,
              if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
              else (dirErrRate γ_RH γ_C t_C Υ_U μ) ^ (2 * b i)) +
          dirErrConst2 γ_RH γ_C t_C Υ_U μ *
            Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2)) * ‖s‖ := by
  intro Hhat G s dTilde
  rw [globalResidual_eq_globalKKT_sub (isUnit_globalKKT hRH hCtrl hBdd hDyn τ)]
  have h2 := lemma_global_direction_error_bound P hM hRH hCtrl hBdd hDyn hμ τ b εLoc hε_nn dLoc
    hLoc
  exact ((norm_toEuclideanLin_le (globalKKT Hhat G) (dTilde - s)).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans_eq (by ring)

end GlobalDirectionError

/-! ### 4. Lemma 2: Finite Termination of the Accuracy Loop (`lem:global-adaptive-well-posed`) -/

section AccuracyLoopTermination

/-- Uniform iteration-independent global accuracy threshold
$\delta(\epsilon) = \epsilon / ((1 + 3 \Upsilon_U)^2 \bar{\Psi} C_{\Gamma^{-1}})$ sufficient to
certify `globalAccuracyCond` solely from local parameters `(b_i, ε_i)`. -/
noncomputable def accuracyThreshold (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U ε : ℝ) : ℝ :=
  ε / ((1 + 3 * Υ_U) ^ 2 * psiUpperBound γ_RH γ_C t_C Υ_U * globalKKTInvBound γ_RH γ_C t_C Υ_U)

theorem accuracyThreshold_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U ε : ℝ) :
    accuracyThreshold γ_RH γ_C t_C Υ_U ε =
      ε / ((1 + 3 * Υ_U) ^ 2 * psiUpperBound γ_RH γ_C t_C Υ_U *
        globalKKTInvBound γ_RH γ_C t_C Υ_U) := by rfl

theorem accuracyThreshold_pos {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hε : 0 < ε) :
    0 < accuracyThreshold γ_RH γ_C t_C Υ_U ε := by
  rw [accuracyThreshold_def]
  have h1 : (0 : ℝ) < 1 + 3 * Υ_U := by linarith
  have h2 := psiUpperBound_pos hγRH hγC ht hΥ
  have h3 := globalKKTInvBound_pos hγRH hγC ht hΥ
  positivity

/-- Parameter-only certificate for `globalAccuracyCond` (equations \eqref{eq:lemma2-certificate}--
\eqref{eq:lemma2-per-subproblem-targets}): whenever every subproblem satisfies the per-subproblem
overlap and tolerance thresholds relative to `accuracyThreshold`, ANY local solves satisfying
`localResidualCond` produce a composed direction passing `globalAccuracyCond`. -/
theorem globalAccuracyCond_of_local_thresholds {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M) (hM : 0 < M)
    {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U μ ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ μ) (hε : 0 < ε) (τ : ℕ) (b : Fin M → ℕ)
    (εLoc : Fin M → ℝ) (hε_nn : ∀ i : Fin M, 0 ≤ εLoc i)
    (dLoc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    (hLoc : ∀ i : Fin M, localResidualCond ocp P i (b i) μ (B τ) (w τ) (dLoc i) (εLoc i))
    (hb_thr : ∀ i : Fin M,
      dirErrConst1 γ_RH γ_C t_C Υ_U μ * (dirErrRate γ_RH γ_C t_C Υ_U μ) ^ (b i) ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M))
    (hε_thr : ∀ i : Fin M,
      dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc i ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)) :
    globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ))) γ_RH ε
      (ocp.gradL (w τ)) (composeDirections P hM b dLoc) := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  set C1 := dirErrConst1 γ_RH γ_C t_C Υ_U μ; set C2 := dirErrConst2 γ_RH γ_C t_C Υ_U μ
  set ρ := dirErrRate γ_RH γ_C t_C Υ_U μ; set δ := accuracyThreshold γ_RH γ_C t_C Υ_U ε
  have hC1_pos : 0 < C1 := dirErrConst1_pos hγRH hγC ht1 hΥ hμ0
  have hC2_pos : 0 < C2 := dirErrConst2_pos hγRH hγC ht1 hΥ hμ0
  have hρ0 : 0 < ρ := dirErrRate_pos hγRH hγC ht1 hΥ hμ0
  have hδ_pos : 0 < δ := accuracyThreshold_pos hγRH hγC ht1 hΥ hε
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpart1 : C1 * Real.sqrt (∑ i : Fin M,
      if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0
      else ρ ^ (2 * b i)) ≤ δ / 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin M,
        if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then (0 : ℝ) else ρ ^ (2 * b i) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hρ0.le _]
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum]
    calc
      (∑ i : Fin M, C1 ^ 2 *
          (if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0 else ρ ^ (2 * b i)))
          ≤ ∑ _i : Fin M, (δ / (2 * Real.sqrt M)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            split_ifs
            · rw [mul_zero]; positivity
            · rw [show C1 ^ 2 * ρ ^ (2 * b i) = (C1 * ρ ^ (b i)) ^ 2 by
                rw [mul_pow, ← pow_mul, mul_comm (b i) 2]]
              exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (hb_thr i)
      _ = (δ / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_pow, mul_pow, Real.sq_sqrt hM_pos.le]; field_simp
  have hpart2 : C2 * Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2) ≤ δ / 2 := by
    have hsum_nn : 0 ≤ ∑ i : Fin M, (εLoc i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hsum_nn, Finset.mul_sum]
    calc
      ∑ i : Fin M, C2 ^ 2 * (εLoc i) ^ 2
          ≤ ∑ _i : Fin M, (δ / (2 * Real.sqrt M)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← mul_pow]
            exact (sq_le_sq₀ (mul_nonneg hC2_pos.le (hε_nn i)) (by positivity)).mpr (hε_thr i)
      _ = (δ / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_pow, mul_pow, Real.sq_sqrt hM_pos.le]; field_simp
  rw [globalAccuracyCond_iff]
  set Hhat := blockDiagHessian (B τ); set G := ocp.constraintJac (kktPrimal (w τ))
  set s := exactNewtonDir Hhat G (ocp.gradL (w τ))
  have hs_le : ‖s‖ ≤ globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (w τ)‖ := by
    rw [show s = exactNewtonDir Hhat G (ocp.gradL (w τ)) from rfl, exactNewtonDir_def, norm_neg]
    exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right
      (l2_opNorm_inv_globalKKT_le hRH hCtrl hBdd hDyn τ) (norm_nonneg _))
  have hG_pos := l2_opNorm_globalKKT_pos hCtrl hBdd hDyn τ
  have hG_le := l2_opNorm_globalKKT_le hBdd hDyn τ
  have hpsi_le := psiConst_le_psiUpperBound hγRH hCtrl hBdd hDyn τ
  have hσ_pos := lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ)
    (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hpsi_pos : 0 < psiConst Hhat G γ_RH :=
    lt_of_lt_of_le (by norm_num) (twenty_le_psiConst Hhat G hγRH hσ_pos)
  have hinv_pos := globalKKTInvBound_pos hγRH hγC ht1 hΥ
  have hpsiU_pos := psiUpperBound_pos hγRH hγC ht1 hΥ
  have hM_pos' : (0 : ℝ) < 1 + 3 * Υ_U := by linarith
  have hratio : ‖globalKKT Hhat G‖ * δ * globalKKTInvBound γ_RH γ_C t_C Υ_U ≤
      ε / (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH) := by
    have hsimp : ‖globalKKT Hhat G‖ * δ * globalKKTInvBound γ_RH γ_C t_C Υ_U =
        ε * ‖globalKKT Hhat G‖ / ((1 + 3 * Υ_U) ^ 2 * psiUpperBound γ_RH γ_C t_C Υ_U) := by
      simp only [δ, accuracyThreshold_def]; field_simp
    rw [hsimp, div_le_div_iff₀ (by positivity) (mul_pos hG_pos hpsi_pos)]
    have hprod := mul_le_mul ((sq_le_sq₀ hG_pos.le hM_pos'.le).mpr hG_le) hpsi_le hpsi_pos.le
      (by positivity)
    calc
      ε * ‖globalKKT Hhat G‖ * (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH)
          = ε * (‖globalKKT Hhat G‖ ^ 2 * psiConst Hhat G γ_RH) := by ring
      _ ≤ ε * ((1 + 3 * Υ_U) ^ 2 * psiUpperBound γ_RH γ_C t_C Υ_U) :=
          mul_le_mul_of_nonneg_left hprod hε.le
  calc
    ‖globalResidual Hhat G (ocp.gradL (w τ)) (composeDirections P hM b dLoc)‖
        ≤ ‖globalKKT Hhat G‖ * (C1 * Real.sqrt (∑ i : Fin M,
              if P.windowStart i (b i) = 0 ∧ P.windowEnd i (b i) = N then 0 else ρ ^ (2 * b i)) +
            C2 * Real.sqrt (∑ i : Fin M, (εLoc i) ^ 2)) * ‖s‖ :=
          norm_globalResidual_le_of_localResidualCond P hM hRH hCtrl hBdd hDyn hμ τ b εLoc hε_nn
            dLoc hLoc
    _ ≤ ‖globalKKT Hhat G‖ * δ * (globalKKTInvBound γ_RH γ_C t_C Υ_U * ‖ocp.gradL (w τ)‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hG_pos.le) hs_le (norm_nonneg _)
          (mul_nonneg hG_pos.le hδ_pos.le)
    _ = (‖globalKKT Hhat G‖ * δ * globalKKTInvBound γ_RH γ_C t_C Υ_U) * ‖ocp.gradL (w τ)‖ := by ring
    _ ≤ (ε / (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH)) * ‖ocp.gradL (w τ)‖ :=
        mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
    _ = ε * ‖ocp.gradL (w τ)‖ / (‖globalKKT Hhat G‖ * psiConst Hhat G γ_RH) := by ring

/-- Explicit uniform upper bound `K : ℕ` on the number of failing passes in the inner accuracy
loop (`lem:global-adaptive-well-posed`, Step 3). -/
noncomputable def accuracyLoopMaxFails {M : ℕ} (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ ϱ_ε ε : ℝ)
    (εLoc₀ : Fin M → ℝ) : ℕ :=
  let target := accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)
  max
    (Finset.univ.sup fun i : Fin M ↦
      Nat.ceil ((Real.sqrt M / ϱ_ε) *
        Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target)))
    (Nat.ceil (Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) /
      (-Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ))))

theorem accuracyLoopMaxFails_def {M : ℕ} (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U μ ϱ_ε ε : ℝ)
    (εLoc₀ : Fin M → ℝ) :
    accuracyLoopMaxFails γ_RH γ_C t_C Υ_U μ ϱ_ε ε εLoc₀ =
      let target := accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)
      max
        (Finset.univ.sup fun i : Fin M ↦
          Nat.ceil ((Real.sqrt M / ϱ_ε) *
            Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target)))
        (Nat.ceil (Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) /
          (-Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ)))) := by rfl

private lemma thresholds_at_maxFails {M : ℕ} (hM : 0 < M)
    {γ_RH γ_C Υ_U μ ϱ_ε ε : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ)
    (hϱ : 0 < ϱ_ε) (hε : 0 < ε) (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i)
    {K : ℕ} (hK : accuracyLoopMaxFails γ_RH γ_C t_C Υ_U μ ϱ_ε ε εLoc₀ ≤ K) :
    (∀ _i : Fin M, dirErrConst1 γ_RH γ_C t_C Υ_U μ *
        (dirErrRate γ_RH γ_C t_C Υ_U μ) ^ K ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)) ∧
    (∀ i : Fin M, dirErrConst2 γ_RH γ_C t_C Υ_U μ *
        (Real.exp (-ϱ_ε / Real.sqrt M) ^ K * εLoc₀ i) ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)) := by
  set target := accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have ht_pos : 0 < target :=
    div_pos (accuracyThreshold_pos hγRH hγC ht hΥ hε) (by positivity)
  have hC1 := dirErrConst1_pos hγRH hγC ht hΥ hμ
  have hC2 := dirErrConst2_pos hγRH hγC ht hΥ hμ
  have hρ0 := dirErrRate_pos hγRH hγC ht hΥ hμ
  have hρ1 := dirErrRate_lt_one hγRH hγC ht hΥ hμ
  rw [accuracyLoopMaxFails_def] at hK
  constructor
  · intro _
    have hlog_neg : 0 < -Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ) :=
      neg_pos.mpr (Real.log_neg hρ0 hρ1)
    have h1 : Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) /
        (-Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ)) ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hK))
    have h2 : Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) +
        (K : ℝ) * Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ) ≤ 0 := by
      have := (div_le_iff₀ hlog_neg).mp h1; linarith
    have h3 : Real.exp (Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) +
        (K : ℝ) * Real.log (dirErrRate γ_RH γ_C t_C Υ_U μ)) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_log (div_pos hC1 ht_pos), Real.exp_nat_mul, Real.exp_log hρ0] at h3
    exact (div_le_one ht_pos).mp (by simpa [div_mul_eq_mul_div] using h3)
  · intro i
    have hKε : Nat.ceil ((Real.sqrt M / ϱ_ε) *
        Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target)) ≤ K :=
      le_trans (Finset.le_sup (f := fun j : Fin M ↦ Nat.ceil ((Real.sqrt M / ϱ_ε) *
        Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ j / target))) (Finset.mem_univ i))
        (le_trans (le_max_left _ _) hK)
    have h1 := mul_le_mul_of_nonneg_left (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hKε))
      (div_pos hϱ hsqrtM_pos).le
    have hsimp : (ϱ_ε / Real.sqrt M) * ((Real.sqrt M / ϱ_ε) *
        Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target)) =
        Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target) := by field_simp
    rw [hsimp] at h1
    have h2 : Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target) +
        (K : ℝ) * (-ϱ_ε / Real.sqrt M) ≤ 0 := by
      have : (K : ℝ) * (-ϱ_ε / Real.sqrt M) = -(ϱ_ε / Real.sqrt M * (K : ℝ)) := by ring
      linarith
    have h3 : Real.exp (Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target) +
        (K : ℝ) * (-ϱ_ε / Real.sqrt M)) ≤ 1 := by simpa using Real.exp_le_exp.mpr h2
    rw [Real.exp_add, Real.exp_log (div_pos (mul_pos hC2 (hε₀ i)) ht_pos), Real.exp_nat_mul] at h3
    exact (div_le_one ht_pos).mp (by
      rwa [show dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target *
          Real.exp (-ϱ_ε / Real.sqrt M) ^ K =
          dirErrConst2 γ_RH γ_C t_C Υ_U μ *
            (Real.exp (-ϱ_ε / Real.sqrt M) ^ K * εLoc₀ i) / target by ring] at h3)

/-- Every valid `AccuracyLoopTrace` terminates in at most `accuracyLoopMaxFails` failing passes. -/
theorem accuracyLoopTrace_numFails_le {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
    {T : AOTDTuning} {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) (hε : 0 < ε) (τ : ℕ)
    {εLoc₀ : Fin M → ℝ} (hε₀ : ∀ i, 0 < εLoc₀ i) {bLoc₀ : Fin M → ℕ}
    (tr : AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) ε εLoc₀ bLoc₀) :
    tr.numFails ≤ accuracyLoopMaxFails γ_RH γ_C t_C Υ_U T.μ T.ϱ_ε ε εLoc₀ := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ T.μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  set K := accuracyLoopMaxFails γ_RH γ_C t_C Υ_U T.μ T.ϱ_ε ε εLoc₀
  by_contra hgt; push Not at hgt
  have hind : ∀ (j : ℕ) (hj : j ≤ tr.numFails) (i : Fin M),
      0 < tr.εLoc ⟨j, Nat.lt_succ_of_le hj⟩ i ∧
      tr.εLoc ⟨j, Nat.lt_succ_of_le hj⟩ i ≤ Real.exp (-T.ϱ_ε / Real.sqrt M) ^ j * εLoc₀ i ∧
      bLoc₀ i + j ≤ tr.bLoc ⟨j, Nat.lt_succ_of_le hj⟩ i := by
    intro j; induction j with
    | zero =>
      intro _ i
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (tr.numFails + 1)) = 0 := rfl
      rw [h0, tr.εLoc_zero, tr.bLoc_zero, pow_zero, one_mul, add_zero]
      exact ⟨hε₀ i, le_rfl, le_rfl⟩
    | succ j ih =>
      intro hj i
      obtain ⟨hpos, hε_le, hb_ge⟩ := ih (Nat.le_of_succ_le hj) i
      let jf : Fin tr.numFails := ⟨j, hj⟩
      rw [show (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (tr.numFails + 1)) = jf.succ from rfl,
        tr.εLoc_step jf i, tr.bLoc_step jf i]
      have hcast : (⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : Fin (tr.numFails + 1)) =
          jf.castSucc := rfl
      rw [hcast] at hpos hε_le hb_ge
      refine ⟨updateLocalTol_pos P T.ϱ_ε hpos i _, ?_, ?_⟩
      · exact ((updateLocalTol_le P T.ϱ_ε_pos hpos.le i _).trans
          (mul_le_mul_of_nonneg_left hε_le (Real.exp_pos _).le)).trans_eq
          (by rw [pow_succ', mul_assoc])
      · have := updateLocalOverlap_ge_succ P T.ϱ_b i
          (globalResidual (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
            (ocp.gradL (w τ)) (composeDirections P hM (tr.bLoc jf.castSucc) (tr.dLoc jf.castSucc)))
          (tr.bLoc jf.castSucc i); omega
  obtain ⟨hb_K, hε_K⟩ := thresholds_at_maxFails hM hγRH hγC ht1 hΥ hμ0 T.ϱ_ε_pos hε εLoc₀ hε₀
    (le_rfl : K ≤ K)
  let kK : Fin tr.numFails := ⟨K, hgt⟩
  have hcastK : (⟨K, Nat.lt_succ_of_le (le_of_lt hgt)⟩ : Fin (tr.numFails + 1)) = kK.castSucc := rfl
  refine tr.fail_before kK (globalAccuracyCond_of_local_thresholds P hM hRH hCtrl hBdd hDyn hμ hε τ
    (tr.bLoc kK.castSucc) (tr.εLoc kK.castSucc)
    (fun i ↦ by rw [← hcastK]; exact (hind K (le_of_lt hgt) i).1.le)
    (tr.dLoc kK.castSucc) (tr.local_res kK.castSucc) (fun i ↦ ?_) (fun i ↦ ?_))
  · have hb_ge : K ≤ tr.bLoc kK.castSucc i := by
      have := (hind K (le_of_lt hgt) i).2.2; rw [hcastK] at this; omega
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (dirErrRate_pos hγRH hγC ht1 hΥ hμ0).le (dirErrRate_lt_one hγRH hγC ht1 hΥ hμ0).le hb_ge)
      (dirErrConst1_pos hγRH hγC ht1 hΥ hμ0).le).trans (hb_K i)
  · have hε_le := (hind K (le_of_lt hgt) i).2.1; rw [hcastK] at hε_le
    exact (mul_le_mul_of_nonneg_left hε_le (dirErrConst2_pos hγRH hγC ht1 hΥ hμ0).le).trans (hε_K i)

/-- **Lemma 2 (`lem:global-adaptive-well-posed`, Finite termination of the accuracy loop)**:
for any outer iteration `τ`, any global tolerance `ε > 0`, any positive initial local tolerances
`εLoc₀`, any initial overlaps `bLoc₀`, and ANY inexact local solver satisfying
\eqref{eq:local-residual-cond}, the residual-driven accuracy loop terminates in at most
`K = accuracyLoopMaxFails ...` failing passes (producing an `AccuracyLoopTrace` with
`tr.numFails ≤ K`), and moreover EVERY `AccuracyLoopTrace` has `tr.numFails ≤ K`. -/
theorem lemma_accuracy_loop_finite_termination {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning) {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) (hε : 0 < ε) (τ : ℕ)
    (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i) (bLoc₀ : Fin M → ℕ)
    (solveLoc : ∀ (i : Fin M) (b : ℕ) (ε_i : ℝ), 0 < ε_i →
      { d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) //
        localResidualCond ocp P i b T.μ (B τ) (w τ) d ε_i }) :
    let K := accuracyLoopMaxFails γ_RH γ_C t_C Υ_U T.μ T.ϱ_ε ε εLoc₀
    (∃ tr : AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) ε εLoc₀ bLoc₀,
      tr.numFails ≤ K ∧
      ∀ (k : Fin (tr.numFails + 1)) (i : Fin M),
        ∃ hpos : 0 < tr.εLoc k i,
          tr.dLoc k i = (solveLoc i (tr.bLoc k i) (tr.εLoc k i) hpos).val) ∧
    (∀ tr : AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) ε εLoc₀ bLoc₀,
      tr.numFails ≤ K) := by
  intro K
  refine ⟨?_, fun tr ↦ accuracyLoopTrace_numFails_le hRH hCtrl hBdd hDyn hμ hε τ hε₀ tr⟩
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hμ0 : 0 ≤ T.μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  let State := { p : (Fin M → ℝ) × (Fin M → ℕ) // ∀ i, 0 < p.1 i }
  let dOf (st : State) (i : Fin M) :
      EuclideanSpace ℝ (KKTIdx (P.windowLen i (st.1.2 i)) n_x n_u) :=
    (solveLoc i (st.1.2 i) (st.1.1 i) (st.2 i)).val
  let rOf (st : State) : EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
    globalResidual (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      (ocp.gradL (w τ)) (composeDirections P hM st.1.2 (dOf st))
  let step : State → State := fun st ↦
    ⟨(fun i ↦ updateLocalTol P T.ϱ_ε i (rOf st) (st.1.1 i),
      fun i ↦ updateLocalOverlap P T.ϱ_b i (rOf st) (st.1.2 i)),
      fun i ↦ updateLocalTol_pos P T.ϱ_ε (st.2 i) i (rOf st)⟩
  let seq : ℕ → State := Nat.rec ⟨(εLoc₀, bLoc₀), hε₀⟩ (fun _ st ↦ step st)
  have hseq : ∀ (k : ℕ) (i : Fin M),
      (seq k).1.1 i ≤ Real.exp (-T.ϱ_ε / Real.sqrt M) ^ k * εLoc₀ i ∧
      bLoc₀ i + k ≤ (seq k).1.2 i := by
    intro k; induction k with
    | zero => intro i; simp [seq]
    | succ k ih =>
      intro i; obtain ⟨hε_le, hb_ge⟩ := ih i
      refine ⟨?_, ?_⟩
      · change updateLocalTol P T.ϱ_ε i (rOf (seq k)) ((seq k).1.1 i) ≤ _
        exact ((updateLocalTol_le P T.ϱ_ε_pos ((seq k).2 i).le i _).trans
          (mul_le_mul_of_nonneg_left hε_le (Real.exp_pos _).le)).trans_eq
          (by rw [pow_succ', mul_assoc])
      · change bLoc₀ i + (k + 1) ≤ updateLocalOverlap P T.ϱ_b i (rOf (seq k)) ((seq k).1.2 i)
        have := updateLocalOverlap_ge_succ P T.ϱ_b i (rOf (seq k)) ((seq k).1.2 i); omega
  have hpass_K : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH ε (ocp.gradL (w τ)) (composeDirections P hM (seq K).1.2 (dOf (seq K))) := by
    obtain ⟨hb_K, hε_K⟩ := thresholds_at_maxFails hM hγRH hγC ht1 hΥ hμ0 T.ϱ_ε_pos hε εLoc₀ hε₀
      (le_rfl : K ≤ K)
    refine globalAccuracyCond_of_local_thresholds P hM hRH hCtrl hBdd hDyn hμ hε τ
      (seq K).1.2 (seq K).1.1 (fun i ↦ ((seq K).2 i).le) (dOf (seq K))
      (fun i ↦ (solveLoc i ((seq K).1.2 i) ((seq K).1.1 i) ((seq K).2 i)).property)
      (fun i ↦ (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
        (dirErrRate_pos hγRH hγC ht1 hΥ hμ0).le (dirErrRate_lt_one hγRH hγC ht1 hΥ hμ0).le
        (by have := (hseq K i).2; omega)) (dirErrConst1_pos hγRH hγC ht1 hΥ hμ0).le).trans (hb_K i))
      (fun i ↦ (mul_le_mul_of_nonneg_left (hseq K i).1
        (dirErrConst2_pos hγRH hγC ht1 hΥ hμ0).le).trans (hε_K i))
  classical
  have hex : ∃ n : ℕ, globalAccuracyCond (blockDiagHessian (B τ))
      (ocp.constraintJac (kktPrimal (w τ))) γ_RH ε (ocp.gradL (w τ))
      (composeDirections P hM (seq n).1.2 (dOf (seq n))) := ⟨K, hpass_K⟩
  let tr : AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) ε εLoc₀ bLoc₀ :=
    { numFails := Nat.find hex
      εLoc := fun k ↦ (seq k.val).1.1
      bLoc := fun k ↦ (seq k.val).1.2
      dLoc := fun k i ↦ dOf (seq k.val) i
      εLoc_zero := rfl
      bLoc_zero := rfl
      local_res := fun k i ↦
        (solveLoc i ((seq k.val).1.2 i) ((seq k.val).1.1 i) ((seq k.val).2 i)).property
      fail_before := fun k ↦ Nat.find_min hex k.isLt
      εLoc_step := fun _ _ ↦ rfl
      bLoc_step := fun _ _ ↦ rfl
      pass_last := Nat.find_spec hex }
  exact ⟨tr, Nat.find_min' hex hpass_K, fun k i ↦ ⟨(seq k.val).2 i, rfl⟩⟩

/-- Quantifier-free existence of a terminating `AccuracyLoopTrace` (instantiating
`lemma_accuracy_loop_finite_termination` with the exact local solver `exactLocalDir`). -/
theorem exists_accuracyLoopTrace {N M n_x n_u : ℕ} [NeZero n_x]
    {ocp : NonlinearOCP N n_x n_u} (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning) {w : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
    {B : ℕ → StageHessianBlocks N n_x n_u} {γ_RH γ_C Υ_U ε : ℝ} {t_C : ℕ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U)
    (hDyn : ∀ k : Fin N, ContDiff ℝ 3 (fun zu : EuclideanSpace ℝ (Fin n_x ⊕ Fin n_u) ↦
      ocp.dyn k (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inl j))
        (WithLp.toLp 2 fun j ↦ zu.ofLp (Sum.inr j))))
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) (hε : 0 < ε) (τ : ℕ)
    (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i) (bLoc₀ : Fin M → ℕ) :
    ∃ tr : AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) ε εLoc₀ bLoc₀,
      tr.numFails ≤ accuracyLoopMaxFails γ_RH γ_C t_C Υ_U T.μ T.ϱ_ε ε εLoc₀ := by
  let solveExact : ∀ (i : Fin M) (b : ℕ) (ε_i : ℝ), 0 < ε_i →
      { d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) //
        localResidualCond ocp P i b T.μ (B τ) (w τ) d ε_i } := fun i b _ hεi ↦
    ⟨exactLocalDir ocp P i b T.μ (B τ) (w τ),
      localResidualCond_exactLocalDir (isUnit_localKKT P hRH hCtrl hBdd hDyn hμ τ i b) hεi.le⟩
  obtain ⟨⟨tr, htr, _⟩, _⟩ :=
    lemma_accuracy_loop_finite_termination P hM T hRH hCtrl hBdd hDyn hμ hε τ εLoc₀ hε₀ bLoc₀
      solveExact
  exact ⟨tr, htr⟩

end AccuracyLoopTermination

end Papers.arxiv_2609_33206
