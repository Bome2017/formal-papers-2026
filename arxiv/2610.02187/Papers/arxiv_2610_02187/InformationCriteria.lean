module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02187.Tolerance
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.Matrix.LeastSingularValue
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact and Measured-State Information Criteria for Robust Stabilization

Trajectory bounds, Theorem 1, `\eqref{eq:information-rank}`, and
the scalar discontinuity example from Section 3 (`sec:experiments`) and Appendix A.1
(`app:information`) of Peregudin and Dinh (`arXiv:2610.02187v1`).
Source: `main.tex` (Section 3, Appendix A.1). Errata: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02187

open Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Trajectory Perturbation Bounds and Perturbation Helpers -/
section Helpers

/-- Explicit positive multiplier bounding `‖x - x⁰‖` in terms of `‖W‖` over `T` steps. -/
def trajPerturbConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (T + 1 : ℝ) * (1 + ‖A‖) ^ T

lemma trajPerturbConst_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    trajPerturbConst A T = Real.sqrt (T + 1 : ℝ) * (1 + ‖A‖) ^ T := by rfl

lemma trajPerturbConst_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℕ) :
    0 < trajPerturbConst A T :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by linarith [norm_nonneg A]) T)

private lemma l2VecNorm_colVec_le_l2OpNorm {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (j : c) : l2VecNorm (colVec M j) ≤ ‖M‖ := by
  have hcol : colVec M j = M *ᵥ Pi.single j 1 := by
    ext i; simp only [colVec_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  have hunit : l2VecNorm (Pi.single j (1 : ℝ)) = 1 := by
    have hsq : l2VecNorm (Pi.single j (1 : ℝ)) ^ 2 = 1 := by
      rw [l2VecNorm_sq]; simp [Pi.single_apply]
    nlinarith [l2VecNorm_nonneg (Pi.single j (1 : ℝ))]
  rw [hcol]; exact (l2VecNorm_mulVec_le M _).trans_eq (by rw [hunit, mul_one])

/-- Trajectory bound for fixed `U`: `‖x - x₀‖ ≤ trajPerturbConst A T * ‖W‖`. -/
theorem l2OpNorm_sub_traj_le {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {W : Matrix (Fin n) (Fin T) ℝ} {x0 x : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx0_init : ∀ i : Fin n, x0 i 0 = 0) (hx_init : ∀ i : Fin n, x i 0 = 0)
    (hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U)
    (hdyn : nextBlock x = A * prevBlock x + B * U + W) :
    ‖x - x0‖ ≤ trajPerturbConst A T * ‖W‖ := by
  let E := x - x0
  have hcol : ∀ k : ℕ, ∀ hk : k < T + 1, l2VecNorm (colVec E ⟨k, hk⟩) ≤ (1 + ‖A‖) ^ k * ‖W‖ := by
    intro k; induction k with
    | zero => intro hk; rw [show colVec E ⟨0, hk⟩ = 0 by
        ext i; simp [E, colVec_apply, hx_init i, hx0_init i], l2VecNorm_zero]; positivity
    | succ k ih =>
      intro hk; let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hstep : colVec E t.succ = A *ᵥ colVec E t.castSucc + colVec W t := by
        ext i; have h1 := congrFun (congrFun hdyn i) t; have h0 := congrFun (congrFun hdyn0 i) t
        simp only [nextBlock_apply, Matrix.add_apply, Matrix.mul_apply, prevBlock_apply] at h1 h0
        simp only [colVec_apply, E, Matrix.sub_apply, Pi.add_apply, mulVec, dotProduct, mul_sub,
          Finset.sum_sub_distrib, h1, h0]; ring
      have hadd : l2VecNorm (A *ᵥ colVec E t.castSucc + colVec W t) ≤
          ‖A‖ * l2VecNorm (colVec E t.castSucc) + l2VecNorm (colVec W t) := by
        have h := norm_add_le (WithLp.toLp 2 (A *ᵥ colVec E t.castSucc))
          (WithLp.toLp 2 (colVec W t))
        rw [← l2VecNorm_def, ← l2VecNorm_def, ← l2VecNorm_def] at h
        exact h.trans (add_le_add (l2VecNorm_mulVec_le A _) le_rfl)
      have htri : l2VecNorm (colVec E ⟨k + 1, hk⟩) ≤
          ‖A‖ * l2VecNorm (colVec E t.castSucc) + l2VecNorm (colVec W t) :=
        (show (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ from rfl) ▸ hstep ▸ hadd
      have ihk : l2VecNorm (colVec E t.castSucc) ≤ (1 + ‖A‖) ^ k * ‖W‖ :=
        ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
      nlinarith [norm_nonneg A, norm_nonneg W, htri, ihk, l2VecNorm_colVec_le_l2OpNorm W t,
        one_le_pow₀ (by linarith [norm_nonneg A] : (1 : ℝ) ≤ 1 + ‖A‖) (n := k),
        show (1 + ‖A‖) ^ (k + 1) = ‖A‖ * (1 + ‖A‖) ^ k + (1 + ‖A‖) ^ k by ring]
  refine (l2OpNorm_le_frobeniusNorm E).trans ?_
  rw [frobeniusNorm_def, trajPerturbConst_def, Real.sqrt_le_iff, Finset.sum_comm]
  refine ⟨by positivity, (Finset.sum_le_sum fun s _ ↦ by
    have hbd := (hcol s.1 s.isLt).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith [norm_nonneg A]) (Nat.le_of_lt_succ s.isLt)) (norm_nonneg W))
    simpa only [l2VecNorm_sq, colVec_apply] using
      pow_le_pow_left₀ (l2VecNorm_nonneg _) hbd 2).trans_eq
    (by simp [Nat.cast_add, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T + 1)]; ring)⟩

/-- Left-block trajectory perturbation bound `‖prevBlock x - prevBlock x₀‖ ≤ C * ‖W‖`. -/
theorem l2OpNorm_prevBlock_sub_traj_le {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {W : Matrix (Fin n) (Fin T) ℝ} {x0 x : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx0_init : ∀ i : Fin n, x0 i 0 = 0) (hx_init : ∀ i : Fin n, x i 0 = 0)
    (hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U)
    (hdyn : nextBlock x = A * prevBlock x + B * U + W) :
    ‖prevBlock x - prevBlock x0‖ ≤ trajPerturbConst A T * ‖W‖ :=
  (show prevBlock x - prevBlock x0 = prevBlock (x - x0) by ext i t; simp) ▸
    (l2OpNorm_prevBlock_le _).trans (l2OpNorm_sub_traj_le hx0_init hx_init hdyn0 hdyn)

/-- Right-block trajectory perturbation bound `‖nextBlock x - nextBlock x₀‖ ≤ C * ‖W‖`. -/
theorem l2OpNorm_nextBlock_sub_traj_le {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {W : Matrix (Fin n) (Fin T) ℝ} {x0 x : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx0_init : ∀ i : Fin n, x0 i 0 = 0) (hx_init : ∀ i : Fin n, x i 0 = 0)
    (hdyn0 : nextBlock x0 = A * prevBlock x0 + B * U)
    (hdyn : nextBlock x = A * prevBlock x + B * U + W) :
    ‖nextBlock x - nextBlock x0‖ ≤ trajPerturbConst A T * ‖W‖ :=
  (show nextBlock x - nextBlock x0 = nextBlock (x - x0) by ext i t; simp) ▸
    (l2OpNorm_nextBlock_le _).trans (l2OpNorm_sub_traj_le hx0_init hx_init hdyn0 hdyn)

private lemma mul_pinv_eq_one_of_leastSingularValue_pos {r c : Type*} [Fintype r]
    [DecidableEq r] [Fintype c] [Nonempty r] {M : Matrix r c ℝ}
    (hM : 0 < Matrix.leastSingularValue M) : M * M.pinv = 1 := by
  have hdet : IsUnit (M * Mᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.leastSingularValue_pos_iff_posDef_mul_transpose M).mp hM).isUnit
  calc M * M.pinv = (M * M.pinv) * ((M * Mᵀ) * (M * Mᵀ)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = ((M * M.pinv * M) * Mᵀ) * (M * Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_pinv_mul_self, Matrix.mul_nonsing_inv _ hdet]

private lemma pinv_perturbation_of_norm_sub_le {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] [Nonempty r] {M0 M : Matrix r c ℝ}
    (hσ : 0 < Matrix.leastSingularValue M0)
    (hsub : ‖M - M0‖ ≤ Matrix.leastSingularValue M0 / 2) :
    M * M.pinv = 1 ∧ ‖M.pinv‖ ≤ 2 / Matrix.leastSingularValue M0 ∧
      ‖M.pinv - M0.pinv‖ ≤ 4 / (Matrix.leastSingularValue M0) ^ 2 * ‖M - M0‖ := by
  have hσM : Matrix.leastSingularValue M0 / 2 ≤ Matrix.leastSingularValue M := by
    have hw := Matrix.abs_leastSingularValue_sub_le_l2OpNorm M0 (M - M0)
    rw [show M0 + (M - M0) = M by abel] at hw; linarith [(abs_sub_le_iff.mp hw).2]
  have hσM_pos : 0 < Matrix.leastSingularValue M := by linarith
  have hinv_le : (Matrix.leastSingularValue M)⁻¹ ≤ 2 / Matrix.leastSingularValue M0 := by
    rw [inv_le_iff_one_le_mul₀ hσM_pos]
    exact (show 1 = (2 / M0.leastSingularValue) * (M0.leastSingularValue / 2) by
      field_simp [hσ.ne']).trans_le (mul_le_mul_of_nonneg_left hσM (by positivity))
  exact ⟨mul_pinv_eq_one_of_leastSingularValue_pos hσM_pos,
    (Matrix.l2OpNorm_pinv_le_inv_leastSingularValue hσM_pos).trans hinv_le,
    (Matrix.l2OpNorm_pinv_sub_pinv_le_of_pos hσ hσM_pos).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (norm_nonneg _)).trans_eq (by ring))⟩

private lemma exists_stein_persist_of_isControllable {n m : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : A.IsControllable B) :
    ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ), 0 < η ∧ P.PosDef ∧
      ∀ D : Matrix (Fin n) (Fin n) ℝ, ‖D - (A + B * K)‖ ≤ η → (P - Dᵀ * P * D).PosDef := by
  obtain ⟨Kraw, hstab⟩ := Matrix.isStabilizable_iff.mp hctrl.isStabilizable
  let K := -Kraw; let D0 := A + B * K
  have hD0 : D0.IsSchurStable := by rwa [show D0 = A - B * Kraw by simp [D0, K, sub_eq_add_neg]]
  obtain ⟨P, Q0, hP, hQ0, hPQ⟩ := Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp hD0
  have hQ0' : (P - D0ᵀ * P * D0).PosDef := by rwa [← Matrix.steinLinearMap_apply, hPQ]
  let L := ‖P‖ + 2 * ‖D0‖ * ‖P‖ + 1; have hL : 0 < L := by positivity
  have hmin := hQ0'.minEigenvalue_pos
  refine ⟨K, P, min 1 (hQ0'.isHermitian.minEigenvalue / (2 * L)), by positivity,
    hP, fun D hD ↦ ?_⟩
  let Δ := D - D0
  have hQD : (P - Dᵀ * P * D).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.isHermitian.isSymm.eq, Matrix.mul_assoc])
  have hdiff :
      (P - D0ᵀ * P * D0) - (P - Dᵀ * P * D) = Δᵀ * P * Δ + D0ᵀ * P * Δ + Δᵀ * P * D0 := by
    have hD_eq : D = D0 + Δ := by simp [Δ]
    generalize hM : D0 = M; rw [hD_eq, hM, Matrix.transpose_add, Matrix.add_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
  have hm3 (X Y Z : Matrix (Fin n) (Fin n) ℝ) : ‖Xᵀ * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := by
    have hT : ‖Xᵀ‖ = ‖X‖ := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose X
    rw [← hT]; exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
  have hsq : ‖Δ‖ ^ 2 ≤ ‖Δ‖ := by nlinarith [norm_nonneg Δ, hD.trans (min_le_left _ _)]
  have hdiff_le : ‖(P - D0ᵀ * P * D0) - (P - Dᵀ * P * D)‖ ≤
      (1 / 2 : ℝ) * hQ0'.isHermitian.minEigenvalue := by
    have h1 := (norm_add_le (Δᵀ * P * Δ + D0ᵀ * P * Δ) (Δᵀ * P * D0)).trans
      (add_le_add (norm_add_le (Δᵀ * P * Δ) (D0ᵀ * P * Δ)) le_rfl)
    have h2 : ‖Δᵀ * P * Δ‖ + ‖D0ᵀ * P * Δ‖ + ‖Δᵀ * P * D0‖ ≤ L * ‖Δ‖ := by
      have h3 := add_le_add (add_le_add (hm3 Δ P Δ) (hm3 D0 P Δ)) (hm3 Δ P D0)
      nlinarith [h3, norm_nonneg P, norm_nonneg Δ, hsq, show L = _ from rfl]
    exact (hdiff ▸ h1).trans (h2.trans ((mul_le_mul_of_nonneg_left (hD.trans (min_le_right _ _))
      hL.le).trans_eq (by field_simp)))
  exact hQ0'.posDef_of_l2_opNorm_sub_le hQD (by norm_num) hdiff_le

private lemma rank_eq_finrank_range_mulVecLin_transpose {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix r c ℝ) : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Mᵀ)) = M.rank := by
  rw [← Matrix.rank_transpose M]; rfl

private lemma exists_left_null_of_rank_lt {r c : Type*} [Fintype r] [Fintype c]
    {M : Matrix r c ℝ} (hrank : M.rank < Fintype.card r) : ∃ a : r → ℝ, a ≠ 0 ∧ a ᵥ* M = 0 := by
  have hnot_bot : LinearMap.ker (Matrix.mulVecLin Mᵀ) ≠ ⊥ := fun hbot ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
    rw [rank_eq_finrank_range_mulVecLin_transpose M, hbot, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card] at hrn; omega
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_bot
  exact ⟨a, ha_ne, by
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at ha_mem⟩

private lemma not_forall_add_vecMulVec_isSchurStable {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0) :
    ∃ v : Fin n → ℝ, ¬ (M + Matrix.vecMulVec v w).IsSchurStable := by
  have hpos : 0 < w ⬝ᵥ w := by
    rw [← l2VecNorm_sq_eq_dotProduct]; exact pow_pos (lt_of_le_of_ne (l2VecNorm_nonneg w)
      (Ne.symm (mt (l2VecNorm_eq_zero_iff w).mp hw))) 2
  let t := ((n : ℝ) + |M.trace| + 1) / (w ⬝ᵥ w)
  refine ⟨t • w, fun hschur ↦ ?_⟩
  have hlt := isSchurStable_abs_trace_lt_card hschur
  have hsmul : Matrix.vecMulVec (t • w) w = t • Matrix.vecMulVec w w := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [Matrix.trace_add, hsmul, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
    show t * (w ⬝ᵥ w) = (n : ℝ) + |M.trace| + 1 by dsimp only [t]; field_simp [hpos.ne']] at hlt
  linarith [neg_abs_le M.trace, le_abs_self (M.trace + ((n : ℝ) + |M.trace| + 1))]

private lemma pos_of_prevBlock_rank_eq {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (prevBlock (stateTrajMat A B U 0)).rank = n) : 0 < T := by
  have h1 := Nat.pos_of_ne_zero (NeZero.ne n)
  have h2 : (prevBlock (stateTrajMat A B U 0)).rank ≤ T := by
    simpa only [Fintype.card_fin] using (prevBlock (stateTrajMat A B U 0)).rank_le_card_width
  omega

/-- If a zero-start trajectory `x` solving `nextBlock x = A * prevBlock x + B * U` has
`(prevBlock x).rank = n`, then `(A, B)` is controllable. -/
lemma isControllable_of_prevBlock_rank_eq {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {x : Matrix (Fin n) (Fin (T + 1)) ℝ}
    (hx0 : ∀ i : Fin n, x i 0 = 0) (hdyn : nextBlock x = A * prevBlock x + B * U)
    (hrank : (prevBlock x).rank = n) : A.IsControllable B := by
  have hreach : ∀ k : ℕ, ∀ hk : k < T + 1, colVec x ⟨k, hk⟩ ∈ Matrix.reachableSubmodule A B := by
    intro k; induction k with
    | zero => intro hk; rw [show colVec x ⟨0, hk⟩ = 0 by ext i; rw [colVec_apply]; exact hx0 i]
              exact Submodule.zero_mem _
    | succ k ih =>
      intro hk; let t : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hcol : colVec x t.succ = A *ᵥ colVec x t.castSucc + B *ᵥ colVec U t := by
        ext i; simpa only [colVec_apply, nextBlock_apply, prevBlock_apply, Matrix.add_apply,
          Matrix.mul_apply, Pi.add_apply, mulVec, dotProduct] using congrFun (congrFun hdyn i) t
      rw [show (⟨k + 1, hk⟩ : Fin (T + 1)) = t.succ from rfl, hcol]
      exact Submodule.add_mem _ (Matrix.map_mulVecLin_reachableSubmodule_le A B
        ⟨_, ih (Nat.lt_trans t.isLt (Nat.lt_succ_self T)), rfl⟩)
        (Matrix.mulVec_mem_reachableSubmodule A B (colVec U t))
  have hls : 0 < Matrix.leastSingularValue (prevBlock x) := by
    rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]; exact hrank
  rw [Matrix.isControllable_iff, eq_top_iff]; intro v _
  let y := (prevBlock x).pinv *ᵥ v
  rw [show v = ∑ t : Fin T, y t • colVec (prevBlock x) t by
    have h1 : v = (prevBlock x * (prevBlock x).pinv) *ᵥ v := by
      rw [mul_pinv_eq_one_of_leastSingularValue_pos hls, Matrix.one_mulVec]
    rw [h1, ← Matrix.mulVec_mulVec]; ext i
    simp [Matrix.mulVec, dotProduct, y, colVec_apply, mul_comm]]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
  rw [show colVec (prevBlock x) t = colVec x t.castSucc by
    ext i; simp [colVec_apply, prevBlock_apply]]
  exact hreach t.1 (Nat.lt_trans t.isLt (Nat.lt_succ_self T))

end Helpers

/-! ### 2. Theorem 1(1): Exact-State Information Criterion and Local Persistence -/
section ExactState

/-- Strong exact-state impossibility: if `rank X⁰ < n`, then no single gain `K` stabilizes all
error-free compatible models `(A', B) ∈ Σ_{0,0}(x⁰, U)`. -/
theorem exact_not_stabilizable_of_rank_lt {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (hrank : (prevBlock (stateTrajMat A B U 0)).rank < n) (K : Matrix (Fin m) (Fin n) ℝ) :
    ∃ p ∈ compatibilitySet 0 0 (stateTrajMat A B U 0) U, ¬ (p.1 + p.2 * K).IsSchurStable := by
  let x0 := stateTrajMat A B U 0; let X0 := prevBlock x0
  obtain ⟨a, ha_ne, ha_null⟩ :=
    exists_left_null_of_rank_lt (M := X0) (by simpa only [Fintype.card_fin] using hrank)
  obtain ⟨v, _⟩ := not_forall_add_vecMulVec_isSchurStable (A + B * K) ha_ne
  refine ⟨(A + Matrix.vecMulVec v a, B), ?_,
    by rwa [show (A + Matrix.vecMulVec v a) + B * K = (A + B * K) + Matrix.vecMulVec v a by abel]⟩
  rw [compatibilitySet_zero_eq_algCompatibilitySet 0 (stateTrajMat_zero A B U 0),
    mem_algCompatibilitySet_iff]
  have hdyn : nextBlock x0 = A * X0 + B * U := by
    simpa only [x0, X0, add_zero] using nextBlock_stateTrajMat A B U 0
  have hnull : Matrix.vecMulVec v a * X0 = 0 := by
    rw [Matrix.vecMulVec_mul, ha_null]; ext i j; simp [Matrix.vecMulVec_apply]
  change ‖nextBlock x0 - (A + Matrix.vecMulVec v a) * X0 - B * U‖ ≤ 0
  rw [hdyn, Matrix.add_mul, hnull, add_zero]; simp

/-- Exact-state necessity (Theorem 1(1)): if `rank X⁰ < n`, then the exact-state record `x⁰` is
not certifiable at any process-error bound `δ_w ≥ 0`. -/
theorem exact_not_certifiable_of_rank_lt {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (hrank : (prevBlock (stateTrajMat A B U 0)).rank < n) {δw : ℝ} (hδw : 0 ≤ δw) :
    ¬ IsCertifiable (compatibilitySet δw 0 (stateTrajMat A B U 0) U) := by
  intro hcert; obtain ⟨K, _, hKP⟩ := (isCertifiable_iff.mp hcert).2
  obtain ⟨p, hp, hnot⟩ := exact_not_stabilizable_of_rank_lt A B U hrank K
  exact hnot (hKP.isSchurStable (compatibilitySet_mono hδw le_rfl _ U hp))

/-- Exact-state sufficiency and local persistence (Theorem 1(1)): if `rank X⁰ = n`, then every
physical exact-state record generated with sufficiently small `‖W‖ ≤ δ_w ≤ δ₀` is certifiable. -/
theorem exact_local_robustness_of_rank_eq {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (prevBlock (stateTrajMat A B U 0)).rank = n) :
    ∃ δ₀ > 0, ∀ δw ∈ Set.Icc (0 : ℝ) δ₀,
      ∀ (W : Matrix (Fin n) (Fin T) ℝ) (x : Matrix (Fin n) (Fin (T + 1)) ℝ),
        (∀ i : Fin n, x i 0 = 0) → nextBlock x = A * prevBlock x + B * U + W →
        ‖W‖ ≤ δw → IsCertifiable (compatibilitySet δw 0 x U) := by
  let x0 := stateTrajMat A B U 0; let X0 := prevBlock x0; let Y0 := nextBlock x0
  have hx0_init := stateTrajMat_zero A B U 0
  have hdyn0 : Y0 = A * X0 + B * U := by
    simpa only [x0, X0, Y0, add_zero] using nextBlock_stateTrajMat A B U 0
  have hσ : 0 < Matrix.leastSingularValue X0 := by
    rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]; exact hrank
  let A0 := Y0 * X0.pinv; let B0 := Y0 * (1 - X0.pinv * X0)
  have hctrl0 : A0.IsControllable B0 := isControllable_of_prevBlock_rank_eq
    (A := A0) (B := B0) (U := (1 : Matrix (Fin T) (Fin T) ℝ)) hx0_init
    (by simp only [A0, B0, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_assoc]; abel) hrank
  obtain ⟨Ktilde, P, η, hη, hP, hpersist⟩ := exists_stein_persist_of_isControllable hctrl0
  let Θ0 := X0.pinv + (1 - X0.pinv * X0) * Ktilde; let D0 := Y0 * Θ0
  have hD0 : D0 = A0 + B0 * Ktilde := by
    simp only [D0, Θ0, A0, B0, Matrix.mul_add, Matrix.mul_assoc]
  let σ := Matrix.leastSingularValue X0; let C := trajPerturbConst A T
  have hC : 0 < C := trajPerturbConst_pos A T
  let M1 := ((4 / σ ^ 2) * (1 + ‖X0‖ * ‖Ktilde‖) + (2 / σ) * ‖Ktilde‖) * C
  have hM1_nn : 0 ≤ M1 := by dsimp only [M1]; positivity
  let L1 := C * (‖Θ0‖ + 1) + ‖Y0‖ * M1 + (‖Θ0‖ + 1); have hL1 : 0 < L1 := by positivity
  refine ⟨min (σ / (2 * C)) (min (1 / (M1 + 1)) (η / L1)), by positivity,
    fun δw ⟨hδw0, hδw_le⟩ W x hx0 hdyn hW ↦ ?_⟩
  let X := prevBlock x; let Y := nextBlock x
  have hX_norm : ‖X - X0‖ ≤ C * δw := (l2OpNorm_prevBlock_sub_traj_le hx0_init hx0 hdyn0 hdyn).trans
    (mul_le_mul_of_nonneg_left hW hC.le)
  have hY_norm : ‖Y - Y0‖ ≤ C * δw := (l2OpNorm_nextBlock_sub_traj_le hx0_init hx0 hdyn0 hdyn).trans
    (mul_le_mul_of_nonneg_left hW hC.le)
  have hCδ : ‖X - X0‖ ≤ σ / 2 := hX_norm.trans ((mul_le_mul_of_nonneg_left
    (hδw_le.trans (min_le_left _ _)) hC.le).trans_eq (by field_simp [hC.ne']))
  obtain ⟨hXpinv_eq, hpinv_norm, hpinv_sub0⟩ := pinv_perturbation_of_norm_sub_le hσ hCδ
  have hpinv_sub : ‖X.pinv - X0.pinv‖ ≤ (4 / σ ^ 2) * C * δw :=
    hpinv_sub0.trans ((mul_le_mul_of_nonneg_left hX_norm (by positivity)).trans_eq (by ring))
  let Θ := X.pinv + (1 - X.pinv * X) * Ktilde
  have hXΘ : X * Θ = 1 := by simp only [Θ, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, hXpinv_eq, Matrix.one_mul, sub_self, Matrix.zero_mul, add_zero]
  have hΘ_sub : ‖Θ - Θ0‖ ≤ M1 * δw := by
    have hd : Θ - Θ0 = (X.pinv - X0.pinv) -
        (X.pinv * (X - X0) + (X.pinv - X0.pinv) * X0) * Ktilde := by
      simp only [Θ, Θ0, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub]; abel
    have hm1 := (norm_add_le (X.pinv * (X - X0)) ((X.pinv - X0.pinv) * X0)).trans
      (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
    have hm2 := hm1.trans (add_le_add (mul_le_mul hpinv_norm hX_norm (norm_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_right hpinv_sub (norm_nonneg _)))
    exact hd ▸ ((norm_sub_le _ _).trans (add_le_add hpinv_sub ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _))))).trans_eq (by dsimp only [M1]; ring)
  have hΘ_norm : ‖Θ‖ ≤ ‖Θ0‖ + 1 := (show ‖Θ‖ = ‖Θ0 + (Θ - Θ0)‖ by congr 1; abel) ▸
    (norm_add_le _ _).trans (add_le_add le_rfl (hΘ_sub.trans ((mul_le_mul_of_nonneg_left
      (hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hM1_nn).trans
      (by rw [mul_one_div, div_le_one (by positivity)]; linarith))))
  refine isCertifiable_iff.mpr ⟨⟨(A, B), mem_compatibilitySet_iff.mpr ⟨x, W, 0, hx0, hdyn,
    by simp, hW, by simp⟩⟩, U * Θ, P, isCertificate_iff.mpr ⟨hP, fun p hp ↦ ?_⟩⟩
  rw [compatibilitySet_zero_eq_algCompatibilitySet δw hx0 U, mem_algCompatibilitySet_iff] at hp
  let W' := Y - p.1 * X - p.2 * U
  have heq : p.1 + p.2 * (U * Θ) - D0 = (Y - Y0) * Θ + Y0 * (Θ - Θ0) - W' * Θ := by
    rw [show p.1 + p.2 * (U * Θ) = (p.1 * X + p.2 * U) * Θ by
        simp only [Matrix.add_mul, Matrix.mul_assoc, hXΘ, Matrix.mul_one],
      show p.1 * X + p.2 * U = Y - W' by simp only [W']; abel]
    simp only [D0, Matrix.sub_mul, Matrix.mul_sub]; abel
  have h1 : ‖p.1 + p.2 * (U * Θ) - D0‖ ≤ ‖Y - Y0‖ * ‖Θ‖ + ‖Y0‖ * ‖Θ - Θ0‖ + ‖W'‖ * ‖Θ‖ :=
    heq ▸ ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add
      (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
      (Matrix.l2_opNorm_mul _ _))
  have h2 : ‖Y - Y0‖ * ‖Θ‖ + ‖Y0‖ * ‖Θ - Θ0‖ + ‖W'‖ * ‖Θ‖ ≤ L1 * δw :=
    (add_le_add (add_le_add (mul_le_mul hY_norm hΘ_norm (norm_nonneg _) (mul_nonneg hC.le hδw0))
      (mul_le_mul_of_nonneg_left hΘ_sub (norm_nonneg _)))
      (mul_le_mul hp hΘ_norm (norm_nonneg _) hδw0)).trans_eq (by dsimp only [L1]; ring)
  exact hpersist _ (hD0 ▸ (h1.trans h2).trans ((mul_le_mul_of_nonneg_left
    (hδw_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hL1.le).trans_eq
    (by field_simp [hL1.ne'])))

/-- Theorem 1(1): an error-free record `(x⁰, U)` is exact-state certifiable for some `δ_w > 0`
if and only if `rank X⁰ = n`. -/
theorem exact_record_certifiable_iff_rank_eq {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    (∃ δw > 0, IsCertifiable (compatibilitySet δw 0 (stateTrajMat A B U 0) U)) ↔
      (prevBlock (stateTrajMat A B U 0)).rank = n := by
  constructor
  · rintro ⟨δw, hδw, hcert⟩; by_contra hne
    have hle : (prevBlock (stateTrajMat A B U 0)).rank ≤ n := by
      simpa only [Fintype.card_fin] using (prevBlock (stateTrajMat A B U 0)).rank_le_card_height
    exact exact_not_certifiable_of_rank_lt A B U (lt_of_le_of_ne hle hne) hδw.le hcert
  · intro hrank; obtain ⟨δ0, hδ0, hrob⟩ := exact_local_robustness_of_rank_eq hrank
    exact ⟨δ0, hδ0, hrob δ0 ⟨hδ0.le, le_rfl⟩ 0 (stateTrajMat A B U 0) (stateTrajMat_zero A B U 0)
      (by simpa only [add_zero] using nextBlock_stateTrajMat A B U 0) (by simp [hδ0.le])⟩

/-- Corollary of Theorem 1(1): if `rank X⁰ = n` and `‖u_t‖_∞ ≤ 1`, then the exact-state
tolerance of the predetermined sequence `U` is strictly positive. -/
theorem tolerance_zero_pos_of_prevBlock_rank_eq {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (prevBlock (stateTrajMat A B U 0)).rank = n) (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) :
    0 < tolerance 0 T (predeterminedPolicy U) A B := by
  have hsqrt_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (pos_of_prevBlock_rank_eq hrank))
  obtain ⟨δ0, hδ0, hrob⟩ := exact_local_robustness_of_rank_eq hrank
  refine lt_of_lt_of_le (div_pos hδ0 hsqrt_pos) (le_tolerance_of_forall_lt le_rfl
    (isCausalPolicy_predeterminedPolicy hU) fun eps heps0 heps ↦ isCertifiedLevel_iff.mpr
      ⟨heps0, fun W V x xTilde U' hrun hW hV ↦ ?_⟩)
  rw [isPhysicalRun_iff] at hrun
  have hU' : U' = U := hrun.2.2.1.trans (predeterminedPolicy_apply U xTilde)
  have hV0 : V = 0 := norm_le_zero_iff.mp (by simpa only [zero_mul] using hV)
  rw [hU', hrun.2.1, hV0, add_zero, zero_mul, zero_mul]
  exact hrob (eps * Real.sqrt T) ⟨mul_nonneg heps0 hsqrt_pos.le,
    (mul_le_mul_of_nonneg_right heps.le hsqrt_pos.le).trans_eq (div_mul_cancel₀ δ0 hsqrt_pos.ne')⟩
    W x hrun.1 (by simpa only [hU'] using hrun.2.2.2) hW

end ExactState

/-! ### 3. Theorem 1(2): Measured-State Information Criterion `\eqref{eq:information-rank}` -/
section MeasuredState

private lemma rank_fromRows_le {r₁ r₂ c : Type*} [Finite r₁] [Finite r₂] [Fintype c]
    (M₁ : Matrix r₁ c ℝ) (M₂ : Matrix r₂ c ℝ) :
    (Matrix.fromRows M₁ M₂).rank ≤ M₁.rank + M₂.rank := by
  have := Fintype.ofFinite r₁; have := Fintype.ofFinite r₂
  have hsub : LinearMap.range (Matrix.mulVecLin (Matrix.fromRows M₁ M₂)ᵀ) ≤
      LinearMap.range (Matrix.mulVecLin M₁ᵀ) ⊔ LinearMap.range (Matrix.mulVecLin M₂ᵀ) := by
    rintro y ⟨x, rfl⟩
    rw [show Matrix.mulVecLin (Matrix.fromRows M₁ M₂)ᵀ x =
        Matrix.mulVecLin M₁ᵀ (fun i ↦ x (Sum.inl i)) +
        Matrix.mulVecLin M₂ᵀ (fun j ↦ x (Sum.inr j)) by
      ext t; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨_, rfl⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (Matrix.mulVecLin M₁ᵀ)) (LinearMap.range (Matrix.mulVecLin M₂ᵀ))
  have hmono := Submodule.finrank_mono hsub
  rw [rank_eq_finrank_range_mulVecLin_transpose] at hmono
  rw [rank_eq_finrank_range_mulVecLin_transpose,
    rank_eq_finrank_range_mulVecLin_transpose] at hsup
  omega

private lemma prevBlock_rank_eq_of_fromRows_rank_eq {n m T : ℕ}
    {X0 : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (Matrix.fromRows X0 U).rank = n + U.rank) : X0.rank = n := by
  have h1 := rank_fromRows_le X0 U
  have h2 : X0.rank ≤ n := by simpa only [Fintype.card_fin] using X0.rank_le_card_height
  omega

/-- Linear-algebra helper for Theorem 1(2): if `rank [X⁰; U] < n + rank U`, then there is a
left-null relation `a ᵥ* X⁰ + c ᵥ* U = 0` with `a ≠ 0`. -/
lemma exists_left_null_of_fromRows_rank_lt {n m T : ℕ}
    (X0 : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (hrank : (Matrix.fromRows X0 U).rank < n + U.rank) :
    ∃ (a : Fin n → ℝ) (c : Fin m → ℝ), a ≠ 0 ∧ a ᵥ* X0 + c ᵥ* U = 0 := by
  by_contra hnone; push Not at hnone
  let φ : (Fin n → ℝ) × LinearMap.range (Matrix.mulVecLin Uᵀ) →ₗ[ℝ] (Fin T → ℝ) :=
    { toFun := fun p ↦ p.1 ᵥ* X0 + p.2.1, map_add' := fun p q ↦ by simp [Matrix.add_vecMul]; abel
      map_smul' := fun s p ↦ by simp [Matrix.smul_vecMul, smul_add] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, ⟨w, c, hc⟩⟩ hp
    have hwc : c ᵥ* U = w := by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hc
    have hp' : a ᵥ* X0 + c ᵥ* U = 0 := by simpa [φ, hwc] using hp
    have ha0 : a = 0 := by by_contra ha_ne; exact hnone a c ha_ne hp'
    have hw0 : w = 0 := by rw [← hwc]; rwa [ha0, Matrix.zero_vecMul, zero_add] at hp'
    ext i; · exact congrFun ha0 i
    · exact congrFun hw0 i
  have hrange : LinearMap.range φ ≤
      LinearMap.range (Matrix.mulVecLin (Matrix.fromRows X0 U)ᵀ) := by
    rintro y ⟨⟨a, ⟨w, c, rfl⟩⟩, rfl⟩; refine ⟨Sum.elim a c, ?_⟩
    ext t; simp [φ, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  have hfin : n + U.rank ≤ Module.finrank ℝ (LinearMap.range φ) := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [rank_eq_finrank_range_mulVecLin_transpose]
  have hle := (Submodule.finrank_mono hrange).trans_eq
    (rank_eq_finrank_range_mulVecLin_transpose (Matrix.fromRows X0 U))
  omega

/-- Strong impossibility in Theorem 1(2): if `rank [X⁰; U] ≠ n + rank U`, then for every
`δ_v > 0` (even at `δ_w = 0`), no static gain `K` stabilizes all compatible models. -/
theorem measured_not_stabilizable_of_rank_lt {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (hrank : (Matrix.fromRows (prevBlock (stateTrajMat A B U 0)) U).rank ≠ n + U.rank)
    {δv : ℝ} (hδv : 0 < δv) (K : Matrix (Fin m) (Fin n) ℝ) :
    ∃ p ∈ compatibilitySet 0 δv (stateTrajMat A B U 0) U, ¬ (p.1 + p.2 * K).IsSchurStable := by
  let x0 := stateTrajMat A B U 0; let X0 := prevBlock x0
  have hle : (Matrix.fromRows X0 U).rank ≤ n + U.rank := by
    have h1 := rank_fromRows_le X0 U
    have h2 : X0.rank ≤ n := by simpa only [Fintype.card_fin] using X0.rank_le_card_height
    omega
  obtain ⟨a, c, ha_ne, hnull⟩ :=
    exists_left_null_of_fromRows_rank_lt X0 U (lt_of_le_of_ne hle hrank)
  let s2 : ℝ := 1 + min (1 / 2 : ℝ) (δv / (‖x0‖ + 1))
  have hs_ne : (1 : ℝ) ≠ s2 := by
    dsimp only [s2]; linarith [show (0 : ℝ) < min (1 / 2 : ℝ) (δv / (‖x0‖ + 1)) by positivity]
  have hmem : ∀ s : ℝ, |1 - s| * ‖x0‖ ≤ δv → ∀ v : Fin n → ℝ,
      (A + Matrix.vecMulVec v a, s • (B + Matrix.vecMulVec v c)) ∈
        compatibilitySet 0 δv x0 U := fun s hs v ↦ by
    refine mem_compatibilitySet_iff.mpr
      ⟨s • x0, 0, (1 - s) • x0, fun i ↦ by simp [x0, stateTrajMat_zero], ?_,
        by ext i t; simp; ring, by simp, by simpa only [norm_smul, Real.norm_eq_abs] using hs⟩
    have hdyn0 : nextBlock x0 = A * X0 + B * U := by
      simpa only [x0, X0, add_zero] using nextBlock_stateTrajMat A B U 0
    have hnull_mat : Matrix.vecMulVec v a * X0 + Matrix.vecMulVec v c * U = 0 := by
      rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul]; ext i j
      simpa [Matrix.vecMulVec_apply, mul_add] using congrArg (v i * ·) (congrFun hnull j)
    calc nextBlock (s • x0) = s • nextBlock x0 := by ext i t; simp [nextBlock_apply, x0]
      _ = s • (A * X0 + B * U) + s • (Matrix.vecMulVec v a * X0 + Matrix.vecMulVec v c * U) := by
          rw [hdyn0, hnull_mat, smul_zero, add_zero]
      _ = (A + Matrix.vecMulVec v a) * prevBlock (s • x0) +
            s • (B + Matrix.vecMulVec v c) * U + 0 := by
          rw [show prevBlock (s • x0) = s • X0 by ext i t; simp [prevBlock_apply, x0, X0]]
          simp only [Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_zero]; abel
  have hs2_bd : |1 - s2| * ‖x0‖ ≤ δv := by
    rw [show 1 - s2 = -min (1 / 2 : ℝ) (δv / (‖x0‖ + 1)) by dsimp only [s2]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (min_le_right _ _) (by linarith : ‖x0‖ ≤ ‖x0‖ + 1) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [(by positivity : 0 < ‖x0‖ + 1).ne'])
  have hcl_eq : ∀ s : ℝ, ∀ v : Fin n → ℝ,
      (A + Matrix.vecMulVec v a) + (s • (B + Matrix.vecMulVec v c)) * K =
        (A + s • (B * K)) + Matrix.vecMulVec v (a + s • (c ᵥ* K)) := fun s v ↦ by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  by_cases h1 : a + (1 : ℝ) • (c ᵥ* K) = 0
  · have h2 : a + s2 • (c ᵥ* K) ≠ 0 := fun h2eq ↦ by
      have hcK : c ᵥ* K = 0 := (smul_eq_zero.mp (by
        simpa [sub_smul] using congrArg₂ (· - ·) h1 h2eq)).resolve_left (sub_ne_zero.mpr hs_ne)
      rw [hcK, smul_zero, add_zero] at h1; exact ha_ne h1
    obtain ⟨v, _⟩ := not_forall_add_vecMulVec_isSchurStable (A + s2 • (B * K)) h2
    exact ⟨_, hmem s2 hs2_bd v, by rwa [hcl_eq s2 v]⟩
  · obtain ⟨v, _⟩ := not_forall_add_vecMulVec_isSchurStable (A + (1 : ℝ) • (B * K)) h1
    exact ⟨_, hmem 1 (by simp [hδv.le]) v, by rwa [hcl_eq 1 v]⟩

/-- Measured-state necessity in Theorem 1(2): if `rank [X⁰; U] ≠ n + rank U`, then `x⁰` is not
certifiable for any `δ_w ≥ 0` and `δ_v > 0`. -/
theorem measured_not_certifiable_of_rank_lt {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (hrank : (Matrix.fromRows (prevBlock (stateTrajMat A B U 0)) U).rank ≠ n + U.rank)
    {δw δv : ℝ} (hδw : 0 ≤ δw) (hδv : 0 < δv) :
    ¬ IsCertifiable (compatibilitySet δw δv (stateTrajMat A B U 0) U) := by
  intro hcert; obtain ⟨K, _, hKP⟩ := (isCertifiable_iff.mp hcert).2
  obtain ⟨p, hp, hnot⟩ := measured_not_stabilizable_of_rank_lt A B U hrank hδv K
  exact hnot (hKP.isSchurStable (compatibilitySet_mono hδw le_rfl _ U hp))

private lemma exists_orthonormal_range_factor {m T : ℕ} (U : Matrix (Fin m) (Fin T) ℝ) :
    ∃ (Q : Matrix (Fin m) (Fin U.rank) ℝ) (U_r : Matrix (Fin U.rank) (Fin T) ℝ), Q * U_r = U := by
  let S := LinearMap.range U.toEuclideanLin
  have hS_eq : S = Submodule.map (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap
      (LinearMap.range (Matrix.mulVecLin U)) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; exact ⟨U *ᵥ y.ofLp, ⟨y.ofLp, rfl⟩, WithLp.ofLp_injective 2 rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩; exact ⟨WithLp.toLp 2 y, WithLp.ofLp_injective 2 rfl⟩
  have hdim : Module.finrank ℝ S = U.rank := by rw [hS_eq, LinearEquiv.finrank_map_eq]; rfl
  let b := (stdOrthonormalBasis ℝ S).reindex (finCongr hdim)
  let Q : Matrix (Fin m) (Fin U.rank) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin m)) i
  let U_r := Qᵀ * U; refine ⟨Q, U_r, ?_⟩; ext i t
  have hu_mem : WithLp.toLp 2 (colVec U t) ∈ S := by
    refine ⟨WithLp.toLp 2 (Pi.single t 1), WithLp.ofLp_injective 2 ?_⟩
    ext r; simp only [Matrix.toLpLin_apply, mulVec, dotProduct, colVec_apply]
    rw [Finset.sum_eq_single t (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc])
      (fun h ↦ absurd (Finset.mem_univ t) h)]; simp
  let uS : S := ⟨WithLp.toLp 2 (colVec U t), hu_mem⟩
  have hcoord : ∀ j : Fin U.rank, ⟪b j, uS⟫_ℝ = U_r j t := fun j ↦ by
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp [U_r, Matrix.mul_apply, Q, uS, colVec_apply, dotProduct, mul_comm]
  have hpt := congrArg (fun v : S ↦ (v : EuclideanSpace ℝ (Fin m)).ofLp i) (b.sum_repr' uS)
  simp only [hcoord] at hpt
  calc (Q * U_r) i t = ∑ j : Fin U.rank, U_r j t * (b j : EuclideanSpace ℝ (Fin m)) i := by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [Q]; rw [Matrix.of_apply, mul_comm]
    _ = U i t := by simpa [uS, colVec_apply] using hpt

private lemma l2OpNorm_fromRows_zero_le {r₁ r₂ c : Type*} [Fintype r₁] [Fintype r₂] [Fintype c]
    [DecidableEq c] (M : Matrix r₁ c ℝ) : ‖Matrix.fromRows M (0 : Matrix r₂ c ℝ)‖ ≤ ‖M‖ := by
  refine l2OpNorm_le_of_mulVec (norm_nonneg M) fun x ↦ ?_
  have hsq : ‖(EuclideanSpace.equiv (r₁ ⊕ r₂) ℝ).symm
      (Matrix.fromRows M (0 : Matrix r₂ c ℝ) *ᵥ x.ofLp)‖ ^ 2 =
      ‖(EuclideanSpace.equiv r₁ ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]; simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg M) (norm_nonneg x))
    (hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2)

private lemma l2OpNorm_fromCols_bounds {r c₁ c₂ : Type*} [Fintype r] [Fintype c₁] [Fintype c₂]
    [DecidableEq c₁] [DecidableEq c₂] (M₁ : Matrix r c₁ ℝ) (M₂ : Matrix r c₂ ℝ) :
    ‖M₁‖ ≤ ‖Matrix.fromCols M₁ M₂‖ ∧ ‖M₂‖ ≤ ‖Matrix.fromCols M₁ M₂‖ := by
  have hy (x₁ : EuclideanSpace ℝ c₁) (x₂ : EuclideanSpace ℝ c₂) :
      ‖WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]; simp
  refine ⟨l2OpNorm_le_of_mulVec (norm_nonneg _) fun x ↦ ?_,
    l2OpNorm_le_of_mulVec (norm_nonneg _) fun x ↦ ?_⟩
  · let y := WithLp.toLp 2 (Sum.elim x.ofLp (0 : c₂ → ℝ))
    have hy' : ‖y‖ = ‖x‖ := by
      have h0 := hy x 0; simp at h0; nlinarith [norm_nonneg y, norm_nonneg x]
    simpa only [show M₁ *ᵥ x.ofLp = Matrix.fromCols M₁ M₂ *ᵥ y.ofLp by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y], hy'] using
      (Matrix.fromCols M₁ M₂).l2_opNorm_mulVec y
  · let y := WithLp.toLp 2 (Sum.elim (0 : c₁ → ℝ) x.ofLp)
    have hy' : ‖y‖ = ‖x‖ := by
      have h0 := hy 0 x; simp at h0; nlinarith [norm_nonneg y, norm_nonneg x]
    simpa only [show M₂ *ᵥ x.ofLp = Matrix.fromCols M₁ M₂ *ᵥ y.ofLp by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y], hy'] using
      (Matrix.fromCols M₁ M₂).l2_opNorm_mulVec y

/-- Measured-state sufficiency and local persistence (Theorem 1(2)): if
`rank [X⁰; U] = n + rank U`, then every physical measured record with sufficiently small
`‖W‖ ≤ δ_w ≤ δ₀`, `‖V‖ ≤ δ_v ≤ δ₀` is certifiable. -/
theorem measured_local_robustness_of_rank_eq {n m T : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (Matrix.fromRows (prevBlock (stateTrajMat A B U 0)) U).rank = n + U.rank) :
    ∃ δ₀ > 0, ∀ δw δv : ℝ, 0 ≤ δw → δw ≤ δ₀ → 0 ≤ δv → δv ≤ δ₀ →
      ∀ (W : Matrix (Fin n) (Fin T) ℝ) (V : Matrix (Fin n) (Fin (T + 1)) ℝ)
        (x xTilde : Matrix (Fin n) (Fin (T + 1)) ℝ),
        (∀ i : Fin n, x i 0 = 0) → nextBlock x = A * prevBlock x + B * U + W →
        xTilde = x + V → ‖W‖ ≤ δw → ‖V‖ ≤ δv →
        IsCertifiable (compatibilitySet δw δv xTilde U) := by
  let x0 := stateTrajMat A B U 0; let X0 := prevBlock x0; let Y0 := nextBlock x0
  have hx0_init := stateTrajMat_zero A B U 0
  have hdyn0 : Y0 = A * X0 + B * U := by
    simpa only [x0, X0, Y0, add_zero] using nextBlock_stateTrajMat A B U 0
  obtain ⟨Q, U_r, hQU⟩ := exists_orthonormal_range_factor U
  let Zr0 : Matrix (Fin n ⊕ Fin U.rank) (Fin T) ℝ := Matrix.fromRows X0 U_r
  have hZ_pos : 0 < Matrix.leastSingularValue Zr0 := by
    rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    have h1 : n + U.rank ≤ Zr0.rank := by
      rw [← hrank, show Matrix.fromRows X0 U = Matrix.fromBlocks 1 0 0 Q * Zr0 by
        rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
          add_zero, zero_add, hQU]]
      exact Matrix.rank_mul_le_right _ _
    have h2 : Zr0.rank ≤ n + U.rank := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using Zr0.rank_le_card_height
    omega
  have hctrl : A.IsControllable (B * Q) := isControllable_of_prevBlock_rank_eq (U := U_r) hx0_init
    (by rw [Matrix.mul_assoc, hQU]; exact hdyn0) (prevBlock_rank_eq_of_fromRows_rank_eq hrank)
  obtain ⟨K_r, P, η, hη, hP, hpersist⟩ := exists_stein_persist_of_isControllable hctrl
  let σ := Matrix.leastSingularValue Zr0; let C := trajPerturbConst A T
  have hC := trajPerturbConst_pos A T
  let L1 := (1 + ‖K_r‖) * ((1 + ‖A‖) * (C + 2) + 1) * (2 / σ); have hL1 : 0 < L1 := by positivity
  refine ⟨min (σ / (2 * (C + 2))) (η / L1), by positivity,
    fun δw δv hδw0 hδw_le hδv0 hδv_le W V x xTilde hx0 hdyn hmeas hW hV ↦ ?_⟩
  let δ := max δw δv; have hδ_le : δ ≤ min (σ / (2 * (C + 2))) (η / L1) := max_le hδw_le hδv_le
  have hx_norm : ‖x - x0‖ ≤ C * δw :=
    (l2OpNorm_sub_traj_le hx0_init hx0 hdyn0 hdyn).trans (mul_le_mul_of_nonneg_left hW hC.le)
  refine isCertifiable_iff.mpr ⟨⟨(A, B), mem_compatibilitySet_iff.mpr
    ⟨x, W, V, hx0, hdyn, hmeas, hW, hV⟩⟩, Q * K_r, P, isCertificate_iff.mpr ⟨hP, fun p hp ↦ ?_⟩⟩
  obtain ⟨x', W', V', _, hdyn', hmeas', hW', hV'⟩ := mem_compatibilitySet_iff.mp hp
  have hx'_norm : ‖x' - x0‖ ≤ (C + 2) * δ := by
    rw [show x' - x0 = (x - x0) + V - V' by
      rw [show x' = x + V - V' by rw [← hmeas, hmeas']; abel]; abel]
    have h1 := (norm_sub_le ((x - x0) + V) V').trans (add_le_add (norm_add_le (x - x0) V) le_rfl)
    have h2 := add_le_add (add_le_add (hx_norm.trans
      (mul_le_mul_of_nonneg_left (le_max_left δw δv) hC.le))
      (hV.trans (le_max_right δw δv))) (hV'.trans (le_max_right δw δv))
    exact (h1.trans h2).trans_eq (by ring)
  let X' := prevBlock x'; let Y' := nextBlock x'
  have hX'_norm : ‖X' - X0‖ ≤ (C + 2) * δ := (show X' - X0 = prevBlock (x' - x0) by
    ext i t; simp [X', X0]) ▸ (l2OpNorm_prevBlock_le _).trans hx'_norm
  have hY'_norm : ‖Y' - Y0‖ ≤ (C + 2) * δ := (show Y' - Y0 = nextBlock (x' - x0) by
    ext i t; simp [Y', Y0]) ▸ (l2OpNorm_nextBlock_le _).trans hx'_norm
  let Z'r : Matrix (Fin n ⊕ Fin U.rank) (Fin T) ℝ := Matrix.fromRows X' U_r
  have hZ'_diff : ‖Z'r - Zr0‖ ≤ σ / 2 :=
    (show Z'r - Zr0 = Matrix.fromRows (X' - X0) (0 : Matrix (Fin U.rank) (Fin T) ℝ) by
      ext i t; cases i <;> simp [Z'r, Zr0]) ▸ (l2OpNorm_fromRows_zero_le _).trans
      (hX'_norm.trans ((mul_le_mul_of_nonneg_left (hδ_le.trans (min_le_left _ _))
        (by positivity)).trans_eq (by field_simp [(by positivity : 0 < C + 2).ne'])))
  obtain ⟨hZ'pinv_eq, hZ'pinv_norm, _⟩ := pinv_perturbation_of_norm_sub_le hZ_pos hZ'_diff
  let ΔM := Matrix.fromCols (p.1 - A) (p.2 * Q - B * Q)
  have hΔM_mul : ΔM * Z'r = (Y' - Y0) - W' - A * (X' - X0) := by
    rw [Matrix.fromCols_mul_fromRows,
      show (p.2 * Q - B * Q) * U_r = (p.2 - B) * U by
        rw [← Matrix.sub_mul, Matrix.mul_assoc, hQU],
      show (p.1 - A) * X' + (p.2 - B) * U = (p.1 * X' + p.2 * U) - (A * X' + B * U) by
        simp only [Matrix.sub_mul]; abel,
      show p.1 * X' + p.2 * U = Y' - W' by dsimp only [X', Y']; rw [hdyn']; abel,
      show A * X' + B * U = A * (X' - X0) + Y0 by rw [hdyn0, Matrix.mul_sub]; abel]; abel
  have hres : ‖(Y' - Y0) - W' - A * (X' - X0)‖ ≤ ((1 + ‖A‖) * (C + 2) + 1) * δ :=
    ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (Matrix.l2_opNorm_mul _ _))).trans
      ((add_le_add (add_le_add hY'_norm (hW'.trans (le_max_left δw δv)))
        (mul_le_mul_of_nonneg_left hX'_norm (norm_nonneg _))).trans_eq (by ring))
  have hΔM_norm : ‖ΔM‖ ≤ ((1 + ‖A‖) * (C + 2) + 1) * (2 / σ) * δ := by
    rw [show ΔM = ((Y' - Y0) - W' - A * (X' - X0)) * Z'r.pinv by
      rw [← hΔM_mul, Matrix.mul_assoc, hZ'pinv_eq, Matrix.mul_one]]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hres hZ'pinv_norm (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hbd := l2OpNorm_fromCols_bounds (p.1 - A) (p.2 * Q - B * Q)
  refine hpersist (p.1 + p.2 * (Q * K_r)) ?_
  have h1 : ‖p.1 + p.2 * (Q * K_r) - (A + (B * Q) * K_r)‖ ≤
      ‖p.1 - A‖ + ‖p.2 * Q - B * Q‖ * ‖K_r‖ := by
    rw [show p.1 + p.2 * (Q * K_r) - (A + (B * Q) * K_r) =
      (p.1 - A) + (p.2 * Q - B * Q) * K_r by simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (Matrix.l2_opNorm_mul _ _))
  have h2 : ‖p.1 - A‖ + ‖p.2 * Q - B * Q‖ * ‖K_r‖ ≤ (1 + ‖K_r‖) * ‖ΔM‖ := by
    nlinarith [hbd.1, hbd.2, norm_nonneg K_r]
  exact (h1.trans h2).trans (((mul_le_mul_of_nonneg_left hΔM_norm (by positivity)).trans_eq
    (by dsimp only [L1]; ring)).trans ((mul_le_mul_of_nonneg_left (hδ_le.trans (min_le_right _ _))
    hL1.le).trans_eq (by field_simp [hL1.ne'])))

/-- Theorem 1(2): an error-free record `(x⁰, U)` is measured-state certifiable for some
`δ_w > 0` and `δ_v > 0` if and only if `rank [X⁰; U] = n + rank U`. -/
theorem measured_record_certifiable_iff_rank_eq {n m T : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin m) (Fin T) ℝ) :
    (∃ δw > 0, ∃ δv > 0, IsCertifiable (compatibilitySet δw δv (stateTrajMat A B U 0) U)) ↔
      (Matrix.fromRows (prevBlock (stateTrajMat A B U 0)) U).rank = n + U.rank := by
  constructor
  · rintro ⟨δw, hδw, δv, hδv, hcert⟩; by_contra hne
    exact measured_not_certifiable_of_rank_lt A B U hne hδw.le hδv hcert
  · intro hrank; obtain ⟨δ0, hδ0, hrob⟩ := measured_local_robustness_of_rank_eq hrank
    exact ⟨δ0, hδ0, δ0, hδ0, hrob δ0 δ0 hδ0.le le_rfl hδ0.le le_rfl 0 0
      (stateTrajMat A B U 0) (stateTrajMat A B U 0) (stateTrajMat_zero A B U 0)
      (by simpa only [add_zero] using nextBlock_stateTrajMat A B U 0)
      (add_zero _).symm (by simp [hδ0.le]) (by simp [hδ0.le])⟩

/-- Corollary of Theorem 1(2): for any `κ ≥ 0`, if `rank [X⁰; U] = n + rank U` and `‖u_t‖_∞ ≤ 1`,
then `0 < tolerance κ T (predeterminedPolicy U) A B`. -/
theorem tolerance_pos_of_fromRows_rank_eq {n m T : ℕ} [NeZero n] {κ : ℝ} (hκ : 0 ≤ κ)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hrank : (Matrix.fromRows (prevBlock (stateTrajMat A B U 0)) U).rank = n + U.rank)
    (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) :
    0 < tolerance κ T (predeterminedPolicy U) A B := by
  have hsqrt_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (pos_of_prevBlock_rank_eq (prevBlock_rank_eq_of_fromRows_rank_eq hrank)))
  obtain ⟨δ0, hδ0, hrob⟩ := measured_local_robustness_of_rank_eq hrank
  have hM : 0 < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left 1 κ)
  refine lt_of_lt_of_le (div_pos hδ0 (mul_pos hM hsqrt_pos)) (le_tolerance_of_forall_lt hκ
    (isCausalPolicy_predeterminedPolicy hU) fun eps heps0 heps ↦ isCertifiedLevel_iff.mpr
      ⟨heps0, fun W V x xTilde U' hrun hW hV ↦ ?_⟩)
  rw [isPhysicalRun_iff] at hrun
  have hU' : U' = U := hrun.2.2.1.trans (predeterminedPolicy_apply U xTilde); rw [hU']
  have hbd : max 1 κ * (eps * Real.sqrt T) ≤ δ0 := by
    have h1 := (le_div_iff₀ (mul_pos hM hsqrt_pos)).mp heps.le
    linarith [show eps * (max 1 κ * Real.sqrt T) = max 1 κ * (eps * Real.sqrt T) by ring]
  have hκ_bd : κ * eps * Real.sqrt T ≤ δ0 := by rw [mul_assoc κ]; exact
    (mul_le_mul_of_nonneg_right (le_max_right 1 κ) (mul_nonneg heps0 hsqrt_pos.le)).trans hbd
  exact hrob (eps * Real.sqrt T) (κ * eps * Real.sqrt T) (mul_nonneg heps0 hsqrt_pos.le)
    ((le_mul_of_one_le_left (mul_nonneg heps0 hsqrt_pos.le) (le_max_left 1 κ)).trans hbd)
    (by positivity) hκ_bd W V x xTilde hrun.1 (by simpa only [hU'] using hrun.2.2.2)
    hrun.2.1 hW hV

end MeasuredState

/-! ### 4. Scalar Discontinuity Example (`sec:experiments`) -/
section ScalarDiscontinuity

/-- State matrix `A = [2]` of the scalar discontinuity example. -/
def scalarDiscA : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
lemma scalarDiscA_def : scalarDiscA = !![(2 : ℝ)] := by rfl

/-- Input matrix `B = [1  -2]` of the scalar discontinuity example. -/
def scalarDiscB : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), -2]
lemma scalarDiscB_def : scalarDiscB = !![(1 : ℝ), -2] := by rfl

/-- Input sequence `U = [e₁  e₂  0]` of the scalar discontinuity example. -/
def scalarDiscU : Matrix (Fin 2) (Fin 3) ℝ := !![(1 : ℝ), 0, 0; 0, 1, 0]
lemma scalarDiscU_def : scalarDiscU = !![(1 : ℝ), 0, 0; 0, 1, 0] := by rfl

/-- Error-free state trajectory `x⁰ = [0  1  0  0]` of the scalar discontinuity example. -/
def scalarDiscX0 : Matrix (Fin 1) (Fin 4) ℝ := stateTrajMat scalarDiscA scalarDiscB scalarDiscU 0
lemma scalarDiscX0_def :
    scalarDiscX0 = stateTrajMat scalarDiscA scalarDiscB scalarDiscU 0 := by rfl

lemma scalarDiscX0_eq : scalarDiscX0 = !![(0 : ℝ), 1, 0, 0] := by
  have hcol (t : Fin 3) : scalarDiscX0 0 t.succ =
      2 * scalarDiscX0 0 t.castSucc + scalarDiscU 0 t - 2 * scalarDiscU 1 t := by
    have h := congrFun (stateTrajMat_col_succ scalarDiscA scalarDiscB scalarDiscU 0 t) 0
    rw [← scalarDiscX0_def] at h
    simp only [colVec_apply, Pi.add_apply, mulVec, dotProduct, scalarDiscA_def, scalarDiscB_def,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.zero_apply] at h; rw [h]; ring
  have hx0 : scalarDiscX0 0 0 = 0 := by rw [scalarDiscX0_def]; exact stateTrajMat_zero _ _ _ _ 0
  have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2
  rw [scalarDiscU_def] at h0 h1 h2; norm_num at h0 h1 h2
  ext i s; fin_cases i; fin_cases s <;> simp [hx0]; all_goals linarith

/-- Exact-state certificate in the scalar discontinuity example: `K = [0; 1]` and `P = [1]`
satisfy the certificate condition on `Σ_{δ_w,0}(x⁰, U)` for every `δ_w < 1`. -/
theorem scalarDisc_exact_isCertificate {δw : ℝ} (hδw1 : δw < 1) :
    IsCertificate (compatibilitySet δw 0 scalarDiscX0 scalarDiscU) !![(0 : ℝ); 1] 1 := by
  rw [isCertificate_iff]; refine ⟨Matrix.PosDef.one, fun ⟨A', B'⟩ hp ↦ ?_⟩
  have hx0 : ∀ i : Fin 1, scalarDiscX0 i 0 = 0 := by
    rw [scalarDiscX0_def]; exact stateTrajMat_zero _ _ _ _
  rw [compatibilitySet_zero_eq_algCompatibilitySet δw hx0 scalarDiscU,
    mem_algCompatibilitySet_iff] at hp
  have hentry := (Matrix.norm_apply_le_l2_opNorm _ 0 1).trans hp
  have heq : (nextBlock scalarDiscX0 - A' * prevBlock scalarDiscX0 - B' * scalarDiscU) 0 1 =
      -(A' 0 0 + B' 0 1) := by
    rw [scalarDiscX0_eq, scalarDiscU_def]
    simp [nextBlock_apply, prevBlock_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [heq, Real.norm_eq_abs, abs_neg] at hentry
  have hsq_lt : (A' 0 0 + B' 0 1) ^ 2 < 1 := by
    nlinarith [hentry.trans_lt hδw1, sq_abs (A' 0 0 + B' 0 1), abs_nonneg (A' 0 0 + B' 0 1)]
  rw [show A' + B' * !![(0 : ℝ); 1] = !![A' 0 0 + B' 0 1] by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; simp) fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  rw [show star v ⬝ᵥ (1 - (!![A' 0 0 + B' 0 1])ᵀ * 1 * !![A' 0 0 + B' 0 1]) *ᵥ v =
      (1 - (A' 0 0 + B' 0 1) ^ 2) * v 0 ^ 2 by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]; ring]
  exact mul_pos (sub_pos.mpr hsq_lt) (sq_pos_of_ne_zero hv0)

/-- Exact-state certifiability in the scalar discontinuity example: `Σ_{δ_w,0}(x⁰, U)` is
certifiable for every `0 ≤ δ_w < 1`. -/
theorem scalarDisc_exact_certifiable {δw : ℝ} (hδw0 : 0 ≤ δw) (hδw1 : δw < 1) :
    IsCertifiable (compatibilitySet δw 0 scalarDiscX0 scalarDiscU) := by
  refine isCertifiable_iff.mpr ⟨⟨(scalarDiscA, scalarDiscB), ?_⟩, !![(0 : ℝ); 1], 1,
    scalarDisc_exact_isCertificate hδw1⟩
  refine mem_compatibilitySet_iff.mpr ⟨scalarDiscX0, 0, 0, ?_, ?_, (add_zero _).symm,
    by simpa using hδw0, by simp⟩
  · rw [scalarDiscX0_def]; exact stateTrajMat_zero _ _ _ _
  · rw [scalarDiscX0_def]; simpa only [add_zero] using nextBlock_stateTrajMat _ _ _ 0

/-- Measured-state impossibility in the scalar discontinuity example: for every `δ_v > 0`
(even at `δ_w = 0`) and every gain `K`, some compatible pair `(a, [s, -sa])` fails to be
stabilized by `K`. -/
theorem scalarDisc_measured_not_stabilizable {δv : ℝ} (hδv : 0 < δv)
    (K : Matrix (Fin 2) (Fin 1) ℝ) :
    ∃ p ∈ compatibilitySet 0 δv scalarDiscX0 scalarDiscU, ¬ (p.1 + p.2 * K).IsSchurStable := by
  have hmem : ∀ s : ℝ, |1 - s| ≤ δv → ∀ a : ℝ,
      (!![a], !![s, -(s * a)]) ∈ compatibilitySet 0 δv scalarDiscX0 scalarDiscU := fun s hs a ↦ by
    let x' : Matrix (Fin 1) (Fin 4) ℝ := !![(0 : ℝ), s, 0, 0]
    let V' : Matrix (Fin 1) (Fin 4) ℝ := !![(0 : ℝ), 1 - s, 0, 0]
    refine mem_compatibilitySet_iff.mpr ⟨x', 0, V', fun i ↦ by fin_cases i; simp [x'], ?_, ?_,
      by simp, ?_⟩
    · ext i t; fin_cases i; fin_cases t <;>
        simp only [x', nextBlock_apply, prevBlock_apply, scalarDiscU_def, Matrix.add_apply,
          Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> norm_num
      ring
    · ext i t; fin_cases i; fin_cases t <;> simp [scalarDiscX0_eq, x', V']
    · have hfn : ‖V'‖ ≤ |1 - s| := by
        rw [← Real.sqrt_sq_eq_abs]; refine (l2OpNorm_le_frobeniusNorm V').trans_eq ?_
        rw [frobeniusNorm_def]; congr 1; simp [V', Fin.sum_univ_four]
      exact hfn.trans hs
  have hnot_schur : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, 1 ≤ |M 0 0| → ¬ M.IsSchurStable :=
    fun M hM hschur ↦ by
      have hlt := isSchurStable_abs_trace_lt_card hschur
      rw [show M.trace = M 0 0 by simp [Matrix.trace]] at hlt; norm_num at hlt; linarith
  let k1 := K 0 0; let k2 := K 1 0
  have hs_choose : ∃ s : ℝ, |1 - s| ≤ δv ∧ 1 - s * k2 ≠ 0 := by
    by_cases hk : k2 = 1
    · have hpos : 0 < min (1 / 2 : ℝ) δv := by positivity
      refine ⟨1 + min (1 / 2 : ℝ) δv, ?_, by rw [hk, mul_one]; linarith⟩
      rw [show 1 - (1 + min (1 / 2 : ℝ) δv) = -min (1 / 2) δv by ring, abs_neg,
        abs_of_nonneg hpos.le]; exact min_le_right _ _
    · exact ⟨1, by simp [hδv.le], by rw [one_mul]; exact sub_ne_zero.mpr (Ne.symm hk)⟩
  obtain ⟨s, hs, hden⟩ := hs_choose; let a := (1 + |s * k1|) / (1 - s * k2)
  refine ⟨(!![a], !![s, -(s * a)]), hmem s hs a, hnot_schur _ ?_⟩
  rw [show (!![a] + !![s, -(s * a)] * K) 0 0 = a * (1 - s * k2) + s * k1 by
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, k1, k2]; ring,
    show a * (1 - s * k2) + s * k1 = 1 + |s * k1| + s * k1 by dsimp only [a]; field_simp [hden]]
  exact (by linarith [neg_abs_le (s * k1)] : 1 ≤ 1 + |s * k1| + s * k1).trans (le_abs_self _)

end ScalarDiscontinuity
end Papers.arxiv_2610_02187
