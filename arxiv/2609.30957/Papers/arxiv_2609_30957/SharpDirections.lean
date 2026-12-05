module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.ParameterProperties
public import Papers.arxiv_2609_30957.SharpOperators

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Sharp-Direction Lyapunov Contraction (`lem: sharp direction`)

This module formalizes Lemma `lem: sharp direction` (`tex/appendix/momentum_lemmas.tex:757-2031`)
using the $2d \times 2d$ operators defined in `Papers/arxiv_2609_30957/SharpOperators.lean` and
the parameter bounds in `Papers/arxiv_2609_30957/ParameterProperties.lean`.

## Main declarations

- `Papers.arxiv_2609_30957.sharpWeightedVec`: the weighted sharp-direction coordinate vector
  $\boldsymbol{P}(w)^{1/2} \boldsymbol{O}^\top \boldsymbol{V}(w)^\top z$.
- `Papers.arxiv_2609_30957.sharpStateVec`: the stacked sharp-direction vector
  $(\mathbf{P}_{\mathrm{s}}(w) m, \mathbf{P}_{\mathrm{s}}(w) \nabla L(w))$.
- `Papers.arxiv_2609_30957.stepTOp_diff_norm_le`: one-step variation bound on
  $\boldsymbol{T}(w_2) - \boldsymbol{T}(w_1)$.
- `Papers.arxiv_2609_30957.tildePMatrix_sub_norm_le`: perturbation bound
  $\Vert \widetilde{\boldsymbol{P}}(w_2) - \widetilde{\boldsymbol{P}}(w_1) \Vert_{\mathrm{Op}}
  \le \mathsf{A}(\beta) \kappa^{3/4}$.
- `Papers.arxiv_2609_30957.lem_sharp_direction`: main one-step contraction inequality for the
  sharp directions (`tex/appendix/momentum_lemmas.tex:757-798`).
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Matrix Metric Set
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Sharp-Direction Weighted Norm and Contraction -/

/-- Stacked sharp-direction vector $(\mathbf{P}_{\mathrm{s}}(w) m,
\mathbf{P}_{\mathrm{s}}(w) \nabla L(w)) \in \mathbb{R}^{2d}$. -/
noncomputable def sharpStateVec {d : ℕ} (R : RiverValleyLandscape d)
    (w m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * d)) :=
  stackVec (sharpProj R.v_d w m) (sharpProj R.v_d w (gradient R.L w))

theorem sharpStateVec_def {d : ℕ} (R : RiverValleyLandscape d)
    (w m : EuclideanSpace ℝ (Fin d)) :
    sharpStateVec R w m =
      stackVec (sharpProj R.v_d w m) (sharpProj R.v_d w (gradient R.L w)) := by
  rfl

@[simp]
theorem unstackTop_sharpStateVec {d : ℕ} (R : RiverValleyLandscape d)
    (w m : EuclideanSpace ℝ (Fin d)) :
    unstackTop (sharpStateVec R w m) = sharpProj R.v_d w m :=
  unstackTop_stackVec _ _

@[simp]
theorem unstackBot_sharpStateVec {d : ℕ} (R : RiverValleyLandscape d)
    (w m : EuclideanSpace ℝ (Fin d)) :
    unstackBot (sharpStateVec R w m) = sharpProj R.v_d w (gradient R.L w) :=
  unstackBot_stackVec _ _

theorem norm_sharpStateVec_sq {d : ℕ} (R : RiverValleyLandscape d)
    (w m : EuclideanSpace ℝ (Fin d)) :
    ‖sharpStateVec R w m‖ ^ 2 =
      ‖sharpProj R.v_d w m‖ ^ 2 + ‖sharpProj R.v_d w (gradient R.L w)‖ ^ 2 :=
  norm_stackVec_sq _ _

/-- Weighted sharp-direction state $\boldsymbol{P}(w)^{1/2} \boldsymbol{O}^\top
\boldsymbol{V}(w)^\top z$ (`tex/appendix/momentum_lemmas.tex:765-768`). -/
noncomputable def sharpWeightedVec {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  (CFC.sqrt (stepPMatrix R β η w)).toEuclideanLin
    (((orthO d)ᵀ * (stepVMatrix R w)ᵀ).toEuclideanLin z)

theorem sharpWeightedVec_def {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (2 * d))) :
    sharpWeightedVec R β η w z =
      (CFC.sqrt (stepPMatrix R β η w)).toEuclideanLin
        (((orthO d)ᵀ * (stepVMatrix R w)ᵀ).toEuclideanLin z) := by
  rfl

private lemma tildePMatrix_isSymm {d : ℕ} (R : RiverValleyLandscape d) {β η : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : Euc d} (hw : w ∈ R.U) :
    (tildePMatrix R β η w).IsHermitian :=
  (tildePMatrix_properties R hβ0 hβ1 hη hw).1.isHermitian

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (z : Euc n) :
    ⟪z, A.toEuclideanLin z⟫ = z.ofLp ⬝ᵥ A *ᵥ z.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

/-- Quadratic-form identity $\Vert \boldsymbol{P}(w)^{1/2} \boldsymbol{O}^\top
\boldsymbol{V}(w)^\top z \Vert_2^2 = \langle z, \widetilde{\boldsymbol{P}}(w) z \rangle$
(`tex/appendix/momentum_lemmas.tex:1033-1046`). -/
theorem norm_sharpWeightedVec_sq {d : ℕ} (R : RiverValleyLandscape d) {β η : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U)
    (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖sharpWeightedVec R β η w z‖ ^ 2 = ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ := by
  let P := stepPMatrix R β η w
  let Q := stepVMatrix R w * orthO d
  have hP_psd : P.PosSemidef := (stepPMatrix_posDef_and_sub_one R hβ0 hβ1 hη hw).1.posSemidef
  have hsqrt_psd : (CFC.sqrt P).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hsqrt_herm : (CFC.sqrt P)ᴴ = CFC.sqrt P := hsqrt_psd.isHermitian.eq
  have hsqrt_t : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsqrt_sq : (CFC.sqrt P)ᴴ * CFC.sqrt P = P := by
    rw [hsqrt_herm]
    nth_rw 2 [← hsqrt_t]
    exact hP_psd.sqrt_mul_transpose_sqrt
  have hQt_mul : (Qᵀ)ᴴ * P * Qᵀ = tildePMatrix R β η w := by
    dsimp only [P, Q]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, tildePMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  calc ‖sharpWeightedVec R β η w z‖ ^ 2
      = ‖(CFC.sqrt P).toEuclideanLin (Qᵀ.toEuclideanLin z)‖ ^ 2 := by
          dsimp only [P, Q]
          simp [sharpWeightedVec, Matrix.transpose_mul]
    _ = ⟪(CFC.sqrt P).toEuclideanLin (Qᵀ.toEuclideanLin z),
          (CFC.sqrt P).toEuclideanLin (Qᵀ.toEuclideanLin z)⟫ := by
          rw [real_inner_self_eq_norm_sq]
    _ = ⟪Qᵀ.toEuclideanLin z,
          ((CFC.sqrt P)ᴴ * CFC.sqrt P).toEuclideanLin (Qᵀ.toEuclideanLin z)⟫ := by
          simpa using (CFC.sqrt P).inner_toEuclideanLin_toEuclideanLin (1 : Matrix _ _ ℝ)
            (Qᵀ.toEuclideanLin z)
    _ = ⟪Qᵀ.toEuclideanLin z, P.toEuclideanLin (Qᵀ.toEuclideanLin z)⟫ := by rw [hsqrt_sq]
    _ = ⟪z, ((Qᵀ)ᴴ * P * Qᵀ).toEuclideanLin z⟫ := Qᵀ.inner_toEuclideanLin_toEuclideanLin P z
    _ = ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ := by rw [hQt_mul]

/-- Lower norm domination `‖z‖ ≤ ‖sharpWeightedVec R β η w z‖` from `1 ⪯ tildePMatrix R β η w`. -/
theorem norm_le_norm_sharpWeightedVec {d : ℕ} (R : RiverValleyLandscape d) {β η : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U)
    (z : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖z‖ ≤ ‖sharpWeightedVec R β η w z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw z]
  have hpsd := (tildePMatrix_properties R hβ0 hβ1 hη hw).2.1
  have hnonneg : 0 ≤ ⟪z, (tildePMatrix R β η w - 1).toEuclideanLin z⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z.ofLp
  have hsub : (tildePMatrix R β η w - 1).toEuclideanLin z =
      (tildePMatrix R β η w).toEuclideanLin z - z := by
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq] at hnonneg
  linarith

/-- Upper operator-norm bound on `sharpWeightedVec R β η w E`
(`tex/appendix/momentum_lemmas.tex:1954-1960`). -/
theorem norm_sharpWeightedVec_le {d : ℕ} (R : RiverValleyLandscape d) {β η : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U)
    (E : EuclideanSpace ℝ (Fin (2 * d))) :
    ‖sharpWeightedVec R β η w E‖ ≤
      Real.sqrt (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 16 : ℝ)) * ‖E‖ := by
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw
  have hP_le := (tildePMatrix_properties R hβ0 hβ1 hη hw).2.2
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have h_nn : 0 ≤ Real.sqrt (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 16 : ℝ)) * ‖E‖ := by
    positivity
  refine le_of_sq_le_sq ?_ h_nn
  rw [norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw E]
  have hcs : ⟪E, (tildePMatrix R β η w).toEuclideanLin E⟫ ≤
      ‖tildePMatrix R β η w‖ * ‖E‖ ^ 2 := by
    have h1 := real_inner_le_norm E ((tildePMatrix R β η w).toEuclideanLin E)
    have h2 := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
      (tildePMatrix R β η w)).le_opNorm E
    rw [← Matrix.l2_opNorm_def] at h2
    calc ⟪E, (tildePMatrix R β η w).toEuclideanLin E⟫
        ≤ ‖E‖ * ‖(tildePMatrix R β η w).toEuclideanLin E‖ := h1
      _ ≤ ‖E‖ * (‖tildePMatrix R β η w‖ * ‖E‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖tildePMatrix R β η w‖ * ‖E‖ ^ 2 := by ring
  have hk_sq : (R.κ ^ (-(1 / 16 : ℝ))) ^ 2 = R.κ ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]; norm_num
  have hsqrt_sq : Real.sqrt (16 / (1 - β) ^ 3 + 6) ^ 2 = 16 / (1 - β) ^ 3 + 6 :=
    Real.sq_sqrt (by positivity)
  have hmul_sq : (Real.sqrt (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 16 : ℝ)) * ‖E‖) ^ 2 =
      (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) * ‖E‖ ^ 2 := by
    calc (Real.sqrt (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 16 : ℝ)) * ‖E‖) ^ 2
        = Real.sqrt (16 / (1 - β) ^ 3 + 6) ^ 2 * (R.κ ^ (-(1 / 16 : ℝ))) ^ 2 * ‖E‖ ^ 2 := by
          ring
      _ = (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 8 : ℝ)) * ‖E‖ ^ 2 := by rw [hsqrt_sq, hk_sq]
  rw [hmul_sq]
  exact hcs.trans (mul_le_mul_of_nonneg_right hP_le (sq_nonneg _))

private lemma sharpEigenvalues_interval {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : Euc d} (hw : w ∈ R.U) :
    let lam : Fin (d - 1) → ℝ := fun i ↦
      hessianEigenvalue R.L R.L_contDiff_two w ⟨i.1, by have := R.hd; omega⟩
    (∀ i, R.γ ≤ lam i ∧ lam i ≤ R.γ_max) ∧
      (∀ i, 0 < η * lam i) ∧ (∀ i, η * lam i < 2 * (1 + β) / (1 - β)) := by
  intro lam
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw
  have heigs := R.item2_eigs w hw
  have hη_bd := intervalI_eta_γmax_le R hw hβ1 hη
  have hlam : ∀ i : Fin (d - 1), R.γ ≤ lam i ∧ lam i ≤ R.γ_max := fun i ↦ by
    have h_le : (⟨i.1, by have := R.hd; omega⟩ : Fin d) ≤ ⟨d - 2, by have := R.hd; omega⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have h_ge : (⟨0, by have := R.hd; omega⟩ : Fin d) ≤ ⟨i.1, by have := R.hd; omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.zero_le _)
    exact ⟨by linarith [hessianEigenvalue_antitone R.L R.L_contDiff_two w h_le, heigs.2.1,
        R.γ_flat_nonneg],
      (hessianEigenvalue_antitone R.L R.L_contDiff_two w h_ge).trans heigs.1⟩
  refine ⟨hlam, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlow := (hη_bd.2.2.2.2 (lam i) (hlam i).1 (hlam i).2).1
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hκ0 _) hlow
  · have hhigh := (hη_bd.2.2.2.2 (lam i) (hlam i).1 (hlam i).2).2
    exact hhigh.trans_lt (div_lt_div_of_pos_right
      (by linarith [Real.rpow_pos_of_pos hκ0 (1 / 16 : ℝ)]) (sub_pos.mpr hβ1))

/-- Contraction of `(sharpStepTMatrix R β η w).toEuclideanLin z` in the weighted sharp norm
(`tex/appendix/momentum_lemmas.tex:953-997`). -/
theorem sharpStepTMatrix_contraction {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ R.U)
    (z : EuclideanSpace ℝ (Fin (2 * d))) :
    let lam : Fin (d - 1) → ℝ := fun i ↦
      hessianEigenvalue R.L R.L_contDiff_two w ⟨i.1, by have := R.hd; omega⟩
    let qbar : ℝ := qBar R.hd β η lam
    ‖sharpWeightedVec R β η w ((sharpStepTMatrix R β η w).toEuclideanLin z)‖ ≤
      (1 - qbar / 2) * ‖sharpWeightedVec R β η w z‖ := by
  intro lam qbar
  obtain ⟨_, hx0, hx1⟩ := sharpEigenvalues_interval R hβ0 hβ1 hη hw
  have hqb_pos : 0 < qbar := qBar_pos R.hd hβ0 hβ1 hx0 hx1
  have hqb_le : qbar ≤ 1 / 2 := qBar_le_half R.hd hβ0 hβ1 hx0 hx1
  let Q := stepVMatrix R w * orthO d
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = (orthO d)ᵀ * ((stepVMatrix R w)ᵀ * stepVMatrix R w) * orthO d := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [stepVMatrix_transpose_mul, Matrix.mul_one, orthO_transpose_mul]
  have hQ_le : ‖Q‖ ≤ 1 := by
    have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q,
        Matrix.conjTranspose_eq_transpose_of_trivial, hQtQ]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg Q]
  have hQt_le : ‖Qᵀ‖ ≤ 1 := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hP_le_inv : ‖stepPMatrix R β η w‖ ≤ qbar⁻¹ := by
    rw [stepPMatrix_def]
    refine l2_opNorm_blockProdMat_le (inv_nonneg.mpr hqb_pos.le) fun j ↦ ?_
    split_ifs with hj
    · let i : Fin (d - 1) := ⟨j.1, hj⟩
      have h1 := l2_opNorm_lyapPMatrix_le_qBarTerm hβ0 hβ1 (hx0 i) (hx1 i)
      have h2 : qBarTerm β η (lam i) ≤ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := R.hd; omega⟩⟩)
          (fun m ↦ qBarTerm β η (lam m)) :=
        Finset.le_sup' (fun m ↦ qBarTerm β η (lam m)) (Finset.mem_univ i)
      dsimp only [qbar]
      rw [qBar_def, inv_inv]
      exact h1.trans h2
    · let i0 : Fin (d - 1) := ⟨0, by have := R.hd; omega⟩
      have h1 := Matrix.l2_opNorm_one_le (n := Fin 2) (𝕜 := ℝ)
      have h2 : (1 : ℝ) ≤ qBarTerm β η (lam i0) :=
        one_le_two.trans (two_le_qBarTerm hβ0 hβ1 (hx0 i0) (hx1 i0))
      have h3 : qBarTerm β η (lam i0) ≤ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr ⟨i0⟩) (fun m ↦ qBarTerm β η (lam m)) :=
        Finset.le_sup' (fun m ↦ qBarTerm β η (lam m)) (Finset.mem_univ i0)
      dsimp only [qbar]
      rw [qBar_def, inv_inv]
      exact h1.trans (h2.trans h3)
  have hPt_le : ‖tildePMatrix R β η w‖ ≤ qbar⁻¹ := by
    have hQ_eq : tildePMatrix R β η w = Q * stepPMatrix R β η w * Qᵀ := by
      rw [tildePMatrix_def]; simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hQ_eq]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
    have hinv_nn : 0 ≤ qbar⁻¹ := inv_nonneg.mpr hqb_pos.le
    calc ‖Q‖ * ‖stepPMatrix R β η w‖ * ‖Qᵀ‖
        ≤ 1 * qbar⁻¹ * 1 := by gcongr
      _ = qbar⁻¹ := by ring
  have hquad_le : ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ ≤ qbar⁻¹ * ‖z‖ ^ 2 := by
    have h1 := real_inner_le_norm z ((tildePMatrix R β η w).toEuclideanLin z)
    have h2 := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
      (tildePMatrix R β η w)).le_opNorm z
    rw [← Matrix.l2_opNorm_def] at h2
    calc ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫
        ≤ ‖z‖ * ‖(tildePMatrix R β η w).toEuclideanLin z‖ := h1
      _ ≤ ‖z‖ * (‖tildePMatrix R β η w‖ * ‖z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖tildePMatrix R β η w‖ * ‖z‖ ^ 2 := by ring
      _ ≤ qbar⁻¹ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hPt_le (sq_nonneg _)
  have hqb_quad : qbar * ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ ≤ ‖z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hquad_le hqb_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hqb_pos.ne', one_mul] at hmul
  have hstein := (sharpStepTMatrix_stein_and_schur R hβ0 hβ1 hη hw).1
  rw [Matrix.steinLinearMap_apply] at hstein
  have hT_sq : ‖sharpWeightedVec R β η w ((sharpStepTMatrix R β η w).toEuclideanLin z)‖ ^ 2 =
      ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ - ‖z‖ ^ 2 := by
    rw [norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw]
    have h1 := (sharpStepTMatrix R β η w).inner_toEuclideanLin_toEuclideanLin
      (tildePMatrix R β η w) z
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have hmat : (sharpStepTMatrix R β η w)ᵀ * tildePMatrix R β η w * sharpStepTMatrix R β η w =
        tildePMatrix R β η w - 1 := by
      have h := congrArg (fun M ↦ tildePMatrix R β η w - M) hstein
      simpa using h
    rw [h1, hmat]
    have hsub : (tildePMatrix R β η w - 1).toEuclideanLin z =
        (tildePMatrix R β η w).toEuclideanLin z - z := by
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
  have h_nn : 0 ≤ (1 - qbar / 2) * ‖sharpWeightedVec R β η w z‖ :=
    mul_nonneg (by linarith) (norm_nonneg _)
  refine le_of_sq_le_sq ?_ h_nn
  rw [hT_sq, mul_pow, norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw z]
  nlinarith [sq_nonneg qbar, show 0 ≤ ⟪z, (tildePMatrix R β η w).toEuclideanLin z⟫ by
    rw [← norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw z]; exact sq_nonneg _]

/-! ### 2. Perturbation Bounds for `sharpStepTMatrix` and `tildePMatrix` -/

private lemma norm_toEuclideanCLM_symm {d : ℕ} (L : Euc d →L[ℝ] Euc d) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L‖ = ‖L‖ := by
  have h := Matrix.l2_opNorm_def ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L)
  have heq : (Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L) = L := by
    ext x
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      ← Matrix.toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]
  rwa [heq] at h

private lemma blockTwoMat_left_norm_le {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    ‖blockTwoMat (β • X) ((1 - β) • X) 0 X‖ ≤ 2 * ‖X‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  let x := unstackTop z; let y := unstackBot z
  have hz_eq : z = stackVec x y := (stackVec_unstack z).symm
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    calc ‖z‖ ^ 2 = ‖stackVec x y‖ ^ 2 := by rw [hz_eq]
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_stackVec_sq x y
  have hact : (blockTwoMat (β • X) ((1 - β) • X) 0 X).toEuclideanLin z =
      stackVec (X.toEuclideanLin (β • x + (1 - β) • y)) (X.toEuclideanLin y) := by
    conv_lhs => rw [hz_eq]
    rw [blockTwoMat_mul_toEuclideanLin]
    simp only [map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply, zero_add, map_add]
  have hX_norm : ∀ v : Euc d, ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := fun v ↦ by
    have h := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap X).le_opNorm v
    rwa [← Matrix.l2_opNorm_def] at h
  have hcomb : ‖β • x + (1 - β) • y‖ ≤ max ‖x‖ ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hβ1)]
    have hx := le_max_left ‖x‖ ‖y‖; have hy := le_max_right ‖x‖ ‖y‖
    nlinarith
  have htop : ‖X.toEuclideanLin (β • x + (1 - β) • y)‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖z‖ ^ 2 := by
    have h1 := (hX_norm _).trans (mul_le_mul_of_nonneg_left hcomb (norm_nonneg X))
    have h2 : ‖X.toEuclideanLin (β • x + (1 - β) • y)‖ ^ 2 ≤
        (‖X‖ * max ‖x‖ ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hmax_sq : max ‖x‖ ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rcases le_total ‖x‖ ‖y‖ with hxy | hxy
      · rw [max_eq_right hxy]; linarith [sq_nonneg ‖x‖]
      · rw [max_eq_left hxy]; linarith [sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ‖X‖, hz_sq, mul_pow ‖X‖ (max ‖x‖ ‖y‖) 2]
  have hbot : ‖X.toEuclideanLin y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hX_norm y) 2
    nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖x‖, hz_sq, mul_pow ‖X‖ ‖y‖ 2]
  change ‖(blockTwoMat (β • X) ((1 - β) • X) 0 X).toEuclideanLin z‖ ^ 2 ≤ (2 * ‖X‖ * ‖z‖) ^ 2
  rw [hact, norm_stackVec_sq]
  nlinarith [sq_nonneg ‖X‖, sq_nonneg ‖z‖]

private lemma blockTwoMat_right_norm_le {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    ‖blockTwoMat 0 0 (-β • S) (-(1 - β) • S)‖ ≤ ‖S‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg S) (norm_nonneg z))
  let x := unstackTop z; let y := unstackBot z
  have hz_eq : z = stackVec x y := (stackVec_unstack z).symm
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    calc ‖z‖ ^ 2 = ‖stackVec x y‖ ^ 2 := by rw [hz_eq]
      _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := norm_stackVec_sq x y
  have hact : (blockTwoMat 0 0 (-β • S) (-(1 - β) • S)).toEuclideanLin z =
      stackVec 0 (-S.toEuclideanLin (β • x + (1 - β) • y)) := by
    conv_lhs => rw [hz_eq]
    rw [blockTwoMat_mul_toEuclideanLin]
    congr 1
    · simp
    · simp only [map_smul, LinearMap.smul_apply, map_add]
      module
  have hS_norm : ‖S.toEuclideanLin (β • x + (1 - β) • y)‖ ≤ ‖S‖ * ‖β • x + (1 - β) • y‖ := by
    have h := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap S).le_opNorm
      (β • x + (1 - β) • y)
    rwa [← Matrix.l2_opNorm_def] at h
  have hcomb : ‖β • x + (1 - β) • y‖ ≤ max ‖x‖ ‖y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (sub_nonneg.mpr hβ1)]
    have hx := le_max_left ‖x‖ ‖y‖; have hy := le_max_right ‖x‖ ‖y‖
    nlinarith
  have hmax_sq : max ‖x‖ ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hxy
    · rw [max_eq_right hxy]; linarith [sq_nonneg ‖x‖]
    · rw [max_eq_left hxy]; linarith [sq_nonneg ‖y‖]
  change ‖(blockTwoMat 0 0 (-β • S) (-(1 - β) • S)).toEuclideanLin z‖ ^ 2 ≤ (‖S‖ * ‖z‖) ^ 2
  rw [hact, norm_stackVec_sq, norm_zero, zero_pow two_ne_zero, zero_add, norm_neg]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (hS_norm.trans (mul_le_mul_of_nonneg_left hcomb (norm_nonneg S))) 2
  nlinarith [sq_nonneg ‖S‖, hz_sq, mul_pow ‖S‖ (max ‖x‖ ‖y‖) 2]

private lemma sharpStepTMatrix_eq_decomp {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w : Euc d) :
    let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
    let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
    let S := P_s * H * P_s
    sharpStepTMatrix R β η w =
      blockTwoMat (β • P_s) ((1 - β) • P_s) 0 P_s +
        η • blockTwoMat 0 0 (-β • S) (-(1 - β) • S) := by
  intro P_s H S
  ext i j
  rw [sharpStepTMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockTwoMat_apply,
    Matrix.zero_apply, Matrix.sub_apply]
  cases finTwoMulEquivSum d i with
  | inl _ => cases finTwoMulEquivSum d j <;> (dsimp only [P_s, H, S]; simp)
  | inr _ => cases finTwoMulEquivSum d j <;> (dsimp only [P_s, H, S]; simp; ring)

private lemma sharpStepTMatrix_sub_eq_decomp {d : ℕ} (R : RiverValleyLandscape d) (β η : ℝ)
    (w₁ w₂ : Euc d) :
    let P_s1 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w₁)
    let P_s2 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w₂)
    let H1 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w₁)
    let H2 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w₂)
    let dP := P_s2 - P_s1
    let dS := P_s2 * H2 * P_s2 - P_s1 * H1 * P_s1
    sharpStepTMatrix R β η w₂ - sharpStepTMatrix R β η w₁ =
      blockTwoMat (β • dP) ((1 - β) • dP) 0 dP +
        η • blockTwoMat 0 0 (-β • dS) (-(1 - β) • dS) := by
  intro P_s1 P_s2 H1 H2 dP dS
  ext i j
  rw [Matrix.sub_apply, sharpStepTMatrix_def, sharpStepTMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    blockTwoMat_apply, Matrix.zero_apply]
  cases finTwoMulEquivSum d i <;> cases finTwoMulEquivSum d j <;> simp [dP, dS] <;> ring

private lemma gradient_contDiff_two {d : ℕ} (R : RiverValleyLandscape d) :
    ContDiff ℝ 2 (gradient R.L) :=
  ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv
    |>.toContinuousLinearMap.contDiff).comp
    (contDiff_succ_iff_fderiv.mp (R.L_contDiff_three : ContDiff ℝ ((2 : ℕ) + 1) R.L)).2.2

private lemma differentiableAt_hessianOp {d : ℕ} (R : RiverValleyLandscape d) (z : Euc d) :
    DifferentiableAt ℝ (hessianOp R.L) z := by
  rw [show hessianOp R.L = fderiv ℝ (gradient R.L) from funext (hessianOp_def R.L)]
  exact ((gradient_contDiff_two R).fderiv_right (m := 1) (by norm_num)).differentiable
    one_ne_zero z

private lemma norm_fderiv_hessianOp_le {d : ℕ} (R : RiverValleyLandscape d)
    {z : Euc d} (hz : z ∈ R.U) :
    ‖fderiv ℝ (hessianOp R.L) z‖ ≤ R.κ * R.γ ^ 2 / (2 * R.g_max) := by
  have hrhs_nn : 0 ≤ R.κ * R.γ ^ 2 / (2 * R.g_max) :=
    div_nonneg (mul_nonneg R.κ_nonneg (sq_nonneg _)) (by linarith [R.g_max_pos])
  refine ContinuousLinearMap.opNorm_le_bound _ hrhs_nn fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hrhs_nn (norm_nonneg u)) fun v ↦ ?_
  let X : Euc d := fderiv ℝ (hessianOp R.L) z u v
  by_cases hX : X = 0
  · rw [show fderiv ℝ (hessianOp R.L) z u v = X from rfl, hX, norm_zero]
    positivity
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hd_fderiv : Differentiable ℝ (fderiv ℝ R.L) :=
    ((contDiff_succ_iff_fderiv.mp
      (R.L_contDiff_two : ContDiff ℝ ((1 : ℕ) + 1) R.L)).2.2).differentiable one_ne_zero
  let toDualSymm : StrongDual ℝ (Euc d) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : ∀ y : Euc d, ⟪hessianOp R.L y v, X⟫ = iteratedFDeriv ℝ 2 R.L y ![v, X] := fun y ↦ by
    have hfg : fderiv ℝ (gradient R.L) y = toDualSymm.comp (fderiv ℝ (fderiv ℝ R.L) y) :=
      (toDualSymm.hasFDerivAt.comp y (hd_fderiv y).hasFDerivAt).fderiv
    rw [hessianOp_def, hfg, ContinuousLinearMap.comp_apply]
    change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fderiv ℝ R.L) y v), X⟫ = _
    rw [InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]; rfl
  have h2_diff : Differentiable ℝ (iteratedFDeriv ℝ 2 R.L) :=
    R.L_contDiff_three.differentiable_iteratedFDeriv (m := 2) (by norm_num)
  have hinner_d1 : HasFDerivAt (fun y ↦ ⟪hessianOp R.L y v, X⟫)
      ((innerSL ℝ X).comp ((ContinuousLinearMap.apply ℝ (Euc d) v).comp
        (fderiv ℝ (hessianOp R.L) z))) z :=
    (((innerSL ℝ X).hasFDerivAt.comp z ((ContinuousLinearMap.apply ℝ (Euc d) v).hasFDerivAt.comp
      z (differentiableAt_hessianOp R z).hasFDerivAt))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [real_inner_comm])
  have hinner_d2 : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X])
      (fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z) z :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc d) ℝ ![v, X]).differentiableAt.comp
      z (h2_diff z)).hasFDerivAt
  have huniq := congrArg (fun L : Euc d →L[ℝ] ℝ ↦ L u)
    (((funext h1 : (fun y ↦ ⟪hessianOp R.L y v, X⟫) = _) ▸ hinner_d1).unique hinner_d2)
  have hsq : ‖X‖ ^ 2 = iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X]) := by
    rw [← real_inner_self_eq_norm_sq]
    have hX_eq : ⟪X, X⟫ = fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 R.L y ![v, X]) z u := by
      simpa only [X, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, real_inner_comm] using huniq
    rw [hX_eq, (h2_diff z).iteratedFDeriv_succ_apply_left']; rfl
  have hbd3 : |iteratedFDeriv ℝ 3 R.L z (Fin.cons u ![v, X])| ≤
      ‖iteratedFDeriv ℝ 3 R.L z‖ * (‖u‖ * ‖v‖ * ‖X‖) := by
    have hop := (iteratedFDeriv ℝ 3 R.L z).le_opNorm (Fin.cons u ![v, X])
    rw [Fin.prod_univ_three] at hop; simpa [Real.norm_eq_abs, mul_assoc] using hop
  have hsq_le : ‖X‖ ^ 2 ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖u‖ * ‖v‖ * ‖X‖ :=
    hsq ▸ (le_abs_self _).trans (hbd3.trans ((mul_le_mul_of_nonneg_right
      (R.item3_spin z hz).2 (by positivity)).trans_eq (by ring)))
  nlinarith

private lemma norm_hessianOp_sub_le_of_segment {d : ℕ} (R : RiverValleyLandscape d)
    {w₁ w₂ : Euc d} (hseg : segment ℝ w₁ w₂ ⊆ R.U) :
    ‖hessianOp R.L w₂ - hessianOp R.L w₁‖ ≤ (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖w₂ - w₁‖ :=
  (convex_segment w₁ w₂).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ differentiableAt_hessianOp R _)
    (fun _ hx ↦ norm_fderiv_hessianOp_le R (hseg hx))
    (left_mem_segment ℝ w₁ w₂) (right_mem_segment ℝ w₁ w₂)

private lemma l2_opNorm_sharpStepTMatrix_le {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w : Euc d} (hw : w ∈ R.U) :
    ‖sharpStepTMatrix R β η w‖ ≤ 2 + 2 * (1 + β) / (1 - β) := by
  have := R.γ_pos; have := R.κ_nonneg; have := R.g_max_pos; have := R.γ_max_nonneg
  obtain ⟨hη_pos, hη_gmax, _⟩ := intervalI_eta_γmax_le R hw hβ1 hη
  let P_s := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)
  let H := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w)
  let S := P_s * H * P_s
  have hP_le : ‖P_s‖ ≤ 1 := by
    rw [norm_toEuclideanCLM_symm]; exact norm_sharpProj_le_one R.v_d w
  have hH_le : ‖H‖ ≤ R.γ_max := by
    rw [norm_toEuclideanCLM_symm]; exact R.norm_hessianOp_le hw
  have hS_le : ‖S‖ ≤ R.γ_max := by
    calc ‖P_s * H * P_s‖
        ≤ ‖P_s‖ * ‖H‖ * ‖P_s‖ := (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * R.γ_max * 1 := by gcongr
      _ = R.γ_max := by ring
  rw [sharpStepTMatrix_eq_decomp]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖blockTwoMat (β • P_s) ((1 - β) • P_s) 0 P_s‖ ≤ 2 :=
    (blockTwoMat_left_norm_le hβ0.le hβ1.le P_s).trans (mul_le_of_le_one_right zero_le_two hP_le)
  rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
  have h2 := (mul_le_mul_of_nonneg_left ((blockTwoMat_right_norm_le hβ0.le hβ1.le S).trans hS_le)
    hη_pos.le).trans hη_gmax.le
  linarith

/-- One-step variation bound on `sharpStepTMatrix`
(`tex/appendix/momentum_lemmas.tex:1178-1236`). -/
theorem stepTOp_diff_norm_le {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U)
    (hdist : ‖w₂ - w₁‖ ≤ η * R.g_max) :
    ‖sharpStepTMatrix R β η w₂ - sharpStepTMatrix R β η w₁‖ ≤
      (2 * (1 + β) / (1 - β)) * (2 + 5 * (1 + β) / (1 - β)) * R.κ := by
  have := R.γ_pos; have := R.κ_nonneg; have := R.g_max_pos; have := R.γ_max_nonneg
  have hw1 : w₁ ∈ R.U := hseg (left_mem_segment ℝ w₁ w₂)
  have hw2 : w₂ ∈ R.U := hseg (right_mem_segment ℝ w₁ w₂)
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw1
  obtain ⟨hη_pos, hη_gmax, hη_γ, _⟩ := intervalI_eta_γmax_le R hw1 hβ1 hη
  let P_s1 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w₁)
  let P_s2 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w₂)
  let H1 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w₁)
  let H2 := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w₂)
  have hP1 : ‖P_s1‖ ≤ 1 := by rw [norm_toEuclideanCLM_symm]; exact norm_sharpProj_le_one R.v_d w₁
  have hP2 : ‖P_s2‖ ≤ 1 := by rw [norm_toEuclideanCLM_symm]; exact norm_sharpProj_le_one R.v_d w₂
  have hH1 : ‖H1‖ ≤ R.γ_max := by rw [norm_toEuclideanCLM_symm]; exact R.norm_hessianOp_le hw1
  have hH2 : ‖H2‖ ≤ R.γ_max := by rw [norm_toEuclideanCLM_symm]; exact R.norm_hessianOp_le hw2
  have hdP_le : ‖P_s2 - P_s1‖ ≤ η * R.γ * R.κ := by
    rw [← map_sub, norm_toEuclideanCLM_symm]
    have hseg' : segment ℝ w₂ w₁ ⊆ R.U := by rwa [segment_symm]
    have h1 := norm_sharpProj_sub_le_of_segment' R hseg'
    have hbd : (R.γ * R.κ / R.g_max) * ‖w₂ - w₁‖ ≤ η * R.γ * R.κ :=
      (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by
        field_simp [R.g_max_pos.ne'])
    exact h1.trans hbd
  have hdH_le : ‖H2 - H1‖ ≤ (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by
    rw [← map_sub, norm_toEuclideanCLM_symm]
    have h1 := norm_hessianOp_sub_le_of_segment R hseg
    have hbd : (R.κ * R.γ ^ 2 / (2 * R.g_max)) * ‖w₂ - w₁‖ ≤ (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ :=
      (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by
        field_simp [R.g_max_pos.ne'])
    exact h1.trans hbd
  have hdS_eq : P_s2 * H2 * P_s2 - P_s1 * H1 * P_s1 =
      (P_s2 - P_s1) * H2 * P_s2 + P_s1 * (H2 - H1) * P_s2 + P_s1 * H1 * (P_s2 - P_s1) := by
    simp only [sub_mul, mul_sub]; abel
  have hdS_le : ‖P_s2 * H2 * P_s2 - P_s1 * H1 * P_s1‖ ≤
      2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by
    rw [hdS_eq]
    have ht1 : ‖(P_s2 - P_s1) * H2 * P_s2‖ ≤ η * R.γ * R.κ * R.γ_max := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
      calc ‖P_s2 - P_s1‖ * ‖H2‖ * ‖P_s2‖
          ≤ (η * R.γ * R.κ) * R.γ_max * 1 := by gcongr
        _ = η * R.γ * R.κ * R.γ_max := by ring
    have ht2 : ‖P_s1 * (H2 - H1) * P_s2‖ ≤ (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
      calc ‖P_s1‖ * ‖H2 - H1‖ * ‖P_s2‖
          ≤ 1 * ((1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ) * 1 := by gcongr
        _ = (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by ring
    have ht3 : ‖P_s1 * H1 * (P_s2 - P_s1)‖ ≤ R.γ_max * (η * R.γ * R.κ) := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_
      calc ‖P_s1‖ * ‖H1‖ * ‖P_s2 - P_s1‖
          ≤ 1 * R.γ_max * (η * R.γ * R.κ) := by gcongr
        _ = R.γ_max * (η * R.γ * R.κ) := by ring
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  rw [sharpStepTMatrix_sub_eq_decomp]
  refine (norm_add_le _ _).trans ?_
  have hleft := (blockTwoMat_left_norm_le hβ0.le hβ1.le (P_s2 - P_s1)).trans
    (mul_le_mul_of_nonneg_left hdP_le zero_le_two)
  rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
  have hright := mul_le_mul_of_nonneg_left
    ((blockTwoMat_right_norm_le hβ0.le hβ1.le _).trans hdS_le) hη_pos.le
  have hlin : 2 * (η * R.γ * R.κ) +
      η * (2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ) =
      (η * R.γ) * (2 + 2 * (η * R.γ_max) + (1 / 2 : ℝ) * (η * R.γ)) * R.κ := by ring
  have hfac1 : η * R.γ ≤ 2 * (1 + β) / (1 - β) := hη_γ
  have hfac2 : 2 + 2 * (η * R.γ_max) + (1 / 2 : ℝ) * (η * R.γ) ≤ 2 + 5 * (1 + β) / (1 - β) := by
    have h5 : 5 * (1 + β) / (1 - β) =
        2 * (2 * (1 + β) / (1 - β)) + (1 / 2) * (2 * (1 + β) / (1 - β)) := by
      ring
    linarith [hη_gmax, hη_γ, h5]
  have hfac1_nn : 0 ≤ η * R.γ := mul_nonneg hη_pos.le R.γ_pos.le
  have hfac2_nn : 0 ≤ 2 + 2 * (η * R.γ_max) + (1 / 2 : ℝ) * (η * R.γ) := by positivity
  calc ‖blockTwoMat (β • (P_s2 - P_s1)) ((1 - β) • (P_s2 - P_s1)) 0 (P_s2 - P_s1)‖ +
        η * ‖blockTwoMat 0 0 (-β • (P_s2 * H2 * P_s2 - P_s1 * H1 * P_s1))
          (-(1 - β) • (P_s2 * H2 * P_s2 - P_s1 * H1 * P_s1))‖
      ≤ (η * R.γ) * (2 + 2 * (η * R.γ_max) + (1 / 2 : ℝ) * (η * R.γ)) * R.κ := by linarith
    _ ≤ (2 * (1 + β) / (1 - β)) * (2 + 5 * (1 + β) / (1 - β)) * R.κ := by gcongr

private lemma l2_opNorm_le_of_isHermitian_quad {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ v : Euc n, |⟪v, M.toEuclideanLin v⟫| ≤ C * ‖v‖ ^ 2) :
    ‖M‖ ≤ C := by
  rw [hM.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hC]
  intro i
  set b := hM.eigenvectorBasis
  let v : Euc n := b i
  have hv_norm : ‖v‖ = 1 := b.orthonormal.norm_eq_one i
  have hv_eig : M.toEuclideanLin v = (hM.eigenvalues i) • v := by
    have hm := hM.mulVec_eigenvectorBasis i
    ext j
    simpa [Matrix.toLpLin_apply] using congrFun hm j
  have hq := hquad v
  rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    mul_one] at hq
  exact hq

private lemma steinSeries_l2_opNorm_le {n : ℕ} {T P X : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsSchurStable) (hP : P = Matrix.steinSeries T 1) (hX : X.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hX_norm : ‖X‖ ≤ C) :
    ‖Matrix.steinSeries T X‖ ≤ C * ‖P‖ := by
  have hP_pos : 0 ≤ ‖P‖ := norm_nonneg P
  refine l2_opNorm_le_of_isHermitian_quad (hT.isSymm_steinSeries hX) (mul_nonneg hC hP_pos)
    fun v ↦ ?_
  let φ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ({ toFun := fun A ↦ ⟪v, A.toEuclideanLin v⟫
       map_add' := fun A B ↦ by simp [map_add, inner_add_right]
       map_smul' := fun c A ↦ by simp [map_smul, inner_smul_right] } :
       Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hφ_apply (A : Matrix (Fin n) (Fin n) ℝ) : φ A = ⟪v, A.toEuclideanLin v⟫ := rfl
  have hhasX : HasSum (fun j : ℕ ↦ ⟪v, ((Tᵀ ^ j) * X * (T ^ j)).toEuclideanLin v⟫)
      ⟪v, (Matrix.steinSeries T X).toEuclideanLin v⟫ := by
    simpa only [hφ_apply] using (φ.hasSum (hT.hasSum_steinSeries X))
  have hhas1 : HasSum (fun j : ℕ ↦ C * ⟪v, ((Tᵀ ^ j) * 1 * (T ^ j)).toEuclideanLin v⟫)
      (C * ⟪v, (Matrix.steinSeries T 1).toEuclideanLin v⟫) := by
    simpa only [hφ_apply] using ((φ.hasSum (hT.hasSum_steinSeries 1)).mul_left C)
  have hterm : ∀ j : ℕ, ‖⟪v, ((Tᵀ ^ j) * X * (T ^ j)).toEuclideanLin v⟫‖ ≤
      C * ⟪v, ((Tᵀ ^ j) * 1 * (T ^ j)).toEuclideanLin v⟫ := fun j ↦ by
    have hid (A : Matrix (Fin n) (Fin n) ℝ) :
        ⟪v, ((Tᵀ ^ j) * A * (T ^ j)).toEuclideanLin v⟫ =
          ⟪(T ^ j).toEuclideanLin v, A.toEuclideanLin ((T ^ j).toEuclideanLin v)⟫ := by
      have h := (T ^ j).inner_toEuclideanLin_toEuclideanLin A v
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow] at h
      exact h.symm
    rw [hid X, hid 1, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs]
    set u := (T ^ j).toEuclideanLin v
    have h1 := abs_real_inner_le_norm u (X.toEuclideanLin u)
    have h2 := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
      LinearMap.toContinuousLinearMap X).le_opNorm u
    rw [← Matrix.l2_opNorm_def] at h2
    calc |⟪u, X.toEuclideanLin u⟫|
        ≤ ‖u‖ * ‖X.toEuclideanLin u‖ := h1
      _ ≤ ‖u‖ * (‖X‖ * ‖u‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖X‖ * ‖u‖ ^ 2 := by ring
      _ ≤ C * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hX_norm (sq_nonneg _)
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖⟪v, ((Tᵀ ^ j) * X * (T ^ j)).toEuclideanLin v⟫‖) :=
    Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) hterm hhas1.summable
  have hle_sum : ‖⟪v, (Matrix.steinSeries T X).toEuclideanLin v⟫‖ ≤
      C * ⟪v, (Matrix.steinSeries T 1).toEuclideanLin v⟫ := by
    rw [← hhasX.tsum_eq, ← hhas1.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum hterm hhas1.summable)
  rw [Real.norm_eq_abs] at hle_sum
  have hP_cs : ⟪v, P.toEuclideanLin v⟫ ≤ ‖P‖ * ‖v‖ ^ 2 := by
    have h1 := real_inner_le_norm v (P.toEuclideanLin v)
    have h2 := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans
      LinearMap.toContinuousLinearMap P).le_opNorm v
    rw [← Matrix.l2_opNorm_def] at h2
    calc ⟪v, P.toEuclideanLin v⟫
        ≤ ‖v‖ * ‖P.toEuclideanLin v‖ := h1
      _ ≤ ‖v‖ * (‖P‖ * ‖v‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ‖P‖ * ‖v‖ ^ 2 := by ring
  rw [← hP] at hle_sum
  exact hle_sum.trans ((mul_le_mul_of_nonneg_left hP_cs hC).trans_eq (mul_assoc _ _ _).symm)

/-- Perturbation bound `‖tildePMatrix R β η w₂ - tildePMatrix R β η w₁‖ ≤ paramA β * R.κ ^ (3/4)`
(`tex/appendix/momentum_lemmas.tex:1058-1259`). -/
theorem tildePMatrix_sub_norm_le {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hseg : segment ℝ w₁ w₂ ⊆ R.U)
    (hdist : ‖w₂ - w₁‖ ≤ η * R.g_max) :
    ‖tildePMatrix R β η w₂ - tildePMatrix R β η w₁‖ ≤ paramA β * R.κ ^ (3 / 4 : ℝ) := by
  have hw1 : w₁ ∈ R.U := hseg (left_mem_segment ℝ w₁ w₂)
  have hw2 : w₂ ∈ R.U := hseg (right_mem_segment ℝ w₁ w₂)
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw1
  have hκ1 := R.κ_le_one hw1
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have h1pb : 0 < 1 + β := by linarith
  obtain ⟨hstein1, _, _⟩ := sharpStepTMatrix_stein_and_schur R hβ0 hβ1 hη hw1
  obtain ⟨hstein2, hschur2, hser2⟩ := sharpStepTMatrix_stein_and_schur R hβ0 hβ1 hη hw2
  let T1 := sharpStepTMatrix R β η w₁; let T2 := sharpStepTMatrix R β η w₂
  let P1 := tildePMatrix R β η w₁; let P2 := tildePMatrix R β η w₂
  let dT := T2 - T1
  have hdstein : Matrix.steinLinearMap T2 (P2 - P1) = T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1 := by
    rw [map_sub, hstein2, Matrix.steinLinearMap_apply]
    have h1 := hstein1
    rw [Matrix.steinLinearMap_apply] at h1
    calc (1 : Matrix _ _ ℝ) - (P1 - T2ᵀ * P1 * T2)
        = (P1 - T1ᵀ * P1 * T1) - (P1 - T2ᵀ * P1 * T2) := by rw [← h1]
      _ = T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1 := by abel
  have hPdiff_eq : P2 - P1 = Matrix.steinSeries T2 (T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1) :=
    hschur2.eq_steinSeries_of_steinLinearMap_eq hdstein
  have hX_eq : T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1 = T1ᵀ * P1 * dT + dTᵀ * P1 * T1 + dTᵀ * P1 * dT := by
    have hT2 : T2 = T1 + dT := by simp [dT]
    rw [hT2, Matrix.transpose_add]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hX_herm : (T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1).IsHermitian := by
    rw [← hdstein]
    exact Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_steinLinearMap T2
      ((tildePMatrix_isSymm R hβ0 hβ1 hη hw2).isSymm.sub
        (tildePMatrix_isSymm R hβ0 hβ1 hη hw1).isSymm))
  let CP := 16 / (1 - β) ^ 3 + 6
  let Rβ := 2 * (1 + β) / (1 - β)
  let CT := 2 + Rβ
  let CΔ := Rβ * (2 + (5 / 2 : ℝ) * Rβ)
  have hP1_le : ‖P1‖ ≤ CP * R.κ ^ (-(1 / 8 : ℝ)) :=
    (tildePMatrix_properties R hβ0 hβ1 hη hw1).2.2
  have hP2_le : ‖P2‖ ≤ CP * R.κ ^ (-(1 / 8 : ℝ)) :=
    (tildePMatrix_properties R hβ0 hβ1 hη hw2).2.2
  have hT1_le : ‖T1‖ ≤ CT := l2_opNorm_sharpStepTMatrix_le R hβ0 hβ1 hη hw1
  have hdT_le : ‖dT‖ ≤ CΔ * R.κ := by
    simpa [CΔ, Rβ, show 2 + 5 * (1 + β) / (1 - β) = 2 + (5 / 2 : ℝ) * (2 * (1 + β) / (1 - β)) by
      ring] using stepTOp_diff_norm_le R hβ0 hβ1 hη hseg hdist
  have hT1t_le : ‖T1ᵀ‖ ≤ CT := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hdTt_le : ‖dTᵀ‖ ≤ CΔ * R.κ := by
    rwa [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have hP1_nn : 0 ≤ CP * R.κ ^ (-(1 / 8 : ℝ)) := (norm_nonneg P1).trans hP1_le
  have hCT_nn : 0 ≤ CT := (norm_nonneg T1).trans hT1_le
  have hCΔ_nn : 0 ≤ CΔ * R.κ := (norm_nonneg dT).trans hdT_le
  have hX_norm : ‖T2ᵀ * P1 * T2 - T1ᵀ * P1 * T1‖ ≤
      CP * R.κ ^ (-(1 / 8 : ℝ)) * (2 * CT * (CΔ * R.κ) + (CΔ * R.κ) ^ 2) := by
    rw [hX_eq]
    have ht1 : ‖T1ᵀ * P1 * dT‖ ≤ CT * (CP * R.κ ^ (-(1 / 8 : ℝ))) * (CΔ * R.κ) :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (Matrix.l2_opNorm_mul _ _ |>.trans (mul_le_mul hT1t_le hP1_le
          (norm_nonneg _) hCT_nn)) hdT_le (norm_nonneg _) (mul_nonneg hCT_nn hP1_nn))
    have ht2 : ‖dTᵀ * P1 * T1‖ ≤ (CΔ * R.κ) * (CP * R.κ ^ (-(1 / 8 : ℝ))) * CT :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (Matrix.l2_opNorm_mul _ _ |>.trans (mul_le_mul hdTt_le hP1_le
          (norm_nonneg _) hCΔ_nn)) hT1_le (norm_nonneg _) (mul_nonneg hCΔ_nn hP1_nn))
    have ht3 : ‖dTᵀ * P1 * dT‖ ≤ (CΔ * R.κ) * (CP * R.κ ^ (-(1 / 8 : ℝ))) * (CΔ * R.κ) :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (Matrix.l2_opNorm_mul _ _ |>.trans (mul_le_mul hdTt_le hP1_le
          (norm_nonneg _) hCΔ_nn)) hdT_le (norm_nonneg _) (mul_nonneg hCΔ_nn hP1_nn))
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hser_le := steinSeries_l2_opNorm_le hschur2 hser2 hX_herm
    (by positivity : 0 ≤ CP * R.κ ^ (-(1 / 8 : ℝ)) * (2 * CT * (CΔ * R.κ) + (CΔ * R.κ) ^ 2))
    hX_norm
  rw [← hPdiff_eq] at hser_le
  have hk_sq : R.κ ^ (-(1 / 8 : ℝ)) * R.κ ^ (-(1 / 8 : ℝ)) = R.κ ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hκ0]; norm_num
  have hk34 : R.κ ^ (-(1 / 4 : ℝ)) * R.κ = R.κ ^ (3 / 4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one R.κ]
    rw [← Real.rpow_add hκ0]; norm_num
  have hk2_le : R.κ ^ 2 ≤ R.κ := by nlinarith
  have hA_eq : CP ^ 2 * (2 * CT * CΔ + CΔ ^ 2) = paramA β := by
    dsimp only [CP, CT, CΔ, Rβ]; rw [paramA_def]; field_simp [h1mb.ne']; ring
  have hCΔ2_nn : 0 ≤ CΔ ^ 2 := sq_nonneg _
  have h2CTCΔ_nn : 0 ≤ 2 * CT * CΔ := by dsimp [CT, CΔ, Rβ]; positivity
  calc ‖P2 - P1‖
      ≤ (CP * R.κ ^ (-(1 / 8 : ℝ)) * (2 * CT * (CΔ * R.κ) + (CΔ * R.κ) ^ 2)) * ‖P2‖ := hser_le
    _ ≤ (CP * R.κ ^ (-(1 / 8 : ℝ)) * (2 * CT * (CΔ * R.κ) + (CΔ * R.κ) ^ 2)) *
          (CP * R.κ ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hP2_le (by positivity)
    _ = CP ^ 2 * (R.κ ^ (-(1 / 8 : ℝ)) * R.κ ^ (-(1 / 8 : ℝ))) *
          (2 * CT * CΔ * R.κ + CΔ ^ 2 * R.κ ^ 2) := by ring
    _ ≤ CP ^ 2 * R.κ ^ (-(1 / 4 : ℝ)) * (2 * CT * CΔ * R.κ + CΔ ^ 2 * R.κ) := by
        rw [hk_sq]; gcongr
    _ = (CP ^ 2 * (2 * CT * CΔ + CΔ ^ 2)) * (R.κ ^ (-(1 / 4 : ℝ)) * R.κ) := by ring
    _ = paramA β * R.κ ^ (3 / 4 : ℝ) := by rw [hA_eq, hk34]

private lemma sharpWeightedVec_change_le {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    {w₁ w₂ : Euc d} (hseg : segment ℝ w₁ w₂ ⊆ R.U) (hdist : ‖w₂ - w₁‖ ≤ η * R.g_max)
    (z : Euc (2 * d)) :
    ‖sharpWeightedVec R β η w₂ z‖ ≤
      (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) * ‖sharpWeightedVec R β η w₁ z‖ := by
  have hw1 : w₁ ∈ R.U := hseg (left_mem_segment ℝ w₁ w₂)
  have hw2 : w₂ ∈ R.U := hseg (right_mem_segment ℝ w₁ w₂)
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw1
  have hκ1 := R.κ_le_one hw1
  have hA_nn : 0 ≤ paramA β := (paramA_pos hβ0 hβ1).le
  have hk_mono : R.κ ^ (3 / 4 : ℝ) ≤ R.κ ^ (3 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hκ0 hκ1 (by norm_num)
  have hP_diff := tildePMatrix_sub_norm_le R hβ0 hβ1 hη hseg hdist
  have h_nn : 0 ≤ (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) * ‖sharpWeightedVec R β η w₁ z‖ := by
    positivity
  refine le_of_sq_le_sq ?_ h_nn
  rw [norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw2 z, mul_pow,
    norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw1 z]
  have hz_le : ‖z‖ ^ 2 ≤ ⟪z, (tildePMatrix R β η w₁).toEuclideanLin z⟫ := by
    have h := pow_le_pow_left₀ (norm_nonneg z) (norm_le_norm_sharpWeightedVec R hβ0 hβ1 hη hw1 z) 2
    rwa [norm_sharpWeightedVec_sq R hβ0 hβ1 hη hw1 z] at h
  have hquad_diff : ⟪z, (tildePMatrix R β η w₂).toEuclideanLin z⟫ -
      ⟪z, (tildePMatrix R β η w₁).toEuclideanLin z⟫ ≤
      (paramA β * R.κ ^ (3 / 4 : ℝ)) * ‖z‖ ^ 2 := by
    have heq : ⟪z, (tildePMatrix R β η w₂).toEuclideanLin z⟫ -
        ⟪z, (tildePMatrix R β η w₁).toEuclideanLin z⟫ =
        ⟪z, (tildePMatrix R β η w₂ - tildePMatrix R β η w₁).toEuclideanLin z⟫ := by
      rw [← inner_sub_right, map_sub, LinearMap.sub_apply]
    rw [heq]
    have hcs := real_inner_le_norm z
      ((tildePMatrix R β η w₂ - tildePMatrix R β η w₁).toEuclideanLin z)
    have hop := ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
      (tildePMatrix R β η w₂ - tildePMatrix R β η w₁)).le_opNorm z
    rw [← Matrix.l2_opNorm_def] at hop
    calc ⟪z, (tildePMatrix R β η w₂ - tildePMatrix R β η w₁).toEuclideanLin z⟫
        ≤ ‖z‖ * ‖(tildePMatrix R β η w₂ - tildePMatrix R β η w₁).toEuclideanLin z‖ := hcs
      _ ≤ ‖z‖ * (‖tildePMatrix R β η w₂ - tildePMatrix R β η w₁‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖tildePMatrix R β η w₂ - tildePMatrix R β η w₁‖ * ‖z‖ ^ 2 := by ring
      _ ≤ (paramA β * R.κ ^ (3 / 4 : ℝ)) * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hP_diff (sq_nonneg _)
  let ε := paramA β * R.κ ^ (3 / 16 : ℝ)
  have hε_nn : 0 ≤ ε := by positivity
  have hstep : paramA β * R.κ ^ (3 / 4 : ℝ) * ‖z‖ ^ 2 ≤
      ε * ⟪z, (tildePMatrix R β η w₁).toEuclideanLin z⟫ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hk_mono hA_nn) hz_le (sq_nonneg _) hε_nn
  have hquad1_nn : 0 ≤ ⟪z, (tildePMatrix R β η w₁).toEuclideanLin z⟫ :=
    (sq_nonneg ‖z‖).trans hz_le
  have h1e : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith only [hε_nn, sq_nonneg ε]
  nlinarith only [h1e, hquad1_nn, hstep, hquad_diff]

/-! ### 3. One-Step Error Decomposition and `lem: sharp direction` -/

private lemma sharpStepTMatrix_apply_sharpStateVec {d : ℕ} (R : RiverValleyLandscape d)
    {β η : ℝ} (w m : Euc d) :
    let P_s := sharpProj R.v_d w
    let m' := β • m + (1 - β) • gradient R.L w
    (sharpStepTMatrix R β η w).toEuclideanLin (sharpStateVec R w m) =
      stackVec (P_s m')
        (P_s (gradient R.L w) - η • P_s (hessianOp R.L w (P_s m'))) := by
  intro P_s m'
  have hP_act (v : Euc d) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)).toEuclideanLin v =
        sharpProj R.v_d w v := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact congrArg (· v) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _)
  have hS_act (v : Euc d) :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (hessianOp R.L w) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (sharpProj R.v_d w)).toEuclideanLin v =
        sharpProj R.v_d w (hessianOp R.L w (sharpProj R.v_d w v)) := by
    rw [Matrix.toLpLin_mul 2 2 2, Matrix.toLpLin_mul 2 2 2]
    simp only [LinearMap.comp_apply, ← Matrix.toEuclideanCLM_apply, StarAlgEquiv.apply_symm_apply]
  have hidem (v : Euc d) : sharpProj R.v_d w (sharpProj R.v_d w v) = sharpProj R.v_d w v :=
    DFunLike.congr_fun (sharpProj_comp_sharpProj R.v_d w) v
  rw [sharpStateVec, sharpStepTMatrix_def, blockTwoMat_mul_toEuclideanLin]
  congr 1
  · simp only [map_smul, LinearMap.smul_apply, hP_act, hidem]
    dsimp only [P_s, m']
    simp only [map_add, map_smul]
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hP_act, hS_act, hidem]
    dsimp only [P_s, m']
    simp only [map_add, map_smul]
    module

private lemma sharpProj_grad_next_decomp {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : Euc d) (k : ℕ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_next := gdmW R.L η β w₀ 0 (k + 1)
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    let ψ : ℝ → Euc d := fun τ ↦
      sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)) +
        τ • (η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next)))
    sharpProj R.v_d w_next (gradient R.L w_next) -
        (sharpProj R.v_d w_k (gradient R.L w_k) -
          η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))) =
      ψ 1 - ψ 0 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ
          (-η • ((sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
              (hessianOp R.L (gdmInterp R.L η β w₀ 0 k τ)
                (sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) m_next)) -
              sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))) +
            fderiv ℝ (sharpProj R.v_d) (gdmInterp R.L η β w₀ 0 k τ) m_next
              (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)))) τ := by
  intro w_k w_next m_next ψ
  have heq : sharpProj R.v_d w_next (gradient R.L w_next) -
      (sharpProj R.v_d w_k (gradient R.L w_k) -
        η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))) =
      ψ 1 - ψ 0 := by
    dsimp [ψ]
    rw [gdmInterp_one, gdmInterp_zero, zero_smul, add_zero, one_smul]
    abel
  refine ⟨heq, fun τ hτ ↦ ?_⟩
  let z := fun s : ℝ ↦ gdmInterp R.L η β w₀ 0 k s
  have hz_U : z τ ∈ R.U := hseg τ hτ
  have hz_d : HasDerivAt z (-η • m_next) τ := by
    rw [show z = fun s : ℝ ↦ w_k + s • (-η • m_next) by
      funext s; dsimp [z]; rw [gdmInterp_def]; module]
    simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const (-η • m_next)).const_add w_k
  have hPs_d : HasDerivAt (fun s ↦ sharpProj R.v_d (z s))
      (fderiv ℝ (sharpProj R.v_d) (z τ) (-η • m_next)) τ :=
    (R.differentiableAt_sharpProj hz_U).hasFDerivAt.comp_hasDerivAt τ hz_d
  have hgrad_d : HasDerivAt (fun s ↦ gradient R.L (z s))
      (hessianOp R.L (z τ) (-η • m_next)) τ := by
    have hg : DifferentiableAt ℝ (gradient R.L) (z τ) :=
      (gradient_contDiff_two R).differentiable (by norm_num) (z τ)
    rw [hessianOp_def]
    exact hg.hasFDerivAt.comp_hasDerivAt τ hz_d
  have hprod : HasDerivAt (fun s ↦ sharpProj R.v_d (z s) (gradient R.L (z s)))
      (sharpProj R.v_d (z τ) (hessianOp R.L (z τ) (-η • m_next)) +
        fderiv ℝ (sharpProj R.v_d) (z τ) (-η • m_next) (gradient R.L (z τ))) τ :=
    (hPs_d.clm_apply hgrad_d).congr_deriv (add_comm _ _)
  have hlin : HasDerivAt
      (fun s : ℝ ↦ s • (η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))))
      (η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))) τ := by
    simpa using (hasDerivAt_id' τ).smul_const
      (η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next)))
  refine (hprod.add hlin).congr_deriv ?_
  have hsplit_m : sharpProj R.v_d (z τ) (hessianOp R.L (z τ) m_next) =
      sharpProj R.v_d (z τ) (hessianOp R.L (z τ) (sharpProj R.v_d (z τ) m_next)) := by
    conv_lhs => rw [← flatProj_add_sharpProj R.v_d (z τ) m_next, map_add, map_add]
    have hf0 : sharpProj R.v_d (z τ) (hessianOp R.L (z τ) (flatProj R.v_d (z τ) m_next)) = 0 :=
      DFunLike.congr_fun (R.sharpProj_comp_hessianOp_comp_flatProj hz_U) m_next
    rw [hf0, zero_add]
  simp only [map_smul, smul_apply, hsplit_m]
  module

private lemma sharpProj_grad_next_mvt_le {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : Euc d) (k : ℕ) (hη_pos : 0 < η)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 k s ∈ R.U)
    (hm_next : ‖gdmM R.L η β w₀ 0 (k + 1)‖ ≤ R.g_max)
    (hgrad_seg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient R.L (gdmInterp R.L η β w₀ 0 k τ)‖ ≤ R.g_max) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_next := gdmW R.L η β w₀ 0 (k + 1)
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    ‖sharpProj R.v_d w_next (gradient R.L w_next) -
        (sharpProj R.v_d w_k (gradient R.L w_k) -
          η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next)))‖ ≤
      η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) * ‖m_next‖ := by
  intro w_k w_next m_next
  have := R.γ_pos; have := R.κ_nonneg; have := R.g_max_pos; have := R.γ_max_nonneg
  have hw_k : w_k ∈ R.U := by simpa [w_k] using hseg 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hψ_eq, hψ_deriv⟩ := sharpProj_grad_next_decomp R w₀ k hseg
  have hψ_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖-η • ((sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ)
          (hessianOp R.L (gdmInterp R.L η β w₀ 0 k τ)
            (sharpProj R.v_d (gdmInterp R.L η β w₀ 0 k τ) m_next)) -
          sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next))) +
        fderiv ℝ (sharpProj R.v_d) (gdmInterp R.L η β w₀ 0 k τ) m_next
          (gradient R.L (gdmInterp R.L η β w₀ 0 k τ)))‖ ≤
      η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) * ‖m_next‖ := by
    intro τ hτ
    set wτ := gdmInterp R.L η β w₀ 0 k τ
    have hwτ : wτ ∈ R.U := hseg τ hτ
    have hP_ch : ‖sharpProj R.v_d wτ - sharpProj R.v_d w_k‖ ≤ η * R.γ * R.κ := by
      simpa [wτ, w_k, gdmInterp_zero] using (lem_change_sharp R η β w₀ k hη_pos.le hseg
        hm_next hτ ⟨le_rfl, zero_le_one⟩).1
    have hseg_τ : segment ℝ w_k wτ ⊆ R.U := by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      have hx : a • w_k + b • wτ = gdmInterp R.L η β w₀ 0 k (b * τ) := by
        have ha' : a = 1 - b := by linarith
        dsimp only [w_k, wτ]
        rw [gdmInterp_def, gdmInterp_def, ha']
        module
      rw [hx]
      exact hseg (b * τ) ⟨mul_nonneg hb hτ.1, by nlinarith [hτ.2]⟩
    have hdist_τ : ‖wτ - w_k‖ ≤ η * R.g_max := by
      have hdiff : wτ - w_k = (-(τ * η)) • m_next := by
        simp only [wτ, w_k, gdmInterp_def]; module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hτ.1,
        abs_of_pos hη_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hτ.2 hη_pos.le |>.trans_eq (one_mul η))
        hm_next (norm_nonneg _) hη_pos.le
    have hH_ch : ‖hessianOp R.L wτ - hessianOp R.L w_k‖ ≤ (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ :=
      (norm_hessianOp_sub_le_of_segment R hseg_τ).trans
        ((mul_le_mul_of_nonneg_left hdist_τ (by positivity)).trans_eq (by
          field_simp [R.g_max_pos.ne']))
    have h_op : ‖(sharpProj R.v_d wτ).comp ((hessianOp R.L wτ).comp (sharpProj R.v_d wτ)) -
        (sharpProj R.v_d w_k).comp ((hessianOp R.L w_k).comp (sharpProj R.v_d w_k))‖ ≤
        2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ := by
      have hdecomp : (sharpProj R.v_d wτ).comp ((hessianOp R.L wτ).comp (sharpProj R.v_d wτ)) -
          (sharpProj R.v_d w_k).comp ((hessianOp R.L w_k).comp (sharpProj R.v_d w_k)) =
          (sharpProj R.v_d wτ - sharpProj R.v_d w_k).comp
            ((hessianOp R.L wτ).comp (sharpProj R.v_d wτ)) +
          (sharpProj R.v_d w_k).comp
            ((hessianOp R.L wτ - hessianOp R.L w_k).comp (sharpProj R.v_d wτ)) +
          (sharpProj R.v_d w_k).comp
            ((hessianOp R.L w_k).comp (sharpProj R.v_d wτ - sharpProj R.v_d w_k)) := by
        ext v; simp
      rw [hdecomp]
      have hP1 := norm_sharpProj_le_one R.v_d w_k; have hP2 := norm_sharpProj_le_one R.v_d wτ
      have hH1 := R.norm_hessianOp_le hw_k; have hH2 := R.norm_hessianOp_le hwτ
      have ht1 : ‖(sharpProj R.v_d wτ - sharpProj R.v_d w_k).comp
          ((hessianOp R.L wτ).comp (sharpProj R.v_d wτ))‖ ≤ η * R.γ * R.κ * R.γ_max :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP_ch ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH2 hP2 (norm_nonneg _) R.γ_max_nonneg))
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht2 : ‖(sharpProj R.v_d w_k).comp
          ((hessianOp R.L wτ - hessianOp R.L w_k).comp (sharpProj R.v_d wτ))‖ ≤
          (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH_ch hP2 (norm_nonneg _) (by positivity)))
            (norm_nonneg _) zero_le_one)).trans_eq (by ring)
      have ht3 : ‖(sharpProj R.v_d w_k).comp
          ((hessianOp R.L w_k).comp (sharpProj R.v_d wτ - sharpProj R.v_d w_k))‖ ≤
          η * R.γ * R.κ * R.γ_max :=
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hP1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hH1 hP_ch (norm_nonneg _) R.γ_max_nonneg))
            (norm_nonneg _) zero_le_one)).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    have hspin : ‖fderiv ℝ (sharpProj R.v_d) wτ m_next (gradient R.L wτ)‖ ≤
        R.γ * R.κ * ‖m_next‖ := by
      have h1 := (ContinuousLinearMap.le_opNorm _ (gradient R.L wτ)).trans
        (mul_le_mul (lem_river_spinning R hwτ m_next).1 (hgrad_seg τ hτ) (norm_nonneg _)
          (by positivity))
      exact h1.trans_eq (by field_simp [R.g_max_pos.ne'])
    rw [norm_smul, Real.norm_of_nonpos (neg_lt_zero.mpr hη_pos).le, neg_neg]
    have hdiff_m := (ContinuousLinearMap.le_opNorm _ m_next).trans
      (mul_le_mul_of_nonneg_right h_op (norm_nonneg _))
    have htri' : ‖sharpProj R.v_d wτ (hessianOp R.L wτ (sharpProj R.v_d wτ m_next)) -
        sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next)) +
        fderiv ℝ (sharpProj R.v_d) wτ m_next (gradient R.L wτ)‖ ≤
        (2 * η * R.γ * R.γ_max * R.κ + (1 / 2 : ℝ) * η * R.γ ^ 2 * R.κ + R.γ * R.κ) *
          ‖m_next‖ :=
      (norm_add_le _ _).trans (add_le_add hdiff_m hspin |>.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left htri' hη_pos.le).trans_eq (by ring)
  rw [hψ_eq]
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun τ hτ ↦ (hψ_deriv τ hτ).differentiableAt)
    (fun τ hτ ↦ by rw [(hψ_deriv τ hτ).deriv]; exact hψ_bd τ hτ)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [Real.norm_eq_abs] using hmvt

/-- Analysis of the sharp directions (`lem: sharp direction`,
`tex/appendix/momentum_lemmas.tex:757-798`). -/
theorem lem_sharp_direction {d : ℕ} (R : RiverValleyLandscape d)
    {η β : ℝ} (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ intervalI1 β R.γ_max R.κ)
    (hseg : ∀ j ≤ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, gdmInterp R.L η β w₀ 0 j s ∈ R.U)
    (hgrad : ∀ j ≤ k, ‖gradient R.L (gdmW R.L η β w₀ 0 j)‖ ≤ R.g_max)
    (hgrad_seg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖gradient R.L (gdmInterp R.L η β w₀ 0 k τ)‖ ≤ R.g_max) :
    let w_k := gdmW R.L η β w₀ 0 k
    let w_next := gdmW R.L η β w₀ 0 (k + 1)
    let w_prev := gdmW R.L η β w₀ 0 (k - 1)
    let m_k := gdmM R.L η β w₀ 0 k
    let m_next := gdmM R.L η β w₀ 0 (k + 1)
    let lam : Fin (d - 1) → ℝ := fun i ↦
      hessianEigenvalue R.L R.L_contDiff_two w_k ⟨i.1, by have := R.hd; omega⟩
    let qbar : ℝ := qBar R.hd β η lam
    ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
      (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) *
        ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ +
      paramB β * R.κ ^ (15 / 16 : ℝ) * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
  intro w_k w_next w_prev m_k m_next lam qbar
  have := R.γ_pos; have := R.κ_nonneg; have := R.g_max_pos; have := R.γ_max_nonneg
  have hw_k : w_k ∈ R.U := by simpa [w_k] using hseg k le_rfl 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, _, hκ0⟩ := R.pos_of_mem_U hw_k
  obtain ⟨hη_pos, hη_gmax, _, _⟩ := intervalI_eta_γmax_le R hw_k hβ1 hη
  have hm_next : ‖m_next‖ ≤ R.g_max := lem_uniform_momentum_bound R hβ0.le hβ1 hgrad
  have hseg_prev : segment ℝ w_prev w_k ⊆ R.U := by
    by_cases hk : k = 0
    · subst hk; simp only [Nat.zero_sub, w_prev, w_k, segment_same]
      exact Set.singleton_subset_iff.mpr hw_k
    · have hkp : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      have hx : a • w_prev + b • w_k = gdmInterp R.L η β w₀ 0 (k - 1) b := by
        dsimp only [w_prev, w_k]; rw [gdmInterp_def]
        conv_lhs => arg 2; arg 2; rw [← hkp, gdmW_succ]
        have ha' : a = 1 - b := by linarith
        rw [ha']; module
      rw [hx]
      exact hseg (k - 1) (Nat.sub_le k 1) b ⟨hb, by linarith⟩
  have hdist_prev : ‖w_k - w_prev‖ ≤ η * R.g_max := by
    by_cases hk : k = 0
    · subst hk; simp only [Nat.zero_sub, w_prev, w_k, sub_self, norm_zero]
      exact mul_nonneg hη_pos.le R.g_max_pos.le
    · have hkp : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
      have hm_k : ‖m_k‖ ≤ R.g_max := by
        have h1 := lem_uniform_momentum_bound R hβ0.le hβ1
          (fun j hj ↦ hgrad j (hj.trans (Nat.sub_le k 1)))
        dsimp only [m_k]; rwa [← hkp]
      have hwk_eq : w_k = w_prev - η • m_k := by
        dsimp only [w_k, w_prev, m_k]
        conv_lhs => rw [← hkp, gdmW_succ]
        rw [hkp]
      rw [hwk_eq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
      exact mul_le_mul_of_nonneg_left hm_k hη_pos.le
  let E1 : Euc d := (sharpProj R.v_d w_next - sharpProj R.v_d w_k) m_next
  let E2 : Euc d := sharpProj R.v_d w_next (gradient R.L w_next) -
    (sharpProj R.v_d w_k (gradient R.L w_k) -
      η • sharpProj R.v_d w_k (hessianOp R.L w_k (sharpProj R.v_d w_k m_next)))
  let E : Euc (2 * d) := stackVec E1 E2
  have hstate_eq : sharpStateVec R w_next m_next =
      (sharpStepTMatrix R β η w_k).toEuclideanLin (sharpStateVec R w_k m_k) + E := by
    have hm_eq : m_next = β • m_k + (1 - β) • gradient R.L w_k := gdmM_succ _ _ _ _ _ _
    rw [sharpStepTMatrix_apply_sharpStateVec R w_k m_k, ← hm_eq]
    dsimp only [sharpStateVec, E, E1, E2]
    ext i
    simp only [PiLp.add_apply, stackVec_apply]
    cases finTwoMulEquivSum d i <;> simp
  have htri : ‖sharpWeightedVec R β η w_k (sharpStateVec R w_next m_next)‖ ≤
      ‖sharpWeightedVec R β η w_k
        ((sharpStepTMatrix R β η w_k).toEuclideanLin (sharpStateVec R w_k m_k))‖ +
      ‖sharpWeightedVec R β η w_k E‖ := by
    rw [hstate_eq, sharpWeightedVec, map_add, map_add]
    exact norm_add_le _ _
  have hcontr : ‖sharpWeightedVec R β η w_k
      ((sharpStepTMatrix R β η w_k).toEuclideanLin (sharpStateVec R w_k m_k))‖ ≤
      (1 - qbar / 2) * ‖sharpWeightedVec R β η w_k (sharpStateVec R w_k m_k)‖ :=
    sharpStepTMatrix_contraction R hβ0 hβ1 hη hw_k (sharpStateVec R w_k m_k)
  have hchg := sharpWeightedVec_change_le R hβ0 hβ1 hη hseg_prev hdist_prev
    (sharpStateVec R w_k m_k)
  obtain ⟨_, hx0, hx1⟩ := sharpEigenvalues_interval R hβ0 hβ1 hη hw_k
  have hqb_le := qBar_le_half R.hd hβ0 hβ1 hx0 hx1
  have hstep2 : ‖sharpWeightedVec R β η w_k
      ((sharpStepTMatrix R β η w_k).toEuclideanLin (sharpStateVec R w_k m_k))‖ ≤
      (1 - qbar / 2) * (1 + paramA β * R.κ ^ (3 / 16 : ℝ)) *
        ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖ := by
    calc ‖sharpWeightedVec R β η w_k
          ((sharpStepTMatrix R β η w_k).toEuclideanLin (sharpStateVec R w_k m_k))‖
        ≤ (1 - qbar / 2) * ‖sharpWeightedVec R β η w_k (sharpStateVec R w_k m_k)‖ := hcontr
      _ ≤ (1 - qbar / 2) * ((1 + paramA β * R.κ ^ (3 / 16 : ℝ)) *
            ‖sharpWeightedVec R β η w_prev (sharpStateVec R w_k m_k)‖) :=
          mul_le_mul_of_nonneg_left hchg (by linarith)
      _ = _ := by ring
  have hE1_bd : ‖E1‖ ≤ η * R.γ * R.κ * ‖m_next‖ := by
    have hch := (lem_change_sharp R η β w₀ k hη_pos.le (hseg k le_rfl) hm_next
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩).1
    simpa [E1, gdmInterp_one, gdmInterp_zero, w_next, w_k] using
      (ContinuousLinearMap.le_opNorm _ m_next).trans
        (mul_le_mul_of_nonneg_right hch (norm_nonneg _))
  have hE2_bd : ‖E2‖ ≤ η * R.γ * R.κ * (1 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
      ‖m_next‖ :=
    sharpProj_grad_next_mvt_le R w₀ k hη_pos (hseg k le_rfl) hm_next hgrad_seg
  have hE_norm : ‖E‖ ≤ 2 * η * R.γ * R.κ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
      ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
    have hE_sq : ‖E‖ ≤ ‖E1‖ + ‖E2‖ := by
      refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      dsimp [E]; rw [norm_stackVec_sq]; nlinarith [norm_nonneg E1, norm_nonneg E2]
    have hm_stk : ‖m_next‖ ≤ 2 * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
      rw [show m_next = β • m_k + (1 - β) • gradient R.L w_k from gdmM_succ _ _ _ _ _ _]
      refine (norm_add_le _ _).trans ?_
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, norm_stackVec_sq]
      nlinarith [sq_nonneg (‖β • m_k‖ - ‖(1 - β) • gradient R.L w_k‖)]
    have hfac_nn : 0 ≤ η * R.γ * R.κ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) := by
      positivity
    calc ‖E‖ ≤ ‖E1‖ + ‖E2‖ := hE_sq
      _ ≤ η * R.γ * R.κ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) * ‖m_next‖ := by
          linarith
      _ ≤ η * R.γ * R.κ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
            (2 * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖) :=
          mul_le_mul_of_nonneg_left hm_stk hfac_nn
      _ = _ := by ring
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have h_eta_g : η * R.γ ≤ 2 / (1 - β) := by
    have h1 : 2 * (1 + β) / (1 - β) ≤ 4 / (1 - β) :=
      div_le_div_of_nonneg_right (by linarith) h1mb.le
    have h2 : η * R.γ = (R.γ / R.γ_max) * (η * R.γ_max) := by
      have hgmax := (R.pos_of_mem_U hw_k).2.1
      field_simp [hgmax.ne']
    have h3 : R.γ / R.γ_max ≤ 1 / 200 := by
      have hgmax := (R.pos_of_mem_U hw_k).2.1
      exact (div_le_iff₀ hgmax).mpr (by linarith [R.item2_scales.2.2.2])
    calc η * R.γ = (R.γ / R.γ_max) * (η * R.γ_max) := h2
      _ ≤ (1 / 200 : ℝ) * (4 / (1 - β)) := mul_le_mul h3 (hη_gmax.le.trans h1) (by positivity)
          (by positivity)
      _ = (1 / 50 : ℝ) / (1 - β) := by ring
      _ ≤ 2 / (1 - β) := div_le_div_of_nonneg_right (by norm_num) h1mb.le
  have h_mid : 2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ ≤ 10 / (1 - β) + 1 := by
    have h1 : 2 * (1 + β) / (1 - β) ≤ 4 / (1 - β) :=
      div_le_div_of_nonneg_right (by linarith) h1mb.le
    have h1_ge : 1 ≤ 1 / (1 - β) := one_le_one_div h1mb (by linarith)
    calc 2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ
        ≤ 2 + 2 * (4 / (1 - β)) + (1 / 2 : ℝ) * (2 / (1 - β)) := by linarith [hη_gmax, h_eta_g]
      _ = 9 / (1 - β) + 2 := by ring
      _ ≤ 10 / (1 - β) + 1 := by
          linarith [show 9 / (1 - β) = 9 * (1 / (1 - β)) by ring,
            show 10 / (1 - β) = 10 * (1 / (1 - β)) by ring]
  have hstep3 : ‖sharpWeightedVec R β η w_k E‖ ≤
      paramB β * R.κ ^ (15 / 16 : ℝ) * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
    have hk_comb : R.κ ^ (-(1 / 16 : ℝ)) * R.κ = R.κ ^ (15 / 16 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one R.κ]
      rw [← Real.rpow_add hκ0]; norm_num
    have hprod : η * R.γ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) ≤
        (10 / (1 - β) + 1) * (2 / (1 - β)) :=
      (mul_le_mul h_eta_g h_mid (by positivity) (by positivity)).trans_eq (mul_comm _ _)
    refine (norm_sharpWeightedVec_le R hβ0 hβ1 hη hw_k E).trans ?_
    refine (mul_le_mul_of_nonneg_left hE_norm (by positivity)).trans ?_
    calc Real.sqrt (16 / (1 - β) ^ 3 + 6) * R.κ ^ (-(1 / 16 : ℝ)) *
          (2 * η * R.γ * R.κ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ) *
            ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖)
        = 2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) *
            (η * R.γ * (2 + 2 * η * R.γ_max + (1 / 2 : ℝ) * η * R.γ)) *
            (R.κ ^ (-(1 / 16 : ℝ)) * R.κ) *
            ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by ring
      _ ≤ 2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) * ((10 / (1 - β) + 1) * (2 / (1 - β))) *
            R.κ ^ (15 / 16 : ℝ) * ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
          rw [hk_comb]; gcongr
      _ = paramB β * R.κ ^ (15 / 16 : ℝ) *
            ‖stackVec (β • m_k) ((1 - β) • gradient R.L w_k)‖ := by
          rw [paramB_def]; ring
  exact htri.trans (add_le_add hstep2 hstep3)

end Papers.arxiv_2609_30957
