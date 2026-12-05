module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import Papers.arxiv_2609_07281.JordanSmallGainModel

import Mathlib.Topology.Instances.Matrix

/-!
# Small-Gain Matrix Limits for $X_J(\gamma)$ and $Y_J(\gamma)$

This module proves the first two small-$\gamma$ matrix limits of Lemma 5 (Appendix B,
`\eqref{eqmLx}` and `\eqref{eqmLy}`) of Xie–Zhou (`arXiv:2609.07281v1`):

1. **`tendsto_smallGain_jordanNestedX`** (`\eqref{eqmLx}`):
   $\lim_{\gamma \downarrow 0} \gamma^{-1} \mathcal{L}(\gamma)^{-1} X_J(\gamma)
   \mathcal{L}(\gamma)^{-1} = \Xi$.
2. **`tendsto_smallGain_jordanNestedY`** (`\eqref{eqmLy}`):
   $\lim_{\gamma \downarrow 0} \gamma^{-1} \mathcal{L}(\gamma)^{-1} Y_J(\gamma)
   \mathcal{L}(\gamma)^{-1} = \Theta$.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- Appendix B, Lemma 5, `\label{eqmLx}` and `\label{eqmLy}` (lines 1060–1160):
  `tendsto_smallGain_jordanNestedX`, `tendsto_smallGain_jordanNestedY`.

## Formalization notes

None.
-/

public section

open Filter Polynomial Set
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2609_07281

section SmallGainLimitsXY

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
  {A : Matrix n n ℝ} {B : Matrix n m ℝ}

/-- **Lemma 5, `\eqref{eqmLx}`**: small-$\gamma$ convergence
$\lim_{\gamma \downarrow 0} \gamma^{-1} \mathcal{L}(\gamma)^{-1} X_J(\gamma)
\mathcal{L}(\gamma)^{-1} = \Xi$. -/
theorem tendsto_smallGain_jordanNestedX (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) :
    Tendsto (jordanScaledX R) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jordanSmallXi R)) := by
  let W : ℝ → Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    fun γ ↦ (jordanScaledX R γ)⁻¹
  let W_lim : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    Matrix.fromBlocks (smallXiInvHurwitz R) 0 0 (Matrix.blockDiagonal' (smallXiInvImag R))
  let D₀ : ℝ → Matrix (Fin R.p₀) (Fin R.p₀) ℂ := fun γ ↦ R.J₀ - (((1 / 2 : ℝ) * γ : ℝ) : ℂ) • 1
  let M₁ : ∀ i : Fin R.s, Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
    fun i ↦ jordanNilpotentBlock R.q R.p i - ((1 / 2 : ℝ) : ℂ) • 1
  let D_i : ∀ i : Fin R.s, ℝ → Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
    fun i γ ↦ R.lam i • 1 + (γ : ℂ) • M₁ i
  let B_J : Matrix (JordanTotalIdx R.p₀ R.q R.p) m ℂ := R.Tinv * B.map (algebraMap ℝ ℂ)
  have hW_eq : ∀ {γ : ℝ}, 0 < γ →
      Matrix.fromBlocks (D₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ D_i i γ) * W γ +
        W γ * Matrix.fromBlocks (D₀ γ)ᴴ 0 0 (Matrix.blockDiagonal' fun i ↦ (D_i i γ)ᴴ) =
        -((γ : ℂ) • (jordanScaleCal R.p₀ R.q R.p γ * B_J *
          (jordanScaleCal R.p₀ R.q R.p γ * B_J)ᴴ)) := by
    intro γ hγ; set L := jordanScaleCal R.p₀ R.q R.p γ
    set F := closedLHPJordanMatrix R.J₀ R.lam R.q R.p -
      (((1 / 2 : ℝ) * γ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
    have hL_ct : Lᴴ = L := conjTranspose_jordanScaleCal R.q R.p γ
    have hD_eq : Matrix.fromBlocks (D₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ D_i i γ) =
        L * F * L⁻¹ := (jordanScaleCal_mul_sub_smul_mul_inv R (1 / 2) hγ).symm
    have hD_ct : Matrix.fromBlocks (D₀ γ)ᴴ 0 0 (Matrix.blockDiagonal' fun i ↦ (D_i i γ)ᴴ) =
        (L * F * L⁻¹)ᴴ := by
      simp only [← hD_eq, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.blockDiagonal'_conjTranspose]
    have hW_val : W γ = (γ : ℂ) • (L * (jordanNestedX R γ)⁻¹ * L) := by
      dsimp only [W]; rw [jordanScaledX_def]
      exact inv_scaled_aux (posDef_jordanScaleCal R.q R.p hγ) (posDef_jordanNestedX R hAB hγ) hγ
    have h1 : (L * F * L⁻¹) * (L * (jordanNestedX R γ)⁻¹ * L) =
        L * (F * (jordanNestedX R γ)⁻¹) * L := by
      calc _ = L * F * (L⁻¹ * L) * (jordanNestedX R γ)⁻¹ * L := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [posDef_inv_mul (posDef_jordanScaleCal R.q R.p hγ), Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
    have h2 : (L * (jordanNestedX R γ)⁻¹ * L) * (L * F * L⁻¹)ᴴ =
        L * ((jordanNestedX R γ)⁻¹ * Fᴴ) * L := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hL_ct,
        Matrix.conjTranspose_nonsing_inv, hL_ct]
      calc _ = L * (jordanNestedX R γ)⁻¹ * (L * L⁻¹) * Fᴴ * L := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [jordanScaleCal_mul_inv R.q R.p hγ, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
    have hF_lyap : F * (jordanNestedX R γ)⁻¹ + (jordanNestedX R γ)⁻¹ * Fᴴ = -(B_J * B_Jᴴ) := by
      rw [← inv_jordanNestedX_lyapunov R hAB hγ]; dsimp only [F]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.neg_mul, smul_eq_mul]; push_cast; ring
    rw [hD_eq, hD_ct, hW_val, Matrix.mul_smul, Matrix.smul_mul, h1, h2, ← smul_add,
      ← Matrix.add_mul, ← Matrix.mul_add, hF_lyap, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
      Matrix.conjTranspose_mul L B_J, hL_ct]; simp only [Matrix.mul_assoc]
  have hD₀_lim : Tendsto D₀ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 R.J₀) := by
    have h : Continuous D₀ := continuous_const.sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul continuous_const)
    simpa [D₀] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hD_i_lim : ∀ i, Tendsto (D_i i) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (R.lam i • 1)) := fun i ↦ by
    have h : Continuous (D_i i) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa [D_i] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h00 : Tendsto (fun γ ↦ (W γ).submatrix Sum.inl Sum.inl) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (W_lim.submatrix Sum.inl Sum.inl)) := by
    have hdisj := disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos R.spectrum_J₀
      fun _ hz ↦ (re_lt_zero_of_mem_spectrum_conjTranspose R.spectrum_J₀ hz).le
    have hC : Tendsto (fun γ ↦ D₀ γ * (W γ).submatrix Sum.inl Sum.inl +
        (W γ).submatrix Sum.inl Sum.inl * (D₀ γ)ᴴ) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (-(jordanB0 R * (jordanB0 R)ᴴ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hblk := congrArg (fun M ↦ M.submatrix Sum.inl Sum.inl) (hW_eq hγ)
      rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inl_inl] at hblk
      rw [hblk]; ext a b
      have hsq : (γ : ℂ) * (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hγ.le, mul_inv_cancel₀ hγ.ne', Complex.ofReal_one]
      have hl : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix Sum.inl id =
          (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) • jordanB0 R := jordanScaleCal_mul_B_inl R γ
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
      rw [Matrix.mul_apply (M := jordanB0 R),
        Matrix.mul_apply (M := jordanScaleCal R.p₀ R.q R.p γ * B_J)]
      simp only [Complex.star_def, Matrix.conjTranspose_apply]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have ha : (jordanScaleCal R.p₀ R.q R.p γ * B_J) (Sum.inl a) x =
          (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * jordanB0 R a x := by
        simpa using congrFun (congrFun hl a) x
      have hb : (jordanScaleCal R.p₀ R.q R.p γ * B_J) (Sum.inl b) x =
          (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * jordanB0 R b x := by
        simpa using congrFun (congrFun hl b) x
      rw [ha, hb, map_mul, Complex.conj_ofReal]; symm
      calc (γ : ℂ) * ((((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * jordanB0 R a x *
              ((((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (jordanB0 R b x)))
          = ((γ : ℂ) * (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt γ)⁻¹ : ℝ) : ℂ)) *
              (jordanB0 R a x * (starRingEnd ℂ) (jordanB0 R b x)) := by ring
        _ = jordanB0 R a x * (starRingEnd ℂ) (jordanB0 R b x) := by rw [hsq, one_mul]
    exact tendsto_of_tendsto_complexSylvester_eq hdisj hD₀_lim
      (tendsto_matrix_conjTranspose hD₀_lim) hC
      (by rw [show W_lim.submatrix Sum.inl Sum.inl = smallXiInvHurwitz R by ext a b; simp [W_lim]]
          exact smallXiInvHurwitz_spec R)
  have hSylv := tendsto_sylvester_zero_of_fromBlocks_eq
    (l := nhdsWithin 0 (Set.Ioi 0))
    (M := W) (D₀ := D₀) (E₀ := fun γ ↦ (D₀ γ)ᴴ) (D := D_i) (E := fun i γ ↦ (D_i i γ)ᴴ)
    (D₀' := R.J₀) (E₀' := R.J₀ᴴ) (D' := fun i ↦ R.lam i • 1)
    (E' := fun i ↦ (R.lam i • 1)ᴴ)
    (Rhs := fun γ ↦ -((γ : ℂ) • (jordanScaleCal R.p₀ R.q R.p γ * B_J *
      (jordanScaleCal R.p₀ R.q R.p γ * B_J)ᴴ)))
    (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact hW_eq hγ)
    hD₀_lim (tendsto_matrix_conjTranspose hD₀_lim) hD_i_lim
    (fun i ↦ tendsto_matrix_conjTranspose (hD_i_lim i))
  have h0j : ∀ j, Tendsto (fun γ ↦ (W γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (W_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))) := by
    intro j
    rw [show W_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩) = 0 by ext a b; simp [W_lim]]
    refine hSylv.2.1 j (disjoint_spectrum_J₀_conj_imag R j) ?_
    have hsqrt : Tendsto (fun γ : ℝ ↦ (Real.sqrt γ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0).mono_left
          nhdsWithin_le_nhds
    have hmat := tendsto_matrix_mul (tendsto_const_nhds (x := jordanB0 R))
      (tendsto_matrix_conjTranspose
        (tendsto_imagJordanScale_mul_nhdsGT_zero R.q R.p j (jordanBi R j)))
    have hlim : Tendsto (fun γ : ℝ ↦ -((Real.sqrt γ : ℂ) • (jordanB0 R *
        (imagJordanScale R.q R.p j γ * jordanBi R j)ᴴ))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [zero_smul, neg_zero] using (hsqrt.smul hmat).neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hsq : (γ : ℂ) * (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) = (Real.sqrt γ : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      exact (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hγ).ne').mpr (Real.mul_self_sqrt hγ.le).symm
    ext a b
    have hl0 : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix Sum.inl id =
        (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) • jordanB0 R := jordanScaleCal_mul_B_inl R γ
    have hlj : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix (fun a ↦ Sum.inr ⟨j, a⟩) id =
        imagJordanScale R.q R.p j γ * jordanBi R j := jordanScaleCal_mul_B_inr R γ j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul]
    rw [Matrix.mul_apply (M := jordanB0 R),
      Matrix.mul_apply (M := jordanScaleCal R.p₀ R.q R.p γ * B_J)]
    simp only [Complex.star_def, Matrix.conjTranspose_apply]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h1 : (jordanScaleCal R.p₀ R.q R.p γ * B_J) (Sum.inl a) x =
        (((Real.sqrt γ)⁻¹ : ℝ) : ℂ) * jordanB0 R a x := by
      simpa using congrFun (congrFun hl0 a) x
    have h2 : (jordanScaleCal R.p₀ R.q R.p γ * B_J) (Sum.inr ⟨j, b⟩) x =
        (imagJordanScale R.q R.p j γ * jordanBi R j) b x := by
      simpa using congrFun (congrFun hlj b) x
    rw [h1, h2, ← hsq]; ring
  have hi0 : ∀ i, Tendsto (fun γ ↦ (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (W_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl)) := by
    intro i
    rw [show W_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl = 0 by ext a b; simp [W_lim]]
    have h0i := h0j i
    rw [show W_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨i, b⟩) = 0 by ext a b; simp [W_lim]] at h0i
    exact tendsto_submatrix_inr_inl_of_isHermitian
      (by filter_upwards [self_mem_nhdsWithin] with γ hγ
          exact (posDef_jordanScaledX R hAB hγ).inv.isHermitian)
      i h0i
  have hij : ∀ i j, Tendsto
      (fun γ ↦ (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (W_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))) := by
    intro i j; by_cases h : i = j
    · subst h
      have hM₁_hurw := hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 1 / 2)
      have hdisj := disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos hM₁_hurw
        fun _ hz ↦ (re_lt_zero_of_mem_spectrum_conjTranspose hM₁_hurw hz).le
      have hC : Tendsto (fun γ ↦
          M₁ i * (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) +
          (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) * (M₁ i)ᴴ)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-(jordanBTilde R i * (jordanBTilde R i)ᴴ))) := by
        have hev : (fun γ : ℝ ↦ -((imagJordanScale R.q R.p i γ * jordanBi R i) *
            (imagJordanScale R.q R.p i γ * jordanBi R i)ᴴ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            fun γ ↦ M₁ i * (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) +
              (W γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) * (M₁ i)ᴴ := by
          filter_upwards [self_mem_nhdsWithin] with γ hγ
          have hblk := congrArg
            (fun M ↦ M.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)) (hW_eq hγ)
          rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inr_inr, lam_cancel_right] at hblk
          have hrhs : (-((γ : ℂ) • (jordanScaleCal R.p₀ R.q R.p γ * B_J *
                (jordanScaleCal R.p₀ R.q R.p γ * B_J)ᴴ))).submatrix
              (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) =
              (γ : ℂ) • -((imagJordanScale R.q R.p i γ * jordanBi R i) *
                (imagJordanScale R.q R.p i γ * jordanBi R i)ᴴ) := by
            ext a b
            have hl : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix
                (fun a ↦ Sum.inr ⟨i, a⟩) id = imagJordanScale R.q R.p i γ * jordanBi R i :=
              jordanScaleCal_mul_B_inr R γ i
            simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
            rw [Matrix.mul_apply (M := jordanScaleCal R.p₀ R.q R.p γ * B_J),
              Matrix.mul_apply (M := imagJordanScale R.q R.p i γ * jordanBi R i)]
            simp only [Matrix.conjTranspose_apply]
            rw [mul_neg]; congr 2; refine Finset.sum_congr rfl fun x _ ↦ ?_
            have ha := congrFun (congrFun hl a) x
            have hb := congrFun (congrFun hl b) x
            simp only [Matrix.submatrix_apply, id_eq] at ha hb
            rw [ha, hb]
          rw [hrhs] at hblk
          exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hγ.ne') hblk).symm
        have hL := tendsto_imagJordanScale_mul_nhdsGT_zero R.q R.p i (jordanBi R i)
        rw [← jordanBTilde_def R i] at hL
        exact (tendsto_matrix_mul hL (tendsto_matrix_conjTranspose hL)).neg.congr' hev
      exact tendsto_of_tendsto_complexSylvester_eq hdisj tendsto_const_nhds tendsto_const_nhds hC
        (by rw [show W_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) =
              smallXiInvImag R i by ext a b; simp [W_lim]]
            exact smallXiInvImag_spec R i)
    · rw [show W_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩) = 0 by
        ext a b; simp [W_lim, Matrix.blockDiagonal'_apply, h]]
      refine hSylv.2.2 i j (disjoint_spectrum_imag_diff R h) ?_
      have hγ0 : Tendsto (fun γ : ℝ ↦ (γ : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmat := tendsto_matrix_mul
        (tendsto_imagJordanScale_mul_nhdsGT_zero R.q R.p i (jordanBi R i))
        (tendsto_matrix_conjTranspose
          (tendsto_imagJordanScale_mul_nhdsGT_zero R.q R.p j (jordanBi R j)))
      have hlim : Tendsto (fun γ : ℝ ↦ -((γ : ℂ) •
          ((imagJordanScale R.q R.p i γ * jordanBi R i) *
            (imagJordanScale R.q R.p j γ * jordanBi R j)ᴴ)))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa only [zero_smul, neg_zero] using (hγ0.smul hmat).neg
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      ext a b
      have hli : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix
          (fun a ↦ Sum.inr ⟨i, a⟩) id = imagJordanScale R.q R.p i γ * jordanBi R i :=
        jordanScaleCal_mul_B_inr R γ i
      have hlj : (jordanScaleCal R.p₀ R.q R.p γ * B_J).submatrix
          (fun a ↦ Sum.inr ⟨j, a⟩) id = imagJordanScale R.q R.p j γ * jordanBi R j :=
        jordanScaleCal_mul_B_inr R γ j
      simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_apply (M := jordanScaleCal R.p₀ R.q R.p γ * B_J),
        Matrix.mul_apply (M := imagJordanScale R.q R.p i γ * jordanBi R i)]
      simp only [Matrix.conjTranspose_apply]
      congr 2; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have ha := congrFun (congrFun hli a) x
      have hb := congrFun (congrFun hlj b) x
      simp only [Matrix.submatrix_apply, id_eq] at ha hb
      rw [ha, hb]
  have hW_inv := tendsto_inv_of_posDef (tendsto_jordanTotalIdx_of_blocks h00 h0j hi0 hij)
    (posDef_fromBlocks_blockDiagonal' (posDef_smallXiInvHurwitz R) (posDef_smallXiInvImag R))
  rw [show W_lim⁻¹ = jordanSmallXi R by
    rw [inv_fromBlocks_blockDiagonal' (posDef_smallXiInvHurwitz R) (posDef_smallXiInvImag R),
      jordanSmallXi_def]
    congr 1
    · exact (smallXiHurwitz_def R).symm
    · exact congrArg Matrix.blockDiagonal' (funext fun i ↦ (smallXiImag_def R i).symm)]
    at hW_inv
  refine hW_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_jordanScaledX R hAB hγ).isUnit)

/-- **Lemma 5, `\eqref{eqmLy}`**: small-$\gamma$ convergence
$\lim_{\gamma \downarrow 0} \gamma^{-1} \mathcal{L}(\gamma)^{-1} Y_J(\gamma)
\mathcal{L}(\gamma)^{-1} = \Theta$. -/
theorem tendsto_smallGain_jordanNestedY (R : ClosedLHPJordanReduction A B)
    (hAB : IsControllableClosedLHP A B) :
    Tendsto (jordanScaledY R) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (jordanSmallTheta R)) := by
  let Z_J : ℝ → Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    fun γ ↦ jordanNestedX R γ * (jordanNestedY R γ)⁻¹ * jordanNestedX R γ
  let D_J : ℝ → Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    fun γ ↦ jordanNestedX R γ - Z_J γ
  let calD : ℝ → Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    fun γ ↦ (γ⁻¹ : ℂ) •
      ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹ * D_J γ * (jordanScaleCal R.p₀ R.q R.p γ)⁻¹)
  let D_lim : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    Matrix.fromBlocks 0 0 0 (Matrix.blockDiagonal' (smallDImag R))
  let E₀ : ℝ → Matrix (Fin R.p₀) (Fin R.p₀) ℂ := fun γ ↦ R.J₀ - (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • 1
  let M₃ : ∀ i : Fin R.s, Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
    fun i ↦ jordanNilpotentBlock R.q R.p i - ((3 / 2 : ℝ) : ℂ) • 1
  let E_i : ∀ i : Fin R.s, ℝ → Matrix (ImagBlockIdx R.q R.p i) (ImagBlockIdx R.q R.p i) ℂ :=
    fun i γ ↦ R.lam i • 1 + (γ : ℂ) • M₃ i
  have hcalD_eq : ∀ {γ : ℝ}, 0 < γ →
      Matrix.fromBlocks (E₀ γ)ᴴ 0 0 (Matrix.blockDiagonal' fun i ↦ (E_i i γ)ᴴ) * calD γ +
        calD γ * Matrix.fromBlocks (E₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ E_i i γ) =
        -((2 * γ : ℝ) : ℂ) • jordanScaledX R γ := by
    intro γ hγ; set L := jordanScaleCal R.p₀ R.q R.p γ
    set F := closedLHPJordanMatrix R.J₀ R.lam R.q R.p -
      (((3 / 2 : ℝ) * γ : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)
    have hE_eq : Matrix.fromBlocks (E₀ γ) 0 0 (Matrix.blockDiagonal' fun i ↦ E_i i γ) =
        L * F * L⁻¹ := (jordanScaleCal_mul_sub_smul_mul_inv R (3 / 2) hγ).symm
    have hE_ct : Matrix.fromBlocks (E₀ γ)ᴴ 0 0 (Matrix.blockDiagonal' fun i ↦ (E_i i γ)ᴴ) =
        (L * F * L⁻¹)ᴴ := by
      simp only [← hE_eq, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.blockDiagonal'_conjTranspose]
    have hconj := congrArg (fun M ↦ (γ⁻¹ : ℂ) • (L⁻¹ * M * L⁻¹)) (jordanNestedD_lyapunov R hAB hγ)
    rw [hE_eq, hE_ct]; dsimp only [calD]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
      jordan_sylvester_conj_left (conjTranspose_jordanScaleCal R.q R.p γ)
        (posDef_inv_mul (posDef_jordanScaleCal R.q R.p hγ)) (jordanScaleCal_mul_inv R.q R.p hγ),
      hconj]
    simp only [jordanScaledX_def, L, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm (γ⁻¹ : ℂ)]
  have hcalX_lim := tendsto_smallGain_jordanNestedX R hAB
  have hE₀_lim : Tendsto E₀ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 R.J₀) := by
    have h : Continuous E₀ := continuous_const.sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul continuous_const)
    simpa [E₀] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hE_i_lim : ∀ i, Tendsto (E_i i) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (R.lam i • 1)) := fun i ↦ by
    have h : Continuous (E_i i) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    simpa [E_i] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2γ_lim : Tendsto (fun γ : ℝ ↦ -((2 * γ : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h : Continuous (fun γ : ℝ ↦ -((2 * γ : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcalD_herm : ∀ᶠ γ in nhdsWithin 0 (Set.Ioi 0), (calD γ).IsHermitian := by
    filter_upwards [self_mem_nhdsWithin] with γ _
    have hL_inv_ct : ((jordanScaleCal R.p₀ R.q R.p γ)⁻¹)ᴴ = (jordanScaleCal R.p₀ R.q R.p γ)⁻¹ := by
      rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_jordanScaleCal]
    have hD_herm : (D_J γ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (isHermitian_jordanNestedX R γ).eq,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_jordanNestedX R γ).eq,
        Matrix.conjTranspose_nonsing_inv, (isHermitian_jordanNestedY R γ).eq, ← Matrix.mul_assoc]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hL_inv_ct, hD_herm.eq, ← Matrix.mul_assoc, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hrhs_zero : ∀ {α β : Type} (f : α → _) (g : β → _),
      Tendsto (fun γ ↦ (-((2 * γ : ℝ) : ℂ) • jordanScaledX R γ).submatrix f g)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := fun f g ↦ by
    simpa using (h2γ_lim.smul (tendsto_submatrix hcalX_lim f g)).congr fun γ ↦ by ext a b; simp
  have hSylv := tendsto_sylvester_zero_of_fromBlocks_eq
    (l := nhdsWithin 0 (Set.Ioi 0))
    (M := calD) (D₀ := fun γ ↦ (E₀ γ)ᴴ) (E₀ := E₀) (D := fun i γ ↦ (E_i i γ)ᴴ) (E := E_i)
    (D₀' := R.J₀ᴴ) (E₀' := R.J₀) (D' := fun i ↦ (R.lam i • 1)ᴴ) (E' := fun i ↦ R.lam i • 1)
    (Rhs := fun γ ↦ -((2 * γ : ℝ) : ℂ) • jordanScaledX R γ)
    (by filter_upwards [self_mem_nhdsWithin] with γ hγ; exact hcalD_eq hγ)
    (tendsto_matrix_conjTranspose hE₀_lim) hE₀_lim
    (fun i ↦ tendsto_matrix_conjTranspose (hE_i_lim i)) hE_i_lim
  have h00 : Tendsto (fun γ ↦ (calD γ).submatrix Sum.inl Sum.inl) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (D_lim.submatrix Sum.inl Sum.inl)) := by
    rw [show D_lim.submatrix Sum.inl Sum.inl = 0 by ext a b; simp [D_lim]]
    exact hSylv.1
      (disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos
        (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose R.spectrum_J₀ hz)
        (fun _ hz ↦ (R.spectrum_J₀ _ hz).le))
      (hrhs_zero Sum.inl Sum.inl)
  have h0j : ∀ j, Tendsto (fun γ ↦ (calD γ).submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (D_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))) := by
    intro j
    rw [show D_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩) = 0 by ext a b; simp [D_lim]]
    exact hSylv.2.1 j (disjoint_spectrum_J₀_ct_imag R j)
      (hrhs_zero Sum.inl (fun b ↦ Sum.inr ⟨j, b⟩))
  have hi0 : ∀ i, Tendsto (fun γ ↦ (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (D_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl)) := by
    intro i
    rw [show D_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) Sum.inl = 0 by ext a b; simp [D_lim]]
    have h0i := h0j i
    rw [show D_lim.submatrix Sum.inl (fun b ↦ Sum.inr ⟨i, b⟩) = 0 by ext a b; simp [D_lim]] at h0i
    exact tendsto_submatrix_inr_inl_of_isHermitian hcalD_herm i h0i
  have hij : ∀ i j, Tendsto
      (fun γ ↦ (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (D_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))) := by
    intro i j; by_cases h : i = j
    · subst h
      have hM₃_hurw := hurwitz_nilpotent_sub R i (by norm_num : (0 : ℝ) < 3 / 2)
      have hdisj := disjoint_spectrum_neg_of_re_lt_zero_of_re_nonpos
        (fun _ hz ↦ re_lt_zero_of_mem_spectrum_conjTranspose hM₃_hurw hz)
        (fun _ hz ↦ (hM₃_hurw _ hz).le)
      have hC : Tendsto (fun γ ↦
          (M₃ i)ᴴ * (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) +
          (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) * M₃ i)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-(((2 : ℝ) : ℂ) • smallXiImag R i))) := by
        have hev : (fun γ : ℝ ↦ -(((2 : ℝ) : ℂ) • (jordanScaledX R γ).submatrix
            (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
            fun γ ↦ (M₃ i)ᴴ * (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
              (fun b ↦ Sum.inr ⟨i, b⟩) +
              (calD γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) * M₃ i := by
          filter_upwards [self_mem_nhdsWithin] with γ hγ
          have hblk := congrArg
            (fun M ↦ M.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)) (hcalD_eq hγ)
          rw [submatrix_fromBlocks_mul_add_mul_fromBlocks_inr_inr, lam_cancel_left] at hblk
          rw [show (-((2 * γ : ℝ) : ℂ) • jordanScaledX R γ).submatrix
              (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) =
              (γ : ℂ) • -(((2 : ℝ) : ℂ) • (jordanScaledX R γ).submatrix
                (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)) by ext a b; simp; ring] at hblk
          exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hγ.ne') hblk).symm
        have hXii : Tendsto (fun γ ↦ (jordanScaledX R γ).submatrix (fun a ↦ Sum.inr ⟨i, a⟩)
            (fun b ↦ Sum.inr ⟨i, b⟩)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (smallXiImag R i)) := by
          convert tendsto_submatrix hcalX_lim (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩)
          ext a b; simp [jordanSmallXi_def]
        exact ((hXii.const_smul ((2 : ℝ) : ℂ)).neg).congr' hev
      exact tendsto_of_tendsto_complexSylvester_eq hdisj tendsto_const_nhds tendsto_const_nhds hC
        (by rw [show D_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨i, b⟩) =
              smallDImag R i by ext a b; simp [D_lim]]
            exact smallDImag_spec R i)
    · rw [show D_lim.submatrix (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩) = 0 by
        ext a b; simp [D_lim, Matrix.blockDiagonal'_apply, h]]
      exact hSylv.2.2 i j (disjoint_spectrum_conj_imag_diff R h)
        (hrhs_zero (fun a ↦ Sum.inr ⟨i, a⟩) (fun b ↦ Sum.inr ⟨j, b⟩))
  let Z_lim : Matrix (JordanTotalIdx R.p₀ R.q R.p) (JordanTotalIdx R.p₀ R.q R.p) ℂ :=
    Matrix.fromBlocks (smallXiHurwitz R) 0 0 (Matrix.blockDiagonal' (smallZImag R))
  have hcalZ_lim : Tendsto (fun γ ↦ jordanScaledX R γ - calD γ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 Z_lim) := by
    rw [show Z_lim = jordanSmallXi R - D_lim by
      ext (a | ⟨i, a⟩) (b | ⟨j, b⟩) <;> simp [Z_lim, jordanSmallXi_def, D_lim]
      by_cases h : i = j
      · subst h; simp [smallZImag_def]
      · simp [Matrix.blockDiagonal'_apply, h]]
    exact hcalX_lim.sub (tendsto_jordanTotalIdx_of_blocks h00 h0j hi0 hij)
  have hcalZ_inv := tendsto_inv_of_posDef hcalZ_lim
    (posDef_fromBlocks_blockDiagonal' (posDef_smallXiHurwitz R) (posDef_smallZImag R))
  have hprod_lim := tendsto_matrix_mul (tendsto_matrix_mul hcalX_lim hcalZ_inv) hcalX_lim
  rw [show jordanSmallXi R * Z_lim⁻¹ * jordanSmallXi R = jordanSmallTheta R by
    rw [inv_fromBlocks_blockDiagonal' (posDef_smallXiHurwitz R) (posDef_smallZImag R),
      jordanSmallXi_def, jordanSmallTheta_def]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [posDef_mul_inv (posDef_smallXiHurwitz R), Matrix.one_mul]
    · rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
      exact congrArg Matrix.blockDiagonal' (funext fun i ↦ (smallThetaImag_def R i).symm)]
    at hprod_lim
  refine hprod_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  set L := jordanScaleCal R.p₀ R.q R.p γ
  have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hcalZ_eq : jordanScaledX R γ - calD γ =
      jordanScaledX R γ * (jordanScaledY R γ)⁻¹ * jordanScaledX R γ := by
    have hsub : jordanScaledX R γ - calD γ = (γ⁻¹ : ℂ) • (L⁻¹ * Z_J γ * L⁻¹) := by
      simp only [jordanScaledX_def, calD, D_J, L, ← smul_sub, ← Matrix.mul_sub, ← Matrix.sub_mul,
        sub_sub_cancel]
    have hinvY : (jordanScaledY R γ)⁻¹ = (γ : ℂ) • (L * (jordanNestedY R γ)⁻¹ * L) := by
      rw [jordanScaledY_def]
      exact inv_scaled_aux (posDef_jordanScaleCal R.q R.p hγ) (posDef_jordanNestedY R hAB hγ) hγ
    rw [hsub, jordanScaledX_def, hinvY]; simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_assoc (γ⁻¹ : ℂ), inv_mul_cancel₀ hγ0, one_mul]; congr 1; dsimp only [Z_J]
    calc L⁻¹ * (jordanNestedX R γ * (jordanNestedY R γ)⁻¹ * jordanNestedX R γ) * L⁻¹
        = L⁻¹ * jordanNestedX R γ * (L⁻¹ * L) * (jordanNestedY R γ)⁻¹ *
            (L * L⁻¹) * jordanNestedX R γ * L⁻¹ := by
          rw [posDef_inv_mul (posDef_jordanScaleCal R.q R.p hγ),
            jordanScaleCal_mul_inv R.q R.p hγ, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [L, Matrix.mul_assoc]
  have hXinvX := posDef_inv_mul (posDef_jordanScaledX R hAB hγ)
  have hXXinv := posDef_mul_inv (posDef_jordanScaledX R hAB hγ)
  have hYinvY := posDef_inv_mul (posDef_jordanScaledY R hAB hγ)
  have hZinv : (jordanScaledX R γ - calD γ)⁻¹ =
      (jordanScaledX R γ)⁻¹ * jordanScaledY R γ * (jordanScaledX R γ)⁻¹ := by
    rw [hcalZ_eq]; refine Matrix.inv_eq_right_inv ?_
    calc jordanScaledX R γ * (jordanScaledY R γ)⁻¹ * jordanScaledX R γ *
          ((jordanScaledX R γ)⁻¹ * jordanScaledY R γ * (jordanScaledX R γ)⁻¹)
        = jordanScaledX R γ * ((jordanScaledY R γ)⁻¹ *
            ((jordanScaledX R γ * (jordanScaledX R γ)⁻¹) * jordanScaledY R γ)) *
            (jordanScaledX R γ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXXinv, Matrix.one_mul, hYinvY, Matrix.mul_one, hXXinv]
  rw [hZinv]
  calc jordanScaledX R γ * ((jordanScaledX R γ)⁻¹ * jordanScaledY R γ * (jordanScaledX R γ)⁻¹) *
        jordanScaledX R γ
      = (jordanScaledX R γ * (jordanScaledX R γ)⁻¹) * jordanScaledY R γ *
          ((jordanScaledX R γ)⁻¹ * jordanScaledX R γ) := by simp only [Matrix.mul_assoc]
    _ = jordanScaledY R γ := by rw [hXXinv, hXinvX, Matrix.one_mul, Matrix.mul_one]

end SmallGainLimitsXY
end Papers.arxiv_2609_07281
