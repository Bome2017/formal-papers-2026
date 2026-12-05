module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Naepels, Paul Freulon, Victor M.
   Panaretos, "Graphical Modeling from Marginal Information via Optimal Transport",
   arXiv:2610.40070 (v1), https://arxiv.org/abs/2610.40070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40070.MarginalStabilitySpectral

import PaperLib.Analysis.Matrix.LogDetConcavity
import PaperLib.Analysis.Matrix.SchurLoewner
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Quantitative Spectral Operator Norm Bounds for the Marginal Differential

This module establishes the quantitative `L^2`-operator norm bounds for the weighted entropic
OT covariance solution `weightedSolution` and its inverse precision matrix (`prop:bound-diff`,
`appendix.tex:420-468`), together with the main marginal differential operator-norm bound
`opNorm_marginalDeriv_le` (`eq:bound-diff`) and its graph specialization
`opNorm_graphMarginalDeriv_le`.

## Main declarations

* `l2_opNorm_weightedSolution_le_lambdaPlus`: covariance operator-norm bound
  `\|C_{\underline{w}}^\varepsilon\| \le \lambda_+`
* `l2_opNorm_inv_weightedSolution_le`: precision operator-norm bound
  `\|(C_{\underline{w}}^\varepsilon)^{-1}\| \le \sigma_{\min}^{-2}(1 +
  \delta_{\max}\sigma_{\max}^2/\varepsilon) + \delta_{\max}/\varepsilon`
* `opNorm_marginalDeriv_le`, `opNorm_graphMarginalDeriv_le`: full quantitative differential
  bounds (`prop:bound-diff`, `eq:bound-diff`)

## Source correspondence

* Section 3.1 (`multimargins_main.tex:335-350`): `prop:bound-diff`, `eq:bound-diff`.
* Appendix A.4 (`appendix.tex:420-468`): `prop:bound-diff`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2610_40070

open Matrix Filter Topology
open scoped RealInnerProductSpace MatrixOrder

public section

section SpectralBounds

open scoped Matrix.Norms.L2Operator

private lemma ofLp_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := by
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

private lemma inner_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x y : EuclideanSpace ℝ m) :
    ⟪x, A.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_toEuclideanLin_apply, dotProduct, mul_comm]

private lemma dotProduct_self_eq_norm_sq {m : Type*} [Fintype m] (x : EuclideanSpace ℝ m) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  simp only [sq]

private lemma posDef_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) :
    ∀ i : Fin p, (S i).PosDef := by
  intro i
  obtain ⟨hSymm, hLow, _⟩ := (mem_spectralBandSet_iff.mp hS) i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h0 := hLow.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h0
  have hxx : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  rw [star_trivial] at hxx ⊢
  exact lt_of_lt_of_le (mul_pos hσMin hxx) h0

private lemma l2_opNorm_inv_le_of_lower {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} (hB : B.PosDef) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ^ 2 ≤ ⟪x, B.toEuclideanLin x⟫) :
    ‖B⁻¹‖ ≤ c⁻¹ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
  set x : EuclideanSpace ℝ n := B⁻¹.toEuclideanLin y
  change ‖x‖ ≤ c⁻¹ * ‖y‖
  have hBx : B.toEuclideanLin x = y := by
    have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
    ext a
    have he := congrArg (fun M : Matrix n n ℝ ↦ (M *ᵥ y.ofLp) a) hmul
    simpa [x, ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec] using he
  have hcs : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    have h1 := hlow x
    rw [hBx] at h1
    exact h1.trans (real_inner_le_norm x y)
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
  · rw [← hx0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)
  · have hcx : c * ‖x‖ ≤ ‖y‖ := by nlinarith
    calc ‖x‖ = c⁻¹ * (c * ‖x‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr hc.le)

private lemma l2_opNorm_le_of_abs_inner_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x : EuclideanSpace ℝ n, |⟪x, A.toEuclideanLin x⟫| ≤ M * ‖x‖ ^ 2) :
    ‖A‖ ≤ M := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg hM]
  intro k
  let v := hA.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one k
  have hv_eig : A.toEuclideanLin v = (hA.eigenvalues k) • v := by
    ext a
    have := congrFun (hA.mulVec_eigenvectorBasis k) a
    simpa [ofLp_toEuclideanLin_apply] using this
  have hinner : ⟪v, A.toEuclideanLin v⟫ = hA.eigenvalues k := by
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hk := hbound v
  rw [hinner, hv_norm, one_pow, mul_one] at hk
  simpa only [Real.norm_eq_abs] using hk

private lemma l2_opNorm_le_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) (i : Fin p) :
    ‖S i‖ ≤ σMaxSq := by
  have hS_pd := posDef_of_spectralBand hσMin hS i
  refine l2_opNorm_le_of_abs_inner_le hS_pd.isHermitian hσMax fun x ↦ ?_
  have h0 : 0 ≤ ⟪x, (S i).toEuclideanLin x⟫ := by
    rw [inner_toEuclideanLin]
    simpa [star_trivial] using hS_pd.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hup := ((mem_spectralBandSet_iff.mp hS) i).2.2.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial, sub_nonneg, dotProduct_self_eq_norm_sq,
    ← inner_toEuclideanLin] at hup
  exact abs_le.mpr ⟨by linarith [mul_nonneg hσMax (sq_nonneg ‖x‖)], hup⟩

private lemma l2_opNorm_inv_le_of_spectralBand {p d : ℕ} {S : Fin p → Matrix (Fin d) (Fin d) ℝ}
    {σMinSq σMaxSq : ℝ} (hσMin : 0 < σMinSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq) (i : Fin p) :
    ‖(S i)⁻¹‖ ≤ σMinSq⁻¹ := by
  refine l2_opNorm_inv_le_of_lower (posDef_of_spectralBand hσMin hS i) hσMin fun x ↦ ?_
  have hlow := ((mem_spectralBandSet_iff.mp hS) i).2.1.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial, sub_nonneg, dotProduct_self_eq_norm_sq,
    ← inner_toEuclideanLin] at hlow
  exact hlow

private lemma abs_sum_block_inner_le {p d : ℕ}
    (P : Fin p → Fin p → Prop) [DecidableRel P] (hP : ∀ i j : Fin p, P i j ↔ P j i)
    (B : Fin p → Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ i j : Fin p, ‖B i j‖ = ‖B j i‖) {M : ℝ}
    (hrow : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (P i), ‖B i j‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin p × Fin d)) :
    let xi : Fin p → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun a ↦ x.ofLp (i, a)
    ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (P i),
        |⟪xi i, (B i j).toEuclideanLin (xi j)⟫| ≤ M * ‖x‖ ^ 2 := by
  intro xi
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin p, ‖xi i‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, xi, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  have hpair : ∀ i j : Fin p,
      |⟪xi i, (B i j).toEuclideanLin (xi j)⟫| ≤
        ‖B i j‖ * (2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2)) := fun i j ↦ by
    have hcs := abs_real_inner_le_norm (xi i) ((B i j).toEuclideanLin (xi j))
    have hop := Matrix.l2_opNorm_mulVec (B i j) (xi j)
    have ham : ‖xi i‖ * ‖xi j‖ ≤ 2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2) := by
      linarith [two_mul_le_add_sq ‖xi i‖ ‖xi j‖]
    calc |⟪xi i, (B i j).toEuclideanLin (xi j)⟫|
        ≤ ‖xi i‖ * ‖(B i j).toEuclideanLin (xi j)‖ := hcs
      _ ≤ ‖xi i‖ * (‖B i j‖ * ‖xi j‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖B i j‖ * (‖xi i‖ * ‖xi j‖) := by ring
      _ ≤ ‖B i j‖ * (2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left ham (norm_nonneg _)
  have hsplit_sum :
      (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (P i),
        ‖B i j‖ * (2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2))) =
        2⁻¹ * ∑ i : Fin p, (∑ j ∈ Finset.univ.filter (P i), ‖B i j‖) * ‖xi i‖ ^ 2 +
          2⁻¹ * ∑ j : Fin p, (∑ i ∈ Finset.univ.filter (P j), ‖B i j‖) * ‖xi j‖ ^ 2 := by
    have heq_f : ∀ i j : Fin p,
        (if P i j then ‖B i j‖ * (2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2)) else 0) =
          2⁻¹ * ((if P i j then ‖B i j‖ else 0) * ‖xi i‖ ^ 2) +
            2⁻¹ * ((if P j i then ‖B i j‖ else 0) * ‖xi j‖ ^ 2) := fun i j ↦ by
      by_cases hij : P i j
      · have hji : P j i := (hP i j).mp hij
        simp [hij, hji]; ring
      · have hji : ¬ P j i := fun h ↦ hij ((hP i j).mpr h)
        simp [hij, hji]
    simp only [Finset.sum_filter, heq_f, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_mul]
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
  have hcol : ∀ j : Fin p, ∑ i ∈ Finset.univ.filter (P j), ‖B i j‖ ≤ M := fun j ↦ by
    have heq : (∑ i ∈ Finset.univ.filter (P j), ‖B i j‖) =
        ∑ i ∈ Finset.univ.filter (P j), ‖B j i‖ :=
      Finset.sum_congr rfl fun i _ ↦ hsym i j
    exact heq ▸ hrow j
  calc ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (P i),
          |⟪xi i, (B i j).toEuclideanLin (xi j)⟫|
      ≤ ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (P i),
          ‖B i j‖ * (2⁻¹ * (‖xi i‖ ^ 2 + ‖xi j‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    _ = _ := hsplit_sum
    _ ≤ 2⁻¹ * (∑ i : Fin p, M * ‖xi i‖ ^ 2) + 2⁻¹ * (∑ j : Fin p, M * ‖xi j‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)) (by norm_num))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) (by norm_num))
    _ = M * ‖x‖ ^ 2 := by rw [← Finset.mul_sum, hnorm_x]; ring

private lemma l2_opNorm_le_max_row_sum_block {p d : ℕ}
    {A : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hA : A.IsSymm) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ i : Fin p, ∑ j : Fin p, ‖blockOffDiag A i j‖ ≤ M) :
    ‖A‖ ≤ M := by
  refine l2_opNorm_le_of_abs_inner_le (Matrix.isHermitian_iff_isSymm.mpr hA) hM fun x ↦ ?_
  let xi : Fin p → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun a ↦ x.ofLp (i, a)
  have hinner : ⟪x, A.toEuclideanLin x⟫ =
      ∑ i : Fin p, ∑ j : Fin p, ⟪xi i, (blockOffDiag A i j).toEuclideanLin (xi j)⟫ := by
    simp only [inner_toEuclideanLin, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      blockOffDiag_apply, xi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => arg 2; ext a; rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hsym : ∀ i j : Fin p, ‖blockOffDiag A i j‖ = ‖blockOffDiag A j i‖ := fun i j ↦ by
    conv_lhs => rw [← hA.eq]
    rw [blockOffDiag_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  have hsum := abs_sum_block_inner_le (fun _ _ ↦ True) (fun _ _ ↦ Iff.rfl)
    (blockOffDiag A) hsym (fun i ↦ by simpa only [Finset.filter_true] using hrow i) x
  simp only [Finset.filter_true] at hsum
  calc |⟪x, A.toEuclideanLin x⟫|
      ≤ ∑ i : Fin p, ∑ j : Fin p, |⟪xi i, (blockOffDiag A i j).toEuclideanLin (xi j)⟫| := by
        rw [hinner]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M * ‖x‖ ^ 2 := hsum

private lemma schur_inv_blockDiag_le {p d : ℕ}
    {C : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ} (hC : C.PosDef) (i : Fin p) :
    (blockDiag C i)⁻¹ ≤ blockDiag C⁻¹ i := by
  classical
  let rest := {j : Fin p // j ≠ i}
  let e : Fin d ⊕ (rest × Fin d) ≃ Fin p × Fin d :=
    { toFun
        | .inl a => (i, a)
        | .inr (j, a) => (j.1, a)
      invFun q := if hq : q.1 = i then .inl q.2 else .inr (⟨q.1, hq⟩, q.2)
      left_inv x := by
        rcases x with a | ⟨⟨j, hj⟩, a⟩
        · simp
        · simp [hj]
      right_inv q := by
        rcases q with ⟨j, a⟩
        dsimp only
        split_ifs with h <;> [subst h; skip] <;> rfl }
  let M : Matrix (Fin d ⊕ (rest × Fin d)) (Fin d ⊕ (rest × Fin d)) ℝ := C.submatrix e e
  have hM : M.PosDef := hC.submatrix e.injective
  have hM₂₂ : M.toBlocks₂₂.PosDef :=
    (show M.toBlocks₂₂ = M.submatrix Sum.inr Sum.inr from rfl) ▸ hM.submatrix Sum.inr_injective
  have hM₁₁ : M.toBlocks₁₁ = blockDiag C i := by
    ext a b; rw [blockDiag_apply]; rfl
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext ⟨j, a⟩ b
    have hsymm : Mᵀ = M := hM.isHermitian.isSymm.eq
    dsimp only [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.conjTranspose_apply, star_trivial,
      Matrix.of_apply]
    exact congrFun (congrFun hsymm (.inl b)) (.inr (j, a))
  let sc := Matrix.schurComplement M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂
  have hM_blk : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
    rw [← h21, Matrix.fromBlocks_toBlocks]
  have hsc_pd : sc.PosDef :=
    Matrix.posDef_schurComplement_of_fromBlocks (hM_blk.symm ▸ hM)
  have hsc_le : sc ≤ blockDiag C i := by
    rw [Matrix.le_iff, ← hM₁₁, show M.toBlocks₁₁ - sc =
        M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₁₂ᴴ by
      dsimp only [sc]; rw [Matrix.schurComplement_def]; abel]
    exact hM₂₂.inv.posSemidef.mul_mul_conjTranspose_same M.toBlocks₁₂
  have hMinv : M⁻¹ = C⁻¹.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_
    have hdet : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
    calc M * C⁻¹.submatrix e e = (C * C⁻¹).submatrix e e := Matrix.submatrix_mul_equiv C C⁻¹ e e e
      _ = 1 := by rw [Matrix.mul_nonsing_inv C hdet]; ext x y; simp [Matrix.one_apply]
  have hinv_blk : (M⁻¹).toBlocks₁₁ = sc⁻¹ := by
    let _ : Invertible M := hM.isUnit.invertible
    let _ : Invertible (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) :=
      Invertible.copy ‹Invertible M› _ (Matrix.fromBlocks_toBlocks M)
    let _ : Invertible M.toBlocks₂₂ := hM₂₂.isUnit.invertible
    let _ : Invertible (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟M.toBlocks₂₂ * M.toBlocks₂₁) :=
      Invertible.copy hsc_pd.isUnit.invertible _ (by
        rw [h21, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.invOf_eq_nonsing_inv]
        exact (Matrix.schurComplement_eq_sub_transpose _ _ _).symm)
    have hinv := Matrix.invOf_fromBlocks₂₂_eq M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    have h11 :
        (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)⁻¹.toBlocks₁₁ =
        (M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁)⁻¹ := by
      simpa only [Matrix.invOf_eq_nonsing_inv, Matrix.toBlocks_fromBlocks₁₁] using
        congrArg Matrix.toBlocks₁₁ hinv
    rw [Matrix.fromBlocks_toBlocks, h21, Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.schurComplement_eq_sub_transpose] at h11
    exact h11
  have hMinv₁₁ : (M⁻¹).toBlocks₁₁ = blockDiag C⁻¹ i := by
    ext a b
    rw [blockDiag_apply]
    exact congrFun (congrFun hMinv (.inl a)) (.inl b)
  rw [← hMinv₁₁, hinv_blk]
  exact hsc_pd.inv_le_inv hsc_le

/-- Upper bound `\|C_{\underline{w}}^{\varepsilon}\| \leq \lambda_+` (`prop:bound-diff`). -/
theorem l2_opNorm_weightedSolution_le_lambdaPlus {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ ≤ δMax) :
    ‖weightedSolution w S ε‖ ≤ lambdaPlus p δMax σMaxSq ε := by
  by_cases hpd : 0 < p ∧ 0 < d
  · have hS_pd : ∀ i, (S i).PosDef := posDef_of_spectralBand hσMin hS
    set C := weightedSolution w S ε
    have hC_pd : C.PosDef := weightedSolution_posDef w hε hS_pd
    have hC_diag : blockDiag C = S := weightedSolution_blockDiag w hε hS_pd
    have hS_norm := l2_opNorm_le_of_spectralBand hσMin hσMax hS
    have hcard : ‖C‖ ≤ σMaxSq * (p : ℝ) := by
      have hsub := hC_pd.posSemidef.opNorm_block_le_card_mul_max (ι := Fin p) (κ := Fin d)
        hσMax (fun i ↦ by rw [← blockDiag_def, hC_diag]; exact hS_norm i)
      simpa only [Fintype.card_fin, mul_comm] using hsub
    rw [lambdaPlus_def]
    split_ifs with hlt
    · rw [mul_min_of_nonneg _ _ hσMax]
      refine le_min hcard ?_
      have hσMax_pos : 0 < σMaxSq := by
        have hband := (mem_spectralBandSet_iff.mp hS) ⟨0, hpd.1⟩
        let e : Fin d → ℝ := Pi.single ⟨0, hpd.2⟩ 1
        have h1 := hband.2.1.dotProduct_mulVec_nonneg e
        have h2 := hband.2.2.dotProduct_mulVec_nonneg e
        have hee : star e ⬝ᵥ e = 1 := by
          rw [star_trivial, dotProduct,
            Finset.sum_eq_single ⟨0, hpd.2⟩ (fun b _ hb ↦ by simp [e, hb]) (by simp)]
          simp [e]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hee, mul_one, sub_nonneg] at h1 h2
        linarith
      have hc_pos : 0 < ε / σMaxSq - δMax := by
        rw [sub_pos, lt_div_iff₀ hσMax_pos]
        exact hlt
      have hlow : ∀ x : EuclideanSpace ℝ (Fin p × Fin d),
          (ε / σMaxSq - δMax) * ‖x‖ ^ 2 ≤ ⟪x, (ε • C⁻¹).toEuclideanLin x⟫ := by
        intro x
        let xi : Fin p → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun a ↦ x.ofLp (i, a)
        have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin p, ‖xi i‖ ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2, xi, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
        have hinner : ⟪x, (ε • C⁻¹).toEuclideanLin x⟫ =
            ∑ i : Fin p, ⟪xi i, (ε • blockDiag C⁻¹ i).toEuclideanLin (xi i)⟫ +
              ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
                ⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫ := by
          have hsplit : ⟪x, (ε • C⁻¹).toEuclideanLin x⟫ =
              ∑ i : Fin p, ∑ j : Fin p,
                ⟪xi i, (blockOffDiag (ε • C⁻¹) i j).toEuclideanLin (xi j)⟫ := by
            simp only [inner_toEuclideanLin, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
              blockOffDiag_apply, xi]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => arg 2; ext a; rw [Finset.mul_sum]
            exact Finset.sum_comm
          rw [hsplit]
          have hdiag_sum : ∀ i : Fin p, (∑ j : Fin p,
              ⟪xi i, (blockOffDiag (ε • C⁻¹) i j).toEuclideanLin (xi j)⟫) =
              ⟪xi i, (ε • blockDiag C⁻¹ i).toEuclideanLin (xi i)⟫ +
                ∑ j ∈ Finset.univ.filter (· ≠ i),
                  ⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫ := fun i ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            · simp [blockOffDiag_self, blockDiag_smul]
            · rw [← Finset.filter_ne']
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hji : i ≠ j := (Finset.mem_filter.mp hj).2.symm
              rw [blockOffDiag_smul, blockOffDiag_inv_weightedSolution w hε hS_pd hji,
                neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
          simp only [hdiag_sum, Finset.sum_add_distrib]
        have hdiag_low : ∀ i : Fin p,
            (ε / σMaxSq) * ‖xi i‖ ^ 2 ≤ ⟪xi i, (ε • blockDiag C⁻¹ i).toEuclideanLin (xi i)⟫ := by
          intro i
          have hschur : (S i)⁻¹ ≤ blockDiag C⁻¹ i := hC_diag ▸ schur_inv_blockDiag_le hC_pd i
          have hSi_le : S i ≤ σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            rw [Matrix.le_iff]; exact ((mem_spectralBandSet_iff.mp hS) i).2.2
          have hinv_le : (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ ≤ (S i)⁻¹ :=
            (hS_pd i).inv_le_inv hSi_le
          have hinv1 : (σMaxSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = σMaxSq⁻¹ • 1 := by
            refine Matrix.inv_eq_right_inv ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
              mul_inv_cancel₀ hσMax_pos.ne', one_smul]
          have hle_blk : (ε / σMaxSq) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ ε • blockDiag C⁻¹ i := by
            have h1 : σMaxSq⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ blockDiag C⁻¹ i :=
              (hinv1 ▸ hinv_le).trans hschur
            rw [div_eq_mul_inv, mul_smul]
            exact smul_le_smul_of_nonneg_left h1 hε.le
          have hq := (Matrix.le_iff.mp hle_blk).dotProduct_mulVec_nonneg (xi i).ofLp
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg, dotProduct_self_eq_norm_sq,
            ← inner_toEuclideanLin] at hq
          rwa [map_smul, LinearMap.smul_apply, inner_smul_right]
        have hsum_off :
            ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
                |⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫| ≤ δMax * ‖x‖ ^ 2 := by
          refine abs_sum_block_inner_le (fun i j ↦ j ≠ i) (fun _ _ ↦ ne_comm)
            (fun i j ↦ -(w.val i j)) (fun i j ↦ ?_)
            (fun i ↦ by simpa only [norm_neg] using hδ i) x
          rw [norm_neg, norm_neg, w.symm i j, ← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.l2_opNorm_conjTranspose]
        have hsum_neg : -(δMax * ‖x‖ ^ 2) ≤
            ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
              ⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫ := by
          have habs : |∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
                ⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫| ≤
              ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i),
                |⟪xi i, (-(w.val i j)).toEuclideanLin (xi j)⟫| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          linarith [(abs_le.mp (habs.trans hsum_off)).1]
        have hsum_diag : (ε / σMaxSq) * ‖x‖ ^ 2 ≤
            ∑ i : Fin p, ⟪xi i, (ε • blockDiag C⁻¹ i).toEuclideanLin (xi i)⟫ := by
          rw [hnorm_x, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hdiag_low i
        rw [hinner]
        linarith
      have hinv_le := l2_opNorm_inv_le_of_lower (hC_pd.inv.smul hε) hc_pos hlow
      have hinv_eq : (ε • C⁻¹)⁻¹ = ε⁻¹ • C := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
          Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne')]
      rw [hinv_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hinv_le
      have hC_le : ‖C‖ ≤ ε * (ε / σMaxSq - δMax)⁻¹ := by
        calc ‖C‖ = ε * (ε⁻¹ * ‖C‖) := by field_simp [hε.ne']
          _ ≤ ε * (ε / σMaxSq - δMax)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hε.le
      have halg : ε * (ε / σMaxSq - δMax)⁻¹ = σMaxSq * (ε / (ε - δMax * σMaxSq)) := by
        field_simp [hσMax_pos.ne']
      exact hC_le.trans_eq halg
    · exact hcard
  · have : IsEmpty (Fin p × Fin d) := by
      simp only [not_and_or, not_lt, Nat.le_zero] at hpd
      rcases hpd with rfl | rfl <;> infer_instance
    have h0 : weightedSolution w S ε = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, lambdaPlus_def]
    refine mul_nonneg hσMax ?_
    split_ifs with h
    · exact le_min (Nat.cast_nonneg p) (div_nonneg hε.le (sub_pos.mpr h).le)
    · exact Nat.cast_nonneg p

/-- Precision matrix `L^2`-operator norm bound (`appendix.tex:438-458`):
`\|(C_{\underline{w}}^{\varepsilon})^{-1}\| \leq \sigma_{\min}^{-2}(1 +
\delta_{\max}\sigma_{\max}^2 / \varepsilon) + \delta_{\max}/\varepsilon`. -/
theorem l2_opNorm_inv_weightedSolution_le {p d : ℕ} (w : WeightTuple p d)
    {S : Fin p → Matrix (Fin d) (Fin d) ℝ} {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq) (hδ0 : 0 ≤ δMax)
    (hS : S ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ ≤ δMax) :
    ‖(weightedSolution w S ε)⁻¹‖ ≤
      σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) + δMax / ε := by
  have hbound_nonneg : 0 ≤ σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) + δMax / ε := by positivity
  by_cases hpd : 0 < p ∧ 0 < d
  · have hS_pd : ∀ i, (S i).PosDef := posDef_of_spectralBand hσMin hS
    set C := weightedSolution w S ε
    have hC_pd : C.PosDef := weightedSolution_posDef w hε hS_pd
    have hC_diag : blockDiag C = S := weightedSolution_blockDiag w hε hS_pd
    have hS_norm := l2_opNorm_le_of_spectralBand hσMin hσMax hS
    have hSi_inv := l2_opNorm_inv_le_of_spectralBand hσMin hS
    have hblk_diag : ∀ i : Fin p,
        ‖blockDiag C⁻¹ i‖ ≤ σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) := fun i ↦ by
      have hid : (1 : Matrix (Fin d) (Fin d) ℝ) =
          S i * blockDiag C⁻¹ i +
            ∑ j ∈ Finset.univ.filter (· ≠ i),
              blockOffDiag C i j * ((-ε⁻¹) • w.val j i) := by
        have hmul : C * C⁻¹ = 1 :=
          Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC_pd.det_pos.ne')
        have hblk := congrArg (fun M ↦ blockDiag M i) hmul
        rw [← blockOffDiag_self, blockOffDiag_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          blockOffDiag_self, blockOffDiag_self, hC_diag] at hblk
        have h1 : blockDiag (1 : Matrix (Fin p × Fin d) (Fin p × Fin d) ℝ) i = 1 := by
          ext a b; simp [Matrix.one_apply]
        rw [h1] at hblk
        rw [← hblk, ← Finset.filter_ne']
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_filter.mp hj).2
        rw [blockOffDiag_inv_weightedSolution w hε hS_pd hji]
      have heq : blockDiag C⁻¹ i = (S i)⁻¹ * (1 + ε⁻¹ •
          ∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i) := by
        have hsum_eq :
            (∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * ((-ε⁻¹) • w.val j i)) =
              -(ε⁻¹ • ∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i) := by
          simp only [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Finset.sum_neg_distrib,
            ← Finset.smul_sum]
        have hS_blk : S i * blockDiag C⁻¹ i =
            1 + ε⁻¹ • ∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i := by
          rw [hsum_eq, ← sub_eq_add_neg] at hid
          exact sub_eq_iff_eq_add.mp hid.symm
        have hunit : IsUnit (S i).det := isUnit_iff_ne_zero.mpr (hS_pd i).det_pos.ne'
        calc blockDiag C⁻¹ i
            = ((S i)⁻¹ * S i) * blockDiag C⁻¹ i := by
              rw [Matrix.nonsing_inv_mul (S i) hunit, Matrix.one_mul]
          _ = (S i)⁻¹ * (S i * blockDiag C⁻¹ i) := Matrix.mul_assoc _ _ _
          _ = _ := by rw [hS_blk]
      have hCij_le : ∀ j : Fin p, ‖blockOffDiag C i j‖ ≤ σMaxSq := fun j ↦ by
        have hsub := hC_pd.posSemidef.opNorm_submatrix_le i j
        rw [← blockOffDiag_def, ← blockDiag_def, ← blockDiag_def, hC_diag] at hsub
        refine hsub.trans ?_
        rw [← Real.sqrt_mul_self hσMax]
        exact Real.sqrt_le_sqrt (mul_le_mul (hS_norm i) (hS_norm j) (norm_nonneg _) hσMax)
      have hsum_le :
          ‖∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i‖ ≤
            δMax * σMaxSq := by
        calc ‖∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i‖
            ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), ‖blockOffDiag C i j * w.val j i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), ‖blockOffDiag C i j‖ * ‖w.val j i‖ :=
              Finset.sum_le_sum fun j _ ↦ Matrix.l2_opNorm_mul _ _
          _ ≤ ∑ j ∈ Finset.univ.filter (· ≠ i), σMaxSq * ‖w.val i j‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [w.symm j i, ← Matrix.conjTranspose_eq_transpose_of_trivial,
                Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right (hCij_le j) (norm_nonneg _)
          _ = σMaxSq * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ := by
              rw [← Finset.mul_sum]
          _ ≤ σMaxSq * δMax := mul_le_mul_of_nonneg_left (hδ i) hσMax
          _ = δMax * σMaxSq := mul_comm _ _
      rw [heq]
      calc ‖(S i)⁻¹ * (1 + ε⁻¹ •
              ∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i)‖
          ≤ ‖(S i)⁻¹‖ * ‖1 + ε⁻¹ •
              ∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ σMinSq⁻¹ * (‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ +
              ε⁻¹ * ‖∑ j ∈ Finset.univ.filter (· ≠ i), blockOffDiag C i j * w.val j i‖) := by
            refine mul_le_mul (hSi_inv i) ?_ (norm_nonneg _) (inv_nonneg.mpr hσMin.le)
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        _ ≤ σMinSq⁻¹ * (1 + ε⁻¹ * (δMax * σMaxSq)) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add Matrix.l2_opNorm_one_le (mul_le_mul_of_nonneg_left hsum_le
                (inv_nonneg.mpr hε.le))) (inv_nonneg.mpr hσMin.le)
        _ = σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) := by rw [div_eq_inv_mul]
    have hCinv_symm : C⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC_pd.inv.isHermitian
    refine l2_opNorm_le_max_row_sum_block hCinv_symm hbound_nonneg fun i ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), blockOffDiag_self, ← Finset.filter_ne']
    have hoff : ∑ j ∈ Finset.univ.filter (· ≠ i), ‖blockOffDiag C⁻¹ i j‖ ≤ δMax / ε := by
      calc ∑ j ∈ Finset.univ.filter (· ≠ i), ‖blockOffDiag C⁻¹ i j‖
          = ∑ j ∈ Finset.univ.filter (· ≠ i), ε⁻¹ * ‖w.val i j‖ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_filter.mp hj).2.symm
            rw [blockOffDiag_inv_weightedSolution w hε hS_pd hij, neg_smul, norm_neg, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        _ = ε⁻¹ * ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ := by rw [← Finset.mul_sum]
        _ ≤ ε⁻¹ * δMax := mul_le_mul_of_nonneg_left (hδ i) (inv_nonneg.mpr hε.le)
        _ = δMax / ε := by ring
    exact add_le_add (hblk_diag i) hoff
  · have : IsEmpty (Fin p × Fin d) := by
      simp only [not_and_or, not_lt, Nat.le_zero] at hpd
      rcases hpd with rfl | rfl <;> infer_instance
    have h0 : (weightedSolution w S ε)⁻¹ = 0 := Subsingleton.elim _ _
    rwa [h0, norm_zero]

/-- Quantitative marginal differential operator norm bound (`prop:bound-diff`, `eq:bound-diff`):
`\|d\varphi_{\underline{\Sigma}, \underline{w}}\|_{\mathrm{op}} \leq
\frac{\lambda_+}{\sigma_{\min}^2} \sqrt{1 + \frac{\delta_{\max}(\sigma_{\min}^2 +
\sigma_{\max}^2)}{\varepsilon}}`. -/
theorem opNorm_marginalDeriv_le {p d : ℕ} (w : WeightTuple p d) {S : SymTuple p d}
    {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq) (hδ0 : 0 ≤ δMax)
    (hS : (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, ∑ j ∈ Finset.univ.filter (· ≠ i), ‖w.val i j‖ ≤ δMax) :
    ‖marginalDeriv w S ε‖ ≤
      (lambdaPlus p δMax σMaxSq ε / σMinSq) *
        Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) := by
  have hS_pd : S ∈ SymTuple.posDefDomain p d :=
    mem_posDefDomain_iff.mpr (posDef_of_spectralBand hσMin hS)
  have hC_eq : (jointSolMap p d ε (S, w)).val = weightedSolution w (fun i ↦ (S i).val) ε :=
    jointSolMap_val w hε hS_pd
  have hspec := opNorm_marginalDeriv_le_spectral w hε hσMin hS
  have hC_le : ‖(jointSolMap p d ε (S, w)).val‖ ≤ lambdaPlus p δMax σMaxSq ε :=
    hC_eq ▸ l2_opNorm_weightedSolution_le_lambdaPlus w hε hσMin hσMax hS hδ
  have hCinv_le : ‖(jointSolMap p d ε (S, w)).val⁻¹‖ ≤
      σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) + δMax / ε :=
    hC_eq ▸ l2_opNorm_inv_weightedSolution_le w hε hσMin hσMax hδ0 hS hδ
  have hsqrt_le : Real.sqrt (‖(jointSolMap p d ε (S, w)).val⁻¹‖ / σMinSq) ≤
      σMinSq⁻¹ * Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) := by
    have halg : (σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) + δMax / ε) / σMinSq =
        (σMinSq⁻¹) ^ 2 * (1 + δMax * (σMinSq + σMaxSq) / ε) := by
      field_simp [hσMin.ne', hε.ne']
      ring
    calc Real.sqrt (‖(jointSolMap p d ε (S, w)).val⁻¹‖ / σMinSq)
        ≤ Real.sqrt ((σMinSq⁻¹ * (1 + δMax * σMaxSq / ε) + δMax / ε) / σMinSq) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hCinv_le hσMin.le)
      _ = Real.sqrt ((σMinSq⁻¹) ^ 2 * (1 + δMax * (σMinSq + σMaxSq) / ε)) := by rw [halg]
      _ = Real.sqrt ((σMinSq⁻¹) ^ 2) * Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = σMinSq⁻¹ * Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) := by
          rw [Real.sqrt_sq (inv_nonneg.mpr hσMin.le)]
  calc ‖marginalDeriv w S ε‖
      ≤ ‖(jointSolMap p d ε (S, w)).val‖ *
          Real.sqrt (‖(jointSolMap p d ε (S, w)).val⁻¹‖ / σMinSq) := hspec
    _ ≤ lambdaPlus p δMax σMaxSq ε *
          (σMinSq⁻¹ * Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε)) :=
        mul_le_mul hC_le hsqrt_le (Real.sqrt_nonneg _) (lambdaPlus_nonneg hσMax hε.le)
    _ = (lambdaPlus p δMax σMaxSq ε / σMinSq) *
          Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) := by
        rw [div_eq_mul_inv]; ring

/-- Graph specialization of `opNorm_marginalDeriv_le` for `defaultGraphWeights G d`
(`prop:bound-diff`, `eq:bound-diff`). -/
theorem opNorm_graphMarginalDeriv_le {p : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (d : ℕ) {S : SymTuple p d} {ε σMinSq σMaxSq δMax : ℝ}
    (hε : 0 < ε) (hσMin : 0 < σMinSq) (hσMax : 0 ≤ σMaxSq) (hδ0 : 0 ≤ δMax)
    (hS : (fun i ↦ (S i).val) ∈ SpectralBandSet p d σMinSq σMaxSq)
    (hδ : ∀ i : Fin p, (G.degree i : ℝ) ≤ δMax) :
    ‖marginalDeriv (defaultGraphWeights G d) S ε‖ ≤
      (lambdaPlus p δMax σMaxSq ε / σMinSq) *
        Real.sqrt (1 + δMax * (σMinSq + σMaxSq) / ε) := by
  refine opNorm_marginalDeriv_le (defaultGraphWeights G d) hε hσMin hσMax hδ0 hS fun i ↦ ?_
  calc ∑ j ∈ Finset.univ.filter (· ≠ i), ‖(defaultGraphWeights G d).val i j‖
      ≤ ∑ j : Fin p, if G.Adj i j then (1 : ℝ) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hadj : G.Adj i j <;> by_cases hne : j ≠ i <;>
          simp [defaultGraphWeights_val, hadj, hne, Matrix.l2_opNorm_one_le]
    _ = (G.degree i : ℝ) := by
        simp [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    _ ≤ δMax := hδ i

end SpectralBounds

end

end Papers.arxiv_2610_40070
