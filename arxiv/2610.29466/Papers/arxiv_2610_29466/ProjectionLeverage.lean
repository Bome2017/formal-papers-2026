module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Papers.arxiv_2610_29466.RowNormSampling

/-!
# Projection Leverage Scores and Surrogate Distribution Comparison

This module formalizes, under standard Lean axioms, Moore–Penrose projection leverage scores
(`\eqref{sum_lvg_scores}`) and the minimum-singular-value lower bound comparing joint
leverage-score weights against `CR-MM` row-norm sampling weights from
Sections 2.1 and 3.1 of Charalambides, Pilanci, and Hero (`arXiv:2610.29466v1`).

## Main declarations

- `Papers.arxiv_2610_29466.projLeverageScore`,
  `Papers.arxiv_2610_29466.projLeverageScore_nonneg`,
  `Papers.arxiv_2610_29466.projLeverageScore_le_one`,
  `Papers.arxiv_2610_29466.sum_projLeverageScore_eq_rank`,
  `Papers.arxiv_2610_29466.sum_projLeverageScore_le_dim`: projection leverage scores via the
  Moore–Penrose pseudoinverse and their trace-rank identity `\eqref{sum_lvg_scores}`.
- `Papers.arxiv_2610_29466.projLeverageScore_eq_leverageScore_of_orthonormal`,
  `Papers.arxiv_2610_29466.projLeverageScore_eq_leverageScore_of_eq_mul`: agreement with
  orthonormal-basis row-norm leverage scores.
- `Papers.arxiv_2610_29466.lemma_dist`,
  `Papers.arxiv_2610_29466.lemma_dist_canonicalThinSVD`: unconditional leverage-score vs.
  `CR-MM` weight comparison.

## Source correspondence

- `latex_version.tex`, Section 2.1 (`\eqref{sum_lvg_scores}`) and
  Section 3.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- The `i`-th **projection leverage score** `(M * M.pinv) i i` of
`M : Matrix (Fin N) (Fin d) ℝ`. -/
def projLeverageScore {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) : ℝ :=
  (M * M.pinv) i i

/-- Definitional expansion of `projLeverageScore`. -/
theorem projLeverageScore_def {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    projLeverageScore M i = (M * M.pinv) i i := by rfl

@[simp, grind =]
theorem projLeverageScore_zero {N d : ℕ} (i : Fin N) :
    projLeverageScore (0 : Matrix (Fin N) (Fin d) ℝ) i = 0 := by
  simp [projLeverageScore]

@[simp, grind =]
theorem projLeverageScore_one {N : ℕ} (i : Fin N) :
    projLeverageScore (1 : Matrix (Fin N) (Fin N) ℝ) i = 1 := by
  simp [projLeverageScore]

private lemma mul_pinv_isSymm_and_idemp {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) :
    (M * M.pinv).IsSymm ∧ (M * M.pinv) * (M * M.pinv) = M * M.pinv := by
  refine ⟨isHermitian_iff_isSymm.mp (isHermitian_mul_pinv M), ?_⟩
  rw [← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Each projection leverage score `projLeverageScore M i` is nonnegative. -/
theorem projLeverageScore_nonneg {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    0 ≤ projLeverageScore M i := by
  obtain ⟨hSymm, hIdemp⟩ := mul_pinv_isSymm_and_idemp M
  have hP : M * M.pinv = (M * M.pinv)ᵀ * (M * M.pinv) := by
    rw [hSymm.eq, hIdemp]
  have hpsd : (M * M.pinv).PosSemidef := by
    rw [hP]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (M * M.pinv)
  have hq := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
  simpa [projLeverageScore, dotProduct, mulVec, Pi.single_apply] using hq

/-- Each projection leverage score `projLeverageScore M i` is at most `1`. -/
theorem projLeverageScore_le_one {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (i : Fin N) :
    projLeverageScore M i ≤ 1 := by
  obtain ⟨hSymm, hIdemp⟩ := mul_pinv_isSymm_and_idemp M
  have hpsd : ((1 : Matrix (Fin N) (Fin N) ℝ) - M * M.pinv).PosSemidef := by
    have hfac : (1 : Matrix (Fin N) (Fin N) ℝ) - M * M.pinv =
        ((1 : Matrix (Fin N) (Fin N) ℝ) - M * M.pinv)ᴴ *
          ((1 : Matrix (Fin N) (Fin N) ℝ) - M * M.pinv) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial, hSymm.eq,
        sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hIdemp,
        sub_self, sub_zero]
    rw [hfac]
    exact posSemidef_conjTranspose_mul_self _
  have hq := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℝ))
  have hval : (star (Pi.single i (1 : ℝ)) ⬝ᵥ
      ((1 : Matrix (Fin N) (Fin N) ℝ) - M * M.pinv) *ᵥ Pi.single i (1 : ℝ)) =
      1 - projLeverageScore M i := by
    simp [projLeverageScore, dotProduct, mulVec, Pi.single_apply, Matrix.one_apply]
  linarith [show (0 : ℝ) ≤ 1 - projLeverageScore M i from hval ▸ hq]

/-- The sum of all projection leverage scores of `M` equals `(M.rank : ℝ)`. -/
theorem sum_projLeverageScore_eq_rank {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) :
    ∑ i : Fin N, projLeverageScore M i = (M.rank : ℝ) := by
  let P : Matrix (Fin N) (Fin N) ℝ := M * M.pinv
  obtain ⟨hSymm, hIdemp⟩ := mul_pinv_isSymm_and_idemp M
  have hH : P.IsHermitian := isHermitian_iff_isSymm.mpr hSymm
  have hrank_P : P.rank = M.rank := (isReflexiveInverse_pinv M).isInnerInverse.rank_mul_left
  have heig_idemp (k : Fin N) : hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 1 := by
    let v : EuclideanSpace ℝ (Fin N) := hH.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one k
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      norm_num at hv_norm
    have heig1 : P.toEuclideanLin v = hH.eigenvalues k • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul] using
        hH.mulVec_eigenvectorBasis k
    have heig2 : P.toEuclideanLin (P.toEuclideanLin v) = P.toEuclideanLin v := by
      apply WithLp.ofLp_injective 2
      simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp]
      rw [mulVec_mulVec, hIdemp]
    rw [heig1, map_smul, heig1, smul_smul, ← sub_eq_zero, ← sub_smul] at heig2
    have hcoeff : hH.eigenvalues k * hH.eigenvalues k - hH.eigenvalues k = 0 :=
      (smul_eq_zero.mp heig2).resolve_right hv_ne
    have hfac : hH.eigenvalues k * (hH.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum : ∑ i : Fin N, projLeverageScore M i = P.trace := by
    simp [projLeverageScore, P, Matrix.trace]
  rw [hsum, hH.trace_eq_sum_eigenvalues, ← hrank_P, hH.rank_eq_card_non_zero_eigs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hfilt :
      ∑ k : Fin N, hH.eigenvalues k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ hH.eigenvalues k ≠ 0), (1 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ hH.eigenvalues k ≠ 0)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ hH.eigenvalues k ≠ 0),
        hH.eigenvalues k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, not_not] at hk
      exact hk.2
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : hH.eigenvalues k ≠ 0 := (Finset.mem_filter.mp hk).2
    exact (heig_idemp k).resolve_left hne
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]

/-- Dimension upper bound `∑ i, projLeverageScore M i ≤ d` for `M : Matrix (Fin N) (Fin d) ℝ`. -/
theorem sum_projLeverageScore_le_dim {N d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) :
    ∑ i : Fin N, projLeverageScore M i ≤ (d : ℝ) := by
  rw [sum_projLeverageScore_eq_rank]
  exact_mod_cast (by simpa only [Fintype.card_fin] using M.rank_le_card_width)

/-- For `U : Matrix (Fin N) (Fin d) ℝ` with orthonormal columns (`Uᵀ * U = 1`), the projection
leverage score `projLeverageScore U i` agrees with `leverageScore U i`. -/
theorem projLeverageScore_eq_leverageScore_of_orthonormal {N d : ℕ}
    {U : Matrix (Fin N) (Fin d) ℝ} (hU : Uᵀ * U = 1) (i : Fin N) :
    projLeverageScore U i = leverageScore U i := by
  have hpinv : U.pinv = Uᵀ := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    · rw [hU, Matrix.one_mul]
    · rw [IsHermitian, conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose]
      simp [conjTranspose_eq_transpose_of_trivial]
    · rw [hU]
      exact isHermitian_one
  rw [projLeverageScore_def, hpinv, Matrix.mul_apply, leverageScore_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq]

/-- If `M = U * R` with `Uᵀ * U = 1` and `M.toEuclideanLin` injective, then
`projLeverageScore M i = leverageScore U i`. -/
theorem projLeverageScore_eq_leverageScore_of_eq_mul {N d : ℕ}
    {M U : Matrix (Fin N) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (hM : M = U * R) (hinj : Function.Injective M.toEuclideanLin)
    (i : Fin N) :
    projLeverageScore M i = leverageScore U i := by
  have hR_inj : Function.Injective R.toEuclideanLin := by
    intro x y hxy
    apply hinj
    apply WithLp.ofLp_injective 2
    have h1 : M *ᵥ x.ofLp = U *ᵥ (R *ᵥ x.ofLp) := by rw [hM, Matrix.mulVec_mulVec]
    have h2 : M *ᵥ y.ofLp = U *ᵥ (R *ᵥ y.ofLp) := by rw [hM, Matrix.mulVec_mulVec]
    have hR : R *ᵥ x.ofLp = R *ᵥ y.ofLp := congrArg WithLp.ofLp hxy
    simp only [toEuclideanLin, toLpLin_apply, h1, h2, hR]
  have hR_unit : IsUnit R := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have := hR_inj (congrArg (WithLp.toLp 2) hxy)
    exact congrArg WithLp.ofLp this
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
  have hM_inj_mv : Function.Injective M.mulVec := by
    intro x y hxy
    exact congrArg WithLp.ofLp (hinj (congrArg (WithLp.toLp 2) hxy))
  have hpinv : M.pinv = R⁻¹ * Uᵀ := by
    rw [pinv_eq_of_mulVec_injective hM_inj_mv]
    have hMM : Mᴴ * M = Rᵀ * R := by
      rw [conjTranspose_eq_transpose_of_trivial, hM, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
    have hRt_det : IsUnit (Rᵀ).det := by simpa only [det_transpose] using hR_det
    rw [hMM, conjTranspose_eq_transpose_of_trivial, hM, transpose_mul,
      Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (Rᵀ)⁻¹,
      nonsing_inv_mul Rᵀ hRt_det, Matrix.one_mul]
  have hP : M * M.pinv = U * Uᵀ := by
    rw [hpinv, hM, Matrix.mul_assoc, ← Matrix.mul_assoc R,
      mul_nonsing_inv R hR_det, Matrix.one_mul]
  rw [projLeverageScore_def, hP, Matrix.mul_apply, leverageScore_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq]

private lemma sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq_of_injective {N d : ℕ}
    {M U : Matrix (Fin N) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (hM : M = U * R) (hinj : Function.Injective M.toEuclideanLin)
    (i : Fin N) :
    Real.sqrt (leverageScore U i) * M.minSingularValue ≤ Real.sqrt (rowNormSq (M i)) := by
  by_cases hd : d = 0
  · subst hd
    simp [leverageScore_def, rowNormSq_def]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hR_inj : Function.Injective R.toEuclideanLin := by
      intro x y hxy
      apply hinj
      apply WithLp.ofLp_injective 2
      have h1 : M *ᵥ x.ofLp = U *ᵥ (R *ᵥ x.ofLp) := by rw [hM, Matrix.mulVec_mulVec]
      have h2 : M *ᵥ y.ofLp = U *ᵥ (R *ᵥ y.ofLp) := by rw [hM, Matrix.mulVec_mulVec]
      have hR : R *ᵥ x.ofLp = R *ᵥ y.ofLp := congrArg WithLp.ofLp hxy
      simp only [toEuclideanLin, toLpLin_apply, h1, h2, hR]
    have hR_unit : IsUnit R := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro x y hxy
      exact congrArg WithLp.ofLp (hR_inj (congrArg (WithLp.toLp 2) hxy))
    have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
    have hU_row : U i = R⁻¹ᵀ *ᵥ (M i) := by
      have hUR : M * R⁻¹ = U := by
        rw [hM, Matrix.mul_assoc, mul_nonsing_inv R hR_det, Matrix.mul_one]
      ext j
      have hij : (M * R⁻¹) i j = U i j := congrFun (congrFun hUR i) j
      rw [Matrix.mul_apply] at hij
      simpa only [mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hij.symm
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M i)
    have hw_norm : ‖w‖ = Real.sqrt (rowNormSq (M i)) := by
      rw [EuclideanSpace.norm_eq, rowNormSq_def]
      refine congrArg Real.sqrt ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, Real.norm_eq_abs, sq_abs]
    have hU_norm : ‖(R⁻¹ᵀ).toEuclideanLin w‖ = Real.sqrt (leverageScore U i) := by
      rw [EuclideanSpace.norm_eq, leverageScore_def]
      refine congrArg Real.sqrt ?_
      simp only [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hU_row j
      simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, w] using congrArg (· ^ 2) hj.symm
    have hnorm_RinvT : ‖R⁻¹ᵀ‖ = ‖R⁻¹‖ := by
      rw [← l2_opNorm_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    have hmin_pos : 0 < M.minSingularValue :=
      M.minSingularValue_pos_iff.mpr ⟨⟨⟨0, hd_pos⟩⟩, hinj⟩
    have hRinv_le : ‖R⁻¹‖ ≤ M.minSingularValue⁻¹ := by
      rw [← l2_opNorm_toEuclideanCLM]
      refine (toEuclideanCLM (n := Fin d) (𝕜 := ℝ) R⁻¹).opNorm_le_bound
        (inv_nonneg.mpr M.minSingularValue_nonneg) fun y ↦ ?_
      let x : EuclideanSpace ℝ (Fin d) := (R⁻¹).toEuclideanLin y
      have hRx : R.toEuclideanLin x = y := by
        apply WithLp.ofLp_injective 2
        change R *ᵥ (R⁻¹ *ᵥ y.ofLp) = y.ofLp
        rw [mulVec_mulVec, mul_nonsing_inv R hR_det, one_mulVec]
      have hMx : ‖M.toEuclideanLin x‖ = ‖y‖ := by
        rw [← hRx]
        have h1 : M.toEuclideanLin x = U.toEuclideanLin (R.toEuclideanLin x) := by
          apply WithLp.ofLp_injective 2
          simp [hM, Matrix.mulVec_mulVec]
        rw [h1]
        have h2 := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin N) (Fin N) ℝ)
          (R.toEuclideanLin x)
        rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hU] at h2
        have hsq : ‖U.toEuclideanLin (R.toEuclideanLin x)‖ ^ 2 = ‖R.toEuclideanLin x‖ ^ 2 := by
          simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply,
            inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq] using h2
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hcoerc := M.minSingularValue_mul_norm_le x
      rw [hMx] at hcoerc
      have hle : ‖x‖ ≤ M.minSingularValue⁻¹ * ‖y‖ := (le_inv_mul_iff₀ hmin_pos).mpr hcoerc
      simpa only [x, toEuclideanCLM_apply] using hle
    calc
      Real.sqrt (leverageScore U i) * M.minSingularValue
          = ‖(R⁻¹ᵀ).toEuclideanLin w‖ * M.minSingularValue := by rw [hU_norm]
      _ ≤ (‖R⁻¹ᵀ‖ * ‖w‖) * M.minSingularValue :=
            mul_le_mul_of_nonneg_right ((R⁻¹ᵀ).l2_opNorm_mulVec w) M.minSingularValue_nonneg
      _ ≤ (M.minSingularValue⁻¹ * ‖w‖) * M.minSingularValue := by
            rw [hnorm_RinvT]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hRinv_le (norm_nonneg _)) M.minSingularValue_nonneg
      _ = ‖w‖ := by
            rw [mul_comm (M.minSingularValue⁻¹), mul_assoc, inv_mul_cancel₀ hmin_pos.ne', mul_one]
      _ = Real.sqrt (rowNormSq (M i)) := hw_norm

/-- Unconditional row-norm lower bound: for any factorization `M = U * R` with `Uᵀ * U = 1`,
`√(leverageScore U i) * M.minSingularValue ≤ √(rowNormSq (M i))`. -/
theorem sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq {N d : ℕ}
    {M U : Matrix (Fin N) (Fin d) ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (hM : M = U * R) (i : Fin N) :
    Real.sqrt (leverageScore U i) * M.minSingularValue ≤ Real.sqrt (rowNormSq (M i)) := by
  by_cases hd : d = 0
  · subst hd
    simp [leverageScore_def, rowNormSq_def]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    by_cases hinj : Function.Injective M.toEuclideanLin
    · exact sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq_of_injective hU hM hinj i
    · have hnot_pos : ¬ 0 < M.minSingularValue := fun hpos ↦
        hinj (M.minSingularValue_pos_iff.mp hpos).2
      have hzero : M.minSingularValue = 0 :=
        le_antisymm (not_lt.mp hnot_pos) M.minSingularValue_nonneg
      rw [hzero, mul_zero]
      exact Real.sqrt_nonneg _

/-- **Leverage-score vs. `CR-MM` sampling weight comparison**: for any `A = U_A * R_A` and
`B = U_B * R_B` with orthonormal columns `U_Aᵀ * U_A = 1`, `U_Bᵀ * U_B = 1`, and any `φ > 0`,
`τ > 0`, `i : Fin N`,
`(√(ℓ_i(U_A) * ℓ_i(U_B)) / τ) * (σ_min(A) * σ_min(B) * τ / φ) ≤ ‖A_{(i)}‖₂ * ‖B_{(i)}‖₂ / φ`. -/
theorem lemma_dist {N L M : ℕ} (A U_A : Matrix (Fin N) (Fin L) ℝ)
    (B U_B : Matrix (Fin N) (Fin M) ℝ) (R_A : Matrix (Fin L) (Fin L) ℝ)
    (R_B : Matrix (Fin M) (Fin M) ℝ)
    (hUA : U_Aᵀ * U_A = 1) (hUB : U_Bᵀ * U_B = 1)
    (hA : A = U_A * R_A) (hB : B = U_B * R_B)
    {φ τ : ℝ} (hφ : 0 < φ) (hτ : 0 < τ) (i : Fin N) :
    (Real.sqrt (leverageScore U_A i * leverageScore U_B i) / τ) *
        (A.minSingularValue * B.minSingularValue * τ / φ) ≤
      Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / φ := by
  have h1 := sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq hUA hA i
  have h2 := sqrt_leverageScore_mul_minSingularValue_le_sqrt_rowNormSq hUB hB i
  have hprod :
      Real.sqrt (leverageScore U_A i * leverageScore U_B i) *
          (A.minSingularValue * B.minSingularValue) ≤
        Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) := by
    rw [Real.sqrt_mul (leverageScore_nonneg U_A i)]
    calc
      Real.sqrt (leverageScore U_A i) * Real.sqrt (leverageScore U_B i) *
          (A.minSingularValue * B.minSingularValue)
          = (Real.sqrt (leverageScore U_A i) * A.minSingularValue) *
              (Real.sqrt (leverageScore U_B i) * B.minSingularValue) := by ring
      _ ≤ Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) :=
            mul_le_mul h1 h2
              (mul_nonneg (Real.sqrt_nonneg _) B.minSingularValue_nonneg)
              (Real.sqrt_nonneg _)
  have hdiv :
      Real.sqrt (leverageScore U_A i * leverageScore U_B i) *
          (A.minSingularValue * B.minSingularValue) / φ ≤
        Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / φ :=
    div_le_div_of_nonneg_right hprod hφ.le
  refine le_of_eq_of_le ?_ hdiv
  field_simp [hτ.ne', hφ.ne']

/-- Canonical thin-SVD specialization of `lemma_dist` for tall matrices `L ≤ N` and `M ≤ N`
without auxiliary factor parameters. -/
theorem lemma_dist_canonicalThinSVD {N L M : ℕ} (hLN : L ≤ N) (hMN : M ≤ N)
    (A : Matrix (Fin N) (Fin L) ℝ) (B : Matrix (Fin N) (Fin M) ℝ)
    {φ τ : ℝ} (hφ : 0 < φ) (hτ : 0 < τ) (i : Fin N) :
    let D_A := (canonicalThinSVD A).castRank (min_eq_right hLN)
    let D_B := (canonicalThinSVD B).castRank (min_eq_right hMN)
    (Real.sqrt (leverageScore D_A.U i * leverageScore D_B.U i) / τ) *
        (A.minSingularValue * B.minSingularValue * τ / φ) ≤
      Real.sqrt (rowNormSq (A i)) * Real.sqrt (rowNormSq (B i)) / φ := by
  intro D_A D_B
  have hDA := (CompactSVD.isCompactSVD_iff D_A A).mp
    ((isOrderedThinSVD_canonicalThinSVD A).1.castRank (min_eq_right hLN))
  have hDB := (CompactSVD.isCompactSVD_iff D_B B).mp
    ((isOrderedThinSVD_canonicalThinSVD B).1.castRank (min_eq_right hMN))
  have hA : A = D_A.U * (Matrix.diagonal D_A.s * D_A.Vᵀ) := by
    simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDA.2.2.2
  have hB : B = D_B.U * (Matrix.diagonal D_B.s * D_B.Vᵀ) := by
    simpa only [CompactSVD.eval_def, Matrix.mul_assoc] using hDB.2.2.2
  exact lemma_dist A D_A.U B D_B.U (Matrix.diagonal D_A.s * D_A.Vᵀ)
    (Matrix.diagonal D_B.s * D_B.Vᵀ) hDA.1 hDB.1 hA hB hφ hτ i

end Papers.arxiv_2610_29466

end
