module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12756.VonNeumannEquality

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shared-SVD Extraction for Isotropic Rank-`r` Targets

Shared-SVD extraction (`exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`),
orthonormal-pair form (`exists_orth_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`),
positive-semidefinite factor form (`exists_posSemidef_of_trace_eq_neg_gamma_mul_nuclearNorm`),
and sharpness counterexample (`not_exists_diagonal_shared_svd_fixed_uv_fin_two`).

## Main declarations

* `exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`,
  `exists_orth_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`,
  `exists_posSemidef_of_trace_eq_neg_gamma_mul_nuclearNorm`,
  `not_exists_diagonal_shared_svd_fixed_uv_fin_two`.

## Source correspondence

Corresponds to the shared-SVD equality extraction in `\label{lem:von_neumann_rectangular}`
and Step 5 of `\label{thm:single_block_perm}` in `main.tex`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

section SharedSVD

/-- **Shared-SVD extraction for isotropic rank-`r` target (rotated inner basis)**: if
`C = U * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Vᵀ` with `0 < γ`, `Uᵀ * U = 1`, `Vᵀ * V = 1`,
`(Cᵀ * X).trace = -γ * nuclearNorm X`, and `X.rank ≤ r`, then there exist an orthogonal matrix
`O : Matrix (Fin r) (Fin r) ℝ` (`Oᵀ * O = 1`) and a nonnegative nonincreasing vector
`sigmaX : Fin r → ℝ` such that `C = (U * O) * (γ • 1) * (V * O)ᵀ` and
`X = -((U * O) * Matrix.diagonal sigmaX * (V * O)ᵀ)`.

The orthogonal change of basis `O` within the `r`-dimensional singular subspace is genuinely
necessary when `r ≥ 2` (`not_exists_diagonal_shared_svd_fixed_uv_fin_two`), because `C` has a
repeated singular value `γ` of multiplicity `r`. -/
theorem exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm {m n r : ℕ}
    {C X : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : C = U * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Vᵀ)
    (htr : (Cᵀ * X).trace = -γ * nuclearNorm X) (hrank : X.rank ≤ r) :
    ∃ (O : Matrix (Fin r) (Fin r) ℝ) (sigmaX : Fin r → ℝ),
      Oᵀ * O = 1 ∧ (∀ i, 0 ≤ sigmaX i) ∧ Antitone sigmaX ∧
      C = (U * O) * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * (V * O)ᵀ ∧
      X = -((U * O) * Matrix.diagonal sigmaX * (V * O)ᵀ) := by
  by_cases hX0 : X = 0
  · refine ⟨1, 0, by simp, fun _ ↦ le_rfl, antitone_const, ?_, ?_⟩
    · simpa only [Matrix.mul_one] using hC
    · simp [hX0]
  · have hrm : r ≤ m := rank_le_of_transpose_mul_self_eq_one hU
    have hrn : r ≤ n := rank_le_of_transpose_mul_self_eq_one hV
    have hrmn : r ≤ min m n := le_min hrm hrn
    obtain ⟨U_full, hU_full, hU_sub⟩ := exists_orthogonal_extension hrm hU
    obtain ⟨V_full, hV_full, hV_sub⟩ := exists_orthogonal_extension hrn hV
    let sC : Fin (min m n) → ℝ := fun i ↦ if i.1 < r then γ else 0
    have hsC_nn : ∀ i, 0 ≤ sC i := fun i ↦ by dsimp [sC]; split_ifs <;> linarith
    have hsC_anti : Antitone sC := fun i j hij ↦ by
      dsimp [sC]; split_ifs with hi hj hj <;> first | exact le_rfl | exact hγ.le | omega
    have hC_full : C = U_full * rectDiag sC * V_fullᵀ := by
      have h1 : C = U * Matrix.diagonal (fun _ : Fin r ↦ γ) * Vᵀ := by
        rw [hC, Matrix.smul_one_eq_diagonal]
      rw [h1, ← hU_sub, ← hV_sub,
        ← mul_rectDiag_mul_transpose_of_submatrix hrm hrn U_full V_full]
      rfl
    have hsC_sv : ∀ i : Fin (min m n), (toEuclideanLin C).singularValues i = sC i :=
      singularValues_eq_of_rectDiag hU_full hV_full hsC_nn hsC_anti hC_full
    let sX : Fin (min m n) → ℝ := fun i ↦ (toEuclideanLin X).singularValues i
    have hsX_nn : ∀ i, 0 ≤ sX i := fun i ↦ (toEuclideanLin X).singularValues_nonneg i
    have hsX_anti : Antitone sX := fun i j hij ↦ (toEuclideanLin X).singularValues_antitone hij
    have hnn_X : nuclearNorm X = ∑ i : Fin r, sX (Fin.castLE hrmn i) := by
      rw [nuclearNorm_eq_sum_singularValues]
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Fintype.card (Fin n)) ↦ j.1 < r)
        (fun j _ hj ↦ by
          by_contra hlt
          have h0 : (toEuclideanLin X).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← rank_eq_finrank_range_toEuclideanLin]
            exact hrank.trans (Nat.le_of_not_lt hlt)
          exact hj (by simp [h0]))]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i _ ↦ ⟨⟨i.1, by simp [lt_of_lt_of_le i.2 hrn]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum_sv : ∑ i : Fin (min m n), sC i * sX i = γ * nuclearNorm X := by
      rw [hnn_X, Finset.mul_sum,
        ← Finset.sum_filter_of_ne (p := fun i : Fin (min m n) ↦ i.1 < r)
          (fun i _ hi ↦ by by_contra hlt; exact hi (by simp [sC, hlt]))]
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i _ ↦ ⟨Fin.castLE hrmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun i hi ↦ by simp [sC, (Finset.mem_filter.mp hi).2, sX])
    have habs : |(Cᵀ * X).trace| =
        ∑ i : Fin (min m n),
          (toEuclideanLin C).singularValues i * (toEuclideanLin X).singularValues i := by
      simp_rw [hsC_sv]
      rw [htr, hsum_sv, abs_mul, abs_of_neg (neg_lt_zero.mpr hγ), neg_neg,
        abs_of_nonneg (nuclearNorm_nonneg X)]
    have hnn_pos : 0 < nuclearNorm X :=
      lt_of_le_of_ne (nuclearNorm_nonneg X) (Ne.symm (mt nuclearNorm_eq_zero_iff.mp hX0))
    have htr_neg : (Cᵀ * X).trace < 0 := by rw [htr]; nlinarith
    obtain ⟨ε, U_v, V_v, hε, hU_v, hV_v, hC_v, hX_v⟩ :=
      (vonNeumann_abs_trace_eq_iff C X).mp habs
    have hε_neg : ε = -1 := by
      rcases hε with rfl | rfl
      · exfalso
        have hC_v_tr : Cᵀ = V_v * (rectDiag sC)ᵀ * U_vᵀ := by
          rw [hC_v, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
          congr 2
          exact congrArg (fun f ↦ (rectDiag f)ᵀ) (funext hsC_sv)
        have hpos_tr : (Cᵀ * X).trace = ∑ i : Fin (min m n), sC i * sX i := by
          rw [one_smul] at hX_v
          rw [hC_v_tr, hX_v]
          calc (V_v * (rectDiag sC)ᵀ * U_vᵀ * (U_v * rectDiag sX * V_vᵀ)).trace
              = (V_v * ((rectDiag sC)ᵀ * (U_vᵀ * U_v) * rectDiag sX) * V_vᵀ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (V_vᵀ * (V_v * ((rectDiag sC)ᵀ * rectDiag sX))).trace := by
                  rw [hU_v, Matrix.mul_one, Matrix.trace_mul_comm]
            _ = ((rectDiag sC)ᵀ * rectDiag sX).trace := by
                  rw [← Matrix.mul_assoc, hV_v, Matrix.one_mul]
            _ = ∑ i : Fin (min m n), sC i * sX i := trace_transpose_rectDiag_mul_rectDiag sC sX
        have hnn_tr : 0 ≤ (Cᵀ * X).trace :=
          hpos_tr ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsC_nn i) (hsX_nn i)
        linarith
      · rfl
    rw [hε_neg, neg_one_smul] at hX_v
    let U₁ : Matrix (Fin m) (Fin r) ℝ := U_v.submatrix id (Fin.castLE hrm)
    let V₁ : Matrix (Fin n) (Fin r) ℝ := V_v.submatrix id (Fin.castLE hrn)
    have hU₁ : U₁ᵀ * U₁ = 1 := by
      ext i j
      have hij := congrFun (congrFun hU_v (Fin.castLE hrm i)) (Fin.castLE hrm j)
      simpa only [U₁, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
        Fin.castLE_inj] using hij
    have hV₁ : V₁ᵀ * V₁ = 1 := by
      ext i j
      have hij := congrFun (congrFun hV_v (Fin.castLE hrn i)) (Fin.castLE hrn j)
      simpa only [V₁, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
        Fin.castLE_inj] using hij
    have hC_uv : C = γ • (U₁ * V₁ᵀ) := by
      have h1 : U_v * rectDiag sC * V_vᵀ = U₁ * Matrix.diagonal (fun _ : Fin r ↦ γ) * V₁ᵀ :=
        mul_rectDiag_mul_transpose_of_submatrix hrm hrn U_v V_v (fun _ ↦ γ)
      have h2 : C = U₁ * Matrix.diagonal (fun _ : Fin r ↦ γ) * V₁ᵀ := by
        calc C = U_v * rectDiag (fun i : Fin (min m n) ↦ (toEuclideanLin C).singularValues i) *
              V_vᵀ := hC_v
          _ = U_v * rectDiag sC * V_vᵀ := by congr 2; exact congrArg rectDiag (funext hsC_sv)
          _ = U₁ * Matrix.diagonal (fun _ : Fin r ↦ γ) * V₁ᵀ := h1
      rw [h2, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hC_uv0 : C = γ • (U * Vᵀ) := by
      rw [hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hUV_eq : U₁ * V₁ᵀ = U * Vᵀ := by
      apply smul_right_injective (Matrix (Fin m) (Fin n) ℝ) hγ.ne'
      exact hC_uv.symm.trans hC_uv0
    let O : Matrix (Fin r) (Fin r) ℝ := Uᵀ * U₁
    have hOV : O = Vᵀ * V₁ := by
      calc O = Uᵀ * U₁ * (V₁ᵀ * V₁) := by rw [hV₁, Matrix.mul_one]
        _ = Uᵀ * (U₁ * V₁ᵀ) * V₁ := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (U * Vᵀ) * V₁ := by rw [hUV_eq]
        _ = (Uᵀ * U) * Vᵀ * V₁ := by simp only [Matrix.mul_assoc]
        _ = Vᵀ * V₁ := by rw [hU, Matrix.one_mul]
    have hU₁_eq : U₁ = U * O := by
      calc U₁ = U₁ * (V₁ᵀ * V₁) := by rw [hV₁, Matrix.mul_one]
        _ = (U₁ * V₁ᵀ) * V₁ := by simp only [Matrix.mul_assoc]
        _ = (U * Vᵀ) * V₁ := by rw [hUV_eq]
        _ = U * (Vᵀ * V₁) := by simp only [Matrix.mul_assoc]
        _ = U * O := by rw [hOV]
    have hO : Oᵀ * O = 1 := by
      calc Oᵀ * O = Oᵀ * (Uᵀ * U) * O := by rw [hU, Matrix.mul_one]
        _ = (U * O)ᵀ * (U * O) := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = U₁ᵀ * U₁ := by rw [← hU₁_eq]
        _ = 1 := hU₁
    have hOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
    have hV₁_eq : V₁ = V * O := by
      have hOV₁ : O * V₁ᵀ = Vᵀ := by
        calc O * V₁ᵀ = Uᵀ * (U₁ * V₁ᵀ) := by simp only [O, Matrix.mul_assoc]
          _ = Uᵀ * (U * Vᵀ) := by rw [hUV_eq]
          _ = (Uᵀ * U) * Vᵀ := by simp only [Matrix.mul_assoc]
          _ = Vᵀ := by rw [hU, Matrix.one_mul]
      have hV₁O : V₁ * Oᵀ = V := by
        simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hOV₁
      calc V₁ = V₁ * (Oᵀ * O) := by rw [hO, Matrix.mul_one]
        _ = (V₁ * Oᵀ) * O := by simp only [Matrix.mul_assoc]
        _ = V * O := by rw [hV₁O]
    let sigmaX : Fin r → ℝ := fun i ↦ sX (Fin.castLE hrmn i)
    have hsigma_nn : ∀ i, 0 ≤ sigmaX i := fun i ↦ hsX_nn _
    have hsigma_anti : Antitone sigmaX := fun i j hij ↦ hsX_anti hij
    have hsX_eq_pad : (fun i : Fin (min m n) ↦ (toEuclideanLin X).singularValues i) =
        fun i : Fin (min m n) ↦ if h : i.1 < r then sigmaX ⟨i.1, h⟩ else 0 := by
      funext i
      split_ifs with hi
      · rfl
      · rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← rank_eq_finrank_range_toEuclideanLin]
        exact hrank.trans (Nat.le_of_not_lt hi)
    refine ⟨O, sigmaX, hO, hsigma_nn, hsigma_anti, ?_, ?_⟩
    · calc C = U * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Vᵀ := hC
        _ = U * (γ • (O * Oᵀ)) * Vᵀ := by rw [hOt]
        _ = (U * O) * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * (V * O)ᵀ := by
            simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.mul_assoc]
    · have hnegX : -X = (U * O) * Matrix.diagonal sigmaX * (V * O)ᵀ := by
        calc -X = U_v * rectDiag (fun i : Fin (min m n) ↦ (toEuclideanLin X).singularValues i) *
              V_vᵀ := hX_v
          _ = U_v * rectDiag (fun i : Fin (min m n) ↦ if h : i.1 < r then sigmaX ⟨i.1, h⟩ else 0) *
              V_vᵀ := by congr 2; exact congrArg rectDiag hsX_eq_pad
          _ = U₁ * Matrix.diagonal sigmaX * V₁ᵀ :=
              mul_rectDiag_mul_transpose_of_submatrix hrm hrn U_v V_v sigmaX
          _ = (U * O) * Matrix.diagonal sigmaX * (V * O)ᵀ := by rw [hU₁_eq, hV₁_eq]
      exact neg_eq_iff_eq_neg.mp hnegX

/-- **Shared-SVD extraction (existential orthonormal pair)**: under the hypotheses of
`exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`, there exist orthonormal-column factors
`U' : Matrix (Fin m) (Fin r) ℝ`, `V' : Matrix (Fin n) (Fin r) ℝ` and `sigmaX : Fin r → ℝ`
(`∀ i, 0 ≤ sigmaX i`, `Antitone sigmaX`) simultaneously giving an SVD of `C` and `-X`. -/
theorem exists_orth_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm {m n r : ℕ}
    {C X : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : C = U * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Vᵀ)
    (htr : (Cᵀ * X).trace = -γ * nuclearNorm X) (hrank : X.rank ≤ r) :
    ∃ (U' : Matrix (Fin m) (Fin r) ℝ) (V' : Matrix (Fin n) (Fin r) ℝ) (sigmaX : Fin r → ℝ),
      U'ᵀ * U' = 1 ∧ V'ᵀ * V' = 1 ∧ (∀ i, 0 ≤ sigmaX i) ∧ Antitone sigmaX ∧
      C = U' * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * V'ᵀ ∧
      X = -(U' * Matrix.diagonal sigmaX * V'ᵀ) := by
  obtain ⟨O, sigmaX, hO, hsigma_nn, hsigma_anti, hC', hX'⟩ :=
    exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm hγ hU hV hC htr hrank
  refine ⟨U * O, V * O, sigmaX, ?_, ?_, hsigma_nn, hsigma_anti, hC', hX'⟩
  · calc (U * O)ᵀ * (U * O) = Oᵀ * (Uᵀ * U) * O := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hO]
  · calc (V * O)ᵀ * (V * O) = Oᵀ * (Vᵀ * V) * O := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, hO]

/-- **Positive-semidefinite factor form in the fixed `(U, V)` basis**: under the hypotheses of
`exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm`, `X = -(U * M_X * Vᵀ)` for a positive
semidefinite matrix `M_X : Matrix (Fin r) (Fin r) ℝ` with `M_X.trace = nuclearNorm X`. -/
theorem exists_posSemidef_of_trace_eq_neg_gamma_mul_nuclearNorm {m n r : ℕ}
    {C X : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hC : C = U * (γ • (1 : Matrix (Fin r) (Fin r) ℝ)) * Vᵀ)
    (htr : (Cᵀ * X).trace = -γ * nuclearNorm X) (hrank : X.rank ≤ r) :
    ∃ M_X : Matrix (Fin r) (Fin r) ℝ,
      M_X.PosSemidef ∧ X = -(U * M_X * Vᵀ) ∧ M_X.trace = nuclearNorm X := by
  obtain ⟨O, sigmaX, hO, hsigma_nn, _, _, hX'⟩ :=
    exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm hγ hU hV hC htr hrank
  let M_X : Matrix (Fin r) (Fin r) ℝ := O * Matrix.diagonal sigmaX * Oᵀ
  have hM_psd : M_X.PosSemidef := by
    simpa only [M_X, conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hsigma_nn).mul_mul_conjTranspose_same O
  have hX_eq : X = -(U * M_X * Vᵀ) := by
    rw [hX']; simp only [M_X, transpose_mul, Matrix.mul_assoc]
  refine ⟨M_X, hM_psd, hX_eq, ?_⟩
  have htr_M : M_X.trace = ∑ i : Fin r, sigmaX i := by
    calc (O * Matrix.diagonal sigmaX * Oᵀ).trace
        = (Oᵀ * (O * Matrix.diagonal sigmaX)).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal sigmaX).trace := by rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
      _ = ∑ i : Fin r, sigmaX i := Matrix.trace_diagonal sigmaX
  have hnn_M : nuclearNorm M_X = ∑ i : Fin r, sigmaX i :=
    nuclearNorm_of_svd hO hO hsigma_nn
  rw [htr_M, ← hnn_M,
    show nuclearNorm M_X = nuclearNorm X by
      rw [show nuclearNorm X = nuclearNorm (U * M_X * Vᵀ) by rw [hX_eq, nuclearNorm_neg],
        nuclearNorm_mul_transpose_of_transpose_mul_self hV,
        nuclearNorm_mul_left_of_transpose_mul_self hU]]

/-- **Sharpness counterexample on `Fin 2`**: for fixed `(U, V)` in
`C = U * (γ • 1) * Vᵀ` with `r ≥ 2`, `X` need not be diagonal in the unrotated `(U, V)` basis,
so the orthogonal rotation `O` in `exists_shared_svd_of_trace_eq_neg_gamma_mul_nuclearNorm` is
strictly necessary. -/
theorem not_exists_diagonal_shared_svd_fixed_uv_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
    (0 : ℝ) < 1 ∧ Uᵀ * U = 1 ∧ C = U * ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Uᵀ ∧
      (Cᵀ * X).trace = -(1 : ℝ) * nuclearNorm X ∧ X.rank ≤ 2 ∧
      ¬ ∃ sigmaX : Fin 2 → ℝ, X = -(U * Matrix.diagonal sigmaX * Uᵀ) := by
  intro U C X
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (1 / √2 : ℝ) else -1 / √2) else (1 / √2 : ℝ)
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 else 1
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num
  have hX_neg : -X = Q * Matrix.diagonal d * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Q, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num
  have hnn : nuclearNorm X = 4 := by
    rw [← nuclearNorm_neg, hX_neg,
      nuclearNorm_of_svd hQ hQ (fun i ↦ by fin_cases i <;> norm_num [d]),
      Fin.sum_univ_two]
    norm_num [d]
  refine ⟨zero_lt_one, by simp [U], by simp [C, U], ?_, ?_, ?_⟩
  · rw [hnn]
    simp [C, X, Matrix.trace]
    norm_num
  · simpa using X.rank_le_card_width
  · rintro ⟨sigmaX, hX⟩
    have h01 := congrFun (congrFun hX 0) 1
    simp [X, U, Matrix.diagonal] at h01


end SharedSVD

end Papers.arxiv_2605_12756
