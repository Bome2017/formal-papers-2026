module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lazzarino, Katherine J. Pearce,
   Nathaniel Pritchard, "Efficient error estimators for Generalized Nyström", arXiv:2601.11493,
   https://arxiv.org/abs/2601.11493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11493.LeavePairAndTwinsOut
public import Papers.arxiv_2601_11493.LeaveRightOutAndExperiments

/-!
# Simultaneous Non-Vacuity Witnesses for Generalized Nyström Error Estimators

This module connects `Papers.arxiv_2601_11493.LeavePairAndTwinsOut` and
`Papers.arxiv_2601_11493.LeaveRightOutAndExperiments` by establishing simultaneous non-vacuity
witnesses across all three Generalized Nyström error estimators—Leave-Pair-Out (`naiveLPO`,
`fastLPO`, `fastLPOFrob`), Leave-Twins-Out (`naiveLTO`, `fastLTO`, `fastLTOFrob`), and
Leave-Right-Out (`Matrix.naiveLRO`, `Matrix.fastLRO`, `fastLROFrob`)—on the three benchmark matrix
families of Lazzarino, Pearce, and Pritchard,
*Efficient error estimators for Generalized Nyström* (`arXiv:2601.11493v1`), Section 4, inside
`namespace Papers.arxiv_2601_11493`:

1. **Exponentially decaying singular values (`exists_joint_lpo_lto_lro_expDecay_fin_two`)**:
   explicit non-diagonal `2 × 2` orthogonal factors `U, V : Matrix.unitaryGroup (Fin 2) ℝ` and
   non-diagonal sketches `Ω, Φ` on `expDecayMatrix U.1 V.1` where `Φᴴ * A * Ω` is invertible with
   all entries of `(Φᴴ * A * Ω)⁻¹` nonzero, and all six naive/fast/Frobenius estimator identities
   hold simultaneously.
2. **Chan matrix (`exists_joint_lpo_lto_lro_chanMatrix_fin_three`)**: explicit non-diagonal
   invertible `3 × 3` sketches `Φ` and `Ω` on `chanMatrix 3 ℝ` where `Φ 1 0 ≠ 0`, `Ω 1 0 ≠ 0`,
   every entry of `(Φᴴ * A * Ω)⁻¹` is nonzero, and all six estimator identities hold.
3. **2D advection-diffusion (`exists_joint_lpo_lto_lro_advectionDiffusion2D_fin_two` and
   `advectionDiffusion2D_grid18_nonSymm_isUnit`)**: joint LPO/LTO/LRO non-vacuity witness on the
   non-symmetric invertible `2 × 2` interior grid system `advectionDiffusion2D 2 1 (3 / 2) (3 / 2)`,
   together with non-symmetry and invertibility of the full `18 × 18` interior grid (`324 × 324`
   system) with `α = 1` and `u₁ = u₂ = 3 / 2`.

## Main declarations

- `Papers.arxiv_2601_11493.exists_joint_lpo_lto_lro_expDecay_fin_two`.
- `Papers.arxiv_2601_11493.exists_joint_lpo_lto_lro_chanMatrix_fin_three`.
- `Papers.arxiv_2601_11493.exists_joint_lpo_lto_lro_advectionDiffusion2D_fin_two`.
- `Papers.arxiv_2601_11493.advectionDiffusion2D_grid18_nonSymm_isUnit`.

## Source correspondence

Corresponds to `main_r.tex` (`arXiv:2601.11493v1`), Section 4 (Numerical Experiments):
- Experiment 1 (Exponentially decaying singular values):
  `exists_joint_lpo_lto_lro_expDecay_fin_two`.
- Experiment 2 (Chan matrix):
  `exists_joint_lpo_lto_lro_chanMatrix_fin_three`.
- Experiment 3 (Advection-diffusion discretization, Eqs. (4.1)–(4.2)):
  `exists_joint_lpo_lto_lro_advectionDiffusion2D_fin_two`,
  `advectionDiffusion2D_grid18_nonSymm_isUnit`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2601_11493

private lemma joint_lpo_lto_lro_of_qr {m n k : Type*} {s : ℕ}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n ℝ} {Ω : Matrix n (Fin s) ℝ} {Φ : Matrix m (Fin s) ℝ}
    {Q_Ω : Matrix m k ℝ} {R_Ω : Matrix k (Fin s) ℝ}
    (hH : IsUnit (Φᴴ * A * Ω))
    (hinv : ∀ j ℓ : Fin s, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0)
    (hAΩ : A * Ω = Q_Ω * R_Ω) (hQ : Q_Ω.IsUnitaryCols) :
    Function.Injective (Φᴴ * A * Ω).mulVec ∧
      (naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ = fastLPOFrob (Φᴴ * A * Ω)) ∧
      (naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) ∧
        naiveLTO A Ω Φ = fastLTOFrob (Φᴴ * A * Ω)) ∧
      (Matrix.naiveLRO A Ω Φ = Matrix.fastLRO R_Ω (Φᴴ * A * Ω) ∧
        Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω)) := by
  have hH_inj : Function.Injective (Φᴴ * A * Ω).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hH
  exact ⟨hH_inj,
    ⟨naiveLPO_eq_fastLPO A Ω Φ hH hinv, naiveLPO_eq_fastLPOFrob A Ω Φ hH hinv⟩,
    ⟨naiveLTO_eq_fastLTO A Ω Φ hH (fun j ↦ hinv j j),
      naiveLTO_eq_fastLTOFrob A Ω Φ hH (fun j ↦ hinv j j)⟩,
    ⟨Matrix.naiveLRO_eq_fastLRO hH_inj hAΩ hQ, naiveLRO_eq_fastLROFrob hH_inj hAΩ hQ⟩⟩

/-- **Simultaneous LPO, LTO, and LRO non-vacuity witness on a `2 × 2` exponentially decaying
singular value matrix**: for non-diagonal orthogonal `U, V : Matrix.unitaryGroup (Fin 2) ℝ`,
`A = expDecayMatrix U.1 V.1`, and non-diagonal sketches `Ω, Φ`, the core matrix `Φᴴ * A * Ω` is a
unit with every entry of `(Φᴴ * A * Ω)⁻¹` nonzero, and all six naive/fast/Frobenius estimator
identities hold simultaneously. -/
theorem exists_joint_lpo_lto_lro_expDecay_fin_two :
    ∃ (U V : Matrix.unitaryGroup (Fin 2) ℝ) (Ω Φ : Matrix (Fin 2) (Fin 2) ℝ),
      (let A : Matrix (Fin 2) (Fin 2) ℝ := expDecayMatrix U.1 V.1
      IsUnit (Φᴴ * A * Ω) ∧
      (∀ j ℓ : Fin 2, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      (naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ = fastLPOFrob (Φᴴ * A * Ω)) ∧
      (naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) ∧
        naiveLTO A Ω Φ = fastLTOFrob (Φᴴ * A * Ω)) ∧
      (∃ R_Ω : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.naiveLRO A Ω Φ = Matrix.fastLRO R_Ω (Φᴴ * A * Ω) ∧
        Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω))) := by
  let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
  let V₀ : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 13, 12 / 13; -12 / 13, 5 / 13]
  have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV₀_mem : V₀ ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hU₀_orth : U₀ᴴ * U₀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₀_mem
  have hV₀_orth : V₀ᴴ * V₀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV₀_mem
  let U : Matrix.unitaryGroup (Fin 2) ℝ := ⟨U₀, hU₀_mem⟩
  let V : Matrix.unitaryGroup (Fin 2) ℝ := ⟨V₀, hV₀_mem⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := expDecayMatrix U.1 V.1
  let B_Ω : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let B_Φ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := V.1 * B_Ω
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := U.1 * B_Φ
  let σ₀ : ℝ := expDecaySingularValue 0
  let σ₁ : ℝ := expDecaySingularValue 1
  have hσ₀ : σ₀ ≠ 0 := (expDecaySingularValue_pos 0).ne'
  have hσ₁ : σ₁ ≠ 0 := (expDecaySingularValue_pos 1).ne'
  have hσ₀₁ : σ₀ + σ₁ ≠ 0 :=
    (add_pos (expDecaySingularValue_pos 0) (expDecaySingularValue_pos 1)).ne'
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal (fun i : Fin 2 ↦ expDecaySingularValue i.1)
  have hA_eq : A = U₀ * D * V₀ᴴ := expDecayMatrix_def U.1 V.1
  have hH_mul : Φᴴ * A * Ω = B_Φᴴ * D * B_Ω := by
    calc Φᴴ * A * Ω
        = (B_Φᴴ * U₀ᴴ) * (U₀ * D * V₀ᴴ) * (V₀ * B_Ω) := by
            simp only [Φ, Ω, U, V, hA_eq, Matrix.conjTranspose_mul]
      _ = B_Φᴴ * (U₀ᴴ * U₀) * D * (V₀ᴴ * V₀) * B_Ω := by
            simp only [Matrix.mul_assoc]
      _ = B_Φᴴ * D * B_Ω := by
            rw [hU₀_orth, hV₀_orth, Matrix.mul_one, Matrix.mul_one]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![σ₀, σ₀; σ₀, σ₀ + σ₁]
  let H_inv : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(σ₀ + σ₁) / (σ₀ * σ₁), -σ₁⁻¹; -σ₁⁻¹, σ₁⁻¹]
  have hH_eq : Φᴴ * A * Ω = H := by
    rw [hH_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_Φ, D, B_Ω, H, σ₀, σ₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hHH_inv : H * H_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hσ₀, hσ₁]; ring
    · field_simp [hσ₁]; ring
    · field_simp [hσ₁]; ring
  have hH_invH : H_inv * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hσ₀, hσ₁]; ring
    · field_simp [hσ₀, hσ₁]; ring
    · field_simp [hσ₁]; ring
  have hH_unit : IsUnit (Φᴴ * A * Ω) := by
    rw [hH_eq]
    exact ⟨⟨H, H_inv, hHH_inv, hH_invH⟩, rfl⟩
  have hH_inv_eq : (Φᴴ * A * Ω)⁻¹ = H_inv := by
    rw [hH_eq]
    exact Matrix.inv_eq_right_inv hHH_inv
  have hinv_ne : ∀ j ℓ : Fin 2, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0 := by
    intro j ℓ
    rw [hH_inv_eq]
    fin_cases j <;> fin_cases ℓ
    · exact div_ne_zero hσ₀₁ (mul_ne_zero hσ₀ hσ₁)
    · exact neg_ne_zero.mpr (inv_ne_zero hσ₁)
    · exact neg_ne_zero.mpr (inv_ne_zero hσ₁)
    · exact inv_ne_zero hσ₁
  obtain ⟨Q_Ω, R_Ω, hQ, -, hAΩ⟩ := exists_qr_decomposition (A * Ω)
  obtain ⟨hH_inj, hlpo, hlto, hlro⟩ := joint_lpo_lto_lro_of_qr hH_unit hinv_ne hAΩ hQ
  exact ⟨U, V, Ω, Φ, hH_unit, hinv_ne, hH_inj, hlpo, hlto, R_Ω, hlro⟩

/-- **Simultaneous LPO, LTO, and LRO non-vacuity witness on the `3 × 3` Chan matrix**: for
`A = chanMatrix 3 ℝ` and non-diagonal invertible sketches `Φ` and `Ω`, we have `Φ 1 0 ≠ 0`,
`Ω 1 0 ≠ 0`, `Φᴴ * A * Ω` is a unit with all entries of `(Φᴴ * A * Ω)⁻¹` nonzero, and all six
naive/fast/Frobenius estimator identities hold simultaneously. -/
theorem exists_joint_lpo_lto_lro_chanMatrix_fin_three :
    ∃ (Ω Φ : Matrix (Fin 3) (Fin 3) ℝ),
      (let A : Matrix (Fin 3) (Fin 3) ℝ := chanMatrix 3 ℝ
      Φ 1 0 ≠ 0 ∧ Ω 1 0 ≠ 0 ∧
      IsUnit (Φᴴ * A * Ω) ∧
      (∀ j ℓ : Fin 3, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      (naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ = fastLPOFrob (Φᴴ * A * Ω)) ∧
      (naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) ∧
        naiveLTO A Ω Φ = fastLTOFrob (Φᴴ * A * Ω)) ∧
      (∃ R_Ω : Matrix (Fin 3) (Fin 3) ℝ,
        Matrix.naiveLRO A Ω Φ = Matrix.fastLRO R_Ω (Φᴴ * A * Ω) ∧
        Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω))) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := chanMatrix 3 ℝ
  let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (3 / 4 : ℝ) else -(1 / 4 : ℝ)
  let M_inv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else 1
  let Φ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
  let Ω : Matrix (Fin 3) (Fin 3) ℝ := chanMatrixInv 3 ℝ * Lᴴ * M
  have hA_inv : A * chanMatrixInv 3 ℝ = 1 := by
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_chanMatrix 3 ℝ)
    have hmul := Matrix.mul_nonsing_inv A hdet
    rwa [inv_chanMatrix 3 ℝ] at hmul
  have hΦL : Φᴴ * Lᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Φ, L, Matrix.mul_apply, Fin.sum_univ_three]
  have hH_eq : Φᴴ * A * Ω = M := by
    calc Φᴴ * A * Ω
        = Φᴴ * (A * chanMatrixInv 3 ℝ) * Lᴴ * M := by
            simp only [Ω, Matrix.mul_assoc]
      _ = (Φᴴ * Lᴴ) * M := by
            rw [hA_inv, Matrix.mul_one]
      _ = M := by
            rw [hΦL, Matrix.one_mul]
  have hMM_inv : M * M_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hM_invM : M_inv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hH_unit : IsUnit (Φᴴ * A * Ω) := by
    rw [hH_eq]
    exact ⟨⟨M, M_inv, hMM_inv, hM_invM⟩, rfl⟩
  have hH_inv_eq : (Φᴴ * A * Ω)⁻¹ = M_inv := by
    rw [hH_eq]
    exact Matrix.inv_eq_right_inv hMM_inv
  have hinv_ne : ∀ j ℓ : Fin 3, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0 := by
    intro j ℓ
    rw [hH_inv_eq]
    fin_cases j <;> fin_cases ℓ <;> simp [M_inv]
  have hΦ10 : Φ 1 0 ≠ 0 := by simp [Φ]
  have hΩ10 : Ω 1 0 ≠ 0 := by
    have hval : Ω 1 0 = -(1 / 2 : ℝ) := by
      simp only [Ω, chanMatrixInv_def, L, M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, Fin.sum_univ_three, Fin.isValue]
      norm_num
    rw [hval]
    norm_num
  obtain ⟨Q_Ω, R_Ω, hQ, -, hAΩ⟩ := exists_qr_decomposition (A * Ω)
  obtain ⟨hH_inj, hlpo, hlto, hlro⟩ := joint_lpo_lto_lro_of_qr hH_unit hinv_ne hAΩ hQ
  exact ⟨Ω, Φ, hΦ10, hΩ10, hH_unit, hinv_ne, hH_inj, hlpo, hlto, R_Ω, hlro⟩

/-- **Simultaneous LPO, LTO, and LRO non-vacuity witness on the 2D advection-diffusion matrix**:
on `A = advectionDiffusion2D 2 1 (3 / 2) (3 / 2)` (`Fin 2 × Fin 2`) with `Ω` summing over the
second grid coordinate and `Φ = Ω`, `A` is non-symmetric and invertible, `Φᴴ * A * Ω` is a unit
with every entry of `(Φᴴ * A * Ω)⁻¹` nonzero, and all six naive/fast/Frobenius estimator
identities hold simultaneously. -/
theorem exists_joint_lpo_lto_lro_advectionDiffusion2D_fin_two :
    ∃ (Ω Φ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ),
      (let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
        advectionDiffusion2D 2 1 (3 / 2) (3 / 2)
      ¬ A.IsSymm ∧ IsUnit A ∧
      IsUnit (Φᴴ * A * Ω) ∧
      (∀ j ℓ : Fin 2, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0) ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      (naiveLPO A Ω Φ = fastLPO (Φᴴ * A * Ω) ∧
        naiveLPO A Ω Φ = fastLPOFrob (Φᴴ * A * Ω)) ∧
      (naiveLTO A Ω Φ = fastLTO (Φᴴ * A * Ω) ∧
        naiveLTO A Ω Φ = fastLTOFrob (Φᴴ * A * Ω)) ∧
      (∃ R_Ω : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.naiveLRO A Ω Φ = Matrix.fastLRO R_Ω (Φᴴ * A * Ω) ∧
        Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω))) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    advectionDiffusion2D 2 1 (3 / 2) (3 / 2)
  let Ω : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun p j ↦ if p.1 = j then 1 else 0
  let Φ : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Ω
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![54, -27 / 2; -45 / 2, 54]
  let H_inv : Matrix (Fin 2) (Fin 2) ℝ := !![8 / 387, 2 / 387; 10 / 1161, 8 / 387]
  have hnotSymm : ¬ A.IsSymm :=
    not_isSymm_advectionDiffusion2D (by decide : 2 ≤ 2) 1 (by norm_num) (3 / 2)
  have hunit : IsUnit A :=
    isUnit_advectionDiffusion2D 2 (by norm_num : (0 : ℝ) < 1) (3 / 2) (3 / 2)
  have hH_eq : Φᴴ * A * Ω = H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, advectionDiffusion2D_def, advectionDiffusion1D_def, Ω, Φ, H,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, star_trivial,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue] <;>
      norm_num
  have hHH_inv : H * H_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_invH : H_inv * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_unit : IsUnit (Φᴴ * A * Ω) := by
    rw [hH_eq]
    exact ⟨⟨H, H_inv, hHH_inv, hH_invH⟩, rfl⟩
  have hH_inv_eq : (Φᴴ * A * Ω)⁻¹ = H_inv := by
    rw [hH_eq]
    exact Matrix.inv_eq_right_inv hHH_inv
  have hinv_ne : ∀ j ℓ : Fin 2, ((Φᴴ * A * Ω)⁻¹) j ℓ ≠ 0 := by
    intro j ℓ
    rw [hH_inv_eq]
    fin_cases j <;> fin_cases ℓ <;> simp [H_inv]
  obtain ⟨Q_Ω, R_Ω, hQ, -, hAΩ⟩ := exists_qr_decomposition (A * Ω)
  obtain ⟨hH_inj, hlpo, hlto, hlro⟩ := joint_lpo_lto_lro_of_qr hH_unit hinv_ne hAΩ hQ
  exact ⟨Ω, Φ, hnotSymm, hunit, hH_unit, hinv_ne, hH_inj, hlpo, hlto, R_Ω, hlro⟩

/-- **Non-symmetry and invertibility of the `18 × 18` interior grid 2D advection-diffusion
system**: for `N = 18` (`324 × 324` system), diffusivity `α = 1`, and advection velocities
`u₁ = u₂ = 3 / 2`, `advectionDiffusion2D 18 1 (3 / 2) (3 / 2)` is non-symmetric and a unit. -/
theorem advectionDiffusion2D_grid18_nonSymm_isUnit :
    ¬ (advectionDiffusion2D 18 1 (3 / 2) (3 / 2)).IsSymm ∧
      IsUnit (advectionDiffusion2D 18 1 (3 / 2) (3 / 2)) :=
  ⟨not_isSymm_advectionDiffusion2D (by decide : 2 ≤ 18) 1 (by norm_num) (3 / 2),
   isUnit_advectionDiffusion2D 18 (by norm_num : (0 : ℝ) < 1) (3 / 2) (3 / 2)⟩

end Papers.arxiv_2601_11493
