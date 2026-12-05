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

public import Papers.arxiv_2605_12756.CirculantFourier

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Cyclic Averaging and SVD Factor Symmetry for Circulant Matrices

Nuclear-norm nonincrease under single-block and multi-block cyclic averaging and SVD factor
symmetry (`U Σ Uᵀ = V Σ Vᵀ = (Z Zᵀ)^{1/2}` and its circulant structure) for real
circulant and block-circulant matrices.

## Main declarations

- **Cyclic averaging & nuclear-norm nonincrease**: `circulantAverage`,
  `exists_circulant_eq_circulantAverage`, `circulantAverage_circulant`,
  `nuclearNorm_circulantAverage_le`, `blockCirculantAverage`,
  `exists_circulant_eq_blockCirculantAverage_block`, `nuclearNorm_blockCirculantAverage_le`.
- **SVD factor symmetry**: `mul_diagonal_mul_transpose_eq_sqrt_mul_transpose`,
  `exists_circulant_sqrt_of_posSemidef_of_circulant`, `svd_factor_symmetry_compact`,
  `svd_factor_symmetry_isCompactSVD`, `svd_factor_symmetry_full`,
  `fullSVD_sigmaMatrix_eq_diagonal`, `svd_factor_symmetry_full_diagonal`,
  `mul_transpose_eq_sum_blocks`, `exists_circulant_mul_transpose_of_blocks`,
  `svd_factor_symmetry_block`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.12756`):
- `\label{eq:budget_chain}`, `\label{def:circ-distance}`, multi-block cyclic averaging:
  `circulantAverage`, `nuclearNorm_circulantAverage_le`, `blockCirculantAverage`,
  `nuclearNorm_blockCirculantAverage_le`.
- `\label{lem:svd_factor_symmetry}`: `svd_factor_symmetry_compact`,
  `svd_factor_symmetry_full`.
- `\label{lem:svd_factor_symmetry_block}`: `svd_factor_symmetry_block`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 3. Cyclic Averaging and Nuclear-Norm Nonincrease -/

section CyclicAveraging

private lemma nuclearNorm_finset_sum_le {p q ι : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (s : Finset ι) (f : ι → Matrix p q ℝ) :
    nuclearNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nuclearNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (nuclearNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Cyclic averaging operator `(1 / m) ∑_{t=0}^{m-1} Π^t Z (Π^t)ᵀ` on `m × m` real matrices. -/
noncomputable def circulantAverage {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((m : ℝ)⁻¹) • ∑ t : Fin m, shiftPermMatrix m ^ t.1 * Z * (shiftPermMatrix m ^ t.1)ᵀ

theorem circulantAverage_def {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    circulantAverage Z =
      ((m : ℝ)⁻¹) • ∑ t : Fin m, shiftPermMatrix m ^ t.1 * Z * (shiftPermMatrix m ^ t.1)ᵀ :=
  rfl

@[simp, grind =]
theorem circulantAverage_apply {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    circulantAverage Z i j =
      (m : ℝ)⁻¹ * ∑ t : Fin m, Z (i - t) (j - t) := by
  have hm_nz : NeZero m := ⟨Nat.ne_of_gt (Fin.pos i)⟩
  rw [circulantAverage_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (j - t)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (i - t)]
    · simp [shiftPermMatrix_pow_apply]
    · intro a _ ha
      have hne : i - t ≠ a := Ne.symm ha
      simp [shiftPermMatrix_pow_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b _ hb
    have hne : j - t ≠ b := Ne.symm hb
    simp [shiftPermMatrix_pow_apply, hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `circulantAverage Z` is always a circulant matrix. -/
theorem exists_circulant_eq_circulantAverage {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    ∃ a : Fin m → ℝ, circulantAverage Z = Matrix.circulant a := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have hm_nz : NeZero m := ⟨hm⟩
    refine ⟨fun r ↦ circulantAverage Z r 0, ?_⟩
    ext i j
    rw [circulant_apply, circulantAverage_apply, circulantAverage_apply]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight j) _ _ fun t ↦ by
      simp [Equiv.subRight_apply, sub_sub_sub_cancel_right]

/-- `circulantAverage` fixes every circulant matrix. -/
@[simp]
theorem circulantAverage_circulant {m : ℕ} (a : Fin m → ℝ) :
    circulantAverage (Matrix.circulant a) = Matrix.circulant a := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact Subsingleton.elim _ _
  · have hm_nz : NeZero m := ⟨hm⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    ext i j
    rw [circulantAverage_apply, circulant_apply]
    simp only [circulant_apply, sub_sub_sub_cancel_right, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hm_pos.ne']

/-- Nuclear norm is nonincreasing under single-block cyclic averaging. -/
theorem nuclearNorm_circulantAverage_le {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℝ) :
    nuclearNorm (circulantAverage Z) ≤ nuclearNorm Z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Subsingleton.elim (circulantAverage Z) 0, Subsingleton.elim Z 0]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [circulantAverage_def, nuclearNorm_smul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hsum := nuclearNorm_finset_sum_le (Finset.univ : Finset (Fin m))
      fun t ↦ shiftPermMatrix m ^ t.1 * Z * (shiftPermMatrix m ^ t.1)ᵀ
    have hconj (t : Fin m) :
        nuclearNorm (shiftPermMatrix m ^ t.1 * Z * (shiftPermMatrix m ^ t.1)ᵀ) =
          nuclearNorm Z := by
      rw [nuclearNorm_mul_transpose_of_transpose_mul_self
            (shiftPermMatrix_pow_transpose_mul_self m t.1),
        nuclearNorm_mul_left_of_transpose_mul_self
            (shiftPermMatrix_pow_transpose_mul_self m t.1)]
    simp_rw [hconj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    calc
      (m : ℝ)⁻¹ * nuclearNorm (∑ t : Fin m,
          shiftPermMatrix m ^ t.1 * Z * (shiftPermMatrix m ^ t.1)ᵀ)
          ≤ (m : ℝ)⁻¹ * ((m : ℝ) * nuclearNorm Z) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      _ = nuclearNorm Z := by field_simp [hm_pos.ne']

/-- Multi-block cyclic averaging operator `(1 / m) ∑_{t=0}^{m-1} Π^t Z (I_{n_blk} ⊗ (Π^t)ᵀ)`
on `m × (n_blk × m)` real matrices. -/
noncomputable def blockCirculantAverage {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) :
    Matrix (Fin m) (Fin n_blk × Fin m) ℝ :=
  ((m : ℝ)⁻¹) • ∑ t : Fin m,
    shiftPermMatrix m ^ t.1 * Z *
      ((1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ)

theorem blockCirculantAverage_def {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) :
    blockCirculantAverage Z =
      ((m : ℝ)⁻¹) • ∑ t : Fin m,
        shiftPermMatrix m ^ t.1 * Z *
          ((1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ) :=
  rfl

@[simp, grind =]
theorem blockCirculantAverage_apply {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) (r : Fin m) (p : Fin n_blk × Fin m) :
    blockCirculantAverage Z r p =
      (m : ℝ)⁻¹ * ∑ t : Fin m, Z (r - t) (p.1, p.2 - t) := by
  have hm_nz : NeZero m := ⟨Nat.ne_of_gt (Fin.pos r)⟩
  rw [blockCirculantAverage_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, p.2 - t)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (r - t)]
    · simp only [shiftPermMatrix_pow_apply, Fin.ofNat_val_eq_self, ↓reduceIte, one_mul,
        kroneckerMap_apply, Matrix.one_apply_eq, transpose_apply, mul_one]
    · intro a _ ha
      have hne : r - t ≠ a := Ne.symm ha
      simp [shiftPermMatrix_pow_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro q _ hqp
    simp only [kroneckerMap_apply, Matrix.one_apply, transpose_apply]
    by_cases hq1 : q.1 = p.1
    · have hq2 : p.2 - t ≠ q.2 := fun h ↦ hqp (Prod.ext hq1 h.symm)
      simp [hq1, shiftPermMatrix_pow_apply, hq2]
    · simp [hq1]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Each `i`-th block of `blockCirculantAverage Z` equals `circulantAverage` of the `i`-th block
of `Z`. -/
theorem blockCirculantAverage_block_eq_circulantAverage {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) (i : Fin n_blk) :
    (fun r c ↦ blockCirculantAverage Z r (i, c)) =
      circulantAverage (Matrix.of fun r c ↦ Z r (i, c)) := by
  ext r c
  rw [blockCirculantAverage_apply, circulantAverage_apply]
  rfl

/-- Every `i`-th block of `blockCirculantAverage Z` is circulant. -/
theorem exists_circulant_eq_blockCirculantAverage_block {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) (i : Fin n_blk) :
    ∃ a : Fin m → ℝ, (fun r c ↦ blockCirculantAverage Z r (i, c)) = Matrix.circulant a := by
  rw [blockCirculantAverage_block_eq_circulantAverage]
  exact exists_circulant_eq_circulantAverage _

/-- Nuclear norm is nonincreasing under multi-block cyclic averaging. -/
theorem nuclearNorm_blockCirculantAverage_le {n_blk m : ℕ}
    (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) :
    nuclearNorm (blockCirculantAverage Z) ≤ nuclearNorm Z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Subsingleton.elim (blockCirculantAverage Z) 0, Subsingleton.elim Z 0]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [blockCirculantAverage_def, nuclearNorm_smul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    have hsum := nuclearNorm_finset_sum_le (Finset.univ : Finset (Fin m)) fun t ↦
      shiftPermMatrix m ^ t.1 * Z *
        ((1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ)
    have hconj (t : Fin m) :
        nuclearNorm (shiftPermMatrix m ^ t.1 * Z *
            ((1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ)) =
          nuclearNorm Z := by
      let K : Matrix (Fin n_blk × Fin m) (Fin n_blk × Fin m) ℝ :=
        (1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)
      have hKt : Kᵀ =
          (1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [K, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases ha : a₁ = a₂
        · simp [ha]
        · simp [ha, Ne.symm ha]
      have hK : Kᵀ * K = 1 := by
        rw [hKt, show K = (1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)
            from rfl, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          shiftPermMatrix_pow_transpose_mul_self, one_kronecker_one]
      rw [← hKt, nuclearNorm_mul_transpose_of_transpose_mul_self hK,
        nuclearNorm_mul_left_of_transpose_mul_self (shiftPermMatrix_pow_transpose_mul_self m t.1)]
    simp_rw [hconj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    calc
      (m : ℝ)⁻¹ * nuclearNorm (∑ t : Fin m,
          shiftPermMatrix m ^ t.1 * Z *
            ((1 : Matrix (Fin n_blk) (Fin n_blk) ℝ) ⊗ₖ (shiftPermMatrix m ^ t.1)ᵀ))
          ≤ (m : ℝ)⁻¹ * ((m : ℝ) * nuclearNorm Z) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      _ = nuclearNorm Z := by field_simp [hm_pos.ne']

end CyclicAveraging

/-! ### 4. SVD Factor Symmetry for Circulant and Block-Circulant Matrices -/

section SVDFactorSymmetry

private lemma posSemidef_mul_diagonal_mul_transpose {p q : Type*} [Finite p] [Fintype q]
    [DecidableEq q] (U : Matrix p q ℝ) {σ : q → ℝ} (hσ : ∀ k, 0 ≤ σ k) :
    (U * Matrix.diagonal σ * Uᵀ).PosSemidef := by
  let S : Matrix p q ℝ := U * Matrix.diagonal fun k ↦ Real.sqrt (σ k)
  have hSS : S * Sᴴ = U * Matrix.diagonal σ * Uᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    have hdiag : Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *
        Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) = Matrix.diagonal σ := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      exact Real.mul_self_sqrt (hσ k)
    calc
      (U * Matrix.diagonal fun k ↦ Real.sqrt (σ k)) *
          (U * Matrix.diagonal fun k ↦ Real.sqrt (σ k))ᵀ
          = U * (Matrix.diagonal (fun k ↦ Real.sqrt (σ k)) *
              Matrix.diagonal (fun k ↦ Real.sqrt (σ k))) * Uᵀ := by
            rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * Uᵀ := by rw [hdiag]
  rw [← hSS]
  exact posSemidef_self_mul_conjTranspose S

/-- For any real matrix factorization `Z = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`,
and `σ ≥ 0`, the left factor product `U * diagonal σ * Uᵀ` equals the principal square root
`CFC.sqrt (Z * Zᵀ)`. -/
theorem mul_diagonal_mul_transpose_eq_sqrt_mul_transpose
    {m : ℕ} {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Z : Matrix (Fin m) n ℝ} {U : Matrix (Fin m) r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hZ : Z = U * Matrix.diagonal σ * Vᵀ) :
    U * Matrix.diagonal σ * Uᵀ = CFC.sqrt (Z * Zᵀ) := by
  have hA : (U * Matrix.diagonal σ * Uᵀ).PosSemidef :=
    posSemidef_mul_diagonal_mul_transpose U hσ
  have hsq : (U * Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Uᵀ) = Z * Zᵀ := by
    have h1 : (U * Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Uᵀ) =
        U * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Uᵀ := by
      simp only [Matrix.mul_assoc]
    have h2 : Z * Zᵀ = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by
      rw [hZ, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hU, hV]
  exact (CFC.sqrt_unique (a := Z * Zᵀ) (b := U * Matrix.diagonal σ * Uᵀ) hsq hA.nonneg).symm

/-- For any real matrix factorization `Z = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`,
and `σ ≥ 0`, the right factor product `V * diagonal σ * Vᵀ` equals `CFC.sqrt (Zᵀ * Z)`. -/
theorem mul_diagonal_mul_transpose_eq_sqrt_transpose_mul
    {m : Type*} {n : ℕ} {r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {Z : Matrix m (Fin n) ℝ} {U : Matrix m r ℝ} {V : Matrix (Fin n) r ℝ} {σ : r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hZ : Z = U * Matrix.diagonal σ * Vᵀ) :
    V * Matrix.diagonal σ * Vᵀ = CFC.sqrt (Zᵀ * Z) := by
  have hZt : Zᵀ = V * Matrix.diagonal σ * Uᵀ := by
    rw [hZ, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  simpa only [transpose_transpose] using
    mul_diagonal_mul_transpose_eq_sqrt_mul_transpose hV hU hσ hZt

private lemma posSemidef_map_ofReal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  have hsq : A = CFC.sqrt A * (CFC.sqrt A)ᵀ := hA.sqrt_mul_transpose_sqrt.symm
  have hmap : A.map Complex.ofReal =
      (CFC.sqrt A).map Complex.ofReal * ((CFC.sqrt A).map Complex.ofReal)ᴴ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def,
      Complex.conj_ofReal]
    have h := congrFun (congrFun hsq i) j
    simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul] using
      congrArg Complex.ofReal h
  rw [hmap]
  exact posSemidef_self_mul_conjTranspose _

/-- The principal positive-semidefinite square root `CFC.sqrt P` of a real positive-semidefinite
circulant matrix `P` is circulant. -/
theorem exists_circulant_sqrt_of_posSemidef_of_circulant {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.PosSemidef) (hcirc : ∃ a, P = Matrix.circulant a) :
    ∃ b : Fin m → ℝ, CFC.sqrt P = Matrix.circulant b := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  · have hm_nz : NeZero m := ⟨hm⟩
    obtain ⟨a, rfl⟩ := hcirc
    let Pℂ : Matrix (Fin m) (Fin m) ℂ := (Matrix.circulant a).map Complex.ofReal
    have hPℂ_psd : Pℂ.PosSemidef := posSemidef_map_ofReal hP
    obtain ⟨d, hd⟩ := (exists_circulant_iff_exists_diagonal_dftMatrix Pℂ).mp
      ⟨fun l ↦ (a l : ℂ), by dsimp only [Pℂ]; rw [map_circulant]⟩
    have hdiag_eq : Matrix.diagonal d = dftMatrix m * Pℂ * (dftMatrix m)ᴴ := by
      rw [hd]
      calc
        Matrix.diagonal d
            = (dftMatrix m * (dftMatrix m)ᴴ) * Matrix.diagonal d *
                (dftMatrix m * (dftMatrix m)ᴴ) := by
              rw [dftMatrix_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
        _ = dftMatrix m * ((dftMatrix m)ᴴ * Matrix.diagonal d * dftMatrix m) *
                (dftMatrix m)ᴴ := by simp only [Matrix.mul_assoc]
    have hd_psd : (Matrix.diagonal d).PosSemidef := by
      rw [hdiag_eq]
      exact hPℂ_psd.mul_mul_conjTranspose_same (dftMatrix m)
    have hd_nonneg : ∀ k : Fin m, 0 ≤ d k := posSemidef_diagonal_iff.mp hd_psd
    let s : Fin m → ℂ := fun k ↦ (Real.sqrt (d k).re : ℂ)
    have hs_nonneg : ∀ k : Fin m, 0 ≤ s k := fun k ↦ by
      rw [Complex.nonneg_iff]
      exact ⟨Real.sqrt_nonneg _, rfl⟩
    have hs_sq (k : Fin m) : s k * s k = d k := by
      have hre : 0 ≤ (d k).re := (Complex.nonneg_iff.mp (hd_nonneg k)).1
      have him : (d k).im = 0 := (Complex.nonneg_iff.mp (hd_nonneg k)).2.symm
      apply Complex.ext
      · simp [s, Real.mul_self_sqrt hre]
      · simp [s, him]
    let Qℂ : Matrix (Fin m) (Fin m) ℂ := (dftMatrix m)ᴴ * Matrix.diagonal s * dftMatrix m
    have hQℂ_psd : Qℂ.PosSemidef := by
      rw [show Qℂ = (dftMatrix m)ᴴ * Matrix.diagonal s * ((dftMatrix m)ᴴ)ᴴ by
        rw [conjTranspose_conjTranspose]]
      exact (posSemidef_diagonal_iff.mpr hs_nonneg).mul_mul_conjTranspose_same (dftMatrix m)ᴴ
    have hss : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext k
      exact hs_sq k
    have hQℂ_sq : Qℂ * Qℂ = Pℂ := by
      rw [hd]
      calc
        ((dftMatrix m)ᴴ * Matrix.diagonal s * dftMatrix m) *
            ((dftMatrix m)ᴴ * Matrix.diagonal s * dftMatrix m)
            = (dftMatrix m)ᴴ * Matrix.diagonal s * (dftMatrix m * (dftMatrix m)ᴴ) *
                Matrix.diagonal s * dftMatrix m := by simp only [Matrix.mul_assoc]
        _ = (dftMatrix m)ᴴ * (Matrix.diagonal s * Matrix.diagonal s) * dftMatrix m := by
              rw [dftMatrix_mul_conjTranspose]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (dftMatrix m)ᴴ * Matrix.diagonal d * dftMatrix m := by rw [hss]
    let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (Matrix.circulant a)
    let Sℂ : Matrix (Fin m) (Fin m) ℂ := S.map Complex.ofReal
    have hS_psd : S.PosSemidef := LE.le.posSemidef (CFC.sqrt_nonneg _)
    have hSℂ_psd : Sℂ.PosSemidef := posSemidef_map_ofReal hS_psd
    have hS_sq : S * S = Matrix.circulant a := CFC.sqrt_mul_sqrt_self _ hP.nonneg
    have hSℂ_sq : Sℂ * Sℂ = Pℂ := by
      ext i j
      simp only [Sℂ, Pℂ, Matrix.map_apply, Matrix.mul_apply]
      have h := congrFun (congrFun hS_sq i) j
      simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul] using
        congrArg Complex.ofReal h
    have hSQ : Sℂ = Qℂ := by
      have h1 : CFC.sqrt Pℂ = Sℂ := CFC.sqrt_unique (a := Pℂ) (b := Sℂ) hSℂ_sq hSℂ_psd.nonneg
      have h2 : CFC.sqrt Pℂ = Qℂ := CFC.sqrt_unique (a := Pℂ) (b := Qℂ) hQℂ_sq hQℂ_psd.nonneg
      exact h1.symm.trans h2
    obtain ⟨bℂ, hbℂ⟩ := (exists_circulant_iff_exists_diagonal_dftMatrix Qℂ).mpr ⟨s, rfl⟩
    refine ⟨fun r ↦ (bℂ r).re, ?_⟩
    ext i j
    have hij := congrFun (congrFun (hSQ.trans hbℂ) i) j
    simp only [Sℂ, Matrix.map_apply, circulant_apply] at hij
    exact congrArg Complex.re hij

/-- **SVD Factor Symmetry for Circulant Matrices (compact SVD form)**: if `Z` is real circulant
and `Z = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ i, 0 ≤ σ i`, then
`U * diagonal σ * Uᵀ = V * diagonal σ * Vᵀ = CFC.sqrt (Z * Zᵀ)`, and `CFC.sqrt (Z * Zᵀ)` is
circulant. -/
theorem svd_factor_symmetry_compact {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hcirc : ∃ a, Z = Matrix.circulant a)
    {U V : Matrix (Fin m) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hZ : Z = U * Matrix.diagonal σ * Vᵀ) :
    U * Matrix.diagonal σ * Uᵀ = V * Matrix.diagonal σ * Vᵀ ∧
      U * Matrix.diagonal σ * Uᵀ = CFC.sqrt (Z * Zᵀ) ∧
      V * Matrix.diagonal σ * Vᵀ = CFC.sqrt (Z * Zᵀ) ∧
      ∃ b, CFC.sqrt (Z * Zᵀ) = Matrix.circulant b := by
  obtain ⟨a, ha⟩ := hcirc
  have hcomm : Z * Zᵀ = Zᵀ * Z := by
    rw [ha]
    exact circulant_mul_transpose_eq_transpose_mul a
  have hZ_circ : ∃ p, Z * Zᵀ = Matrix.circulant p := by
    rw [ha, Matrix.Fin.transpose_circulant, Matrix.Fin.circulant_mul]
    exact ⟨_, rfl⟩
  have hZ_psd : (Z * Zᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose Z
  have hUeq := mul_diagonal_mul_transpose_eq_sqrt_mul_transpose hU hV hσ hZ
  have hVeq := mul_diagonal_mul_transpose_eq_sqrt_transpose_mul hU hV hσ hZ
  rw [← hcomm] at hVeq
  exact ⟨hUeq.trans hVeq.symm, hUeq, hVeq,
    exists_circulant_sqrt_of_posSemidef_of_circulant hZ_psd hZ_circ⟩

/-- **SVD Factor Symmetry for Circulant Matrices (`CompactSVD` form)**: for a real circulant
matrix `Z` and any compact SVD `D : CompactSVD m m r` with `D.IsCompactSVD Z`,
`D.U * diagonal D.s * D.Uᵀ = D.V * diagonal D.s * D.Vᵀ = CFC.sqrt (Z * Zᵀ)`, and
`CFC.sqrt (Z * Zᵀ)` is circulant. -/
theorem svd_factor_symmetry_isCompactSVD {m r : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hcirc : ∃ a, Z = Matrix.circulant a) {D : CompactSVD m m r} (hD : D.IsCompactSVD Z) :
    D.U * Matrix.diagonal D.s * D.Uᵀ = D.V * Matrix.diagonal D.s * D.Vᵀ ∧
      D.U * Matrix.diagonal D.s * D.Uᵀ = CFC.sqrt (Z * Zᵀ) ∧
      D.V * Matrix.diagonal D.s * D.Vᵀ = CFC.sqrt (Z * Zᵀ) ∧
      ∃ b, CFC.sqrt (Z * Zᵀ) = Matrix.circulant b := by
  rw [CompactSVD.isCompactSVD_iff, CompactSVD.eval_def] at hD
  rcases hD with ⟨hU, hV, hs, hZ⟩
  exact svd_factor_symmetry_compact hcirc hU hV hs hZ

/-- **SVD Factor Symmetry for Circulant Matrices (`FullSVD` form)**: for a real circulant matrix
`Z` and any full SVD `D : FullSVD m m` with `D.IsFullSVD Z`,
`D.U * D.sigmaMatrix * D.Uᵀ = D.V * D.sigmaMatrix * D.Vᵀ = CFC.sqrt (Z * Zᵀ)`, and
`CFC.sqrt (Z * Zᵀ)` is circulant. -/
theorem svd_factor_symmetry_full {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hcirc : ∃ a, Z = Matrix.circulant a) {D : FullSVD m m} (hD : D.IsFullSVD Z) :
    D.U * D.sigmaMatrix * D.Uᵀ = D.V * D.sigmaMatrix * D.Vᵀ ∧
      D.U * D.sigmaMatrix * D.Uᵀ = CFC.sqrt (Z * Zᵀ) ∧
      D.V * D.sigmaMatrix * D.Vᵀ = CFC.sqrt (Z * Zᵀ) ∧
      ∃ b, CFC.sqrt (Z * Zᵀ) = Matrix.circulant b := by
  have hthin := hD.toOrderedThinSVD.1
  rw [CompactSVD.isCompactSVD_iff] at hthin
  rcases hthin with ⟨hUtU, hVtV, hs, hZ⟩
  have hres := svd_factor_symmetry_compact hcirc hUtU hVtV hs hZ
  have hsub_eq (Q : Matrix (Fin m) (Fin m) ℝ) :
      Q.submatrix id (Fin.castLE (min_le_left m m)) * Matrix.diagonal D.s *
          (Q.submatrix id (Fin.castLE (min_le_left m m)))ᵀ =
        Q * D.sigmaMatrix * Qᵀ := by
    ext i j
    have hL : (Q.submatrix id (Fin.castLE (min_le_left m m)) * Matrix.diagonal D.s *
        (Q.submatrix id (Fin.castLE (min_le_left m m)))ᵀ) i j =
        ∑ k : Fin (min m m), Q i (Fin.castLE (min_le_left m m) k) * D.s k *
          Q j (Fin.castLE (min_le_left m m) k) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hR : (Q * D.sigmaMatrix * Qᵀ) i j =
        ∑ b : Fin m, Q i b * D.s ⟨b.1, Nat.lt_min.2 ⟨b.2, b.2⟩⟩ * Q j b := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_eq_single b]
      · simp [FullSVD.sigmaMatrix_apply]
      · intro a _ hab
        have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
        simp [FullSVD.sigmaMatrix_apply, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hL, hR]
    refine Fintype.sum_equiv (finCongr (min_self m))
      (fun k : Fin (min m m) ↦
        Q i (Fin.castLE (min_le_left m m) k) * D.s k * Q j (Fin.castLE (min_le_left m m) k))
      (fun b : Fin m ↦ Q i b * D.s ⟨b.1, Nat.lt_min.2 ⟨b.2, b.2⟩⟩ * Q j b)
      fun k ↦ ?_
    have hk1 : Fin.castLE (min_le_left m m) k = finCongr (min_self m) k := Fin.ext rfl
    have hk2 : (⟨(finCongr (min_self m) k).1,
        Nat.lt_min.2 ⟨(finCongr (min_self m) k).2, (finCongr (min_self m) k).2⟩⟩ :
          Fin (min m m)) = k := Fin.ext rfl
    rw [hk1, hk2]
  have hU_sub : D.toThin.U * Matrix.diagonal D.toThin.s * D.toThin.Uᵀ =
      D.U * D.sigmaMatrix * D.Uᵀ := by
    simpa [FullSVD.toThin_U, FullSVD.toThin_s] using hsub_eq D.U
  have hV_sub : D.toThin.V * Matrix.diagonal D.toThin.s * D.toThin.Vᵀ =
      D.V * D.sigmaMatrix * D.Vᵀ := by
    simpa [FullSVD.toThin_V, FullSVD.toThin_s, min_self] using hsub_eq D.V
  rw [hU_sub, hV_sub] at hres
  exact hres

/-- Equivalence between `D.sigmaMatrix` and `Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm)`
for a square full SVD `D : FullSVD m m`. -/
theorem fullSVD_sigmaMatrix_eq_diagonal {m : ℕ} (D : FullSVD m m) :
    D.sigmaMatrix = Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm) := by
  ext i j
  rw [FullSVD.sigmaMatrix_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, ↓reduceIte, Function.comp_apply]
    exact congrArg D.s (Fin.ext rfl)
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

/-- Diagonalized `FullSVD` form of `svd_factor_symmetry_full` with
`Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm)`. -/
theorem svd_factor_symmetry_full_diagonal {m : ℕ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hcirc : ∃ a, Z = Matrix.circulant a) {D : FullSVD m m} (hD : D.IsFullSVD Z) :
    D.U * Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm) * D.Uᵀ =
        D.V * Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm) * D.Vᵀ ∧
      D.U * Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm) * D.Uᵀ = CFC.sqrt (Z * Zᵀ) ∧
      D.V * Matrix.diagonal (D.s ∘ Fin.cast (min_self m).symm) * D.Vᵀ = CFC.sqrt (Z * Zᵀ) ∧
      ∃ b, CFC.sqrt (Z * Zᵀ) = Matrix.circulant b := by
  simpa only [← fullSVD_sigmaMatrix_eq_diagonal D] using svd_factor_symmetry_full hcirc hD

/-- Explicit block Gram decomposition `Z * Zᵀ = ∑ i, Z_i * Z_iᵀ` for a horizontal concatenation
of `n_blk` real `m × m` blocks. -/
theorem mul_transpose_eq_sum_blocks {n_blk m : ℕ} (Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ) :
    Z * Zᵀ = ∑ i : Fin n_blk,
      (Matrix.of fun r c ↦ Z r (i, c)) * (Matrix.of fun r c ↦ Z r (i, c))ᵀ := by
  ext r s
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- If every `i`-th block `fun r c ↦ Z r (i, c)` of `Z` is circulant, then `Z * Zᵀ` is
circulant. -/
theorem exists_circulant_mul_transpose_of_blocks {n_blk m : ℕ}
    {Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ}
    (hblk : ∀ i : Fin n_blk, ∃ a, (fun r c ↦ Z r (i, c)) = Matrix.circulant a) :
    ∃ p : Fin m → ℝ, Z * Zᵀ = Matrix.circulant p := by
  rw [mul_transpose_eq_sum_blocks]
  have hterm (i : Fin n_blk) :
      ∃ q : Fin m → ℝ,
        (Matrix.of fun r c ↦ Z r (i, c)) * (Matrix.of fun r c ↦ Z r (i, c))ᵀ =
          Matrix.circulant q := by
    obtain ⟨a, ha⟩ := hblk i
    have hof : (Matrix.of fun r c ↦ Z r (i, c)) = Matrix.circulant a := by
      ext r c; exact congrFun (congrFun ha r) c
    rw [hof, Matrix.Fin.transpose_circulant, Matrix.Fin.circulant_mul]
    exact ⟨_, rfl⟩
  choose q hq using hterm
  refine ⟨∑ i : Fin n_blk, q i, ?_⟩
  simp_rw [hq]
  induction (Finset.univ : Finset (Fin n_blk)) using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, circulant_add, ih]

/-- **SVD Factor Symmetry for Block-Circulant Matrices**: if every `i`-th block
`fun a b ↦ Z a (i, b)` of `Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ` is circulant, and
`Z = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `∀ k, 0 ≤ σ k`, then
`U * diagonal σ * Uᵀ = CFC.sqrt (Z * Zᵀ)` and `CFC.sqrt (Z * Zᵀ)` is circulant. -/
theorem svd_factor_symmetry_block {n_blk m r : ℕ}
    {Z : Matrix (Fin m) (Fin n_blk × Fin m) ℝ}
    (hblk : ∀ i : Fin n_blk, ∃ a, (fun r c ↦ Z r (i, c)) = Matrix.circulant a)
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n_blk × Fin m) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hZ : Z = U * Matrix.diagonal σ * Vᵀ) :
    U * Matrix.diagonal σ * Uᵀ = CFC.sqrt (Z * Zᵀ) ∧
      ∃ b, CFC.sqrt (Z * Zᵀ) = Matrix.circulant b := by
  have hZ_psd : (Z * Zᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose Z
  exact ⟨mul_diagonal_mul_transpose_eq_sqrt_mul_transpose hU hV hσ hZ,
    exists_circulant_sqrt_of_posSemidef_of_circulant hZ_psd
      (exists_circulant_mul_transpose_of_blocks hblk)⟩

end SVDFactorSymmetry

end Papers.arxiv_2605_12756
