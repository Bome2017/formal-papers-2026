module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Caravaca Gallego, Pini Gurfil,
   Hector Rotstein, "Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit
   Satellites", arXiv:2609.11296 (v1), https://arxiv.org/abs/2609.11296. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11296.Coupling

import Mathlib.Tactic

/-!
# Column Sign-Flip and 3D Frame Rotation Invariance

Formalization of the convention-invariance and coordinate-frame-invariance statements from
Section 2.1 of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, *Geometric Analysis of
Doppler-Based Navigation with Low Earth Orbit Satellites* (`arXiv:2609.11296v1`):

1. **LOS sign-flip and arbitrary column sign-flip invariance (`main.tex:180`)**:
   reversing the signs of arbitrary subsets of Jacobian columns (in particular, switching the
   position and velocity blocks between satellite-to-receiver and receiver-to-satellite LOS
   conventions) conjugates the Gram matrix by a diagonal sign matrix and leaves `PosDef`,
   diagonal parameter variances, `GDOP_7`, `GDOP_8`, `schurComplement`, `orthSchurComplement`,
   `collinearityCoeff`, and `orthCollinearityCoeff` unchanged.
2. **3D orthogonal frame rotation invariance (`main.tex:160`)**:
   transforming 3D vectors between ECI and ENU via any orthogonal rotation matrix
   `R : Matrix (Fin 3) (Fin 3) ℝ` (`Rᵀ * R = 1`) preserves 7-state and 8-state `PosDef`,
   `GDOP_7`, `GDOP_8`, `schurComplement`, `orthSchurComplement`, `collinearityCoeff`, and
   `orthCollinearityCoeff`.

## Main declarations

* `Papers.arxiv_2609_11296.losSignFlip`, `Papers.arxiv_2609_11296.losSignFlip8`,
  `Papers.arxiv_2609_11296.frameRot7`, `Papers.arxiv_2609_11296.frameRot8`.
* `Constellation.jacobian7LosFlipped`, `Constellation.jacobian8LosFlipped`,
  `Constellation.jacobian7LosFlipped_eq_mul_diagonal`,
  `Constellation.jacobian8LosFlipped_eq_mul_diagonal`.
* `Constellation.trace_inv_gram8_mul_diagonal_eq_gdopSq8`,
  `Constellation.inv_gram8_mul_diagonal_diag`,
  `Constellation.gram8_mul_diagonal_posDef_iff`,
  `Constellation.trace_inv_gram7_losFlipped_eq_gdopSq7`,
  `Constellation.trace_inv_gram8_losFlipped_eq_gdopSq8`.
* `Constellation.schur_collinearity_invariant_of_signFlip`,
  `Constellation.schur_collinearity_losFlipped_invariant`,
  `Constellation.frameRot_invariant`.

## Source correspondence

All references are to `main.tex` (`arXiv:2609.11296v1`):
* Section 2.1 (`\label{subsec:doppler_model}`, line 160 frame rotation note):
  `Papers.arxiv_2609_11296.frameRot7`, `Papers.arxiv_2609_11296.frameRot8`,
  `Constellation.frameRot_invariant`.
* Section 2.1 (`\label{subsec:doppler_model}`, line 180 LOS sign-flip note):
  `Papers.arxiv_2609_11296.losSignFlip`, `Papers.arxiv_2609_11296.losSignFlip8`,
  `Constellation.jacobian7LosFlipped`, `Constellation.jacobian8LosFlipped`,
  `Constellation.trace_inv_gram8_mul_diagonal_eq_gdopSq8`,
  `Constellation.trace_inv_gram8_losFlipped_eq_gdopSq8`,
  `Constellation.schur_collinearity_invariant_of_signFlip`,
  `Constellation.schur_collinearity_losFlipped_invariant`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2609_11296

/-! ### 1. Orthogonal conjugation, Schur/collinearity invariance, and sign/frame operators -/

private theorem colGram_mul_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) (Q : Matrix n n ℝ) :
    Matrix.colGram (H * Q) = Qᵀ * Matrix.colGram H * Q := by
  simp only [Matrix.colGram_def, Matrix.transpose_mul, Matrix.mul_assoc]

private theorem isUnit_det_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) : IsUnit Q.det := by
  have hdet : Qᵀ.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hQ, Matrix.det_one]
  exact isUnit_iff_exists_inv'.mpr ⟨Qᵀ.det, hdet⟩

private theorem mul_transpose_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 := by
  have hunit := isUnit_det_of_transpose_mul hQ
  have hinv : Qᵀ = Q⁻¹ := (Matrix.inv_eq_left_inv hQ).symm
  rw [hinv]
  exact Matrix.mul_nonsing_inv Q hunit

private theorem det_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * M * Q).det = M.det := by
  have hdetQ : Qᵀ.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hQ, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    Qᵀ.det * M.det * Q.det = (Qᵀ.det * Q.det) * M.det := by ring
    _ = 1 * M.det := by rw [hdetQ]
    _ = M.det := one_mul _

private theorem inv_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * M * Q)⁻¹ = Qᵀ * M⁻¹ * Q := by
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_of_transpose_mul hQ
  by_cases hM : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    calc
      (Qᵀ * M * Q) * (Qᵀ * M⁻¹ * Q)
        = Qᵀ * (M * (Q * Qᵀ) * M⁻¹) * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (M * M⁻¹) * Q := by rw [hQ2, Matrix.mul_one]
      _ = Qᵀ * 1 * Q := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by rw [Matrix.mul_one, hQ]
  · have hM_mat : ¬ IsUnit M := fun hu ↦ hM ((Matrix.isUnit_iff_isUnit_det M).mp hu)
    have hconj_mat : ¬ IsUnit (Qᵀ * M * Q) := fun hu ↦ by
      have hd := (Matrix.isUnit_iff_isUnit_det (Qᵀ * M * Q)).mp hu
      rw [det_conj_orthogonal M hQ] at hd
      exact hM hd
    have h1 : M⁻¹ = 0 := by rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit M hM_mat]
    have h2 : (Qᵀ * M * Q)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_non_unit (Qᵀ * M * Q) hconj_mat]
    rw [h1, h2, Matrix.mul_zero, Matrix.zero_mul]

private theorem trace_inv_conj_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * M * Q)⁻¹.trace = M⁻¹.trace := by
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_of_transpose_mul hQ
  rw [inv_conj_orthogonal M hQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]

private theorem posDef_conj_orthogonal_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    (Qᵀ * M * Q).PosDef ↔ M.PosDef := by
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_of_transpose_mul hQ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hHerm : M.IsHermitian := by
      have hsym : (Qᵀ * M * Q)ᴴ = Qᵀ * M * Q := h.isHermitian
      have hh : Qᵀ * Mᴴ * Q = Qᵀ * M * Q := by
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.mul_assoc] using hsym
      calc
        Mᴴ = 1 * Mᴴ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Q * Qᵀ) * Mᴴ * (Q * Qᵀ) := by rw [hQ2]
        _ = Q * (Qᵀ * Mᴴ * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (Qᵀ * M * Q) * Qᵀ := by rw [hh]
        _ = (Q * Qᵀ) * M * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hqx : Qᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc
        x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Q * Qᵀ) *ᵥ x := by rw [hQ2]
        _ = Q *ᵥ (Qᵀ *ᵥ x) := (Matrix.mulVec_mulVec x Q Qᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := h.dotProduct_mulVec_pos hqx
    rw [star_trivial] at hpos ⊢
    have hid : (Qᵀ *ᵥ x) ⬝ᵥ ((Qᵀ * M * Q) *ᵥ (Qᵀ *ᵥ x)) = x ⬝ᵥ (M *ᵥ x) := by
      calc
        (Qᵀ *ᵥ x) ⬝ᵥ ((Qᵀ * M * Q) *ᵥ (Qᵀ *ᵥ x))
          = (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ (M *ᵥ ((Q * Qᵀ) *ᵥ x))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ (M *ᵥ x)) := by rw [hQ2, Matrix.one_mulVec]
        _ = (x ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ (M *ᵥ x)) := by rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ (M *ᵥ x))) :=
              (Matrix.dotProduct_mulVec x Q (Qᵀ *ᵥ (M *ᵥ x))).symm
        _ = x ⬝ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    rwa [hid] at hpos
  · have hHerm : (Qᵀ * M * Q).IsHermitian := by
      have hM : Mᴴ = M := h.isHermitian
      have hMt : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMt,
        Matrix.mul_assoc]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hqx : Q *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc
        x = (1 : Matrix n n ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Qᵀ * Q) *ᵥ x := by rw [hQ]
        _ = Qᵀ *ᵥ (Q *ᵥ x) := (Matrix.mulVec_mulVec x Qᵀ Q).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := h.dotProduct_mulVec_pos hqx
    rw [star_trivial] at hpos ⊢
    have hid : x ⬝ᵥ ((Qᵀ * M * Q) *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ x)) := by
      calc
        x ⬝ᵥ ((Qᵀ * M * Q) *ᵥ x)
          = x ⬝ᵥ (Qᵀ *ᵥ (M *ᵥ (Q *ᵥ x))) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (x ᵥ* Qᵀ) ⬝ᵥ (M *ᵥ (Q *ᵥ x)) := Matrix.dotProduct_mulVec x Qᵀ (M *ᵥ (Q *ᵥ x))
        _ = (Q *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ x)) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rwa [hid]

private theorem quad_orthogonal_invariant {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) (c : m → ℝ) :
    ((H * Q)ᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs (H * Q) c =
      (Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c := by
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_of_transpose_mul hQ
  have hHc : (H * Q)ᵀ *ᵥ c = Qᵀ *ᵥ (Hᵀ *ᵥ c) := by
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hls : Matrix.lsCoeffs (H * Q) c = Qᵀ *ᵥ Matrix.lsCoeffs H c := by
    rw [Matrix.lsCoeffs_def, Matrix.lsCoeffs_def, colGram_mul_orthogonal,
      inv_conj_orthogonal _ hQ, hHc]
    calc
      (Qᵀ * (Matrix.colGram H)⁻¹ * Q) *ᵥ (Qᵀ *ᵥ (Hᵀ *ᵥ c))
        = (Qᵀ * (Matrix.colGram H)⁻¹ * (Q * Qᵀ)) *ᵥ (Hᵀ *ᵥ c) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Qᵀ *ᵥ ((Matrix.colGram H)⁻¹ *ᵥ (Hᵀ *ᵥ c)) := by
            rw [hQ2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hHc, hls]
  calc
    (Qᵀ *ᵥ (Hᵀ *ᵥ c)) ⬝ᵥ (Qᵀ *ᵥ Matrix.lsCoeffs H c)
      = ((Hᵀ *ᵥ c) ᵥ* Q) ⬝ᵥ (Qᵀ *ᵥ Matrix.lsCoeffs H c) := by rw [Matrix.mulVec_transpose]
    _ = (Hᵀ *ᵥ c) ⬝ᵥ (Q *ᵥ (Qᵀ *ᵥ Matrix.lsCoeffs H c)) :=
          (Matrix.dotProduct_mulVec _ Q _).symm
    _ = (Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c := by
          rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]

private theorem colSubspace_mul_orthogonal {m n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    Matrix.colSubspace (H * Q) = Matrix.colSubspace H := by
  have hQ2 : Q * Qᵀ = 1 := mul_transpose_of_transpose_mul hQ
  ext v
  simp only [Matrix.mem_colSubspace_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Q *ᵥ x, congrArg (WithLp.toLp 2) (by rw [← Matrix.mulVec_mulVec])⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Qᵀ *ᵥ x, congrArg (WithLp.toLp 2) ?_⟩
    calc
      H *ᵥ x = (H * (Q * Qᵀ)) *ᵥ x := by rw [hQ2, Matrix.mul_one]
      _ = ((H * Q) * Qᵀ) *ᵥ x := by rw [Matrix.mul_assoc]
      _ = (H * Q) *ᵥ (Qᵀ *ᵥ x) := (Matrix.mulVec_mulVec x (H * Q) Qᵀ).symm

private theorem smul_sign_dot_self {m : Type*} [Fintype m] {s : ℝ} (hs : s = 1 ∨ s = -1)
    (c : m → ℝ) :
    (s • c) ⬝ᵥ (s • c) = c ⬝ᵥ c := by
  have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    s * (s * (c ⬝ᵥ c)) = (s * s) * (c ⬝ᵥ c) := by ring
    _ = c ⬝ᵥ c := by rw [hsq, one_mul]

private theorem schurComplement_orthogonal_invariant {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (c : m → ℝ) :
    Matrix.schurComplementScalar (Matrix.colGram (H * Q)) ((H * Q)ᵀ *ᵥ (s • c))
        ((s • c) ⬝ᵥ (s • c)) =
      Matrix.schurComplementScalar (Matrix.colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) ∧
      Matrix.collinearityCoeff (H * Q) (s • c) = Matrix.collinearityCoeff H c ∧
      Matrix.orthSchurComplement (H * Q) (s • c) = Matrix.orthSchurComplement H c ∧
      Matrix.orthCollinearityCoeff (H * Q) (s • c) = Matrix.orthCollinearityCoeff H c := by
  have hcdot := smul_sign_dot_self hs c
  have hquad : ((H * Q)ᵀ *ᵥ (s • c)) ⬝ᵥ Matrix.lsCoeffs (H * Q) (s • c) =
      (Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c := by
    rw [quad_orthogonal_invariant H hQ (s • c)]
    have hsmul_ls : Matrix.lsCoeffs H (s • c) = s • Matrix.lsCoeffs H c := by
      simp [Matrix.lsCoeffs_def, Matrix.mulVec_smul]
    rw [Matrix.mulVec_smul, hsmul_ls, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc
      s * (s * ((Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c))
        = (s * s) * ((Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c) := by ring
      _ = (Hᵀ *ᵥ c) ⬝ᵥ Matrix.lsCoeffs H c := by rw [hsq, one_mul]
  have hS : Matrix.schurComplementScalar (Matrix.colGram (H * Q)) ((H * Q)ᵀ *ᵥ (s • c))
      ((s • c) ⬝ᵥ (s • c)) =
      Matrix.schurComplementScalar (Matrix.colGram H) (Hᵀ *ᵥ c) (c ⬝ᵥ c) := by
    rw [Matrix.schurComplementScalar_def, ← Matrix.lsCoeffs_def,
      Matrix.schurComplementScalar_def, ← Matrix.lsCoeffs_def, hcdot, hquad]
  have hζ : Matrix.collinearityCoeff (H * Q) (s • c) = Matrix.collinearityCoeff H c := by
    rw [Matrix.collinearityCoeff_def, Matrix.collinearityCoeff_def, hcdot, hquad]
  have hcolsub : Matrix.colSubspace (H * Q) = Matrix.colSubspace H :=
    colSubspace_mul_orthogonal H hQ
  have htoLp : WithLp.toLp 2 (s • c) = s • WithLp.toLp 2 c := rfl
  have hS_orth : Matrix.orthSchurComplement (H * Q) (s • c) = Matrix.orthSchurComplement H c := by
    rw [← Matrix.norm_sq_starProjection_colSubspace_orthogonal,
      ← Matrix.norm_sq_starProjection_colSubspace_orthogonal, hcolsub, htoLp, map_smul,
      norm_smul, Real.norm_eq_abs, mul_pow]
    have habs : |s| ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs, one_mul]
  have hζ_orth :
      Matrix.orthCollinearityCoeff (H * Q) (s • c) = Matrix.orthCollinearityCoeff H c := by
    rw [Matrix.orthCollinearityCoeff_eq_norm_sq_starProjection_div,
      Matrix.orthCollinearityCoeff_eq_norm_sq_starProjection_div, hcolsub, htoLp, map_smul,
      norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow]
    have habs : |s| ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [habs, one_mul, one_mul]
  exact ⟨hS, hζ, hS_orth, hζ_orth⟩

private theorem diagonal_sign_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (Matrix.diagonal σ)ᵀ * Matrix.diagonal σ = 1 := by
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · subst hij
    rcases hσ i with h | h <;> simp [h]
  · rfl

/-- Column sign-flip vector switching from receiver-to-satellite to satellite-to-receiver LOS
convention on `State7`: negates the position and velocity blocks (`-1`) and preserves clock drift
(`1`). -/
def losSignFlip : State7 → ℝ
  | Sum.inl (Sum.inl _) => -1
  | Sum.inl (Sum.inr _) => -1
  | Sum.inr () => 1

/-- Definitional equation for `losSignFlip`. -/
theorem losSignFlip_def :
    losSignFlip = fun s : State7 ↦
      match s with
      | Sum.inl (Sum.inl _) => (-1 : ℝ)
      | Sum.inl (Sum.inr _) => (-1 : ℝ)
      | Sum.inr () => (1 : ℝ) := by rfl

@[simp, grind =]
theorem losSignFlip_pos (k : Fin 3) : losSignFlip (Sum.inl (Sum.inl k)) = -1 := by rfl

@[simp, grind =]
theorem losSignFlip_vel (k : Fin 3) : losSignFlip (Sum.inl (Sum.inr k)) = -1 := by rfl

@[simp, grind =]
theorem losSignFlip_drift (u : Unit) : losSignFlip (Sum.inr u) = 1 := by rfl

/-- Column sign-flip vector switching LOS convention on `State8`: negates position and velocity
(`-1`) while preserving clock drift and clock bias (`1`). -/
def losSignFlip8 : State8 → ℝ
  | Sum.inl s => losSignFlip s
  | Sum.inr () => 1

/-- Definitional equation for `losSignFlip8`. -/
theorem losSignFlip8_def :
    losSignFlip8 = Sum.elim losSignFlip (fun _ ↦ 1) := by
  ext (s | u) <;> rfl

@[simp, grind =]
theorem losSignFlip8_inl (s : State7) : losSignFlip8 (Sum.inl s) = losSignFlip s := by rfl

@[simp, grind =]
theorem losSignFlip8_inr (u : Unit) : losSignFlip8 (Sum.inr u) = 1 := by rfl

/-- Orthogonal 3D coordinate-frame block matrix on `State7` induced by an orthogonal matrix
`R : Matrix (Fin 3) (Fin 3) ℝ` (`Rᵀ * R = 1`), acting as `R` on both position and velocity blocks
and as the identity on clock drift. -/
def frameRot7 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix State7 State7 ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks R 0 0 R) 0 0 1

/-- Definitional equation for `frameRot7`. -/
theorem frameRot7_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    frameRot7 R = Matrix.fromBlocks (Matrix.fromBlocks R 0 0 R) 0 0 1 := by rfl

/-- Orthogonal 3D coordinate-frame block matrix on `State8` induced by `R`, preserving both clock
drift and clock bias. -/
def frameRot8 (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix State8 State8 ℝ :=
  Matrix.fromBlocks (frameRot7 R) 0 0 1

/-- Definitional equation for `frameRot8`. -/
theorem frameRot8_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    frameRot8 R = Matrix.fromBlocks (frameRot7 R) 0 0 1 := by rfl

private theorem frameRot7_transpose_mul_self {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    (frameRot7 R)ᵀ * frameRot7 R = 1 := by
  rw [frameRot7_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hR, ← Matrix.fromBlocks_one]

private theorem frameRot8_transpose_mul_self {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    (frameRot8 R)ᵀ * frameRot8 R = 1 := by
  rw [frameRot8_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [frameRot7_transpose_mul_self hR, ← Matrix.fromBlocks_one]

/-! ### 2. Sign-flip and 3D rotation invariance on `Constellation` -/

namespace Constellation

variable {N : ℕ} (C : Constellation N)

/-- Receiver-to-satellite convention 7-state Jacobian `[-A_p | -A_v | A_d]` obtained by negating
the position and velocity blocks of `C.jacobian7`. -/
def jacobian7LosFlipped : Matrix (Fin N) State7 ℝ :=
  Matrix.fromCols (Matrix.fromCols (-C.posBlock) (-C.velBlock))
    (Matrix.replicateCol Unit C.clockDriftCol)

/-- Definitional equation for `Constellation.jacobian7LosFlipped`. -/
theorem jacobian7LosFlipped_def :
    C.jacobian7LosFlipped =
      Matrix.fromCols (Matrix.fromCols (-C.posBlock) (-C.velBlock))
        (Matrix.replicateCol Unit C.clockDriftCol) := by rfl

/-- Receiver-to-satellite convention 8-state Jacobian `[-A_p | -A_v | A_d | c]` obtained by negating
the position and velocity blocks of `C.jacobian8`. -/
def jacobian8LosFlipped : Matrix (Fin N) State8 ℝ :=
  Matrix.fromCols C.jacobian7LosFlipped (Matrix.replicateCol Unit C.clockBiasCol)

/-- Definitional equation for `Constellation.jacobian8LosFlipped`. -/
theorem jacobian8LosFlipped_def :
    C.jacobian8LosFlipped =
      Matrix.fromCols C.jacobian7LosFlipped (Matrix.replicateCol Unit C.clockBiasCol) := by rfl

/-- `C.jacobian7LosFlipped` equals `C.jacobian7 * Matrix.diagonal losSignFlip`. -/
theorem jacobian7LosFlipped_eq_mul_diagonal :
    C.jacobian7LosFlipped = C.jacobian7 * Matrix.diagonal losSignFlip := by
  ext j s
  rw [Matrix.mul_diagonal]
  rcases s with (k | k) | u
  · simp [jacobian7LosFlipped_def]
  · simp [jacobian7LosFlipped_def]
  · simp [jacobian7LosFlipped_def]

/-- `C.jacobian8LosFlipped` equals `C.jacobian8 * Matrix.diagonal losSignFlip8`. -/
theorem jacobian8LosFlipped_eq_mul_diagonal :
    C.jacobian8LosFlipped = C.jacobian8 * Matrix.diagonal losSignFlip8 := by
  ext j s
  rw [Matrix.mul_diagonal]
  rcases s with ((k | k) | u) | u
  · simp [jacobian8LosFlipped_def, jacobian7LosFlipped_def]
  · simp [jacobian8LosFlipped_def, jacobian7LosFlipped_def]
  · simp [jacobian8LosFlipped_def, jacobian7LosFlipped_def]
  · simp [jacobian8LosFlipped_def]

/-- **General Column Sign-Flip Invariance (8-State Information and GDOP)**:
Reversing the signs of any subset of columns of `C.jacobian8` via `σ : State8 → ℝ` (`σ k ∈ {±1}`)
conjugates the 8-state Gram matrix by `Matrix.diagonal σ` and leaves `PosDef`, every diagonal
parameter variance, and `GDOP_8^2` identically unchanged. -/
theorem trace_inv_gram8_mul_diagonal_eq_gdopSq8 {σ : State8 → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (Matrix.colGram (C.jacobian8 * Matrix.diagonal σ))⁻¹.trace = C.gdopSq8 := by
  have hQ := diagonal_sign_transpose_mul_self hσ
  rw [colGram_mul_orthogonal C.jacobian8 (Matrix.diagonal σ),
    trace_inv_conj_orthogonal _ hQ, ← C.gram8_eq_colGram, ← C.cov8_def, ← C.gdopSq8_def]

/-- Reversing arbitrary column signs leaves every diagonal entry of `(colGram _)⁻¹` invariant. -/
theorem inv_gram8_mul_diagonal_diag {σ : State8 → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (k : State8) :
    (Matrix.colGram (C.jacobian8 * Matrix.diagonal σ))⁻¹ k k = C.cov8 k k := by
  have hQ := diagonal_sign_transpose_mul_self hσ
  rw [colGram_mul_orthogonal C.jacobian8 (Matrix.diagonal σ),
    inv_conj_orthogonal _ hQ, Matrix.diagonal_transpose]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  have hsq : σ k * σ k = 1 := by rcases hσ k with h | h <;> simp [h]
  calc
    σ k * (Matrix.colGram C.jacobian8)⁻¹ k k * σ k
      = (σ k * σ k) * (Matrix.colGram C.jacobian8)⁻¹ k k := by ring
    _ = C.cov8 k k := by rw [hsq, one_mul, ← C.gram8_eq_colGram, ← C.cov8_def]

/-- Positive definiteness of `C.gram8` is invariant under arbitrary column sign flips. -/
theorem gram8_mul_diagonal_posDef_iff {σ : State8 → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (Matrix.colGram (C.jacobian8 * Matrix.diagonal σ)).PosDef ↔ C.gram8.PosDef := by
  have hQ := diagonal_sign_transpose_mul_self hσ
  rw [colGram_mul_orthogonal C.jacobian8 (Matrix.diagonal σ),
    posDef_conj_orthogonal_iff hQ, ← C.gram8_eq_colGram]

/-- Reversing the LOS convention signs in `C.jacobian7LosFlipped` preserves `GDOP_7^2` and
`PosDef`. -/
theorem trace_inv_gram7_losFlipped_eq_gdopSq7 :
    (Matrix.colGram C.jacobian7LosFlipped)⁻¹.trace = C.gdopSq7 ∧
      ((Matrix.colGram C.jacobian7LosFlipped).PosDef ↔ C.gram7.PosDef) := by
  have hσ : ∀ k : State7, losSignFlip k = 1 ∨ losSignFlip k = -1 := by
    intro k
    rcases k with (p | v) | u <;> simp
  have hQ := diagonal_sign_transpose_mul_self hσ
  rw [C.jacobian7LosFlipped_eq_mul_diagonal,
    colGram_mul_orthogonal C.jacobian7 (Matrix.diagonal losSignFlip),
    trace_inv_conj_orthogonal _ hQ, posDef_conj_orthogonal_iff hQ, ← C.gram7_def, ← C.cov7_def,
    ← C.gdopSq7_def]
  exact ⟨rfl, Iff.rfl⟩

/-- **LOS Sign-Flip Invariance (`main.tex:180` — Information, Variances, and GDOP)**:
Reversing the position and velocity blocks between satellite-to-receiver and receiver-to-satellite
LOS conventions preserves `C.gram8.PosDef`, every diagonal covariance entry, and `C.gdopSq8`. -/
theorem trace_inv_gram8_losFlipped_eq_gdopSq8 :
    (Matrix.colGram C.jacobian8LosFlipped)⁻¹.trace = C.gdopSq8 ∧
      (∀ k : State8, (Matrix.colGram C.jacobian8LosFlipped)⁻¹ k k = C.cov8 k k) ∧
      ((Matrix.colGram C.jacobian8LosFlipped).PosDef ↔ C.gram8.PosDef) := by
  have hσ : ∀ k : State8, losSignFlip8 k = 1 ∨ losSignFlip8 k = -1 := by
    intro k
    rcases k with ((p | v) | u) | u <;> simp
  rw [C.jacobian8LosFlipped_eq_mul_diagonal]
  exact ⟨C.trace_inv_gram8_mul_diagonal_eq_gdopSq8 hσ,
    fun k ↦ C.inv_gram8_mul_diagonal_diag hσ k, C.gram8_mul_diagonal_posDef_iff hσ⟩

/-- **General Sign-Flip Invariance for Schur Complement and Collinearity**:
Reversing arbitrary signs `σ : State7 → ℝ` (`σ k ∈ {±1}`) of `C.jacobian7` and `sBias ∈ {±1}` of
`C.clockBiasCol` leaves `schurComplement`, `collinearityCoeff`, `orthSchurComplement`, and
`orthCollinearityCoeff` invariant. -/
theorem schur_collinearity_invariant_of_signFlip {σ : State7 → ℝ}
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) {sBias : ℝ} (hs : sBias = 1 ∨ sBias = -1) :
    Matrix.schurComplementScalar (Matrix.colGram (C.jacobian7 * Matrix.diagonal σ))
        ((C.jacobian7 * Matrix.diagonal σ)ᵀ *ᵥ (sBias • C.clockBiasCol))
        ((sBias • C.clockBiasCol) ⬝ᵥ (sBias • C.clockBiasCol)) = C.schurComplement ∧
      Matrix.collinearityCoeff (C.jacobian7 * Matrix.diagonal σ) (sBias • C.clockBiasCol) =
        C.collinearityCoeff ∧
      Matrix.orthSchurComplement (C.jacobian7 * Matrix.diagonal σ) (sBias • C.clockBiasCol) =
        C.orthSchurComplement ∧
      Matrix.orthCollinearityCoeff (C.jacobian7 * Matrix.diagonal σ) (sBias • C.clockBiasCol) =
        C.orthCollinearityCoeff := by
  have hQ := diagonal_sign_transpose_mul_self hσ
  have h := schurComplement_orthogonal_invariant C.jacobian7 hQ hs C.clockBiasCol
  rwa [← C.gram7_def, ← C.couplingVec_def, ← C.totalClockBiasSensitivity_def,
    ← C.schurComplement_def, ← C.collinearityCoeff_def, ← C.orthSchurComplement_def,
    ← C.orthCollinearityCoeff_def] at h

/-- **LOS Sign-Flip Invariance (`main.tex:180` — Schur Complement and Collinearity)**:
Switching to `C.jacobian7LosFlipped` preserves `C.schurComplement`, `C.collinearityCoeff`,
`C.orthSchurComplement`, and `C.orthCollinearityCoeff`. -/
theorem schur_collinearity_losFlipped_invariant :
    Matrix.schurComplementScalar (Matrix.colGram C.jacobian7LosFlipped)
        (C.jacobian7LosFlippedᵀ *ᵥ C.clockBiasCol) (C.clockBiasCol ⬝ᵥ C.clockBiasCol) =
      C.schurComplement ∧
      Matrix.collinearityCoeff C.jacobian7LosFlipped C.clockBiasCol = C.collinearityCoeff ∧
      Matrix.orthSchurComplement C.jacobian7LosFlipped C.clockBiasCol = C.orthSchurComplement ∧
      Matrix.orthCollinearityCoeff C.jacobian7LosFlipped C.clockBiasCol =
        C.orthCollinearityCoeff := by
  have hσ : ∀ k : State7, losSignFlip k = 1 ∨ losSignFlip k = -1 := by
    intro k
    rcases k with (p | v) | u <;> simp
  have h := C.schur_collinearity_invariant_of_signFlip hσ (Or.inl rfl)
  simpa [C.jacobian7LosFlipped_eq_mul_diagonal] using h

/-- **3D Frame-Rotation Invariance (`main.tex:160`)**:
Transforming 3D coordinates between ECI and ENU via any orthogonal rotation matrix
`R : Matrix (Fin 3) (Fin 3) ℝ` (`Rᵀ * R = 1`) preserves 7-state and 8-state `PosDef`,
`GDOP_7^2`, `GDOP_8^2`, `schurComplement`, `collinearityCoeff`, `orthSchurComplement`, and
`orthCollinearityCoeff`. -/
theorem frameRot_invariant {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) :
    (Matrix.colGram (C.jacobian7 * frameRot7 R))⁻¹.trace = C.gdopSq7 ∧
      ((Matrix.colGram (C.jacobian7 * frameRot7 R)).PosDef ↔ C.gram7.PosDef) ∧
      (Matrix.colGram (C.jacobian8 * frameRot8 R))⁻¹.trace = C.gdopSq8 ∧
      ((Matrix.colGram (C.jacobian8 * frameRot8 R)).PosDef ↔ C.gram8.PosDef) ∧
      Matrix.schurComplementScalar (Matrix.colGram (C.jacobian7 * frameRot7 R))
          ((C.jacobian7 * frameRot7 R)ᵀ *ᵥ C.clockBiasCol) (C.clockBiasCol ⬝ᵥ C.clockBiasCol) =
        C.schurComplement ∧
      Matrix.collinearityCoeff (C.jacobian7 * frameRot7 R) C.clockBiasCol = C.collinearityCoeff ∧
      Matrix.orthSchurComplement (C.jacobian7 * frameRot7 R) C.clockBiasCol =
        C.orthSchurComplement ∧
      Matrix.orthCollinearityCoeff (C.jacobian7 * frameRot7 R) C.clockBiasCol =
        C.orthCollinearityCoeff := by
  have h7 := frameRot7_transpose_mul_self hR
  have h8 := frameRot8_transpose_mul_self hR
  have hsch := schurComplement_orthogonal_invariant C.jacobian7 h7 (Or.inl rfl) C.clockBiasCol
  simp only [one_smul] at hsch
  have hS : Matrix.schurComplementScalar (Matrix.colGram (C.jacobian7 * frameRot7 R))
      ((C.jacobian7 * frameRot7 R)ᵀ *ᵥ C.clockBiasCol) (C.clockBiasCol ⬝ᵥ C.clockBiasCol) =
      C.schurComplement := by
    rw [C.schurComplement_def, C.gram7_def, C.couplingVec_def, C.totalClockBiasSensitivity_def]
    exact hsch.1
  have hζ : Matrix.collinearityCoeff (C.jacobian7 * frameRot7 R) C.clockBiasCol =
      C.collinearityCoeff := by
    rw [C.collinearityCoeff_def]
    exact hsch.2.1
  have hS_orth : Matrix.orthSchurComplement (C.jacobian7 * frameRot7 R) C.clockBiasCol =
      C.orthSchurComplement := by
    rw [C.orthSchurComplement_def]
    exact hsch.2.2.1
  have hζ_orth : Matrix.orthCollinearityCoeff (C.jacobian7 * frameRot7 R) C.clockBiasCol =
      C.orthCollinearityCoeff := by
    rw [C.orthCollinearityCoeff_def]
    exact hsch.2.2.2
  have htr7 : (Matrix.colGram (C.jacobian7 * frameRot7 R))⁻¹.trace = C.gdopSq7 := by
    rw [colGram_mul_orthogonal C.jacobian7 (frameRot7 R), trace_inv_conj_orthogonal _ h7,
      ← C.gram7_def, ← C.cov7_def, ← C.gdopSq7_def]
  have hpd7 : (Matrix.colGram (C.jacobian7 * frameRot7 R)).PosDef ↔ C.gram7.PosDef := by
    rw [colGram_mul_orthogonal C.jacobian7 (frameRot7 R), posDef_conj_orthogonal_iff h7,
      ← C.gram7_def]
  have htr8 : (Matrix.colGram (C.jacobian8 * frameRot8 R))⁻¹.trace = C.gdopSq8 := by
    rw [colGram_mul_orthogonal C.jacobian8 (frameRot8 R), trace_inv_conj_orthogonal _ h8,
      ← C.gram8_eq_colGram, ← C.cov8_def, ← C.gdopSq8_def]
  have hpd8 : (Matrix.colGram (C.jacobian8 * frameRot8 R)).PosDef ↔ C.gram8.PosDef := by
    rw [colGram_mul_orthogonal C.jacobian8 (frameRot8 R), posDef_conj_orthogonal_iff h8,
      ← C.gram8_eq_colGram]
  exact ⟨htr7, hpd7, htr8, hpd8, hS, hζ, hS_orth, hζ_orth⟩

end Constellation

end Papers.arxiv_2609_11296
