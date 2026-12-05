module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Rupprecht, Sabine Wölk, "Faster
   matrix product state preparation by exploiting symmetry-induced block-sparsity",
   arXiv:2605.28489, https://arxiv.org/abs/2605.28489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28489.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Givens Rotations, R_y/R_z Decomposition, and Embedded 2×2 Gates (`arXiv:2605.28489`)

This module formalizes the algebraic core of Section 2 (`main.tex:178-325`) of Felix Rupprecht
and Sabine Wölk, *"Faster matrix product state preparation by exploiting symmetry-induced
block-sparsity"* (`arXiv:2605.28489`):

- 2×2 Givens rotations `G(θ, φ)`, `R_y(θ)`, `R_z(φ)`, unitarity, and sign-flip commutation.
- Counterexample to the literal right-multiplication zeroing claim at `main.tex:193`
  (`givens_right_mul_zeroing_counterexample`) together with the repaired `G(θ, φ)ᴴ` zeroing
  theorem (`exists_givens_conjTranspose_zero_snd`).
- Equation (2) (`\label{eq:decomp}`, `main.tex:246-249`): `givensMat_mul_diagPhase_eq`.
- Sign-flip commutation through `R_y` and `R_z` (`main.tex:372-374`).
- Algebraic API for embedded `2 × 2` nearest-neighbor gates (`embedTwo`) and `alternatingLayer`.
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix Complex

/-! ### 2×2 Givens, `R_y`, `R_z`, and diagonal phase/sign identities -/

/-- `G(θ, 0) = R_y(θ)` (`main.tex:324`). -/
theorem givensMat_zero_eq_rotY (θ : ℝ) : givensMat θ 0 = rotY θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `G(θ, φ)` is unitary (`main.tex:193`). -/
theorem givensMat_mem_unitaryGroup (θ φ : ℝ) :
    givensMat θ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hexp : Complex.exp (-(Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  fin_cases i <;> fin_cases j <;>
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, givensMat_00, givensMat_01,
      givensMat_10, givensMat_11, Matrix.one_apply, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, map_neg, ↓reduceIte, Fin.reduceEq]
  · calc
      _ = (Complex.exp (-(Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
          ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by ring
      _ = 1 := by rw [hexp, hcs, mul_one]
  · ring
  · ring
  · calc
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by ring
      _ = 1 := hcs

/-- Real `R_y(θ)` is orthogonal (`∈ Matrix.orthogonalGroup (Fin 2) ℝ`). -/
theorem rotYReal_mem_orthogonalGroup (θ : ℝ) :
    rotYReal θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hcs := Real.cos_sq_add_sin_sq θ
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, rotYReal_00, rotYReal_01, rotYReal_10, rotYReal_11,
      Matrix.one_apply, ↓reduceIte, Fin.reduceEq] <;>
    nlinarith

/-- Complex `R_y(θ)` is unitary. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [← givensMat_zero_eq_rotY]
  exact givensMat_mem_unitaryGroup θ 0

/-- `R_z(φ)` is unitary. -/
theorem rotZ_mem_unitaryGroup (φ : ℝ) : rotZ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, rotZ_00, rotZ_01, rotZ_10,
      rotZ_11, Matrix.one_apply, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
      map_zero, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul, mul_zero, zero_mul,
      add_zero, zero_add, ↓reduceIte, Fin.reduceEq]
  · rw [← Complex.exp_add]
    have h : Complex.I * ↑φ + -(Complex.I * ↑φ) = 0 := by ring
    rw [h, Complex.exp_zero]
  · rw [← Complex.exp_add]
    have h : -(Complex.I * ↑φ) + Complex.I * ↑φ = 0 := by ring
    rw [h, Complex.exp_zero]

/-- `diagPhase β` is unitary. -/
theorem diagPhase_mem_unitaryGroup {l : ℕ} (β : Fin l → ℝ) :
    diagPhase β ∈ Matrix.unitaryGroup (Fin l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, diagPhase_eq_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- `diagSign s` is unitary over any commutative star ring. -/
theorem diagSign_mem_unitaryGroup {l : ℕ} {R : Type*} [CommRing R] [StarRing R]
    (s : Fin l → Bool) :
    diagSign (R := R) s ∈ Matrix.unitaryGroup (Fin l) R := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, diagSign_eq_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  cases hs : s i <;> simp [hs]

/-- `diagSign s` is orthogonal over `ℝ`. -/
theorem diagSign_mem_orthogonalGroup {l : ℕ} (s : Fin l → Bool) :
    diagSign (R := ℝ) s ∈ Matrix.orthogonalGroup (Fin l) ℝ := by
  simpa [Matrix.orthogonalGroup] using diagSign_mem_unitaryGroup (R := ℝ) s

/-- `(rotYReal θ)ᵀ = rotYReal (-θ)`. -/
theorem rotYReal_transpose (θ : ℝ) : (rotYReal θ)ᵀ = rotYReal (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

/-- `rotYReal 0 = 1`. -/
theorem rotYReal_zero : rotYReal 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `givensMat 0 0 = 1`. -/
theorem givensMat_zero_zero : givensMat 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rotY 0 * rotZ 0 = 1`. -/
theorem rotY_zero_mul_rotZ_zero : rotY 0 * rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Counterexample to literal `main.tex:193` and repaired Givens zeroing -/

/-- Counterexample to the literal statement at `main.tex:193` claiming that for all `a, b ∈ ℂ`
there exist `θ, φ ∈ ℝ` with `[a, b] G(θ, φ) = [ã, 0]`: for `a = 1, b = i`, the second entry of
`[1, i] G(θ, φ)` is `-sin θ + i cos θ`, which is nonzero for all `θ, φ ∈ ℝ`. -/
theorem givens_right_mul_zeroing_counterexample :
    ∃ a b : ℂ, ∀ θ φ : ℝ, (Matrix.vecMul ![a, b] (givensMat θ φ)) 1 ≠ 0 := by
  refine ⟨1, Complex.I, fun θ φ h ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, givensMat_01, givensMat_11, one_mul] at h
  have hre : (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)).re = 0 := by rw [h]; simp
  have him : (-(Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, neg_eq_zero,
    Complex.add_im, Complex.neg_im, Complex.mul_im, one_mul, zero_add] at hre him
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Repaired complex row-zeroing property (`main.tex:193-195`): for all `a, b ∈ ℂ`, multiplying on
the right by `G(θ, φ)ᴴ` zeroes the second coordinate: `[a, b] G(θ, φ)ᴴ = [ã, 0]`. -/
theorem exists_givens_conjTranspose_zero_snd (a b : ℂ) :
    ∃ (θ φ : ℝ) (a' : ℂ), Matrix.vecMul ![a, b] (givensMat θ φ)ᴴ = ![a', 0] := by
  by_cases hb : b = 0
  · refine ⟨0, 0, a, ?_⟩
    ext i
    fin_cases i <;> simp [hb, givensMat_zero_zero, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · let φ : ℝ := Complex.arg a - Complex.arg b
    let z : ℂ := ⟨‖a‖, -‖b‖⟩
    let θ : ℝ := Complex.arg z
    have hz : z ≠ 0 := by
      intro h0
      have him : z.im = 0 := by rw [h0]; simp
      have hbn : ‖b‖ = 0 := by simpa [z] using him
      exact hb (norm_eq_zero.mp hbn)
    have hcos : Real.cos θ = ‖a‖ / ‖z‖ := by simpa [θ, z] using Complex.cos_arg hz
    have hsin : Real.sin θ = -‖b‖ / ‖z‖ := by simpa [θ, z] using Complex.sin_arg z
    have ha_phase : a * Complex.exp (-(Complex.I * ↑φ)) = (‖a‖ : ℂ) *
        Complex.exp (Complex.I * Complex.arg b) := by
      have ha_pol := Complex.norm_mul_exp_arg_mul_I a
      calc
        a * Complex.exp (-(Complex.I * ↑φ))
        _ = (‖a‖ : ℂ) * Complex.exp (↑(Complex.arg a) * Complex.I) *
            Complex.exp (-(Complex.I * ↑φ)) := by rw [ha_pol]
        _ = (‖a‖ : ℂ) * Complex.exp (↑(Complex.arg a) * Complex.I + -(Complex.I * ↑φ)) := by
            rw [mul_assoc, ← Complex.exp_add]
        _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) := by
            congr 2; simp only [φ, Complex.ofReal_sub]; ring
    have hb_pol : b = (‖b‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) := by
      have := Complex.norm_mul_exp_arg_mul_I b
      rw [mul_comm (Complex.arg b : ℂ) Complex.I] at this
      exact this.symm
    refine ⟨θ, φ, (Matrix.vecMul ![a, b] (givensMat θ φ)ᴴ) 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.conjTranspose_apply, givensMat_10, givensMat_11, Complex.star_def,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      calc
        _ = (a * Complex.exp (-(Complex.I * ↑φ))) * (Real.sin θ : ℂ) + b * (Real.cos θ : ℂ) := by
            ring
        _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) * ↑(-‖b‖ / ‖z‖) +
            (‖b‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) * ↑(‖a‖ / ‖z‖) := by
            rw [ha_phase, hsin, hcos]; conv_lhs => rhs; rw [hb_pol]
        _ = 0 := by push_cast; ring

/-- Complex column-zeroing property for left-multiplication by `G(θ, φ)`: for all `a, b ∈ ℂ`,
there exist `θ, φ ∈ ℝ` and `a' ∈ ℂ` such that `G(θ, φ) *ᵥ ![a, b] = ![a', 0]`. -/
theorem exists_givens_mulVec_zero_snd (a b : ℂ) :
    ∃ (θ φ : ℝ) (a' : ℂ), givensMat θ φ *ᵥ ![a, b] = ![a', 0] := by
  by_cases hb : b = 0
  · refine ⟨0, 0, a, ?_⟩
    ext i
    fin_cases i <;> simp [hb, givensMat_zero_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · let φ : ℝ := Complex.arg b - Complex.arg a
    let z : ℂ := ⟨‖a‖, -‖b‖⟩
    let θ : ℝ := Complex.arg z
    have hz : z ≠ 0 := by
      intro h0
      have him : z.im = 0 := by rw [h0]; simp
      have hbn : ‖b‖ = 0 := by simpa [z] using him
      exact hb (norm_eq_zero.mp hbn)
    have hcos : Real.cos θ = ‖a‖ / ‖z‖ := by simpa [θ, z] using Complex.cos_arg hz
    have hsin : Real.sin θ = -‖b‖ / ‖z‖ := by simpa [θ, z] using Complex.sin_arg z
    have ha_phase : Complex.exp (Complex.I * ↑φ) * a =
        (‖a‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) := by
      have ha_pol := Complex.norm_mul_exp_arg_mul_I a
      calc
        Complex.exp (Complex.I * ↑φ) * a
        _ = Complex.exp (Complex.I * ↑φ) *
            ((‖a‖ : ℂ) * Complex.exp (↑(Complex.arg a) * Complex.I)) := by rw [ha_pol]
        _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * ↑φ + ↑(Complex.arg a) * Complex.I) := by
            rw [mul_left_comm, ← Complex.exp_add]
        _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) := by
            congr 2; simp only [φ, Complex.ofReal_sub]; ring
    have hb_pol : b = (‖b‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) := by
      have := Complex.norm_mul_exp_arg_mul_I b
      rw [mul_comm (Complex.arg b : ℂ) Complex.I] at this
      exact this.symm
    refine ⟨θ, φ, (givensMat θ φ *ᵥ ![a, b]) 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        givensMat_10, givensMat_11]
      calc
        _ = (Complex.exp (Complex.I * ↑φ) * a) * (Real.sin θ : ℂ) + b * (Real.cos θ : ℂ) := by
            ring
        _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) * ↑(-‖b‖ / ‖z‖) +
            (‖b‖ : ℂ) * Complex.exp (Complex.I * Complex.arg b) * ↑(‖a‖ / ‖z‖) := by
            rw [ha_phase, hsin, hcos]; conv_lhs => rhs; rw [hb_pol]
        _ = 0 := by push_cast; ring

/-- Real row-zeroing property (`main.tex:195`): for real `a, b ∈ ℝ`, `φ = 0` suffices. -/
theorem exists_rotYReal_transpose_zero_snd (a b : ℝ) :
    ∃ (θ : ℝ) (a' : ℝ), Matrix.vecMul ![a, b] (rotYReal θ)ᵀ = ![a', 0] := by
  by_cases hb : b = 0
  · refine ⟨0, a, ?_⟩
    ext i
    fin_cases i <;> simp [hb, rotYReal_zero, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · let z : ℂ := ⟨a, -b⟩
    let θ : ℝ := Complex.arg z
    have hz : z ≠ 0 := by
      intro h0
      have him : z.im = 0 := by rw [h0]; simp
      have : b = 0 := by simpa [z] using him
      exact hb this
    have hcos : Real.cos θ = a / ‖z‖ := by simpa [θ, z] using Complex.cos_arg hz
    have hsin : Real.sin θ = -b / ‖z‖ := by simpa [θ, z] using Complex.sin_arg z
    refine ⟨θ, (Matrix.vecMul ![a, b] (rotYReal θ)ᵀ) 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.transpose_apply, rotYReal_10, rotYReal_11, hsin, hcos]
      ring

/-- Real column-zeroing property: for real `a, b ∈ ℝ`, `R_y(θ) *ᵥ ![a, b] = ![a', 0]`. -/
theorem exists_rotYReal_mulVec_zero_snd (a b : ℝ) :
    ∃ (θ : ℝ) (a' : ℝ), rotYReal θ *ᵥ ![a, b] = ![a', 0] := by
  obtain ⟨θ, a', h⟩ := exists_rotYReal_transpose_zero_snd a b
  refine ⟨θ, a', ?_⟩
  ext i
  have hi := congrFun h i
  fin_cases i <;>
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm] using hi

/-- Complex row-zeroing of the first coordinate via `G(θ + π/2, φ)ᴴ`. -/
theorem exists_givens_conjTranspose_zero_fst (a b : ℂ) :
    ∃ (θ φ : ℝ) (b' : ℂ), Matrix.vecMul ![a, b] (givensMat θ φ)ᴴ = ![0, b'] := by
  obtain ⟨θ, φ, _, h⟩ := exists_givens_conjTranspose_zero_snd a b
  have h1 := congrFun h 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.conjTranspose_apply,
    givensMat_10, givensMat_11] at h1
  refine ⟨θ + Real.pi / 2, φ, (Matrix.vecMul ![a, b] (givensMat (θ + Real.pi / 2) φ)ᴴ) 1, ?_⟩
  ext i
  fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.conjTranspose_apply, givensMat_00, givensMat_01, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    calc
      _ = -(a * star (Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ)) + b * star ↑(Real.cos θ)) := by
          simp only [star_mul', star_neg, Complex.ofReal_neg, mul_neg]
          ring
      _ = 0 := by rw [h1, neg_zero]
  · rfl

/-- Real row-zeroing of the first coordinate via `(R_y(θ + π/2))ᵀ`. -/
theorem exists_rotYReal_transpose_zero_fst (a b : ℝ) :
    ∃ (θ : ℝ) (b' : ℝ), Matrix.vecMul ![a, b] (rotYReal θ)ᵀ = ![0, b'] := by
  obtain ⟨θ, _, h⟩ := exists_rotYReal_transpose_zero_snd a b
  have h1 := congrFun h 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.transpose_apply,
    rotYReal_10, rotYReal_11] at h1
  refine ⟨θ + Real.pi / 2, (Matrix.vecMul ![a, b] (rotYReal (θ + Real.pi / 2))ᵀ) 1, ?_⟩
  ext i
  fin_cases i
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.transpose_apply, rotYReal_00, rotYReal_01, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two]
    linarith
  · rfl

/-! ### Equation (2), diagonal pushing, and sign-flip commutation -/

/-- **Equation (2)** (`\label{eq:decomp}`, `main.tex:246-249`):
`G(θ, φ) diag(e^{iβ₁}, e^{iβ₂}) = diag(e^{iβ'}, e^{iβ'}) R_y(θ) R_z(φ')` with
`β' = (φ + β₁ + β₂) / 2` and `φ' = (β₂ - β₁ - φ) / 2`. -/
theorem givensMat_mul_diagPhase_eq (θ φ β₁ β₂ : ℝ) :
    givensMat θ φ * diagPhase ![β₁, β₂] =
      diagPhase ![(φ + β₁ + β₂) / 2, (φ + β₁ + β₂) / 2] *
        rotY θ * rotZ ((β₂ - β₁ - φ) / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, diagPhase_eq_diagonal, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.isValue, givensMat_00, givensMat_01, givensMat_10, givensMat_11, rotY_00, rotY_01,
      rotY_10, rotY_11, rotZ_00, rotZ_01, rotZ_10, rotZ_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  · calc
      Complex.exp (Complex.I * ↑φ) * ↑(Real.cos θ) * Complex.exp (Complex.I * ↑β₁)
      _ = (Complex.exp (Complex.I * ↑φ) * Complex.exp (Complex.I * ↑β₁)) * ↑(Real.cos θ) := by ring
      _ = Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2)) * ↑(Real.cos θ) *
          Complex.exp (-Complex.I * ↑((β₂ - β₁ - φ) / 2)) := by
          rw [mul_right_comm (Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2))),
            ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  · calc
      -(Real.sin θ : ℂ) * Complex.exp (Complex.I * ↑β₂)
      _ = Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2)) * -(Real.sin θ : ℂ) *
          Complex.exp (Complex.I * ↑((β₂ - β₁ - φ) / 2)) := by
          rw [mul_right_comm (Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2))),
            ← Complex.exp_add]
          have hexp : Complex.I * ↑((φ + β₁ + β₂) / 2) +
              Complex.I * ↑((β₂ - β₁ - φ) / 2) = Complex.I * ↑β₂ := by
            push_cast; ring
          rw [hexp, mul_comm]
  · calc
      Complex.exp (Complex.I * ↑φ) * ↑(Real.sin θ) * Complex.exp (Complex.I * ↑β₁)
      _ = (Complex.exp (Complex.I * ↑φ) * Complex.exp (Complex.I * ↑β₁)) * ↑(Real.sin θ) := by ring
      _ = Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2)) * ↑(Real.sin θ) *
          Complex.exp (-Complex.I * ↑((β₂ - β₁ - φ) / 2)) := by
          rw [mul_right_comm (Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2))),
            ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  · calc
      ↑(Real.cos θ) * Complex.exp (Complex.I * ↑β₂)
      _ = Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2)) * ↑(Real.cos θ) *
          Complex.exp (Complex.I * ↑((β₂ - β₁ - φ) / 2)) := by
          rw [mul_right_comm (Complex.exp (Complex.I * ↑((φ + β₁ + β₂) / 2))),
            ← Complex.exp_add]
          have hexp : Complex.I * ↑((φ + β₁ + β₂) / 2) +
              Complex.I * ↑((β₂ - β₁ - φ) / 2) = Complex.I * ↑β₂ := by
            push_cast; ring
          rw [hexp, mul_comm]

/-- Pushing a diagonal phase matrix to the left past `G(θ, φ)ᴴ`. -/
theorem givensMat_conjTranspose_mul_diagPhase (θ φ α₁ α₂ : ℝ) :
    (givensMat θ φ)ᴴ * diagPhase ![α₁, α₂] =
      diagPhase ![α₂ - φ, α₂] * givensMat (-θ) (α₁ - α₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, diagPhase_eq_diagonal,
      Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      givensMat_00, givensMat_01, givensMat_10, givensMat_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, map_neg, Real.cos_neg,
      Real.sin_neg, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  · calc
      _ = (Complex.exp (-(Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑α₁)) * ↑(Real.cos θ) := by
          ring
      _ = Complex.exp (Complex.I * ↑(α₂ - φ)) *
          (Complex.exp (Complex.I * ↑(α₁ - α₂)) * ↑(Real.cos θ)) := by
          rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  · calc
      _ = (Complex.exp (-(Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑α₂)) * ↑(Real.sin θ) := by
          ring
      _ = Complex.exp (Complex.I * ↑(α₂ - φ)) * -(↑(-Real.sin θ)) := by
          rw [Complex.ofReal_neg, neg_neg, ← Complex.exp_add]
          congr 2; push_cast; ring
  · calc
      _ = -(Real.sin θ : ℂ) * Complex.exp (Complex.I * ↑α₁) := by ring
      _ = Complex.exp (Complex.I * ↑α₂) *
          (Complex.exp (Complex.I * ↑(α₁ - α₂)) * ↑(-Real.sin θ)) := by
          rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg]
          have h : Complex.I * ↑α₂ + Complex.I * ↑(α₁ - α₂) = Complex.I * ↑α₁ := by
            push_cast; ring
          rw [h, mul_comm]
  · ring

/-- **Sign-flip commutation through `R_y`** (`main.tex:372`):
`R_y(θ) diag(-1, 1) = diag(-1, 1) R_y(-θ)`. -/
theorem rotY_mul_diagSign_neg_one_one (θ : ℝ) :
    rotY θ * diagSign ![true, false] = diagSign ![true, false] * rotY (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, diagSign_eq_diagonal, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

/-- General `2 × 2` real sign-flip commutation through `R_y(θ)`:
`R_y(θ) diag(s₀, s₁) = diag(s₀, s₁) R_y(s₀ s₁ θ)`. -/
theorem rotYReal_mul_diagSign (θ : ℝ) (s₀ s₁ : Bool) :
    rotYReal θ * diagSign ![s₀, s₁] =
      diagSign ![s₀, s₁] * rotYReal (signVal (R := ℝ) s₀ * signVal (R := ℝ) s₁ * θ) := by
  cases s₀ <;> cases s₁ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagSign_eq_diagonal, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

/-- General `2 × 2` complex sign-flip commutation through `R_y(θ)`. -/
theorem rotY_mul_diagSign (θ : ℝ) (s₀ s₁ : Bool) :
    rotY θ * diagSign ![s₀, s₁] =
      diagSign ![s₀, s₁] * rotY (signVal (R := ℝ) s₀ * signVal (R := ℝ) s₁ * θ) := by
  cases s₀ <;> cases s₁ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagSign_eq_diagonal, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

/-- `R_z(φ)` commutes with any `2 × 2` diagonal sign matrix (`main.tex:374`). -/
theorem rotZ_mul_diagSign (φ : ℝ) (s₀ s₁ : Bool) :
    rotZ φ * diagSign ![s₀, s₁] = diagSign ![s₀, s₁] * rotZ φ := by
  cases s₀ <;> cases s₁ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagSign_eq_diagonal, Fin.sum_univ_two]

/-- Real transpose version: `(R_y(θ))ᵀ diag(s₀, s₁) = diag(s₀, s₁) R_y(-s₀ s₁ θ)`. -/
theorem rotYReal_transpose_mul_diagSign (θ : ℝ) (s₀ s₁ : Bool) :
    (rotYReal θ)ᵀ * diagSign ![s₀, s₁] =
      diagSign ![s₀, s₁] * rotYReal (-(signVal (R := ℝ) s₀ * signVal (R := ℝ) s₁ * θ)) := by
  rw [rotYReal_transpose, rotYReal_mul_diagSign]
  ring_nf

/-! ### Embedded `2 × 2` gates and brick-wall layer packing -/

/-- Embedding the `2 × 2` identity yields the `l × l` identity. -/
theorem embedTwo_one {l : ℕ} {R : Type*} [Semiring R] (k : ℕ) :
    embedTwo (l := l) (R := R) k 1 = 1 := by
  ext i j
  simp only [embedTwo_apply, Matrix.one_apply]
  by_cases hi0 : i.val = k <;> by_cases hi1 : i.val = k + 1 <;>
    by_cases hj0 : j.val = k <;> by_cases hj1 : j.val = k + 1
  all_goals try omega
  all_goals simp [hi0, hi1, hj0, hj1, Fin.ext_iff]

/-- Embedded `2 × 2` gates at the same site multiply blockwise. -/
theorem embedTwo_mul_self {l : ℕ} {R : Type*} [Semiring R] {k : ℕ} (hk : k + 1 < l)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (l := l) k A * embedTwo (l := l) k B = embedTwo (l := l) k (A * B) := by
  let ik : Fin l := ⟨k, by omega⟩
  let ik1 : Fin l := ⟨k + 1, hk⟩
  have hik_ne : ik ≠ ik1 := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i = ik ∨ i = ik1
  · rw [Finset.sum_eq_add ik ik1 hik_ne]
    · rcases hi with rfl | rfl <;>
      · by_cases hj0 : j.val = k
        · simp [embedTwo_apply, Matrix.mul_apply, Fin.sum_univ_two, ik, ik1, hj0]
        · by_cases hj1 : j.val = k + 1
          · simp [embedTwo_apply, Matrix.mul_apply, Fin.sum_univ_two, ik, ik1, hj1]
          · have hne0 : (⟨k, by omega⟩ : Fin l) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
            have hne1 : (⟨k + 1, hk⟩ : Fin l) ≠ j := fun h ↦ hj1 (congrArg Fin.val h).symm
            simp [embedTwo_apply, ik, ik1, hj0, hj1, hne0, hne1]
    · intro x _ hx
      have hx0 : x.val ≠ k := fun h ↦ hx.1 (Fin.ext h)
      have hx1 : x.val ≠ k + 1 := fun h ↦ hx.2 (Fin.ext h)
      have hix : i ≠ x := by
        rcases hi with rfl | rfl
        · exact Ne.symm hx.1
        · exact Ne.symm hx.2
      simp [embedTwo_apply, hx0, hx1, hix]
    · intro h; exact absurd (Finset.mem_univ ik) h
    · intro h; exact absurd (Finset.mem_univ ik1) h
  · push Not at hi
    have hi0 : i.val ≠ k := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : i.val ≠ k + 1 := fun h ↦ hi.2 (Fin.ext h)
    rw [Finset.sum_eq_single i]
    · simp [embedTwo_apply, hi0, hi1]
    · intro x _ hxi
      simp [embedTwo_apply, hi0, hi1, Ne.symm hxi]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Conjugate transpose of an embedded `2 × 2` gate. -/
theorem embedTwo_conjTranspose {l : ℕ} {R : Type*} [Semiring R] [StarRing R] (k : ℕ)
    (B : Matrix (Fin 2) (Fin 2) R) :
    (embedTwo (l := l) k B)ᴴ = embedTwo (l := l) k Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, embedTwo_apply]
  by_cases hi0 : i.val = k <;> by_cases hi1 : i.val = k + 1 <;>
    by_cases hj0 : j.val = k <;> by_cases hj1 : j.val = k + 1
  all_goals try omega
  all_goals simp [hi0, hi1, hj0, hj1, eq_comm]
  all_goals split_ifs <;> simp

/-- Embedding a `2 × 2` unitary matrix yields an `l × l` unitary. -/
theorem embedTwo_mem_unitaryGroup {l : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {k : ℕ} (hk : k + 1 < l) {B : Matrix (Fin 2) (Fin 2) 𝕜}
    (hB : B ∈ Matrix.unitaryGroup (Fin 2) 𝕜) :
    embedTwo (l := l) k B ∈ Matrix.unitaryGroup (Fin l) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, embedTwo_conjTranspose,
    embedTwo_mul_self hk, ← star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hB,
    embedTwo_one]

private theorem embedTwo_comm_of_add_two_le {l : ℕ} {R : Type*} [Semiring R] {k₁ k₂ : ℕ}
    (hsep : k₁ + 2 ≤ k₂) (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (l := l) k₁ A * embedTwo (l := l) k₂ B =
      embedTwo (l := l) k₂ B * embedTwo (l := l) k₁ A := by
  ext i j
  simp only [Matrix.mul_apply]
  by_cases hi : i.val = k₁ ∨ i.val = k₁ + 1
  · have hi2 : i.val ≠ k₂ ∧ i.val ≠ k₂ + 1 := by omega
    by_cases hj : j.val = k₁ ∨ j.val = k₁ + 1
    · have hj2 : j.val ≠ k₂ ∧ j.val ≠ k₂ + 1 := by omega
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp [embedTwo_apply, hi2.1, hi2.2, hj2.1, hj2.2]
      · intro x _ hxi
        have : embedTwo (l := l) k₂ B i x = 0 := by
          simp [embedTwo_apply, hi2.1, hi2.2, Ne.symm hxi]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i) h
      · intro x _ hxj
        have : embedTwo (l := l) k₂ B x j = 0 := by
          simp only [embedTwo_apply]
          by_cases hx2 : x.val = k₂ ∨ x.val = k₂ + 1
          · rcases hx2 with hx2 | hx2 <;> simp [hx2, hj2.1, hj2.2, hxj]
          · push Not at hx2; simp [hx2.1, hx2.2, hxj]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    · push Not at hj
      have hL : ∑ x : Fin l, embedTwo (l := l) k₁ A i x * embedTwo (l := l) k₂ B x j = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx1 : x.val = k₁ ∨ x.val = k₁ + 1
        · have hx2 : x.val ≠ k₂ ∧ x.val ≠ k₂ + 1 := by omega
          have hxj : x ≠ j := by intro h; subst h; omega
          simp [embedTwo_apply, hx2.1, hx2.2, hxj]
        · push Not at hx1
          have hix : i ≠ x := by intro h; subst h; omega
          simp [embedTwo_apply, hx1.1, hx1.2, hix]
      have hR : ∑ x : Fin l, embedTwo (l := l) k₂ B i x * embedTwo (l := l) k₁ A x j = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hix : i = x
        · subst hix
          have hij : i ≠ j := by intro h; subst h; omega
          simp [embedTwo_apply, hj.1, hj.2, hij]
        · simp [embedTwo_apply, hi2.1, hi2.2, hix]
      rw [hL, hR]
  · push Not at hi
    by_cases hj : j.val = k₁ ∨ j.val = k₁ + 1
    · have hj2 : j.val ≠ k₂ ∧ j.val ≠ k₂ + 1 := by omega
      have hL : ∑ x : Fin l, embedTwo (l := l) k₁ A i x * embedTwo (l := l) k₂ B x j = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hix : i = x
        · subst hix
          have hij : i ≠ j := by intro h; subst h; omega
          simp [embedTwo_apply, hj2.1, hj2.2, hij]
        · simp [embedTwo_apply, hi.1, hi.2, hix]
      have hR : ∑ x : Fin l, embedTwo (l := l) k₂ B i x * embedTwo (l := l) k₁ A x j = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx1 : x.val = k₁ ∨ x.val = k₁ + 1
        · have hx2 : x.val ≠ k₂ ∧ x.val ≠ k₂ + 1 := by omega
          have hix : i ≠ x := by intro h; subst h; omega
          simp [embedTwo_apply, hx2.1, hx2.2, hix]
        · push Not at hx1
          have hxj : x ≠ j := by intro h; subst h; omega
          simp [embedTwo_apply, hx1.1, hx1.2, hxj]
      rw [hL, hR]
    · push Not at hj
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp [embedTwo_apply, hi.1, hi.2, hj.1, hj.2]
      · intro x _ hxj
        simp [embedTwo_apply, hj.1, hj.2, hxj]
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro x _ hxi
        simp [embedTwo_apply, hi.1, hi.2, Ne.symm hxi]
      · intro h; exact absurd (Finset.mem_univ i) h

/-- Embedded `2 × 2` gates at sites at distance `≥ 2` commute. -/
theorem embedTwo_comm_of_dist_ge_two {l : ℕ} {R : Type*} [Semiring R] {k₁ k₂ : ℕ}
    (hsep : k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁) (A B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (l := l) k₁ A * embedTwo (l := l) k₂ B =
      embedTwo (l := l) k₂ B * embedTwo (l := l) k₁ A := by
  rcases hsep with h | h
  · exact embedTwo_comm_of_add_two_le h A B
  · exact (embedTwo_comm_of_add_two_le h B A).symm

/-- Entrywise formula for left-multiplying by an embedded `2 × 2` gate. -/
theorem embedTwo_mul_apply {l : ℕ} {R : Type*} [Semiring R] {k : ℕ} (hk : k + 1 < l)
    (B : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin l) (Fin l) R) (r c : Fin l) :
    (embedTwo (l := l) k B * M) r c =
      if r.val = k then
        B 0 0 * M ⟨k, by omega⟩ c + B 0 1 * M ⟨k + 1, hk⟩ c
      else if r.val = k + 1 then
        B 1 0 * M ⟨k, by omega⟩ c + B 1 1 * M ⟨k + 1, hk⟩ c
      else M r c := by
  let ik : Fin l := ⟨k, by omega⟩
  let ik1 : Fin l := ⟨k + 1, hk⟩
  have hik_ne : ik ≠ ik1 := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  rw [Matrix.mul_apply]
  by_cases hr0 : r.val = k
  · simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_add ik ik1 hik_ne]
    · simp [embedTwo_apply, hr0, ik, ik1]
    · intro x _ hx
      have hx0 : x.val ≠ k := fun h ↦ hx.1 (Fin.ext h)
      have hx1 : x.val ≠ k + 1 := fun h ↦ hx.2 (Fin.ext h)
      have hrx : r ≠ x := fun h ↦ hx0 (h ▸ hr0)
      simp [embedTwo_apply, hr0, hx0, hx1, hrx]
    · intro h; exact absurd (Finset.mem_univ ik) h
    · intro h; exact absurd (Finset.mem_univ ik1) h
  · simp only [hr0, ↓reduceIte]
    by_cases hr1 : r.val = k + 1
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_add ik ik1 hik_ne]
      · simp [embedTwo_apply, hr1, ik, ik1]
      · intro x _ hx
        have hx0 : x.val ≠ k := fun h ↦ hx.1 (Fin.ext h)
        have hx1 : x.val ≠ k + 1 := fun h ↦ hx.2 (Fin.ext h)
        have hrx : r ≠ x := fun h ↦ hx1 (h ▸ hr1)
        simp [embedTwo_apply, hr1, hx0, hx1, hrx]
      · intro h; exact absurd (Finset.mem_univ ik) h
      · intro h; exact absurd (Finset.mem_univ ik1) h
    · simp only [hr1, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [embedTwo_apply, hr0, hr1]
      · intro x _ hxr
        simp [embedTwo_apply, hr0, hr1, Ne.symm hxr]
      · intro h; exact absurd (Finset.mem_univ r) h

/-- Entrywise formula for right-multiplying by an embedded `2 × 2` gate. -/
theorem mul_embedTwo_apply {l : ℕ} {R : Type*} [Semiring R] {k : ℕ} (hk : k + 1 < l)
    (M : Matrix (Fin l) (Fin l) R) (B : Matrix (Fin 2) (Fin 2) R) (r c : Fin l) :
    (M * embedTwo (l := l) k B) r c =
      if c.val = k then
        M r ⟨k, by omega⟩ * B 0 0 + M r ⟨k + 1, hk⟩ * B 1 0
      else if c.val = k + 1 then
        M r ⟨k, by omega⟩ * B 0 1 + M r ⟨k + 1, hk⟩ * B 1 1
      else M r c := by
  let ik : Fin l := ⟨k, by omega⟩
  let ik1 : Fin l := ⟨k + 1, hk⟩
  have hik_ne : ik ≠ ik1 := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  rw [Matrix.mul_apply]
  by_cases hc0 : c.val = k
  · simp only [hc0, ↓reduceIte]
    rw [Finset.sum_eq_add ik ik1 hik_ne]
    · simp [embedTwo_apply, hc0, ik, ik1]
    · intro x _ hx
      have hx0 : x.val ≠ k := fun h ↦ hx.1 (Fin.ext h)
      have hx1 : x.val ≠ k + 1 := fun h ↦ hx.2 (Fin.ext h)
      have hxc : x ≠ c := fun h ↦ hx0 (h.symm ▸ hc0)
      simp [embedTwo_apply, hc0, hx0, hx1, hxc]
    · intro h; exact absurd (Finset.mem_univ ik) h
    · intro h; exact absurd (Finset.mem_univ ik1) h
  · simp only [hc0, ↓reduceIte]
    by_cases hc1 : c.val = k + 1
    · simp only [hc1, ↓reduceIte]
      rw [Finset.sum_eq_add ik ik1 hik_ne]
      · simp [embedTwo_apply, hc1, ik, ik1]
      · intro x _ hx
        have hx0 : x.val ≠ k := fun h ↦ hx.1 (Fin.ext h)
        have hx1 : x.val ≠ k + 1 := fun h ↦ hx.2 (Fin.ext h)
        have hxc : x ≠ c := fun h ↦ hx1 (h.symm ▸ hc1)
        simp [embedTwo_apply, hc1, hx0, hx1, hxc]
      · intro h; exact absurd (Finset.mem_univ ik) h
      · intro h; exact absurd (Finset.mem_univ ik1) h
    · simp only [hc1, ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp [embedTwo_apply, hc0, hc1]
      · intro x _ hxc
        simp [embedTwo_apply, hc0, hc1, hxc]
      · intro h; exact absurd (Finset.mem_univ c) h

/-- Commuting an embedded `2 × 2` gate past a diagonal matrix. -/
theorem embedTwo_mul_diagonal {l : ℕ} {R : Type*} [Semiring R] {k : ℕ} (hk : k + 1 < l)
    (B B' : Matrix (Fin 2) (Fin 2) R) (d : Fin l → R) (d₀' d₁' : R)
    (h2 : B * Matrix.diagonal ![d ⟨k, by omega⟩, d ⟨k + 1, hk⟩] =
      Matrix.diagonal ![d₀', d₁'] * B') :
    embedTwo (l := l) k B * Matrix.diagonal d =
      Matrix.diagonal (Function.update (Function.update d ⟨k, by omega⟩ d₀') ⟨k + 1, hk⟩ d₁') *
        embedTwo (l := l) k B' := by
  set ik : Fin l := ⟨k, by omega⟩
  set ik1 : Fin l := ⟨k + 1, hk⟩
  have hik_ne : ik ≠ ik1 := by intro h; have := congrArg Fin.val h; simp [ik, ik1] at this
  have h00 := congrFun (congrFun h2 0) 0
  have h01 := congrFun (congrFun h2 0) 1
  have h10 := congrFun (congrFun h2 1) 0
  have h11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
    Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add] at h00 h01 h10 h11
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, embedTwo_apply]
  by_cases hi0 : i.val = k <;> by_cases hi1 : i.val = k + 1 <;>
    by_cases hj0 : j.val = k <;> by_cases hj1 : j.val = k + 1
  all_goals try omega
  · have hi_eq : i = ik := Fin.ext hi0
    have hj_eq : j = ik := Fin.ext hj0
    subst hi_eq hj_eq
    simpa [hi0, Function.update_of_ne hik_ne] using h00
  · have hi_eq : i = ik := Fin.ext hi0
    have hj_eq : j = ik1 := Fin.ext hj1
    subst hi_eq hj_eq
    simpa [hi0, hj0, hj1, Function.update_of_ne hik_ne] using h01
  · simp [hi0, hj0, hj1, show i ≠ j from fun h ↦ by subst h; omega]
  · have hi_eq : i = ik1 := Fin.ext hi1
    have hj_eq : j = ik := Fin.ext hj0
    subst hi_eq hj_eq
    simpa [hi0, hi1, hj0] using h10
  · have hi_eq : i = ik1 := Fin.ext hi1
    have hj_eq : j = ik1 := Fin.ext hj1
    subst hi_eq hj_eq
    simpa [hi0, hi1, hj0, hj1] using h11
  · simp [hi1, hj0, hj1, show i ≠ j from fun h ↦ by subst h; omega]
  · simp [hi0, hi1, hj0, show i ≠ j from fun h ↦ by subst h; omega]
  · simp [hi0, hi1, hj1, show i ≠ j from fun h ↦ by subst h; omega]
  · have hni0 : i ≠ ik := fun h ↦ hi0 (congrArg Fin.val h)
    have hni1 : i ≠ ik1 := fun h ↦ hi1 (congrArg Fin.val h)
    by_cases hij : i = j
    · subst hij
      simp [hi0, hi1, Function.update_of_ne hni1, Function.update_of_ne hni0]
    · simp [hi0, hi1, hij]

/-- Left-multiplying an `alternatingLayer` by a matching `embedTwo` updates a single block. -/
theorem embedTwo_mul_alternatingLayer {l : ℕ} {R : Type*} [Semiring R]
    (p : Bool) (blocks : Fin (layerBlockCount l p) → Matrix (Fin 2) (Fin 2) R)
    (r : Fin (layerBlockCount l p)) (B : Matrix (Fin 2) (Fin 2) R) :
    embedTwo (l := l) (layerBlockStart p r.val) B * alternatingLayer p blocks =
      alternatingLayer p (Function.update blocks r (B * blocks r)) := by
  have hrlt : layerBlockStart p r.val + 1 < l := layerBlockStart_add_one_lt r.isLt
  set k := layerBlockStart p r.val
  set offset := if p then 1 else 0
  have hk_def : k = 2 * r.val + offset := by cases p <;> simp [k, offset]
  have hoff_eq : (if p then 1 else 0) = offset := rfl
  have hblock : ∀ (b : Fin (layerBlockCount l p) → Matrix (Fin 2) (Fin 2) R)
      (a : Fin 2) (j : Fin l),
      alternatingLayer p b ⟨k + a.val, by omega⟩ j =
        if offset ≤ j.val ∧ (j.val - offset) / 2 = r.val then
          b r a ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩
        else 0 := by
    intro b a j
    rw [alternatingLayer_apply]
    dsimp only
    rw [hoff_eq]
    have ha_ge : offset ≤ k + a.val := by omega
    have ha_div : (k + a.val - offset) / 2 = r.val := by omega
    have ha_mod : (k + a.val - offset) % 2 = a.val := by have ha2 : a.val < 2 := a.isLt; omega
    by_cases hj : offset ≤ j.val ∧ (j.val - offset) / 2 = r.val
    · have hbi_eq : (k + a.val - offset) / 2 = (j.val - offset) / 2 := by omega
      simp only [hj, ha_ge, and_self, ↓reduceIte, hbi_eq, r.isLt, ↓reduceDIte]
      have hfin2 : (⟨(k + a.val - offset) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = a :=
        Fin.ext ha_mod
      rw [hfin2]
    · simp only [hj, ↓reduceIte]
      by_cases hj1 : offset ≤ j.val
      · have hbi_ne : (k + a.val - offset) / 2 ≠ (j.val - offset) / 2 := by
          intro h; exact hj ⟨hj1, h.symm.trans ha_div⟩
        simp only [ha_ge, hj1, and_self, ↓reduceIte, hbi_ne]
      · have hne : (⟨k + a.val, by omega⟩ : Fin l) ≠ j := by
          intro h
          have hv := congrArg Fin.val h
          simp only at hv
          omega
        simp [hj1, hne]
  ext i j
  rw [embedTwo_mul_apply hrlt]
  by_cases hi0 : i.val = k
  · have hi_eq : i = ⟨k + (0 : Fin 2).val, by omega⟩ := Fin.ext hi0
    have h0 := hblock blocks 0 j
    have h2 := hblock blocks 1 j
    have hrhs := hblock (Function.update blocks r (B * blocks r)) 0 j
    simp only [Fin.val_zero, add_zero, Fin.val_one] at h0 h2 hrhs
    simp only [hi0, ↓reduceIte, h0, h2]
    rw [hi_eq]
    simp only [Fin.val_zero, add_zero, hrhs]
    by_cases hj : offset ≤ j.val ∧ (j.val - offset) / 2 = r.val
    · simp [hj, Function.update_self, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [hj]
  · by_cases hi1 : i.val = k + 1
    · have hi_eq : i = ⟨k + (1 : Fin 2).val, by omega⟩ := Fin.ext hi1
      have h0 := hblock blocks 0 j
      have h2 := hblock blocks 1 j
      have hrhs := hblock (Function.update blocks r (B * blocks r)) 1 j
      simp only [Fin.val_zero, add_zero, Fin.val_one] at h0 h2 hrhs
      simp only [hi1, ↓reduceIte, h0, h2]
      rw [hi_eq]
      simp only [Fin.val_one, hrhs]
      by_cases hj : offset ≤ j.val ∧ (j.val - offset) / 2 = r.val
      · simp [hj, Function.update_self, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hj]
    · simp only [hi0, hi1, ↓reduceIte]
      rw [alternatingLayer_apply, alternatingLayer_apply]
      dsimp only
      rw [hoff_eq]
      split_ifs with h1' h2' h3'
      · have hne : (⟨(i.val - offset) / 2, h3'⟩ : Fin (layerBlockCount l p)) ≠ r := by
          intro h
          have hv := congrArg Fin.val h
          simp only at hv
          omega
        rw [Function.update_of_ne hne]
      all_goals rfl

/-- An `alternatingLayer` of identity `2 × 2` blocks is the identity matrix. -/
theorem alternatingLayer_one {l : ℕ} {R : Type*} [Semiring R] (p : Bool) :
    alternatingLayer (l := l) (R := R) p (fun _ ↦ 1) = 1 := by
  set offset := if p then 1 else 0
  have hoff_eq : (if p then 1 else 0) = offset := rfl
  ext i j
  rw [alternatingLayer_apply]
  dsimp only
  rw [hoff_eq]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq i]
    simp only [↓reduceIte]
    split_ifs
    · exact Matrix.one_apply_eq _
    · rfl
    · rfl
  · rw [Matrix.one_apply_ne hij]
    simp only [hij, ↓reduceIte]
    split_ifs with h1 h2 h3
    · have hne : (⟨(i.val - offset) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠
          ⟨(j.val - offset) % 2, Nat.mod_lt _ (by omega)⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp only at hv
        exact hij (Fin.ext (by omega))
      exact Matrix.one_apply_ne hne
    · rfl
    · rfl
    · rfl


end Papers.arxiv_2605_28489
