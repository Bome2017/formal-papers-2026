

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph-Uwe Börner, Stefan Güttel, Thomas
   Günther, "Scalable parallel 3-D TEM inversion via rational approximation of the matrix
   exponential", arXiv:2605.19951, https://arxiv.org/abs/2605.19951v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational Approximation of the Matrix Exponential for 3-D TEM Inversion

Formalization of Sections 2.2–2.3 (*Spatial discretization*, *Rational approximation using RKFIT*,
and Algorithm 1 `\label{alg:parallel-mumps}`, `lines 177–258`) and Section 4.4
(*Conjugate symmetry*, `lines 764–766`) of Börner, Güttel, and Günther, *Scalable Parallel 3-D
TEM Inversion via Rational Approximation of the Matrix Exponential* (`arXiv:2605.19951v1`,
`main.tex`).

## Main declarations

- **Pencil `(K, M)` & spectral normalization**: `TEMInversion.pencilNormalizedMatrix`,
  `TEMInversion.posSemidef_pencilNormalizedMatrix`,
  `TEMInversion.isHermitian_pencilNormalizedMatrix`,
  `TEMInversion.eigenvalues_pencilNormalizedMatrix_nonneg`,
  `TEMInversion.posSemidefRpow_half_mul_inv_mul`,
  `TEMInversion.posSemidefRpow_neg_half_mul_pencilNormalizedMatrix`,
  `TEMInversion.posSemidefRpow_half_mul_exp_neg_smul`, `TEMInversion.shiftedSystemMatrix`,
  `TEMInversion.isUnit_shiftedSystemMatrix`, `TEMInversion.isUnit_det_shiftedSystemMatrix`,
  `TEMInversion.isUnit_shiftedSystemMatrix_of_notMem_range`,
  `TEMInversion.isUnit_shiftedSystemMatrix_of_im_ne_zero_or_re_lt_zero`,
  `TEMInversion.posSemidefRpow_half_mul_inv_sub_smul_mul_neg_half`,
  `TEMInversion.inv_mul_sub_smul_inv_mulVec_inv`.
- **RKFIT, conjugate symmetry & error bound**: `TEMInversion.rbaShiftedSol`,
  `TEMInversion.rbaShiftedSol_star`, `TEMInversion.rbaFieldApprox`,
  `TEMInversion.rbaConjugatePairEval`, `TEMInversion.rbaConjugatePairEval_eq_rbaFieldApprox`,
  `TEMInversion.rbaConjugatePairEval_eq_sum_append`,
  `TEMInversion.rbaFieldApprox_twentyOne_eq_fortyTwo_poles`, `TEMInversion.scalarRbaApprox`,
  `TEMInversion.mEnergyNorm`, `TEMInversion.mEnergyNorm_eq_norm_posSemidefRpow`,
  `TEMInversion.posSemidefRpow_half_mulVec_exp_sub_rbaFieldApprox`,
  `TEMInversion.mEnergyNorm_exp_sub_rbaFieldApprox_le_of_eigenvalues`,
  `TEMInversion.mEnergyNorm_exp_sub_rbaFieldApprox_le`.
- **Algorithm 1 & `Fin 2` witness**: `TEMInversion.localPoleFinset`,
  `TEMInversion.algo1RankPartialEval`, `TEMInversion.algo1GatheredApprox`,
  `TEMInversion.algo1_distributed_eq_rbaFieldApprox`, `TEMInversion.algo1_localPoleFinset_card_sum`,
  `TEMInversion.algo1_unique_shifted_solves_card`, `TEMInversion.exists_rba_fin_two_witness`.

## Source correspondence

- `main.tex`, Sections 2.2–2.3 (`lines 177–258`) and Section 4.4
  (`lines 764–766`): Eq. `\label{eq:expm}` (`lines 177–185`), RKFIT partial fractions
  (`lines 197–203`), Algorithm 1 `\label{alg:parallel-mumps}` (`lines 213–252`), and `42`-to-`21`
  conjugate-symmetry pole reduction (`lines 764–766`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace TEMInversion

/-! ### 1. Generalized Symmetric-Definite Pencil `(K, M)` & Spectral Normalization -/

section PencilNormalization

variable {N : ℕ}

/-- Spectrally normalized system matrix `S = M^{-1/2} K M^{-1/2}` of the pencil `(K, M)`. -/
def pencilNormalizedMatrix (K M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.posSemidefRpow (-1 / 2) M * K * Matrix.posSemidefRpow (-1 / 2) M

theorem pencilNormalizedMatrix_def (K M : Matrix (Fin N) (Fin N) ℝ) :
    pencilNormalizedMatrix K M =
      Matrix.posSemidefRpow (-1 / 2) M * K * Matrix.posSemidefRpow (-1 / 2) M := rfl

private lemma posSemidefRpow_half_mul_neg_half {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    Matrix.posSemidefRpow (1 / 2) M * Matrix.posSemidefRpow (-1 / 2) M = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (1 / 2 : ℝ) + -1 / 2 = 0 by
    norm_num, Matrix.posSemidefRpow_zero_of_posDef hM]
private lemma posSemidefRpow_neg_half_mul_half {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    Matrix.posSemidefRpow (-1 / 2) M * Matrix.posSemidefRpow (1 / 2) M = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef, show (-1 / 2 : ℝ) + 1 / 2 = 0 by
    norm_num, Matrix.posSemidefRpow_zero_of_posDef hM]
private lemma posSemidefRpow_neg_half_sq {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    Matrix.posSemidefRpow (-1 / 2) M * Matrix.posSemidefRpow (-1 / 2) M = M⁻¹ := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef]
  refine (Matrix.inv_eq_left_inv ?_).symm
  conv_lhs => rhs; rw [← Matrix.posSemidefRpow_one hM.isHermitian]
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM.posSemidef,
    show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0 by norm_num, Matrix.posSemidefRpow_zero_of_posDef hM]
private lemma posSemidefRpow_half_sq {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) :
    Matrix.posSemidefRpow (1 / 2) M * Matrix.posSemidefRpow (1 / 2) M = M := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hM, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    Matrix.posSemidefRpow_one hM.isHermitian]
private lemma isUnit_posSemidefRpow_half {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    IsUnit (Matrix.posSemidefRpow (1 / 2) M) :=
  ⟨⟨_, _, posSemidefRpow_half_mul_neg_half hM, posSemidefRpow_neg_half_mul_half hM⟩, rfl⟩
private lemma inv_posSemidefRpow_half {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    (Matrix.posSemidefRpow (1 / 2) M)⁻¹ = Matrix.posSemidefRpow (-1 / 2) M :=
  Matrix.inv_eq_right_inv (posSemidefRpow_half_mul_neg_half hM)

/-- `TEMInversion.pencilNormalizedMatrix K M` is positive semidefinite when `K.PosSemidef`. -/
theorem posSemidef_pencilNormalizedMatrix {K M : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) :
    (pencilNormalizedMatrix K M).PosSemidef := by
  rw [pencilNormalizedMatrix_def]
  have hsym : (Matrix.posSemidefRpow (-1 / 2) M)ᴴ = Matrix.posSemidefRpow (-1 / 2) M :=
    (Matrix.isHermitian_posSemidefRpow (-1 / 2) M).eq
  nth_rw 1 [← hsym]; exact hK.conjTranspose_mul_mul_same (Matrix.posSemidefRpow (-1 / 2) M)

/-- `TEMInversion.pencilNormalizedMatrix K M` is Hermitian when `K.PosSemidef`. -/
theorem isHermitian_pencilNormalizedMatrix {K M : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) :
    (pencilNormalizedMatrix K M).IsHermitian :=
  (posSemidef_pencilNormalizedMatrix hK).isHermitian

/-- All eigenvalues of `TEMInversion.pencilNormalizedMatrix K M` are nonnegative when
`K.PosSemidef`. -/
theorem eigenvalues_pencilNormalizedMatrix_nonneg {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (k : Fin N) :
    0 ≤ (isHermitian_pencilNormalizedMatrix hK (M := M)).eigenvalues k :=
  (posSemidef_pencilNormalizedMatrix hK).eigenvalues_nonneg k

/-- Similarity identity `M^{1/2} (M⁻¹ K) M^{-1/2} = M^{-1/2} K M^{-1/2}` for `M.PosDef`. -/
theorem posSemidefRpow_half_mul_inv_mul (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    Matrix.posSemidefRpow (1 / 2) M * (M⁻¹ * K) * Matrix.posSemidefRpow (-1 / 2) M =
      pencilNormalizedMatrix K M := by
  rw [pencilNormalizedMatrix_def, ← posSemidefRpow_neg_half_sq hM,
    ← Matrix.mul_assoc (Matrix.posSemidefRpow (1 / 2) M),
    ← Matrix.mul_assoc (Matrix.posSemidefRpow (1 / 2) M),
    posSemidefRpow_half_mul_neg_half hM, Matrix.one_mul]

/-- Reverse similarity identity `M^{-1/2} S M^{1/2} = M⁻¹ K` for `M.PosDef`. -/
theorem posSemidefRpow_neg_half_mul_pencilNormalizedMatrix (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) :
    Matrix.posSemidefRpow (-1 / 2) M * pencilNormalizedMatrix K M *
        Matrix.posSemidefRpow (1 / 2) M = M⁻¹ * K := by
  calc Matrix.posSemidefRpow (-1 / 2) M * pencilNormalizedMatrix K M *
          Matrix.posSemidefRpow (1 / 2) M
      = (Matrix.posSemidefRpow (-1 / 2) M * Matrix.posSemidefRpow (1 / 2) M) * (M⁻¹ * K) *
          (Matrix.posSemidefRpow (-1 / 2) M * Matrix.posSemidefRpow (1 / 2) M) := by
        rw [← posSemidefRpow_half_mul_inv_mul K hM]; simp only [Matrix.mul_assoc]
    _ = M⁻¹ * K := by rw [posSemidefRpow_neg_half_mul_half hM, Matrix.one_mul, Matrix.mul_one]

/-- Exponential similarity `M^{1/2} exp((-t) • (M⁻¹ K)) M^{-1/2} = exp((-t) • S)` for
`M.PosDef`. -/
theorem posSemidefRpow_half_mul_exp_neg_smul (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (t : ℝ) :
    Matrix.posSemidefRpow (1 / 2) M * NormedSpace.exp ((-t) • (M⁻¹ * K)) *
        Matrix.posSemidefRpow (-1 / 2) M =
      NormedSpace.exp ((-t) • pencilNormalizedMatrix K M) := by
  have hinv : Matrix.posSemidefRpow (-1 / 2) M = (Matrix.posSemidefRpow (1 / 2) M)⁻¹ :=
    (inv_posSemidefRpow_half hM).symm
  rw [hinv, ← Matrix.exp_conj _ _ (isUnit_posSemidefRpow_half hM),
    Matrix.mul_smul, Matrix.smul_mul, ← hinv, posSemidefRpow_half_mul_inv_mul K hM]

/-- Complex shifted linear system matrix `K - ξ M` for `(K, M)` and shift `ξ : ℂ`. -/
def shiftedSystemMatrix (K M : Matrix (Fin N) (Fin N) ℝ) (ξ : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  K.map Complex.ofReal - ξ • M.map Complex.ofReal

theorem shiftedSystemMatrix_def (K M : Matrix (Fin N) (Fin N) ℝ) (ξ : ℂ) :
    shiftedSystemMatrix K M ξ = K.map Complex.ofReal - ξ • M.map Complex.ofReal := rfl

@[simp, grind =]
theorem shiftedSystemMatrix_apply (K M : Matrix (Fin N) (Fin N) ℝ) (ξ : ℂ) (i j : Fin N) :
    shiftedSystemMatrix K M ξ i j = (K i j : ℂ) - ξ * (M i j : ℂ) := rfl

private lemma star_dotProduct_map_ofReal_mulVec {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (x : Fin N → ℂ) :
    star x ⬝ᵥ (A.map Complex.ofReal *ᵥ x) =
      (((fun i ↦ (x i).re) ⬝ᵥ (A *ᵥ fun i ↦ (x i).re) +
        (fun i ↦ (x i).im) ⬝ᵥ (A *ᵥ fun i ↦ (x i).im) : ℝ) : ℂ) := by
  let u : Fin N → ℝ := fun i ↦ (x i).re; let v : Fin N → ℝ := fun i ↦ (x i).im
  have hsym : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]
  apply Complex.ext <;> simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, Finset.mul_sum, Complex.ofReal_add]
  · simp [Finset.sum_add_distrib]
  · have h0 : ∑ i, ∑ j, (x i).re * (A i j * (x j).im) =
        ∑ i, ∑ j, (x i).im * (A i j * (x j).re) := by
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, u, v] using hsym
    simp [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, h0]

/-- **Unconditional invertibility of shifted complex systems**: for `K.PosSemidef`, `M.PosDef`,
and any `ξ : ℂ` with `¬ (0 ≤ ξ.re ∧ ξ.im = 0)`, `shiftedSystemMatrix K M ξ` is invertible. -/
theorem isUnit_shiftedSystemMatrix {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {ξ : ℂ} (hξ : ¬ (0 ≤ ξ.re ∧ ξ.im = 0)) :
    IsUnit (shiftedSystemMatrix K M ξ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro y z hyz
  suffices hzero : ∀ x : Fin N → ℂ, shiftedSystemMatrix K M ξ *ᵥ x = 0 → x = 0 from
    sub_eq_zero.mp (hzero (y - z) (by rw [Matrix.mulVec_sub, hyz, sub_self]))
  intro x hx; by_contra hx0
  have heq : K.map Complex.ofReal *ᵥ x = ξ • (M.map Complex.ofReal *ᵥ x) := sub_eq_zero.mp (by
    simpa only [shiftedSystemMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec] using hx)
  have hdot := congrArg (star x ⬝ᵥ ·) heq
  rw [dotProduct_smul, smul_eq_mul, star_dotProduct_map_ofReal_mulVec hK.isHermitian.isSymm x,
    star_dotProduct_map_ofReal_mulVec hM.isHermitian.isSymm x] at hdot
  let u : Fin N → ℝ := fun i ↦ (x i).re; let v : Fin N → ℝ := fun i ↦ (x i).im
  have ha : 0 ≤ u ⬝ᵥ (K *ᵥ u) + v ⬝ᵥ (K *ᵥ v) := add_nonneg
    (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg u)
    (by simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg v)
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h
    exact hx0 (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hb : 0 < u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) := by
    rcases hne with hu | hv
    · exact add_pos_of_pos_of_nonneg
        (by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hu)
        (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos
        (by simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv)
  set a : ℝ := u ⬝ᵥ (K *ᵥ u) + v ⬝ᵥ (K *ᵥ v); set b : ℝ := u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v)
  have hξ_eq : ξ = ((a / b : ℝ) : ℂ) := by
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    calc ξ = ξ * (b : ℂ) / (b : ℂ) := (mul_div_cancel_right₀ ξ hbC).symm
      _ = (a : ℂ) / (b : ℂ) := by rw [← hdot]
      _ = ((a / b : ℝ) : ℂ) := by push_cast; rfl
  exact hξ ⟨by rw [hξ_eq, Complex.ofReal_re]; exact div_nonneg ha hb.le,
    by rw [hξ_eq, Complex.ofReal_im]⟩

/-- Determinant invertibility of `TEMInversion.shiftedSystemMatrix K M ξ`. -/
theorem isUnit_det_shiftedSystemMatrix {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {ξ : ℂ} (hξ : ¬ (0 ≤ ξ.re ∧ ξ.im = 0)) :
    IsUnit (shiftedSystemMatrix K M ξ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedSystemMatrix hK hM hξ)

/-- Invertibility of `TEMInversion.shiftedSystemMatrix K M ξ` off `x ↦ ((max x 0 : ℝ) : ℂ)`. -/
theorem isUnit_shiftedSystemMatrix_of_notMem_range {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {ξ : ℂ}
    (hξ : ξ ∉ Set.range (Complex.ofReal ∘ fun x : ℝ ↦ max x 0)) :
    IsUnit (shiftedSystemMatrix K M ξ) :=
  isUnit_shiftedSystemMatrix hK hM fun ⟨hre, him⟩ ↦
    hξ ⟨ξ.re, Complex.ext (by simp [max_eq_left hre]) (by simp [him])⟩

/-- Invertibility of `TEMInversion.shiftedSystemMatrix K M ξ` when `ξ.im ≠ 0 ∨ ξ.re < 0`. -/
theorem isUnit_shiftedSystemMatrix_of_im_ne_zero_or_re_lt_zero {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {ξ : ℂ} (hξ : ξ.im ≠ 0 ∨ ξ.re < 0) :
    IsUnit (shiftedSystemMatrix K M ξ) :=
  isUnit_shiftedSystemMatrix hK hM (by rw [not_and_or, not_le, or_comm]; exact hξ)

private lemma map_ofReal_mul (A B : Matrix (Fin N) (Fin N) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Complex.ofRealHom.mapMatrix.map_mul A B
private lemma map_ofReal_one : (1 : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal = 1 :=
  Complex.ofRealHom.mapMatrix.map_one
private lemma isUnit_posDef {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM.det_pos.ne')
private lemma map_ofReal_inv {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M) :
    (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal :=
  Matrix.inv_eq_left_inv (by rw [← map_ofReal_mul, Matrix.nonsing_inv_mul M
    ((Matrix.isUnit_iff_isUnit_det M).mp hM), map_ofReal_one])
private lemma isUnit_map_ofReal {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M) :
    IsUnit (M.map Complex.ofReal) :=
  ⟨⟨M.map Complex.ofReal, M⁻¹.map Complex.ofReal,
    by rw [← map_ofReal_mul, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      map_ofReal_one],
    by rw [← map_ofReal_mul, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      map_ofReal_one]⟩, rfl⟩
private lemma map_ofReal_inv_mulVec {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (f : Fin N → ℝ) :
    (M.map Complex.ofReal)⁻¹ *ᵥ (Complex.ofReal ∘ f) = Complex.ofReal ∘ (M⁻¹ *ᵥ f) := by
  rw [map_ofReal_inv (isUnit_posDef hM)]; ext r; simp [Matrix.mulVec, dotProduct]
private lemma mul_inv_mul_sub_smul_eq_shifted {K M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (ξ : ℂ) :
    M.map Complex.ofReal * ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1) =
      shiftedSystemMatrix K M ξ := by
  have hMc := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_ofReal (isUnit_posDef hM))
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMc, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, shiftedSystemMatrix_def]

private lemma inv_mul_sub_smul_one_inv_eq {K M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    (ξ : ℂ) :
    ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1)⁻¹ =
      (shiftedSystemMatrix K M ξ)⁻¹ * M.map Complex.ofReal := by
  have hMc := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_ofReal (isUnit_posDef hM))
  set A := (M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1
  set B := shiftedSystemMatrix K M ξ
  have hBA : M.map Complex.ofReal * A = B := mul_inv_mul_sub_smul_eq_shifted hM ξ
  by_cases hB : IsUnit B.det
  · refine Matrix.inv_eq_right_inv ?_
    calc A * (B⁻¹ * M.map Complex.ofReal)
        = ((M.map Complex.ofReal)⁻¹ * (M.map Complex.ofReal * A)) * B⁻¹ * M.map Complex.ofReal := by
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMc, Matrix.one_mul]
      _ = (M.map Complex.ofReal)⁻¹ * ((B * B⁻¹) * M.map Complex.ofReal) := by
          rw [hBA]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv B hB, Matrix.one_mul, Matrix.nonsing_inv_mul _ hMc]
  · have hB0 : B.det = 0 := by simpa [isUnit_iff_ne_zero] using hB
    have hA0 : A.det = 0 :=
      (mul_eq_zero.mp (by rw [← Matrix.det_mul, hBA, hB0])).resolve_left hMc.ne_zero
    simp [Matrix.inv_def, hA0, hB0]

/-- Complex resolvent similarity identity:
`(M^{1/2})_ℂ * (M_ℂ⁻¹ * K_ℂ - ξ • 1)⁻¹ * (M^{-1/2})_ℂ = (S_ℂ - ξ • 1)⁻¹`. -/
theorem posSemidefRpow_half_mul_inv_sub_smul_mul_neg_half {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) {ξ : ℂ} (hξ : ¬ (0 ≤ ξ.re ∧ ξ.im = 0)) :
    (Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal *
        ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1)⁻¹ *
        (Matrix.posSemidefRpow (-1 / 2) M).map Complex.ofReal =
      ((pencilNormalizedMatrix K M).map Complex.ofReal - ξ • 1)⁻¹ := by
  set P := (Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal
  set Q := (Matrix.posSemidefRpow (-1 / 2) M).map Complex.ofReal
  set X := (M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1
  have hsh := isUnit_shiftedSystemMatrix hK hM hξ
  have hMc := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_ofReal (isUnit_posDef hM))
  have hMc_inv : IsUnit (M.map Complex.ofReal)⁻¹ :=
    ⟨⟨_, _, Matrix.nonsing_inv_mul _ hMc, Matrix.mul_nonsing_inv _ hMc⟩, rfl⟩
  have hA_det : IsUnit X.det := by
    rw [show X = (M.map Complex.ofReal)⁻¹ * shiftedSystemMatrix K M ξ by
      rw [← mul_inv_mul_sub_smul_eq_shifted hM ξ, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hMc, Matrix.one_mul]]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hMc_inv.mul hsh)
  have hhn : P * Q = 1 := by
    rw [← map_ofReal_mul, posSemidefRpow_half_mul_neg_half hM, map_ofReal_one]
  have hnh : Q * P = 1 := by
    rw [← map_ofReal_mul, posSemidefRpow_neg_half_mul_half hM, map_ofReal_one]
  have hconj : P * X * Q = (pencilNormalizedMatrix K M).map Complex.ofReal - ξ • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hhn,
      map_ofReal_inv (isUnit_posDef hM), ← map_ofReal_mul, ← map_ofReal_mul, ← map_ofReal_mul]
    congr 1; rw [posSemidefRpow_half_mul_inv_mul K hM]
  refine (Matrix.inv_eq_left_inv ?_).symm; rw [← hconj]
  calc (P * X⁻¹ * Q) * (P * X * Q) = P * (X⁻¹ * (Q * P) * X) * Q := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hnh, Matrix.mul_one, Matrix.nonsing_inv_mul _ hA_det, Matrix.mul_one, hhn]

/-- Vector solve identity `(M_ℂ⁻¹ K_ℂ - ξ • 1)⁻¹ *ᵥ (M_ℂ⁻¹ *ᵥ f_ℂ) = (K_ℂ - ξ M_ℂ)⁻¹ *ᵥ f_ℂ`. -/
theorem inv_mul_sub_smul_inv_mulVec_inv (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (f : Fin N → ℝ) (ξ : ℂ) :
    ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ • 1)⁻¹ *ᵥ
        ((M.map Complex.ofReal)⁻¹ *ᵥ (Complex.ofReal ∘ f)) =
      (shiftedSystemMatrix K M ξ)⁻¹ *ᵥ (Complex.ofReal ∘ f) := by
  have hMc := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_map_ofReal (isUnit_posDef hM))
  rw [inv_mul_sub_smul_one_inv_eq hM ξ, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hMc, Matrix.mul_one]

end PencilNormalization

/-! ### 2. RKFIT Partial Fraction Representation & Conjugate-Symmetry Reduction -/

section RKFITAndConjugateSymmetry

variable {N m K_t : ℕ}

/-- Complex shifted system solution `g = (K - ξ M)⁻¹ f` for a pole `ξ : ℂ`. -/
def rbaShiftedSol (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : ℂ) : Fin N → ℂ :=
  (shiftedSystemMatrix K M ξ)⁻¹ *ᵥ (Complex.ofReal ∘ f)

/-- Definitional unfolding of `TEMInversion.rbaShiftedSol`. -/
theorem rbaShiftedSol_def (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : ℂ) :
    rbaShiftedSol K M f ξ = (shiftedSystemMatrix K M ξ)⁻¹ *ᵥ (Complex.ofReal ∘ f) := rfl

@[simp, grind =]
theorem rbaShiftedSol_apply (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : ℂ)
    (r : Fin N) :
    rbaShiftedSol K M f ξ r = ((shiftedSystemMatrix K M ξ)⁻¹ *ᵥ (Complex.ofReal ∘ f)) r := rfl

private lemma map_starRingEnd_inv (A : Matrix (Fin N) (Fin N) ℂ) :
    (A.map (starRingEnd ℂ))⁻¹ = A⁻¹.map (starRingEnd ℂ) := by
  have h (B : Matrix (Fin N) (Fin N) ℂ) : B.map (starRingEnd ℂ) = (Bᴴ)ᵀ := by
    ext i j; simp [RCLike.star_def]
  rw [h A, h A⁻¹, ← Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_nonsing_inv]

/-- Complex conjugation commutes with pole conjugation on `TEMInversion.rbaShiftedSol`:
`star (g(ξ)) = g(star ξ)` because `K`, `M`, and `f` are real. -/
theorem rbaShiftedSol_star (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : ℂ) :
    star (rbaShiftedSol K M f ξ) = rbaShiftedSol K M f (star ξ) := by
  have hshift :
      (shiftedSystemMatrix K M ξ).map (starRingEnd ℂ) = shiftedSystemMatrix K M (star ξ) := by
    ext i j; simp [shiftedSystemMatrix_apply, RCLike.star_def]
  rw [rbaShiftedSol_def, rbaShiftedSol_def, ← hshift, map_starRingEnd_inv]
  ext r; simp [Matrix.mulVec, dotProduct, RCLike.star_def]

/-- RKFIT rational field approximation at time channel `j`:
`2 Re ∑_{i=1}^m α_i^{[j]} (K - ξ_i M)⁻¹ f`. -/
def rbaFieldApprox (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) : Fin N → ℝ :=
  fun r ↦ 2 * (∑ i, α j i * rbaShiftedSol K M f (ξ i) r).re

theorem rbaFieldApprox_def (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) : rbaFieldApprox K M f ξ α j =
      fun r ↦ 2 * (∑ i, α j i * rbaShiftedSol K M f (ξ i) r).re := rfl

@[simp, grind =]
theorem rbaFieldApprox_apply (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) (r : Fin N) :
    rbaFieldApprox K M f ξ α j r = 2 * (∑ i, α j i * rbaShiftedSol K M f (ξ i) r).re := rfl

/-- Full conjugate-paired rational evaluation using `(M_ℂ⁻¹ K_ℂ - ξ_i I)⁻¹ b_ℂ` and its
conjugate pair `(M_ℂ⁻¹ K_ℂ - star ξ_i I)⁻¹ b_ℂ` with `b = M⁻¹ f`. -/
def rbaConjugatePairEval (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) : Fin N → ℂ :=
  let K_c := K.map Complex.ofReal; let M_c := M.map Complex.ofReal
  let b_c := Complex.ofReal ∘ (M⁻¹ *ᵥ f)
  ∑ i, (α j i • ((M_c⁻¹ * K_c - ξ i • 1)⁻¹ *ᵥ b_c) +
    star (α j i) • ((M_c⁻¹ * K_c - star (ξ i) • 1)⁻¹ *ᵥ b_c))

theorem rbaConjugatePairEval_def (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) :
    rbaConjugatePairEval K M f ξ α j =
      let K_c := K.map Complex.ofReal; let M_c := M.map Complex.ofReal
      let b_c := Complex.ofReal ∘ (M⁻¹ *ᵥ f)
      ∑ i, (α j i • ((M_c⁻¹ * K_c - ξ i • 1)⁻¹ *ᵥ b_c) +
        star (α j i) • ((M_c⁻¹ * K_c - star (ξ i) • 1)⁻¹ *ᵥ b_c)) := rfl

@[simp, grind =]
theorem rbaConjugatePairEval_apply (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) (r : Fin N) :
    rbaConjugatePairEval K M f ξ α j r =
      let K_c := K.map Complex.ofReal; let M_c := M.map Complex.ofReal
      let b_c := Complex.ofReal ∘ (M⁻¹ *ᵥ f)
      ∑ i, (α j i * ((M_c⁻¹ * K_c - ξ i • 1)⁻¹ *ᵥ b_c) r +
        star (α j i) * ((M_c⁻¹ * K_c - star (ξ i) • 1)⁻¹ *ᵥ b_c) r) := by
  simp [rbaConjugatePairEval_def]

/-- **Conjugate-symmetry reduction**: for `M.PosDef`, the `2m`-pole conjugate-pair evaluation
equals `Complex.ofReal ∘ rbaFieldApprox`, needing only `m` solves. -/
theorem rbaConjugatePairEval_eq_rbaFieldApprox (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) :
    rbaConjugatePairEval K M f ξ α j = Complex.ofReal ∘ rbaFieldApprox K M f ξ α j := by
  ext r; simp only [rbaConjugatePairEval_apply, Function.comp_apply, rbaFieldApprox_apply]
  have hpair (η : ℂ) : ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - η • 1)⁻¹ *ᵥ
      (Complex.ofReal ∘ (M⁻¹ *ᵥ f)) = rbaShiftedSol K M f η := by
    rw [← map_ofReal_inv_mulVec hM f, inv_mul_sub_smul_inv_mulVec_inv K hM f η, rbaShiftedSol_def]
  have hconj (i : Fin m) : α j i * rbaShiftedSol K M f (ξ i) r +
      star (α j i) * rbaShiftedSol K M f (star (ξ i)) r =
      ((2 * (α j i * rbaShiftedSol K M f (ξ i) r).re : ℝ) : ℂ) := by
    rw [← rbaShiftedSol_star K M f (ξ i)]
    have hz : star (α j i) * star (rbaShiftedSol K M f (ξ i)) r =
        (starRingEnd ℂ) (α j i * rbaShiftedSol K M f (ξ i) r) := by simp [RCLike.star_def]
    rw [hz, Complex.add_conj]
  simp_rw [hpair, hconj, ← Complex.ofReal_sum, Complex.re_sum, Finset.mul_sum]

/-- Equivalence between the `2m`-pole sum over `Fin.append ξ (star ∘ ξ)` and
`TEMInversion.rbaConjugatePairEval`. -/
theorem rbaConjugatePairEval_eq_sum_append (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t) :
    ∑ k : Fin (m + m), (Fin.append (α j) (star ∘ α j) k) •
        (((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal -
          Fin.append ξ (star ∘ ξ) k • 1)⁻¹ *ᵥ (Complex.ofReal ∘ (M⁻¹ *ᵥ f))) =
      rbaConjugatePairEval K M f ξ α j := by
  rw [Fin.sum_univ_add, rbaConjugatePairEval_def]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply, Finset.sum_add_distrib]

/-- Specialization to `m = 21` (Section 4.4): a `42`-pole conjugate-pair rational evaluation
reduces exactly to `TEMInversion.rbaFieldApprox` using `21` complex shifted solves. -/
theorem rbaFieldApprox_twentyOne_eq_fortyTwo_poles (K : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) (f : Fin N → ℝ)
    (ξ : Fin 21 → ℂ) (α : Fin K_t → Fin 21 → ℂ) (j : Fin K_t) :
    ∑ k : Fin 42, (Fin.append (α j) (star ∘ α j) k) •
        (((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal -
          Fin.append ξ (star ∘ ξ) k • 1)⁻¹ *ᵥ (Complex.ofReal ∘ (M⁻¹ *ᵥ f))) =
      Complex.ofReal ∘ rbaFieldApprox K M f ξ α j :=
  (rbaConjugatePairEval_eq_sum_append K M f ξ α j).trans
    (rbaConjugatePairEval_eq_rbaFieldApprox K hM f ξ α j)

end RKFITAndConjugateSymmetry

/-! ### 3. Uniform-in-Time Scalar-to-Matrix Exponential Error Bound -/

section SpectralErrorBound

variable {N m K_t : ℕ}

/-- Scalar RKFIT rational function `r(z) = 2 Re ∑_{i=1}^m α_i / (z - ξ_i)`. -/
def scalarRbaApprox (ξ : Fin m → ℂ) (α : Fin m → ℂ) (z : ℝ) : ℝ :=
  2 * (∑ i, α i / ((z : ℂ) - ξ i)).re

theorem scalarRbaApprox_def (ξ : Fin m → ℂ) (α : Fin m → ℂ) (z : ℝ) :
    scalarRbaApprox ξ α z = 2 * (∑ i, α i / ((z : ℂ) - ξ i)).re := rfl

/-- The `M`-weighted energy norm `√(v ⬝ᵥ (M *ᵥ v))` on `Fin N → ℝ`. -/
def mEnergyNorm (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (M *ᵥ v))

theorem mEnergyNorm_def (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    mEnergyNorm M v = Real.sqrt (v ⬝ᵥ (M *ᵥ v)) := rfl

/-- Nonnegativity of `TEMInversion.mEnergyNorm`. -/
theorem mEnergyNorm_nonneg (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    0 ≤ mEnergyNorm M v := Real.sqrt_nonneg _

@[simp, grind =]
theorem mEnergyNorm_zero (M : Matrix (Fin N) (Fin N) ℝ) : mEnergyNorm M 0 = 0 := by
  simp [mEnergyNorm_def]

@[simp, grind =]
theorem mEnergyNorm_neg (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    mEnergyNorm M (-v) = mEnergyNorm M v := by
  rw [mEnergyNorm_def, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mEnergyNorm_def]

@[simp, grind =]
theorem mEnergyNorm_smul (M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : Fin N → ℝ) :
    mEnergyNorm M (c • v) = |c| * mEnergyNorm M v := by
  rw [mEnergyNorm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    mEnergyNorm_def]

private lemma norm_toLp_eq_sqrt_dotProduct (w : Fin N → ℝ) :
    ‖WithLp.toLp 2 w‖ = Real.sqrt (w ⬝ᵥ w) := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Equivalence between the `M`-energy norm and the Euclidean `ℓ²`-norm under `M^{1/2}`:
`mEnergyNorm M v = ‖WithLp.toLp 2 (M^{1/2} *ᵥ v)‖` whenever `M.PosSemidef`. -/
theorem mEnergyNorm_eq_norm_posSemidefRpow {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (v : Fin N → ℝ) :
    mEnergyNorm M v = ‖WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2) M *ᵥ v)‖ := by
  rw [mEnergyNorm_def, norm_toLp_eq_sqrt_dotProduct]; congr 1
  have hsym : (Matrix.posSemidefRpow (1 / 2) M)ᵀ = Matrix.posSemidefRpow (1 / 2) M :=
    (Matrix.isSymm_posSemidefRpow (1 / 2) M).eq
  conv_lhs => rw [← posSemidefRpow_half_sq hM]
  nth_rw 1 [← hsym]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma map_ofReal_mulVec (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    A.map Complex.ofReal *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]
private lemma map_ofReal_re_mulVec (A : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) (r : Fin N) :
    (A *ᵥ fun s ↦ (z s).re) r = ((A.map Complex.ofReal *ᵥ z) r).re := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]
private lemma isUnit_of_unitary (U : Matrix.unitaryGroup (Fin N) ℝ) :
    IsUnit (U : Matrix (Fin N) (Fin N) ℝ) :=
  ⟨⟨U, star (U : Matrix (Fin N) (Fin N) ℝ),
    Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
private lemma inv_of_unitary (U : Matrix.unitaryGroup (Fin N) ℝ) :
    (U : Matrix (Fin N) (Fin N) ℝ)⁻¹ = star (U : Matrix (Fin N) (Fin N) ℝ) :=
  Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
private lemma norm_toLp_unitary_mulVec (U : Matrix.unitaryGroup (Fin N) ℝ) (z : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((U : Matrix (Fin N) (Fin N) ℝ) *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  rw [norm_toLp_eq_sqrt_dotProduct, norm_toLp_eq_sqrt_dotProduct]; congr 1
  have hU : (U : Matrix (Fin N) (Fin N) ℝ)ᵀ = star (U : Matrix (Fin N) (Fin N) ℝ) :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
  nth_rw 1 [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, hU, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self U,
    Matrix.one_mulVec]
private lemma norm_toLp_star_unitary_mulVec (U : Matrix.unitaryGroup (Fin N) ℝ) (z : Fin N → ℝ) :
    ‖WithLp.toLp 2 (star (U : Matrix (Fin N) (Fin N) ℝ) *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  simpa only [Unitary.coe_star] using norm_toLp_unitary_mulVec (star U) z
private lemma exp_neg_smul_pencilNormalizedMatrix_eq {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (t : ℝ) :
    let hS := isHermitian_pencilNormalizedMatrix hK (M := M)
    NormedSpace.exp ((-t) • pencilNormalizedMatrix K M) =
      (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal (fun k ↦ Real.exp (-t * hS.eigenvalues k)) *
        star (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  intro hS; set U := (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hspec : (-t) • pencilNormalizedMatrix K M =
      U * Matrix.diagonal (fun k ↦ (-t) * hS.eigenvalues k) * U⁻¹ := by
    conv_lhs => rw [hS.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [inv_of_unitary hS.eigenvectorUnitary, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.diagonal_smul]; rfl
  rw [hspec, Matrix.exp_conj U _ (isUnit_of_unitary hS.eigenvectorUnitary),
    inv_of_unitary hS.eigenvectorUnitary, Matrix.exp_diagonal]
  rw [show NormedSpace.exp (fun k ↦ -t * hS.eigenvalues k) =
      fun k ↦ Real.exp (-t * hS.eigenvalues k) from
    funext fun k ↦ by rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]]
private lemma inv_pencilNormalizedMatrix_sub_smul_one_eq {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) {ξ : ℂ} (hξ : ¬ (0 ≤ ξ.re ∧ ξ.im = 0)) :
    let hS := isHermitian_pencilNormalizedMatrix hK (M := M)
    ((pencilNormalizedMatrix K M).map Complex.ofReal - ξ • 1)⁻¹ =
      (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ).map Complex.ofReal *
        Matrix.diagonal (fun k ↦ ((hS.eigenvalues k : ℂ) - ξ)⁻¹) *
        (star (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)).map Complex.ofReal := by
  intro hS; set U := (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set U_c := U.map Complex.ofReal; set S_c := (star U).map Complex.ofReal
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hUS : U_c * S_c = 1 := by rw [← map_ofReal_mul, hU_mul, map_ofReal_one]
  have hSU : S_c * U_c = 1 := by rw [← map_ofReal_mul, hU_star_mul, map_ofReal_one]
  have hspec_c : (pencilNormalizedMatrix K M).map Complex.ofReal - ξ • 1 =
      U_c * Matrix.diagonal (fun k ↦ (hS.eigenvalues k : ℂ) - ξ) * S_c := by
    have hS_eq : pencilNormalizedMatrix K M = U * Matrix.diagonal hS.eigenvalues * star U := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hS.spectral_theorem
    have hdiag : (Matrix.diagonal hS.eigenvalues).map Complex.ofReal -
        ξ • (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.diagonal (fun k ↦ (hS.eigenvalues k : ℂ) - ξ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc (pencilNormalizedMatrix K M).map Complex.ofReal - ξ • 1
        = U_c * (Matrix.diagonal hS.eigenvalues).map Complex.ofReal * S_c -
            U_c * (ξ • (1 : Matrix (Fin N) (Fin N) ℂ)) * S_c := by
          conv_lhs => rw [hS_eq]
          rw [map_ofReal_mul, map_ofReal_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUS]
      _ = U_c * Matrix.diagonal (fun k ↦ (hS.eigenvalues k : ℂ) - ξ) * S_c := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, hdiag]
  have hne (k : Fin N) : (hS.eigenvalues k : ℂ) - ξ ≠ 0 := fun h0 ↦ by
    have heq : ξ = ((hS.eigenvalues k : ℝ) : ℂ) := (sub_eq_zero.mp h0).symm
    exact hξ ⟨heq ▸ eigenvalues_pencilNormalizedMatrix_nonneg hK k, by rw [heq]; rfl⟩
  refine Matrix.inv_eq_left_inv ?_; rw [hspec_c]
  set D₁ := Matrix.diagonal fun k ↦ ((hS.eigenvalues k : ℂ) - ξ)⁻¹
  set D₂ := Matrix.diagonal fun k ↦ (hS.eigenvalues k : ℂ) - ξ
  calc (U_c * D₁ * S_c) * (U_c * D₂ * S_c)
      = U_c * (D₁ * (S_c * U_c) * D₂) * S_c := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hSU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp only [inv_mul_cancel₀ (hne _), Matrix.diagonal_one, Matrix.mul_one, hUS]

/-- Exact modal diagonalization of the `M^{1/2}`-weighted approximation residual in the
eigenbasis of `TEMInversion.pencilNormalizedMatrix K M`. -/
theorem posSemidefRpow_half_mulVec_exp_sub_rbaFieldApprox {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (f : Fin N → ℝ) {ξ : Fin m → ℂ}
    (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0)) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t)
    (t_j : ℝ) :
    let hS := isHermitian_pencilNormalizedMatrix hK (M := M)
    Matrix.posSemidefRpow (1 / 2) M *ᵥ
        (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) -
          rbaFieldApprox K M f ξ α j) =
      (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ fun k ↦
        (Real.exp (-t_j * hS.eigenvalues k) - scalarRbaApprox ξ (α j) (hS.eigenvalues k)) *
          (star (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ
            (Matrix.posSemidefRpow (1 / 2) M *ᵥ (M⁻¹ *ᵥ f))) k := by
  intro hS; set U := (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set w : Fin N → ℝ := Matrix.posSemidefRpow (1 / 2) M *ᵥ (M⁻¹ *ᵥ f)
  set c : Fin N → ℝ := star U *ᵥ w
  have hb_w : M⁻¹ *ᵥ f = Matrix.posSemidefRpow (-1 / 2) M *ᵥ w := by
    rw [Matrix.mulVec_mulVec, posSemidefRpow_neg_half_mul_half hM, Matrix.one_mulVec]
  have hexp_term : Matrix.posSemidefRpow (1 / 2) M *ᵥ
      (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f)) =
      U *ᵥ fun k ↦ Real.exp (-t_j * hS.eigenvalues k) * c k := by
    calc Matrix.posSemidefRpow (1 / 2) M *ᵥ
            (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f))
        = (Matrix.posSemidefRpow (1 / 2) M * NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *
            Matrix.posSemidefRpow (-1 / 2) M) *ᵥ w := by
          conv_lhs => rw [hb_w]; simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun k ↦ Real.exp (-t_j * hS.eigenvalues k)) * star U) *ᵥ w := by
          rw [posSemidefRpow_half_mul_exp_neg_smul K hM t_j,
            exp_neg_smul_pencilNormalizedMatrix_eq hK t_j]
      _ = U *ᵥ fun k ↦ Real.exp (-t_j * hS.eigenvalues k) * c k := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; congr 1; ext k
          exact Matrix.mulVec_diagonal _ _ k
  have hsol_w (i : Fin m) :
      (Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal *ᵥ rbaShiftedSol K M f (ξ i) =
        U.map Complex.ofReal *ᵥ fun k ↦ (c k : ℂ) / ((hS.eigenvalues k : ℂ) - ξ i) := by
    have hc_eq : (star U).map Complex.ofReal *ᵥ (Complex.ofReal ∘ w) = Complex.ofReal ∘ c :=
      map_ofReal_mulVec (star U) w
    calc (Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal *ᵥ rbaShiftedSol K M f (ξ i)
        = ((Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal *
            ((M.map Complex.ofReal)⁻¹ * K.map Complex.ofReal - ξ i • 1)⁻¹ *
            (Matrix.posSemidefRpow (-1 / 2) M).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ w) := by
          rw [rbaShiftedSol_def, ← inv_mul_sub_smul_inv_mulVec_inv K hM f (ξ i),
            map_ofReal_inv_mulVec hM f, hb_w, ← map_ofReal_mulVec]
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
      _ = U.map Complex.ofReal *ᵥ (Matrix.diagonal (fun k ↦ ((hS.eigenvalues k : ℂ) - ξ i)⁻¹) *ᵥ
            ((star U).map Complex.ofReal *ᵥ (Complex.ofReal ∘ w))) := by
          rw [posSemidefRpow_half_mul_inv_sub_smul_mul_neg_half hK hM (hξ i),
            inv_pencilNormalizedMatrix_sub_smul_one_eq hK (hξ i),
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U.map Complex.ofReal *ᵥ fun k ↦ (c k : ℂ) / ((hS.eigenvalues k : ℂ) - ξ i) := by
          rw [hc_eq]; congr 1; ext k; simp [Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]
  have hrba_term : Matrix.posSemidefRpow (1 / 2) M *ᵥ rbaFieldApprox K M f ξ α j =
      U *ᵥ fun k ↦ scalarRbaApprox ξ (α j) (hS.eigenvalues k) * c k := by
    ext r; let y : Fin N → ℂ := fun s ↦ 2 * ∑ i : Fin m, α j i * rbaShiftedSol K M f (ξ i) s
    have hMy : (Matrix.posSemidefRpow (1 / 2) M).map Complex.ofReal *ᵥ y =
        U.map Complex.ofReal *ᵥ
          fun k ↦ (2 * ∑ i : Fin m, α j i / ((hS.eigenvalues k : ℂ) - ξ i)) * (c k : ℂ) := by
      rw [show y = (2 : ℂ) • ∑ i : Fin m, α j i • rbaShiftedSol K M f (ξ i) by
        ext s; simp [y, Finset.sum_apply], Matrix.mulVec_smul, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, hsol_w, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum,
        ← Matrix.mulVec_smul]
      congr 1; ext k; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hre_U : (U *ᵥ fun k ↦ scalarRbaApprox ξ (α j) (hS.eigenvalues k) * c k) r =
        ((U.map Complex.ofReal *ᵥ fun k ↦
          (2 * ∑ i : Fin m, α j i / ((hS.eigenvalues k : ℂ) - ξ i)) * (c k : ℂ)) r).re := by
      rw [← map_ofReal_re_mulVec U _ r]; congr 1; ext k; simp [scalarRbaApprox_def, mul_assoc]
    rw [show rbaFieldApprox K M f ξ α j = fun s ↦ (y s).re from by ext s; simp [y],
      map_ofReal_re_mulVec _ y r, hMy, ← hre_U]
  rw [Matrix.mulVec_sub, hexp_term, hrba_term, ← Matrix.mulVec_sub]; congr 1; ext k; simp [sub_mul]

/-- **Spectral error bound on eigenvalues**: if `0 ≤ eps` and `|exp(-t_j λ_k) - r_j(λ_k)| ≤ eps`
at every eigenvalue `λ_k` of `pencilNormalizedMatrix K M`, then the `M`-energy error of
`rbaFieldApprox` is at most `eps * mEnergyNorm M (M⁻¹ *ᵥ f)`. -/
theorem mEnergyNorm_exp_sub_rbaFieldApprox_le_of_eigenvalues {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (f : Fin N → ℝ) {ξ : Fin m → ℂ}
    (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0)) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t)
    (t_j eps : ℝ) (heps : 0 ≤ eps)
    (hbound : ∀ k : Fin N,
      |Real.exp (-t_j * (isHermitian_pencilNormalizedMatrix hK (M := M)).eigenvalues k) -
        scalarRbaApprox ξ (α j)
          ((isHermitian_pencilNormalizedMatrix hK (M := M)).eigenvalues k)| ≤ eps) :
    mEnergyNorm M
        (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) - rbaFieldApprox K M f ξ α j) ≤
      eps * mEnergyNorm M (M⁻¹ *ᵥ f) := by
  let hS := isHermitian_pencilNormalizedMatrix hK (M := M)
  let c : Fin N → ℝ := star (hS.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ
    (Matrix.posSemidefRpow (1 / 2) M *ᵥ (M⁻¹ *ᵥ f))
  have hlhs : mEnergyNorm M (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) -
      rbaFieldApprox K M f ξ α j) = Real.sqrt (∑ k : Fin N, ((Real.exp (-t_j * hS.eigenvalues k) -
        scalarRbaApprox ξ (α j) (hS.eigenvalues k)) * c k) ^ 2) := by
    rw [mEnergyNorm_eq_norm_posSemidefRpow hM.posSemidef,
      posSemidefRpow_half_mulVec_exp_sub_rbaFieldApprox hK hM f hξ α j t_j,
      norm_toLp_unitary_mulVec hS.eigenvectorUnitary, norm_toLp_eq_sqrt_dotProduct]
    simp only [dotProduct, sq]; rfl
  have hrhs : mEnergyNorm M (M⁻¹ *ᵥ f) = Real.sqrt (∑ k : Fin N, c k ^ 2) := by
    rw [mEnergyNorm_eq_norm_posSemidefRpow hM.posSemidef,
      ← norm_toLp_star_unitary_mulVec hS.eigenvectorUnitary, norm_toLp_eq_sqrt_dotProduct]
    simp only [dotProduct, sq]; rfl
  have hsum : ∑ k : Fin N, ((Real.exp (-t_j * hS.eigenvalues k) -
      scalarRbaApprox ξ (α j) (hS.eigenvalues k)) * c k) ^ 2 ≤ eps ^ 2 * ∑ k : Fin N, c k ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [mul_pow, ← sq_abs (Real.exp (-t_j * hS.eigenvalues k) -
      scalarRbaApprox ξ (α j) (hS.eigenvalues k))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hbound k) 2) (sq_nonneg _)
  rw [hlhs, hrhs]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps])

/-- **Main Uniform-in-Time Scalar-to-Matrix Exponential Error Bound**: if
`|exp(-t_j λ) - r_j(λ)| ≤ eps` for all `λ ≥ 0`, then the `M`-energy error of `rbaFieldApprox` at
time `t_j` is at most `eps * mEnergyNorm M (M⁻¹ *ᵥ f)`. -/
theorem mEnergyNorm_exp_sub_rbaFieldApprox_le {K M : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (hM : M.PosDef) (f : Fin N → ℝ) {ξ : Fin m → ℂ}
    (hξ : ∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0)) (α : Fin K_t → Fin m → ℂ) (j : Fin K_t)
    (t_j eps : ℝ)
    (hbound : ∀ lam : ℝ, 0 ≤ lam →
      |Real.exp (-t_j * lam) - scalarRbaApprox ξ (α j) lam| ≤ eps) :
    mEnergyNorm M
        (NormedSpace.exp ((-t_j) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) - rbaFieldApprox K M f ξ α j) ≤
      eps * mEnergyNorm M (M⁻¹ *ᵥ f) :=
  mEnergyNorm_exp_sub_rbaFieldApprox_le_of_eigenvalues hK hM f hξ α j t_j eps
    ((abs_nonneg _).trans (hbound 0 le_rfl))
    (fun k ↦ hbound _ (eigenvalues_pencilNormalizedMatrix_nonneg hK k))

end SpectralErrorBound

/-! ### 4. Algorithm 1 Rank-Distribution, Time-Channel Independence & `Fin 2` Witness -/

section Algorithm1AndWitness

variable {N m K_t p : ℕ}

/-- Local pole index set `I_q ⊆ {0, ..., m - 1}` assigned to MPI rank `q` under `rankOf`. -/
def localPoleFinset (rankOf : Fin m → Fin p) (q : Fin p) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ rankOf i = q
theorem localPoleFinset_def (rankOf : Fin m → Fin p) (q : Fin p) :
    localPoleFinset rankOf q = Finset.univ.filter fun i ↦ rankOf i = q := rfl
@[simp, grind =]
theorem mem_localPoleFinset_iff (rankOf : Fin m → Fin p) (q : Fin p) (i : Fin m) :
    i ∈ localPoleFinset rankOf q ↔ rankOf i = q := by simp [localPoleFinset_def]

/-- Partial linear combination on MPI rank `q` for time channel `j` over its local pole set. -/
def algo1RankPartialEval (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (q : Fin p) (j : Fin K_t) : Fin N → ℂ :=
  ∑ i ∈ localPoleFinset rankOf q, α j i • rbaShiftedSol K M f (ξ i)
theorem algo1RankPartialEval_def (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (q : Fin p)
    (j : Fin K_t) : algo1RankPartialEval K M f ξ α rankOf q j =
      ∑ i ∈ localPoleFinset rankOf q, α j i • rbaShiftedSol K M f (ξ i) := rfl
@[simp, grind =]
theorem algo1RankPartialEval_apply (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (q : Fin p)
    (j : Fin K_t) (r : Fin N) : algo1RankPartialEval K M f ξ α rankOf q j r =
      ∑ i ∈ localPoleFinset rankOf q, α j i * rbaShiftedSol K M f (ξ i) r := by
  simp [algo1RankPartialEval_def, Finset.sum_apply]

/-- Gathered real field response across all `p` MPI ranks for time channel `j` in Algorithm 1. -/
def algo1GatheredApprox (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ) (ξ : Fin m → ℂ)
    (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (j : Fin K_t) : Fin N → ℝ :=
  fun r ↦ 2 * (∑ q : Fin p, algo1RankPartialEval K M f ξ α rankOf q j r).re
theorem algo1GatheredApprox_def (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (j : Fin K_t) :
    algo1GatheredApprox K M f ξ α rankOf j =
      fun r ↦ 2 * (∑ q : Fin p, algo1RankPartialEval K M f ξ α rankOf q j r).re := rfl
@[simp, grind =]
theorem algo1GatheredApprox_apply (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (j : Fin K_t)
    (r : Fin N) : algo1GatheredApprox K M f ξ α rankOf j r =
      2 * (∑ q : Fin p, algo1RankPartialEval K M f ξ α rankOf q j r).re := rfl

/-- Gathering per-rank partial evaluations across any MPI rank assignment `rankOf : Fin m → Fin p`
reproduces `TEMInversion.rbaFieldApprox` identically. -/
theorem algo1_distributed_eq_rbaFieldApprox (K M : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → ℝ)
    (ξ : Fin m → ℂ) (α : Fin K_t → Fin m → ℂ) (rankOf : Fin m → Fin p) (j : Fin K_t) :
    algo1GatheredApprox K M f ξ α rankOf j = rbaFieldApprox K M f ξ α j := by
  ext r; rw [algo1GatheredApprox_apply, rbaFieldApprox_apply]; congr 2
  simp_rw [algo1RankPartialEval_apply, localPoleFinset_def]
  exact Finset.sum_fiberwise Finset.univ rankOf (fun i ↦ α j i * rbaShiftedSol K M f (ξ i) r)

/-- Total number of local shifted solves across all `p` MPI ranks equals `m` (independent of
`K_t`). -/
theorem algo1_localPoleFinset_card_sum (rankOf : Fin m → Fin p) :
    ∑ q : Fin p, (localPoleFinset rankOf q).card = m := by
  simp_rw [localPoleFinset_def, Finset.card_eq_sum_ones]
  rw [Finset.sum_fiberwise Finset.univ rankOf (fun _ ↦ (1 : ℕ))]; simp

/-- Time-channel independence of linear system factorizations in Algorithm 1: across all
`m × K_t` pairs `(pole, channel)`, the number of distinct shifted matrices `K - ξ_i M` is `m`
(independent of `K_t`) whenever `0 < K_t`, `0 < N`, `M.PosDef`, and `ξ` is injective. -/
theorem algo1_unique_shifted_solves_card (hKt : 0 < K_t) (hN : 0 < N)
    (K : Matrix (Fin N) (Fin N) ℝ) {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {ξ : Fin m → ℂ} (hξ : Function.Injective ξ) :
    ((Finset.univ : Finset (Fin m × Fin K_t)).image
      fun pk ↦ shiftedSystemMatrix K M (ξ pk.1)).card = m := by
  have : Nonempty (Fin K_t) := ⟨⟨0, hKt⟩⟩
  have hM00 : M ⟨0, hN⟩ ⟨0, hN⟩ ≠ 0 := (hM.diag_pos (i := ⟨0, hN⟩)).ne'
  have hinj : Function.Injective fun i : Fin m ↦ shiftedSystemMatrix K M (ξ i) := fun i₁ i₂ heq ↦
    hξ <| mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hM00) <| by
      simpa [shiftedSystemMatrix_apply] using congrFun (congrFun heq ⟨0, hN⟩) ⟨0, hN⟩
  have himg : (Finset.univ : Finset (Fin m × Fin K_t)).image
        (fun pk ↦ shiftedSystemMatrix K M (ξ pk.1)) =
      (Finset.univ : Finset (Fin m)).image (fun i ↦ shiftedSystemMatrix K M (ξ i)) := by
    ext A; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, Classical.arbitrary _, h⟩⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- **Concrete nontrivial `Fin 2` non-diagonal witness** with singular `K.PosSemidef`,
`M.PosDef`, non-real complex pole `ξ = -1 + I`, invertible shifted system, exact conjugate-pair
reduction, uniform scalar bound `2 / 3 < 1` on `[0, ∞)`, and `M`-energy exponential error bound
with strictly positive energy norm `0 < mEnergyNorm M (M⁻¹ *ᵥ f)`. -/
theorem exists_rba_fin_two_witness :
    ∃ (K M : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ) (ξ : Fin 1 → ℂ)
      (α : Fin 1 → Fin 1 → ℂ) (t eps : ℝ),
      K 0 1 ≠ 0 ∧ M 0 1 ≠ 0 ∧ K.PosSemidef ∧ M.PosDef ∧
      ξ 0 = -1 + Complex.I ∧ (∀ i, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0)) ∧
      IsUnit (shiftedSystemMatrix K M (ξ 0)) ∧
      rbaConjugatePairEval K M f ξ α 0 = Complex.ofReal ∘ rbaFieldApprox K M f ξ α 0 ∧
      0 < eps ∧ eps < 1 ∧ 0 < mEnergyNorm M (M⁻¹ *ᵥ f) ∧
      (∀ lam : ℝ, 0 ≤ lam → |Real.exp (-t * lam) - scalarRbaApprox ξ (α 0) lam| ≤ eps) ∧
      mEnergyNorm M
          (NormedSpace.exp ((-t) • (M⁻¹ * K)) *ᵥ (M⁻¹ *ᵥ f) - rbaFieldApprox K M f ξ α 0) ≤
        eps * mEnergyNorm M (M⁻¹ *ᵥ f) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let f : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ξ : Fin 1 → ℂ := fun _ ↦ -1 + Complex.I; let α : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ (1 / 2 : ℂ)
  let t : ℝ := 1; let eps : ℝ := 2 / 3
  have hK_psd : K.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [K]),
      fun x ↦ by rw [show star x ⬝ᵥ (K *ᵥ x) = (x 0 - x 1) ^ 2 by
        simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]; exact sq_nonneg _⟩
  have hM_pd : M.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [M]),
      fun x hx ↦ by
        rw [show star x ⬝ᵥ (M *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
          simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
        rcases Function.ne_iff.mp hx with ⟨i, hi⟩
        have hsq : 0 < x i ^ 2 := sq_pos_iff.mpr hi
        fin_cases i <;> dsimp at hsq <;>
          linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  have hξ_off : ∀ i : Fin 1, ¬ (0 ≤ (ξ i).re ∧ (ξ i).im = 0) := fun _ ⟨_, h⟩ ↦ by simp [ξ] at h
  have hb_ne : M⁻¹ *ᵥ f ≠ 0 := fun hb ↦ (fun h ↦ by have h0 := congrFun h 0; simp [f] at h0) <| by
    have h1 := congrArg (M *ᵥ ·) hb
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM_pd.det_pos.ne'),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  have hnorm_pos : 0 < mEnergyNorm M (M⁻¹ *ᵥ f) := by
    rw [mEnergyNorm_def, Real.sqrt_pos]
    simpa only [star_trivial] using hM_pd.dotProduct_mulVec_pos hb_ne
  have hscalar : ∀ lam : ℝ, 0 ≤ lam →
      |Real.exp (-t * lam) - scalarRbaApprox ξ (α 0) lam| ≤ eps := by
    intro lam hlam; set u : ℝ := lam + 1
    have hrba_eq : scalarRbaApprox ξ (α 0) lam = u / (u ^ 2 + 1) := by
      rw [scalarRbaApprox_def, Fin.sum_univ_one]; dsimp only [ξ, α]
      rw [show (lam : ℂ) - (-1 + Complex.I) = ((u : ℂ) - Complex.I) by simp [u]; ring,
        div_eq_mul_inv]
      have hre : ((1 / 2 : ℂ) * ((u : ℂ) - Complex.I)⁻¹).re = (1 / 2 : ℝ) * (u / (u ^ 2 + 1)) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
          Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub]; ring
      rw [hre]; ring
    rw [hrba_eq, show -t * lam = -lam by simp [t], abs_le]
    have hrba_nonneg : 0 ≤ u / (u ^ 2 + 1) := by positivity
    have hrba_le_half : u / (u ^ 2 + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [sq_nonneg (u - 1)]
    have hexp_inv_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 1) zero_lt_two]
      linarith [Real.add_one_lt_exp one_ne_zero]
    have hinv_exp_gt : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ zero_lt_three (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    rcases le_total lam 1 with hle1 | hge1
    · have hexp_ge : 1 / 3 ≤ Real.exp (-lam) :=
        hinv_exp_gt.le.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_le : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hrba_ge : 2 / 5 ≤ u / (u ^ 2 + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [mul_nonneg hlam (sub_nonneg.mpr hle1)]
      constructor <;> linarith
    · have hexp_le : Real.exp (-lam) ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_inv_lt.le
      constructor <;> linarith [(Real.exp_pos (-lam)).le]
  refine ⟨K, M, f, ξ, α, t, eps, by norm_num [K], by norm_num [M], hK_psd, hM_pd, rfl, hξ_off,
    isUnit_shiftedSystemMatrix hK_psd hM_pd (hξ_off 0),
    rbaConjugatePairEval_eq_rbaFieldApprox K hM_pd f ξ α 0,
    by norm_num [eps], by norm_num [eps], hnorm_pos, hscalar,
    mEnergyNorm_exp_sub_rbaFieldApprox_le hK_psd hM_pd f hξ_off α 0 t eps hscalar⟩

end Algorithm1AndWitness

end TEMInversion
