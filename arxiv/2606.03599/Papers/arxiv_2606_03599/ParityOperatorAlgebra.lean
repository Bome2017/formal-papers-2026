module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2606_03599.BodyDiagShiftSymbols
public import Papers.arxiv_2606_03599.Defs

import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Parity Operator Algebra and Shift-Parity Commutation

Half-period Fourier phase invariance (`halfShift12`, `halfShift13`, `halfShift23`), parity
operator algebra (`parityOp12`/`parityOp13` and lifted velocity/stress counterparts), shift-parity
commutation (`stepShift`, `bodyDiagShift`, `cartDerivOp`, `discreteDivMat`), and commutation of
`discreteStiffMat` with `velParityOp12` and `velParityOp13`.

## Main declarations

- `Papers.arxiv_2606_03599.halfShift12`, `Papers.arxiv_2606_03599.halfShift13`,
  `Papers.arxiv_2606_03599.halfShift23`, `Papers.arxiv_2606_03599.stepShift`.
- `Papers.arxiv_2606_03599.bodyDiagShiftSymbol_halfShift12`,
  `Papers.arxiv_2606_03599.bodyDiagShiftSymbol_halfShift13`,
  `Papers.arxiv_2606_03599.bodyDiagShiftSymbol_halfShift23`.
- `Papers.arxiv_2606_03599.isHermitian_parityOp12`,
  `Papers.arxiv_2606_03599.isHermitian_parityOp13`,
  `Papers.arxiv_2606_03599.parityOp12_mul_self`,
  `Papers.arxiv_2606_03599.parityOp13_mul_self`,
  `Papers.arxiv_2606_03599.parityOp12_mem_unitaryGroup`,
  `Papers.arxiv_2606_03599.parityOp13_mem_unitaryGroup`,
  `Papers.arxiv_2606_03599.commute_parityOp12_parityOp13` (plus `velParityOp*` and
  `stressParityOp*` counterparts).
- `Papers.arxiv_2606_03599.parityOp12_mul_stepShift`,
  `Papers.arxiv_2606_03599.parityOp13_mul_stepShift`,
  `Papers.arxiv_2606_03599.bodyDiagShift_eq_stepShift`,
  `Papers.arxiv_2606_03599.parityOp12_mul_bodyDiagShift`,
  `Papers.arxiv_2606_03599.parityOp13_mul_bodyDiagShift`,
  `Papers.arxiv_2606_03599.velParityOp12_mul_discreteDivMat`,
  `Papers.arxiv_2606_03599.velParityOp13_mul_discreteDivMat`,
  `Papers.arxiv_2606_03599.discreteStiffMat_comm_velParityOp12`,
  `Papers.arxiv_2606_03599.discreteStiffMat_comm_velParityOp13`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Section 4
  (`\label{eq:Sd_phase_maintext}`,
  `\label{eq:Gamma12_13_sign_main}`–`\label{eq:C_M_Gamma_comm_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

/-! ### 1. Half-Period Fourier Phase Invariance -/
section HalfPeriodInvariance

/-- Half-period shift `(p, q, r) ↦ (p + n₁/2, q + n₂/2, r)` modulo `(n₁, n₂, n₃)`. -/
def halfShift12 (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] (m : Grid3D n₁ n₂ n₃) :
    Grid3D n₁ n₂ n₃ :=
  (m.1, (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2 + Fin.ofNat n₁ (n₁ / 2)))
/-- Definitional unfolding of `halfShift12`. -/
lemma halfShift12_def (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] (m : Grid3D n₁ n₂ n₃) :
    halfShift12 n₁ n₂ n₃ m =
      (m.1, (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2 + Fin.ofNat n₁ (n₁ / 2))) := by rfl
/-- Entrywise evaluation of `halfShift12`. -/
@[simp] lemma halfShift12_apply (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂] (m : Grid3D n₁ n₂ n₃) :
    halfShift12 n₁ n₂ n₃ m =
      (m.1, (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2 + Fin.ofNat n₁ (n₁ / 2))) := by rfl
/-- Half-period shift `(p, q, r) ↦ (p + n₁/2, q, r + n₃/2)` modulo `(n₁, n₂, n₃)`. -/
def halfShift13 (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    Grid3D n₁ n₂ n₃ :=
  (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1, m.2.2 + Fin.ofNat n₁ (n₁ / 2)))
/-- Definitional unfolding of `halfShift13`. -/
lemma halfShift13_def (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    halfShift13 n₁ n₂ n₃ m =
      (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1, m.2.2 + Fin.ofNat n₁ (n₁ / 2))) := by rfl
/-- Entrywise evaluation of `halfShift13`. -/
@[simp] lemma halfShift13_apply (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    halfShift13 n₁ n₂ n₃ m =
      (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1, m.2.2 + Fin.ofNat n₁ (n₁ / 2))) := by rfl
/-- Half-period shift `(p, q, r) ↦ (p, q + n₂/2, r + n₃/2)` modulo `(n₁, n₂, n₃)`. -/
def halfShift23 (n₁ n₂ n₃ : ℕ) [NeZero n₂] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    Grid3D n₁ n₂ n₃ :=
  (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2))
/-- Definitional unfolding of `halfShift23`. -/
lemma halfShift23_def (n₁ n₂ n₃ : ℕ) [NeZero n₂] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    halfShift23 n₁ n₂ n₃ m =
      (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2)) := by rfl
/-- Entrywise evaluation of `halfShift23`. -/
@[simp] lemma halfShift23_apply (n₁ n₂ n₃ : ℕ) [NeZero n₂] [NeZero n₃] (m : Grid3D n₁ n₂ n₃) :
    halfShift23 n₁ n₂ n₃ m =
      (m.1 + Fin.ofNat n₃ (n₃ / 2), (m.2.1 + Fin.ofNat n₂ (n₂ / 2), m.2.2)) := by rfl

private lemma exp_blochAngle1D_add_half {m : ℕ} [NeZero m] (hm : Even m) (φ : ℝ) (p : Fin m) :
    Complex.exp (Complex.I * (blochAngle1D m φ (p + Fin.ofNat m (m / 2)) : ℂ)) =
      -Complex.exp (Complex.I * (blochAngle1D m φ p : ℂ)) := by
  rcases hm with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by have := NeZero.ne (k + k); omega
  have hmC : ((k + k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let n : ℤ := if (p : ℕ) < k then 0 else 1
  have hval : (((p + Fin.ofNat (k + k) ((k + k) / 2) : Fin (k + k)) : ℕ) : ℝ) =
      (p : ℝ) + (k : ℝ) - (n : ℝ) * ((k + k : ℕ) : ℝ) := by
    rw [Fin.val_add, Fin.val_ofNat, show (k + k) / 2 = k by omega,
      Nat.mod_eq_of_lt (by omega : k < k + k)]
    dsimp [n]; split_ifs with hp
    · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
    · have := p.isLt; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      push_cast [Nat.cast_sub (by omega : k + k ≤ (p : ℕ) + k)]; ring
  have hexp : Complex.I * (blochAngle1D (k + k) φ (p + Fin.ofNat (k + k) ((k + k) / 2)) : ℂ) =
      Complex.I * (blochAngle1D (k + k) φ p : ℂ) + Real.pi * Complex.I -
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [blochAngle1D_def, blochAngle1D_def, hval]; push_cast; field_simp [hmC]; ring
  rw [hexp, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, div_one, mul_neg_one]

private lemma bodyDiagShiftSymbol_eq_prod {n₁ n₂ n₃ : ℕ} (φ : Fin 3 → ℝ) (ℓ : Fin 4)
    (m : Grid3D n₁ n₂ n₃) : bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m =
      Complex.exp (Complex.I * (blochAngle1D n₁ (φ 0) m.2.2 : ℂ)) *
        (if ℓ = 0 ∨ ℓ = 1 then Complex.exp (Complex.I * (blochAngle1D n₂ (φ 1) m.2.1 : ℂ))
          else (Complex.exp (Complex.I * (blochAngle1D n₂ (φ 1) m.2.1 : ℂ)))⁻¹) *
        (if ℓ = 0 ∨ ℓ = 2 then Complex.exp (Complex.I * (blochAngle1D n₃ (φ 2) m.1 : ℂ))
          else (Complex.exp (Complex.I * (blochAngle1D n₃ (φ 2) m.1 : ℂ)))⁻¹) := by
  rw [bodyDiagShiftSymbol_def]; fin_cases ℓ <;> dsimp <;> simp only [Complex.ofReal_add,
    Complex.ofReal_sub, mul_add, mul_sub, Complex.exp_add, Complex.exp_sub, mul_assoc] <;> ring_nf

/-- Half-period invariance of the body-diagonal shift symbols under `halfShift12`. -/
theorem bodyDiagShiftSymbol_halfShift12 (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₂]
    (hn₁ : Even n₁) (hn₂ : Even n₂) (φ : Fin 3 → ℝ) (ℓ : Fin 4) (m : Grid3D n₁ n₂ n₃) :
    bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ (halfShift12 n₁ n₂ n₃ m) =
      bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m := by
  rw [bodyDiagShiftSymbol_eq_prod, bodyDiagShiftSymbol_eq_prod]; simp only [halfShift12_apply,
    exp_blochAngle1D_add_half hn₁, exp_blochAngle1D_add_half hn₂]; split_ifs <;>
    simp only [inv_neg, neg_mul, mul_neg, neg_neg]
/-- Half-period invariance of the body-diagonal shift symbols under `halfShift13`. -/
theorem bodyDiagShiftSymbol_halfShift13 (n₁ n₂ n₃ : ℕ) [NeZero n₁] [NeZero n₃]
    (hn₁ : Even n₁) (hn₃ : Even n₃) (φ : Fin 3 → ℝ) (ℓ : Fin 4) (m : Grid3D n₁ n₂ n₃) :
    bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ (halfShift13 n₁ n₂ n₃ m) =
      bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m := by
  rw [bodyDiagShiftSymbol_eq_prod, bodyDiagShiftSymbol_eq_prod]; simp only [halfShift13_apply,
    exp_blochAngle1D_add_half hn₁, exp_blochAngle1D_add_half hn₃]; split_ifs <;>
    simp only [inv_neg, neg_mul, mul_neg, neg_neg]
/-- Half-period invariance of the body-diagonal shift symbols under `halfShift23`. -/
theorem bodyDiagShiftSymbol_halfShift23 (n₁ n₂ n₃ : ℕ) [NeZero n₂] [NeZero n₃]
    (hn₂ : Even n₂) (hn₃ : Even n₃) (φ : Fin 3 → ℝ) (ℓ : Fin 4) (m : Grid3D n₁ n₂ n₃) :
    bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ (halfShift23 n₁ n₂ n₃ m) =
      bodyDiagShiftSymbol n₁ n₂ n₃ φ ℓ m := by
  rw [bodyDiagShiftSymbol_eq_prod, bodyDiagShiftSymbol_eq_prod]; simp only [halfShift23_apply,
    exp_blochAngle1D_add_half hn₂, exp_blochAngle1D_add_half hn₃]; split_ifs <;>
    simp only [inv_neg, neg_mul, mul_neg, neg_neg]

end HalfPeriodInvariance

/-! ### 2. Parity Operator Algebra -/
section ParityAlgebra

private lemma isHermitian_one_kronecker {α β : Type*} [DecidableEq α]
    {G : Matrix β β ℂ} (hG : G.IsHermitian) : ((1 : Matrix α α ℂ) ⊗ₖ G).IsHermitian := by
  change ((1 : Matrix α α ℂ) ⊗ₖ G)ᴴ = (1 : Matrix α α ℂ) ⊗ₖ G
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hG.eq]
private lemma one_kronecker_mul_self {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {G : Matrix β β ℂ} (hG : G * G = 1) :
    ((1 : Matrix α α ℂ) ⊗ₖ G) * ((1 : Matrix α α ℂ) ⊗ₖ G) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hG, Matrix.one_kronecker_one]
private lemma commute_one_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] {G₁ G₂ : Matrix β β ℂ} (hG : Commute G₁ G₂) :
    Commute ((1 : Matrix α α ℂ) ⊗ₖ G₁) ((1 : Matrix α α ℂ) ⊗ₖ G₂) := by
  change ((1 : Matrix α α ℂ) ⊗ₖ G₁) * ((1 : Matrix α α ℂ) ⊗ₖ G₂) =
    ((1 : Matrix α α ℂ) ⊗ₖ G₂) * ((1 : Matrix α α ℂ) ⊗ₖ G₁)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hG.eq]
private lemma mem_unitary_of_hermitian_invol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hH : G.IsHermitian) (hsq : G * G = 1) :
    G ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; change G * Gᴴ = 1; rw [hH.eq, hsq]

/-- `parityOp12` is Hermitian. -/
theorem isHermitian_parityOp12 (n₁ n₂ n₃ : ℕ) : (parityOp12 n₁ n₂ n₃).IsHermitian := by
  rw [parityOp12_def]; refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext x; simp [paritySign12_def]
/-- `parityOp13` is Hermitian. -/
theorem isHermitian_parityOp13 (n₁ n₂ n₃ : ℕ) : (parityOp13 n₁ n₂ n₃).IsHermitian := by
  rw [parityOp13_def]; refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext x; simp [paritySign13_def]
/-- `parityOp12` is involutive (`Γ₁₂ * Γ₁₂ = 1`). -/
theorem parityOp12_mul_self (n₁ n₂ n₃ : ℕ) : parityOp12 n₁ n₂ n₃ * parityOp12 n₁ n₂ n₃ = 1 := by
  rw [parityOp12_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x; rw [paritySign12_def, ← mul_pow]; norm_num
/-- `parityOp13` is involutive (`Γ₁₃ * Γ₁₃ = 1`). -/
theorem parityOp13_mul_self (n₁ n₂ n₃ : ℕ) : parityOp13 n₁ n₂ n₃ * parityOp13 n₁ n₂ n₃ = 1 := by
  rw [parityOp13_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x; rw [paritySign13_def, ← mul_pow]; norm_num
/-- `parityOp12` belongs to the unitary group on `Grid3D n₁ n₂ n₃`. -/
theorem parityOp12_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    parityOp12 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ :=
  mem_unitary_of_hermitian_invol (isHermitian_parityOp12 n₁ n₂ n₃) (parityOp12_mul_self n₁ n₂ n₃)
/-- `parityOp13` belongs to the unitary group on `Grid3D n₁ n₂ n₃`. -/
theorem parityOp13_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    parityOp13 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (Grid3D n₁ n₂ n₃) ℂ :=
  mem_unitary_of_hermitian_invol (isHermitian_parityOp13 n₁ n₂ n₃) (parityOp13_mul_self n₁ n₂ n₃)
/-- `parityOp12` and `parityOp13` commute. -/
theorem commute_parityOp12_parityOp13 (n₁ n₂ n₃ : ℕ) :
    Commute (parityOp12 n₁ n₂ n₃) (parityOp13 n₁ n₂ n₃) := by
  change parityOp12 n₁ n₂ n₃ * parityOp13 n₁ n₂ n₃ = parityOp13 n₁ n₂ n₃ * parityOp12 n₁ n₂ n₃
  rw [parityOp12_def, parityOp13_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; exact mul_comm _ _

/-- `velParityOp12` is Hermitian. -/
theorem isHermitian_velParityOp12 (n₁ n₂ n₃ : ℕ) : (velParityOp12 n₁ n₂ n₃).IsHermitian := by
  rw [velParityOp12_def]; exact isHermitian_one_kronecker (isHermitian_parityOp12 n₁ n₂ n₃)
/-- `velParityOp13` is Hermitian. -/
theorem isHermitian_velParityOp13 (n₁ n₂ n₃ : ℕ) : (velParityOp13 n₁ n₂ n₃).IsHermitian := by
  rw [velParityOp13_def]; exact isHermitian_one_kronecker (isHermitian_parityOp13 n₁ n₂ n₃)
/-- `velParityOp12` is involutive. -/
theorem velParityOp12_mul_self (n₁ n₂ n₃ : ℕ) :
    velParityOp12 n₁ n₂ n₃ * velParityOp12 n₁ n₂ n₃ = 1 := by
  rw [velParityOp12_def]; exact one_kronecker_mul_self (parityOp12_mul_self n₁ n₂ n₃)
/-- `velParityOp13` is involutive. -/
theorem velParityOp13_mul_self (n₁ n₂ n₃ : ℕ) :
    velParityOp13 n₁ n₂ n₃ * velParityOp13 n₁ n₂ n₃ = 1 := by
  rw [velParityOp13_def]; exact one_kronecker_mul_self (parityOp13_mul_self n₁ n₂ n₃)
/-- `velParityOp12` belongs to the unitary group on `VelIdx n₁ n₂ n₃`. -/
theorem velParityOp12_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    velParityOp12 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (VelIdx n₁ n₂ n₃) ℂ := by
  rw [velParityOp12_def]
  exact Matrix.kronecker_mem_unitary (one_mem _) (parityOp12_mem_unitaryGroup n₁ n₂ n₃)
/-- `velParityOp13` belongs to the unitary group on `VelIdx n₁ n₂ n₃`. -/
theorem velParityOp13_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    velParityOp13 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (VelIdx n₁ n₂ n₃) ℂ := by
  rw [velParityOp13_def]
  exact Matrix.kronecker_mem_unitary (one_mem _) (parityOp13_mem_unitaryGroup n₁ n₂ n₃)
/-- `velParityOp12` and `velParityOp13` commute. -/
theorem commute_velParityOp12_velParityOp13 (n₁ n₂ n₃ : ℕ) :
    Commute (velParityOp12 n₁ n₂ n₃) (velParityOp13 n₁ n₂ n₃) := by
  rw [velParityOp12_def, velParityOp13_def]
  exact commute_one_kronecker (commute_parityOp12_parityOp13 n₁ n₂ n₃)

/-- `stressParityOp12` is Hermitian. -/
theorem isHermitian_stressParityOp12 (n₁ n₂ n₃ : ℕ) : (stressParityOp12 n₁ n₂ n₃).IsHermitian := by
  rw [stressParityOp12_def]; exact isHermitian_one_kronecker (isHermitian_parityOp12 n₁ n₂ n₃)
/-- `stressParityOp13` is Hermitian. -/
theorem isHermitian_stressParityOp13 (n₁ n₂ n₃ : ℕ) : (stressParityOp13 n₁ n₂ n₃).IsHermitian := by
  rw [stressParityOp13_def]; exact isHermitian_one_kronecker (isHermitian_parityOp13 n₁ n₂ n₃)
/-- `stressParityOp12` is involutive. -/
theorem stressParityOp12_mul_self (n₁ n₂ n₃ : ℕ) :
    stressParityOp12 n₁ n₂ n₃ * stressParityOp12 n₁ n₂ n₃ = 1 := by
  rw [stressParityOp12_def]; exact one_kronecker_mul_self (parityOp12_mul_self n₁ n₂ n₃)
/-- `stressParityOp13` is involutive. -/
theorem stressParityOp13_mul_self (n₁ n₂ n₃ : ℕ) :
    stressParityOp13 n₁ n₂ n₃ * stressParityOp13 n₁ n₂ n₃ = 1 := by
  rw [stressParityOp13_def]; exact one_kronecker_mul_self (parityOp13_mul_self n₁ n₂ n₃)
/-- `stressParityOp12` belongs to the unitary group on `StressIdx n₁ n₂ n₃`. -/
theorem stressParityOp12_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    stressParityOp12 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (StressIdx n₁ n₂ n₃) ℂ := by
  rw [stressParityOp12_def]
  exact Matrix.kronecker_mem_unitary (one_mem _) (parityOp12_mem_unitaryGroup n₁ n₂ n₃)
/-- `stressParityOp13` belongs to the unitary group on `StressIdx n₁ n₂ n₃`. -/
theorem stressParityOp13_mem_unitaryGroup (n₁ n₂ n₃ : ℕ) :
    stressParityOp13 n₁ n₂ n₃ ∈ Matrix.unitaryGroup (StressIdx n₁ n₂ n₃) ℂ := by
  rw [stressParityOp13_def]
  exact Matrix.kronecker_mem_unitary (one_mem _) (parityOp13_mem_unitaryGroup n₁ n₂ n₃)
/-- `stressParityOp12` and `stressParityOp13` commute. -/
theorem commute_stressParityOp12_stressParityOp13 (n₁ n₂ n₃ : ℕ) :
    Commute (stressParityOp12 n₁ n₂ n₃) (stressParityOp13 n₁ n₂ n₃) := by
  rw [stressParityOp12_def, stressParityOp13_def]
  exact commute_one_kronecker (commute_parityOp12_parityOp13 n₁ n₂ n₃)

end ParityAlgebra

/-! ### 3. Shift-Parity Commutation Relations -/
section ShiftParityCommutation

private def altParity1D (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun r : Fin m ↦ (-1 : ℂ) ^ (r : ℕ)
private lemma altParity1D_mul_blochShift1D {m : ℕ} (hm : Even m) (φ : ℝ) :
    altParity1D m * blochShift1D m φ = -(blochShift1D m φ * altParity1D m) := by
  ext r c; rcases hm with ⟨k, rfl⟩
  simp only [altParity1D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    blochShift1D_apply]
  split_ifs with h1 h2
  · rw [← h1, pow_succ]; ring
  · have hk0 : k ≠ 0 := by omega
    have hpow : (-1 : ℂ) ^ (r : ℕ) = -1 := by
      have hr : (r : ℕ) = 2 * (k - 1) + 1 := by omega
      rw [hr, pow_add, pow_mul]; norm_num
    rw [hpow, h2.2, pow_zero]; ring
  · ring
private lemma kronecker_neg_left {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp
private lemma kronecker_neg_right {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext; simp
private lemma kron_mul3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) (C₁ C₂ : Matrix γ γ ℂ) :
    (A₁ ⊗ₖ (B₁ ⊗ₖ C₁)) * (A₂ ⊗ₖ (B₂ ⊗ₖ C₂)) = (A₁ * A₂) ⊗ₖ ((B₁ * B₂) ⊗ₖ (C₁ * C₂)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
private lemma parityOp12_eq_kronecker (n₁ n₂ n₃ : ℕ) :
    parityOp12 n₁ n₂ n₃ =
      (1 : Matrix (Fin n₃) (Fin n₃) ℂ) ⊗ₖ (altParity1D n₂ ⊗ₖ altParity1D n₁) := by
  ext ⟨k, ⟨j, i⟩⟩ ⟨k', ⟨j', i'⟩⟩
  simp only [parityOp12_apply, paritySign12_def, Matrix.kronecker_apply, Matrix.one_apply,
    altParity1D, Matrix.diagonal_apply]
  by_cases hk : k = k' <;> by_cases hj : j = j' <;> by_cases hi : i = i' <;>
    simp [hk, hj, hi, pow_add, mul_comm]
private lemma parityOp13_eq_kronecker (n₁ n₂ n₃ : ℕ) :
    parityOp13 n₁ n₂ n₃ =
      altParity1D n₃ ⊗ₖ ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ altParity1D n₁) := by
  ext ⟨k, ⟨j, i⟩⟩ ⟨k', ⟨j', i'⟩⟩
  simp only [parityOp13_apply, paritySign13_def, Matrix.kronecker_apply, Matrix.one_apply,
    altParity1D, Matrix.diagonal_apply]
  by_cases hk : k = k' <;> by_cases hj : j = j' <;> by_cases hi : i = i' <;>
    simp [hk, hj, hi, pow_add, mul_comm]

/-- `parityOp12` anticommutes with `shiftH1` when `n₁` is even. -/
theorem parityOp12_mul_shiftH1 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (φ₁ : ℝ) :
    parityOp12 n₁ n₂ n₃ * shiftH1 n₁ n₂ n₃ φ₁ = -(shiftH1 n₁ n₂ n₃ φ₁ * parityOp12 n₁ n₂ n₃) := by
  rw [parityOp12_eq_kronecker, shiftH1_def, kron_mul3, kron_mul3,
    altParity1D_mul_blochShift1D hn₁]; simp [kronecker_neg_right]
/-- `parityOp12` anticommutes with `shiftH2` when `n₂` is even. -/
theorem parityOp12_mul_shiftH2 (n₁ n₂ n₃ : ℕ) (hn₂ : Even n₂) (φ₂ : ℝ) :
    parityOp12 n₁ n₂ n₃ * shiftH2 n₁ n₂ n₃ φ₂ = -(shiftH2 n₁ n₂ n₃ φ₂ * parityOp12 n₁ n₂ n₃) := by
  rw [parityOp12_eq_kronecker, shiftH2_def, kron_mul3, kron_mul3,
    altParity1D_mul_blochShift1D hn₂]; simp [kronecker_neg_left, kronecker_neg_right]
/-- `parityOp12` commutes with `shiftH3`. -/
theorem parityOp12_mul_shiftH3 (n₁ n₂ n₃ : ℕ) (φ₃ : ℝ) :
    parityOp12 n₁ n₂ n₃ * shiftH3 n₁ n₂ n₃ φ₃ = shiftH3 n₁ n₂ n₃ φ₃ * parityOp12 n₁ n₂ n₃ := by
  rw [parityOp12_eq_kronecker, shiftH3_def, kron_mul3, kron_mul3]; simp
/-- `parityOp13` anticommutes with `shiftH1` when `n₁` is even. -/
theorem parityOp13_mul_shiftH1 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (φ₁ : ℝ) :
    parityOp13 n₁ n₂ n₃ * shiftH1 n₁ n₂ n₃ φ₁ = -(shiftH1 n₁ n₂ n₃ φ₁ * parityOp13 n₁ n₂ n₃) := by
  rw [parityOp13_eq_kronecker, shiftH1_def, kron_mul3, kron_mul3,
    altParity1D_mul_blochShift1D hn₁]; simp [kronecker_neg_right]
/-- `parityOp13` commutes with `shiftH2`. -/
theorem parityOp13_mul_shiftH2 (n₁ n₂ n₃ : ℕ) (φ₂ : ℝ) :
    parityOp13 n₁ n₂ n₃ * shiftH2 n₁ n₂ n₃ φ₂ = shiftH2 n₁ n₂ n₃ φ₂ * parityOp13 n₁ n₂ n₃ := by
  rw [parityOp13_eq_kronecker, shiftH2_def, kron_mul3, kron_mul3]; simp
/-- `parityOp13` anticommutes with `shiftH3` when `n₃` is even. -/
theorem parityOp13_mul_shiftH3 (n₁ n₂ n₃ : ℕ) (hn₃ : Even n₃) (φ₃ : ℝ) :
    parityOp13 n₁ n₂ n₃ * shiftH3 n₁ n₂ n₃ φ₃ = -(shiftH3 n₁ n₂ n₃ φ₃ * parityOp13 n₁ n₂ n₃) := by
  rw [parityOp13_eq_kronecker, shiftH3_def, kron_mul3, kron_mul3,
    altParity1D_mul_blochShift1D hn₃]; simp [kronecker_neg_left]

/-- Integer-step 3D Bloch shift `S_d = H₃^{d₂} H₂^{d₁} H₁^{d₀}` for `d : Fin 3 → ℤ`. -/
noncomputable def stepShift (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (d : Fin 3 → ℤ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  Units.val ((isUnit_shiftH3 n₁ n₂ n₃ (φ 2)).unit ^ d 2) *
    Units.val ((isUnit_shiftH2 n₁ n₂ n₃ (φ 1)).unit ^ d 1) *
    Units.val ((isUnit_shiftH1 n₁ n₂ n₃ (φ 0)).unit ^ d 0)
/-- Definitional unfolding of `stepShift`. -/
lemma stepShift_def (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (d : Fin 3 → ℤ) :
    stepShift n₁ n₂ n₃ φ d =
      (((isUnit_shiftH3 n₁ n₂ n₃ (φ 2)).unit ^ d 2 : (Matrix (Grid3D n₁ n₂ n₃)
          (Grid3D n₁ n₂ n₃) ℂ)ˣ) : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ) *
        (((isUnit_shiftH2 n₁ n₂ n₃ (φ 1)).unit ^ d 1 : (Matrix (Grid3D n₁ n₂ n₃)
            (Grid3D n₁ n₂ n₃) ℂ)ˣ) : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ) *
        (((isUnit_shiftH1 n₁ n₂ n₃ (φ 0)).unit ^ d 0 : (Matrix (Grid3D n₁ n₂ n₃)
            (Grid3D n₁ n₂ n₃) ℂ)ˣ) : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ) := by rfl

private lemma mul_pow_of_mul_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℂ) (c : ℂ) (h : G * B = c • (B * G)) (k : ℕ) :
    G * B ^ k = c ^ k • (B ^ k * G) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc G * B ^ (k + 1) = (G * B ^ k) * B := by rw [pow_succ, Matrix.mul_assoc]
      _ = c ^ k • (B ^ k * (G * B)) := by rw [ih]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = c ^ (k + 1) • (B ^ (k + 1) * G) := by
          rw [h]; simp only [Matrix.mul_smul, smul_smul, pow_succ, Matrix.mul_assoc]
private lemma inv_mul_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G U V : Matrix ι ι ℂ) (s : ℂ) (hs : s * s = 1) (hUV : U * V = 1) (hVU : V * U = 1)
    (h : G * U = s • (U * G)) : G * V = s • (V * G) := by
  have h1 : V * G * (U * V) = V * (G * U) * V := by simp only [Matrix.mul_assoc]
  rw [hUV, Matrix.mul_one, h, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hVU,
    Matrix.one_mul] at h1
  calc G * V = (s * s) • (G * V) := by rw [hs, one_smul]
    _ = s • (s • (G * V)) := (smul_smul s s _).symm
    _ = s • (V * G) := by rw [← h1]
private lemma mul_zpow_of_mul_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (u : (Matrix ι ι ℂ)ˣ) (s : ℂ) (hs : s * s = 1)
    (h : G * (u : Matrix ι ι ℂ) = s • ((u : Matrix ι ι ℂ) * G)) (z : ℤ) :
    G * ((u ^ z : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
      s ^ z • (((u ^ z : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * G) := by
  have hinv := inv_mul_eq_smul G (u : Matrix ι ι ℂ)
    ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) s hs (by exact_mod_cast u.mul_inv)
    (by exact_mod_cast u.inv_mul) h
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
    exact mul_pow_of_mul_eq_smul G (u : Matrix ι ι ℂ) s h n
  | negSucc n =>
    rw [_root_.zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      show s ^ Int.negSucc n = s ^ (n + 1) by
        rw [_root_.zpow_negSucc, ← inv_pow, inv_eq_of_mul_eq_one_right hs]]
    exact mul_pow_of_mul_eq_smul G ((u⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) s hinv (n + 1)
private lemma mul_comm_smul3 {ι : Type*} [Fintype ι]
    (G A B C : Matrix ι ι ℂ) (a b c : ℂ)
    (hA : G * A = a • (A * G)) (hB : G * B = b • (B * G)) (hC : G * C = c • (C * G)) :
    G * (A * B * C) = (c * b * a) • ((A * B * C) * G) := by
  calc G * (A * B * C) = ((G * A) * B) * C := by simp only [Matrix.mul_assoc]
    _ = a • ((A * (G * B)) * C) := by rw [hA]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (a * b) • ((A * B) * (G * C)) := by
        rw [hB]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = (c * b * a) • ((A * B * C) * G) := by
        rw [hC]; simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]; congr 1; ring
private lemma parityOp_mul_stepShift_aux (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (d : Fin 3 → ℤ)
    (G : Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ) (s₀ s₁ s₂ : ℂ)
    (hs₀ : s₀ * s₀ = 1) (hs₁ : s₁ * s₁ = 1) (hs₂ : s₂ * s₂ = 1)
    (h0 : G * shiftH1 n₁ n₂ n₃ (φ 0) = s₀ • (shiftH1 n₁ n₂ n₃ (φ 0) * G))
    (h1 : G * shiftH2 n₁ n₂ n₃ (φ 1) = s₁ • (shiftH2 n₁ n₂ n₃ (φ 1) * G))
    (h2 : G * shiftH3 n₁ n₂ n₃ (φ 2) = s₂ • (shiftH3 n₁ n₂ n₃ (φ 2) * G)) :
    G * stepShift n₁ n₂ n₃ φ d =
      (s₀ ^ d 0 * s₁ ^ d 1 * s₂ ^ d 2) • (stepShift n₁ n₂ n₃ φ d * G) := by
  rw [stepShift_def]
  exact mul_comm_smul3 G _ _ _ _ _ _
    (mul_zpow_of_mul_eq_smul G _ s₂ hs₂ (by simpa [IsUnit.unit_spec] using h2) (d 2))
    (mul_zpow_of_mul_eq_smul G _ s₁ hs₁ (by simpa [IsUnit.unit_spec] using h1) (d 1))
    (mul_zpow_of_mul_eq_smul G _ s₀ hs₀ (by simpa [IsUnit.unit_spec] using h0) (d 0))

/-- Commutation of `parityOp12` with `stepShift d` on even grids. -/
theorem parityOp12_mul_stepShift (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) (d : Fin 3 → ℤ) :
    parityOp12 n₁ n₂ n₃ * stepShift n₁ n₂ n₃ φ d =
      (-1 : ℂ) ^ (d 0 + d 1) • (stepShift n₁ n₂ n₃ φ d * parityOp12 n₁ n₂ n₃) := by
  have h := parityOp_mul_stepShift_aux n₁ n₂ n₃ φ d (parityOp12 n₁ n₂ n₃) (-1) (-1) 1
    (by norm_num) (by norm_num) (one_mul 1)
    (by simpa [neg_one_smul] using parityOp12_mul_shiftH1 n₁ n₂ n₃ hn₁ (φ 0))
    (by simpa [neg_one_smul] using parityOp12_mul_shiftH2 n₁ n₂ n₃ hn₂ (φ 1))
    (by simpa using parityOp12_mul_shiftH3 n₁ n₂ n₃ (φ 2))
  rwa [_root_.one_zpow, mul_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] at h
/-- Commutation of `parityOp13` with `stepShift d` on even grids. -/
theorem parityOp13_mul_stepShift (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (φ : Fin 3 → ℝ) (d : Fin 3 → ℤ) :
    parityOp13 n₁ n₂ n₃ * stepShift n₁ n₂ n₃ φ d =
      (-1 : ℂ) ^ (d 0 + d 2) • (stepShift n₁ n₂ n₃ φ d * parityOp13 n₁ n₂ n₃) := by
  have h := parityOp_mul_stepShift_aux n₁ n₂ n₃ φ d (parityOp13 n₁ n₂ n₃) (-1) 1 (-1)
    (by norm_num) (one_mul 1) (by norm_num)
    (by simpa [neg_one_smul] using parityOp13_mul_shiftH1 n₁ n₂ n₃ hn₁ (φ 0))
    (by simpa using parityOp13_mul_shiftH2 n₁ n₂ n₃ (φ 1))
    (by simpa [neg_one_smul] using parityOp13_mul_shiftH3 n₁ n₂ n₃ hn₃ (φ 2))
  rwa [_root_.one_zpow, mul_one, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)] at h
private lemma unit_inv_val_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    ((hA.unit⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = A⁻¹ := by
  have hmul : ((hA.unit⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * A = 1 := by
    have h := Units.inv_mul hA.unit; rwa [IsUnit.unit_spec] at h
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Each body-diagonal shift `bodyDiagShift n₁ n₂ n₃ φ ℓ` equals `stepShift` for
`d = (1, ±1, ±1)`. -/
theorem bodyDiagShift_eq_stepShift (n₁ n₂ n₃ : ℕ) (φ : Fin 3 → ℝ) (ℓ : Fin 4) :
    bodyDiagShift n₁ n₂ n₃ φ ℓ = stepShift n₁ n₂ n₃ φ
      ![1, if ℓ = 0 ∨ ℓ = 1 then 1 else -1, if ℓ = 0 ∨ ℓ = 2 then 1 else -1] := by
  rw [bodyDiagShift_def, stepShift_def]; fin_cases ℓ <;> dsimp [Fin.isValue] <;>
    simp only [_root_.zpow_one, _root_.zpow_neg_one, IsUnit.unit_spec, unit_inv_val_eq_inv]

/-- `parityOp12` commutes with `bodyDiagShift` when `n₁` and `n₂` are even. -/
theorem parityOp12_mul_bodyDiagShift (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (φ : Fin 3 → ℝ) (ℓ : Fin 4) : parityOp12 n₁ n₂ n₃ * bodyDiagShift n₁ n₂ n₃ φ ℓ =
      bodyDiagShift n₁ n₂ n₃ φ ℓ * parityOp12 n₁ n₂ n₃ := by
  rw [bodyDiagShift_eq_stepShift, parityOp12_mul_stepShift n₁ n₂ n₃ hn₁ hn₂]
  fin_cases ℓ <;> norm_num
/-- `parityOp13` commutes with `bodyDiagShift` when `n₁` and `n₃` are even. -/
theorem parityOp13_mul_bodyDiagShift (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (φ : Fin 3 → ℝ) (ℓ : Fin 4) : parityOp13 n₁ n₂ n₃ * bodyDiagShift n₁ n₂ n₃ φ ℓ =
      bodyDiagShift n₁ n₂ n₃ φ ℓ * parityOp13 n₁ n₂ n₃ := by
  rw [bodyDiagShift_eq_stepShift, parityOp13_mul_stepShift n₁ n₂ n₃ hn₁ hn₃]
  fin_cases ℓ <;> norm_num
/-- `parityOp12` commutes with `bodyDiagDiff` when `n₁` and `n₂` are even. -/
theorem parityOp12_mul_bodyDiagDiff (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (h φ : Fin 3 → ℝ) (ℓ : Fin 4) : parityOp12 n₁ n₂ n₃ * bodyDiagDiff n₁ n₂ n₃ h φ ℓ =
      bodyDiagDiff n₁ n₂ n₃ h φ ℓ * parityOp12 n₁ n₂ n₃ := by
  rw [bodyDiagDiff_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, parityOp12_mul_bodyDiagShift n₁ n₂ n₃ hn₁ hn₂]
/-- `parityOp13` commutes with `bodyDiagDiff` when `n₁` and `n₃` are even. -/
theorem parityOp13_mul_bodyDiagDiff (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (h φ : Fin 3 → ℝ) (ℓ : Fin 4) : parityOp13 n₁ n₂ n₃ * bodyDiagDiff n₁ n₂ n₃ h φ ℓ =
      bodyDiagDiff n₁ n₂ n₃ h φ ℓ * parityOp13 n₁ n₂ n₃ := by
  rw [bodyDiagDiff_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, parityOp13_mul_bodyDiagShift n₁ n₂ n₃ hn₁ hn₃]
/-- `parityOp12` commutes with `reconDeriv` when `n₁` and `n₂` are even. -/
theorem parityOp12_mul_reconDeriv (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (h φ : Fin 3 → ℝ) (s : Fin 3) : parityOp12 n₁ n₂ n₃ * reconDeriv n₁ n₂ n₃ h φ s =
      reconDeriv n₁ n₂ n₃ h φ s * parityOp12 n₁ n₂ n₃ := by
  rw [reconDeriv_def]; fin_cases s <;> simp only [Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    parityOp12_mul_bodyDiagDiff n₁ n₂ n₃ hn₁ hn₂]
/-- `parityOp13` commutes with `reconDeriv` when `n₁` and `n₃` are even. -/
theorem parityOp13_mul_reconDeriv (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (h φ : Fin 3 → ℝ) (s : Fin 3) : parityOp13 n₁ n₂ n₃ * reconDeriv n₁ n₂ n₃ h φ s =
      reconDeriv n₁ n₂ n₃ h φ s * parityOp13 n₁ n₂ n₃ := by
  rw [reconDeriv_def]; fin_cases s <;> simp only [Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    parityOp13_mul_bodyDiagDiff n₁ n₂ n₃ hn₁ hn₃]
/-- `parityOp12` commutes with `cartDerivOp` when `n₁` and `n₂` are even. -/
theorem parityOp12_mul_cartDerivOp (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) (m : Fin 3) :
    parityOp12 n₁ n₂ n₃ * cartDerivOp n₁ n₂ n₃ A_lat h φ m =
      cartDerivOp n₁ n₂ n₃ A_lat h φ m * parityOp12 n₁ n₂ n₃ := by
  rw [cartDerivOp_def]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, scaledDerivOp_def, parityOp12_mul_reconDeriv n₁ n₂ n₃ hn₁ hn₂]
/-- `parityOp13` commutes with `cartDerivOp` when `n₁` and `n₃` are even. -/
theorem parityOp13_mul_cartDerivOp (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) (m : Fin 3) :
    parityOp13 n₁ n₂ n₃ * cartDerivOp n₁ n₂ n₃ A_lat h φ m =
      cartDerivOp n₁ n₂ n₃ A_lat h φ m * parityOp13 n₁ n₂ n₃ := by
  rw [cartDerivOp_def]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, scaledDerivOp_def, parityOp13_mul_reconDeriv n₁ n₂ n₃ hn₁ hn₃]

private lemma one_kronecker_mul_apply {c₁ c₂ ι : Type*} [Fintype c₁] [DecidableEq c₁]
    [Fintype ι] (G : Matrix ι ι ℂ) (M : Matrix (c₁ × ι) (c₂ × ι) ℂ)
    (u : c₁) (x : ι) (w : c₂) (y : ι) :
    (((1 : Matrix c₁ c₁ ℂ) ⊗ₖ G) * M) (u, x) (w, y) = ∑ z : ι, G x z * M (u, z) (w, y) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single u (fun _ _ hu' ↦ by simp [hu'.symm]) (by simp)]; simp
private lemma mul_one_kronecker_apply {c₁ c₂ ι : Type*} [Fintype c₂] [DecidableEq c₂]
    [Fintype ι] (M : Matrix (c₁ × ι) (c₂ × ι) ℂ) (G : Matrix ι ι ℂ)
    (u : c₁) (x : ι) (w : c₂) (y : ι) :
    (M * ((1 : Matrix c₂ c₂ ℂ) ⊗ₖ G)) (u, x) (w, y) = ∑ z : ι, M (u, x) (w, z) * G z y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single w (fun _ _ hw' ↦ by simp [hw']) (by simp)]; simp
private lemma kronecker_one_mul_voigtDivBlockMatrix {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ) (D : Fin 3 → Matrix ι ι ℂ) (hGD : ∀ m, G * D m = D m * G) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ G) * voigtDivBlockMatrix D =
      voigtDivBlockMatrix D * ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ G) := by
  classical
  ext ⟨u, x⟩ ⟨w, y⟩
  have hGD_entry : G * voigtDivEntry D u w = voigtDivEntry D u w * G := by
    rw [voigtDivEntry_def]; split_ifs <;> simp [hGD]
  rw [one_kronecker_mul_apply, mul_one_kronecker_apply]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun hGD_entry x) y

/-- Intertwining relation `Γ₁₂^{(v)} * B_h = B_h * Γ₁₂^{(e)}` on even grids. -/
theorem velParityOp12_mul_discreteDivMat (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) :
    velParityOp12 n₁ n₂ n₃ * discreteDivMat n₁ n₂ n₃ A_lat h φ =
      discreteDivMat n₁ n₂ n₃ A_lat h φ * stressParityOp12 n₁ n₂ n₃ := by
  rw [velParityOp12_def, stressParityOp12_def, discreteDivMat_def]
  exact kronecker_one_mul_voigtDivBlockMatrix _ _
    (parityOp12_mul_cartDerivOp n₁ n₂ n₃ hn₁ hn₂ A_lat h φ)
/-- Intertwining relation `Γ₁₃^{(v)} * B_h = B_h * Γ₁₃^{(e)}` on even grids. -/
theorem velParityOp13_mul_discreteDivMat (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) :
    velParityOp13 n₁ n₂ n₃ * discreteDivMat n₁ n₂ n₃ A_lat h φ =
      discreteDivMat n₁ n₂ n₃ A_lat h φ * stressParityOp13 n₁ n₂ n₃ := by
  rw [velParityOp13_def, stressParityOp13_def, discreteDivMat_def]
  exact kronecker_one_mul_voigtDivBlockMatrix _ _
    (parityOp13_mul_cartDerivOp n₁ n₂ n₃ hn₁ hn₃ A_lat h φ)
private lemma conjTranspose_intertwine {α β : Type*} [Fintype α] [Fintype β]
    {B : Matrix α β ℂ} {Gv : Matrix α α ℂ} {Ge : Matrix β β ℂ}
    (hGv : Gv.IsHermitian) (hGe : Ge.IsHermitian) (h : Gv * B = B * Ge) :
    Bᴴ * Gv = Ge * Bᴴ := by
  have hB := congr_arg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hGv.eq, hGe.eq] at hB
/-- Adjoint intertwining relation `B_hᴴ * Γ₁₂^{(v)} = Γ₁₂^{(e)} * B_hᴴ` on even grids. -/
theorem discreteDivMat_conjTranspose_mul_velParityOp12 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₂ : Even n₂) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) :
    (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ * velParityOp12 n₁ n₂ n₃ =
      stressParityOp12 n₁ n₂ n₃ * (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ :=
  conjTranspose_intertwine (isHermitian_velParityOp12 n₁ n₂ n₃)
    (isHermitian_stressParityOp12 n₁ n₂ n₃)
    (velParityOp12_mul_discreteDivMat n₁ n₂ n₃ hn₁ hn₂ A_lat h φ)
/-- Adjoint intertwining relation `B_hᴴ * Γ₁₃^{(v)} = Γ₁₃^{(e)} * B_hᴴ` on even grids. -/
theorem discreteDivMat_conjTranspose_mul_velParityOp13 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁)
    (hn₃ : Even n₃) (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ) :
    (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ * velParityOp13 n₁ n₂ n₃ =
      stressParityOp13 n₁ n₂ n₃ * (discreteDivMat n₁ n₂ n₃ A_lat h φ)ᴴ :=
  conjTranspose_intertwine (isHermitian_velParityOp13 n₁ n₂ n₃)
    (isHermitian_stressParityOp13 n₁ n₂ n₃)
    (velParityOp13_mul_discreteDivMat n₁ n₂ n₃ hn₁ hn₃ A_lat h φ)
private lemma commute_one_kronecker_diagonal_of_isNodewiseLocal
    {c ι : Type*} [Fintype c] [DecidableEq c] [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) {M : Matrix (c × ι) (c × ι) ℂ} (hM : IsNodewiseLocal M) :
    Commute ((1 : Matrix c c ℂ) ⊗ₖ Matrix.diagonal d) M := by
  change ((1 : Matrix c c ℂ) ⊗ₖ Matrix.diagonal d) * M =
    M * ((1 : Matrix c c ℂ) ⊗ₖ Matrix.diagonal d)
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [one_kronecker_mul_apply, mul_one_kronecker_apply,
    Finset.sum_eq_single x (fun _ _ hx' ↦ by simp [hx'.symm]) (by simp),
    Finset.sum_eq_single y (fun _ _ hy' ↦ by simp [hy']) (by simp)]
  simp only [Matrix.diagonal_apply, ↓reduceIte]
  by_cases hxy : x = y
  · subst hxy; exact mul_comm _ _
  · rw [isNodewiseLocal_iff] at hM; rw [hM a b x y hxy, mul_zero, zero_mul]

/-- A nodewise local matrix on `StressIdx` commutes with `stressParityOp12`. -/
theorem stressParityOp12_comm_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h) :
    Commute (stressParityOp12 n₁ n₂ n₃) C_h := by
  rw [stressParityOp12_def, parityOp12_def]
  exact commute_one_kronecker_diagonal_of_isNodewiseLocal paritySign12 hC
/-- A nodewise local matrix on `StressIdx` commutes with `stressParityOp13`. -/
theorem stressParityOp13_comm_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h) :
    Commute (stressParityOp13 n₁ n₂ n₃) C_h := by
  rw [stressParityOp13_def, parityOp13_def]
  exact commute_one_kronecker_diagonal_of_isNodewiseLocal paritySign13 hC
/-- A nodewise local matrix on `VelIdx` commutes with `velParityOp12`. -/
theorem velParityOp12_comm_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : IsNodewiseLocal M_h) :
    Commute (velParityOp12 n₁ n₂ n₃) M_h := by
  rw [velParityOp12_def, parityOp12_def]
  exact commute_one_kronecker_diagonal_of_isNodewiseLocal paritySign12 hM
/-- A nodewise local matrix on `VelIdx` commutes with `velParityOp13`. -/
theorem velParityOp13_comm_of_isNodewiseLocal (n₁ n₂ n₃ : ℕ)
    {M_h : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ} (hM : IsNodewiseLocal M_h) :
    Commute (velParityOp13 n₁ n₂ n₃) M_h := by
  rw [velParityOp13_def, parityOp13_def]
  exact commute_one_kronecker_diagonal_of_isNodewiseLocal paritySign13 hM

end ShiftParityCommutation

/-! ### 4. Discrete Stiffness Parity Commutation -/
section StiffParityCommutation

private lemma discreteStiffMat_comm_aux {n₁ n₂ n₃ : ℕ}
    (B : Matrix (VelIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (Gv : Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ)
    (Ge : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ)
    (hB : Gv * B = B * Ge) (hBH : Bᴴ * Gv = Ge * Bᴴ) (hC : Commute Ge C_h) :
    Commute (B * C_h * Bᴴ) Gv := by
  change (B * C_h * Bᴴ) * Gv = Gv * (B * C_h * Bᴴ)
  calc (B * C_h * Bᴴ) * Gv = B * C_h * (Bᴴ * Gv) := by simp only [Matrix.mul_assoc]
    _ = B * (C_h * Ge) * Bᴴ := by rw [hBH]; simp only [Matrix.mul_assoc]
    _ = (B * Ge) * C_h * Bᴴ := by rw [← hC.eq]; simp only [Matrix.mul_assoc]
    _ = Gv * (B * C_h * Bᴴ) := by rw [← hB]; simp only [Matrix.mul_assoc]

/-- `discreteStiffMat` commutes with `velParityOp12` on even grids for nodewise local `C_h`. -/
theorem discreteStiffMat_comm_velParityOp12 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₂ : Even n₂)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h) :
    Commute (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) (velParityOp12 n₁ n₂ n₃) := by
  rw [discreteStiffMat_def]; exact discreteStiffMat_comm_aux _ _ _ _
    (velParityOp12_mul_discreteDivMat n₁ n₂ n₃ hn₁ hn₂ A_lat h φ)
    (discreteDivMat_conjTranspose_mul_velParityOp12 n₁ n₂ n₃ hn₁ hn₂ A_lat h φ)
    (stressParityOp12_comm_of_isNodewiseLocal n₁ n₂ n₃ hC)
/-- `discreteStiffMat` commutes with `velParityOp13` on even grids for nodewise local `C_h`. -/
theorem discreteStiffMat_comm_velParityOp13 (n₁ n₂ n₃ : ℕ) (hn₁ : Even n₁) (hn₃ : Even n₃)
    (A_lat : Matrix (Fin 3) (Fin 3) ℝ) (h φ : Fin 3 → ℝ)
    {C_h : Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ} (hC : IsNodewiseLocal C_h) :
    Commute (discreteStiffMat n₁ n₂ n₃ A_lat h φ C_h) (velParityOp13 n₁ n₂ n₃) := by
  rw [discreteStiffMat_def]; exact discreteStiffMat_comm_aux _ _ _ _
    (velParityOp13_mul_discreteDivMat n₁ n₂ n₃ hn₁ hn₃ A_lat h φ)
    (discreteDivMat_conjTranspose_mul_velParityOp13 n₁ n₂ n₃ hn₁ hn₃ A_lat h φ)
    (stressParityOp13_comm_of_isNodewiseLocal n₁ n₂ n₃ hC)

end StiffParityCommutation

end Papers.arxiv_2606_03599
