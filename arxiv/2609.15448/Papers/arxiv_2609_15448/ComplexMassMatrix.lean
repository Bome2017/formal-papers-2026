module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gjerrit Meinsma, "Planar Pendulums in
   Complex Coordinates", arXiv:2609.15448, https://arxiv.org/abs/2609.15448. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_15448.PendulumTree

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.RCLike.Basic

/-!
# Complex Mass Matrix and Its Real and Imaginary Parts

This module defines the complex mass matrix `ℳ(φ)` (`\eqref{massmat}`) of a planar pendulum tree
along with its real and imaginary parts `ℳ_re(φ)` and `ℳ_im(φ)`, and establishes its Hermitian
positive definiteness, the symmetry, positive definiteness, and invertibility of `ℳ_re(φ)`,
translation invariance `ℳ(φ + c 1) = ℳ(φ)`, and the simplified formula at `φ = 0`.

## Main declarations

* `expIVec` / `negExpIVec` / `cosVec` / `sinVec` / `sqVec`: entrywise functions on `Fin n → ℝ`.
* `complexMassMatrix`: `ℳ(φ) = diag(e^{-iφ} ⊙ ℓ) Sᵀ diag(m) S diag(ℓ ⊙ e^{iφ})`.
* `realMassMatrix` / `imagMassMatrix`: entrywise real and imaginary parts `ℳ_re(φ)` and `ℳ_im(φ)`.
* `posDef_complexMassMatrix`: `ℳ(φ)` is Hermitian and positive definite.
* `posDef_realMassMatrix` / `isUnit_realMassMatrix`: `ℳ_re(φ)` is symmetric, positive definite,
  and invertible.
* `complexMassMatrix_add_const`: shift invariance `ℳ(φ + c 1) = ℳ(φ)`.
* `realMassMatrix_zero`: `ℳ_re(0) = diag(ℓ) Sᵀ diag(m) S diag(ℓ)`.

## Source correspondence

* Section 1: entrywise operations (`⊙`, `diag`, `cos`, `sin`, `e^{iφ}`, `1`).
* Section 2 & Section 3 (`\label{CNFP}`, `\eqref{massmat}`): definition and
  positive definiteness / invertibility of `ℳ(φ)` and `ℳ_re(φ)`.
* Section 4: shift invariance `ℳ(φ + c 1) = ℳ(φ)`.
* Section 5: explicit formula `ℳ_re(0) = diag(ℓ) Sᵀ diag(m) S diag(ℓ)`.
-/

@[expose] public section

namespace Papers.arxiv_2609_15448

open Complex Matrix
open scoped ComplexOrder

section VectorOps

variable {n : ℕ}

/-- Entrywise embedding `ℝⁿ → ℂⁿ`. -/
def ofRealVec (v : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ (v i : ℂ)

/-- Entrywise embedding `ℝ^{m×n} → ℂ^{m×n}`. -/
def ofRealMat {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- Entrywise complex exponential `e^{iφ}`. -/
noncomputable def expIVec (φ : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ Complex.exp (Complex.I * (φ i : ℂ))

/-- Entrywise conjugate complex exponential `e^{-iφ}`. -/
noncomputable def negExpIVec (φ : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (φ i : ℂ))

/-- Entrywise cosine `cos(φ)`. -/
noncomputable def cosVec (φ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.cos (φ i)

/-- Entrywise sine `sin(φ)`. -/
noncomputable def sinVec (φ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sin (φ i)

/-- Entrywise square `v^2`. -/
def sqVec (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (v i) ^ 2

@[simp]
theorem ofRealVec_apply (v : Fin n → ℝ) (i : Fin n) :
    ofRealVec v i = (v i : ℂ) :=
  rfl

@[simp]
theorem ofRealMat_apply {m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    ofRealMat M i j = (M i j : ℂ) :=
  rfl

@[simp]
theorem expIVec_apply (φ : Fin n → ℝ) (i : Fin n) :
    expIVec φ i = Complex.exp (Complex.I * (φ i : ℂ)) :=
  rfl

@[simp]
theorem negExpIVec_apply (φ : Fin n → ℝ) (i : Fin n) :
    negExpIVec φ i = Complex.exp (-Complex.I * (φ i : ℂ)) :=
  rfl

@[simp]
theorem cosVec_apply (φ : Fin n → ℝ) (i : Fin n) :
    cosVec φ i = Real.cos (φ i) :=
  rfl

@[simp]
theorem sinVec_apply (φ : Fin n → ℝ) (i : Fin n) :
    sinVec φ i = Real.sin (φ i) :=
  rfl

@[simp]
theorem sqVec_apply (v : Fin n → ℝ) (i : Fin n) :
    sqVec v i = (v i) ^ 2 :=
  rfl

@[simp]
theorem expIVec_zero : expIVec (0 : Fin n → ℝ) = 1 := by
  ext i; simp

@[simp]
theorem negExpIVec_zero : negExpIVec (0 : Fin n → ℝ) = 1 := by
  ext i; simp

@[simp]
theorem expIVec_mul_negExpIVec (φ : Fin n → ℝ) :
    expIVec φ * negExpIVec φ = 1 := by
  ext i
  simp [← Complex.exp_add]

@[simp]
theorem negExpIVec_mul_expIVec (φ : Fin n → ℝ) :
    negExpIVec φ * expIVec φ = 1 := by
  ext i
  simp [← Complex.exp_add]

@[simp]
theorem star_expIVec (φ : Fin n → ℝ) :
    star (expIVec φ) = negExpIVec φ := by
  ext i
  simp only [Pi.star_apply, expIVec_apply, negExpIVec_apply, RCLike.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal]

@[simp]
theorem diagonal_mulVec_eq_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (a b : Fin n → α) :
    diagonal a *ᵥ b = a * b := by
  ext i
  simp [Matrix.mulVec_diagonal]

@[simp]
theorem ofRealMat_transpose (S : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealMat S)ᵀ = ofRealMat Sᵀ :=
  rfl

@[simp]
theorem ofRealMat_conjTranspose (S : Matrix (Fin n) (Fin n) ℝ) :
    (ofRealMat S)ᴴ = ofRealMat Sᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

@[simp]
theorem ofRealMat_diagonal (v : Fin n → ℝ) :
    ofRealMat (diagonal v) = diagonal (ofRealVec v) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

@[simp]
theorem ofRealMat_mul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    ofRealMat (A * B) = ofRealMat A * ofRealMat B := by
  ext i j
  simp [Matrix.mul_apply]

@[simp]
theorem ofRealMat_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ofRealMat A *ᵥ ofRealVec v = ofRealVec (A *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

end VectorOps

section MassMatrix

variable {n : ℕ}

/-- The `n × n` complex mass matrix `\eqref{massmat}`:
`ℳ(φ) = diag(e^{-iφ} ⊙ ℓ) Sᵀ diag(m) S diag(ℓ ⊙ e^{iφ})`. -/
noncomputable def complexMassMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal (negExpIVec φ * ofRealVec ℓ) * (ofRealMat S)ᵀ * diagonal (ofRealVec m) *
    ofRealMat S * diagonal (ofRealVec ℓ * expIVec φ)

theorem complexMassMatrix_def (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    complexMassMatrix S m ℓ φ =
      diagonal (negExpIVec φ * ofRealVec ℓ) * (ofRealMat S)ᵀ * diagonal (ofRealVec m) *
        ofRealMat S * diagonal (ofRealVec ℓ * expIVec φ) :=
  rfl

/-- The real part `ℳ_re(φ)` of the complex mass matrix `ℳ(φ)`. -/
noncomputable def realMassMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (complexMassMatrix S m ℓ φ).map Complex.re

theorem realMassMatrix_def (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    realMassMatrix S m ℓ φ = (complexMassMatrix S m ℓ φ).map Complex.re :=
  rfl

/-- The imaginary part `ℳ_im(φ)` of the complex mass matrix `ℳ(φ)`. -/
noncomputable def imagMassMatrix (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (complexMassMatrix S m ℓ φ).map Complex.im

theorem imagMassMatrix_def (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) :
    imagMassMatrix S m ℓ φ = (complexMassMatrix S m ℓ φ).map Complex.im :=
  rfl

theorem complexMassMatrix_apply (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ φ : Fin n → ℝ)
    (j k : Fin n) :
    complexMassMatrix S m ℓ φ j k =
      Complex.exp (-Complex.I * (φ j : ℂ)) * (ℓ j : ℂ) *
        (∑ r : Fin n, (S r j : ℂ) * (m r : ℂ) * (S r k : ℂ)) *
        (ℓ k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)) := by
  simp only [complexMassMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    ofRealMat_apply, ofRealVec_apply, negExpIVec_apply, expIVec_apply, Pi.mul_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

theorem complexMassMatrix_eq_re_add_im (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ φ : Fin n → ℝ) :
    complexMassMatrix S m ℓ φ =
      ofRealMat (realMassMatrix S m ℓ φ) + Complex.I • ofRealMat (imagMassMatrix S m ℓ φ) := by
  ext j k
  simp only [realMassMatrix, imagMassMatrix, ofRealMat_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

/-- Factorization `ℳ(φ) = Xᴴ diag(m) X` where `X = S diag(ℓ ⊙ e^{iφ})`. -/
theorem complexMassMatrix_eq_conjTranspose_mul_diagonal_mul
    (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ φ : Fin n → ℝ) :
    let X : Matrix (Fin n) (Fin n) ℂ := ofRealMat S * diagonal (ofRealVec ℓ * expIVec φ)
    complexMassMatrix S m ℓ φ = Xᴴ * diagonal (ofRealVec m) * X := by
  intro X
  have hdiag : (diagonal (ofRealVec ℓ * expIVec φ))ᴴ = diagonal (negExpIVec φ * ofRealVec ℓ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [Matrix.conjTranspose_apply, RCLike.star_def, ← Complex.exp_conj, mul_comm]
    · simp [Matrix.conjTranspose_apply, hjk, Ne.symm hjk]
  simp only [X, complexMassMatrix, Matrix.conjTranspose_mul, hdiag, ofRealMat_conjTranspose,
    ofRealMat_transpose, Matrix.mul_assoc]

/-- **Theorem 3.3 (Matrix properties, complex part)**: for any invertible `S` and positive
masses `m > 0` and lengths `ℓ > 0`, `ℳ(φ)` is positive definite (and hence Hermitian). -/
theorem posDef_complexMassMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (φ : Fin n → ℝ) :
    (complexMassMatrix S m ℓ φ).PosDef := by
  rw [complexMassMatrix_eq_conjTranspose_mul_diagonal_mul]
  have hD : (diagonal (ofRealVec m)).PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    simpa [Complex.lt_def] using hm i
  have hSc : IsUnit (ofRealMat S) := by
    rcases hS with ⟨u, rfl⟩
    refine ⟨⟨ofRealMat u.val, ofRealMat u.inv, ?_, ?_⟩, rfl⟩
    · rw [← ofRealMat_mul, u.val_inv]
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    · rw [← ofRealMat_mul, u.inv_val]
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hdiag_unit : IsUnit (diagonal (ofRealVec ℓ * expIVec φ)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    simp [(hℓ i).ne', Complex.exp_ne_zero]
  have hX : Function.Injective (ofRealMat S * diagonal (ofRealVec ℓ * expIVec φ)).mulVec :=
    Matrix.mulVec_injective_of_isUnit (hSc.mul hdiag_unit)
  exact hD.conjTranspose_mul_mul_same hX

/-- `ℳ(φ)` is Hermitian. -/
theorem isHermitian_complexMassMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (φ : Fin n → ℝ) :
    (complexMassMatrix S m ℓ φ).IsHermitian :=
  (posDef_complexMassMatrix hS hm hℓ φ).isHermitian

/-- The real part of a positive definite complex Hermitian matrix is real positive definite. -/
theorem posDef_map_re_of_posDef {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    (H.map Complex.re).PosDef := by
  have hherm : (H.map Complex.re).IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hH.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.re hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hxc : ofRealVec x ≠ 0 := by
    intro h
    apply hx
    ext i
    exact Complex.ofReal_injective (congrFun h i)
  have hpos := hH.dotProduct_mulVec_pos hxc
  have hre_eq : x ⬝ᵥ (H.map Complex.re *ᵥ x) =
      (star (ofRealVec x) ⬝ᵥ (H *ᵥ ofRealVec x)).re := by
    simp [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  rw [star_trivial, hre_eq]
  exact Complex.pos_iff.mp hpos |>.1

/-- **Theorem 3.3 (Matrix properties, real part)**: `ℳ_re(φ)` is positive definite. -/
theorem posDef_realMassMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (φ : Fin n → ℝ) :
    (realMassMatrix S m ℓ φ).PosDef :=
  posDef_map_re_of_posDef (posDef_complexMassMatrix hS hm hℓ φ)

/-- `ℳ_re(φ)` is symmetric. -/
theorem isSymm_realMassMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (φ : Fin n → ℝ) :
    (realMassMatrix S m ℓ φ).IsSymm :=
  (posDef_realMassMatrix hS hm hℓ φ).isHermitian

/-- **Theorem 3.3 (Matrix properties, invertibility)**: `ℳ_re(φ)` is invertible. -/
theorem isUnit_realMassMatrix {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S)
    {m ℓ : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hℓ : ∀ i, 0 < ℓ i) (φ : Fin n → ℝ) :
    IsUnit (realMassMatrix S m ℓ φ) :=
  (posDef_realMassMatrix hS hm hℓ φ).isUnit

/-- **Section 4 (Shift invariance)**: `ℳ(φ + c 1) = ℳ(φ)` for every constant `c ∈ ℝ`. -/
theorem complexMassMatrix_add_const (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) (c : ℝ) :
    complexMassMatrix S m ℓ (fun i ↦ φ i + c) = complexMassMatrix S m ℓ φ := by
  ext j k
  simp only [complexMassMatrix_apply, Complex.ofReal_add]
  have hexp :
      Complex.exp (-Complex.I * ((φ j : ℂ) + (c : ℂ))) *
        Complex.exp (Complex.I * ((φ k : ℂ) + (c : ℂ))) =
      Complex.exp (-Complex.I * (φ j : ℂ)) * Complex.exp (Complex.I * (φ k : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-Complex.I * ((φ j : ℂ) + (c : ℂ))) * (ℓ j : ℂ) *
        (∑ r : Fin n, (S r j : ℂ) * (m r : ℂ) * (S r k : ℂ)) *
        (ℓ k : ℂ) * Complex.exp (Complex.I * ((φ k : ℂ) + (c : ℂ)))
      = (Complex.exp (-Complex.I * ((φ j : ℂ) + (c : ℂ))) *
          Complex.exp (Complex.I * ((φ k : ℂ) + (c : ℂ)))) *
          ((ℓ j : ℂ) * (∑ r : Fin n, (S r j : ℂ) * (m r : ℂ) * (S r k : ℂ)) * (ℓ k : ℂ)) := by
        ring
    _ = (Complex.exp (-Complex.I * (φ j : ℂ)) * Complex.exp (Complex.I * (φ k : ℂ))) *
          ((ℓ j : ℂ) * (∑ r : Fin n, (S r j : ℂ) * (m r : ℂ) * (S r k : ℂ)) * (ℓ k : ℂ)) := by
        rw [hexp]
    _ = Complex.exp (-Complex.I * (φ j : ℂ)) * (ℓ j : ℂ) *
          (∑ r : Fin n, (S r j : ℂ) * (m r : ℂ) * (S r k : ℂ)) *
          (ℓ k : ℂ) * Complex.exp (Complex.I * (φ k : ℂ)) := by
        ring

/-- Shift invariance for `ℳ_re`: `ℳ_re(φ + c 1) = ℳ_re(φ)`. -/
theorem realMassMatrix_add_const (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) (c : ℝ) :
    realMassMatrix S m ℓ (fun i ↦ φ i + c) = realMassMatrix S m ℓ φ := by
  simp [realMassMatrix, complexMassMatrix_add_const]

/-- Shift invariance for `ℳ_im`: `ℳ_im(φ + c 1) = ℳ_im(φ)`. -/
theorem imagMassMatrix_add_const (S : Matrix (Fin n) (Fin n) ℝ)
    (m ℓ φ : Fin n → ℝ) (c : ℝ) :
    imagMassMatrix S m ℓ (fun i ↦ φ i + c) = imagMassMatrix S m ℓ φ := by
  simp [imagMassMatrix, complexMassMatrix_add_const]

/-- At `φ = 0`, `ℳ(0) = diag(ℓ) Sᵀ diag(m) S diag(ℓ)`. -/
@[simp]
theorem complexMassMatrix_zero (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ : Fin n → ℝ) :
    complexMassMatrix S m ℓ 0 =
      ofRealMat (diagonal ℓ * Sᵀ * diagonal m * S * diagonal ℓ) := by
  simp [complexMassMatrix]

/-- At `φ = 0`, `ℳ_re(0) = diag(ℓ) Sᵀ diag(m) S diag(ℓ)` (Section 5, line 681). -/
@[simp]
theorem realMassMatrix_zero (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ : Fin n → ℝ) :
    realMassMatrix S m ℓ 0 = diagonal ℓ * Sᵀ * diagonal m * S * diagonal ℓ := by
  ext i j
  rw [realMassMatrix_def, complexMassMatrix_zero]
  simp only [Matrix.map_apply, ofRealMat_apply, Complex.ofReal_re]

/-- At `φ = 0`, `ℳ_im(0) = 0`. -/
@[simp]
theorem imagMassMatrix_zero (S : Matrix (Fin n) (Fin n) ℝ) (m ℓ : Fin n → ℝ) :
    imagMassMatrix S m ℓ 0 = 0 := by
  ext i j
  rw [imagMassMatrix_def, complexMassMatrix_zero]
  simp only [Matrix.map_apply, ofRealMat_apply, Complex.ofReal_im, Matrix.zero_apply]

end MassMatrix

end Papers.arxiv_2609_15448
