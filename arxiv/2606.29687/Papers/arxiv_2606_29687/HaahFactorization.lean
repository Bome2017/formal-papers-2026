module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29687.BlochQSP
public import Papers.arxiv_2606_29687.ClassLPair

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Haah's Equatorial Factorization for Class-$L$ $\mathrm{SU}(2)$ Polynomial Pairs

This module formalizes Haah's constructive Laurent-polynomial factorization adapted to class-$L$
$\mathrm{SU}(2)$ polynomial pairs $(R, T)$. Starting from the polynomial matrix
$\mathcal{G}_L(R, T)(w)$ encoding $(R, T)$ and their conjugate reciprocals `Polynomial.conjReverse`,
we prove the unit-circle determinant identity $R R^\#_L + T T^\#_L = X^L$, perform the
degree-lowering equatorial peel step (including the degenerate $T(0) = 0$ shift by two), and
deduce that every class-$L$ pair decomposes into $L$ equatorial Laurent primitives times a diagonal
torus phase `TauCeti.SU2.torusExp`. Combined with the angle-extraction dictionary, this yields
depth-$p$ QAOA angles realizing any class-$(2p + 1)$ pair under the standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.29687».classLMatrix`, `Papers.«arxiv-2606.29687».classLPolyMatrix`:
  matrix representation $\mathcal{G}_L(R, T)(w)$ of a class-$L$ polynomial pair.
- `Papers.«arxiv-2606.29687».classLPair_det_poly`: polynomial unitarity identity
  $R R^\#_L + T T^\#_L = X^L$.
- `Papers.«arxiv-2606.29687».equatorialPolyFactor`,
  `Papers.«arxiv-2606.29687».equatorialPolyInvFactor`: linear matrix factors $w P_\varphi +
  Q_\varphi$ and $P_\varphi + w Q_\varphi$.
- `Papers.«arxiv-2606.29687».exists_classLMatrix_eq_equatorialProd`,
  `Papers.«arxiv-2606.29687».exists_equatorialProd_of_isClassLPair`: Haah's equatorial
  factorization for every class-$L$ pair.
- `Papers.«arxiv-2606.29687».exists_angles_of_isClassLPair`: QAOA angle existence for any
  class-$(2p + 1)$ pair.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - `\label{sec:haah}`, `\label{eq:haah}`: `classLMatrix`, `equatorialPolyFactor`,
    `exists_classLMatrix_eq_equatorialProd`, `exists_equatorialProd_of_isClassLPair`,
    `exists_angles_of_isClassLPair`.

-/

public section

namespace Papers.arxiv_2606_29687

open Matrix Polynomial Complex
open scoped ComplexConjugate BigOperators

section PolynomialIdentityAndMatrix

/-- Polynomial matrix $\mathcal{G}_L(R, T)(w)$ evaluated at $w \in \mathbb{C}$. -/
noncomputable def classLMatrix (L : ℕ) (R T : ℂ[X]) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 (R.eval w) (-(T.conjReverse L).eval w) (T.eval w) ((R.conjReverse L).eval w)

lemma classLMatrix_def (L : ℕ) (R T : ℂ[X]) (w : ℂ) :
    classLMatrix L R T w =
      mat2 (R.eval w) (-(T.conjReverse L).eval w) (T.eval w) ((R.conjReverse L).eval w) := by
  rfl

@[simp] lemma classLMatrix_00 (L : ℕ) (R T : ℂ[X]) (w : ℂ) :
    classLMatrix L R T w 0 0 = R.eval w := by rfl

@[simp] lemma classLMatrix_01 (L : ℕ) (R T : ℂ[X]) (w : ℂ) :
    classLMatrix L R T w 0 1 = -(T.conjReverse L).eval w := by rfl

@[simp] lemma classLMatrix_10 (L : ℕ) (R T : ℂ[X]) (w : ℂ) :
    classLMatrix L R T w 1 0 = T.eval w := by rfl

@[simp] lemma classLMatrix_11 (L : ℕ) (R T : ℂ[X]) (w : ℂ) :
    classLMatrix L R T w 1 1 = (R.conjReverse L).eval w := by rfl

/-- Polynomial-entry version of $\mathcal{G}_L(R, T)$ over $\mathbb{C}[X]$. -/
noncomputable def classLPolyMatrix (L : ℕ) (R T : ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] := fun
  | 0, 0 => R
  | 0, 1 => -(T.conjReverse L)
  | 1, 0 => T
  | 1, 1 => R.conjReverse L

lemma classLPolyMatrix_def (L : ℕ) (R T : ℂ[X]) :
    classLPolyMatrix L R T = fun
      | 0, 0 => R
      | 0, 1 => -(T.conjReverse L)
      | 1, 0 => T
      | 1, 1 => R.conjReverse L := by
  rfl

@[simp] lemma classLPolyMatrix_00 (L : ℕ) (R T : ℂ[X]) :
    classLPolyMatrix L R T 0 0 = R := by rfl

@[simp] lemma classLPolyMatrix_01 (L : ℕ) (R T : ℂ[X]) :
    classLPolyMatrix L R T 0 1 = -(T.conjReverse L) := by rfl

@[simp] lemma classLPolyMatrix_10 (L : ℕ) (R T : ℂ[X]) :
    classLPolyMatrix L R T 1 0 = T := by rfl

@[simp] lemma classLPolyMatrix_11 (L : ℕ) (R T : ℂ[X]) :
    classLPolyMatrix L R T 1 1 = R.conjReverse L := by rfl

/-- Polynomial identity $R R^\#_L + T T^\#_L = X^L$ for any class-$L$ pair $(R, T)$. -/
theorem classLPair_det_poly {L : ℕ} {R T : ℂ[X]} (hRT : IsClassLPair L R T) :
    R * R.conjReverse L + T * T.conjReverse L = X ^ L := by
  apply eq_of_eq_on_unit_circle
  intro w hw
  have hCR := eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hRT.palindromic_R hj) hw
  have hCT := eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hRT.antipalindromic_T hj) hw
  have hu : ((‖R.eval w‖ ^ 2 + ‖T.eval w‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hRT.unit_circle w hw
  have hnr : R.eval w * star (R.eval w) = ((‖R.eval w‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnt : T.eval w * star (T.eval w) = ((‖T.eval w‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [eval_add, eval_mul, eval_pow, eval_X, hCR, hCT]
  calc
    R.eval w * (w ^ L * starRingEnd ℂ (R.eval w)) +
        T.eval w * (w ^ L * starRingEnd ℂ (T.eval w))
        = w ^ L * (R.eval w * star (R.eval w) + T.eval w * star (T.eval w)) := by
            simp only [RCLike.star_def]; ring
    _ = w ^ L * ((‖R.eval w‖ ^ 2 + ‖T.eval w‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnr, hnt]; push_cast; ring
    _ = w ^ L := by rw [hu, mul_one]

/-- Determinant formula $\det \mathcal{G}_L(R, T)(w) = w^L$ for all $w \in \mathbb{C}$. -/
theorem classLMatrix_det {L : ℕ} {R T : ℂ[X]} (hRT : IsClassLPair L R T) (w : ℂ) :
    (classLMatrix L R T w).det = w ^ L := by
  have h := congrArg (eval w) (classLPair_det_poly hRT)
  simp only [eval_add, eval_mul, eval_pow, eval_X] at h
  rw [classLMatrix_def, Matrix.det_fin_two]
  simpa [sub_neg_eq_add, mul_comm] using h

/-- For $L \ge 1$, the constant coefficients of a class-$L$ pair have equal modulus:
$\|R_0\| = \|T_0\|$. -/
theorem norm_coeff_zero_eq_of_isClassLPair {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) (hL : 1 ≤ L) :
    ‖R.coeff 0‖ = ‖T.coeff 0‖ := by
  have hRL : R.coeff L = R.coeff 0 := by
    simpa using hRT.palindromic_R.coeff_sub (Nat.zero_le L)
  have hTL : T.coeff L = -T.coeff 0 := by
    simpa using hRT.antipalindromic_T.coeff_sub (Nat.zero_le L)
  have h0 := congrArg (eval 0) (classLPair_det_poly hRT)
  simp only [eval_add, eval_mul, eval_pow, eval_X, zero_pow (by omega : L ≠ 0),
    ← coeff_zero_eq_eval_zero, coeff_conjReverse, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    hRL, hTL, map_neg] at h0
  have hnr : R.coeff 0 * star (R.coeff 0) = (‖R.coeff 0‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hnt : T.coeff 0 * star (T.coeff 0) = (‖T.coeff 0‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdiff : ((‖R.coeff 0‖ ^ 2 - ‖T.coeff 0‖ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [← hnr, ← hnt]
    simp only [RCLike.star_def]
    linear_combination h0
  have hsq : ‖R.coeff 0‖ ^ 2 = ‖T.coeff 0‖ ^ 2 := by
    have hsub : ‖R.coeff 0‖ ^ 2 - ‖T.coeff 0‖ ^ 2 = 0 := by exact_mod_cast hdiff
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end PolynomialIdentityAndMatrix

section ConjugationAndUnitarityHelpers

lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

lemma classLMatrix_unitary {L : ℕ} {R T : ℂ[X]} (hRT : IsClassLPair L R T)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (classLMatrix L R T w)ᴴ * classLMatrix L R T w = 1 := by
  have hCR := eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hRT.palindromic_R hj) hw
  have hCT := eval_conjReverse_of_norm_eq_one
    (fun _ hj ↦ coeff_gt_eq_zero_of_isSignReciprocal hRT.antipalindromic_T hj) hw
  have hwL : star (w ^ L) * w ^ L = 1 := by
    rw [star_pow, ← mul_pow, star_mul_self_of_norm_eq_one hw, one_pow]
  have hsum : star (R.eval w) * R.eval w + star (T.eval w) * T.eval w = 1 := by
    have hnr : star (R.eval w) * R.eval w = ((‖R.eval w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnt : star (T.eval w) * T.eval w = ((‖T.eval w‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnr, hnt]
    exact_mod_cast hRT.unit_circle w hw
  rw [classLMatrix_def, hCR, hCT]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      mat2_00, mat2_01, mat2_10, mat2_11, zero_ne_one, one_ne_zero, ↓reduceIte,
      RCLike.star_def, map_neg, map_mul, Complex.conj_conj]
  · simpa [RCLike.star_def] using hsum
  · ring
  · ring
  · calc
      -((starRingEnd ℂ) (w ^ L) * T.eval w) * -(w ^ L * (starRingEnd ℂ) (T.eval w)) +
          (starRingEnd ℂ) (w ^ L) * R.eval w * (w ^ L * (starRingEnd ℂ) (R.eval w))
          = ((starRingEnd ℂ) (w ^ L) * w ^ L) *
              ((starRingEnd ℂ) (T.eval w) * T.eval w + (starRingEnd ℂ) (R.eval w) * R.eval w) :=
            by ring
      _ = 1 * 1 := by rw [← RCLike.star_def, hwL, add_comm, hsum]
      _ = 1 := mul_one 1

lemma pauli_zHat_mul_classLMatrix_mul {L : ℕ} {R T : ℂ[X]} (hRT : IsClassLPair L R T)
    {w : ℂ} (hw : w ≠ 0) :
    TauCeti.pauli zHat * classLMatrix L R T w * TauCeti.pauli zHat =
      w ^ L • classLMatrix L R T w⁻¹ := by
  have hCR := isSignReciprocal_mul_eval_inv (isSignReciprocal_conjReverse (by simp)
    hRT.palindromic_R) hw
  have hCT := isSignReciprocal_mul_eval_inv (isSignReciprocal_conjReverse (by simp)
    hRT.antipalindromic_T) hw
  rw [pauli_zHat_eq]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [classLMatrix_def, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, mat2_00, mat2_01, mat2_10, mat2_11, mul_zero, add_zero, zero_add,
      zero_mul, one_mul, mul_one, mul_neg, neg_mul, neg_zero, neg_neg]
  · exact (hRT.eval_inv_R hw).symm
  · rw [hCT]; ring
  · rw [hRT.eval_inv_T hw]
  · rw [one_mul] at hCR; exact hCR.symm

lemma eq_conj_of_unitary_fin2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1) (Δ : ℂ) (hdet : U.det = Δ) :
    U 1 1 = Δ * star (U 0 0) ∧ U 0 1 = -(Δ * star (U 1 0)) := by
  have hadj : U.adjugate = Δ • Uᴴ := by
    calc
      U.adjugate = 1 * U.adjugate := (one_mul _).symm
      _ = (Uᴴ * U) * U.adjugate := by rw [hU]
      _ = Uᴴ * (U * U.adjugate) := mul_assoc _ _ _
      _ = Uᴴ * (U.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [Matrix.mul_adjugate]
      _ = Δ • Uᴴ := by rw [hdet, Matrix.mul_smul, Matrix.mul_one]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hadj
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hadj
  rw [Matrix.adjugate_fin_two] at h00 h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
    conjTranspose_apply, smul_eq_mul] at h00 h01
  refine ⟨h00, ?_⟩
  linear_combination -h01

end ConjugationAndUnitarityHelpers

section EquatorialPolynomialFactors

/-- Degree-one equatorial matrix factor $w P_\varphi + Q_\varphi$. -/
noncomputable def equatorialPolyFactor (φ : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  w • equatorialProj φ + equatorialProjComp φ

lemma equatorialPolyFactor_def (φ : ℝ) (w : ℂ) :
    equatorialPolyFactor φ w = w • equatorialProj φ + equatorialProjComp φ := by rfl

/-- Complementary degree-one equatorial matrix factor $P_\varphi + w Q_\varphi$. -/
noncomputable def equatorialPolyInvFactor (φ : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  equatorialProj φ + w • equatorialProjComp φ

lemma equatorialPolyInvFactor_def (φ : ℝ) (w : ℂ) :
    equatorialPolyInvFactor φ w = equatorialProj φ + w • equatorialProjComp φ := by rfl

/-- Factorization $(w P_\varphi + Q_\varphi)(P_\varphi + w Q_\varphi) = w I$. -/
lemma equatorialPolyFactor_mul_inv (φ : ℝ) (w : ℂ) :
    equatorialPolyFactor φ w * equatorialPolyInvFactor φ w =
      w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [equatorialPolyFactor_def, equatorialPolyInvFactor_def]
  calc
    (w • equatorialProj φ + equatorialProjComp φ) *
        (equatorialProj φ + w • equatorialProjComp φ)
        = w • (equatorialProj φ * equatorialProj φ) +
            (w * w) • (equatorialProj φ * equatorialProjComp φ) +
            (equatorialProjComp φ * equatorialProj φ) +
            w • (equatorialProjComp φ * equatorialProjComp φ) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            abel
    _ = w • (equatorialProj φ + equatorialProjComp φ) := by
            rw [equatorialProj_mul_self, equatorialProj_mul_comp, equatorialProjComp_mul_proj,
              equatorialProjComp_mul_self, smul_zero, add_zero, add_zero, smul_add]
    _ = w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [equatorialProj_add_comp]

/-- Relation $(z^2 P_\varphi + Q_\varphi) = z (z P_\varphi + z^{-1} Q_\varphi)$ for $z \ne 0$. -/
lemma equatorialPolyFactor_sq (φ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    equatorialPolyFactor φ (z ^ 2) = z • equatorialLetter φ z := by
  rw [equatorialPolyFactor_def, equatorialLetter_def, smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ hz, one_smul, sq]

private lemma equatorialPolyInvFactor_unitary (φ : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    (equatorialPolyInvFactor φ w)ᴴ * equatorialPolyInvFactor φ w = 1 := by
  have hw_mul : star w * w = 1 := star_mul_self_of_norm_eq_one hw
  rw [equatorialPolyInvFactor_def, conjTranspose_add, conjTranspose_smul,
    conjTranspose_equatorialProj, conjTranspose_equatorialProjComp]
  calc
    (equatorialProj φ + star w • equatorialProjComp φ) *
        (equatorialProj φ + w • equatorialProjComp φ)
        = (equatorialProj φ * equatorialProj φ) +
            w • (equatorialProj φ * equatorialProjComp φ) +
            star w • (equatorialProjComp φ * equatorialProj φ) +
            (star w * w) • (equatorialProjComp φ * equatorialProjComp φ) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              mul_comm w (star w)]
            abel
    _ = equatorialProj φ + equatorialProjComp φ := by
            rw [equatorialProj_mul_self, equatorialProj_mul_comp, equatorialProjComp_mul_proj,
              equatorialProjComp_mul_self, hw_mul, smul_zero, smul_zero, add_zero, add_zero,
              one_smul]
    _ = 1 := equatorialProj_add_comp φ

private lemma equatorialPolyInvFactor_det (φ : ℝ) (w : ℂ) :
    (equatorialPolyInvFactor φ w).det = w := by
  have hexp : Complex.exp (Complex.I * φ) * Complex.exp (-Complex.I * φ) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ↑φ + -Complex.I * ↑φ = 0 by ring, Complex.exp_zero]
  rw [equatorialPolyInvFactor_def, equatorialProj_def, equatorialProjComp_def,
    Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mat2_00, mat2_01, mat2_10, mat2_11]
  calc
    ((1 / 2 : ℂ) * 1 + w * ((1 / 2 : ℂ) * 1)) * ((1 / 2 : ℂ) * 1 + w * ((1 / 2 : ℂ) * 1)) -
        ((1 / 2 : ℂ) * Complex.exp (Complex.I * ↑φ) +
          w * ((1 / 2 : ℂ) * -Complex.exp (Complex.I * ↑φ))) *
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * ↑φ) +
          w * ((1 / 2 : ℂ) * -Complex.exp (-Complex.I * ↑φ)))
        = (1 / 4 : ℂ) * (1 + w) ^ 2 -
            (1 / 4 : ℂ) * (1 - w) ^ 2 *
              (Complex.exp (Complex.I * ↑φ) * Complex.exp (-Complex.I * ↑φ)) := by ring
    _ = (1 / 4 : ℂ) * (1 + w) ^ 2 - (1 / 4 : ℂ) * (1 - w) ^ 2 * 1 := by rw [hexp]
    _ = w := by ring

private lemma pauli_zHat_mul_equatorialPolyInvFactor_mul (φ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    TauCeti.pauli zHat * equatorialPolyInvFactor φ w * TauCeti.pauli zHat =
      w • equatorialPolyInvFactor φ w⁻¹ := by
  rw [equatorialPolyInvFactor_def, equatorialPolyInvFactor_def]
  calc
    TauCeti.pauli zHat * (equatorialProj φ + w • equatorialProjComp φ) * TauCeti.pauli zHat
        = TauCeti.pauli zHat * equatorialProj φ * TauCeti.pauli zHat +
            w • (TauCeti.pauli zHat * equatorialProjComp φ * TauCeti.pauli zHat) := by
            simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = equatorialProjComp φ + w • equatorialProj φ := by
          rw [pauli_zHat_mul_equatorialProj_mul, pauli_zHat_mul_equatorialProjComp_mul]
    _ = w • (equatorialProj φ + w⁻¹ • equatorialProjComp φ) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hw, one_smul, add_comm]

end EquatorialPolynomialFactors

section PeelStepsAndMainTheorems

private lemma equatorialProj_mul_classLMatrix_zero {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) (hL : 1 ≤ L) (hT0 : T.coeff 0 ≠ 0) :
    equatorialProj (Complex.arg (-(R.coeff 0) / T.coeff 0)) * classLMatrix L R T 0 = 0 := by
  set r₀ := R.coeff 0
  set t₀ := T.coeff 0
  set ζ : ℂ := -r₀ / t₀
  set φ : ℝ := Complex.arg ζ
  have hnorm : ‖r₀‖ = ‖t₀‖ := norm_coeff_zero_eq_of_isClassLPair hRT hL
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_div, norm_neg, hnorm]
    exact div_self (norm_ne_zero_iff.mpr hT0)
  have hexp_pos : Complex.exp (Complex.I * φ) = ζ := by
    rw [mul_comm Complex.I (φ : ℂ)]
    calc
      Complex.exp ((φ : ℂ) * Complex.I) =
          ‖ζ‖ * Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) := by
            rw [hζ_norm, Complex.ofReal_one, one_mul]
      _ = ζ := Complex.norm_mul_exp_arg_mul_I ζ
  have hexp_neg : Complex.exp (-Complex.I * φ) = -star r₀ / star t₀ := by
    have hconj : star (Complex.exp (Complex.I * φ)) = Complex.exp (-Complex.I * φ) := by
      rw [RCLike.star_def, ← Complex.exp_conj]
      simp
    rw [← hconj, hexp_pos]
    simp only [ζ, star_div₀, star_neg, neg_div]
  have hnr_nt : r₀ * star r₀ = t₀ * star t₀ := by
    have hnr : r₀ * star r₀ = ((‖r₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnt : t₀ * star t₀ = ((‖t₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnr, hnt, hnorm]
  have hRL : R.coeff L = r₀ := by simpa [r₀] using hRT.palindromic_R.coeff_sub (Nat.zero_le L)
  have hTL : T.coeff L = -t₀ := by
    simpa [t₀] using hRT.antipalindromic_T.coeff_sub (Nat.zero_le L)
  have hst0 : star t₀ ≠ 0 := star_ne_zero.mpr hT0
  rw [equatorialProj_def, classLMatrix_def]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.zero_apply, Fin.sum_univ_two,
      smul_eq_mul, mat2_00, mat2_01, mat2_10, mat2_11, ← coeff_zero_eq_eval_zero,
      coeff_conjReverse, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hRL, hTL, map_neg, neg_neg,
      hexp_pos, hexp_neg, mul_one]
  · change (1 / 2 : ℂ) * r₀ + (1 / 2 : ℂ) * ζ * t₀ = 0
    dsimp [ζ]
    field_simp
    ring
  · have h01 : (1 / 2 : ℂ) * star t₀ + (1 / 2 : ℂ) * (-r₀ / t₀) * star r₀ = 0 := by
      calc
        (1 / 2 : ℂ) * star t₀ + (1 / 2 : ℂ) * (-r₀ / t₀) * star r₀
            = (t₀ * star t₀ - r₀ * star r₀) / (2 * t₀) := by field_simp; ring
        _ = 0 := by rw [hnr_nt, sub_self, zero_div]
    simpa [RCLike.star_def] using h01
  · have h10 : (1 / 2 : ℂ) * (-star r₀ / star t₀) * r₀ + (1 / 2 : ℂ) * t₀ = 0 := by
      calc
        (1 / 2 : ℂ) * (-star r₀ / star t₀) * r₀ + (1 / 2 : ℂ) * t₀
            = (t₀ * star t₀ - r₀ * star r₀) / (2 * star t₀) := by field_simp; ring
        _ = 0 := by rw [hnr_nt, sub_self, zero_div]
    simpa [RCLike.star_def] using h10
  · change (1 / 2 : ℂ) * (-star r₀ / star t₀) * star t₀ + (1 / 2 : ℂ) * star r₀ = 0
    field_simp
    ring

private noncomputable def peelProdEntry (φ : ℝ) (L : ℕ) (R T : ℂ[X]) (i j : Fin 2) : ℂ[X] :=
  (C (equatorialProj φ i 0) + X * C (equatorialProjComp φ i 0)) * classLPolyMatrix L R T 0 j +
    (C (equatorialProj φ i 1) + X * C (equatorialProjComp φ i 1)) * classLPolyMatrix L R T 1 j

private lemma peelProdEntry_eval (φ : ℝ) (L : ℕ) (R T : ℂ[X]) (i j : Fin 2) (w : ℂ) :
    (peelProdEntry φ L R T i j).eval w =
      (equatorialPolyInvFactor φ w * classLMatrix L R T w) i j := by
  have hG : ∀ k : Fin 2, (classLPolyMatrix L R T k j).eval w = classLMatrix L R T w k j := by
    intro k
    fin_cases k <;> fin_cases j <;> simp
  rw [peelProdEntry, eval_add, eval_mul, eval_mul, eval_add, eval_add, eval_mul, eval_mul,
    eval_C, eval_C, eval_C, eval_C, eval_X, hG 0, hG 1]
  rw [equatorialPolyInvFactor_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma peelProdEntry_coeff_zero (φ : ℝ) (L : ℕ) (R T : ℂ[X]) (i j : Fin 2) :
    (peelProdEntry φ L R T i j).coeff 0 = (equatorialProj φ * classLMatrix L R T 0) i j := by
  have hG : ∀ k : Fin 2, (classLPolyMatrix L R T k j).coeff 0 = classLMatrix L R T 0 k j := by
    intro k
    fin_cases k <;> fin_cases j <;> simp [← coeff_zero_eq_eval_zero]
  rw [peelProdEntry, coeff_add, add_mul, add_mul, mul_assoc, mul_assoc, coeff_add, coeff_add,
    coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul_zero, add_zero, add_zero, hG 0, hG 1]
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma peelProdEntry_coeff_ge {φ : ℝ} {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) (hPG0 : equatorialProj φ * classLMatrix L R T 0 = 0)
    (i j : Fin 2) {n : ℕ} (hn : L + 1 ≤ n) :
    (peelProdEntry φ L R T i j).coeff n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hG_deg : ∀ k : Fin 2, (classLPolyMatrix L R T k j).natDegree ≤ L := by
    intro k
    fin_cases k <;> fin_cases j
    · exact hRT.palindromic_R.natDegree_le
    · simpa using natDegree_conjReverse_le L T
    · exact hRT.antipalindromic_T.natDegree_le
    · simpa using natDegree_conjReverse_le L R
  rw [peelProdEntry, coeff_add, add_mul, add_mul, mul_assoc, mul_assoc, coeff_add, coeff_add,
    coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul]
  by_cases hm : m = L
  · rw [hm]
    have hz0 : (classLPolyMatrix L R T 0 j).coeff (L + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 0) (Nat.lt_succ_self L))
    have hz1 : (classLPolyMatrix L R T 1 j).coeff (L + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 1) (Nat.lt_succ_self L))
    have hRL : R.coeff L = R.coeff 0 := by
      simpa using hRT.palindromic_R.coeff_sub (Nat.zero_le L)
    have hTL : T.coeff L = -T.coeff 0 := by
      simpa using hRT.antipalindromic_T.coeff_sub (Nat.zero_le L)
    have hGL : ∀ k : Fin 2,
        (classLPolyMatrix L R T k j).coeff L =
          (TauCeti.pauli zHat * classLMatrix L R T 0 * TauCeti.pauli zHat) k j := by
      intro k
      rw [pauli_zHat_eq]
      fin_cases k <;> fin_cases j <;>
        simp [classLMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
          ← coeff_zero_eq_eval_zero, coeff_conjReverse, hRL, hTL]
    have hQPG : equatorialProjComp φ *
        (TauCeti.pauli zHat * classLMatrix L R T 0 * TauCeti.pauli zHat) = 0 := by
      rw [← pauli_zHat_mul_equatorialProj_mul, ← pauli_zHat_conj_mul, hPG0, Matrix.mul_zero,
        Matrix.zero_mul]
    rw [hz0, hz1, mul_zero, mul_zero, zero_add, zero_add, hGL 0, hGL 1,
      ← Fin.sum_univ_two fun k ↦
        equatorialProjComp φ i k *
          (TauCeti.pauli zHat * classLMatrix L R T 0 * TauCeti.pauli zHat) k j,
      ← Matrix.mul_apply, hQPG, Matrix.zero_apply]
  · have hm_gt : L < m := by omega
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 0) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 0) hm_gt),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 1) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hG_deg 1) hm_gt)]
    ring

private lemma peel_step {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) (hL : 1 ≤ L) (hT0 : T.coeff 0 ≠ 0) :
    ∃ (φ : ℝ) (R' T' : ℂ[X]), IsClassLPair (L - 1) R' T' ∧
      ∀ z : ℂ, z ≠ 0 →
        classLMatrix L R T (z ^ 2) =
          (z • equatorialLetter φ z) * classLMatrix (L - 1) R' T' (z ^ 2) := by
  let φ : ℝ := Complex.arg (-(R.coeff 0) / T.coeff 0)
  have hPG0 : equatorialProj φ * classLMatrix L R T 0 = 0 :=
    equatorialProj_mul_classLMatrix_zero hRT hL hT0
  let M' : Matrix (Fin 2) (Fin 2) ℂ[X] := fun i j ↦ (peelProdEntry φ L R T i j).divX
  let Meval (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ (M' i j).eval w
  have hM'_deg : ∀ i j : Fin 2, (M' i j).natDegree ≤ L - 1 := by
    intro i j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_divX]
    exact peelProdEntry_coeff_ge hRT hPG0 i j (by omega)
  have hwMeval : ∀ w : ℂ,
      w • Meval w = equatorialPolyInvFactor φ w * classLMatrix L R T w := by
    intro w; ext i j
    have hX := congrArg (eval w) (X_mul_divX_add (peelProdEntry φ L R T i j))
    have hc0 : (peelProdEntry φ L R T i j).coeff 0 = 0 := by
      rw [peelProdEntry_coeff_zero, hPG0, Matrix.zero_apply]
    simp only [eval_mul, eval_X, hc0, map_zero, add_zero] at hX
    rw [Matrix.smul_apply, smul_eq_mul]
    exact hX.trans (peelProdEntry_eval φ L R T i j w)
  have hMeval_unitary : ∀ w : ℂ, ‖w‖ = 1 → (Meval w)ᴴ * Meval w = 1 := by
    intro w hw
    have hleft : (w • Meval w)ᴴ * (w • Meval w) = (Meval w)ᴴ * Meval w := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        star_mul_self_of_norm_eq_one hw, one_smul]
    have hright : (equatorialPolyInvFactor φ w * classLMatrix L R T w)ᴴ *
        (equatorialPolyInvFactor φ w * classLMatrix L R T w) = 1 := by
      rw [conjTranspose_mul]
      calc
        (classLMatrix L R T w)ᴴ * (equatorialPolyInvFactor φ w)ᴴ *
            (equatorialPolyInvFactor φ w * classLMatrix L R T w)
            = (classLMatrix L R T w)ᴴ *
                ((equatorialPolyInvFactor φ w)ᴴ * equatorialPolyInvFactor φ w) *
                classLMatrix L R T w := by simp only [mul_assoc]
        _ = 1 := by
              rw [equatorialPolyInvFactor_unitary φ hw, Matrix.mul_one,
                classLMatrix_unitary hRT hw]
    rw [← hleft, hwMeval w, hright]
  have hMeval_det : ∀ w : ℂ, w ≠ 0 → (Meval w).det = w ^ (L - 1) := by
    intro w hw
    have hdet1 : (w • Meval w).det = w ^ 2 * (Meval w).det := by simp [Fintype.card_fin]
    have hdet2 : (equatorialPolyInvFactor φ w * classLMatrix L R T w).det = w ^ (L + 1) := by
      rw [Matrix.det_mul, equatorialPolyInvFactor_det, classLMatrix_det hRT]; ring
    have hpow : w ^ (L + 1) = w ^ 2 * w ^ (L - 1) := by
      rw [← pow_add, show 2 + (L - 1) = L + 1 by omega]
    exact mul_left_cancel₀ (pow_ne_zero 2 hw) (by rw [← hdet1, hwMeval w, hdet2, hpow])
  have hMeval_conj : ∀ w : ℂ, w ≠ 0 →
      TauCeti.pauli zHat * Meval w * TauCeti.pauli zHat = w ^ (L - 1) • Meval w⁻¹ := by
    intro w hw
    have hw_mul : w • (TauCeti.pauli zHat * Meval w * TauCeti.pauli zHat) =
        w • (w ^ (L - 1) • Meval w⁻¹) := by
      calc
        w • (TauCeti.pauli zHat * Meval w * TauCeti.pauli zHat)
            = TauCeti.pauli zHat * (w • Meval w) * TauCeti.pauli zHat := by
                simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (TauCeti.pauli zHat * equatorialPolyInvFactor φ w * TauCeti.pauli zHat) *
              (TauCeti.pauli zHat * classLMatrix L R T w * TauCeti.pauli zHat) := by
                rw [hwMeval w, pauli_zHat_conj_mul]
        _ = (w • equatorialPolyInvFactor φ w⁻¹) * (w ^ L • classLMatrix L R T w⁻¹) := by
              rw [pauli_zHat_mul_equatorialPolyInvFactor_mul φ hw,
                pauli_zHat_mul_classLMatrix_mul hRT hw]
        _ = (w * w ^ L) • (equatorialPolyInvFactor φ w⁻¹ * classLMatrix L R T w⁻¹) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = w ^ L • Meval w⁻¹ := by
              rw [← hwMeval w⁻¹, smul_smul, mul_assoc, mul_comm (w ^ L) w⁻¹, ← mul_assoc,
                mul_inv_cancel₀ hw, one_mul]
        _ = w • (w ^ (L - 1) • Meval w⁻¹) := by
              rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hL]
    exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hw hw_mul
  let R' : ℂ[X] := M' 0 0
  let T' : ℂ[X] := M' 1 0
  have hR'_pal : R'.IsSignReciprocal (L - 1) 1 := by
    refine isSignReciprocal_of_cofinite_eval_inv (hM'_deg 0 0) ∅ fun w _ hw ↦ ?_
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (hMeval_conj w hw)
    rw [pauli_zHat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h00
    simpa [Meval, R', eq_comm] using h00
  have hT'_anti : T'.IsSignReciprocal (L - 1) (-1) := by
    refine isSignReciprocal_of_cofinite_eval_inv (hM'_deg 1 0) ∅ fun w _ hw ↦ ?_
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hMeval_conj w hw)
    rw [pauli_zHat_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h10
    simpa [Meval, T', eq_comm] using h10
  have h_unit : ∀ w : ℂ, ‖w‖ = 1 → ‖R'.eval w‖ ^ 2 + ‖T'.eval w‖ ^ 2 = 1 := by
    intro w hw
    have hu00 := Matrix.ext_iff.mpr (hMeval_unitary w hw) 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply,
      Matrix.one_apply_eq] at hu00
    dsimp only [Meval] at hu00
    have hnr : star (R'.eval w) * R'.eval w = (‖R'.eval w‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hnt : star (T'.eval w) * T'.eval w = (‖T'.eval w‖ : ℂ) ^ 2 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hsum : ((‖R'.eval w‖ ^ 2 + ‖T'.eval w‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← hnr, ← hnt]
      exact hu00
    exact_mod_cast hsum
  have hRT' : IsClassLPair (L - 1) R' T' := ⟨hR'_pal, hT'_anti, h_unit⟩
  have hM'_11 : M' 1 1 = R'.conjReverse (L - 1) := by
    refine eq_of_eq_on_unit_circle fun w hw ↦ ?_
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hconj := (eq_conj_of_unitary_fin2 (hMeval_unitary w hw) (w ^ (L - 1))
      (hMeval_det w hw0)).1
    rw [eval_conjReverse_of_norm_eq_one
      (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hM'_deg 0 0) hk)) hw]
    exact hconj
  have hM'_01 : M' 0 1 = -(T'.conjReverse (L - 1)) := by
    refine eq_of_eq_on_unit_circle fun w hw ↦ ?_
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hconj := (eq_conj_of_unitary_fin2 (hMeval_unitary w hw) (w ^ (L - 1))
      (hMeval_det w hw0)).2
    rw [eval_neg, eval_conjReverse_of_norm_eq_one
      (fun k hk ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hM'_deg 1 0) hk)) hw]
    exact hconj
  have hMeval_eq : ∀ w : ℂ, Meval w = classLMatrix (L - 1) R' T' w := by
    intro w
    refine mat2_ext rfl ?_ rfl ?_
    · change (M' 0 1).eval w = -(T'.conjReverse (L - 1)).eval w
      rw [hM'_01, eval_neg]
    · change (M' 1 1).eval w = (R'.conjReverse (L - 1)).eval w
      rw [hM'_11]
  refine ⟨φ, R', T', hRT', fun z hz ↦ ?_⟩
  have hw0 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hmul : (z ^ 2) • classLMatrix L R T (z ^ 2) =
      (z ^ 2) • (equatorialPolyFactor φ (z ^ 2) * classLMatrix (L - 1) R' T' (z ^ 2)) := by
    calc
      (z ^ 2) • classLMatrix L R T (z ^ 2)
          = (z ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * classLMatrix L R T (z ^ 2) := by
              rw [Matrix.smul_mul, one_mul]
      _ = (equatorialPolyFactor φ (z ^ 2) * equatorialPolyInvFactor φ (z ^ 2)) *
            classLMatrix L R T (z ^ 2) := by
              rw [equatorialPolyFactor_mul_inv]
      _ = equatorialPolyFactor φ (z ^ 2) *
            (equatorialPolyInvFactor φ (z ^ 2) * classLMatrix L R T (z ^ 2)) := by
              rw [mul_assoc]
      _ = equatorialPolyFactor φ (z ^ 2) * ((z ^ 2) • Meval (z ^ 2)) := by
              rw [hwMeval (z ^ 2)]
      _ = (z ^ 2) • (equatorialPolyFactor φ (z ^ 2) * classLMatrix (L - 1) R' T' (z ^ 2)) := by
              rw [Matrix.mul_smul, hMeval_eq (z ^ 2)]
  have hfac := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hw0 hmul
  rw [hfac, equatorialPolyFactor_sq φ hz]

private lemma degenerate_peel_step {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair (L + 2) R T) (hT0 : T.coeff 0 = 0) :
    ∃ R' T' : ℂ[X], IsClassLPair L R' T' ∧
      ∀ w : ℂ, classLMatrix (L + 2) R T w = w • classLMatrix L R' T' w := by
  have hnorm : ‖R.coeff 0‖ = ‖T.coeff 0‖ :=
    norm_coeff_zero_eq_of_isClassLPair hRT (by omega)
  have hR0 : R.coeff 0 = 0 := norm_eq_zero.mp (by rw [hnorm, hT0, norm_zero])
  have hRL : R.coeff (L + 2) = 0 := by
    simpa [hR0] using hRT.palindromic_R.coeff_sub (Nat.zero_le _)
  have hTL : T.coeff (L + 2) = 0 := by
    simpa [hT0] using hRT.antipalindromic_T.coeff_sub (Nat.zero_le _)
  let R' := R.divX
  let T' := T.divX
  have hXR : X * R' = R := by
    have h := X_mul_divX_add R
    simpa [hR0, R'] using h
  have hXT : X * T' = T := by
    have h := X_mul_divX_add T
    simpa [hT0, T'] using h
  have hR'_pal : R'.IsSignReciprocal L 1 := by
    rw [isSignReciprocal_iff_coeff]
    refine ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩
    · rw [coeff_divX]
      by_cases hk1 : k + 1 = L + 2
      · rw [hk1, hRL]
      · exact coeff_gt_eq_zero_of_isSignReciprocal hRT.palindromic_R (by omega)
    · simp only [R', coeff_divX]
      have h := hRT.palindromic_R.coeff_sub (by omega : m + 1 ≤ L + 2)
      have hidx : L + 2 - (m + 1) = L - m + 1 := by omega
      rwa [hidx] at h
  have hT'_anti : T'.IsSignReciprocal L (-1) := by
    rw [isSignReciprocal_iff_coeff]
    refine ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩
    · rw [coeff_divX]
      by_cases hk1 : k + 1 = L + 2
      · rw [hk1, hTL]
      · exact coeff_gt_eq_zero_of_isSignReciprocal hRT.antipalindromic_T (by omega)
    · simp only [T', coeff_divX]
      have h := hRT.antipalindromic_T.coeff_sub (by omega : m + 1 ≤ L + 2)
      have hidx : L + 2 - (m + 1) = L - m + 1 := by omega
      rwa [hidx] at h
  have h_unit : ∀ w : ℂ, ‖w‖ = 1 → ‖R'.eval w‖ ^ 2 + ‖T'.eval w‖ ^ 2 = 1 := by
    intro w hw
    have hu := hRT.unit_circle w hw
    have hRw : R.eval w = w * R'.eval w := by rw [← hXR, eval_mul, eval_X]
    have hTw : T.eval w = w * T'.eval w := by rw [← hXT, eval_mul, eval_X]
    rw [hRw, hTw, norm_mul, norm_mul, hw, one_mul, one_mul] at hu
    exact hu
  have hconjR : R.conjReverse (L + 2) = X * R'.conjReverse L := by
    ext k
    rcases k with _ | j
    · simp [coeff_conjReverse, hRL]
    · rw [coeff_X_mul, coeff_conjReverse, coeff_conjReverse]
      split_ifs with h1 h2 h2
      · have hidx : L + 2 - (j + 1) = L - j + 1 := by omega
        rw [hidx]; simp only [R', coeff_divX]
      · have hj : j = L + 1 := by omega
        subst hj
        simpa [Nat.sub_self] using congrArg (starRingEnd ℂ) hR0
      · omega
      · rfl
  have hconjT : T.conjReverse (L + 2) = X * T'.conjReverse L := by
    ext k
    rcases k with _ | j
    · simp [coeff_conjReverse, hTL]
    · rw [coeff_X_mul, coeff_conjReverse, coeff_conjReverse]
      split_ifs with h1 h2 h2
      · have hidx : L + 2 - (j + 1) = L - j + 1 := by omega
        rw [hidx]; simp only [T', coeff_divX]
      · have hj : j = L + 1 := by omega
        subst hj
        simpa [Nat.sub_self] using congrArg (starRingEnd ℂ) hT0
      · omega
      · rfl
  refine ⟨R', T', ⟨hR'_pal, hT'_anti, h_unit⟩, fun w ↦ ?_⟩
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [classLMatrix_def, Matrix.smul_apply, smul_eq_mul, mat2_00, mat2_01, mat2_10,
      mat2_11]
  · rw [← hXR, eval_mul, eval_X]
  · rw [hconjT, eval_mul, eval_X]; ring
  · rw [← hXT, eval_mul, eval_X]
  · rw [hconjR, eval_mul, eval_X]

private lemma equatorialLetter_zero_mul_pi {z : ℂ} (hz : z ≠ 0) :
    equatorialLetter 0 z * equatorialLetter Real.pi z = 1 := by
  have hp1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hp2 : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, hp1, inv_neg, inv_one]
  have hpi : equatorialLetter Real.pi z = equatorialLetterInv 0 z := by
    rw [equatorialLetter_def, equatorialLetterInv_def]
    have hP : equatorialProj Real.pi = equatorialProjComp 0 := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [equatorialProj_def, equatorialProjComp_def, neg_mul, hp1, hp2]
    have hQ : equatorialProjComp Real.pi = equatorialProj 0 := by
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        simp [equatorialProj_def, equatorialProjComp_def, neg_mul, hp1, hp2]
    rw [hP, hQ, add_comm]
  rw [hpi]
  exact equatorialLetter_mul_inv 0 hz

private lemma impossible_deg_one_coeff_zero {R T : ℂ[X]}
    (hRT : IsClassLPair 1 R T) (hT0 : T.coeff 0 = 0) : False := by
  have hnorm : ‖R.coeff 0‖ = ‖T.coeff 0‖ := norm_coeff_zero_eq_of_isClassLPair hRT le_rfl
  have hR0 : R.coeff 0 = 0 := norm_eq_zero.mp (by rw [hnorm, hT0, norm_zero])
  have hR_zero : R = 0 := by
    ext n; rcases n with _ | _ | n
    · exact hR0
    · simpa [hR0] using hRT.palindromic_R.coeff_sub (Nat.zero_le 1)
    · exact coeff_gt_eq_zero_of_isSignReciprocal hRT.palindromic_R (by omega)
  have hT_zero : T = 0 := by
    ext n; rcases n with _ | _ | n
    · exact hT0
    · simpa [hT0] using hRT.antipalindromic_T.coeff_sub (Nat.zero_le 1)
    · exact coeff_gt_eq_zero_of_isSignReciprocal hRT.antipalindromic_T (by omega)
  have hu := hRT.unit_circle 1 (by simp)
  rw [hR_zero, hT_zero] at hu
  norm_num at hu

private lemma base_case_zero {R T : ℂ[X]} (hRT : IsClassLPair 0 R T) :
    ∃ θ₀ : ℝ,
      ∀ w : ℂ, classLMatrix 0 R T w =
        (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hT0 : T.coeff 0 = 0 := by
    have h := hRT.antipalindromic_T.coeff_sub (le_refl 0)
    simp only [Nat.sub_zero] at h
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * T.coeff 0 = 0)).resolve_left
      (by norm_num)
  have hT_eq : T = 0 := by
    rw [eq_C_of_natDegree_le_zero hRT.antipalindromic_T.natDegree_le, hT0, C_0]
  have hR_eq : R = C (R.coeff 0) :=
    eq_C_of_natDegree_le_zero hRT.palindromic_R.natDegree_le
  set r₀ := R.coeff 0
  have hr₀_norm : ‖r₀‖ = 1 := by
    have hu := hRT.unit_circle 1 (by simp)
    rw [hR_eq, hT_eq, eval_C, eval_zero, norm_zero, zero_pow two_ne_zero, add_zero] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith : ‖r₀‖ ^ 2 = 1 ^ 2)
  let θ₀ : ℝ := Complex.arg r₀
  have hexp_pos : Complex.exp ((θ₀ : ℂ) * Complex.I) = r₀ := by
    calc
      Complex.exp ((θ₀ : ℂ) * Complex.I) =
          ‖r₀‖ * Complex.exp ((Complex.arg r₀ : ℂ) * Complex.I) := by
            rw [hr₀_norm, Complex.ofReal_one, one_mul]
      _ = r₀ := Complex.norm_mul_exp_arg_mul_I r₀
  have hexp_neg : Complex.exp (-((θ₀ : ℂ) * Complex.I)) = star r₀ := by
    have hconj : star (Complex.exp ((θ₀ : ℂ) * Complex.I)) =
        Complex.exp (-((θ₀ : ℂ) * Complex.I)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; simp
    rw [← hconj, hexp_pos]
  have hconjT : T.conjReverse 0 = 0 := by
    ext k; rcases k with _ | k <;> simp [hT_eq]
  have hconjR : R.conjReverse 0 = C (star r₀) := by
    ext k; rcases k with _ | k <;> simp [coeff_conjReverse, r₀, RCLike.star_def]
  refine ⟨θ₀, fun w ↦ ?_⟩
  rw [classLMatrix_def, TauCeti.SU2.coe_torusExp, hconjT, hconjR, hR_eq, hT_eq]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp [hexp_pos, hexp_neg]

/-- Full matrix form of **Haah's Equatorial Factorization**: every class-$L$ $\mathrm{SU}(2)$
polynomial pair $(R, T)$ satisfies $\mathcal{G}_L(R, T)(z^2) = z^L \big(\prod_{j=1}^L
(z P_{\varphi_j} + z^{-1} Q_{\varphi_j})\big) D(\theta_0)$ for all $z \ne 0$. -/
theorem exists_classLMatrix_eq_equatorialProd {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) :
    ∃ (φ : List ℝ) (θ₀ : ℝ), φ.length = L ∧
      ∀ z : ℂ, z ≠ 0 →
        classLMatrix L R T (z ^ 2) =
          z ^ L •
            (equatorialProd z φ *
              (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) := by
  induction L using Nat.strong_induction_on generalizing R T with
  | _ L ih =>
    rcases L with _ | _ | L'
    · obtain ⟨θ₀, h0⟩ := base_case_zero hRT
      refine ⟨[], θ₀, rfl, fun z _ ↦ ?_⟩
      simp [h0 (z ^ 2), equatorialProd_nil]
    · by_cases hT0 : T.coeff 0 = 0
      · exact False.elim (impossible_deg_one_coeff_zero hRT hT0)
      · obtain ⟨φ₀, R', T', hRT', hstep⟩ := peel_step hRT le_rfl hT0
        obtain ⟨φ', θ₀, hlen, hrec⟩ := ih 0 (by omega) hRT'
        refine ⟨φ₀ :: φ', θ₀, by simp [hlen], fun z hz ↦ ?_⟩
        rw [hstep z hz, hrec z hz, equatorialProd_cons, pow_one, mul_assoc, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, pow_zero, one_mul]
    · by_cases hT0 : T.coeff 0 = 0
      · obtain ⟨R', T', hRT', hstep⟩ := degenerate_peel_step hRT hT0
        obtain ⟨φ', θ₀, hlen, hrec⟩ := ih L' (by omega) hRT'
        refine ⟨0 :: Real.pi :: φ', θ₀, by simp [hlen], fun z hz ↦ ?_⟩
        rw [hstep (z ^ 2), hrec z hz, smul_smul, equatorialProd_cons, equatorialProd_cons,
          ← mul_assoc (equatorialLetter 0 z), equatorialLetter_zero_mul_pi hz, one_mul,
          ← pow_add, add_comm 2 L']
      · obtain ⟨φ₀, R', T', hRT', hstep⟩ := peel_step hRT (by omega) hT0
        have hsub : L' + 1 + 1 - 1 = L' + 1 := rfl
        rw [hsub] at hRT' hstep
        obtain ⟨φ', θ₀, hlen, hrec⟩ := ih (L' + 1) (by omega) hRT'
        refine ⟨φ₀ :: φ', θ₀, by simp [hlen], fun z hz ↦ ?_⟩
        rw [hstep z hz, hrec z hz, equatorialProd_cons, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, mul_assoc, ← pow_succ]

/-- **Haah's Equatorial Factorization**: any class-$L$ $\mathrm{SU}(2)$ polynomial pair $(R, T)$
decomposes into $L$ equatorial Laurent primitives
`equatorialProd z φ * (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)`, recovering
$z^{-L} T(z^2)$ in the $(1, 0)$ entry at $z = e^{ik/2}$. -/
theorem exists_equatorialProd_of_isClassLPair {L : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair L R T) :
    ∃ (φ : List ℝ) (θ₀ : ℝ), φ.length = L ∧
      ∀ k : ℝ,
        (equatorialProd (Complex.exp (Complex.I * (k / 2))) φ *
            (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 =
          (Complex.exp (Complex.I * (k / 2))) ^ (-(L : ℤ)) *
            T.eval (Complex.exp (Complex.I * k)) := by
  obtain ⟨φ, θ₀, hlen, hmat⟩ := exists_classLMatrix_eq_equatorialProd hRT
  refine ⟨φ, θ₀, hlen, fun k ↦ ?_⟩
  set z : ℂ := Complex.exp (Complex.I * (k / 2))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hz2 : z ^ 2 = Complex.exp (Complex.I * k) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (hmat z hz)
  simp only [classLMatrix_10, hz2, Matrix.smul_apply, smul_eq_mul] at h10
  have hzL : z ^ (-(L : ℤ)) * z ^ L = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero L hz)]
  calc
    (equatorialProd z φ * (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0
        = (z ^ (-(L : ℤ)) * z ^ L) *
            (equatorialProd z φ * (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 := by
            rw [hzL, one_mul]
    _ = z ^ (-(L : ℤ)) *
          (z ^ L * (equatorialProd z φ *
            (TauCeti.SU2.torusExp θ₀ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0) := by ring
    _ = z ^ (-(L : ℤ)) * T.eval (Complex.exp (Complex.I * k)) := by rw [← h10]

/-- **Angle Existence for Class-$(2p + 1)$ Pairs**: for any class-$(2p + 1)$ $\mathrm{SU}(2)$
polynomial pair $(R, T)$, there exist depth-$p$ QAOA angles $(\gamma, \beta)$ realizing
$\varepsilon_k(\gamma, \beta) = 2 \|T(e^{ik})\|^2$ for all $k \in \mathbb{R}$. -/
theorem exists_angles_of_isClassLPair {p : ℕ} {R T : ℂ[X]}
    (hRT : IsClassLPair (2 * p + 1) R T) :
    ∃ γ β : Fin p → ℝ, ∀ k : ℝ,
      modeResidual k γ β = 2 * ‖T.eval (Complex.exp (Complex.I * k))‖ ^ 2 := by
  obtain ⟨φ, θ₀, hlen, hprod⟩ := exists_equatorialProd_of_isClassLPair hRT
  obtain ⟨γ, β, hres⟩ := exists_angles_of_equatorial_product φ hlen θ₀
  refine ⟨γ, β, fun k ↦ ?_⟩
  rw [hres k, hprod k, norm_mul]
  have harg : Complex.I * ((k : ℂ) / 2) = ((k / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hzn : ‖Complex.exp (Complex.I * ((k : ℂ) / 2))‖ = 1 := by
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (k / 2)
  have hzpow : ‖Complex.exp (Complex.I * ((k : ℂ) / 2)) ^ (-((2 * p + 1 : ℕ) : ℤ))‖ = 1 := by
    rw [norm_zpow, hzn, _root_.one_zpow]
  rw [hzpow, one_mul]

end PeelStepsAndMainTheorems

end Papers.arxiv_2606_29687
