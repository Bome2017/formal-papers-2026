module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Claudet, "The 27-qubit
   Counterexample to the LU-LC Conjecture is Minimal", arXiv:2603.25219,
   https://arxiv.org/abs/2603.25219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25219.QuantumOps

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Qubit Pauli Matrices and Local Clifford Conjugation

This module develops the single-qubit Pauli matrix calculus, characterizes the single-qubit
Clifford group `clifford1` as the unitary normalizer of the single-qubit Pauli group, and sets up
multi-qubit local Clifford conjugation on `PauliOp V` and `StabilizerCode V`.

## Main definitions

* `pauli1`: Hermitian single-qubit Pauli matrices `I, X, Z, Y` indexed by `ZMod 2 × ZMod 2`.
* `NormalizesPauli1`: predicate asserting that a single-qubit unitary normalizes the single-qubit
  Pauli group via an `SL_2(ZMod 2)` symplectic action.
* `localCliffordConj`: the induced automorphism `PauliOp V ≃* PauliOp V` of a local Clifford
  unitary.
* `conjStabilizerCode`: image of a `StabilizerCode V` under a local Clifford unitary.

## Main results

* `pauliOp_toMatrix_eq_tensorMatrix`: factorization of `PauliOp.toMatrix` as a tensor product of
  `pauli1` matrices.
* `mem_clifford1_iff_normalizes_pauli`: characterization of `clifford1`.
* `exists_pauliOp_conj_of_localClifford`: local Clifford conjugation induces a local symplectic
  automorphism of `PauliOp V`.
* `tensorLin_mem_conjStabilizerCode_iff`, `numLogicalQubits_conjStabilizerCode`: invariance of
  code subspaces and logical dimension under local Cliffords.
* `exists_phase_eq_of_mem_maximal_codeSubspace`, `isStabilizerState_of_lcEquiv`.
-/

public section

noncomputable section

open Complex Matrix Finset
open InformationTheory.Coding
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2603_25219

/-! ### 1. Single-qubit Pauli matrices and characterization of `clifford1` -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod2_add_self : (1 : ZMod 2) + 1 = 0 := by decide

private lemma val_one_zmod2 : (1 : ZMod 2).val = 1 := by decide

private lemma val_one_zmod4 : (1 : ZMod 4).val = 1 := by decide

private lemma val_two_zmod4 : (2 : ZMod 4).val = 2 := by decide

private lemma sum_zmod_two {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair zmod2_zero_ne_one]

private lemma inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The Hermitian single-qubit Pauli matrix indexed by `(x, z) ∈ ZMod 2 × ZMod 2`:
`(0, 0) ↦ I`, `(1, 0) ↦ X`, `(0, 1) ↦ Z`, `(1, 1) ↦ Y = i X Z`. -/
def pauli1 (x z : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j + x then (Complex.I ^ (x.val * z.val)) * (-1 : ℂ) ^ (z.val * j.val) else 0

/-- Entrywise formula for `pauli1`. -/
theorem pauli1_apply (x z i j : ZMod 2) :
    pauli1 x z i j =
      if i = j + x then (Complex.I ^ (x.val * z.val)) * (-1 : ℂ) ^ (z.val * j.val) else 0 := by
  rfl

/-- `pauli1 0 0 = 1`. -/
@[simp] theorem pauli1_zero_zero : pauli1 0 0 = 1 := by
  ext i j
  rw [pauli1_apply, Matrix.one_apply]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> simp

/-- `pauli1 x z` is Hermitian. -/
@[simp] theorem pauli1_conjTranspose (x z : ZMod 2) : (pauli1 x z)ᴴ = pauli1 x z := by
  ext i j
  rw [Matrix.conjTranspose_apply, pauli1_apply, pauli1_apply]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]

/-- `pauli1 x z` squares to the identity matrix. -/
@[simp] theorem pauli1_mul_self (x z : ZMod 2) : pauli1 x z * pauli1 x z = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.one_apply]
  simp only [pauli1_apply]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]

/-- Product of `pauli1 1 0` (`X`) and `pauli1 0 1` (`Z`) equals `(-I) • pauli1 1 1` (`-i Y`). -/
theorem pauli1_X_mul_Z :
    pauli1 1 0 * pauli1 0 1 = (-Complex.I) • pauli1 1 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli1_apply]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]

/-- Product of two `pauli1` matrices up to a fourth root of unity. -/
theorem pauli1_mul (x₁ z₁ x₂ z₂ : ZMod 2) :
    pauli1 x₁ z₁ * pauli1 x₂ z₂ =
      (Complex.I ^ (x₁.val * z₁.val + x₂.val * z₂.val + 2 * (z₁.val * x₂.val) +
        3 * ((x₁ + x₂).val * (z₁ + z₂).val))) • pauli1 (x₁ + x₂) (z₁ + z₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli1_apply]
  rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases z₁ with rfl | rfl <;>
    rcases zmod2_cases x₂ with rfl | rfl <;> rcases zmod2_cases z₂ with rfl | rfl <;>
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [zmod2_add_self, val_one_zmod2, zmod2_zero_ne_one.symm]

/-- Exact relation between `PauliOp.toMatrix` and `tensorMatrix` of `pauli1`. -/
theorem pauliOp_toMatrix_eq_tensorMatrix {V : Type*} [Fintype V] (P : PauliOp V) :
    P.toMatrix =
      (Complex.I ^ (P.phase - ∑ q : V, ((P.xVec q * P.zVec q).val : ZMod 4)).val) •
        tensorMatrix (fun q ↦ pauli1 (P.xVec q) (P.zVec q)) := by
  classical
  have hpow_zmod4 : ∀ a b : ZMod 4,
      (Complex.I : ℂ) ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
    intro a b
    rw [ZMod.val_add, ← pow_add]
    have h4 : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
    have hdiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a.val + b.val) % 4 :=
      (Nat.div_add_mod _ 4).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
  have hpow_sum : ∀ (s : Finset V) (f : V → ZMod 4),
      (Complex.I : ℂ) ^ (∑ q ∈ s, f q).val = ∏ q ∈ s, Complex.I ^ (f q).val := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, hpow_zmod4, ih]
  ext u v
  rw [PauliOp.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, tensorMatrix_apply]
  by_cases huv : u = v + P.xVec
  · rw [ite_eq_left huv]
    have hprod :
        (∏ q : V, pauli1 (P.xVec q) (P.zVec q) (u q) (v q)) =
        (∏ q : V, Complex.I ^ ((P.xVec q).val * (P.zVec q).val)) *
          ∏ q : V, (-1 : ℂ) ^ ((P.zVec q).val * (v q).val) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have huq : u q = v q + P.xVec q := by simpa using congrFun huv q
      rw [pauli1_apply, ite_eq_left huq]
    rw [hprod, ← mul_assoc]
    have hI_eq :
        Complex.I ^ (P.phase - ∑ q : V, ((P.xVec q * P.zVec q).val : ZMod 4)).val *
          (∏ q : V, Complex.I ^ ((P.xVec q).val * (P.zVec q).val)) =
        Complex.I ^ P.phase.val := by
      have hterm : ∀ q : V, Complex.I ^ ((P.xVec q).val * (P.zVec q).val) =
          Complex.I ^ (((P.xVec q * P.zVec q).val : ZMod 4)).val := fun q ↦ by
        rcases zmod2_cases (P.xVec q) with h1 | h1 <;>
          rcases zmod2_cases (P.zVec q) with h2 | h2 <;>
          simp [h1, h2, val_one_zmod2, val_one_zmod4]
      simp_rw [hterm]
      rw [← hpow_sum, ← hpow_zmod4, sub_add_cancel]
    rw [hI_eq]
    congr 1
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rcases zmod2_cases (P.zVec q) with h1 | h1 <;> rcases zmod2_cases (v q) with h2 | h2 <;>
      simp [h1, h2, val_one_zmod2]
  · rw [ite_eq_right huv]
    have hex : ∃ q : V, u q ≠ v q + P.xVec q := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    obtain ⟨q, hq⟩ := hex
    have h0 : (∏ p : V, pauli1 (P.xVec p) (P.zVec p) (u p) (v p)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q) (by rw [pauli1_apply, ite_eq_right hq])
    rw [h0, mul_zero]

/-- Explicit conjugation of `X` and `Z` by `hadamard`. -/
theorem hadamard_conj_pauli1 :
    (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 *
        (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 0 1 ∧
    (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
        (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 1 0 := by
  constructor <;>
  · ext i j
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
      sum_zmod_two]
    simp only [coe_hadamard, Matrix.conjTranspose_apply, hadamardMat_apply, pauli1_apply,
      Complex.star_def]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
      simp only [zero_add, add_zero, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
        pow_zero, pow_one, zmod2_zero_ne_one, zmod2_zero_ne_one.symm, and_self, and_true,
        and_false, ↓reduceIte, map_neg, map_inv₀, Complex.conj_ofReal, mul_neg, neg_mul,
        neg_neg, add_neg_cancel, neg_add_cancel, zmod2_add_self] <;>
      (ring_nf; simp only [inv_sqrt_two_sq]; norm_num)

/-- Explicit conjugation of `Y` by `hadamard`: `H * Y * Hᴴ = -Y`. -/
theorem hadamard_conj_pauli1_Y :
    (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 1 *
      (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = (-1 : ℂ) • pauli1 1 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
    sum_zmod_two, Matrix.smul_apply, smul_eq_mul]
  simp only [coe_hadamard, Matrix.conjTranspose_apply, hadamardMat_apply, pauli1_apply,
    Complex.star_def]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp only [zero_add, add_zero, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, pow_one, zmod2_zero_ne_one, zmod2_zero_ne_one.symm, and_self, and_true,
      and_false, ↓reduceIte, map_neg, map_inv₀, Complex.conj_ofReal, mul_neg, neg_mul,
      neg_neg, add_neg_cancel, neg_add_cancel, zmod2_add_self] <;>
    (ring_nf; simp only [inv_sqrt_two_sq]; ring)

/-- Explicit conjugation of `X` and `Z` by `zRot (Real.pi / 2)`. -/
theorem sGate_conj_pauli1 :
    (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 *
        (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 1 1 ∧
    (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
        (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 0 1 := by
  have hI : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  constructor <;>
  · ext i j
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
      sum_zmod_two]
    simp only [coe_zRot, Matrix.conjTranspose_apply, zRotMat_apply, pauli1_apply, hI,
      Complex.star_def]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_zero_ne_one.symm, zmod2_add_self]

/-- Explicit conjugation of `Y` by `zRot (Real.pi / 2)`: `S * Y * Sᴴ = -X`. -/
theorem sGate_conj_pauli1_Y :
    (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 1 *
      (zRot (Real.pi / 2) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = (-1 : ℂ) • pauli1 1 0 := by
  have hI : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    have h : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  ext i j
  rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
    sum_zmod_two, Matrix.smul_apply, smul_eq_mul]
  simp only [coe_zRot, Matrix.conjTranspose_apply, zRotMat_apply, pauli1_apply, hI,
    Complex.star_def]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_zero_ne_one.symm, zmod2_add_self]

/-- `zRot Real.pi` has matrix `pauli1 0 1` (`Z`). -/
theorem zRot_pi_eq_pauli1 :
    (zRot Real.pi : Matrix (ZMod 2) (ZMod 2) ℂ) = pauli1 0 1 := by
  ext i j
  rw [coe_zRot, zRotMat_apply, pauli1_apply]
  have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
    simp [hpi, val_one_zmod2]

/-- `xRot Real.pi` has matrix `pauli1 1 0` (`X`). -/
theorem xRot_pi_eq_pauli1 :
    (xRot Real.pi : Matrix (ZMod 2) (ZMod 2) ℂ) = pauli1 1 0 := by
  rw [xRot_eq, Submonoid.coe_mul, Submonoid.coe_mul, zRot_pi_eq_pauli1]
  have hH_herm : (hadamard : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = hadamard := by
    ext i j
    rw [Matrix.conjTranspose_apply, coe_hadamard, hadamardMat_apply, hadamardMat_apply]
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> simp
  have h := hadamard_conj_pauli1.2
  rwa [hH_herm] at h

/-- `zRot Real.pi ∈ clifford1`. -/
theorem zRot_pi_mem_clifford1 : zRot Real.pi ∈ clifford1 := by
  have h2 := zRot_int_mul_pi_div_two_mem_clifford1 2
  have heq : ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
  rwa [heq] at h2

/-- `xRot Real.pi ∈ clifford1`. -/
theorem xRot_pi_mem_clifford1 : xRot Real.pi ∈ clifford1 := by
  rw [xRot_eq]
  exact clifford1.mul_mem (clifford1.mul_mem hadamard_mem_clifford1 zRot_pi_mem_clifford1)
    hadamard_mem_clifford1

/-- Explicit conjugation of `pauli1 x z` by `phaseGate θ`. -/
theorem phaseGate_conj_pauli1 (θ : ℝ) (x z : ZMod 2) :
    (phaseGate θ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
        (phaseGate θ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = pauli1 x z := by
  rw [coe_phaseGate, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hnorm : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have h0 : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [hnorm, one_smul]

/-- Predicate asserting that a single-qubit unitary normalizes the single-qubit Pauli group
via an invertible symplectic matrix `[[a, b], [c, d]] ∈ SL_2(ZMod 2)`. -/
def NormalizesPauli1 (U : Matrix.unitaryGroup (ZMod 2) ℂ) : Prop :=
  ∃ (a b c d sx sz : ZMod 2), a * d + b * c = 1 ∧
    (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      ((-1 : ℂ) ^ sx.val) • pauli1 a c ∧
    (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      ((-1 : ℂ) ^ sz.val) • pauli1 b d

/-- Unfolding characterization of `NormalizesPauli1`. -/
theorem normalizesPauli1_iff (U : Matrix.unitaryGroup (ZMod 2) ℂ) :
    NormalizesPauli1 U ↔
      ∃ (a b c d sx sz : ZMod 2), a * d + b * c = 1 ∧
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
          ((-1 : ℂ) ^ sx.val) • pauli1 a c ∧
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
          ((-1 : ℂ) ^ sz.val) • pauli1 b d := by
  rfl

/-- Pure `ZMod 2` phase-sign computation for conjugating `Y = i X Z`. -/
private lemma pauli1_conj_Y_sign (a b c d sx sz : ZMod 2) (hdet : a * d + b * c = 1) :
    ∃ s : ZMod 2,
      Complex.I * (-1 : ℂ) ^ sx.val * (-1 : ℂ) ^ sz.val *
        Complex.I ^ (a.val * c.val + b.val * d.val + 2 * (c.val * b.val) +
          3 * ((a + b).val * (c + d).val)) = (-1 : ℂ) ^ s.val := by
  suffices h :
      Complex.I * (-1 : ℂ) ^ sx.val * (-1 : ℂ) ^ sz.val *
        Complex.I ^ (a.val * c.val + b.val * d.val + 2 * (c.val * b.val) +
          3 * ((a + b).val * (c + d).val)) = 1 ∨
      Complex.I * (-1 : ℂ) ^ sx.val * (-1 : ℂ) ^ sz.val *
        Complex.I ^ (a.val * c.val + b.val * d.val + 2 * (c.val * b.val) +
          3 * ((a + b).val * (c + d).val)) = -1 by
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa [val_one_zmod2] using h⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
  all_goals try (exfalso; revert hdet; decide)
  all_goals
    rcases zmod2_cases sx with rfl | rfl <;> rcases zmod2_cases sz with rfl | rfl <;>
    simp [val_one_zmod2, zmod2_add_self, pow_succ]

/-- From the action on `X` and `Z`, compute the action on any `pauli1 x z`. -/
theorem conj_pauli1_of_normalizes {U : Matrix.unitaryGroup (ZMod 2) ℂ}
    {a b c d sx sz : ZMod 2} (hdet : a * d + b * c = 1)
    (hX : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      ((-1 : ℂ) ^ sx.val) • pauli1 a c)
    (hZ : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      ((-1 : ℂ) ^ sz.val) • pauli1 b d)
    (x z : ZMod 2) :
    ∃ s : ZMod 2,
      (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ s.val) • pauli1 (a * x + b * z) (c * x + d * z) := by
  have hUU : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hUU' : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · refine ⟨0, ?_⟩; simp [hUU']
  · refine ⟨sz, ?_⟩; simpa using hZ
  · refine ⟨sx, ?_⟩; simpa using hX
  · have hY : pauli1 1 1 = Complex.I • (pauli1 1 0 * pauli1 0 1) := by
      rw [pauli1_X_mul_Z, smul_smul]; norm_num
    have hconjY :
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 1 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
          (Complex.I * (-1 : ℂ) ^ sx.val * (-1 : ℂ) ^ sz.val) • (pauli1 a c * pauli1 b d) := by
      rw [hY, Matrix.mul_smul, Matrix.smul_mul]
      have hmid : (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (pauli1 1 0 * pauli1 0 1) *
          (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
          ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
              (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]
        conv_rhs =>
          rw [← Matrix.mul_assoc (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ, hUU, Matrix.one_mul]
      rw [hmid, hX, hZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    rw [hconjY, pauli1_mul, smul_smul]
    obtain ⟨s, hs⟩ := pauli1_conj_Y_sign a b c d sx sz hdet
    refine ⟨s, ?_⟩
    simpa [mul_one] using congrArg (· • pauli1 (a + b) (c + d)) hs

private lemma normalizesPauli1_mul {U₁ U₂ : Matrix.unitaryGroup (ZMod 2) ℂ}
    (h₁ : NormalizesPauli1 U₁) (h₂ : NormalizesPauli1 U₂) :
    NormalizesPauli1 (U₁ * U₂) := by
  obtain ⟨a₁, b₁, c₁, d₁, sx₁, sz₁, hdet₁, hX₁, hZ₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, sx₂, sz₂, hdet₂, hX₂, hZ₂⟩ := h₂
  obtain ⟨s₁, hs₁⟩ := conj_pauli1_of_normalizes hdet₁ hX₁ hZ₁ a₂ c₂
  obtain ⟨s₂, hs₂⟩ := conj_pauli1_of_normalizes hdet₁ hX₁ hZ₁ b₂ d₂
  refine ⟨a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂, c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂,
    sx₂ + s₁, sz₂ + s₂, ?_, ?_, ?_⟩
  · have hmul : (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) +
        (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) =
        (a₁ * d₁ + b₁ * c₁) * (a₂ * d₂ + b₂ * c₂) := by
      have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
      calc _ = (a₁ * c₁ * a₂ * b₂ + a₁ * c₁ * a₂ * b₂) +
            (b₁ * d₁ * c₂ * d₂ + b₁ * d₁ * c₂ * d₂) +
            (a₁ * d₁ + b₁ * c₁) * (a₂ * d₂ + b₂ * c₂) := by ring
        _ = (a₁ * d₁ + b₁ * c₁) * (a₂ * d₂ + b₂ * c₂) := by rw [h2, h2, zero_add, zero_add]
    rw [hmul, hdet₁, hdet₂, mul_one]
  · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hassoc : (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ) * (U₂ : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 1 0 * ((U₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ) *
          ((U₂ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (U₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
          (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    rw [hassoc, hX₂, Matrix.mul_smul, Matrix.smul_mul, hs₁, smul_smul]
    congr 1
    rcases zmod2_cases sx₂ with rfl | rfl <;> rcases zmod2_cases s₁ with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_add_self]
  · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hassoc : (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ) * (U₂ : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 0 1 * ((U₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ) *
          ((U₂ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (U₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
          (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    rw [hassoc, hZ₂, Matrix.mul_smul, Matrix.smul_mul, hs₂, smul_smul]
    congr 1
    rcases zmod2_cases sz₂ with rfl | rfl <;> rcases zmod2_cases s₂ with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_add_self]

private lemma normalizesPauli1_inv {U : Matrix.unitaryGroup (ZMod 2) ℂ}
    (h : NormalizesPauli1 U) : NormalizesPauli1 U⁻¹ := by
  obtain ⟨a, b, c, d, sx, sz, hdet, hX, hZ⟩ := h
  have hinv_coe : ((U⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
      (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
  have hUU : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  obtain ⟨s₁, hs₁⟩ := conj_pauli1_of_normalizes hdet hX hZ d c
  obtain ⟨s₂, hs₂⟩ := conj_pauli1_of_normalizes hdet hX hZ b a
  have h2 : ∀ t : ZMod 2, t + t = 0 := by decide
  have hcc0 : c * d + d * c = 0 := by rw [mul_comm d c, h2]
  have hab0 : a * b + b * a = 0 := by rw [mul_comm b a, h2]
  have hcb1 : c * b + d * a = 1 := by rw [mul_comm c b, mul_comm d a, add_comm]; exact hdet
  rw [hdet, hcc0] at hs₁
  rw [hab0, hcb1] at hs₂
  refine ⟨d, b, c, a, s₁, s₂, ?_, ?_, ?_⟩
  · rw [mul_comm d a]; exact hdet
  · rw [hinv_coe, Matrix.conjTranspose_conjTranspose]
    have hmul : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
        ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 d c * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) = pauli1 d c := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ, hUU, Matrix.one_mul,
        Matrix.mul_one]
    rw [hs₁, Matrix.mul_smul, Matrix.smul_mul] at hmul
    have hsq : ((-1 : ℂ) ^ s₁.val) * ((-1 : ℂ) ^ s₁.val) = 1 := by rw [← mul_pow]; norm_num
    have hsm := congrArg (((-1 : ℂ) ^ s₁.val) • ·) hmul
    rw [smul_smul, hsq, one_smul] at hsm
    exact hsm
  · rw [hinv_coe, Matrix.conjTranspose_conjTranspose]
    have hmul : (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
        ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 b a * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) = pauli1 b a := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ, hUU, Matrix.one_mul,
        Matrix.mul_one]
    rw [hs₂, Matrix.mul_smul, Matrix.smul_mul] at hmul
    have hsq : ((-1 : ℂ) ^ s₂.val) * ((-1 : ℂ) ^ s₂.val) = 1 := by rw [← mul_pow]; norm_num
    have hsm := congrArg (((-1 : ℂ) ^ s₂.val) • ·) hmul
    rw [smul_smul, hsq, one_smul] at hsm
    exact hsm

/-- Every element of `clifford1` normalizes the single-qubit Pauli group. -/
theorem normalizesPauli1_of_mem_clifford1 {U : Matrix.unitaryGroup (ZMod 2) ℂ}
    (hU : U ∈ clifford1) : NormalizesPauli1 U := by
  rw [clifford1_eq_closure] at hU
  refine Subgroup.closure_induction (p := fun U _ ↦ NormalizesPauli1 U) ?_ ?_ ?_ ?_ hU
  · rintro W (hW | ⟨θ, rfl⟩)
    · rcases hW with rfl | rfl
      · exact ⟨0, 1, 1, 0, 0, 0, by decide, by simpa using hadamard_conj_pauli1.1,
          by simpa using hadamard_conj_pauli1.2⟩
      · exact ⟨1, 0, 1, 1, 0, 0, by decide, by simpa using sGate_conj_pauli1.1,
          by simpa using sGate_conj_pauli1.2⟩
    · exact ⟨1, 0, 0, 1, 0, 0, by decide, by simpa using phaseGate_conj_pauli1 θ 1 0,
        by simpa using phaseGate_conj_pauli1 θ 0 1⟩
  · exact ⟨1, 0, 0, 1, 0, 0, by decide, by simp, by simp⟩
  · exact fun _ _ _ _ h₁ h₂ ↦ normalizesPauli1_mul h₁ h₂
  · exact fun _ _ h ↦ normalizesPauli1_inv h

private lemma exists_clifford1_with_action (a b c d sx sz : ZMod 2) (hdet : a * d + b * c = 1) :
    ∃ W ∈ clifford1,
      (W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ sx.val) • pauli1 a c ∧
      (W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ sz.val) • pauli1 b d := by
  have hsign : ∀ tx tz : ZMod 2, ∃ P ∈ clifford1,
      (P : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ tx.val) • pauli1 1 0 ∧
      (P : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ tz.val) • pauli1 0 1 := by
    have hX_conj_Z : pauli1 1 0 * pauli1 0 1 * (pauli1 1 0)ᴴ = (-1 : ℂ) • pauli1 0 1 := by
      ext i j
      rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
        sum_zmod_two, Matrix.smul_apply, smul_eq_mul, pauli1_conjTranspose]
      simp only [pauli1_apply]
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
        simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]
    have hZ_conj_X : pauli1 0 1 * pauli1 1 0 * (pauli1 0 1)ᴴ = (-1 : ℂ) • pauli1 1 0 := by
      ext i j
      rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply,
        sum_zmod_two, Matrix.smul_apply, smul_eq_mul, pauli1_conjTranspose]
      simp only [pauli1_apply]
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
        simp [val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm]
    intro tx tz
    rcases zmod2_cases tx with rfl | rfl <;> rcases zmod2_cases tz with rfl | rfl
    · exact ⟨1, clifford1.one_mem, by simp, by simp⟩
    · refine ⟨xRot Real.pi, xRot_pi_mem_clifford1, ?_, ?_⟩
      · rw [xRot_pi_eq_pauli1, pauli1_conjTranspose, Matrix.mul_assoc, pauli1_mul_self,
          Matrix.mul_one]
        simp
      · rw [xRot_pi_eq_pauli1, hX_conj_Z]; simp [val_one_zmod2]
    · refine ⟨zRot Real.pi, zRot_pi_mem_clifford1, ?_, ?_⟩
      · rw [zRot_pi_eq_pauli1, hZ_conj_X]; simp [val_one_zmod2]
      · rw [zRot_pi_eq_pauli1, pauli1_conjTranspose, Matrix.mul_assoc, pauli1_mul_self,
          Matrix.mul_one]
        simp
    · refine ⟨xRot Real.pi * zRot Real.pi,
        clifford1.mul_mem xRot_pi_mem_clifford1 zRot_pi_mem_clifford1, ?_, ?_⟩
      · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul, xRot_pi_eq_pauli1, zRot_pi_eq_pauli1]
        calc pauli1 1 0 * pauli1 0 1 * pauli1 1 0 * ((pauli1 0 1)ᴴ * (pauli1 1 0)ᴴ)
            = pauli1 1 0 * (pauli1 0 1 * pauli1 1 0 * (pauli1 0 1)ᴴ) * (pauli1 1 0)ᴴ := by
              simp [Matrix.mul_assoc]
          _ = (-1 : ℂ) • (pauli1 1 0 * pauli1 1 0 * (pauli1 1 0)ᴴ) := by
              rw [hZ_conj_X, Matrix.mul_smul, Matrix.smul_mul]
          _ = ((-1 : ℂ) ^ (1 : ZMod 2).val) • pauli1 1 0 := by
              rw [pauli1_mul_self, Matrix.one_mul, pauli1_conjTranspose]; simp [val_one_zmod2]
      · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul, xRot_pi_eq_pauli1, zRot_pi_eq_pauli1]
        calc pauli1 1 0 * pauli1 0 1 * pauli1 0 1 * ((pauli1 0 1)ᴴ * (pauli1 1 0)ᴴ)
            = pauli1 1 0 * (pauli1 0 1 * (pauli1 0 1 * (pauli1 0 1)ᴴ)) * (pauli1 1 0)ᴴ := by
              simp [Matrix.mul_assoc]
          _ = pauli1 1 0 * pauli1 0 1 * (pauli1 1 0)ᴴ := by
              rw [pauli1_conjTranspose, pauli1_mul_self, Matrix.mul_one]
          _ = ((-1 : ℂ) ^ (1 : ZMod 2).val) • pauli1 0 1 := by
              rw [hX_conj_Z]; simp [val_one_zmod2]
  have hsl2 : ∃ W₀ ∈ clifford1, ∃ tx tz : ZMod 2,
      (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ tx.val) • pauli1 a c ∧
      (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ tz.val) • pauli1 b d := by
    have hcomp : ∀ (U₁ U₂ : Matrix.unitaryGroup (ZMod 2) ℂ) (x z : ZMod 2),
        ((U₁ * U₂ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) *
            pauli1 x z *
            ((U₁ * U₂ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
          (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ) *
            ((U₂ : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z *
              (U₂ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
            (U₁ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := fun U₁ U₂ x z ↦ by
      rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl
    all_goals try (exfalso; revert hdet; decide)
    · exact ⟨hadamard, hadamard_mem_clifford1, 0, 0,
        by simpa using hadamard_conj_pauli1.1, by simpa using hadamard_conj_pauli1.2⟩
    · refine ⟨zRot (Real.pi / 2) * hadamard,
        clifford1.mul_mem zRot_pi_div_two_mem_clifford1 hadamard_mem_clifford1, 0, 0, ?_, ?_⟩
      · rw [hcomp, hadamard_conj_pauli1.1, sGate_conj_pauli1.2]; simp
      · rw [hcomp, hadamard_conj_pauli1.2, sGate_conj_pauli1.1]; simp
    · exact ⟨1, clifford1.one_mem, 0, 0, by simp, by simp⟩
    · exact ⟨zRot (Real.pi / 2), zRot_pi_div_two_mem_clifford1, 0, 0,
        by simpa using sGate_conj_pauli1.1, by simpa using sGate_conj_pauli1.2⟩
    · refine ⟨hadamard * (zRot (Real.pi / 2) * hadamard),
        clifford1.mul_mem hadamard_mem_clifford1
          (clifford1.mul_mem zRot_pi_div_two_mem_clifford1 hadamard_mem_clifford1), 0, 1, ?_, ?_⟩
      · rw [hcomp, hcomp, hadamard_conj_pauli1.1, sGate_conj_pauli1.2, hadamard_conj_pauli1.2]
        simp
      · rw [hcomp, hcomp, hadamard_conj_pauli1.2, sGate_conj_pauli1.1, hadamard_conj_pauli1_Y]
        simp [val_one_zmod2]
    · refine ⟨hadamard * zRot (Real.pi / 2),
        clifford1.mul_mem hadamard_mem_clifford1 zRot_pi_div_two_mem_clifford1, 1, 0, ?_, ?_⟩
      · rw [hcomp, sGate_conj_pauli1.1, hadamard_conj_pauli1_Y]; simp [val_one_zmod2]
      · rw [hcomp, sGate_conj_pauli1.2, hadamard_conj_pauli1.2]; simp
  obtain ⟨W₀, hW₀, tx, tz, hW₀X, hW₀Z⟩ := hsl2
  obtain ⟨P, hP, hPX, hPZ⟩ := hsign (tx + sx) (tz + sz)
  refine ⟨W₀ * P, clifford1.mul_mem hW₀ hP, ?_, ?_⟩
  · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hassoc : (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * (P : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 1 0 * ((P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) *
          ((P : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
          (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    rw [hassoc, hPX, Matrix.mul_smul, Matrix.smul_mul, hW₀X, smul_smul]
    congr 1
    rcases zmod2_cases tx with rfl | rfl <;> rcases zmod2_cases sx with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_add_self]
  · rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hassoc : (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) * (P : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 0 1 * ((P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ) *
          ((P : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (P : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) *
          (W₀ : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := by simp [Matrix.mul_assoc]
    rw [hassoc, hPZ, Matrix.mul_smul, Matrix.smul_mul, hW₀Z, smul_smul]
    congr 1
    rcases zmod2_cases tz with rfl | rfl <;> rcases zmod2_cases sz with rfl | rfl <;>
      simp [val_one_zmod2, zmod2_add_self]

/-- Any single-qubit unitary commuting with both `X` and `Z` is a global phase gate. -/
theorem eq_phaseGate_of_comm_pauli1 {V : Matrix.unitaryGroup (ZMod 2) ℂ}
    (hX : (V : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 * (V : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      pauli1 1 0)
    (hZ : (V : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 * (V : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      pauli1 0 1) :
    ∃ θ : ℝ, V = phaseGate θ := by
  have hVV : (V : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (V : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have hcommX : (V : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 =
      pauli1 1 0 * (V : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    have h := congrArg (· * (V : Matrix (ZMod 2) (ZMod 2) ℂ)) hX
    simpa [Matrix.mul_assoc, hVV] using h
  have hcommZ : (V : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 =
      pauli1 0 1 * (V : Matrix (ZMod 2) (ZMod 2) ℂ) := by
    have h := congrArg (· * (V : Matrix (ZMod 2) (ZMod 2) ℂ)) hZ
    simpa [Matrix.mul_assoc, hVV] using h
  have h01_eq : (V : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 = 0 := by
    have h := congrFun (congrFun hcommZ 0) 1
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two] at h
    simp only [pauli1_apply, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, pow_one, add_zero, zmod2_zero_ne_one, ↓reduceIte] at h
    linear_combination -h / 2
  have h10_eq : (V : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 0 := by
    have h := congrFun (congrFun hcommZ 1) 0
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two] at h
    simp only [pauli1_apply, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, pow_one, add_zero, zmod2_zero_ne_one.symm, ↓reduceIte] at h
    linear_combination h / 2
  have h00_11 : (V : Matrix (ZMod 2) (ZMod 2) ℂ) 0 0 = (V : Matrix (ZMod 2) (ZMod 2) ℂ) 1 1 := by
    have h := congrFun (congrFun hcommX 0) 1
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two] at h
    simp only [pauli1_apply, ZMod.val_zero, val_one_zmod2, mul_zero, mul_one,
      pow_zero, zero_add, zmod2_add_self, zmod2_zero_ne_one, zmod2_zero_ne_one.symm,
      ↓reduceIte] at h
    simpa using h
  set c : ℂ := (V : Matrix (ZMod 2) (ZMod 2) ℂ) 0 0
  have hc_norm : ‖c‖ = 1 := by
    have h00 := congrFun (congrFun hVV 0) 0
    rw [Matrix.mul_apply, sum_zmod_two, Matrix.one_apply_eq] at h00
    simp only [Matrix.conjTranspose_apply, h10_eq, star_zero, zero_mul, add_zero] at h00
    have hsq : ‖c‖ ^ 2 = 1 := by
      have hc : star c * c = (‖c‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have : (‖c‖ ^ 2 : ℂ) = (1 : ℝ) := by rw [← hc]; exact_mod_cast h00
      exact_mod_cast this
    nlinarith [norm_nonneg c]
  refine ⟨Complex.arg c, ?_⟩
  apply Subtype.ext
  ext i j
  rw [coe_phaseGate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hexp : Complex.exp (Complex.I * Complex.arg c) = c := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rw [hexp]
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
  · simp [c]
  · simp [h01_eq]
  · simp [h10_eq]
  · simp [c, h00_11]

/-- **Characterization of `clifford1`**: a single-qubit unitary belongs to `clifford1` if and only
if it normalizes the single-qubit Pauli group (`NormalizesPauli1`). -/
theorem mem_clifford1_iff_normalizes_pauli (U : Matrix.unitaryGroup (ZMod 2) ℂ) :
    U ∈ clifford1 ↔ NormalizesPauli1 U := by
  constructor
  · exact normalizesPauli1_of_mem_clifford1
  · intro hU
    obtain ⟨a, b, c, d, sx, sz, hdet, hX, hZ⟩ := hU
    obtain ⟨W, hW, hWX, hWZ⟩ := exists_clifford1_with_action a b c d sx sz hdet
    have hWW : (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp W.2
    have hV_X : ((W⁻¹ * U : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 1 0 *
        ((W⁻¹ * U : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        pauli1 1 0 := by
      rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
      have hinv : ((W⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
          (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
      rw [hinv, Matrix.conjTranspose_conjTranspose]
      calc (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W : Matrix (ZMod 2) (ZMod 2) ℂ))
          = (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 *
                (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) * (W : Matrix (ZMod 2) (ZMod 2) ℂ) := by
            simp [Matrix.mul_assoc]
        _ = (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 1 0 *
                (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) * (W : Matrix (ZMod 2) (ZMod 2) ℂ) := by
            rw [hX, ← hWX]
        _ = pauli1 1 0 := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ, hWW, Matrix.one_mul,
              Matrix.mul_one]
    have hV_Z : ((W⁻¹ * U : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 0 1 *
        ((W⁻¹ * U : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        pauli1 0 1 := by
      rw [Submonoid.coe_mul, Matrix.conjTranspose_mul]
      have hinv : ((W⁻¹ : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) =
          (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ := rfl
      rw [hinv, Matrix.conjTranspose_conjTranspose]
      calc (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
            ((U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ * (W : Matrix (ZMod 2) (ZMod 2) ℂ))
          = (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
                (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) * (W : Matrix (ZMod 2) (ZMod 2) ℂ) := by
            simp [Matrix.mul_assoc]
        _ = (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
              ((W : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 0 1 *
                (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) * (W : Matrix (ZMod 2) (ZMod 2) ℂ) := by
            rw [hZ, ← hWZ]
        _ = pauli1 0 1 := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (W : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ, hWW, Matrix.one_mul,
              Matrix.mul_one]
    obtain ⟨θ, hθ⟩ := eq_phaseGate_of_comm_pauli1 hV_X hV_Z
    have hU_eq : U = W * phaseGate θ := by rw [← hθ, mul_inv_cancel_left]
    rw [hU_eq]
    exact clifford1.mul_mem hW (phaseGate_mem_clifford1 θ)

/-! ### 2. Multi-qubit local Clifford conjugation on `PauliOp` and `StabilizerCode` -/

section MultiQubitClifford

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `tensorMatrix` respects pointwise scalar multiples on factors. -/
theorem tensorMatrix_smul_fun (c : V → ℂ) (A : V → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorMatrix (fun v ↦ c v • A v) = (∏ v : V, c v) • tensorMatrix A := by
  ext y x
  rw [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, tensorMatrix_apply,
    ← Finset.prod_mul_distrib]
  rfl

/-- `tensorMatrix` of local unitaries satisfies `Mᴴ * M = 1`. -/
theorem tensorMatrix_conjTranspose_mul_self (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    (tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ *
      (tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  rw [tensorMatrix_conjTranspose, tensorMatrix_mul]
  have h1 : (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ *
      (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) = fun _ ↦ 1 :=
    funext fun v ↦ Matrix.mem_unitaryGroup_iff'.mp (U v).2
  rw [h1, tensorMatrix_one]

/-- `tensorMatrix` of local unitaries satisfies `M * Mᴴ = 1`. -/
theorem tensorMatrix_mul_conjTranspose_self (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) :
    (tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
      (tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ))ᴴ = 1 := by
  rw [tensorMatrix_conjTranspose, tensorMatrix_mul]
  have h1 : (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ) *
      (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) = fun _ ↦ 1 :=
    funext fun v ↦ Matrix.mem_unitaryGroup_iff.mp (U v).2
  rw [h1, tensorMatrix_one]

/-- `tensorLin` is a norm-preserving (unitary) linear map. -/
theorem norm_tensorLin (U : V → Matrix.unitaryGroup (ZMod 2) ℂ) (ψ : QubitHilbert V) :
    ‖tensorLin U ψ‖ = ‖ψ‖ := by
  have hsq : ‖tensorLin U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have hmat_u := tensorMatrix_conjTranspose_mul_self U
    have hinner : @inner ℂ (QubitHilbert V) _ (tensorLin U ψ) (tensorLin U ψ) =
        @inner ℂ (QubitHilbert V) _ ψ ψ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      set M := tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)
      have happly : ∀ y, (tensorLin U ψ).ofLp y = ∑ x, M y x * ψ.ofLp x := fun y ↦ by
        rw [tensorLin_ofLp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [M]
        rw [tensorMatrix_apply]
      simp_rw [happly]
      calc ∑ y : V → ZMod 2,
              (∑ x : V → ZMod 2, M y x * ψ.ofLp x) * star (∑ x : V → ZMod 2, M y x * ψ.ofLp x)
          = ∑ y : V → ZMod 2, ∑ x₁ : V → ZMod 2, ∑ x₂ : V → ZMod 2,
              star (ψ.ofLp x₁) * star (M y x₁) * (M y x₂ * ψ.ofLp x₂) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [mul_comm, star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [star_mul']; ring
        _ = ∑ x₁ : V → ZMod 2, ∑ x₂ : V → ZMod 2, ∑ y : V → ZMod 2,
              star (ψ.ofLp x₁) * star (M y x₁) * (M y x₂ * ψ.ofLp x₂) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
        _ = ∑ x₁ : V → ZMod 2, ∑ x₂ : V → ZMod 2,
              star (ψ.ofLp x₁) * ((Mᴴ * M) x₁ x₂) * ψ.ofLp x₂ := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Matrix.conjTranspose_apply]; ring
        _ = ∑ x : V → ZMod 2, ψ.ofLp x * star (ψ.ofLp x) := by
            rw [hmat_u]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_eq_single x₁]
            · simp [mul_comm]
            · intro x₂ _ hne; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (tensorLin U ψ), norm_nonneg ψ]

/-- Local Clifford conjugation induces an explicit local symplectic automorphism of `PauliOp V`. -/
theorem exists_pauliOp_conj_of_localClifford (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) :
    ∃ (a b c d : V → ZMod 2) (φ : PauliOp V ≃* PauliOp V),
      (∀ v, a v * d v + b v * c v = 1) ∧
      (∀ P : PauliOp V,
        tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix *
          (tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ = (φ P).toMatrix) ∧
      (∀ P : PauliOp V, ∀ v : V,
        (φ P).xVec v = a v * P.xVec v + b v * P.zVec v ∧
        (φ P).zVec v = c v * P.xVec v + d v * P.zVec v) ∧
      φ PauliOp.negOne = PauliOp.negOne := by
  classical
  have hnorm : ∀ v, NormalizesPauli1 (U v) := fun v ↦ normalizesPauli1_of_mem_clifford1 (hU v)
  choose a b c d sx sz hdet hX hZ using hnorm
  have hloc : ∀ (v : V) (x z : ZMod 2), ∃ s : ZMod 2,
      (U v : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 x z * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
        ((-1 : ℂ) ^ s.val) • pauli1 (a v * x + b v * z) (c v * x + d v * z) :=
    fun v x z ↦ conj_pauli1_of_normalizes (hdet v) (hX v) (hZ v) x z
  choose s hs using hloc
  let f : PauliOp V → PauliOp V := fun P ↦
    let α : ZMod 4 := P.phase - ∑ q : V, ((P.xVec q * P.zVec q).val : ZMod 4) +
      2 * ∑ q : V, ((s q (P.xVec q) (P.zVec q)).val : ZMod 4)
    PauliOp.ofLocalFactors α fun q ↦
      (a q * P.xVec q + b q * P.zVec q, c q * P.xVec q + d q * P.zVec q)
  have hf_mat : ∀ P : PauliOp V,
      tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix *
        (tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ = (f P).toMatrix := by
    intro P
    rw [pauliOp_toMatrix_eq_tensorMatrix P, pauliOp_toMatrix_eq_tensorMatrix (f P)]
    rw [Matrix.mul_smul, Matrix.smul_mul, tensorMatrix_conjTranspose, tensorMatrix_mul,
      tensorMatrix_mul]
    have hfac : (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ) *
        pauli1 (P.xVec v) (P.zVec v) * (U v : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        fun v ↦ ((-1 : ℂ) ^ (s v (P.xVec v) (P.zVec v)).val) •
          pauli1 (a v * P.xVec v + b v * P.zVec v) (c v * P.xVec v + d v * P.zVec v) :=
      funext fun v ↦ hs v (P.xVec v) (P.zVec v)
    rw [hfac, tensorMatrix_smul_fun, smul_smul]
    have hph : (f P).phase - ∑ q : V, (((f P).xVec q * (f P).zVec q).val : ZMod 4) =
        (P.phase - ∑ q : V, ((P.xVec q * P.zVec q).val : ZMod 4)) +
          2 * ∑ q : V, ((s q (P.xVec q) (P.zVec q)).val : ZMod 4) := by
      simp [f, PauliOp.ofLocalFactors_def]
    rw [hph]
    have hxv : (f P).xVec = fun q ↦ a q * P.xVec q + b q * P.zVec q := by
      ext q; simp [f, PauliOp.ofLocalFactors_def]
    have hzv : (f P).zVec = fun q ↦ c q * P.xVec q + d q * P.zVec q := by
      ext q; simp [f, PauliOp.ofLocalFactors_def]
    rw [hxv, hzv]
    congr 1
    have hpow_zmod4 : ∀ x y : ZMod 4,
        (Complex.I : ℂ) ^ (x + y).val = Complex.I ^ x.val * Complex.I ^ y.val := by
      intro x y
      rw [ZMod.val_add, ← pow_add]
      have h4 : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
      have hdiv : x.val + y.val = 4 * ((x.val + y.val) / 4) + (x.val + y.val) % 4 :=
        (Nat.div_add_mod _ 4).symm
      conv_rhs => rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul]
    have hpow_sum : ∀ (t : Finset V) (g : V → ZMod 4),
        (Complex.I : ℂ) ^ (∑ q ∈ t, g q).val = ∏ q ∈ t, Complex.I ^ (g q).val := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp
      | @insert q t hqt ih => rw [Finset.sum_insert hqt, Finset.prod_insert hqt, hpow_zmod4, ih]
    rw [hpow_zmod4, Finset.mul_sum, hpow_sum]
    congr 1
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rcases zmod2_cases (s q (P.xVec q) (P.zVec q)) with h | h <;>
      simp [h, val_one_zmod2, val_two_zmod4]
  have hM_unitary := tensorMatrix_conjTranspose_mul_self U
  have hM_unitary' := tensorMatrix_mul_conjTranspose_self U
  have hf_mul : ∀ P Q : PauliOp V, f (P * Q) = f P * f Q := fun P Q ↦ by
    apply PauliOp.toMatrix_injective
    rw [PauliOp.toMatrix_mul, ← hf_mat, ← hf_mat, ← hf_mat, PauliOp.toMatrix_mul]
    set M := tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)
    calc M * (P.toMatrix * Q.toMatrix) * Mᴴ
        = M * P.toMatrix * (Mᴴ * M) * Q.toMatrix * Mᴴ := by
          rw [hM_unitary]; simp [Matrix.mul_assoc]
      _ = (M * P.toMatrix * Mᴴ) * (M * Q.toMatrix * Mᴴ) := by simp [Matrix.mul_assoc]
  have hf_inj : Function.Injective f := fun P Q hPQ ↦ by
    apply PauliOp.toMatrix_injective
    have hmat := congrArg PauliOp.toMatrix hPQ
    rw [← hf_mat, ← hf_mat] at hmat
    set M := tensorMatrix fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)
    have h2 := congrArg (fun X ↦ Mᴴ * X * M) hmat
    simp only [Matrix.mul_assoc] at h2
    rw [← Matrix.mul_assoc Mᴴ M, hM_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc Mᴴ M, hM_unitary, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one] at h2
    exact h2
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  let fHom : PauliOp V →* PauliOp V :=
    { toFun := f
      map_one' := by
        apply PauliOp.toMatrix_injective
        rw [← hf_mat, PauliOp.toMatrix_one, Matrix.mul_one, hM_unitary']
      map_mul' := hf_mul }
  let φ : PauliOp V ≃* PauliOp V := MulEquiv.ofBijective fHom hf_bij
  refine ⟨a, b, c, d, φ, hdet, hf_mat, fun P v ↦ ?_, ?_⟩
  · exact ⟨by simp [φ, fHom, f, PauliOp.ofLocalFactors_def],
      by simp [φ, fHom, f, PauliOp.ofLocalFactors_def]⟩
  · apply PauliOp.toMatrix_injective
    change (f PauliOp.negOne).toMatrix = PauliOp.negOne.toMatrix
    rw [← hf_mat, PauliOp.toMatrix_negOne, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      hM_unitary']

/-- The canonical `PauliOp V` automorphism induced by conjugating by a local Clifford `U`. -/
def localCliffordConj (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) : PauliOp V ≃* PauliOp V :=
  (exists_pauliOp_conj_of_localClifford U
    hU).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Matrix conjugation identity for `localCliffordConj`. -/
theorem localCliffordConj_toMatrix (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) (P : PauliOp V) :
    tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix *
      (tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)))ᴴ =
      (localCliffordConj U hU P).toMatrix := by
  exact (exists_pauliOp_conj_of_localClifford U
    hU).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1 P

/-- `localCliffordConj` fixes `PauliOp.negOne`. -/
@[simp] theorem localCliffordConj_negOne (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) :
    localCliffordConj U hU PauliOp.negOne = PauliOp.negOne := by
  exact (exists_pauliOp_conj_of_localClifford U
    hU).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2

/-- `localCliffordConj` is functorial in composition of local Clifford unitaries. -/
theorem localCliffordConj_mul (U₁ U₂ : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU₁ : ∀ v, U₁ v ∈ clifford1) (hU₂ : ∀ v, U₂ v ∈ clifford1) (P : PauliOp V) :
    localCliffordConj (fun v ↦ U₁ v * U₂ v)
        (fun v ↦ clifford1.mul_mem (hU₁ v) (hU₂ v)) P =
      localCliffordConj U₁ hU₁ (localCliffordConj U₂ hU₂ P) := by
  apply PauliOp.toMatrix_injective
  rw [← localCliffordConj_toMatrix, ← localCliffordConj_toMatrix, ← localCliffordConj_toMatrix]
  have htm : tensorMatrix (fun v ↦ ((U₁ v * U₂ v : Matrix.unitaryGroup (ZMod 2) ℂ) :
      Matrix (ZMod 2) (ZMod 2) ℂ)) =
      tensorMatrix (fun v ↦ (U₁ v : Matrix (ZMod 2) (ZMod 2) ℂ)) *
        tensorMatrix (fun v ↦ (U₂ v : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
    rw [tensorMatrix_mul]; rfl
  rw [htm, Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

/-- `localCliffordConj` of the identity local Clifford is the identity on `PauliOp V`. -/
@[simp] theorem localCliffordConj_one (P : PauliOp V) :
    localCliffordConj (fun _ : V ↦ (1 : Matrix.unitaryGroup (ZMod 2) ℂ))
      (fun _ ↦ clifford1.one_mem) P = P := by
  classical
  apply PauliOp.toMatrix_injective
  rw [← localCliffordConj_toMatrix]
  have h1 : (fun _ : V ↦ ((1 : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ)) =
      fun _ ↦ 1 := rfl
  rw [h1, tensorMatrix_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit symplectic action of applying `hadamard` on a subset `S : Finset V` and `1` outside
`S`: swaps `(x_v, z_v)` for `v ∈ S` and fixes `(x_v, z_v)` for `v ∉ S`. -/
theorem localCliffordConj_hadamardOnSet_symplecticVec (S : Finset V)
    (P : PauliOp V) (v : V) :
    (localCliffordConj (fun q ↦ if q ∈ S then hadamard else 1)
      (fun q ↦ by by_cases hq : q ∈ S <;> simp [hq, hadamard_mem_clifford1, clifford1.one_mem])
      P).symplecticVec v =
      if v ∈ S then (P.zVec v, P.xVec v) else (P.xVec v, P.zVec v) := by
  let HS : V → Matrix.unitaryGroup (ZMod 2) ℂ := fun q ↦ if q ∈ S then hadamard else 1
  have hHS : ∀ q, HS q ∈ clifford1 := fun q ↦ by
    by_cases hq : q ∈ S <;> simp [HS, hq, hadamard_mem_clifford1, clifford1.one_mem]
  let tgt : V → ZMod 2 × ZMod 2 := fun q ↦
    if q ∈ S then (P.zVec q, P.xVec q) else (P.xVec q, P.zVec q)
  have hconj_v : ∀ q : V,
      (HS q : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec q) (P.zVec q) *
        (HS q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ =
      (if q ∈ S ∧ P.xVec q = 1 ∧ P.zVec q = 1 then (-1 : ℂ) else 1) •
        pauli1 (tgt q).1 (tgt q).2 := by
    intro q
    by_cases hq : q ∈ S
    · simp only [HS, tgt, hq, ↓reduceIte, true_and]
      rcases zmod2_cases (P.xVec q) with h1 | h1 <;> rcases zmod2_cases (P.zVec q) with h2 | h2
      · rw [h1, h2]; simp
      · rw [h1, h2, hadamard_conj_pauli1.2]; simp
      · rw [h1, h2, hadamard_conj_pauli1.1]; simp
      · rw [h1, h2, hadamard_conj_pauli1_Y]; simp
    · simp [HS, tgt, hq]
  have htrace : ∀ Q : PauliOp V, Q.symplecticVec ≠ tgt →
      ((localCliffordConj HS hHS P).toMatrix * Q.toMatrix).trace = 0 := by
    intro Q hne
    rw [← localCliffordConj_toMatrix HS hHS P, pauliOp_toMatrix_eq_tensorMatrix P,
      pauliOp_toMatrix_eq_tensorMatrix Q]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    rw [tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul]
    rw [show (fun q ↦ (HS q : Matrix (ZMod 2) (ZMod 2) ℂ) * pauli1 (P.xVec q) (P.zVec q) *
        (HS q : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) =
        fun q ↦ (if q ∈ S ∧ P.xVec q = 1 ∧ P.zVec q = 1 then (-1 : ℂ) else 1) •
          pauli1 (tgt q).1 (tgt q).2 from funext hconj_v]
    rw [tensorMatrix_smul_fun, Matrix.smul_mul, Matrix.trace_smul, tensorMatrix_mul]
    have hex_ne : ∃ q : V, (tgt q).1 ≠ Q.xVec q ∨ (tgt q).2 ≠ Q.zVec q := by
      by_contra hall; push Not at hall
      refine hne (funext fun q ↦ Prod.ext ?_ ?_)
      · simpa [PauliOp.symplecticVec_apply] using (hall q).1.symm
      · simpa [PauliOp.symplecticVec_apply] using (hall q).2.symm
    obtain ⟨q₀, hq₀⟩ := hex_ne
    have htr0 : (tensorMatrix fun q ↦
        pauli1 (tgt q).1 (tgt q).2 * pauli1 (Q.xVec q) (Q.zVec q)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      simp_rw [tensorMatrix_apply]
      rw [← Fintype.prod_sum fun (q : V) (b : ZMod 2) ↦
        (pauli1 (tgt q).1 (tgt q).2 * pauli1 (Q.xVec q) (Q.zVec q)) b b]
      refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
      rw [sum_zmod_two, Matrix.mul_apply, sum_zmod_two, Matrix.mul_apply, sum_zmod_two]
      simp only [pauli1_apply]
      rcases zmod2_cases (tgt q₀).1 with h1 | h1 <;> rcases zmod2_cases (tgt q₀).2 with h2 | h2 <;>
        rcases zmod2_cases (Q.xVec q₀) with h3 | h3 <;>
        rcases zmod2_cases (Q.zVec q₀) with h4 | h4 <;>
        simp [h1, h2, h3, h4, val_one_zmod2, zmod2_add_self, zmod2_zero_ne_one.symm] at hq₀ ⊢
    rw [htr0, smul_zero, smul_zero, smul_zero]
  have hfull : (localCliffordConj HS hHS P).symplecticVec = tgt := by
    by_contra hne
    have htr := htrace (localCliffordConj HS hHS P)⁻¹
      (by simpa [PauliOp.symplecticVec_inv] using hne)
    rw [← PauliOp.toMatrix_mul, mul_inv_cancel, PauliOp.toMatrix_one, Matrix.trace_one] at htr
    have hpos : (Fintype.card (V → ZMod 2) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [Fintype.card_fun, ZMod.card]; positivity)
    exact hpos htr
  exact congrFun hfull v

/-- Image of a `StabilizerCode` under a local Clifford unitary `U`. -/
def conjStabilizerCode (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) (C : StabilizerCode V) : StabilizerCode V where
  stabilizer := C.stabilizer.map (localCliffordConj U hU).toMonoidHom
  comm_stabilizer := by
    rintro _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact (C.comm_stabilizer hP hQ).map (localCliffordConj U hU).toMonoidHom
  negOne_notMem := by
    rintro ⟨P, hP, hneg⟩
    have hPneg : P = PauliOp.negOne :=
      (localCliffordConj U hU).injective (hneg.trans (localCliffordConj_negOne U hU).symm)
    exact C.negOne_notMem (hPneg ▸ hP)

/-- Membership characterization for `(conjStabilizerCode U hU C).stabilizer`. -/
theorem mem_conjStabilizerCode_stabilizer_iff (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) (C : StabilizerCode V) (P' : PauliOp V) :
    P' ∈ (conjStabilizerCode U hU C).stabilizer ↔
      ∃ P ∈ C.stabilizer, localCliffordConj U hU P = P' := by
  rfl

/-- Conjugating a stabilizer code preserves `numLogicalQubits`. -/
theorem numLogicalQubits_conjStabilizerCode (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) (C : StabilizerCode V) :
    (conjStabilizerCode U hU C).numLogicalQubits = C.numLogicalQubits := by
  rw [StabilizerCode.numLogicalQubits_def, StabilizerCode.numLogicalQubits_def]
  congr 1
  have hcard : Nat.card (conjStabilizerCode U hU C).stabilizer = Nat.card C.stabilizer := by
    let φ := localCliffordConj U hU
    refine Nat.card_congr (Equiv.ofBijective (fun x : C.stabilizer ↦
      (⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩ : (conjStabilizerCode U hU C).stabilizer)) ⟨?_, ?_⟩).symm
    · intro x y hxy; apply Subtype.ext; exact φ.injective (congrArg Subtype.val hxy)
    · rintro ⟨_, P, hP, rfl⟩; exact ⟨⟨P, hP⟩, rfl⟩
  rw [StabilizerCode.natCard_stabilizer, StabilizerCode.natCard_stabilizer] at hcard
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hcard

/-- `tensorLin U` maps `C.codeSubspace` onto `(conjStabilizerCode U hU C).codeSubspace`. -/
theorem tensorLin_mem_conjStabilizerCode_iff (U : V → Matrix.unitaryGroup (ZMod 2) ℂ)
    (hU : ∀ v, U v ∈ clifford1) (C : StabilizerCode V) (ψ : QubitHilbert V) :
    tensorLin U ψ ∈ (conjStabilizerCode U hU C).codeSubspace ↔ ψ ∈ C.codeSubspace := by
  let φ := localCliffordConj U hU
  have hconj : ∀ P : PauliOp V, (φ P).toLin (tensorLin U ψ) = tensorLin U (P.toLin ψ) :=
    fun P ↦ by
      have hM := localCliffordConj_toMatrix U hU P
      have hcomm : (φ P).toMatrix * tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) =
          tensorMatrix (fun v ↦ (U v : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix := by
        rw [← hM, Matrix.mul_assoc, tensorMatrix_conjTranspose_mul_self U, Matrix.mul_one]
      have hU_vec : ∀ v : QubitHilbert V,
          (tensorLin U v).ofLp =
            (tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ v.ofLp := fun v ↦
        funext fun y ↦ by
          rw [tensorLin_ofLp]
          change (∑ x, (∏ q, (U q : Matrix (ZMod 2) (ZMod 2) ℂ) (y q) (x q)) * v.ofLp x) =
            ∑ x, tensorMatrix (fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) y x * v.ofLp x
          exact Finset.sum_congr rfl fun x _ ↦ by rw [tensorMatrix_apply]
      ext y
      have hL : ((φ P).toLin (tensorLin U ψ)).ofLp y =
          (((φ P).toMatrix * tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ
            ψ.ofLp) y := by
        rw [PauliOp.toLin_def]
        change ((φ P).toMatrix *ᵥ (tensorLin U ψ).ofLp) y = _
        rw [hU_vec ψ, Matrix.mulVec_mulVec]
      have hR : (tensorLin U (P.toLin ψ)).ofLp y =
          (((tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) * P.toMatrix) *ᵥ
            ψ.ofLp) y := by
        rw [hU_vec (P.toLin ψ), PauliOp.toLin_def]
        change ((tensorMatrix fun q ↦ (U q : Matrix (ZMod 2) (ZMod 2) ℂ)) *ᵥ
          (P.toMatrix *ᵥ ψ.ofLp)) y = _
        rw [Matrix.mulVec_mulVec]
      rw [hL, hR, hcomm]
  have hinj : Function.Injective (tensorLin U) := by
    intro x y hxy
    have h1 := congrArg (tensorLin (fun v ↦ (U v)⁻¹)) hxy
    have hcomp := tensorLin_comp (fun v ↦ (U v)⁻¹) U
    have hmul1 : (fun v ↦ (U v)⁻¹ * U v) = fun _ ↦ 1 := funext fun v ↦ inv_mul_cancel _
    rw [hmul1] at hcomp
    have hx := LinearMap.congr_fun hcomp x
    have hy := LinearMap.congr_fun hcomp y
    rw [LinearMap.comp_apply, tensorLin_one, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, h1]
  rw [StabilizerCode.mem_codeSubspace_iff, StabilizerCode.mem_codeSubspace_iff]
  constructor
  · intro h P hP
    have h1 := h (φ P) ⟨P, hP, rfl⟩
    rw [hconj] at h1
    exact hinj h1
  · rintro h _ ⟨P, hP, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, hconj, h P hP]

/-- Two unit vectors in the code subspace of a maximal (`numLogicalQubits = 0`) stabilizer code
differ only by a global phase `Complex.exp (Complex.I * θ)`. -/
theorem exists_phase_eq_of_mem_maximal_codeSubspace (C : StabilizerCode V)
    (hmax : C.numLogicalQubits = 0) {ψ φ : QubitHilbert V}
    (hψ_norm : ‖ψ‖ = 1) (hφ_norm : ‖φ‖ = 1)
    (hψ : ψ ∈ C.codeSubspace) (hφ : φ ∈ C.codeSubspace) :
    ∃ θ : ℝ, Complex.exp (Complex.I * θ) • ψ = φ := by
  have hdim : Module.finrank ℂ C.codeSubspace = 1 := by
    rw [StabilizerCode.finrank_codeSubspace, hmax, pow_zero]
  have hψ_ne : (⟨ψ, hψ⟩ : C.codeSubspace) ≠ 0 := by
    intro h0
    have : ψ = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hψ_norm; norm_num at hψ_norm
  have hspan : Submodule.span ℂ {(⟨ψ, hψ⟩ : C.codeSubspace)} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hψ_ne, hdim]
  have hmem : (⟨φ, hφ⟩ : C.codeSubspace) ∈ Submodule.span ℂ {(⟨ψ, hψ⟩ : C.codeSubspace)} := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc_eq : c • ψ = φ := congrArg Subtype.val hc
  have hc_norm : ‖c‖ = 1 := by
    have hn := congrArg norm hc_eq
    rw [norm_smul, hψ_norm, hφ_norm, mul_one] at hn
    exact hn
  refine ⟨Complex.arg c, ?_⟩
  have hexp : Complex.exp (Complex.I * Complex.arg c) = c := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  rwa [hexp]

/-- Local Clifford equivalence preserves `IsStabilizerState`. -/
theorem isStabilizerState_of_lcEquiv {ψ φ : QubitHilbert V}
    (hψ : IsStabilizerState ψ) (hlc : LCEquiv ψ φ) : IsStabilizerState φ := by
  rw [isStabilizerState_iff] at hψ ⊢
  rw [lcEquiv_iff] at hlc
  obtain ⟨hnorm, C, hmax, hmem⟩ := hψ
  obtain ⟨θ, U, hU, rfl⟩ := hlc
  refine ⟨?_, conjStabilizerCode U hU C, by rwa [numLogicalQubits_conjStabilizerCode], ?_⟩
  · rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_tensorLin, hnorm]
  · exact Submodule.smul_mem _ _ ((tensorLin_mem_conjStabilizerCode_iff U hU C ψ).mpr hmem)

end MultiQubitClifford

end Papers.arxiv_2603_25219

end
