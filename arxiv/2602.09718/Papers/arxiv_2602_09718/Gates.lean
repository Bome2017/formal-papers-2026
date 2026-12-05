module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang Tang, Jialin Zhang, Xiaoming Sun,
   "SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator",
   arXiv:2602.09718, https://arxiv.org/abs/2602.09718. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Gates, Multiplexors, and Lemma 1 of SAQNN (`arXiv:2602.09718`)

This module formalizes Section 2 (`Preliminaries`, `main.tex:419-522`) of Tang, Zhang, and Sun,
*SAQNN: Spectral Adaptive Quantum Neural Network as a Universal Approximator* (`arXiv:2602.09718`).

## Main definitions

* `rotX`, `rotY`, `rotZ`, `phaseGate`: unitary single-qubit Pauli rotation and phase gates
  `R_x(θ) = exp(-i θ X / 2)`, `R_y(θ) = exp(-i θ Y / 2)`, `R_z(θ) = exp(-i θ Z / 2)`, and
  `P(φ) = diag(1, exp(i φ))`.
* `multiplexor`, `muxRot`, `muxRotY`, `muxRotZ`: block-diagonal quantum multiplexor gates
  (`main.tex:452-482`).
* `elementaryGateSet`, `cnotCount`, `LayeredCircuit`: elementary `{1-qubit, CNOT}` gate set,
  CNOT count, and parallel layered quantum circuit depth.

## Main results

* `lemma1_muxRot_decomp`: exact decomposition of an `(s + 2)`-qubit multiplexor-`R_k` (`k ∈ {y, z}`)
  into two `(s + 1)`-qubit multiplexor-`R_k` gates and two CNOT gates (`\label{lemma1}`,
  `main.tex:484-516`).
* `lemma1_muxRot_synthesis`: synthesis of any `(s + 1)`-qubit multiplexor-`R_k` (`k ∈ {y, z}`)
  over `{1-qubit, CNOT}` with at most `2 ^ s` CNOT gates and `2 ^ (s + 1)` elementary gates
  (`\label{lemma1}`, `main.tex:517`).
-/

public section

namespace Papers.arxiv_2602_09718

open Cslib.Quantum
open Matrix Finset

/-! ### Single-qubit rotation and phase gates -/

/-- Rotation axis selector `k ∈ {y, z}` for multiplexor rotation gates (`main.tex:484`). -/
inductive RotAxis : Type
  /-- Pauli-`Y` rotation axis. -/
  | y
  /-- Pauli-`Z` rotation axis. -/
  | z
  deriving DecidableEq

/-- The `2 × 2` matrix of the single-qubit `R_x(θ) = exp(-i θ X / 2)` rotation gate. -/
noncomputable def rotXMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    if b = c then (Real.cos (θ / 2) : ℂ)
    else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- The `2 × 2` matrix of the single-qubit `R_y(θ) = exp(-i θ Y / 2)` rotation gate. -/
noncomputable def rotYMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- The `2 × 2` matrix of the single-qubit `R_z(θ) = exp(-i θ Z / 2)` rotation gate. -/
noncomputable def rotZMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => Complex.exp (-Complex.I * (θ / 2 : ℝ))
    | true,  true  => Complex.exp (Complex.I * (θ / 2 : ℝ))
    | _,     _     => 0

/-- The `2 × 2` matrix of the single-qubit phase gate `diag(1, exp(i φ))`. -/
noncomputable def phaseMatrix (φ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c ↦
    match b, c with
    | false, false => 1
    | true,  true  => Complex.exp (Complex.I * (φ : ℂ))
    | _,     _     => 0

private lemma star_cexp_I_mul_real (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

private lemma star_cexp_neg_I_mul_real (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [Complex.conj_I, Complex.conj_ofReal]

private lemma cexp_mul_conj_I (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [star_cexp_I_mul_real, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

private lemma cexp_mul_conj_neg_I (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) * star (Complex.exp (-Complex.I * (r : ℂ))) = 1 := by
  rw [star_cexp_neg_I_mul_real, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

private lemma cos_sq_add_sin_sq_complex (r : ℝ) :
    (Real.cos r : ℂ) * (Real.cos r : ℂ) + (Real.sin r : ℂ) * (Real.sin r : ℂ) = 1 := by
  norm_cast
  simpa [sq] using Real.cos_sq_add_sin_sq r

/-- `rotXMatrix θ` is unitary. -/
theorem rotXMatrix_mem_unitaryGroup (θ : ℝ) : rotXMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [rotXMatrix, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      conjTranspose_apply, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination
      cos_sq_add_sin_sq_complex (θ / 2) - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination
      cos_sq_add_sin_sq_complex (θ / 2) - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- `rotYMatrix θ` is unitary. -/
theorem rotYMatrix_mem_unitaryGroup (θ : ℝ) : rotYMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [rotYMatrix, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      conjTranspose_apply, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2)
  · ring
  · ring
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2)

/-- `rotZMatrix θ` is unitary. -/
theorem rotZMatrix_mem_unitaryGroup (θ : ℝ) : rotZMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [rotZMatrix, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      conjTranspose_apply, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add]
  · exact cexp_mul_conj_neg_I (θ / 2)
  · exact cexp_mul_conj_I (θ / 2)

/-- `phaseMatrix φ` is unitary. -/
theorem phaseMatrix_mem_unitaryGroup (φ : ℝ) : phaseMatrix φ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [phaseMatrix, Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose,
      conjTranspose_apply, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      star_zero, star_one, mul_zero, zero_mul, add_zero, zero_add, mul_one]
  exact cexp_mul_conj_I φ

/-- Single-qubit Pauli-`X` rotation gate `R_x(θ) = exp(-i θ X / 2)`. -/
noncomputable def rotX (θ : ℝ) : Gate 1 :=
  ⟨(rotXMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rotXMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit Pauli-`Y` rotation gate `R_y(θ) = exp(-i θ Y / 2)`. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  ⟨(rotYMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rotYMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit Pauli-`Z` rotation gate `R_z(θ) = exp(-i θ Z / 2)`. -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  ⟨(rotZMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rotZMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit phase gate `diag(1, exp(i φ))`. -/
noncomputable def phaseGate (φ : ℝ) : Gate 1 :=
  ⟨(phaseMatrix φ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (phaseMatrix_mem_unitaryGroup φ)⟩

/-- Rotation gate `R_k(θ)` for `k ∈ {y, z}`. -/
noncomputable def rotGate (k : RotAxis) (θ : ℝ) : Gate 1 :=
  match k with
  | .y => rotY θ
  | .z => rotZ θ

/-- `rotGate .y θ = rotY θ`. -/
@[simp] theorem rotGate_y (θ : ℝ) : rotGate .y θ = rotY θ := by rfl

/-- `rotGate .z θ = rotZ θ`. -/
@[simp] theorem rotGate_z (θ : ℝ) : rotGate .z θ = rotZ θ := by rfl

/-- Matrix entry formula for `rotX`. -/
theorem rotX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotX θ).1 y x = rotXMatrix θ (y 0) (x 0) := by
  rfl

/-- Matrix entry formula for `rotY`. -/
theorem rotY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotY θ).1 y x = rotYMatrix θ (y 0) (x 0) := by
  rfl

/-- Matrix entry formula for `rotZ`. -/
theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ).1 y x = rotZMatrix θ (y 0) (x 0) := by
  rfl

/-- Matrix entry formula for `phaseGate`. -/
theorem phaseGate_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate φ).1 y x = phaseMatrix φ (y 0) (x 0) := by
  rfl

private lemma fin1_fun_eq_const (x : Fin 1 → Bool) : x = fun _ ↦ x 0 :=
  funext fun i ↦ by fin_cases i; rfl

private lemma const_false_ne_true : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
  intro h; exact Bool.false_ne_true (congrFun h 0)

/-- `R_y(0) = I`. -/
@[simp] theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [fin1_fun_eq_const y, fin1_fun_eq_const x]
  change (rotY 0).1 _ _ = (1 : Matrix _ _ ℂ) _ _
  cases y 0 <;> cases x 0 <;>
    simp [rotY_apply, rotYMatrix, const_false_ne_true, const_false_ne_true.symm]

/-- `R_z(0) = I`. -/
@[simp] theorem rotZ_zero : rotZ 0 = 1 := by
  apply Subtype.ext; ext y x
  rw [fin1_fun_eq_const y, fin1_fun_eq_const x]
  change (rotZ 0).1 _ _ = (1 : Matrix _ _ ℂ) _ _
  cases y 0 <;> cases x 0 <;>
    simp [rotZ_apply, rotZMatrix, const_false_ne_true, const_false_ne_true.symm]

/-- `R_k(0) = I` for `k ∈ {y, z}`. -/
@[simp] theorem rotGate_zero (k : RotAxis) : rotGate k 0 = 1 := by
  cases k <;> simp [rotGate]

/-- Group law `R_y(α) * R_y(β) = R_y(α + β)`. -/
theorem rotY_mul (α β : ℝ) : rotY α * rotY β = rotY (α + β) := by
  apply Subtype.ext
  change (rotYMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
    (rotYMatrix β).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (rotYMatrix (α + β)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv]
  congr 1; ext b c
  have hhalf : (α + β) / 2 = α / 2 + β / 2 := by ring
  cases b <;> cases c <;>
    simp [rotYMatrix, Matrix.mul_apply, hhalf, Real.cos_add, Real.sin_add] <;> ring

/-- Group law `R_z(α) * R_z(β) = R_z(α + β)`. -/
theorem rotZ_mul (α β : ℝ) : rotZ α * rotZ β = rotZ (α + β) := by
  apply Subtype.ext
  change (rotZMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
    (rotZMatrix β).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (rotZMatrix (α + β)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [submatrix_mul_equiv]
  congr 1; ext b c
  cases b <;> cases c <;>
    simp only [rotZMatrix, Matrix.mul_apply, Fintype.sum_bool, mul_zero, zero_mul, add_zero,
      zero_add, ← Complex.exp_add]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Group law `R_k(α) * R_k(β) = R_k(α + β)` for `k ∈ {y, z}`. -/
theorem rotGate_mul (k : RotAxis) (α β : ℝ) : rotGate k α * rotGate k β = rotGate k (α + β) := by
  cases k
  · exact rotY_mul α β
  · exact rotZ_mul α β

private lemma gate_not_apply (y x : Fin 1 → Bool) :
    Gate.not.1 y x = if y = (fun _ ↦ !x 0) then 1 else 0 := by
  exact Gate.ofPerm_apply _ y x

private lemma mul_gate_not_apply (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (a b : Fin 1 → Bool) : (M * Gate.not.1) a b = M a (fun _ ↦ !b 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ !b 0)]
  · rw [gate_not_apply, ite_eq_left rfl, mul_one]
  · intro z _ hz
    rw [gate_not_apply, ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma gate_not_mul_apply (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (a b : Fin 1 → Bool) : (Gate.not.1 * M) a b = M (fun _ ↦ !a 0) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ !a 0)]
  · have h1 : a = fun _ ↦ !(!a 0) := by funext i; fin_cases i; simp
    rw [gate_not_apply, ite_eq_left h1, one_mul]
  · intro z _ hz
    have hne : a ≠ fun _ ↦ !z 0 := by
      intro heq; apply hz; funext i; fin_cases i
      have := congrFun heq 0; simpa using congrArg (!·) this.symm
    rw [gate_not_apply, ite_eq_right hne, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Conjugation identity `X R_y(θ) X = R_y(-θ)`. -/
theorem not_mul_rotY_mul_not (θ : ℝ) : Gate.not * rotY θ * Gate.not = rotY (-θ) := by
  apply Subtype.ext; ext y x
  change (Gate.not.1 * (rotY θ).1 * Gate.not.1) y x = (rotY (-θ)).1 y x
  rw [mul_gate_not_apply, gate_not_mul_apply, rotY_apply, rotY_apply]
  cases y 0 <;> cases x 0 <;> simp [rotYMatrix, neg_div, Real.cos_neg, Real.sin_neg]

/-- Conjugation identity `X R_z(θ) X = R_z(-θ)`. -/
theorem not_mul_rotZ_mul_not (θ : ℝ) : Gate.not * rotZ θ * Gate.not = rotZ (-θ) := by
  apply Subtype.ext; ext y x
  change (Gate.not.1 * (rotZ θ).1 * Gate.not.1) y x = (rotZ (-θ)).1 y x
  rw [mul_gate_not_apply, gate_not_mul_apply, rotZ_apply, rotZ_apply]
  cases y 0 <;> cases x 0 <;> simp [rotZMatrix, neg_div]

/-- Conjugation identity `X R_k(θ) X = R_k(-θ)` for `k ∈ {y, z}`. -/
theorem not_mul_rotGate_mul_not (k : RotAxis) (θ : ℝ) :
    Gate.not * rotGate k θ * Gate.not = rotGate k (-θ) := by
  cases k
  · exact not_mul_rotY_mul_not θ
  · exact not_mul_rotZ_mul_not θ

/-- Top-left entry of `R_z(-2 θ)` is `exp(i θ)` (`main.tex:710, 1275`). -/
theorem rotZ_apply_false_false (θ : ℝ) :
    (rotZ (-2 * θ)).1 (fun _ ↦ false) (fun _ ↦ false) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [rotZ_apply]
  simp only [rotZMatrix]
  congr 1; push_cast; ring

/-- Top-left entry of `R_y(2 θ)` is `cos θ` (`main.tex:1115-1120`). -/
theorem rotY_apply_false_false (θ : ℝ) :
    (rotY (2 * θ)).1 (fun _ ↦ false) (fun _ ↦ false) = (Real.cos θ : ℂ) := by
  rw [rotY_apply]
  simp only [rotYMatrix]
  congr 1; ring_nf

/-- Action of `R_y(θ)` on `|0⟩`: `cos(θ/2)|0⟩ + sin(θ/2)|1⟩`. -/
theorem unitaryEquiv_rotY_ket_false (θ : ℝ) :
    unitaryEquiv (rotY θ) (ket (fun _ : Fin 1 ↦ false)) =
      (Real.cos (θ / 2) : ℂ) • ket (fun _ : Fin 1 ↦ false) +
      (Real.sin (θ / 2) : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
  ext y
  rw [fin1_fun_eq_const y]
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
  · cases y 0 <;>
      simp [rotY_apply, rotYMatrix, const_false_ne_true, const_false_ne_true.symm]
  · intro b _ hb; simp [hb]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ### Quantum multiplexors (`main.tex:452-482`) -/

/-- Splitting `(Fin (s + d) → Bool)` into top `s` control bits and bottom `d` target bits. -/
def splitAddEquiv (s d : ℕ) : (Fin (s + d) → Bool) ≃ (Fin s → Bool) × (Fin d → Bool) where
  toFun x := (fun i ↦ x (Fin.castAdd d i), fun j ↦ x (Fin.natAdd s j))
  invFun p k := Fin.addCases p.1 p.2 k
  left_inv x := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv p := by
    ext k <;> simp

/-- First component of `splitAddEquiv` reads the top `s` bits. -/
@[simp] theorem splitAddEquiv_apply_fst (s d : ℕ) (x : Fin (s + d) → Bool) (i : Fin s) :
    (splitAddEquiv s d x).1 i = x (Fin.castAdd d i) := by
  rfl

/-- Second component of `splitAddEquiv` reads the bottom `d` bits. -/
@[simp] theorem splitAddEquiv_apply_snd (s d : ℕ) (x : Fin (s + d) → Bool) (j : Fin d) :
    (splitAddEquiv s d x).2 j = x (Fin.natAdd s j) := by
  rfl

/-- Raw block-diagonal matrix of a quantum multiplexor with `s` control and `d` target qubits. -/
noncomputable def multiplexorMatrix {s d : ℕ} (U : (Fin s → Bool) → Gate d) :
    Matrix (Fin (s + d) → Bool) (Fin (s + d) → Bool) ℂ :=
  fun y x ↦
    if (splitAddEquiv s d y).1 = (splitAddEquiv s d x).1 then
      (U (splitAddEquiv s d x).1).1 (splitAddEquiv s d y).2 (splitAddEquiv s d x).2
    else 0

/-- A quantum multiplexor matrix is unitary. -/
theorem multiplexorMatrix_mem_unitaryGroup {s d : ℕ} (U : (Fin s → Bool) → Gate d) :
    multiplexorMatrix U ∈ unitaryGroup (Fin (s + d) → Bool) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext y x
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, multiplexorMatrix]
  rw [← (splitAddEquiv s d).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  by_cases htop : (splitAddEquiv s d y).1 = (splitAddEquiv s d x).1
  · have h1 : ∀ a : Fin s → Bool,
        (∑ b : Fin d → Bool,
          (if (splitAddEquiv s d y).1 = a then (U a).1 (splitAddEquiv s d y).2 b else 0) *
          star (if (splitAddEquiv s d x).1 = a then (U a).1 (splitAddEquiv s d x).2 b else 0)) =
        if a = (splitAddEquiv s d x).1 then
          ∑ b : Fin d → Bool,
            (U (splitAddEquiv s d x).1).1 (splitAddEquiv s d y).2 b *
              star ((U (splitAddEquiv s d x).1).1 (splitAddEquiv s d x).2 b)
        else 0 := by
      intro a
      by_cases ha : a = (splitAddEquiv s d x).1
      · subst ha; simp [htop]
      · have hne : (splitAddEquiv s d x).1 ≠ a := Ne.symm ha
        simp [ha, hne]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (splitAddEquiv s d x).1]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hU := congrFun (congrFun (mem_unitaryGroup_iff.mp (U (splitAddEquiv s d x).1).2)
      (splitAddEquiv s d y).2) (splitAddEquiv s d x).2
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply] at hU
    rw [hU, Matrix.one_apply, Matrix.one_apply]
    have heq : (splitAddEquiv s d y).2 = (splitAddEquiv s d x).2 ↔ y = x := by
      constructor
      · intro hbot; exact (splitAddEquiv s d).injective (Prod.ext htop hbot)
      · intro h; rw [h]
    by_cases h : y = x
    · simp [h]
    · simp [h, mt heq.mp h]
  · have hzero : ∀ a : Fin s → Bool, ∀ b : Fin d → Bool,
        (if (splitAddEquiv s d y).1 = a then (U a).1 (splitAddEquiv s d y).2 b else 0) *
        star (if (splitAddEquiv s d x).1 = a then
          (U a).1 (splitAddEquiv s d x).2 b else 0) = 0 := by
      intro a b
      by_cases ha : (splitAddEquiv s d x).1 = a
      · have hay : (splitAddEquiv s d y).1 ≠ a := fun h ↦ htop (h.trans ha.symm)
        simp [ha, hay]
      · simp [ha]
    simp_rw [hzero, Finset.sum_const_zero]
    have hne : y ≠ x := fun h ↦ htop (by rw [h])
    simp [hne]

/-- Quantum multiplexor (`main.tex:452-461`): block-diagonal unitary gate applying `U c` to the
bottom `d` target qubits conditioned on the top `s` control qubits being in basis state `c`. -/
noncomputable def multiplexor {s d : ℕ} (U : (Fin s → Bool) → Gate d) : Gate (s + d) :=
  ⟨multiplexorMatrix U, multiplexorMatrix_mem_unitaryGroup U⟩

/-- Matrix entry formula for `multiplexor`. -/
theorem multiplexor_apply {s d : ℕ} (U : (Fin s → Bool) → Gate d)
    (y x : Fin (s + d) → Bool) :
    (multiplexor U).1 y x =
      if (splitAddEquiv s d y).1 = (splitAddEquiv s d x).1 then
        (U (splitAddEquiv s d x).1).1 (splitAddEquiv s d y).2 (splitAddEquiv s d x).2
      else 0 := by
  rfl

/-- Product of two multiplexors with the same control/target split. -/
theorem multiplexor_mul {s d : ℕ} (U V : (Fin s → Bool) → Gate d) :
    multiplexor U * multiplexor V = multiplexor (fun c ↦ U c * V c) := by
  apply Subtype.ext; ext y x
  change ((multiplexor U).1 * (multiplexor V).1) y x = (multiplexor (fun c ↦ U c * V c)).1 y x
  simp only [Matrix.mul_apply, multiplexor_apply]
  rw [← (splitAddEquiv s d).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  by_cases htop : (splitAddEquiv s d y).1 = (splitAddEquiv s d x).1
  · simp only [htop, ↓reduceIte]
    have h1 : ∀ a : Fin s → Bool,
        (∑ b : Fin d → Bool,
          (if (splitAddEquiv s d x).1 = a then (U a).1 (splitAddEquiv s d y).2 b else 0) *
          (if a = (splitAddEquiv s d x).1 then
              (V (splitAddEquiv s d x).1).1 b (splitAddEquiv s d x).2 else 0)) =
        if a = (splitAddEquiv s d x).1 then
          ∑ b : Fin d → Bool,
            (U (splitAddEquiv s d x).1).1 (splitAddEquiv s d y).2 b *
              (V (splitAddEquiv s d x).1).1 b (splitAddEquiv s d x).2
        else 0 := by
      intro a
      by_cases ha : a = (splitAddEquiv s d x).1
      · subst ha; simp
      · simp [ha]
    simp_rw [h1]
    rw [Finset.sum_ite_eq' Finset.univ (splitAddEquiv s d x).1]
    simp [Matrix.mul_apply]
  · simp only [htop, ↓reduceIte]
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    by_cases ha : a = (splitAddEquiv s d x).1
    · subst ha; simp [htop]
    · simp [ha]

/-- Multiplexor-`R_k` gate (`k ∈ {y, z}`) with `s` control qubits and 1 target qubit. -/
noncomputable def muxRot (k : RotAxis) {s : ℕ} (α : (Fin s → Bool) → ℝ) : Gate (s + 1) :=
  multiplexor (fun c ↦ rotGate k (α c))

/-- Matrix entry formula for `muxRot`. -/
theorem muxRot_apply (k : RotAxis) {s : ℕ} (α : (Fin s → Bool) → ℝ)
    (y x : Fin (s + 1) → Bool) :
    (muxRot k α).1 y x =
      if (splitAddEquiv s 1 y).1 = (splitAddEquiv s 1 x).1 then
        (rotGate k (α (splitAddEquiv s 1 x).1)).1 (splitAddEquiv s 1 y).2 (splitAddEquiv s 1 x).2
      else 0 := by
  rfl

/-- Multiplexor-`R_y` gate (`main.tex:462, 629`). -/
noncomputable abbrev muxRotY {s : ℕ} (α : (Fin s → Bool) → ℝ) : Gate (s + 1) :=
  muxRot .y α

/-- Multiplexor-`R_z` gate (`main.tex:484`). -/
noncomputable abbrev muxRotZ {s : ℕ} (α : (Fin s → Bool) → ℝ) : Gate (s + 1) :=
  muxRot .z α

/-! ### Wire embeddings, elementary gate set, CNOT count, and layered circuit depth -/

/-- Single-wire embedding `Fin 1 ↪ Fin n` selecting qubit `i`. -/
def wire1 {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

@[simp] theorem wire1_apply {n : ℕ} (i : Fin n) (a : Fin 1) : wire1 i a = i := by rfl

/-- Two-wire embedding `Fin 2 ↪ Fin n` selecting distinct qubits `c` and `t`. -/
def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨fun k ↦ if k = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl⟩

@[simp] theorem wire2_apply_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := by rfl

@[simp] theorem wire2_apply_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := by rfl

/-- Three-wire embedding `Fin 3 ↪ Fin n` selecting three pairwise distinct qubits. -/
def wire3 {n : ℕ} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    Fin 3 ↪ Fin n :=
  ⟨fun k ↦ match k with | ⟨0, _⟩ => c₁ | ⟨1, _⟩ => c₂ | ⟨2, _⟩ => t, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem wire3_apply_zero {n : ℕ} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t)
    (h2t : c₂ ≠ t) : wire3 c₁ c₂ t h12 h1t h2t 0 = c₁ := by rfl

@[simp] theorem wire3_apply_one {n : ℕ} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t)
    (h2t : c₂ ≠ t) : wire3 c₁ c₂ t h12 h1t h2t 1 = c₂ := by rfl

@[simp] theorem wire3_apply_two {n : ℕ} (c₁ c₂ t : Fin n) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t)
    (h2t : c₂ ≠ t) : wire3 c₁ c₂ t h12 h1t h2t 2 = t := by rfl

/-- Place a single-qubit gate `U` on wire `i`. -/
noncomputable def placedSingle {n : ℕ} (U : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, U, wire1 i⟩

@[simp] theorem placedSingle_matrix_apply {n : ℕ} (U : Gate 1) (i : Fin n)
    (y x : Fin n → Bool) :
    (placedSingle U i).matrix.1 y x =
      if ∀ j : Fin n, j ≠ i → y j = x j then U.1 (fun _ ↦ y i) (fun _ ↦ x i) else 0 := by
  change (place (wire1 i) U).1 y x = _
  rw [place_apply]
  have hcond : (∀ j : Fin n, (¬∃ a : Fin 1, wire1 i a = j) → y j = x j) ↔
      ∀ j : Fin n, j ≠ i → y j = x j := by
    constructor
    · intro h j hji; apply h j; rintro ⟨a, ha⟩; exact hji ha.symm
    · intro h j hj; apply h j; intro hji; exact hj ⟨0, hji.symm⟩
  by_cases h2 : ∀ j : Fin n, j ≠ i → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h2)),
      ite_eq_left_of_eq_true _ _ (eq_true h2)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp h2)),
      ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Place a CNOT gate with control `c` and target `t`. -/
noncomputable def placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Place a 3-qubit Toffoli gate with controls `c₁, c₂` and target `t`. -/
noncomputable def placedToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : PlacedGate n :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h12 h1t h2t⟩

/-- Predicate characterizing elementary gates: all single-qubit unitaries and 2-qubit CNOT. -/
def IsElementaryGate : (Σ k, Gate k) → Prop
  | ⟨1, _⟩ => True
  | ⟨2, U⟩ => U = Gate.cnot
  | ⟨_, _⟩ => False

/-- The standard elementary gate set `{1-qubit unitaries, CNOT}`. -/
def elementaryGateSet : Set (Σ k, Gate k) :=
  { p | IsElementaryGate p }

/-- Number of 2-qubit CNOT gates in an elementary circuit (arity-2 gates). -/
def cnotCount {n : ℕ} (C : Circuit n) : ℕ :=
  C.countP (fun g ↦ g.arity == 2)

/-- `cnotCount` is additive under circuit concatenation. -/
@[simp] theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  exact List.countP_append

/-- `cnotCount` of an empty circuit is `0`. -/
@[simp] theorem cnotCount_nil {n : ℕ} : cnotCount ([] : Circuit n) = 0 := by
  rfl

/-- `cnotCount` of a single-qubit gate is `0`. -/
theorem cnotCount_placedSingle {n : ℕ} (U : Gate 1) (i : Fin n) :
    cnotCount [placedSingle U i] = 0 := by
  rfl

/-- `cnotCount` of a placed CNOT gate is `1`. -/
theorem cnotCount_placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    cnotCount [placedCnot c t h] = 1 := by
  rfl

/-- Prepending a single-qubit gate leaves `cnotCount` unchanged. -/
@[simp] theorem cnotCount_cons_placedSingle {n : ℕ} (U : Gate 1) (i : Fin n) (C : Circuit n) :
    cnotCount (placedSingle U i :: C) = cnotCount C := by
  have h1 := cnotCount_append [placedSingle U i] C
  rw [List.singleton_append, cnotCount_placedSingle, zero_add] at h1
  exact h1

/-- Prepending a CNOT gate increments `cnotCount` by `1`. -/
@[simp] theorem cnotCount_cons_placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) (C : Circuit n) :
    cnotCount (placedCnot c t h :: C) = cnotCount C + 1 := by
  have h1 := cnotCount_append [placedCnot c t h] C
  rw [List.singleton_append, cnotCount_placedCnot, add_comm] at h1
  exact h1

/-- A placed single-qubit gate belongs to `elementaryGateSet`. -/
@[simp] theorem mem_elementaryGateSet_placedSingle {n : ℕ} (U : Gate 1) (i : Fin n) :
    (⟨(placedSingle U i).arity, (placedSingle U i).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  trivial

/-- A placed CNOT gate belongs to `elementaryGateSet`. -/
@[simp] theorem mem_elementaryGateSet_placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (⟨(placedCnot c t h).arity, (placedCnot c t h).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet := by
  rfl

/-- `elementaryGateSet` is closed under unitary inversion. -/
theorem mem_elementaryGateSet_inv {k : ℕ} {U : Gate k}
    (h : (⟨k, U⟩ : Σ m, Gate m) ∈ elementaryGateSet) :
    (⟨k, U⁻¹⟩ : Σ m, Gate m) ∈ elementaryGateSet := by
  change IsElementaryGate ⟨k, U⟩ at h
  change IsElementaryGate ⟨k, U⁻¹⟩
  match k with
  | 1 => trivial
  | 2 =>
    change U = Gate.cnot at h
    subst h
    have hsq : Gate.cnot * Gate.cnot = 1 := by
      let f : (Fin 2 → Bool) → Fin 2 → Bool := fun z ↦ Function.update z 1 (z 1 ^^ z 0)
      have hf : Function.Involutive f := fun z ↦ by funext i; fin_cases i <;> simp [f]
      apply Subtype.ext; ext y x
      change ((Gate.ofPerm (hf.toPerm f)).1 * (Gate.ofPerm (hf.toPerm f)).1) y x =
        (1 : Matrix _ _ ℂ) y x
      rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
      · rw [Gate.ofPerm_apply, Gate.ofPerm_apply]
        have h1 : f x = hf.toPerm f x := rfl
        have h2 : hf.toPerm f (hf.toPerm f x) = x := hf x
        rw [h1, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, h2, Matrix.one_apply]
      · intro z _ hz
        rw [Gate.ofPerm_apply, Gate.ofPerm_apply]
        have hne : z ≠ hf.toPerm f x := hz
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact inv_eq_of_mul_eq_one_right hsq
  | 0 => exact h
  | _ + 3 => exact h

/-- `place` is functorial with respect to composition of wire embeddings. -/
theorem place_trans {a b c : ℕ} (A : Fin a ↪ Fin b) (B : Fin b ↪ Fin c) (U : Gate a) :
    place B (place A U) = place (A.trans B) U := by
  apply Subtype.ext; ext y x
  rw [place_apply, place_apply, place_apply]
  split_ifs with hB hA hAB hAB2 hAB3
  · rfl
  · exfalso; apply hAB; intro j hj
    by_cases hBj : ∃ i : Fin b, B i = j
    · rcases hBj with ⟨i, rfl⟩
      exact hA i fun ⟨k, hk⟩ ↦ hj ⟨k, congrArg B hk⟩
    · exact hB j hBj
  · exfalso; apply hA; intro j hj
    exact hAB2 (B j) fun ⟨k, hk⟩ ↦ hj ⟨k, B.injective hk⟩
  · rfl
  · exfalso; apply hB; intro j hj
    exact hAB3 j fun ⟨k, hk⟩ ↦ hj ⟨A k, hk⟩
  · rfl

/-- Placing along the identity embedding is the identity. -/
@[simp] theorem place_refl {n : ℕ} (U : Gate n) :
    place (Function.Embedding.refl (Fin n)) U = U := by
  apply Subtype.ext; ext y x
  rw [place_apply]
  have hall : ∀ j : Fin n, (¬∃ i : Fin n, Function.Embedding.refl (Fin n) i = j) → y j = x j :=
    fun j hj ↦ absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
  rfl

/-- `placedSingle` belongs to `elementaryGateSet`. -/
theorem isOver_elementary_placedSingle {n : ℕ} (U : Gate 1) (i : Fin n) :
    Circuit.IsOver elementaryGateSet [placedSingle U i] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  trivial

/-- `placedCnot` belongs to `elementaryGateSet`. -/
theorem isOver_elementary_placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Circuit.IsOver elementaryGateSet [placedCnot c t h] := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  rfl

/-- `Circuit.IsOver` is closed under concatenation. -/
theorem isOver_append {n : ℕ} {B : Set (Σ k, Gate k)} {C D : Circuit n}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C ++ D).IsOver B := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

/-- Reindex the wires of a circuit along an embedding `A : Fin k ↪ Fin n`. -/
def reindexCircuit {k n : ℕ} (A : Fin k ↪ Fin n) (C : Circuit k) : Circuit n :=
  C.map (fun g ↦ ⟨g.arity, g.gate, g.wires.trans A⟩)

/-- Reindexing preserves circuit length. -/
@[simp] theorem length_reindexCircuit {k n : ℕ} (A : Fin k ↪ Fin n) (C : Circuit k) :
    (reindexCircuit A C).length = C.length := by
  exact List.length_map _

/-- Reindexing preserves CNOT count. -/
@[simp] theorem cnotCount_reindexCircuit {k n : ℕ} (A : Fin k ↪ Fin n) (C : Circuit k) :
    cnotCount (reindexCircuit A C) = cnotCount C := by
  unfold cnotCount reindexCircuit
  rw [List.countP_map]
  rfl

/-- Reindexing preserves gate-set membership. -/
theorem isOver_reindexCircuit {k n : ℕ} {B : Set (Σ m, Gate m)} (A : Fin k ↪ Fin n)
    {C : Circuit k} (hC : C.IsOver B) : (reindexCircuit A C).IsOver B := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact hC g₀ hg₀

/-- Reindexing commutes with `place` on circuit matrices. -/
theorem matrix_reindexCircuit {k n : ℕ} (A : Fin k ↪ Fin n) (C : Circuit k) :
    (reindexCircuit A C).matrix = place A C.matrix := by
  induction C with
  | nil => simp [reindexCircuit]
  | cons g C ih =>
    simp only [reindexCircuit, List.map_cons, Circuit.matrix_cons, map_mul, ← ih]
    congr 1
    apply Subtype.ext; ext y x
    change (place (g.wires.trans A) g.gate).1 y x = (place A (place g.wires g.gate)).1 y x
    rw [place_apply, place_apply, place_apply]
    split_ifs with hAll hA hW hA2 hW2
    · rfl
    · exfalso; apply hW; intro j hj
      exact hAll (A j) fun ⟨a, ha⟩ ↦ hj ⟨a, A.injective ha⟩
    · exfalso; apply hA; intro j hj
      exact hAll j fun ⟨a, ha⟩ ↦ hj ⟨g.wires a, ha⟩
    · exfalso; apply hAll; intro j hj
      by_cases hAj : ∃ i : Fin k, A i = j
      · rcases hAj with ⟨i, rfl⟩
        exact hW2 i fun ⟨a, ha⟩ ↦ hj ⟨a, congrArg A ha⟩
      · exact hA2 j hAj
    · rfl
    · rfl

/-- Two placed gates act on disjoint sets of qubits. -/
def WiresDisjoint {n : ℕ} (g₁ g₂ : PlacedGate n) : Prop :=
  ∀ i j, g₁.wires i ≠ g₂.wires j

/-- A parallel layer of gates acting on pairwise disjoint wires. -/
def IsParallelLayer {n : ℕ} (L : List (PlacedGate n)) : Prop :=
  L.Pairwise WiresDisjoint

/-- A layered quantum circuit of width `n` and explicit parallel depth `layers.length`. -/
@[ext] structure LayeredCircuit (n : ℕ) where
  /-- Sequence of parallel layers executed in order. -/
  layers : List (List (PlacedGate n))
  /-- Every layer consists of gates on pairwise disjoint wires. -/
  valid : ∀ L ∈ layers, IsParallelLayer L

namespace LayeredCircuit

/-- Parallel depth of a layered quantum circuit. -/
def depth {n : ℕ} (LC : LayeredCircuit n) : ℕ :=
  LC.layers.length

/-- Underlying sequential quantum circuit obtained by flattening all parallel layers. -/
def toCircuit {n : ℕ} (LC : LayeredCircuit n) : Circuit n :=
  LC.layers.flatten

/-- A layered circuit uses gates from `B` if its flattened circuit does. -/
def IsOver {n : ℕ} (B : Set (Σ k, Gate k)) (LC : LayeredCircuit n) : Prop :=
  LC.toCircuit.IsOver B

/-- Every sequential circuit defines a valid layered circuit of depth `C.length`. -/
def ofSequential {n : ℕ} (C : Circuit n) : LayeredCircuit n where
  layers := C.map (fun g ↦ [g])
  valid L hL := by
    rcases List.mem_map.mp hL with ⟨g, _, rfl⟩
    exact List.pairwise_singleton _ _

/-- The depth of `ofSequential C` equals `C.length`. -/
@[simp] theorem depth_ofSequential {n : ℕ} (C : Circuit n) :
    (ofSequential C).depth = C.length := by
  exact List.length_map _

/-- Flattening `ofSequential C` recovers `C`. -/
@[simp] theorem toCircuit_ofSequential {n : ℕ} (C : Circuit n) :
    (ofSequential C).toCircuit = C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    simpa only [ofSequential, toCircuit, List.map_cons, List.flatten_cons, List.singleton_append]
      using congrArg (List.cons g) ih

/-- Sequential composition of two layered circuits. -/
def append {n : ℕ} (LC₁ LC₂ : LayeredCircuit n) : LayeredCircuit n where
  layers := LC₁.layers ++ LC₂.layers
  valid L hL := by
    rcases List.mem_append.mp hL with h | h
    · exact LC₁.valid L h
    · exact LC₂.valid L h

/-- Depth is additive under layered circuit composition. -/
@[simp] theorem depth_append {n : ℕ} (LC₁ LC₂ : LayeredCircuit n) :
    (LC₁.append LC₂).depth = LC₁.depth + LC₂.depth := by
  exact List.length_append

/-- Flattening distributes over layered circuit composition. -/
@[simp] theorem toCircuit_append {n : ℕ} (LC₁ LC₂ : LayeredCircuit n) :
    (LC₁.append LC₂).toCircuit = LC₁.toCircuit ++ LC₂.toCircuit := by
  exact List.flatten_append

end LayeredCircuit

/-! ### Action of placed CNOT, NOT, Hadamard, phase, and Toffoli gates -/

/-- Exact matrix entry of `placedCnot c t h`. -/
theorem placedCnot_matrix_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (y x : Fin n → Bool) :
    (placedCnot c t h).matrix.1 y x =
      if y = Function.update x t (x t ^^ x c) then 1 else 0 := by
  let f : (Fin 2 → Bool) → Fin 2 → Bool := fun z ↦ Function.update z 1 (z 1 ^^ z 0)
  have hf : Function.Involutive f := fun z ↦ by funext i; fin_cases i <;> simp [f, Function.update]
  have h1 := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire2 c t h) x
  have h2 := congrArg (fun ψ : Qubits n ↦ ψ.ofLp y) h1
  simp only [PlacedGate.eval_ket_apply, ket_apply] at h2
  have hmat : (placedCnot c t h).matrix =
      (PlacedGate.mk 2 (Gate.ofPerm (hf.toPerm f)) (wire2 c t h)).matrix := rfl
  rw [hmat]
  change (PlacedGate.mk 2 (Gate.ofPerm (hf.toPerm f)) (wire2 c t h)).matrix.1 y x = _
  rw [h2]
  congr 2
  funext j
  by_cases hjc : j = c
  · subst hjc
    have hwire := splitEquiv_symm_apply_wire (wire2 j t h) ((hf.toPerm f) (x ∘ wire2 j t h))
      (splitEquiv (wire2 j t h) x).2 0
    simpa [f, Function.update, h] using hwire
  · by_cases hjt : j = t
    · subst hjt
      have hwire := splitEquiv_symm_apply_wire (wire2 c j h) ((hf.toPerm f) (x ∘ wire2 c j h))
        (splitEquiv (wire2 c j h) x).2 1
      simpa [f, Function.update] using hwire
    · have hnot : ¬∃ i : Fin 2, wire2 c t h i = j := by
        rintro ⟨i, hi⟩; fin_cases i
        · exact hjc (by simpa using hi.symm)
        · exact hjt (by simpa using hi.symm)
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
      simp [Function.update, hjt]

/-- Action of `placedCnot c t h` on a computational basis ket `|x⟩`. -/
theorem placedCnot_eval_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placedCnot c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, placedCnot_matrix_apply, ket_apply]

/-- `placedCnot c t h` is an involution. -/
theorem placedCnot_mul_self {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placedCnot c t h).matrix * (placedCnot c t h).matrix = 1 := by
  apply Subtype.ext; ext y x
  change ((placedCnot c t h).matrix.1 * (placedCnot c t h).matrix.1) y x = (1 : Matrix _ _ ℂ) y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x t (x t ^^ x c))]
  · rw [placedCnot_matrix_apply, placedCnot_matrix_apply, ite_eq_left rfl, mul_one]
    have hinv : Function.update (Function.update x t (x t ^^ x c)) t
        ((Function.update x t (x t ^^ x c)) t ^^ (Function.update x t (x t ^^ x c)) c) = x := by
      funext j
      by_cases hjt : j = t
      · subst hjt; simp [Function.update, h]
      · simp [Function.update, hjt]
    rw [hinv, Matrix.one_apply]
  · intro z _ hz
    rw [placedCnot_matrix_apply c t h z x, ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Two CNOT gates sharing the same target wire commute. -/
theorem placedCnot_comm_same_target {n : ℕ} (c₁ c₂ t : Fin n) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) :
    (placedCnot c₁ t h1).matrix * (placedCnot c₂ t h2).matrix =
      (placedCnot c₂ t h2).matrix * (placedCnot c₁ t h1).matrix := by
  apply Subtype.ext; ext y x
  change ((placedCnot c₁ t h1).matrix.1 * (placedCnot c₂ t h2).matrix.1) y x =
    ((placedCnot c₂ t h2).matrix.1 * (placedCnot c₁ t h1).matrix.1) y x
  have step : ∀ (a b : Fin n) (ha : a ≠ t) (hb : b ≠ t),
      ((placedCnot a t ha).matrix.1 * (placedCnot b t hb).matrix.1) y x =
      if y = Function.update x t ((x t ^^ x b) ^^ x a) then 1 else 0 := by
    intro a b ha hb
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x t (x t ^^ x b))]
    · rw [placedCnot_matrix_apply, placedCnot_matrix_apply, ite_eq_left rfl, mul_one]
      have hupd : Function.update (Function.update x t (x t ^^ x b)) t
          ((Function.update x t (x t ^^ x b)) t ^^ (Function.update x t (x t ^^ x b)) a) =
          Function.update x t ((x t ^^ x b) ^^ x a) := by
        funext j
        by_cases hjt : j = t
        · subst hjt; simp [Function.update, ha]
        · simp [Function.update, hjt]
      rw [hupd]
    · intro z _ hz
      rw [placedCnot_matrix_apply b t hb z x, ite_eq_right hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [step c₁ c₂ h1 h2, step c₂ c₁ h2 h1]
  have hxor : ((x t ^^ x c₂) ^^ x c₁) = ((x t ^^ x c₁) ^^ x c₂) := by
    cases x t <;> cases x c₁ <;> cases x c₂ <;> rfl
  rw [hxor]

/-- Action of `placedSingle (phaseGate φ) i` on a computational basis ket `|x⟩`. -/
theorem placedSingle_phaseGate_eval_ket {n : ℕ} (φ : ℝ) (i : Fin n) (x : Fin n → Bool) :
    (placedSingle (phaseGate φ) i).eval (ket x) =
      (if x i then Complex.exp (Complex.I * (φ : ℂ)) else 1) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placedSingle_matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ ↦ rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, phaseGate_apply]
    cases y i <;> simp [phaseMatrix]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx), mul_zero]
    by_cases hoff : ∀ j : Fin n, j ≠ i → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), phaseGate_apply]
      have hne : y i ≠ x i := by
        intro heq; apply hyx; funext j
        by_cases hji : j = i
        · subst hji; exact heq
        · exact hoff j hji
      cases hyi : y i <;> cases hxi : x i <;> simp_all [phaseMatrix]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]

/-- Action of `placedSingle (rotZ θ) i` on a computational basis ket `|x⟩`. -/
theorem placedSingle_rotZ_eval_ket {n : ℕ} (θ : ℝ) (i : Fin n) (x : Fin n → Bool) :
    (placedSingle (rotZ θ) i).eval (ket x) =
      (if x i then Complex.exp (Complex.I * (θ / 2 : ℝ))
        else Complex.exp (-Complex.I * (θ / 2 : ℝ))) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, placedSingle_matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun _ _ ↦ rfl)),
      ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, rotZ_apply]
    cases y i <;> simp [rotZMatrix]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx), mul_zero]
    by_cases hoff : ∀ j : Fin n, j ≠ i → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), rotZ_apply]
      have hne : y i ≠ x i := by
        intro heq; apply hyx; funext j
        by_cases hji : j = i
        · subst hji; exact heq
        · exact hoff j hji
      cases hyi : y i <;> cases hxi : x i <;> simp_all [rotZMatrix]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]

/-- Matrix of `placedToffoli` equals `place (wire3 ...) Gate.toffoli`. -/
@[simp] theorem placedToffoli_matrix {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (placedToffoli c₁ c₂ t h12 h1t h2t).matrix =
      place (wire3 c₁ c₂ t h12 h1t h2t) Gate.toffoli := by
  rfl

/-- Action of `placedSingle Gate.not i` on a computational basis ket `|x⟩`. -/
theorem placedSingle_not_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placedSingle Gate.not i).eval (ket x) = ket (Function.update x i (!x i)) := by
  let f : (Fin 1 → Bool) → Fin 1 → Bool := fun z _ ↦ !z 0
  have hf : Function.Involutive f := fun z ↦ by funext a; fin_cases a; simp [f]
  have h1 := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire1 i) x
  change (PlacedGate.mk 1 (Gate.ofPerm (hf.toPerm f)) (wire1 i)).eval (ket x) = _
  rw [h1]
  congr 1; funext j
  by_cases hji : j = i
  · subst hji
    have hwire := splitEquiv_symm_apply_wire (wire1 j) ((hf.toPerm f) (x ∘ wire1 j))
      (splitEquiv (wire1 j) x).2 0
    simpa [f, Function.update] using hwire
  · have hnot : ¬∃ a : Fin 1, wire1 i a = j := by
      rintro ⟨a, ha⟩; exact hji (by simpa using ha.symm)
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
    simp [Function.update, hji]

/-- Action of `placedSingle Gate.hadamard i` on a computational basis ket `|x⟩`. -/
theorem placedSingle_hadamard_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placedSingle Gate.hadamard i).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x i false) +
          (if x i then (-1 : ℂ) else 1) • ket (Function.update x i true)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, placedSingle_matrix_apply, PiLp.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, ket_apply, ket_apply, smul_eq_mul, smul_eq_mul]
  by_cases hoff : ∀ j : Fin n, j ≠ i → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), Gate.hadamard_apply]
    have hy_cases : y = Function.update x i (y i) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [Function.update]
      · rw [Function.update_of_ne hji]; exact hoff j hji
    have hneq : Function.update x i false ≠ Function.update x i true := by
      intro h; have := congrFun h i; simp at this
    cases hyi : y i
    · have hyf : y = Function.update x i false := by rw [hy_cases, hyi]
      have hnt : y ≠ Function.update x i true := by rw [hyf]; exact hneq
      rw [ite_eq_left_of_eq_true _ _ (eq_true hyf), ite_eq_right_of_eq_false _ _ (eq_false hnt)]
      simp
    · have hyt : y = Function.update x i true := by rw [hy_cases, hyi]
      have hnf : y ≠ Function.update x i false := by rw [hyt]; exact hneq.symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), ite_eq_left_of_eq_true _ _ (eq_true hyt)]
      cases x i <;> simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
    have hnf : y ≠ Function.update x i false := by
      intro hyf; apply hoff; intro j hji; rw [hyf, Function.update_of_ne hji]
    have hnt : y ≠ Function.update x i true := by
      intro hyt; apply hoff; intro j hji; rw [hyt, Function.update_of_ne hji]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnf), ite_eq_right_of_eq_false _ _ (eq_false hnt)]
    simp

/-- Action of `placedToffoli` on a computational basis ket `|x⟩`. -/
theorem placedToffoli_eval_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin n → Bool) :
    (placedToffoli c₁ c₂ t h12 h1t h2t).eval (ket x) =
      ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  let f : (Fin 3 → Bool) → Fin 3 → Bool := fun z ↦ Function.update z 2 (z 2 ^^ (z 0 && z 1))
  have hf : Function.Involutive f := fun z ↦ by funext i; fin_cases i <;> simp [f, Function.update]
  have h1 := PlacedGate.eval_ofPerm_ket (hf.toPerm f) (wire3 c₁ c₂ t h12 h1t h2t) x
  change (PlacedGate.mk 3 (Gate.ofPerm (hf.toPerm f)) (wire3 c₁ c₂ t h12 h1t h2t)).eval (ket x) = _
  rw [h1]
  congr 1; funext j
  by_cases hj1 : j = c₁
  · subst hj1
    have hwire := splitEquiv_symm_apply_wire (wire3 j c₂ t h12 h1t h2t)
      ((hf.toPerm f) (x ∘ wire3 j c₂ t h12 h1t h2t))
      (splitEquiv (wire3 j c₂ t h12 h1t h2t) x).2 0
    simpa [f, Function.update, h1t] using hwire
  · by_cases hj2 : j = c₂
    · subst hj2
      have hwire := splitEquiv_symm_apply_wire (wire3 c₁ j t h12 h1t h2t)
        ((hf.toPerm f) (x ∘ wire3 c₁ j t h12 h1t h2t))
        (splitEquiv (wire3 c₁ j t h12 h1t h2t) x).2 1
      simpa [f, Function.update, h2t] using hwire
    · by_cases hjt : j = t
      · subst hjt
        have hwire := splitEquiv_symm_apply_wire (wire3 c₁ c₂ j h12 h1t h2t)
          ((hf.toPerm f) (x ∘ wire3 c₁ c₂ j h12 h1t h2t))
          (splitEquiv (wire3 c₁ c₂ j h12 h1t h2t) x).2 2
        simpa [f, Function.update] using hwire
      · have hnot : ¬∃ a : Fin 3, wire3 c₁ c₂ t h12 h1t h2t a = j := by
          rintro ⟨a, ha⟩; fin_cases a
          · exact hj1 (by simpa using ha.symm)
          · exact hj2 (by simpa using ha.symm)
          · exact hjt (by simpa using ha.symm)
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
        simp [Function.update, hjt]

/-! ### Lemma 1: Decomposition and synthesis of multiplexor rotation gates (`main.tex:484-519`) -/

/-- Embedding `Fin (s + 1) ↪ Fin (s + 2)` skipping the top control qubit `0`. -/
def dropZeroEmb (s : ℕ) : Fin (s + 1) ↪ Fin (s + 2) :=
  ⟨Fin.succ, Fin.succ_injective _⟩

/-- In a register of size `s + 2`, wire `0` is distinct from the target wire `Fin.last (s + 1)`. -/
theorem zero_ne_last_succ (s : ℕ) : (0 : Fin (s + 2)) ≠ Fin.last (s + 1) := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma place_dropZeroEmb_muxRot_apply (k : RotAxis) (s : ℕ)
    (β : (Fin s → Bool) → ℝ) (y x : Fin (s + 2) → Bool) :
    (place (dropZeroEmb s) (muxRot k β)).1 y x =
      if y 0 = x 0 ∧ (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc) then
        (rotGate k (β (fun i : Fin s ↦ x i.succ.castSucc))).1
          (fun _ ↦ y (Fin.last (s + 1))) (fun _ ↦ x (Fin.last (s + 1)))
      else 0 := by
  rw [place_apply, muxRot_apply]
  have hcond : (∀ j : Fin (s + 2), (¬∃ i : Fin (s + 1), dropZeroEmb s i = j) → y j = x j) ↔
      y 0 = x 0 := by
    constructor
    · intro h; apply h 0; rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
    · intro h0 j; refine Fin.cases (fun _ ↦ h0) (fun i hj ↦ absurd ⟨i, rfl⟩ hj) j
  have htop : (splitAddEquiv s 1 (y ∘ dropZeroEmb s)).1 =
      (splitAddEquiv s 1 (x ∘ dropZeroEmb s)).1 ↔
      (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc) := Iff.rfl
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h0))]
    by_cases ht : (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (htop.mpr ht)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, ht⟩)]
      have hyb : (splitAddEquiv s 1 (y ∘ dropZeroEmb s)).2 = fun _ ↦ y (Fin.last (s + 1)) := by
        funext i; fin_cases i; rfl
      have hxb : (splitAddEquiv s 1 (x ∘ dropZeroEmb s)).2 = fun _ ↦ x (Fin.last (s + 1)) := by
        funext i; fin_cases i; rfl
      rw [hyb, hxb]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt htop.mp ht)),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ ht h.2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp h0)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h0 h.1))]

private lemma splitAdd_cons_eq (s : ℕ) (x : Fin (s + 2) → Bool) :
    (splitAddEquiv (s + 1) 1 x).1 = Fin.cons (x 0) (fun i : Fin s ↦ x i.succ.castSucc) := by
  funext i; refine Fin.cases rfl (fun _ ↦ rfl) i

private lemma place_dropZeroEmb_muxRot_eq (k : RotAxis) (s : ℕ) (β : (Fin s → Bool) → ℝ) :
    place (dropZeroEmb s) (muxRot k β) =
      muxRot k (fun c : Fin (s + 1) → Bool ↦ β (c ∘ Fin.succ)) := by
  apply Subtype.ext; ext y x
  rw [place_dropZeroEmb_muxRot_apply, muxRot_apply]
  have htop_iff : (y 0 = x 0 ∧
      (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc)) ↔
      (splitAddEquiv (s + 1) 1 y).1 = (splitAddEquiv (s + 1) 1 x).1 := by
    rw [splitAdd_cons_eq, splitAdd_cons_eq]
    constructor
    · rintro ⟨h0, hm⟩; rw [h0, hm]
    · intro h
      exact ⟨by simpa using congrFun h 0, funext fun i ↦ by simpa using congrFun h i.succ⟩
  have hsucc : (splitAddEquiv (s + 1) 1 x).1 ∘ Fin.succ = fun i : Fin s ↦ x i.succ.castSucc :=
    funext fun _ ↦ rfl
  have hyb : (splitAddEquiv (s + 1) 1 y).2 = fun _ ↦ y (Fin.last (s + 1)) := by
    funext i; fin_cases i; rfl
  have hxb : (splitAddEquiv (s + 1) 1 x).2 = fun _ ↦ x (Fin.last (s + 1)) := by
    funext i; fin_cases i; rfl
  by_cases hcond : y 0 = x 0 ∧
      (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true (htop_iff.mp hcond)), hsucc, hyb, hxb]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      ite_eq_right_of_eq_false _ _ (eq_false (mt htop_iff.mpr hcond))]

private lemma cnot0_conj_muxRot (k : RotAxis) (s : ℕ) (β : (Fin s → Bool) → ℝ) :
    let cnot0 := (placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)).matrix
    cnot0 * place (dropZeroEmb s) (muxRot k β) * cnot0 =
      muxRot k (fun c : Fin (s + 1) → Bool ↦
        if c 0 then -β (c ∘ Fin.succ) else β (c ∘ Fin.succ)) := by
  intro cnot0
  have hlast_ne : ∀ (z : Fin (s + 2) → Bool) (b : Bool),
      (Function.update z (Fin.last (s + 1)) b) 0 = z 0 :=
    fun z b ↦ Function.update_of_ne (zero_ne_last_succ s) b z
  have hmid_ne : ∀ (z : Fin (s + 2) → Bool) (b : Bool) (i : Fin s),
      (Function.update z (Fin.last (s + 1)) b) i.succ.castSucc = z i.succ.castSucc := by
    intro z b i
    apply Function.update_of_ne
    intro h; have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv; omega
  apply Subtype.ext; ext y x
  have hR : ∀ (M : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (a b : Fin (s + 2) → Bool),
      (M * cnot0.1) a b =
        M a (Function.update b (Fin.last (s + 1)) (b (Fin.last (s + 1)) ^^ b 0)) := by
    intro M a b
    rw [Matrix.mul_apply,
      Finset.sum_eq_single (Function.update b (Fin.last (s + 1)) (b (Fin.last (s + 1)) ^^ b 0))]
    · rw [placedCnot_matrix_apply, ite_eq_left rfl, mul_one]
    · intro z _ hz; rw [placedCnot_matrix_apply, ite_eq_right hz, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hL : ∀ (M : Matrix (Fin (s + 2) → Bool) (Fin (s + 2) → Bool) ℂ) (a b : Fin (s + 2) → Bool),
      (cnot0.1 * M) a b =
        M (Function.update a (Fin.last (s + 1)) (a (Fin.last (s + 1)) ^^ a 0)) b := by
    intro M a b
    rw [Matrix.mul_apply,
      Finset.sum_eq_single (Function.update a (Fin.last (s + 1)) (a (Fin.last (s + 1)) ^^ a 0))]
    · have hinv : a = Function.update
          (Function.update a (Fin.last (s + 1)) (a (Fin.last (s + 1)) ^^ a 0))
          (Fin.last (s + 1))
          ((Function.update a (Fin.last (s + 1))
              (a (Fin.last (s + 1)) ^^ a 0)) (Fin.last (s + 1)) ^^
            (Function.update a (Fin.last (s + 1)) (a (Fin.last (s + 1)) ^^ a 0)) 0) := by
        funext j
        by_cases hj : j = Fin.last (s + 1)
        · subst hj; simp [Function.update]
        · simp [Function.update, hj]
      rw [placedCnot_matrix_apply, ite_eq_left hinv, one_mul]
    · intro z _ hz
      have hne : a ≠ Function.update z (Fin.last (s + 1)) (z (Fin.last (s + 1)) ^^ z 0) := by
        intro heq; apply hz; rw [heq]; funext j
        by_cases hj : j = Fin.last (s + 1)
        · subst hj; simp [Function.update]
        · simp [Function.update, hj]
      rw [placedCnot_matrix_apply, ite_eq_right hne, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change (cnot0.1 * (place (dropZeroEmb s) (muxRot k β)).1 * cnot0.1) y x = _
  rw [hR, hL, place_dropZeroEmb_muxRot_apply, muxRot_apply]
  simp only [hlast_ne, hmid_ne, Function.update_self]
  have htop_iff : (y 0 = x 0 ∧
      (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc)) ↔
      (splitAddEquiv (s + 1) 1 y).1 = (splitAddEquiv (s + 1) 1 x).1 := by
    rw [splitAdd_cons_eq, splitAdd_cons_eq]
    constructor
    · rintro ⟨h0, hm⟩; rw [h0, hm]
    · intro h
      exact ⟨by simpa using congrFun h 0, funext fun i ↦ by simpa using congrFun h i.succ⟩
  have hsucc : (splitAddEquiv (s + 1) 1 x).1 ∘ Fin.succ = fun i : Fin s ↦ x i.succ.castSucc :=
    funext fun _ ↦ rfl
  have hzero : (splitAddEquiv (s + 1) 1 x).1 0 = x 0 := rfl
  have hyb : (splitAddEquiv (s + 1) 1 y).2 = fun _ ↦ y (Fin.last (s + 1)) := by
    funext i; fin_cases i; rfl
  have hxb : (splitAddEquiv (s + 1) 1 x).2 = fun _ ↦ x (Fin.last (s + 1)) := by
    funext i; fin_cases i; rfl
  by_cases hcond : y 0 = x 0 ∧
      (fun i : Fin s ↦ y i.succ.castSucc) = (fun i : Fin s ↦ x i.succ.castSucc)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
      ite_eq_left_of_eq_true _ _ (eq_true (htop_iff.mp hcond)), hzero, hsucc, hyb, hxb]
    rcases hcond with ⟨h0, _⟩
    cases hx0 : x 0
    · simp [h0, hx0]
    · have hy0 : y 0 = true := h0.trans hx0
      simp only [hy0, Bool.xor_true, ↓reduceIte]
      have hnot := congrFun (congrFun (congrArg Subtype.val
        (not_mul_rotGate_mul_not k (β (fun i : Fin s ↦ x i.succ.castSucc))))
        (fun _ ↦ y (Fin.last (s + 1)))) (fun _ ↦ x (Fin.last (s + 1)))
      rw [← hnot]
      change _ = (Gate.not.1 * (rotGate k (β (fun i : Fin s ↦ x i.succ.castSucc))).1 * Gate.not.1)
        (fun _ ↦ y (Fin.last (s + 1))) (fun _ ↦ x (Fin.last (s + 1)))
      rw [mul_gate_not_apply, gate_not_mul_apply]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      ite_eq_right_of_eq_false _ _ (eq_false (mt htop_iff.mpr hcond))]

/-- **Lemma 1 (Step decomposition)** (`\label{lemma1}`, `main.tex:484-516`):
An `(s + 2)`-qubit multiplexor-`R_k` (`k ∈ {y, z}`) decomposes into two `(s + 1)`-qubit
multiplexor-`R_k` gates and two CNOT gates controlled on qubit `0`. -/
theorem lemma1_muxRot_decomp (k : RotAxis) (s : ℕ) (α : (Fin (s + 1) → Bool) → ℝ) :
    let β₁ : (Fin s → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) + α (Fin.cons true c)) / 2
    let β₂ : (Fin s → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) - α (Fin.cons true c)) / 2
    let cnot0 := (placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)).matrix
    muxRot k α =
      cnot0 * place (dropZeroEmb s) (muxRot k β₂) * cnot0 *
        place (dropZeroEmb s) (muxRot k β₁) := by
  intro β₁ β₂ cnot0
  rw [cnot0_conj_muxRot k s β₂, place_dropZeroEmb_muxRot_eq k s β₁,
    muxRot, muxRot, muxRot, multiplexor_mul]
  congr 1; funext c
  rw [rotGate_mul]; congr 1
  have hc : c = Fin.cons (c 0) (c ∘ Fin.succ) := by
    funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  conv_lhs => rw [hc]
  cases c 0 <;> simp [β₁, β₂] <;> ring

/-- Symmetric (reversed-order) decomposition of a multiplexor-`R_k` gate, used for Gray-code
CNOT cancellation in Lemma 1. -/
theorem lemma1_muxRot_decomp_rev (k : RotAxis) (s : ℕ) (α : (Fin (s + 1) → Bool) → ℝ) :
    let β₁ : (Fin s → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) + α (Fin.cons true c)) / 2
    let β₂ : (Fin s → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) - α (Fin.cons true c)) / 2
    let cnot0 := (placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)).matrix
    muxRot k α =
      place (dropZeroEmb s) (muxRot k β₁) * cnot0 *
        place (dropZeroEmb s) (muxRot k β₂) * cnot0 := by
  intro β₁ β₂ cnot0
  have hcomm : ∀ (U V : (Fin (s + 1) → Bool) → ℝ),
      muxRot k U * muxRot k V = muxRot k V * muxRot k U := by
    intro U V
    simp only [muxRot, multiplexor_mul]
    congr 1; funext c
    rw [rotGate_mul, rotGate_mul, add_comm]
  calc
    muxRot k α = (cnot0 * place (dropZeroEmb s) (muxRot k β₂) * cnot0) *
        place (dropZeroEmb s) (muxRot k β₁) := lemma1_muxRot_decomp k s α
    _ = place (dropZeroEmb s) (muxRot k β₁) *
        (cnot0 * place (dropZeroEmb s) (muxRot k β₂) * cnot0) := by
          rw [cnot0_conj_muxRot k s β₂, place_dropZeroEmb_muxRot_eq k s β₁, hcomm]
    _ = place (dropZeroEmb s) (muxRot k β₁) * cnot0 *
        place (dropZeroEmb s) (muxRot k β₂) * cnot0 := by
          simp only [mul_assoc]

private lemma muxRot_gray_synthesis (k : RotAxis) (s : ℕ) :
    ∀ α : (Fin (s + 1) → Bool) → ℝ,
      let cnot0 := placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)
      (∃ W : Circuit (s + 2),
        W.IsOver elementaryGateSet ∧
        W.length = 2 ^ (s + 2) - 1 ∧
        cnotCount W = 2 ^ (s + 1) - 1 ∧
        Circuit.matrix (W ++ [cnot0]) = muxRot k α) ∧
      (∃ W : Circuit (s + 2),
        W.IsOver elementaryGateSet ∧
        W.length = 2 ^ (s + 2) - 1 ∧
        cnotCount W = 2 ^ (s + 1) - 1 ∧
        Circuit.matrix (cnot0 :: W) = muxRot k α) := by
  induction s with
  | zero =>
    intro α; dsimp only
    let β₁ : (Fin 0 → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) + α (Fin.cons true c)) / 2
    let β₂ : (Fin 0 → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) - α (Fin.cons true c)) / 2
    let cnot0 := placedCnot (0 : Fin 2) (Fin.last 1) (zero_ne_last_succ 0)
    let r1 : PlacedGate 2 := placedSingle (rotGate k (β₁ Fin.elim0)) (Fin.last 1)
    let r2 : PlacedGate 2 := placedSingle (rotGate k (β₂ Fin.elim0)) (Fin.last 1)
    have hr_eq : ∀ (β : (Fin 0 → Bool) → ℝ),
        (placedSingle (rotGate k (β Fin.elim0)) (Fin.last 1)).matrix =
          place (dropZeroEmb 0) (muxRot k β) := by
      intro β
      apply Subtype.ext; ext y x
      rw [placedSingle_matrix_apply, place_dropZeroEmb_muxRot_apply]
      have hcond : (∀ j : Fin 2, j ≠ Fin.last 1 → y j = x j) ↔ y 0 = x 0 := by
        constructor
        · intro h; exact h 0 (zero_ne_last_succ 0)
        · intro h0 j hj; fin_cases j
          · exact h0
          · exact absurd rfl hj
      have hsub : (fun i : Fin 0 ↦ y i.succ.castSucc) = (fun i : Fin 0 ↦ x i.succ.castSucc) :=
        Subsingleton.elim _ _
      have hβ : β (fun i : Fin 0 ↦ x i.succ.castSucc) = β Fin.elim0 :=
        congrArg β (Subsingleton.elim _ _)
      by_cases h0 : y 0 = x 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr h0)),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, hsub⟩), hβ]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hcond.mp h0)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h0 h.1))]
    constructor
    · refine ⟨[r1, cnot0, r2], ?_, rfl, rfl, ?_⟩
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · trivial
        · rfl
        · trivial
      · simp only [List.cons_append, List.nil_append, Circuit.matrix_cons, Circuit.matrix_nil,
          one_mul]
        have hr1 : r1.matrix = place (dropZeroEmb 0) (muxRot k β₁) := hr_eq β₁
        have hr2 : r2.matrix = place (dropZeroEmb 0) (muxRot k β₂) := hr_eq β₂
        rw [hr1, hr2]
        have h := lemma1_muxRot_decomp k 0 α
        dsimp only at h
        rw [h]
    · refine ⟨[r2, cnot0, r1], ?_, rfl, rfl, ?_⟩
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · trivial
        · rfl
        · trivial
      · simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
        have hr1 : r1.matrix = place (dropZeroEmb 0) (muxRot k β₁) := hr_eq β₁
        have hr2 : r2.matrix = place (dropZeroEmb 0) (muxRot k β₂) := hr_eq β₂
        rw [hr1, hr2]
        have h := lemma1_muxRot_decomp_rev k 0 α
        dsimp only at h
        rw [h]
  | succ s ih =>
    intro α; dsimp only
    let β₁ : (Fin (s + 1) → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) + α (Fin.cons true c)) / 2
    let β₂ : (Fin (s + 1) → Bool) → ℝ := fun c ↦ (α (Fin.cons false c) - α (Fin.cons true c)) / 2
    let cnot0 := placedCnot (0 : Fin (s + 3)) (Fin.last (s + 2)) (zero_ne_last_succ (s + 1))
    let cnot1_sub := placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)
    let cnot1 := placedCnot (1 : Fin (s + 3)) (Fin.last (s + 2)) (by
      intro h; have := congrArg Fin.val h; simp at this)
    have hcnot1_eq : place (dropZeroEmb (s + 1)) cnot1_sub.matrix = cnot1.matrix := by
      have hre := matrix_reindexCircuit (dropZeroEmb (s + 1)) [cnot1_sub]
      simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] at hre
      rw [← hre]
      simp only [reindexCircuit, List.map_cons, List.map_nil, Circuit.matrix_cons,
        Circuit.matrix_nil, one_mul]
      have hpg : PlacedGate.mk cnot1_sub.arity cnot1_sub.gate
          (cnot1_sub.wires.trans (dropZeroEmb (s + 1))) = cnot1 := by
        change PlacedGate.mk 2 Gate.cnot
          ((wire2 0 (Fin.last (s + 1)) (zero_ne_last_succ s)).trans (dropZeroEmb (s + 1))) =
          PlacedGate.mk 2 Gate.cnot (wire2 1 (Fin.last (s + 2)) _)
        congr 1; ext i; fin_cases i <;> rfl
      rw [hpg]
    rcases ih β₁ with ⟨⟨W1f, hW1f_over, hW1f_len, hW1f_cnot, hW1f_mat⟩,
      ⟨W1r, hW1r_over, hW1r_len, hW1r_cnot, hW1r_mat⟩⟩
    rcases ih β₂ with ⟨⟨W2f, hW2f_over, hW2f_len, hW2f_cnot, hW2f_mat⟩,
      ⟨W2r, hW2r_over, hW2r_len, hW2r_cnot, hW2r_mat⟩⟩
    have hcomm : cnot0.matrix * cnot1.matrix = cnot1.matrix * cnot0.matrix :=
      placedCnot_comm_same_target _ _ _ _ _
    have hsq : cnot1.matrix * cnot1.matrix = 1 := placedCnot_mul_self _ _ _
    have hcnot0 : cnotCount [cnot0] = 1 := cnotCount_placedCnot _ _ _
    have hpow2 : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by norm_num)
    have hpow1 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hdouble2 : 2 ^ (s + 1 + 2) = 2 ^ (s + 2) + 2 ^ (s + 2) := by ring
    have hdouble1 : 2 ^ (s + 1 + 1) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
    constructor
    · refine ⟨reindexCircuit (dropZeroEmb (s + 1)) W1f ++ [cnot0] ++
          reindexCircuit (dropZeroEmb (s + 1)) W2r, ?_, ?_, ?_, ?_⟩
      · exact isOver_append
          (isOver_append (isOver_reindexCircuit _ hW1f_over)
            (isOver_elementary_placedCnot _ _ _))
          (isOver_reindexCircuit _ hW2r_over)
      · simp only [List.length_append, length_reindexCircuit, hW1f_len, hW2r_len, List.length_cons,
          List.length_nil]
        omega
      · simp only [cnotCount_append, cnotCount_reindexCircuit, hW1f_cnot, hW2r_cnot, hcnot0]
        omega
      · simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
          matrix_reindexCircuit]
        have h1 : cnot1.matrix * place (dropZeroEmb (s + 1)) W1f.matrix =
            place (dropZeroEmb (s + 1)) (muxRot k β₁) := by
          rw [← hcnot1_eq, ← map_mul]
          have : cnot1_sub.matrix * W1f.matrix = Circuit.matrix (W1f ++ [cnot1_sub]) := by
            simp [Circuit.matrix_append]
          rw [this, hW1f_mat]
        have h2 : place (dropZeroEmb (s + 1)) W2r.matrix * cnot1.matrix =
            place (dropZeroEmb (s + 1)) (muxRot k β₂) := by
          rw [← hcnot1_eq, ← map_mul]
          have : W2r.matrix * cnot1_sub.matrix = Circuit.matrix (cnot1_sub :: W2r) := by
            simp [Circuit.matrix_cons]
          rw [this, hW2r_mat]
        have hdec := lemma1_muxRot_decomp k (s + 1) α
        dsimp only at hdec
        rw [hdec, ← h1, ← h2]
        calc
          cnot0.matrix * (place (dropZeroEmb (s + 1)) W2r.matrix *
              (cnot0.matrix * place (dropZeroEmb (s + 1)) W1f.matrix))
              = cnot0.matrix * place (dropZeroEmb (s + 1)) W2r.matrix *
                  (cnot1.matrix * cnot1.matrix) * cnot0.matrix *
                  place (dropZeroEmb (s + 1)) W1f.matrix := by
                rw [hsq, mul_one]; simp only [mul_assoc]
          _ = cnot0.matrix * (place (dropZeroEmb (s + 1)) W2r.matrix * cnot1.matrix) *
                (cnot1.matrix * cnot0.matrix) * place (dropZeroEmb (s + 1)) W1f.matrix := by
                simp only [mul_assoc]
          _ = cnot0.matrix * (place (dropZeroEmb (s + 1)) W2r.matrix * cnot1.matrix) *
                cnot0.matrix * (cnot1.matrix * place (dropZeroEmb (s + 1)) W1f.matrix) := by
                rw [← hcomm]; simp only [mul_assoc]
    · refine ⟨reindexCircuit (dropZeroEmb (s + 1)) W2f ++ [cnot0] ++
          reindexCircuit (dropZeroEmb (s + 1)) W1r, ?_, ?_, ?_, ?_⟩
      · exact isOver_append
          (isOver_append (isOver_reindexCircuit _ hW2f_over)
            (isOver_elementary_placedCnot _ _ _))
          (isOver_reindexCircuit _ hW1r_over)
      · simp only [List.length_append, length_reindexCircuit, hW2f_len, hW1r_len, List.length_cons,
          List.length_nil]
        omega
      · simp only [cnotCount_append, cnotCount_reindexCircuit, hW2f_cnot, hW1r_cnot, hcnot0]
        omega
      · simp only [Circuit.matrix_cons, Circuit.matrix_append, Circuit.matrix_nil, one_mul,
          matrix_reindexCircuit]
        have h1 : place (dropZeroEmb (s + 1)) W1r.matrix * cnot1.matrix =
            place (dropZeroEmb (s + 1)) (muxRot k β₁) := by
          rw [← hcnot1_eq, ← map_mul]
          have : W1r.matrix * cnot1_sub.matrix = Circuit.matrix (cnot1_sub :: W1r) := by
            simp [Circuit.matrix_cons]
          rw [this, hW1r_mat]
        have h2 : cnot1.matrix * place (dropZeroEmb (s + 1)) W2f.matrix =
            place (dropZeroEmb (s + 1)) (muxRot k β₂) := by
          rw [← hcnot1_eq, ← map_mul]
          have : cnot1_sub.matrix * W2f.matrix = Circuit.matrix (W2f ++ [cnot1_sub]) := by
            simp [Circuit.matrix_append]
          rw [this, hW2f_mat]
        have hdec := lemma1_muxRot_decomp_rev k (s + 1) α
        dsimp only at hdec
        rw [hdec, ← h1, ← h2]
        calc
          place (dropZeroEmb (s + 1)) W1r.matrix *
              (cnot0.matrix * place (dropZeroEmb (s + 1)) W2f.matrix) * cnot0.matrix
              = place (dropZeroEmb (s + 1)) W1r.matrix * (cnot1.matrix * cnot1.matrix) *
                  cnot0.matrix * place (dropZeroEmb (s + 1)) W2f.matrix * cnot0.matrix := by
                rw [hsq, mul_one]; simp only [mul_assoc]
          _ = (place (dropZeroEmb (s + 1)) W1r.matrix * cnot1.matrix) *
                (cnot1.matrix * cnot0.matrix) * place (dropZeroEmb (s + 1)) W2f.matrix *
                cnot0.matrix := by
                simp only [mul_assoc]
          _ = (place (dropZeroEmb (s + 1)) W1r.matrix * cnot1.matrix) * cnot0.matrix *
                (cnot1.matrix * place (dropZeroEmb (s + 1)) W2f.matrix) * cnot0.matrix := by
                rw [← hcomm]; simp only [mul_assoc]

/-- **Lemma 1 (CNOT synthesis bound)** (`\label{lemma1}`, `main.tex:484-519`):
Any `(s + 1)`-qubit multiplexor-`R_k` (`k ∈ {y, z}`) can be synthesized over `{1-qubit, CNOT}`
using at most `2 ^ s` CNOT gates and at most `2 ^ (s + 1)` elementary gates (hence layered
circuit depth at most `2 ^ (s + 1)`). -/
theorem lemma1_muxRot_synthesis (k : RotAxis) (s : ℕ) (α : (Fin s → Bool) → ℝ) :
    ∃ C : Circuit (s + 1),
      C.IsOver elementaryGateSet ∧
      C.matrix = muxRot k α ∧
      cnotCount C ≤ 2 ^ s ∧
      C.length ≤ 2 ^ (s + 1) := by
  cases s with
  | zero =>
    refine ⟨[placedSingle (rotGate k (α Fin.elim0)) 0],
      isOver_elementary_placedSingle _ _, ?_, by simp, by simp⟩
    simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    apply Subtype.ext; ext y x
    rw [placedSingle_matrix_apply, muxRot_apply]
    have h0 : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj ↦ absurd (Subsingleton.elim j 0) hj
    have hsub : (splitAddEquiv 0 1 y).1 = (splitAddEquiv 0 1 x).1 := Subsingleton.elim _ _
    have hα : α (splitAddEquiv 0 1 x).1 = α Fin.elim0 := congrArg α (Subsingleton.elim _ _)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true hsub), hα]
    have hy : (splitAddEquiv 0 1 y).2 = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
    have hx : (splitAddEquiv 0 1 x).2 = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hy, hx]
  | succ s =>
    rcases (muxRot_gray_synthesis k s α).1 with ⟨W, hW_over, hW_len, hW_cnot, hW_mat⟩
    let cnot0 := placedCnot (0 : Fin (s + 2)) (Fin.last (s + 1)) (zero_ne_last_succ s)
    have hcnot0 : cnotCount [cnot0] = 1 := cnotCount_placedCnot _ _ _
    refine ⟨W ++ [cnot0], isOver_append hW_over (isOver_elementary_placedCnot _ _ _),
      hW_mat, ?_, ?_⟩
    · simp only [cnotCount_append, hW_cnot, hcnot0]
      have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    · simp only [List.length_append, hW_len, List.length_cons, List.length_nil]
      have h1 : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (s + 1 + 1) = 2 ^ (s + 2) := rfl
      omega

end Papers.arxiv_2602_09718
