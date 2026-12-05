module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.RepresentationTheory.Lie.Lorentz.PrincipalLog
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2604_25042.CodesAndSubalgebras
public import Papers.arxiv_2604_25042.LieFoundations

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.Perm.Sign

/-!
# The `[[4, 2, 2]]` Code, Symplectic Representation, and Logical CNOT Generator

This module formalizes under standard Lean axioms the algebraic setup of the `[[4, 2, 2]]`
error-detecting code example from Section 4 (`sec:Example`) of Jack Weinberg and Narayanan
Rengaswamy, *Stabilizers for Compiling Logical Circuits under Hardware Constraints*
(`arXiv:2604.25042v1`): the 1-, 2-, and 4-qubit Pauli algebra, the binary symplectic matrix
`F_C ∈ Sp(8, 𝔽₂)` on `Matrix.symplecticGroup (Fin 4) (ZMod 2)`, the Clifford encoding unitary
`C ∈ SU(16)` and its conjugation action on single-qubit Pauli operators, the canonical code-basis
permutation `K_{4, 2}`, and the principal-branch traceless logical CNOT generator in `su(4)`.

## Main declarations

* `Papers.arxiv_2604_25042.pauliMat`, `Papers.arxiv_2604_25042.fin4ProdEquiv`,
  `Papers.arxiv_2604_25042.fin16ProdEquiv`, `Papers.arxiv_2604_25042.pauli2`,
  `Papers.arxiv_2604_25042.pauli4`, `Papers.arxiv_2604_25042.pauli4_hs_orthogonality`,
  `Papers.arxiv_2604_25042.pauli4_mul`: single-qubit, 2-qubit, and 4-qubit Pauli strings,
  Hilbert--Schmidt orthogonality, and Pauli multiplication structure constants.
* `Papers.arxiv_2604_25042.singlePauli4`, `Papers.arxiv_2604_25042.pauliX4`,
  `Papers.arxiv_2604_25042.pauliY4`, `Papers.arxiv_2604_25042.pauliZ4`,
  `Papers.arxiv_2604_25042.pauliPair4`, `Papers.arxiv_2604_25042.pauliPair4_mem_su`:
  single-site and two-site Pauli operators on 4 qubits and membership in `su(16)`.
* `Papers.arxiv_2604_25042.symplecticPauli4`, `Papers.arxiv_2604_25042.FC_422`,
  `Papers.arxiv_2604_25042.FC_422_mem_symplecticGroup`: binary symplectic Pauli map and the
  symplectic matrix `F_C ∈ Matrix.symplecticGroup (Fin 4) (ZMod 2)`.
* `Papers.arxiv_2604_25042.C_422`,
  `Papers.arxiv_2604_25042.C_422_mem_specialUnitaryGroup`,
  `Papers.arxiv_2604_25042.C_422_conj_pauliX4_symplectic`,
  `Papers.arxiv_2604_25042.C_422_conj_pauliZ4_symplectic`: the `16 × 16` Clifford encoding
  unitary `C ∈ SU(16)` and its conjugation action matching the rows of `F_C` up to sign.
* `Papers.arxiv_2604_25042.K_422`, `Papers.arxiv_2604_25042.CNOT_2q`,
  `Papers.arxiv_2604_25042.log_scaled_CNOT`, `Papers.arxiv_2604_25042.H_logical_CNOT`,
  `Papers.arxiv_2604_25042.H_logical_CNOT_eq_tracelessProj_log_scaled_CNOT`,
  `Papers.arxiv_2604_25042.exp_H_logical_CNOT`: canonical `K_{4, 2}`, 2-qubit CNOT gate,
  principal matrix logarithm of `e^{-iπ/4} CNOT`, and traceless logical generator in `su(4)`.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`), Section 4 (`sec:Example`):

* Lines 783--797: `K_422`, `K_422_mem_unitaryGroup`, `K_422_isCodeBasisIsometry`.
* Lines 819--822: `singlePauli4`, `pauliPair4`, `pauliPair4_mem_su`.
* Lines 824--844 (`eq:traceless-cnot`): `CNOT_2q`, `CNOT_2q_det`, `log_scaled_CNOT`,
  `H_logical_CNOT`, `H_logical_CNOT_mem_su`, `H_logical_CNOT_eq_tracelessProj_log_scaled_CNOT`,
  `H_logical_CNOT_eq_log_scaled_CNOT_sub_trace`, `exp_H_logical_CNOT`.
* Lines 846--864: `symplecticPauli4`, `FC_422`, `FC_422_mem_symplecticGroup`.
* Lines 865--889: `C_422`, `C_422_mem_specialUnitaryGroup`, `C_422_conj_pauliX4_0` through
  `C_422_conj_pauliZ4_3`, `C_422_conj_pauliX4_symplectic`, `C_422_conj_pauliZ4_symplectic`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25042

open scoped Kronecker Matrix Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Single-Qubit, 2-Qubit, and 4-Qubit Pauli Algebra -/

/-- The four complex single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I₂`, `1 ↦ X`, `2 ↦ Y`,
`3 ↦ Z`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
  | 2 => QuantumInformation.pauliYMat
  | 3 => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Evaluation of `pauliMat 0` as the `2 × 2` complex identity matrix. -/
@[simp, grind =] theorem pauliMat_zero : pauliMat 0 = 1 := by simp [pauliMat]
/-- Evaluation of `pauliMat 1` as the complexified Pauli-`X` matrix. -/
@[simp, grind =] theorem pauliMat_one :
    pauliMat 1 = QuantumInformation.pauliXMat.map Complex.ofReal := by simp [pauliMat]
/-- Evaluation of `pauliMat 2` as the complex Pauli-`Y` matrix. -/
@[simp, grind =] theorem pauliMat_two : pauliMat 2 = QuantumInformation.pauliYMat := by
  simp [pauliMat]
/-- Evaluation of `pauliMat 3` as the complexified Pauli-`Z` matrix. -/
@[simp, grind =] theorem pauliMat_three :
    pauliMat 3 = QuantumInformation.pauliZMat.map Complex.ofReal := by simp [pauliMat]

/-- Every single-qubit Pauli matrix is conjugate-transpose invariant (`Pᴴ = P`). -/
@[simp] theorem pauliMat_conjTranspose (a : Fin 4) : (pauliMat a)ᴴ = pauliMat a := by
  fin_cases a <;> first
    | exact QuantumInformation.pauliYMat_conjTranspose
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.conjTranspose_apply])

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMat_isHermitian (a : Fin 4) : (pauliMat a).IsHermitian := pauliMat_conjTranspose a

/-- Every single-qubit Pauli matrix squares to the `2 × 2` identity matrix (`P * P = 1`). -/
@[simp] theorem pauliMat_mul_self (a : Fin 4) : pauliMat a * pauliMat a = 1 := by
  fin_cases a <;> first
    | exact QuantumInformation.pauliYMat_mul_self
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two])

/-- Every single-qubit Pauli matrix belongs to the unitary group `U(2)`. -/
theorem pauliMat_mem_unitaryGroup (a : Fin 4) : pauliMat a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; change pauliMat a * (pauliMat a)ᴴ = 1
  rw [pauliMat_conjTranspose, pauliMat_mul_self]

/-- Trace of the single-qubit Pauli matrices: `tr(I₂) = 2` and `tr(X) = tr(Y) = tr(Z) = 0`. -/
@[simp] theorem pauliMat_trace (a : Fin 4) :
    Matrix.trace (pauliMat a) = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two]

/-- Hilbert--Schmidt inner product `tr(P_aᴴ P_b)` of single-qubit Pauli matrices equals
`2 δ_{a,b}`. -/
theorem hsInner_pauliMat (a b : Fin 4) :
    Matrix.trace ((pauliMat a)ᴴ * pauliMat b) = if a = b then 2 else 0 := by
  rw [pauliMat_conjTranspose]
  by_cases hab : a = b
  · subst hab; rw [pauliMat_mul_self, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    simp [Matrix.trace]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim)]
    fin_cases a <;> fin_cases b <;>
      simp_all [pauliMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-qubit Pauli product `X * Y = i Z`. -/
theorem pauliMat_one_mul_two : pauliMat 1 * pauliMat 2 = Complex.I • pauliMat 3 :=
  QuantumInformation.pauliXMat_map_mul_pauliYMat
/-- Single-qubit Pauli product `Y * Z = i X`. -/
theorem pauliMat_two_mul_three : pauliMat 2 * pauliMat 3 = Complex.I • pauliMat 1 :=
  QuantumInformation.pauliYMat_mul_pauliZMat_map
/-- Single-qubit Pauli product `Z * X = i Y`. -/
theorem pauliMat_three_mul_one : pauliMat 3 * pauliMat 1 = Complex.I • pauliMat 2 :=
  QuantumInformation.pauliZMat_map_mul_pauliXMat_map
/-- Single-qubit Pauli product `Y * X = -i Z`. -/
theorem pauliMat_two_mul_one : pauliMat 2 * pauliMat 1 = (-Complex.I) • pauliMat 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
/-- Single-qubit Pauli product `Z * Y = -i X`. -/
theorem pauliMat_three_mul_two : pauliMat 3 * pauliMat 2 = (-Complex.I) • pauliMat 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]
/-- Single-qubit Pauli product `X * Z = -i Y`. -/
theorem pauliMat_one_mul_three : pauliMat 1 * pauliMat 3 = (-Complex.I) • pauliMat 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Distinct non-identity single-qubit Pauli matrices anticommute (`P_a P_b = -P_b P_a`). -/
theorem pauliMat_anticomm {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    pauliMat a * pauliMat b = -(pauliMat b * pauliMat a) := by
  ext i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp_all [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Phase factor in `{1, i, -i}` for the single-qubit Pauli product `pauliMat a * pauliMat b`. -/
def pauliMulPhase (a b : Fin 4) : ℂ :=
  match a.1, b.1 with
  | 0, _ | _, 0 | 1, 1 | 2, 2 | 3, 3 => 1 | 1, 2 | 2, 3 | 3, 1 => Complex.I | _, _ => -Complex.I

@[simp] theorem pauliMulPhase_zero_left (b : Fin 4) : pauliMulPhase 0 b = 1 := by
  fin_cases b <;> rfl
@[simp] theorem pauliMulPhase_zero_right (a : Fin 4) : pauliMulPhase a 0 = 1 := by
  fin_cases a <;> rfl
@[simp] theorem pauliMulPhase_self (a : Fin 4) : pauliMulPhase a a = 1 := by fin_cases a <;> rfl
@[simp] theorem pauliMulPhase_one_two : pauliMulPhase 1 2 = Complex.I := by rfl
@[simp] theorem pauliMulPhase_two_three : pauliMulPhase 2 3 = Complex.I := by rfl
@[simp] theorem pauliMulPhase_three_one : pauliMulPhase 3 1 = Complex.I := by rfl
@[simp] theorem pauliMulPhase_two_one : pauliMulPhase 2 1 = -Complex.I := by rfl
@[simp] theorem pauliMulPhase_three_two : pauliMulPhase 3 2 = -Complex.I := by rfl
@[simp] theorem pauliMulPhase_one_three : pauliMulPhase 1 3 = -Complex.I := by rfl

/-- Resulting Pauli index in `Fin 4` for the single-qubit product `pauliMat a * pauliMat b`. -/
def pauliMulIdx (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, _ => b | _, 0 => a | 1, 1 | 2, 2 | 3, 3 => 0
  | 1, 2 | 2, 1 => 3 | 2, 3 | 3, 2 => 1 | _, _ => 2

@[simp] theorem pauliMulIdx_zero_left (b : Fin 4) : pauliMulIdx 0 b = b := by fin_cases b <;> rfl
@[simp] theorem pauliMulIdx_zero_right (a : Fin 4) : pauliMulIdx a 0 = a := by fin_cases a <;> rfl
@[simp] theorem pauliMulIdx_self (a : Fin 4) : pauliMulIdx a a = 0 := by fin_cases a <;> rfl
@[simp] theorem pauliMulIdx_one_two : pauliMulIdx 1 2 = 3 := by rfl
@[simp] theorem pauliMulIdx_two_one : pauliMulIdx 2 1 = 3 := by rfl
@[simp] theorem pauliMulIdx_two_three : pauliMulIdx 2 3 = 1 := by rfl
@[simp] theorem pauliMulIdx_three_two : pauliMulIdx 3 2 = 1 := by rfl
@[simp] theorem pauliMulIdx_three_one : pauliMulIdx 3 1 = 2 := by rfl
@[simp] theorem pauliMulIdx_one_three : pauliMulIdx 1 3 = 2 := by rfl

/-- Single-qubit Pauli multiplication law
`pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulIdx a b)`. -/
theorem pauliMat_mul_pauliMat (a b : Fin 4) :
    pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulIdx a b) := by
  ext i j; fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Big-endian 2-qubit computational-basis index equivalence `Fin 2 × Fin 2 ≃ Fin 4` sending
`(b₀, b₁)` to `2 * b₀ + b₁`. -/
def fin4ProdEquiv : Fin 2 × Fin 2 ≃ Fin 4 :=
  (finProdFinEquiv (m := 2) (n := 2)).trans (finCongr (by decide))
/-- Natural-number value of `fin4ProdEquiv (b₀, b₁)`. -/
@[simp, grind =] theorem fin4ProdEquiv_val (b₀ b₁ : Fin 2) :
    (fin4ProdEquiv (b₀, b₁) : ℕ) = 2 * (b₀ : ℕ) + (b₁ : ℕ) := by
  simp [fin4ProdEquiv, finProdFinEquiv, Nat.add_comm]

/-- Big-endian 4-qubit computational-basis index equivalence
`(Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 16` sending `((b₀, b₁), (b₂, b₃))` to
`8 * b₀ + 4 * b₁ + 2 * b₂ + b₃`. -/
def fin16ProdEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 16 :=
  (fin4ProdEquiv.prodCongr fin4ProdEquiv).trans (tensorEquiv 4 2 (by decide))
/-- Natural-number value of `fin16ProdEquiv ((b₀, b₁), (b₂, b₃))`. -/
@[simp, grind =] theorem fin16ProdEquiv_val (b₀ b₁ b₂ b₃ : Fin 2) :
    (fin16ProdEquiv ((b₀, b₁), (b₂, b₃)) : ℕ) =
      8 * (b₀ : ℕ) + 4 * (b₁ : ℕ) + 2 * (b₂ : ℕ) + (b₃ : ℕ) := by
  rw [fin16ProdEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, tensorEquiv_val,
    fin4ProdEquiv_val, fin4ProdEquiv_val]; omega

/-- Two-qubit Pauli string `P_{a₀} ⊗ P_{a₁}` as a `4 × 4` complex matrix. -/
def pauli2 (a₀ a₁ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  (pauliMat a₀ ⊗ₖ pauliMat a₁).reindex fin4ProdEquiv fin4ProdEquiv
/-- Definitional formula for `pauli2`. -/
theorem pauli2_def (a₀ a₁ : Fin 4) :
    pauli2 a₀ a₁ = (pauliMat a₀ ⊗ₖ pauliMat a₁).reindex fin4ProdEquiv fin4ProdEquiv := by rfl

/-- Entrywise formula for `pauli2 a₀ a₁` in big-endian 2-qubit coordinates. -/
theorem pauli2_apply (a₀ a₁ : Fin 4) (i j : Fin 4) :
    pauli2 a₀ a₁ i j = pauliMat a₀ ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
      pauliMat a₁ ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ := by
  have hi : fin4ProdEquiv.symm i = (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩) :=
    fin4ProdEquiv.injective (by ext; simp [fin4ProdEquiv_val]; omega)
  have hj : fin4ProdEquiv.symm j = (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩) :=
    fin4ProdEquiv.injective (by ext; simp [fin4ProdEquiv_val]; omega)
  rw [pauli2_def, Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.kronecker_apply]

/-- Four-qubit Pauli string `P_{a₀} ⊗ P_{a₁} ⊗ P_{a₂} ⊗ P_{a₃}` as a `16 × 16` complex matrix. -/
def pauli4 (a₀ a₁ a₂ a₃ : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ :=
  ((pauliMat a₀ ⊗ₖ pauliMat a₁) ⊗ₖ (pauliMat a₂ ⊗ₖ pauliMat a₃)).reindex
    fin16ProdEquiv fin16ProdEquiv
/-- Definitional formula for `pauli4`. -/
theorem pauli4_def (a₀ a₁ a₂ a₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ = ((pauliMat a₀ ⊗ₖ pauliMat a₁) ⊗ₖ (pauliMat a₂ ⊗ₖ pauliMat a₃)).reindex
      fin16ProdEquiv fin16ProdEquiv := by rfl

private lemma reindex_conjTranspose {m p : Type*} (e : m ≃ p) (M : Matrix m m ℂ) :
    (M.reindex e e)ᴴ = Mᴴ.reindex e e := by ext i j; rfl
private lemma reindex_mul {m p : Type*} [Fintype m] [Fintype p] (e : m ≃ p) (M N : Matrix m m ℂ) :
    (M.reindex e e) * (N.reindex e e) = (M * N).reindex e e := by
  classical simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
private lemma reindex_trace {m p : Type*} [Fintype m] [Fintype p] (e : m ≃ p) (M : Matrix m m ℂ) :
    Matrix.trace (M.reindex e e) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x ↦ M x x)
private lemma reindex_smul {m p : Type*} (e : m ≃ p) (c : ℂ) (M : Matrix m m ℂ) :
    (c • M).reindex e e = c • M.reindex e e := by ext i j; rfl

/-- Every 2-qubit Pauli string is conjugate-transpose invariant. -/
@[simp] theorem pauli2_conjTranspose (a₀ a₁ : Fin 4) : (pauli2 a₀ a₁)ᴴ = pauli2 a₀ a₁ := by
  rw [pauli2_def, reindex_conjTranspose, Matrix.conjTranspose_kronecker,
    pauliMat_conjTranspose, pauliMat_conjTranspose]

/-- Every non-identity 2-qubit Pauli string is traceless. -/
theorem pauli2_trace_of_ne {a₀ a₁ : Fin 4} (h : (a₀, a₁) ≠ (0, 0)) :
    Matrix.trace (pauli2 a₀ a₁) = 0 := by
  rw [pauli2_def, reindex_trace, Matrix.trace_kronecker, pauliMat_trace, pauliMat_trace]
  fin_cases a₀ <;> fin_cases a₁ <;> simp_all

/-- Decomposition of a 4-qubit Pauli string as the Kronecker product of two 2-qubit Pauli
strings. -/
theorem pauli4_eq_pauli2_kronecker (a₀ a₁ a₂ a₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ =
      (pauli2 a₀ a₁ ⊗ₖ pauli2 a₂ a₃).reindex
        (tensorEquiv 4 2 (by decide)) (tensorEquiv 4 2 (by decide)) := by
  rw [pauli4_def, pauli2_def, pauli2_def, Matrix.kroneckerMap_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix]; rfl

/-- `pauli4 0 0 0 0` is the `16 × 16` identity matrix. -/
@[simp] theorem pauli4_zero : pauli4 0 0 0 0 = 1 := by
  rw [pauli4_def, pauliMat_zero, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]
/-- Every 4-qubit Pauli string is conjugate-transpose invariant. -/
@[simp] theorem pauli4_conjTranspose (a₀ a₁ a₂ a₃ : Fin 4) :
    (pauli4 a₀ a₁ a₂ a₃)ᴴ = pauli4 a₀ a₁ a₂ a₃ := by
  rw [pauli4_def, reindex_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    pauliMat_conjTranspose, pauliMat_conjTranspose, pauliMat_conjTranspose, pauliMat_conjTranspose]
/-- Every 4-qubit Pauli string squares to the `16 × 16` identity matrix. -/
@[simp] theorem pauli4_mul_self (a₀ a₁ a₂ a₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ * pauli4 a₀ a₁ a₂ a₃ = 1 := by
  rw [pauli4_def, reindex_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, pauliMat_mul_self, pauliMat_mul_self, pauliMat_mul_self,
    pauliMat_mul_self, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]
/-- Every 4-qubit Pauli string belongs to the unitary group `U(16)`. -/
theorem pauli4_mem_unitaryGroup (a₀ a₁ a₂ a₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ ∈ Matrix.unitaryGroup (Fin 16) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; change pauli4 a₀ a₁ a₂ a₃ * (pauli4 a₀ a₁ a₂ a₃)ᴴ = 1
  rw [pauli4_conjTranspose, pauli4_mul_self]

/-- Factorwise Kronecker product formula for multiplying two 4-qubit Pauli strings. -/
theorem pauli4_mul_pauli4 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ * pauli4 b₀ b₁ b₂ b₃ =
      (((pauliMat a₀ * pauliMat b₀) ⊗ₖ (pauliMat a₁ * pauliMat b₁)) ⊗ₖ
        ((pauliMat a₂ * pauliMat b₂) ⊗ₖ (pauliMat a₃ * pauliMat b₃))).reindex
        fin16ProdEquiv fin16ProdEquiv := by
  rw [pauli4_def, pauli4_def, reindex_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Closed-form multiplication law for 4-qubit Pauli strings in terms of `pauliMulPhase` and
`pauliMulIdx`. -/
theorem pauli4_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin 4) :
    pauli4 a₀ a₁ a₂ a₃ * pauli4 b₀ b₁ b₂ b₃ =
      (pauliMulPhase a₀ b₀ * pauliMulPhase a₁ b₁ *
        pauliMulPhase a₂ b₂ * pauliMulPhase a₃ b₃) •
        pauli4 (pauliMulIdx a₀ b₀) (pauliMulIdx a₁ b₁)
          (pauliMulIdx a₂ b₂) (pauliMulIdx a₃ b₃) := by
  rw [pauli4_mul_pauli4, pauliMat_mul_pauliMat, pauliMat_mul_pauliMat, pauliMat_mul_pauliMat,
    pauliMat_mul_pauliMat]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, reindex_smul, smul_smul, ← pauli4_def]
  congr 1; ring

/-- Trace of a 4-qubit Pauli string: `16` on `I^{\otimes 4}` and `0` otherwise. -/
@[simp] theorem pauli4_trace (a₀ a₁ a₂ a₃ : Fin 4) :
    Matrix.trace (pauli4 a₀ a₁ a₂ a₃) = if (a₀, a₁, a₂, a₃) = (0, 0, 0, 0) then 16 else 0 := by
  rw [pauli4_def, reindex_trace, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_kronecker, pauliMat_trace, pauliMat_trace, pauliMat_trace, pauliMat_trace]
  by_cases h0 : a₀ = 0 <;> by_cases h1 : a₁ = 0 <;>
    by_cases h2 : a₂ = 0 <;> by_cases h3 : a₃ = 0 <;>
    simp [h0, h1, h2, h3]; norm_num

/-- Hilbert--Schmidt orthogonality of 4-qubit Pauli strings:
`tr((P_{a₀} ⊗ P_{a₁} ⊗ P_{a₂} ⊗ P_{a₃})ᴴ (P_{b₀} ⊗ P_{b₁} ⊗ P_{b₂} ⊗ P_{b₃}))` equals `16` when
`(a₀, a₁, a₂, a₃) = (b₀, b₁, b₂, b₃)` and `0` otherwise. -/
theorem pauli4_hs_orthogonality (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin 4) :
    Matrix.trace ((pauli4 a₀ a₁ a₂ a₃)ᴴ * pauli4 b₀ b₁ b₂ b₃) =
      if (a₀, a₁, a₂, a₃) = (b₀, b₁, b₂, b₃) then 16 else 0 := by
  rw [pauli4_def, pauli4_def, reindex_conjTranspose, reindex_mul, reindex_trace,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
    hsInner_pauliMat, hsInner_pauliMat, hsInner_pauliMat, hsInner_pauliMat]
  by_cases h0 : a₀ = b₀ <;> by_cases h1 : a₁ = b₁ <;>
    by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃ <;>
    simp [h0, h1, h2, h3]; norm_num

/-- Multiplying any non-identity 4-qubit Pauli string by `i` yields an element of `su(16)`. -/
theorem I_smul_pauli4_mem_su {a₀ a₁ a₂ a₃ : Fin 4}
    (hne : (a₀, a₁, a₂, a₃) ≠ (0, 0, 0, 0)) :
    Complex.I • pauli4 a₀ a₁ a₂ a₃ ∈ LieAlgebra.Unitary.su (Fin 16) := by
  rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, pauli4_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul]
  · rw [Matrix.trace_smul, pauli4_trace]; split_ifs with h
    · exact absurd h hne
    · simp

/-- Single-site Pauli operator `P^a_q` acting as `pauliMat a` on qubit `q : Fin 4` and as the
identity on the remaining three qubits. -/
def singlePauli4 (a : Fin 4) : Fin 4 → Matrix (Fin 16) (Fin 16) ℂ
  | 0 => pauli4 a 0 0 0 | 1 => pauli4 0 a 0 0 | 2 => pauli4 0 0 a 0 | 3 => pauli4 0 0 0 a

@[simp, grind =] theorem singlePauli4_zero (a : Fin 4) : singlePauli4 a 0 = pauli4 a 0 0 0 := by rfl
@[simp, grind =] theorem singlePauli4_one (a : Fin 4) : singlePauli4 a 1 = pauli4 0 a 0 0 := by rfl
@[simp, grind =] theorem singlePauli4_two (a : Fin 4) : singlePauli4 a 2 = pauli4 0 0 a 0 := by rfl
@[simp, grind =]
theorem singlePauli4_three (a : Fin 4) : singlePauli4 a 3 = pauli4 0 0 0 a := by rfl

/-- Single-site Pauli-`X` operator `X_q` on 4 qubits (`q : Fin 4`). -/
def pauliX4 (q : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ := singlePauli4 1 q
/-- Definitional formula for `pauliX4`. -/
theorem pauliX4_def (q : Fin 4) : pauliX4 q = singlePauli4 1 q := by rfl
/-- Single-site Pauli-`Y` operator `Y_q` on 4 qubits (`q : Fin 4`). -/
def pauliY4 (q : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ := singlePauli4 2 q
/-- Definitional formula for `pauliY4`. -/
theorem pauliY4_def (q : Fin 4) : pauliY4 q = singlePauli4 2 q := by rfl
/-- Single-site Pauli-`Z` operator `Z_q` on 4 qubits (`q : Fin 4`). -/
def pauliZ4 (q : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ := singlePauli4 3 q
/-- Definitional formula for `pauliZ4`. -/
theorem pauliZ4_def (q : Fin 4) : pauliZ4 q = singlePauli4 3 q := by rfl

/-- Product of two identical-type single-site Pauli operators on distinct qubits `q₁ ≠ q₂` as a
single 4-qubit Pauli string. -/
theorem singlePauli4_mul_singlePauli4_of_ne {a q₁ q₂ : Fin 4} (hq : q₁ ≠ q₂) :
    singlePauli4 a q₁ * singlePauli4 a q₂ =
      pauli4 (if q₁ = 0 ∨ q₂ = 0 then a else 0) (if q₁ = 1 ∨ q₂ = 1 then a else 0)
        (if q₁ = 2 ∨ q₂ = 2 then a else 0) (if q₁ = 3 ∨ q₂ = 3 then a else 0) := by
  fin_cases q₁ <;> fin_cases q₂ <;> simp_all [pauli4_mul]

/-- Two-site skew-Hermitian Pauli pair operator `i P^a_{q₁} P^a_{q₂}` on 4 qubits. -/
def pauliPair4 (a : Fin 4) (q₁ q₂ : Fin 4) : Matrix (Fin 16) (Fin 16) ℂ :=
  Complex.I • (singlePauli4 a q₁ * singlePauli4 a q₂)
/-- Definitional formula for `pauliPair4`. -/
theorem pauliPair4_def (a q₁ q₂ : Fin 4) :
    pauliPair4 a q₁ q₂ = Complex.I • (singlePauli4 a q₁ * singlePauli4 a q₂) := by rfl

/-- Symmetry of `pauliPair4` in the two qubit indices `q₁` and `q₂`. -/
theorem pauliPair4_symm (a q₁ q₂ : Fin 4) : pauliPair4 a q₁ q₂ = pauliPair4 a q₂ q₁ := by
  by_cases hq : q₁ = q₂
  · subst hq; rfl
  · rw [pauliPair4_def, pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne hq,
      singlePauli4_mul_singlePauli4_of_ne (Ne.symm hq)]
    simp only [or_comm]

/-- For every non-identity Pauli index `a ≠ 0` and distinct qubits `q₁ ≠ q₂`, the two-site
operator `pauliPair4 a q₁ q₂ = i P^a_{q₁} P^a_{q₂}` belongs to `su(16)`. -/
theorem pauliPair4_mem_su {a q₁ q₂ : Fin 4} (ha : a ≠ 0) (hq : q₁ ≠ q₂) :
    pauliPair4 a q₁ q₂ ∈ LieAlgebra.Unitary.su (Fin 16) := by
  rw [pauliPair4_def, singlePauli4_mul_singlePauli4_of_ne hq]
  apply I_smul_pauli4_mem_su; fin_cases q₁ <;> fin_cases q₂ <;> simp_all

/-! ### Section 2: Binary Symplectic Representation `F_C ∈ Sp(8, 𝔽₂)` -/

/-- Maps a single-qubit binary symplectic pair `(a, b) ∈ (ZMod 2)²` to the Pauli index in `Fin 4`:
`(0, 0) ↦ 0 (I)`, `(1, 0) ↦ 1 (X)`, `(0, 1) ↦ 3 (Z)`, `(1, 1) ↦ 2 (Y)`. -/
def symplecticBitToPauliIdx (a b : ZMod 2) : Fin 4 :=
  if a = 0 then (if b = 0 then 0 else 3) else (if b = 0 then 1 else 2)

/-- Single-qubit symplectic Pauli operator `i^{a b} X^a Z^b` for `(a, b) ∈ (ZMod 2)²`. -/
def symplecticPauli1 (a b : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I ^ (a.val * b.val)) • (pauliMat 1 ^ a.val * pauliMat 3 ^ b.val)

/-- Identification of `symplecticPauli1 a b` with `pauliMat (symplecticBitToPauliIdx a b)`. -/
theorem symplecticPauli1_eq_pauliMat (a b : ZMod 2) :
    symplecticPauli1 a b = pauliMat (symplecticBitToPauliIdx a b) := by
  have hval : ∀ x : ZMod 2, (x = 0 ∧ x.val = 0) ∨ (x = 1 ∧ x.val = 1) := by decide
  rcases hval a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> rcases hval b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · simp [symplecticPauli1, symplecticBitToPauliIdx, ha]
  · simp [symplecticPauli1, symplecticBitToPauliIdx, ha, hb]
  · simp [symplecticPauli1, symplecticBitToPauliIdx, ha, hb]
  · simp only [symplecticPauli1, symplecticBitToPauliIdx, ha, mul_one, pow_one]
    rw [pauliMat_one_mul_three, smul_smul]; simp

/-- Four-qubit binary symplectic Pauli operator
`⊗_{i=0}^3 i^{a_i b_i} X_i^{a_i} Z_i^{b_i}` for `a, b : Fin 4 → ZMod 2`. -/
def symplecticPauli4 (a b : Fin 4 → ZMod 2) : Matrix (Fin 16) (Fin 16) ℂ :=
  ((symplecticPauli1 (a 0) (b 0) ⊗ₖ symplecticPauli1 (a 1) (b 1)) ⊗ₖ
    (symplecticPauli1 (a 2) (b 2) ⊗ₖ symplecticPauli1 (a 3) (b 3))).reindex
    fin16ProdEquiv fin16ProdEquiv

/-- Identification of `symplecticPauli4 a b` with the 4-qubit Pauli string `pauli4`. -/
theorem symplecticPauli4_eq_pauli4 (a b : Fin 4 → ZMod 2) :
    symplecticPauli4 a b =
      pauli4 (symplecticBitToPauliIdx (a 0) (b 0)) (symplecticBitToPauliIdx (a 1) (b 1))
        (symplecticBitToPauliIdx (a 2) (b 2)) (symplecticBitToPauliIdx (a 3) (b 3)) := by
  simp only [symplecticPauli4, pauli4_def, symplecticPauli1_eq_pauliMat]

/-- Ordered 4-qubit operator-product formula for `symplecticPauli4`:
`symplecticPauli4 a b = ((List.finRange 4).map fun i ↦ i^{a_i b_i} • (X_i^{a_i} * Z_i^{b_i})).prod`.
-/
theorem symplecticPauli4_eq_prod (a b : Fin 4 → ZMod 2) :
    symplecticPauli4 a b =
      ((List.finRange 4).map fun i : Fin 4 ↦
        (Complex.I ^ ((a i).val * (b i).val)) •
          (pauliX4 i ^ (a i).val * pauliZ4 i ^ (b i).val)).prod := by
  have hsite : ∀ (i : Fin 4) (x z : ZMod 2),
      (Complex.I ^ (x.val * z.val)) • (pauliX4 i ^ x.val * pauliZ4 i ^ z.val) =
        singlePauli4 (symplecticBitToPauliIdx x z) i := by
    intro i x z
    have hval : ∀ u : ZMod 2, (u = 0 ∧ u.val = 0) ∨ (u = 1 ∧ u.val = 1) := by decide
    rcases hval x with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;> rcases hval z with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ <;>
      fin_cases i <;>
      simp [pauliX4_def, pauliZ4_def, symplecticBitToPauliIdx, hx, hz, pauli4_mul, smul_smul]
  have hlist : (List.finRange 4) = [0, 1, 2, 3] := by decide
  rw [hlist, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
    hsite 0, hsite 1, hsite 2, hsite 3, symplecticPauli4_eq_pauli4]
  simp [pauli4_mul]

/-- The `8 × 8` binary symplectic matrix `F_C` over `ZMod 2` (indexed by `Fin 4 ⊕ Fin 4` for the
four `X` coordinates `Sum.inl` and four `Z` coordinates `Sum.inr`) representing the `[[4, 2, 2]]`
Clifford encoding unitary `C`. -/
def FC_422 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl 0, Sum.inl 0 | Sum.inl 0, Sum.inl 1 | Sum.inl 1, Sum.inl 1
    | Sum.inl 1, Sum.inl 3 => 1
    | Sum.inl 2, Sum.inr 0 | Sum.inl 2, Sum.inr 1 | Sum.inl 2, Sum.inr 3 => 1
    | Sum.inl 3, Sum.inl 0 | Sum.inl 3, Sum.inl 2 | Sum.inl 3, Sum.inl 3 | Sum.inl 3, Sum.inr _
    | Sum.inr 0, Sum.inr 0 | Sum.inr 0, Sum.inr 2 | Sum.inr 1, Sum.inr 2 | Sum.inr 1, Sum.inr 3
    | Sum.inr 2, Sum.inl _ | Sum.inr 3, Sum.inr _ => 1
    | _, _ => 0

/-- `FC_422` belongs to the canonical binary symplectic group
`Matrix.symplecticGroup (Fin 4) (ZMod 2)`. -/
theorem FC_422_mem_symplecticGroup : FC_422 ∈ Matrix.symplecticGroup (Fin 4) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff]; ext r c
  rcases r with r | r <;> rcases c with c | c <;> fin_cases r <;> fin_cases c <;> decide

/-- `FC_422ᵀ` also belongs to `Matrix.symplecticGroup (Fin 4) (ZMod 2)`. -/
theorem FC_422_transpose_mem_symplecticGroup :
    FC_422ᵀ ∈ Matrix.symplecticGroup (Fin 4) (ZMod 2) :=
  SymplecticGroup.transpose_mem FC_422_mem_symplecticGroup

/-- `FC_422` has determinant `1` in `ZMod 2`. -/
theorem FC_422_det : FC_422.det = 1 := SymplecticGroup.det_eq_one FC_422_mem_symplecticGroup

/-! ### Section 3: Encoding Unitary `C ∈ SU(16)` and Clifford Conjugation Action -/

private def gaussToComplex (z : ℤ × ℤ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I
private def gaussMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
private def gaussConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)
private lemma gaussToComplex_zero : gaussToComplex (0, 0) = 0 := by simp [gaussToComplex]
private lemma gaussToComplex_neg (z : ℤ × ℤ) : gaussToComplex (-z.1, -z.2) = -gaussToComplex z := by
  simp only [gaussToComplex, Int.cast_neg]; ring
private lemma gaussToComplex_mul (z w : ℤ × ℤ) :
    gaussToComplex (gaussMul z w) = gaussToComplex z * gaussToComplex w := by
  simp only [gaussToComplex, gaussMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  calc ((z.1 : ℂ) * w.1 - z.2 * w.2) + (z.1 * w.2 + z.2 * w.1) * Complex.I
      = (z.1 * w.1 + z.2 * w.2 * (Complex.I * Complex.I)) +
          (z.1 * w.2 + z.2 * w.1) * Complex.I := by rw [Complex.I_mul_I]; ring
    _ = (z.1 + z.2 * Complex.I) * (w.1 + w.2 * Complex.I) := by ring
private lemma gaussToComplex_conj (z : ℤ × ℤ) :
    gaussToComplex (gaussConj z) = star (gaussToComplex z) := by
  simp only [gaussToComplex, gaussConj, Int.cast_neg, Complex.star_def, map_add, map_mul,
    map_intCast, Complex.conj_I]; ring
private lemma gaussToComplex_sum {α : Type*} (s : Finset α) (f : α → ℤ × ℤ) :
    gaussToComplex (∑ x ∈ s, (f x).1, ∑ x ∈ s, (f x).2) = ∑ x ∈ s, gaussToComplex (f x) := by
  simp only [gaussToComplex, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]

private def c422ColA (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => 0  | 1 => 5  | 2 => 13 | 3 => 8  | 4 => 1  | 5 => 4  | 6 => 12 | 7 => 9
  | 8 => 9  | 9 => 12 | 10 => 4 | 11 => 1 | 12 => 8 | 13 => 13 | 14 => 5 | _ => 0
private def c422ColB (i : Fin 16) : Fin 16 :=
  match i.1 with
  | 0 => 2  | 1 => 7  | 2 => 15 | 3 => 10 | 4 => 3  | 5 => 6  | 6 => 14 | 7 => 11
  | 8 => 11 | 9 => 14 | 10 => 6 | 11 => 3 | 12 => 10 | 13 => 15 | 14 => 7 | _ => 2
private def c422ValAZ (i : Fin 16) : ℤ × ℤ :=
  match i.1 with
  | 0 | 5 | 9 | 12 => (1, 0) | 3 | 6 | 10 | 15 => (-1, 0)
  | 2 | 7 | 11 | 14 => (0, 1) | _ => (0, -1)
private def c422ValBZ (i : Fin 16) : ℤ × ℤ :=
  match i.1 with | 0 | 3 | 5 | 6 | 9 | 10 | 12 | 15 => (1, 0) | _ => (0, 1)
private def c422RawZ (i j : Fin 16) : ℤ × ℤ :=
  if j = c422ColA i then c422ValAZ i else if j = c422ColB i then c422ValBZ i else (0, 0)
private def c422Raw : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j ↦ gaussToComplex (c422RawZ i j)

/-- The `16 × 16` Clifford encoding unitary `C ∈ SU(16)` for the `[[4, 2, 2]]` code. -/
def C_422 : Matrix (Fin 16) (Fin 16) ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • c422Raw
private lemma C_422_eq_smul_raw : C_422 = ((1 / Real.sqrt 2 : ℝ) : ℂ) • c422Raw := by simp [C_422]
private lemma c422Raw_conjTranspose_mul : c422Rawᴴ * c422Raw = (2 : ℂ) • 1 := by
  have hdec : ∀ i j : Fin 16,
      (∑ k : Fin 16, (gaussMul (gaussConj (c422RawZ k i)) (c422RawZ k j)).1,
       ∑ k : Fin 16, (gaussMul (gaussConj (c422RawZ k i)) (c422RawZ k j)).2) =
        if i = j then (2, 0) else (0, 0) := by decide
  ext i j; have hij := congrArg gaussToComplex (hdec i j)
  rw [gaussToComplex_sum] at hij; simp only [gaussToComplex_mul, gaussToComplex_conj] at hij
  rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, c422Raw, Matrix.of_apply]; rw [hij]
  by_cases h : i = j <;> simp [h, gaussToComplex]
private lemma c422Raw_mul_conjTranspose : c422Raw * c422Rawᴴ = (2 : ℂ) • 1 := by
  have hdec : ∀ i j : Fin 16,
      (∑ k : Fin 16, (gaussMul (c422RawZ i k) (gaussConj (c422RawZ j k))).1,
       ∑ k : Fin 16, (gaussMul (c422RawZ i k) (gaussConj (c422RawZ j k))).2) =
        if i = j then (2, 0) else (0, 0) := by decide
  ext i j; have hij := congrArg gaussToComplex (hdec i j)
  rw [gaussToComplex_sum] at hij; simp only [gaussToComplex_mul, gaussToComplex_conj] at hij
  rw [Matrix.mul_apply]; simp only [Matrix.conjTranspose_apply, c422Raw, Matrix.of_apply]; rw [hij]
  by_cases h : i = j <;> simp [h, gaussToComplex]
private lemma half_sqrt2_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [h]; push_cast; ring

/-- `C_422` satisfies `Cᴴ * C = 1`. -/
theorem C_422_conjTranspose_mul : C_422ᴴ * C_422 = 1 := by
  rw [C_422_eq_smul_raw, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sqrt2_sq, c422Raw_conjTranspose_mul,
    smul_smul]; norm_num
/-- `C_422` satisfies `C * Cᴴ = 1`. -/
theorem C_422_mul_conjTranspose : C_422 * C_422ᴴ = 1 := by
  rw [C_422_eq_smul_raw, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, half_sqrt2_sq, c422Raw_mul_conjTranspose,
    smul_smul]; norm_num
/-- `C_422` belongs to the unitary group `U(16)`. -/
theorem C_422_mem_unitaryGroup : C_422 ∈ Matrix.unitaryGroup (Fin 16) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; exact C_422_mul_conjTranspose

private def cycle5 (a b c d e : Fin 16) : Equiv.Perm (Fin 16) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d * Equiv.swap d e
private lemma sign_cycle5 (a b c d e : Fin 16)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) :
    Equiv.Perm.sign (cycle5 a b c d e) = 1 := by
  simp only [cycle5, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
    Equiv.Perm.sign_swap hcd, Equiv.Perm.sign_swap hde]; decide
private def cycle7 (a b c d e f g : Fin 16) : Equiv.Perm (Fin 16) :=
  Equiv.swap a b * Equiv.swap b c * Equiv.swap c d *
    Equiv.swap d e * Equiv.swap e f * Equiv.swap f g
private lemma sign_cycle7 (a b c d e f g : Fin 16)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) (hef : e ≠ f) (hfg : f ≠ g) :
    Equiv.Perm.sign (cycle7 a b c d e f g) = 1 := by
  simp only [cycle7, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
    Equiv.Perm.sign_swap hcd, Equiv.Perm.sign_swap hde, Equiv.Perm.sign_swap hef,
    Equiv.Perm.sign_swap hfg]; decide
private def c422SigmaRow : Equiv.Perm (Fin 16) :=
  cycle5 1 15 8 4 2 * cycle5 3 14 7 12 6 * cycle5 5 13 9 11 10
private def c422SigmaCol : Equiv.Perm (Fin 16) :=
  cycle7 1 2 5 15 11 6 8 * cycle7 3 7 10 4 13 14 9
private lemma sign_c422SigmaRow : Equiv.Perm.sign c422SigmaRow = 1 := by
  simp only [c422SigmaRow, map_mul,
    sign_cycle5 1 15 8 4 2 (by decide) (by decide) (by decide) (by decide),
    sign_cycle5 3 14 7 12 6 (by decide) (by decide) (by decide) (by decide),
    sign_cycle5 5 13 9 11 10 (by decide) (by decide) (by decide) (by decide), mul_one]
private lemma sign_c422SigmaCol : Equiv.Perm.sign c422SigmaCol = 1 := by
  simp only [c422SigmaCol, map_mul,
    sign_cycle7 1 2 5 15 11 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    sign_cycle7 3 7 10 4 13 14 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), mul_one]

private def fin2Prod8Equiv : Fin 2 × Fin 8 ≃ Fin 16 :=
  (Equiv.prodComm (Fin 2) (Fin 8)).trans
    ((finProdFinEquiv (m := 8) (n := 2)).trans (finCongr (by decide)))
private def c422BlocksZ (k : Fin 8) (b₁ b₂ : Fin 2) : ℤ × ℤ :=
  match k.1, b₁.1, b₂.1 with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 1 | 5, 0, 0 | 5, 0, 1 | 5, 1, 1 => (1, 0)
  | 0, _, _ | 5, _, _ => (-1, 0)
  | 1, 0, 0 | 4, 0, 0 | 2, 1, 0 | 7, 1, 0 => (0, -1)
  | 1, _, _ | 4, _, _ | 2, _, _ | 7, _, _ => (0, 1)
  | 3, 0, 0 | 6, 0, 0 => (-1, 0) | _, _, _ => (1, 0)
private def c422Blocks (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b₁ b₂ ↦ gaussToComplex (c422BlocksZ k b₁ b₂)

private lemma c422Raw_submatrix_eq_blockDiagonal :
    c422Raw.submatrix (c422SigmaRow ∘ fin2Prod8Equiv) (c422SigmaCol ∘ fin2Prod8Equiv) =
      Matrix.blockDiagonal c422Blocks := by
  have hdec : ∀ (b₁ b₂ : Fin 2) (k₁ k₂ : Fin 8),
      c422RawZ (c422SigmaRow (fin2Prod8Equiv (b₁, k₁))) (c422SigmaCol (fin2Prod8Equiv (b₂, k₂))) =
        if k₁ = k₂ then c422BlocksZ k₁ b₁ b₂ else (0, 0) := by decide
  ext ⟨b₁, k₁⟩ ⟨b₂, k₂⟩; have h := congrArg gaussToComplex (hdec b₁ b₂ k₁ k₂)
  by_cases hk : k₁ = k₂
  · subst hk; simpa [c422Raw, c422Blocks] using h
  · simp only [hk, ite_false, gaussToComplex_zero] at h
    simpa [c422Raw, c422Blocks, Matrix.blockDiagonal_apply, hk] using h

private lemma c422Blocks_det (k : Fin 8) :
    (c422Blocks k).det = if k.1 % 4 < 2 then 2 else -2 := by
  have hdec : ∀ k : Fin 8,
      (gaussMul (c422BlocksZ k 0 0) (c422BlocksZ k 1 1)).1 -
        (gaussMul (c422BlocksZ k 0 1) (c422BlocksZ k 1 0)).1 = (if k.1 % 4 < 2 then 2 else -2) ∧
      (gaussMul (c422BlocksZ k 0 0) (c422BlocksZ k 1 1)).2 -
        (gaussMul (c422BlocksZ k 0 1) (c422BlocksZ k 1 0)).2 = 0 := by decide
  rcases hdec k with ⟨hre, him⟩; rw [Matrix.det_fin_two]
  simp only [c422Blocks, Matrix.of_apply, ← gaussToComplex_mul]
  have hsub : ∀ z w : ℤ × ℤ, gaussToComplex z - gaussToComplex w =
      ((z.1 - w.1 : ℤ) : ℂ) + ((z.2 - w.2 : ℤ) : ℂ) * Complex.I :=
    fun z w ↦ by simp only [gaussToComplex, Int.cast_sub]; ring
  rw [hsub, hre, him]; split_ifs <;> norm_num

private lemma c422Raw_det : c422Raw.det = 256 := by
  have h1 : (c422Raw.submatrix (c422SigmaRow ∘ fin2Prod8Equiv)
      (c422SigmaCol ∘ fin2Prod8Equiv)).det = c422Raw.det := by
    rw [← Matrix.submatrix_submatrix, Matrix.det_submatrix_equiv_self]
    have hperm : c422Raw.submatrix c422SigmaRow c422SigmaCol =
        (c422Raw.submatrix c422SigmaRow id).submatrix id c422SigmaCol :=
      (Matrix.submatrix_submatrix c422Raw c422SigmaRow id id c422SigmaCol).symm
    rw [hperm, Matrix.det_permute', Matrix.det_permute, sign_c422SigmaCol, sign_c422SigmaRow]; simp
  rw [← h1, c422Raw_submatrix_eq_blockDiagonal, Matrix.det_blockDiagonal, Fin.prod_univ_eight]
  simp only [c422Blocks_det, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num

/-- `C_422` has determinant `1`. -/
theorem C_422_det : C_422.det = 1 := by
  rw [C_422_eq_smul_raw, Matrix.det_smul, Fintype.card_fin, c422Raw_det]
  have hpow : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 16 =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 8 := by ring
  rw [hpow, half_sqrt2_sq]; norm_num
/-- `C_422` belongs to the special unitary group `SU(16)`. -/
theorem C_422_mem_specialUnitaryGroup : C_422 ∈ Matrix.specialUnitaryGroup (Fin 16) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨C_422_mem_unitaryGroup, C_422_det⟩

private def pauliBit (a : Fin 4) (b : Fin 2) : Fin 2 := if a = 1 ∨ a = 2 then 1 - b else b
private def pauliPhaseZ (a : Fin 4) (b : Fin 2) : ℤ × ℤ :=
  match a.1, b.1 with | 2, 0 => (0, 1) | 2, 1 => (0, -1) | 3, 1 => (-1, 0) | _, _ => (1, 0)
private lemma pauliMat_apply_gauss (a : Fin 4) (r c : Fin 2) :
    pauliMat a r c = if r = pauliBit a c then gaussToComplex (pauliPhaseZ a c) else 0 := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;>
    simp [pauliMat, pauliBit, pauliPhaseZ, gaussToComplex]
private def p4Col (a₀ a₁ a₂ a₃ : Fin 4) (c : Fin 16) : Fin 16 :=
  ⟨8 * (pauliBit a₀ ⟨c.1 / 8, by omega⟩).1 + 4 * (pauliBit a₁ ⟨(c.1 / 4) % 2, by omega⟩).1 +
    2 * (pauliBit a₂ ⟨(c.1 / 2) % 2, by omega⟩).1 + (pauliBit a₃ ⟨c.1 % 2, by omega⟩).1, by omega⟩
private def p4ValZ (a₀ a₁ a₂ a₃ : Fin 4) (c : Fin 16) : ℤ × ℤ :=
  gaussMul
    (gaussMul (pauliPhaseZ a₀ ⟨c.1 / 8, by omega⟩) (pauliPhaseZ a₁ ⟨(c.1 / 4) % 2, by omega⟩))
    (gaussMul (pauliPhaseZ a₂ ⟨(c.1 / 2) % 2, by omega⟩) (pauliPhaseZ a₃ ⟨c.1 % 2, by omega⟩))

private lemma p4Col_involutive (a₀ a₁ a₂ a₃ : Fin 4) (c : Fin 16) :
    p4Col a₀ a₁ a₂ a₃ (p4Col a₀ a₁ a₂ a₃ c) = c := by
  have hb : ∀ (a : Fin 4) (b : Fin 2), pauliBit a (pauliBit a b) = b := by decide
  have hd0 : (⟨(p4Col a₀ a₁ a₂ a₃ c).1 / 8, by omega⟩ : Fin 2) =
      pauliBit a₀ ⟨c.1 / 8, by omega⟩ := by ext; simp [p4Col]; omega
  have hd1 : (⟨((p4Col a₀ a₁ a₂ a₃ c).1 / 4) % 2, by omega⟩ : Fin 2) =
      pauliBit a₁ ⟨(c.1 / 4) % 2, by omega⟩ := by ext; simp [p4Col]; omega
  have hd2 : (⟨((p4Col a₀ a₁ a₂ a₃ c).1 / 2) % 2, by omega⟩ : Fin 2) =
      pauliBit a₂ ⟨(c.1 / 2) % 2, by omega⟩ := by ext; simp [p4Col]; omega
  have hd3 : (⟨(p4Col a₀ a₁ a₂ a₃ c).1 % 2, by omega⟩ : Fin 2) =
      pauliBit a₃ ⟨c.1 % 2, by omega⟩ := by ext; simp [p4Col]; omega
  ext; change 8 * (pauliBit a₀ ⟨(p4Col a₀ a₁ a₂ a₃ c).1 / 8, _⟩).1 +
    4 * (pauliBit a₁ ⟨((p4Col a₀ a₁ a₂ a₃ c).1 / 4) % 2, _⟩).1 +
    2 * (pauliBit a₂ ⟨((p4Col a₀ a₁ a₂ a₃ c).1 / 2) % 2, _⟩).1 +
    (pauliBit a₃ ⟨(p4Col a₀ a₁ a₂ a₃ c).1 % 2, _⟩).1 = c.1
  rw [hd0, hd1, hd2, hd3, hb, hb, hb, hb]; dsimp only; omega

private lemma pauli4_apply_gauss (a₀ a₁ a₂ a₃ : Fin 4) (r c : Fin 16) :
    pauli4 a₀ a₁ a₂ a₃ r c =
      if r = p4Col a₀ a₁ a₂ a₃ c then gaussToComplex (p4ValZ a₀ a₁ a₂ a₃ c) else 0 := by
  obtain ⟨⟨⟨r₀, r₁⟩, ⟨r₂, r₃⟩⟩, rfl⟩ := fin16ProdEquiv.surjective r
  obtain ⟨⟨⟨c₀, c₁⟩, ⟨c₂, c₃⟩⟩, rfl⟩ := fin16ProdEquiv.surjective c
  have hc0 : (⟨(fin16ProdEquiv ((c₀, c₁), (c₂, c₃))).1 / 8, by omega⟩ : Fin 2) = c₀ := by
    ext; simp [fin16ProdEquiv_val]; omega
  have hc1 : (⟨((fin16ProdEquiv ((c₀, c₁), (c₂, c₃))).1 / 4) % 2, by omega⟩ : Fin 2) = c₁ := by
    ext; simp [fin16ProdEquiv_val]; omega
  have hc2 : (⟨((fin16ProdEquiv ((c₀, c₁), (c₂, c₃))).1 / 2) % 2, by omega⟩ : Fin 2) = c₂ := by
    ext; simp [fin16ProdEquiv_val]; omega
  have hc3 : (⟨(fin16ProdEquiv ((c₀, c₁), (c₂, c₃))).1 % 2, by omega⟩ : Fin 2) = c₃ := by
    ext; simp [fin16ProdEquiv_val]; omega
  have hcol : p4Col a₀ a₁ a₂ a₃ (fin16ProdEquiv ((c₀, c₁), (c₂, c₃))) =
      fin16ProdEquiv ((pauliBit a₀ c₀, pauliBit a₁ c₁), (pauliBit a₂ c₂, pauliBit a₃ c₃)) := by
    ext; dsimp only [p4Col]; rw [hc0, hc1, hc2, hc3, fin16ProdEquiv_val]
  have hval : p4ValZ a₀ a₁ a₂ a₃ (fin16ProdEquiv ((c₀, c₁), (c₂, c₃))) =
      gaussMul (gaussMul (pauliPhaseZ a₀ c₀) (pauliPhaseZ a₁ c₁))
        (gaussMul (pauliPhaseZ a₂ c₂) (pauliPhaseZ a₃ c₃)) := by
    simp only [p4ValZ, hc0, hc1, hc2, hc3]
  simp only [hcol, hval, fin16ProdEquiv.injective.eq_iff, pauli4_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kronecker_apply,
    pauliMat_apply_gauss, Prod.mk.injEq, gaussToComplex_mul]
  by_cases h0 : r₀ = pauliBit a₀ c₀ <;> by_cases h1 : r₁ = pauliBit a₁ c₁ <;>
    by_cases h2 : r₂ = pauliBit a₂ c₂ <;> by_cases h3 : r₃ = pauliBit a₃ c₃ <;>
    simp [h0, h1, h2, h3]

private lemma C_422_conj_pauli4_of_decide (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin 4) (neg : Bool)
    (hdec : ∀ i j : Fin 16, gaussMul (c422RawZ i (p4Col a₀ a₁ a₂ a₃ j)) (p4ValZ a₀ a₁ a₂ a₃ j) =
      let z := gaussMul (p4ValZ b₀ b₁ b₂ b₃ (p4Col b₀ b₁ b₂ b₃ i))
        (c422RawZ (p4Col b₀ b₁ b₂ b₃ i) j)
      if neg then (-z.1, -z.2) else z) :
    C_422 * pauli4 a₀ a₁ a₂ a₃ * C_422ᴴ =
      if neg then -pauli4 b₀ b₁ b₂ b₃ else pauli4 b₀ b₁ b₂ b₃ := by
  have hraw : c422Raw * pauli4 a₀ a₁ a₂ a₃ =
      (if neg then -pauli4 b₀ b₁ b₂ b₃ else pauli4 b₀ b₁ b₂ b₃) * c422Raw := by
    ext i j
    have hlhs : (c422Raw * pauli4 a₀ a₁ a₂ a₃) i j =
        c422Raw i (p4Col a₀ a₁ a₂ a₃ j) * gaussToComplex (p4ValZ a₀ a₁ a₂ a₃ j) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin 16, c422Raw i k * pauli4 a₀ a₁ a₂ a₃ k j =
          if k = p4Col a₀ a₁ a₂ a₃ j then
            c422Raw i (p4Col a₀ a₁ a₂ a₃ j) * gaussToComplex (p4ValZ a₀ a₁ a₂ a₃ j) else 0 :=
        fun k ↦ by rw [pauli4_apply_gauss]; split_ifs with hk <;> simp [hk]
      simp_rw [hterm]; simp
    have hrhs : (pauli4 b₀ b₁ b₂ b₃ * c422Raw) i j =
        gaussToComplex (p4ValZ b₀ b₁ b₂ b₃ (p4Col b₀ b₁ b₂ b₃ i)) *
          c422Raw (p4Col b₀ b₁ b₂ b₃ i) j := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin 16, pauli4 b₀ b₁ b₂ b₃ i k * c422Raw k j =
          if k = p4Col b₀ b₁ b₂ b₃ i then
            gaussToComplex (p4ValZ b₀ b₁ b₂ b₃ (p4Col b₀ b₁ b₂ b₃ i)) *
              c422Raw (p4Col b₀ b₁ b₂ b₃ i) j else 0 := fun k ↦ by
        rw [pauli4_apply_gauss]; by_cases hk : k = p4Col b₀ b₁ b₂ b₃ i
        · subst hk; rw [p4Col_involutive]; simp
        · simp [hk, show i ≠ p4Col b₀ b₁ b₂ b₃ k from fun h ↦ hk (by rw [h, p4Col_involutive])]
      simp_rw [hterm]; simp
    have hZ := congrArg gaussToComplex (hdec i j)
    cases neg
    · simp only [Bool.false_eq_true, ite_false] at hZ ⊢
      rw [hlhs, hrhs]; simpa only [c422Raw, Matrix.of_apply, ← gaussToComplex_mul] using hZ
    · simp only [ite_true, gaussToComplex_neg] at hZ ⊢
      rw [hlhs, Matrix.neg_mul, Matrix.neg_apply, hrhs]
      simpa only [c422Raw, Matrix.of_apply, ← gaussToComplex_mul] using hZ
  have h1 : C_422 * pauli4 a₀ a₁ a₂ a₃ =
      (if neg then -pauli4 b₀ b₁ b₂ b₃ else pauli4 b₀ b₁ b₂ b₃) * C_422 := by
    rw [C_422_eq_smul_raw, Matrix.smul_mul, Matrix.mul_smul, hraw]
  rw [h1, Matrix.mul_assoc, C_422_mul_conjTranspose, Matrix.mul_one]

/-- Clifford conjugation of `X₁` (`pauliX4 0`) by `C_422` yields `X₁ X₂` (`pauli4 1 1 0 0`). -/
theorem C_422_conj_pauliX4_0 : C_422 * pauliX4 0 * C_422ᴴ = pauli4 1 1 0 0 := by
  rw [pauliX4_def, singlePauli4_zero]
  exact C_422_conj_pauli4_of_decide 1 0 0 0 1 1 0 0 false (by decide)
/-- Clifford conjugation of `X₂` (`pauliX4 1`) by `C_422` yields `X₂ X₄` (`pauli4 0 1 0 1`). -/
theorem C_422_conj_pauliX4_1 : C_422 * pauliX4 1 * C_422ᴴ = pauli4 0 1 0 1 := by
  rw [pauliX4_def, singlePauli4_one]
  exact C_422_conj_pauli4_of_decide 0 1 0 0 0 1 0 1 false (by decide)
/-- Clifford conjugation of `X₃` (`pauliX4 2`) by `C_422` yields `Z₁ Z₂ Z₄` (`pauli4 3 3 0 3`). -/
theorem C_422_conj_pauliX4_2 : C_422 * pauliX4 2 * C_422ᴴ = pauli4 3 3 0 3 := by
  rw [pauliX4_def, singlePauli4_two]
  exact C_422_conj_pauli4_of_decide 0 0 1 0 3 3 0 3 false (by decide)
/-- Clifford conjugation of `X₄` (`pauliX4 3`) by `C_422` yields `-Y₁ Z₂ Y₃ Y₄`
(`-pauli4 2 3 2 2`). -/
theorem C_422_conj_pauliX4_3 : C_422 * pauliX4 3 * C_422ᴴ = -pauli4 2 3 2 2 := by
  rw [pauliX4_def, singlePauli4_three]
  exact C_422_conj_pauli4_of_decide 0 0 0 1 2 3 2 2 true (by decide)
/-- Clifford conjugation of `Z₁` (`pauliZ4 0`) by `C_422` yields `Z₁ Z₃` (`pauli4 3 0 3 0`). -/
theorem C_422_conj_pauliZ4_0 : C_422 * pauliZ4 0 * C_422ᴴ = pauli4 3 0 3 0 := by
  rw [pauliZ4_def, singlePauli4_zero]
  exact C_422_conj_pauli4_of_decide 3 0 0 0 3 0 3 0 false (by decide)
/-- Clifford conjugation of `Z₂` (`pauliZ4 1`) by `C_422` yields `Z₃ Z₄` (`pauli4 0 0 3 3`). -/
theorem C_422_conj_pauliZ4_1 : C_422 * pauliZ4 1 * C_422ᴴ = pauli4 0 0 3 3 := by
  rw [pauliZ4_def, singlePauli4_one]
  exact C_422_conj_pauli4_of_decide 0 3 0 0 0 0 3 3 false (by decide)
/-- Clifford conjugation of `Z₃` (`pauliZ4 2`) by `C_422` yields `-X₁ X₂ X₃ X₄`
(`-pauli4 1 1 1 1`). -/
theorem C_422_conj_pauliZ4_2 : C_422 * pauliZ4 2 * C_422ᴴ = -pauli4 1 1 1 1 := by
  rw [pauliZ4_def, singlePauli4_two]
  exact C_422_conj_pauli4_of_decide 0 0 3 0 1 1 1 1 true (by decide)
/-- Clifford conjugation of `Z₄` (`pauliZ4 3`) by `C_422` yields `Z₁ Z₂ Z₃ Z₄`
(`pauli4 3 3 3 3`). -/
theorem C_422_conj_pauliZ4_3 : C_422 * pauliZ4 3 * C_422ᴴ = pauli4 3 3 3 3 := by
  rw [pauliZ4_def, singlePauli4_three]
  exact C_422_conj_pauli4_of_decide 0 0 0 3 3 3 3 3 false (by decide)

/-- Sign factor (`±1`) attached to row `r : Fin 4 ⊕ Fin 4` of `FC_422` under `C_422`
conjugation. -/
def fc422ConjSign : Fin 4 ⊕ Fin 4 → ℂ | Sum.inl 3 | Sum.inr 2 => -1 | _ => 1

/-- Unified binary symplectic row action on `X_q`: for every `q : Fin 4`,
`C_422 * pauliX4 q * C_422ᴴ` equals `fc422ConjSign (Sum.inl q) • symplecticPauli4 ...` extracted
from row `Sum.inl q` of `FC_422`. -/
theorem C_422_conj_pauliX4_symplectic (q : Fin 4) :
     C_422 * pauliX4 q * C_422ᴴ = fc422ConjSign (Sum.inl q) • symplecticPauli4
      (fun j : Fin 4 ↦ FC_422 (Sum.inl q) (Sum.inl j))
      (fun j : Fin 4 ↦ FC_422 (Sum.inl q) (Sum.inr j)) := by
  fin_cases q <;>
    simp [C_422_conj_pauliX4_0, C_422_conj_pauliX4_1, C_422_conj_pauliX4_2, C_422_conj_pauliX4_3,
      symplecticPauli4_eq_pauli4, fc422ConjSign, FC_422, symplecticBitToPauliIdx]

/-- Unified binary symplectic row action on `Z_q`: for every `q : Fin 4`,
`C_422 * pauliZ4 q * C_422ᴴ` equals `fc422ConjSign (Sum.inr q) • symplecticPauli4 ...` extracted
from row `Sum.inr q` of `FC_422`. -/
theorem C_422_conj_pauliZ4_symplectic (q : Fin 4) :
    C_422 * pauliZ4 q * C_422ᴴ = fc422ConjSign (Sum.inr q) • symplecticPauli4
      (fun j : Fin 4 ↦ FC_422 (Sum.inr q) (Sum.inl j))
      (fun j : Fin 4 ↦ FC_422 (Sum.inr q) (Sum.inr j)) := by
  fin_cases q <;>
    simp [C_422_conj_pauliZ4_0, C_422_conj_pauliZ4_1, C_422_conj_pauliZ4_2, C_422_conj_pauliZ4_3,
      symplecticPauli4_eq_pauli4, fc422ConjSign, FC_422, symplecticBitToPauliIdx]

/-! ### Section 4: Canonical `K_{4, 2}`, 2-Qubit CNOT, and Principal-Branch Logical Generator -/

/-- Canonical code-basis permutation matrix `K_{4, 2} ∈ U(16)` for the `[[4, 2, 2]]` code. -/
def K_422 : Matrix (Fin 16) (Fin 16) ℂ := canonicalK 4 2 (by decide)
/-- Definitional formula for `K_422`. -/
theorem K_422_def : K_422 = canonicalK 4 2 (by decide) := by rfl
/-- `K_422` belongs to the unitary group `U(16)`. -/
theorem K_422_mem_unitaryGroup : K_422 ∈ Matrix.unitaryGroup (Fin 16) ℂ :=
  canonicalK_mem_unitaryGroup 4 2 (by decide)
/-- `K_422` is a code-basis isometry in the sense of `IsCodeBasisIsometry`. -/
theorem K_422_isCodeBasisIsometry : IsCodeBasisIsometry (by decide : 2 ≤ 4) K_422 :=
  canonicalK_isCodeBasisIsometry 4 2 (by decide)

/-- Two-qubit controlled-NOT gate `CNOT` acting on computational basis states
`|00⟩ ↦ |00⟩`, `|01⟩ ↦ |01⟩`, `|10⟩ ↦ |11⟩`, `|11⟩ ↦ |10⟩`. -/
def CNOT_2q : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i.1, j.1 with | 0, 0 | 1, 1 | 2, 3 | 3, 2 => 1 | _, _ => 0
private lemma CNOT_2q_eq_submatrix_swap :
    CNOT_2q = (1 : Matrix (Fin 4) (Fin 4) ℂ).submatrix (Equiv.swap (2 : Fin 4) 3) id := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CNOT_2q, Equiv.swap_apply_def, Matrix.one_apply]
/-- `CNOT_2q` belongs to the unitary group `U(4)`. -/
theorem CNOT_2q_mem_unitaryGroup : CNOT_2q ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [CNOT_2q, Matrix.mul_apply, Fin.sum_univ_four]
/-- `CNOT_2q` has determinant `-1`. -/
theorem CNOT_2q_det : CNOT_2q.det = -1 := by
  rw [CNOT_2q_eq_submatrix_swap, Matrix.det_permute,
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3), Matrix.det_one]; simp

/-- Fourth-power identity `(e^{iπ/4})^4 = det(CNOT_2q) = -1` identifying `e^{-iπ/4} CNOT_2q` with
the determinant-normalized gate `CNOT / (det CNOT)^{1/4}`. -/
theorem exp_quarter_pi_I_pow_four_eq_det_CNOT_2q :
    (Complex.exp (Complex.I * Real.pi / 4)) ^ 4 = CNOT_2q.det := by
  rw [CNOT_2q_det, ← Complex.exp_nat_mul]
  have harg : (4 : ℕ) * (Complex.I * (Real.pi : ℂ) / 4) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Principal matrix logarithm `log(e^{-iπ/4} CNOT)` of the determinant-normalized two-qubit CNOT
gate in `SU(4)`. -/
def log_scaled_CNOT : Matrix (Fin 4) (Fin 4) ℂ :=
  PaperLib.LieAlgebra.principalMatrixLog (Complex.exp (-Complex.I * Real.pi / 4) • CNOT_2q)
/-- Definitional formula for `log_scaled_CNOT`. -/
theorem log_scaled_CNOT_def : log_scaled_CNOT =
    PaperLib.LieAlgebra.principalMatrixLog (Complex.exp (-Complex.I * Real.pi / 4) • CNOT_2q) := by
  rfl

/-- Traceless skew-Hermitian logical generator
`H_logical = (i π / 4) (-I ⊗ X - Z ⊗ I + Z ⊗ X) ∈ su(4)` for the two-qubit CNOT gate. -/
def H_logical_CNOT : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I * Real.pi / 4) • (-pauli2 0 1 - pauli2 3 0 + pauli2 3 1)
/-- Definitional formula for `H_logical_CNOT`. -/
theorem H_logical_CNOT_def :
    H_logical_CNOT = (Complex.I * Real.pi / 4) • (-pauli2 0 1 - pauli2 3 0 + pauli2 3 1) := by rfl

/-- `H_logical_CNOT` belongs to `su(4)`. -/
theorem H_logical_CNOT_mem_su : H_logical_CNOT ∈ LieAlgebra.Unitary.su (Fin 4) := by
  rw [LieAlgebra.Unitary.mem_su]; refine ⟨?_, ?_⟩
  · rw [H_logical_CNOT_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, pauli2_conjTranspose,
      pauli2_conjTranspose, pauli2_conjTranspose, ← neg_smul]
    congr 1; simp only [star_div₀, star_mul', Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]; ring
  · rw [H_logical_CNOT_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_neg, pauli2_trace_of_ne (by decide), pauli2_trace_of_ne (by decide),
      pauli2_trace_of_ne (by decide)]; simp

private lemma exp_smul_idempotent {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P)
    (z : ℂ) : NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  let curve : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ 1 + (Complex.exp ((t : ℂ) * z) - 1) • P
  have hcurve_mul : ∀ t : ℝ, curve t * (z • P) = (Complex.exp ((t : ℂ) * z) * z) • P := fun t ↦ by
    simp only [curve, add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
    rw [← add_smul]; congr 1; ring
  have hcurve_deriv : ∀ t : ℝ, HasDerivAt curve (curve t * (z • P)) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * z) - 1)
        (Complex.exp ((t : ℂ) * z) * z) t :=
      ((Complex.hasDerivAt_exp ((t : ℂ) * z)).comp t hlin).sub_const 1
    exact ((hasDerivAt_const t (1 : Matrix (Fin n) (Fin n) ℂ)).add
      (hexp.smul_const P)).congr_deriv (by rw [zero_add, hcurve_mul])
  let g : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp ((-t) • (z • P)) * curve t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hexp_t : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • (z • P)))
        (-(NormedSpace.exp ((-t) • (z • P)) * (z • P))) t :=
      ((hasDerivAt_exp_smul_const (z • P) (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
    refine (hexp_t.mul (hcurve_deriv t)).congr_deriv ?_
    have hcomm_c : (z • P) * curve t = curve t * (z • P) := by
      simp only [curve, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
        Matrix.mul_smul, hP, smul_smul, mul_comm z]
    rw [Matrix.neg_mul, Matrix.mul_assoc, hcomm_c, ← Matrix.mul_assoc, neg_add_cancel]
  have hprod : NormedSpace.exp (-(z • P)) * (1 + (Complex.exp z - 1) • P) = 1 := by
    simpa [g, curve] using is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) 1 0
  calc NormedSpace.exp (z • P)
      = (NormedSpace.exp (z • P) * NormedSpace.exp (-(z • P))) *
          (1 + (Complex.exp z - 1) • P) := by rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
    _ = 1 + (Complex.exp z - 1) • P := by
          rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z • P)).neg_right, add_neg_cancel,
            NormedSpace.exp_zero, Matrix.one_mul]

private def cnotProj : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 4 : ℂ) • (1 - pauli2 0 1 - pauli2 3 0 + pauli2 3 1)
private lemma cnotProj_idem : cnotProj * cnotProj = cnotProj := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cnotProj, pauli2_apply, pauliMat, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four]
    <;> ring
private lemma H_logical_CNOT_eq_proj :
    H_logical_CNOT = (Complex.I * Real.pi) • cnotProj +
      (-Complex.I * Real.pi / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [H_logical_CNOT_def]; ext i j
  simp only [cnotProj, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Matrix exponential of `H_logical_CNOT` equals `e^{-iπ/4} CNOT`. -/
theorem exp_H_logical_CNOT :
    NormedSpace.exp H_logical_CNOT = Complex.exp (-Complex.I * Real.pi / 4) • CNOT_2q := by
  have hP_cnot : (1 : Matrix (Fin 4) (Fin 4) ℂ) - (2 : ℂ) • cnotProj = CNOT_2q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [cnotProj, CNOT_2q, pauli2_apply, pauliMat, Matrix.one_apply] <;> norm_num
  have hexp_one : NormedSpace.exp ((-Complex.I * Real.pi / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      Complex.exp (-Complex.I * Real.pi / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hdiag : (-Complex.I * Real.pi / 4) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.diagonal (fun _ : Fin 4 ↦ -Complex.I * Real.pi / 4) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    ext i j; by_cases h : i = j <;> simp [h]
  rw [H_logical_CNOT_eq_proj, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_smul_idempotent cnotProj cnotProj_idem,
    show Complex.exp (Complex.I * Real.pi) = -1 by rw [mul_comm, Complex.exp_pi_mul_I],
    hexp_one, Matrix.mul_smul, Matrix.mul_one]
  rw [show (1 : Matrix (Fin 4) (Fin 4) ℂ) + (-1 - 1 : ℂ) • cnotProj = CNOT_2q by
    rw [← hP_cnot]; ext i j; simp [sub_eq_add_neg]; ring]

/-- The principal matrix logarithm `log_scaled_CNOT` of `e^{-iπ/4} CNOT_2q` equals
`H_logical_CNOT`. -/
theorem log_scaled_CNOT_eq_H_logical_CNOT : log_scaled_CNOT = H_logical_CNOT := by
  rw [log_scaled_CNOT_def, ← exp_H_logical_CNOT]
  refine PaperLib.LieAlgebra.principalMatrixLog_exp_of_eigenvalue_abs_im_lt_pi fun μ hμ ↦ ?_
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hv : H_logical_CNOT *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  let α : ℂ := -Complex.I * Real.pi / 4; let β : ℂ := 3 * Complex.I * Real.pi / 4
  have ha : H_logical_CNOT - α • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      (Complex.I * Real.pi) • cnotProj := by
    rw [H_logical_CNOT_eq_proj]; exact add_sub_cancel_right _ _
  have hb : H_logical_CNOT - β • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      (Complex.I * Real.pi) • (cnotProj - 1) := by
    rw [H_logical_CNOT_eq_proj]; ext i j
    simp only [β, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]; by_cases hij : i = j <;> simp [hij]; ring
  have hmin : (H_logical_CNOT - α • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
      (H_logical_CNOT - β • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 0 := by
    rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, cnotProj_idem, Matrix.mul_one,
      sub_self, smul_zero, smul_zero]
  have hstepa : (H_logical_CNOT - α • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ v = (μ - α) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hstepb : (H_logical_CNOT - β • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ v = (μ - β) • v := by
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  have hv_quad : ((μ - α) * (μ - β)) • v = 0 := by
    calc ((μ - α) * (μ - β)) • v = (μ - β) • ((μ - α) • v) := by rw [smul_smul, mul_comm]
      _ = (H_logical_CNOT - α • 1) *ᵥ ((H_logical_CNOT - β • 1) *ᵥ v) := by
          rw [hstepb, Matrix.mulVec_smul, hstepa]
      _ = 0 := by rw [Matrix.mulVec_mulVec, hmin, Matrix.zero_mulVec]
  rcases (mul_eq_zero.mp ((smul_eq_zero.mp hv_quad).resolve_right hv_ne)).imp
    sub_eq_zero.mp sub_eq_zero.mp with rfl | rfl
  · rw [show α.im = -Real.pi / 4 by simp [α, div_eq_mul_inv], abs_div, abs_neg,
      abs_of_pos Real.pi_pos]; norm_num; linarith [Real.pi_pos]
  · rw [show β.im = 3 * Real.pi / 4 by simp [β, div_eq_mul_inv], abs_div,
      abs_of_pos (by positivity)]; norm_num; linarith [Real.pi_pos]

/-- Principal-branch traceless projection identity: `H_logical_CNOT` equals
`LieAlgebra.Unitary.tracelessProj log_scaled_CNOT`. -/
theorem H_logical_CNOT_eq_tracelessProj_log_scaled_CNOT :
    H_logical_CNOT = LieAlgebra.Unitary.tracelessProj log_scaled_CNOT := by
  rw [log_scaled_CNOT_eq_H_logical_CNOT,
    LieAlgebra.Unitary.tracelessProj_eq_self_of_trace_eq_zero
      (LieAlgebra.Unitary.trace_eq_zero_of_mem_su H_logical_CNOT_mem_su)]

/-- Principal-branch trace-subtraction identity matching the displayed logical CNOT formula:
`H_logical_CNOT = log_scaled_CNOT - tr(log_scaled_CNOT) • 1`. -/
theorem H_logical_CNOT_eq_log_scaled_CNOT_sub_trace :
    H_logical_CNOT = log_scaled_CNOT - Matrix.trace log_scaled_CNOT • 1 := by
  rw [log_scaled_CNOT_eq_H_logical_CNOT,
    LieAlgebra.Unitary.trace_eq_zero_of_mem_su H_logical_CNOT_mem_su, zero_smul, sub_zero]

end Papers.arxiv_2604_25042
