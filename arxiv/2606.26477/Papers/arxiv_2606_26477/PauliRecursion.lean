module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Guillermo López-Alvarez,
   Victor Alberto Cruz-Barriguete, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "Algebraic structures of the Lindblad equation",
   arXiv:2606.26477 (v1), https://arxiv.org/abs/2606.26477v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26477.StructureConstants
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases

/-!
# Recursive Kronecker Structure Constants and Multi-Qubit Pauli Strings

This module formalizes the Kronecker-product commutator and anticommutator identities (Appendix A),
the general Kronecker product and reindexing of `HermitianBasis` together with the
structure-constant recursion relations for `cConst`, `bConst`, `zConst`, `CMat`, `BMat`, `ZMat`,
and `XMat`, the 1-qubit Pauli basis `pauliBasis1` via `TauCeti.pauli`, and the recursive `nq`-qubit
Pauli string basis `pauliStringBasis` with base-4 indexing and inductive `XMat` orthonormality
from `arXiv:2606.26477v1` (Section 6 and Appendix A).

## Main declarations

* `kronecker_commutator`, `kronecker_anticommutator`: Appendix A Kronecker commutator and
  anticommutator identities.
* `HermitianBasis.kronecker`, `HermitianBasis.reindex`: tensor product and equivalence transport of
  `HermitianBasis`, with structure-constant recursions `cConst_kronecker`, `bConst_kronecker`,
  `zConst_kronecker`, `ZMat_kronecker`, `CMat_kronecker`, `BMat_kronecker`, `XMat_kronecker`, and
  `trace_XMat_kronecker_mul`.
* `pauliMatrix`, `pauliBasis1`, `trace_XMat_pauliBasis1`: 1-qubit normalized Pauli basis via
  `TauCeti.pauli` and the 256-entry base case of `XMat` orthonormality.
* `pauliStringBasis`, `trace_XMat_pauliStringBasis`, `pauliDigitsEquiv`,
  `erratum_pauli_index_bound_paper_counterexample`: inductive `nq`-qubit Pauli string basis,
  repaired base-4 digit bijection, inductive `XMat` orthonormality, and counterexample to the
  binary index bound printed in Section 6.

## Source correspondence

* Appendix A (`app:a`, L1808--1850): Kronecker commutator/anticommutator identities and `cConst`,
  `bConst`, `CMat`, `BMat` recursions.
* Section 6 (`sec:innerproductspaceX`, L1145--1357): Pauli strings, `eq:recforh00`, recursions for
  `zConst`, `ZMat`, `CMat`, `BMat`, `XMat`, `eq:orthoXX00`, 1-qubit base case, and inductive
  orthonormality of `XMat (pauliStringBasis nq)`.

## Formalization Notes

* In Section 6 (L1201--1216), the paper writes the Pauli-string index as a binary sum
  `i = 1 + ∑_{n=1}^{n_q} 2^{n-1} i_n` with `i_n ∈ {0, 1}` ranging over `1, ..., 2^{n_q}` while
  simultaneously using four single-qubit operators `σ_0, σ_1, σ_2, σ_3`. The repaired bijection
  `pauliDigitsEquiv` uses base-4 digits `d : Fin nq → Fin 4` and ranges over `4^{n_q}` elements,
  matching `dim M_{2^{n_q}}(ℂ) = 4^{n_q}`; `erratum_pauli_index_bound_paper_counterexample`
  refutes the printed binary bound for `n_q = 1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_26477

open Complex Matrix
open scoped Kronecker Matrix.Norms.Frobenius

section KroneckerIdentities

private lemma kronecker_mul_kronecker {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (A₂ : Matrix l m ℂ) (A₁ : Matrix l' m' ℂ) (B₂ : Matrix m n ℂ) (B₁ : Matrix m' n' ℂ) :
    (A₂ ⊗ₖ A₁) * (B₂ ⊗ₖ B₁) = (A₂ * B₂) ⊗ₖ (A₁ * B₁) :=
  (Matrix.mul_kronecker_mul A₂ B₂ A₁ B₁).symm

/-- Kronecker-product commutator identity (Appendix A):
`[A₂ ⊗ A₁, B₂ ⊗ B₁] = (1/2) ({A₂, B₂} ⊗ [A₁, B₁] + [A₂, B₂] ⊗ {A₁, B₁})`. -/
theorem kronecker_commutator {κ₂ κ₁ : Type*} [Fintype κ₂] [Fintype κ₁]
    (A₂ B₂ : Matrix κ₂ κ₂ ℂ) (A₁ B₁ : Matrix κ₁ κ₁ ℂ) :
    (A₂ ⊗ₖ A₁) * (B₂ ⊗ₖ B₁) - (B₂ ⊗ₖ B₁) * (A₂ ⊗ₖ A₁) =
      (1 / 2 : ℂ) • ((A₂ * B₂ + B₂ * A₂) ⊗ₖ (A₁ * B₁ - B₁ * A₁) +
        (A₂ * B₂ - B₂ * A₂) ⊗ₖ (A₁ * B₁ + B₁ * A₁)) := by
  rw [kronecker_mul_kronecker, kronecker_mul_kronecker]
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kronecker_apply, smul_eq_mul]
  ring

/-- Kronecker-product anticommutator identity (Appendix A):
`{A₂ ⊗ A₁, B₂ ⊗ B₁} = (1/2) ({A₂, B₂} ⊗ {A₁, B₁} + [A₂, B₂] ⊗ [A₁, B₁])`. -/
theorem kronecker_anticommutator {κ₂ κ₁ : Type*} [Fintype κ₂] [Fintype κ₁]
    (A₂ B₂ : Matrix κ₂ κ₂ ℂ) (A₁ B₁ : Matrix κ₁ κ₁ ℂ) :
    (A₂ ⊗ₖ A₁) * (B₂ ⊗ₖ B₁) + (B₂ ⊗ₖ B₁) * (A₂ ⊗ₖ A₁) =
      (1 / 2 : ℂ) • ((A₂ * B₂ + B₂ * A₂) ⊗ₖ (A₁ * B₁ + B₁ * A₁) +
        (A₂ * B₂ - B₂ * A₂) ⊗ₖ (A₁ * B₁ - B₁ * A₁)) := by
  rw [kronecker_mul_kronecker, kronecker_mul_kronecker]
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kronecker_apply, smul_eq_mul]
  ring

end KroneckerIdentities

section Reindex

private lemma trace_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid R] (e : α ≃ β) (A : Matrix α α R) :
    (A.submatrix e.symm e.symm).trace = A.trace := by
  simp only [trace, diag, submatrix_apply]; exact Equiv.sum_comp e.symm fun i ↦ A i i

variable {κ ι κ' ι' : Type*} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι']

/-- Transport of a `HermitianBasis` along Hilbert-space and basis-index equivalences. -/
def HermitianBasis.reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) :
    HermitianBasis κ' ι' where
  op i' := (b (eι.symm i')).submatrix eκ.symm eκ.symm
  isHermitian i' := by rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, b.conjTranspose_eq]
  trace_mul_self i' := by rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv, b.trace_mul_self]
  trace_mul_ne {i' j'} hij := by
    rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
    exact b.trace_mul_ne (fun h ↦ hij (eι.symm.injective h))
  card_eq := by rw [Fintype.card_congr eι.symm, Fintype.card_congr eκ.symm, b.card_eq]

/-- Pointwise evaluation of `HermitianBasis.reindex`. -/
@[simp] theorem HermitianBasis.reindex_apply (eκ : κ ≃ κ') (eι : ι ≃ ι')
    (b : HermitianBasis κ ι) (i' : ι') :
    (b.reindex eκ eι) i' = (b (eι.symm i')).submatrix eκ.symm eκ.symm := by rfl

/-- Definitional operator family of `HermitianBasis.reindex`. -/
theorem HermitianBasis.reindex_op_def (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) :
    (b.reindex eκ eι).op = fun i' ↦ (b (eι.symm i')).submatrix eκ.symm eκ.symm := by rfl

/-- Reindexing invariance of the Lie structure constants `cConst`. -/
theorem cConst_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι)
    (i' j' k' : ι') :
    cConst (b.reindex eκ eι) i' j' k' = cConst b (eι.symm i') (eι.symm j') (eι.symm k') := by
  have hsub (A B : Matrix κ κ ℂ) : A.submatrix eκ.symm eκ.symm - B.submatrix eκ.symm eκ.symm =
      (A - B).submatrix eκ.symm eκ.symm := rfl
  rw [cConst_def, cConst_def, HermitianBasis.reindex_apply, HermitianBasis.reindex_apply,
    HermitianBasis.reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, hsub,
    submatrix_mul_equiv, trace_submatrix_equiv]

/-- Reindexing invariance of the Jordan structure constants `bConst`. -/
theorem bConst_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι)
    (i' j' k' : ι') :
    bConst (b.reindex eκ eι) i' j' k' = bConst b (eι.symm i') (eι.symm j') (eι.symm k') := by
  have hadd (A B : Matrix κ κ ℂ) : A.submatrix eκ.symm eκ.symm + B.submatrix eκ.symm eκ.symm =
      (A + B).submatrix eκ.symm eκ.symm := rfl
  rw [bConst_def, bConst_def, HermitianBasis.reindex_apply, HermitianBasis.reindex_apply,
    HermitianBasis.reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, hadd,
    submatrix_mul_equiv, trace_submatrix_equiv]

/-- Reindexing invariance of the combined structure constants `zConst`. -/
theorem zConst_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι)
    (i' j' k' : ι') :
    zConst (b.reindex eκ eι) i' j' k' = zConst b (eι.symm i') (eι.symm j') (eι.symm k') := by
  simp only [zConst_def, HermitianBasis.reindex_apply, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv]

/-- Reindexing formula for `CMat`. -/
theorem CMat_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) (k' : ι') :
    CMat (b.reindex eκ eι) k' = (CMat b (eι.symm k')).submatrix eι.symm eι.symm := by
  ext i' j'; simp [cConst_reindex]

/-- Reindexing formula for `BMat`. -/
theorem BMat_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) (k' : ι') :
    BMat (b.reindex eκ eι) k' = (BMat b (eι.symm k')).submatrix eι.symm eι.symm := by
  ext i' j'; simp [bConst_reindex]

/-- Reindexing formula for `ZMat`. -/
theorem ZMat_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) (k' : ι') :
    ZMat (b.reindex eκ eι) k' = (ZMat b (eι.symm k')).submatrix eι.symm eι.symm := by
  ext i' j'; simp [zConst_reindex]

/-- Reindexing formula for `XMat`. -/
theorem XMat_reindex (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι) (k' l' : ι') :
    XMat (b.reindex eκ eι) k' l' =
      (XMat b (eι.symm k') (eι.symm l')).submatrix eι.symm eι.symm := by
  ext i' j'; simp only [XMat_apply, submatrix_apply, HermitianBasis.reindex_apply,
    submatrix_mul_equiv, trace_submatrix_equiv]

/-- Trace invariance of products of `XMat` under basis reindexing. -/
theorem trace_XMat_reindex_mul (eκ : κ ≃ κ') (eι : ι ≃ ι') (b : HermitianBasis κ ι)
    (i' j' k' l' : ι') :
    (XMat (b.reindex eκ eι) i' j' * XMat (b.reindex eκ eι) k' l').trace =
      (XMat b (eι.symm i') (eι.symm j') * XMat b (eι.symm k') (eι.symm l')).trace := by
  rw [XMat_reindex, XMat_reindex, Matrix.submatrix_mul_equiv, trace_submatrix_equiv]

end Reindex

section Kronecker

private lemma trace_basis_commutator {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : HermitianBasis κ ι) (i j k : ι) :
    (b i * (b j * b k - b k * b j)).trace = Complex.I * (cConst b i j k : ℂ) := by
  rw [ofReal_cConst, ← mul_assoc]; simp

variable {κ₂ ι₂ κ₁ ι₁ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype κ₁] [Fintype ι₁]

/-- Kronecker product of two `HermitianBasis` families on `κ₂ × κ₁` indexed by `ι₂ × ι₁`. -/
def HermitianBasis.kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁) :
    HermitianBasis (κ₂ × κ₁) (ι₂ × ι₁) where
  op p := b₂ p.1 ⊗ₖ b₁ p.2
  isHermitian p := by
    rw [IsHermitian, conjTranspose_kronecker, b₂.conjTranspose_eq, b₁.conjTranspose_eq]
  trace_mul_self p := by
    rw [kronecker_mul_kronecker, trace_kronecker, b₂.trace_mul_self, b₁.trace_mul_self, mul_one]
  trace_mul_ne {p q} hpq := by
    rw [kronecker_mul_kronecker, trace_kronecker]
    by_cases h1 : p.1 = q.1
    · rw [b₁.trace_mul_ne (fun h2 ↦ hpq (Prod.ext h1 h2)), mul_zero]
    · rw [b₂.trace_mul_ne h1, zero_mul]
  card_eq := by rw [Fintype.card_prod, Fintype.card_prod, b₂.card_eq, b₁.card_eq, mul_pow]

/-- Pointwise evaluation of `HermitianBasis.kronecker`. -/
@[simp] theorem HermitianBasis.kronecker_apply (b₂ : HermitianBasis κ₂ ι₂)
    (b₁ : HermitianBasis κ₁ ι₁) (p : ι₂ × ι₁) :
    (b₂.kronecker b₁) p = b₂ p.1 ⊗ₖ b₁ p.2 := by rfl

/-- Definitional operator family of `HermitianBasis.kronecker`. -/
theorem HermitianBasis.kronecker_op_def (b₂ : HermitianBasis κ₂ ι₂)
    (b₁ : HermitianBasis κ₁ ι₁) :
    (b₂.kronecker b₁).op = fun p ↦ b₂ p.1 ⊗ₖ b₁ p.2 := by rfl

/-- Kronecker recursion for Lie structure constants (Appendix A):
`c_{i,j,k} = (1/2) (c_{i₂,j₂,k₂} b_{i₁,j₁,k₁} + b_{i₂,j₂,k₂} c_{i₁,j₁,k₁})`. -/
theorem cConst_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (i₂ j₂ k₂ : ι₂) (i₁ j₁ k₁ : ι₁) :
    cConst (b₂.kronecker b₁) (i₂, i₁) (j₂, j₁) (k₂, k₁) =
      (1 / 2 : ℝ) * (cConst b₂ i₂ j₂ k₂ * bConst b₁ i₁ j₁ k₁ +
        bConst b₂ i₂ j₂ k₂ * cConst b₁ i₁ j₁ k₁) := by
  apply Complex.ofReal_injective
  rw [ofReal_cConst, HermitianBasis.kronecker_apply, HermitianBasis.kronecker_apply,
    HermitianBasis.kronecker_apply, kronecker_commutator, Matrix.mul_smul, Matrix.mul_add,
    kronecker_mul_kronecker, kronecker_mul_kronecker, trace_smul, trace_add, trace_kronecker,
    trace_kronecker, smul_eq_mul, ← ofReal_bConst b₂, ← ofReal_bConst b₁,
    trace_basis_commutator b₂, trace_basis_commutator b₁]
  push_cast
  have hI : (-Complex.I) * Complex.I = 1 := by simp
  linear_combination (1 / 2 : ℂ) * ((bConst b₂ i₂ j₂ k₂ : ℂ) * (cConst b₁ i₁ j₁ k₁ : ℂ) +
    (cConst b₂ i₂ j₂ k₂ : ℂ) * (bConst b₁ i₁ j₁ k₁ : ℂ)) * hI

/-- Kronecker recursion for Jordan structure constants (Appendix A):
`b_{i,j,k} = (1/2) (b_{i₂,j₂,k₂} b_{i₁,j₁,k₁} - c_{i₂,j₂,k₂} c_{i₁,j₁,k₁})`. -/
theorem bConst_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (i₂ j₂ k₂ : ι₂) (i₁ j₁ k₁ : ι₁) :
    bConst (b₂.kronecker b₁) (i₂, i₁) (j₂, j₁) (k₂, k₁) =
      (1 / 2 : ℝ) * (bConst b₂ i₂ j₂ k₂ * bConst b₁ i₁ j₁ k₁ -
        cConst b₂ i₂ j₂ k₂ * cConst b₁ i₁ j₁ k₁) := by
  apply Complex.ofReal_injective
  rw [ofReal_bConst, HermitianBasis.kronecker_apply, HermitianBasis.kronecker_apply,
    HermitianBasis.kronecker_apply, kronecker_anticommutator, Matrix.mul_smul, Matrix.mul_add,
    kronecker_mul_kronecker, kronecker_mul_kronecker, trace_smul, trace_add, trace_kronecker,
    trace_kronecker, smul_eq_mul, ← ofReal_bConst b₂, ← ofReal_bConst b₁,
    trace_basis_commutator b₂, trace_basis_commutator b₁]
  push_cast
  linear_combination
    (1 / 2 : ℂ) * (cConst b₂ i₂ j₂ k₂ : ℂ) * (cConst b₁ i₁ j₁ k₁ : ℂ) * Complex.I_sq

/-- Kronecker recursion for the combined structure constants `zConst` (Section 6):
`z_{(i₂,i₁),(j₂,j₁),(k₂,k₁)} = (1/2) z_{i₂,j₂,k₂} z_{i₁,j₁,k₁}`. -/
theorem zConst_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (i₂ j₂ k₂ : ι₂) (i₁ j₁ k₁ : ι₁) :
    zConst (b₂.kronecker b₁) (i₂, i₁) (j₂, j₁) (k₂, k₁) =
      (1 / 2 : ℂ) * (zConst b₂ i₂ j₂ k₂ * zConst b₁ i₁ j₁ k₁) := by
  simp only [zConst_def, HermitianBasis.kronecker_apply, kronecker_mul_kronecker, trace_kronecker]
  ring

/-- Kronecker recursion for `ZMat` (Section 6): `Z_{(k₂,k₁)} = (1/2) Z_{k₂} ⊗ Z_{k₁}`. -/
theorem ZMat_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (k₂ : ι₂) (k₁ : ι₁) :
    ZMat (b₂.kronecker b₁) (k₂, k₁) = (1 / 2 : ℂ) • (ZMat b₂ k₂ ⊗ₖ ZMat b₁ k₁) := by
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [ZMat_apply, zConst_kronecker, Matrix.smul_apply, kronecker_apply, smul_eq_mul]

/-- Kronecker recursion for `CMat` (Section 6 and Appendix A):
`C_{(k₂,k₁)} = (1/2) (C_{k₂} ⊗ B_{k₁} + B_{k₂} ⊗ C_{k₁})`. -/
theorem CMat_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (k₂ : ι₂) (k₁ : ι₁) :
    CMat (b₂.kronecker b₁) (k₂, k₁) =
      (1 / 2 : ℂ) • (CMat b₂ k₂ ⊗ₖ BMat b₁ k₁ + BMat b₂ k₂ ⊗ₖ CMat b₁ k₁) := by
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [CMat_apply, BMat_apply, cConst_kronecker, Matrix.smul_apply, Matrix.add_apply,
    kronecker_apply, smul_eq_mul]
  push_cast; ring

/-- Kronecker recursion for `BMat` (Section 6 and Appendix A):
`B_{(k₂,k₁)} = (1/2) (B_{k₂} ⊗ B_{k₁} - C_{k₂} ⊗ C_{k₁})`. -/
theorem BMat_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (k₂ : ι₂) (k₁ : ι₁) :
    BMat (b₂.kronecker b₁) (k₂, k₁) =
      (1 / 2 : ℂ) • (BMat b₂ k₂ ⊗ₖ BMat b₁ k₁ - CMat b₂ k₂ ⊗ₖ CMat b₁ k₁) := by
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [BMat_apply, CMat_apply, bConst_kronecker, Matrix.smul_apply, Matrix.sub_apply,
    kronecker_apply, smul_eq_mul]
  push_cast; ring

/-- Kronecker recursion for `XMat` (Section 6): `X_{(k₂,k₁),(l₂,l₁)} = X_{k₂,l₂} ⊗ X_{k₁,l₁}`. -/
theorem XMat_kronecker (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (k₂ l₂ : ι₂) (k₁ l₁ : ι₁) :
    XMat (b₂.kronecker b₁) (k₂, k₁) (l₂, l₁) = XMat b₂ k₂ l₂ ⊗ₖ XMat b₁ k₁ l₁ := by
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
  simp only [XMat_apply, HermitianBasis.kronecker_apply, kronecker_mul_kronecker, trace_kronecker,
    kronecker_apply]

/-- Factorization of the Hilbert--Schmidt inner product of `XMat` on a Kronecker basis
(Paper Eq. `eq:orthoXX00`). -/
theorem trace_XMat_kronecker_mul (b₂ : HermitianBasis κ₂ ι₂) (b₁ : HermitianBasis κ₁ ι₁)
    (i₂ j₂ i₂' j₂' : ι₂) (i₁ j₁ i₁' j₁' : ι₁) :
    (XMat (b₂.kronecker b₁) (i₂, i₁) (j₂, j₁) *
        XMat (b₂.kronecker b₁) (i₂', i₁') (j₂', j₁')).trace =
      (XMat b₂ i₂ j₂ * XMat b₂ i₂' j₂').trace * (XMat b₁ i₁ j₁ * XMat b₁ i₁' j₁').trace := by
  rw [XMat_kronecker, XMat_kronecker, kronecker_mul_kronecker, Matrix.trace_kronecker]

end Kronecker

section OneQubitPauliBasis

/-- The unnormalized single-qubit Pauli operators `σ₀ = I₂`, `σ₁ = σ_x`, `σ₂ = σ_y`,
`σ₃ = σ_z` expressed via `TauCeti.pauli`. -/
def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => TauCeti.pauli ![1, 0, 0]
  | 2 => TauCeti.pauli ![0, 1, 0]
  | 3 => TauCeti.pauli ![0, 0, 1]

/-- Definitional formula for `pauliMatrix`. -/
theorem pauliMatrix_def : pauliMatrix = fun k : Fin 4 ↦
    match k with
    | 0 => 1 | 1 => TauCeti.pauli ![1, 0, 0] | 2 => TauCeti.pauli ![0, 1, 0]
    | 3 => TauCeti.pauli ![0, 0, 1] := by rfl

/-- `pauliMatrix 0` is the `2 × 2` identity matrix. -/
@[simp] theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by rfl

/-- `pauliMatrix 1` is `σ_x = TauCeti.pauli ![1, 0, 0]`. -/
@[simp] theorem pauliMatrix_one : pauliMatrix 1 = TauCeti.pauli ![1, 0, 0] := by rfl

/-- `pauliMatrix 2` is `σ_y = TauCeti.pauli ![0, 1, 0]`. -/
@[simp] theorem pauliMatrix_two : pauliMatrix 2 = TauCeti.pauli ![0, 1, 0] := by rfl

/-- `pauliMatrix 3` is `σ_z = TauCeti.pauli ![0, 0, 1]`. -/
@[simp] theorem pauliMatrix_three : pauliMatrix 3 = TauCeti.pauli ![0, 0, 1] := by rfl

/-- Explicit `2 × 2` matrix entries of `σ₁ = !![0, 1; 1, 0]`. -/
theorem pauliMatrix_one_eq_matrix : pauliMatrix 1 = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliMatrix_one, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` matrix entries of `σ₂ = !![0, -i; i, 0]`. -/
theorem pauliMatrix_two_eq_matrix : pauliMatrix 2 = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  rw [pauliMatrix_two, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `2 × 2` matrix entries of `σ₃ = !![1, 0; 0, -1]`. -/
theorem pauliMatrix_three_eq_matrix : pauliMatrix 3 = !![(1 : ℂ), 0; 0, -1] := by
  rw [pauliMatrix_three, TauCeti.pauli_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every `pauliMatrix k` is Hermitian. -/
theorem pauliMatrix_isHermitian (k : Fin 4) : (pauliMatrix k).IsHermitian := by
  fin_cases k <;> first | exact Matrix.isHermitian_one | exact TauCeti.isHermitian_pauli _

/-- Hilbert--Schmidt orthogonality of `pauliMatrix`: `tr(σ_i σ_j) = 2 δ_{i,j}`. -/
theorem trace_pauliMatrix_mul (i j : Fin 4) :
    (pauliMatrix i * pauliMatrix j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]

/-- The 1-qubit orthonormal Hermitian Pauli basis `h_k^1 = (1 / √2) σ_k` for `M₂(ℂ)`. -/
def pauliBasis1 : HermitianBasis (Fin 2) (Fin 4) where
  op k := ((Real.sqrt 2)⁻¹ : ℂ) • pauliMatrix k
  isHermitian k := by rw [IsHermitian, conjTranspose_smul, (pauliMatrix_isHermitian k).eq]; simp
  trace_mul_self k := by
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pauliMatrix_mul, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← ofReal_inv, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← mul_assoc, hsq]; norm_num
  trace_mul_ne {i j} hij := by
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pauliMatrix_mul, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h), mul_zero, mul_zero]
  card_eq := by norm_num

/-- Pointwise evaluation of `pauliBasis1`. -/
@[simp] theorem pauliBasis1_apply (k : Fin 4) :
    pauliBasis1 k = ((Real.sqrt 2)⁻¹ : ℂ) • pauliMatrix k := by rfl

/-- Definitional operator family of `pauliBasis1`. -/
theorem pauliBasis1_op_def :
    pauliBasis1.op = fun k ↦ ((Real.sqrt 2)⁻¹ : ℂ) • pauliMatrix k := by rfl

/-- The `0`-th element of `pauliBasis1` is `(√(card (Fin 2)))⁻¹ • 1`. -/
theorem pauliBasis1_zero : pauliBasis1 0 =
    ((Real.sqrt (Fintype.card (Fin 2)))⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp

/-- Base-case Hilbert--Schmidt orthonormality of all 256 index pairs for `XMat pauliBasis1`
(Paper Eq. `eq:orthoXX00` for `n_q = 1`, proved directly via `trace_XMat_mul_XMat`). -/
theorem trace_XMat_pauliBasis1 (i₁ j₁ i₁' j₁' : Fin 4) :
    (XMat pauliBasis1 i₁ j₁ * XMat pauliBasis1 i₁' j₁').trace =
      if i₁ = i₁' ∧ j₁ = j₁' then 1 else 0 :=
  trace_XMat_mul_XMat pauliBasis1 i₁ j₁ i₁' j₁'

end OneQubitPauliBasis

section PauliStringsAndBase4

private def baseProdEquiv (base : ℕ) (hbase : 0 < base) (nq : ℕ) :
    Fin (base ^ nq) × Fin base ≃ Fin (base ^ (nq + 1)) where
  toFun p := ⟨base * p.1.val + p.2.val, by
    have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; nlinarith⟩
  invFun n := (⟨n.val / base, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using n.isLt)⟩,
    ⟨n.val % base, Nat.mod_lt n.val hbase⟩)
  left_inv p := by
    ext
    · simp only; rw [Nat.mul_add_div hbase, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv n := by ext; exact Nat.div_add_mod n.val base

/-- Base-4 index bijection `Fin (4 ^ nq) × Fin 4 ≃ Fin (4 ^ (nq + 1))` mapping `(i₂, i₁)` to
`4 * i₂ + i₁`, splitting off the least significant base-4 digit `i₁`. -/
def pauliProdEquiv (nq : ℕ) : Fin (4 ^ nq) × Fin 4 ≃ Fin (4 ^ (nq + 1)) :=
  baseProdEquiv 4 (by norm_num) nq

/-- Numeric value of `pauliProdEquiv nq (i₂, i₁)`: `4 * i₂ + i₁`. -/
theorem pauliProdEquiv_val (nq : ℕ) (p : Fin (4 ^ nq) × Fin 4) :
    (pauliProdEquiv nq p).val = 4 * p.1.val + p.2.val := by rfl

/-- Inverse formula for `pauliProdEquiv`: `n ↦ (n / 4, n % 4)`. -/
theorem pauliProdEquiv_symm_val (nq : ℕ) (n : Fin (4 ^ (nq + 1))) :
    ((pauliProdEquiv nq).symm n).1.val = n.val / 4 ∧
      ((pauliProdEquiv nq).symm n).2.val = n.val % 4 := ⟨rfl, rfl⟩

/-- `pauliProdEquiv` maps `(0, 0)` to `0`. -/
@[simp] theorem pauliProdEquiv_zero (nq : ℕ) :
    pauliProdEquiv nq (0, 0) = 0 := by ext; simp [pauliProdEquiv_val]

/-- The inverse of `pauliProdEquiv` maps `0` to `(0, 0)`. -/
@[simp] theorem pauliProdEquiv_symm_zero (nq : ℕ) :
    (pauliProdEquiv nq).symm 0 = (0, 0) := by ext <;> simp [pauliProdEquiv_symm_val]

/-- Binary Hilbert-space index bijection `Fin (2 ^ nq) × Fin 2 ≃ Fin (2 ^ (nq + 1))` mapping
`(a, b)` to `2 * a + b`. -/
def qubitProdEquiv (nq : ℕ) : Fin (2 ^ nq) × Fin 2 ≃ Fin (2 ^ (nq + 1)) :=
  baseProdEquiv 2 (by norm_num) nq

/-- Numeric value of `qubitProdEquiv nq (a, b)`: `2 * a + b`. -/
theorem qubitProdEquiv_val (nq : ℕ) (p : Fin (2 ^ nq) × Fin 2) :
    (qubitProdEquiv nq p).val = 2 * p.1.val + p.2.val := by rfl

/-- Inverse formula for `qubitProdEquiv`: `n ↦ (n / 2, n % 2)`. -/
theorem qubitProdEquiv_symm_val (nq : ℕ) (n : Fin (2 ^ (nq + 1))) :
    ((qubitProdEquiv nq).symm n).1.val = n.val / 2 ∧
      ((qubitProdEquiv nq).symm n).2.val = n.val % 2 := ⟨rfl, rfl⟩

/-- `qubitProdEquiv` maps `(0, 0)` to `0`. -/
@[simp] theorem qubitProdEquiv_zero (nq : ℕ) :
    qubitProdEquiv nq (0, 0) = 0 := by ext; simp [qubitProdEquiv_val]

/-- The inverse of `qubitProdEquiv` maps `0` to `(0, 0)`. -/
@[simp] theorem qubitProdEquiv_symm_zero (nq : ℕ) :
    (qubitProdEquiv nq).symm 0 = (0, 0) := by ext <;> simp [qubitProdEquiv_symm_val]

/-- The recursive `nq`-qubit orthonormal Hermitian Pauli-string basis on
`Matrix (Fin (2 ^ nq)) (Fin (2 ^ nq)) ℂ` (Paper Eq. `eq:recforh00`). -/
def pauliStringBasis : (nq : ℕ) → HermitianBasis (Fin (2 ^ nq)) (Fin (4 ^ nq))
  | 0 =>
    { op := fun _ ↦ (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
      isHermitian := fun _ ↦ Matrix.isHermitian_one
      trace_mul_self := fun _ ↦ by simp
      trace_mul_ne := fun {i j} hij ↦
        False.elim (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega)))
      card_eq := by simp }
  | nq + 1 =>
    ((pauliStringBasis nq).kronecker pauliBasis1).reindex (qubitProdEquiv nq) (pauliProdEquiv nq)

/-- Base case `nq = 0` of `pauliStringBasis`: the unique basis matrix is `1`. -/
@[simp] theorem pauliStringBasis_base_apply (i : Fin (4 ^ 0)) : pauliStringBasis 0 i = 1 := by rfl

/-- Recursive step of `pauliStringBasis` at index `i` (Paper Eq. `eq:recforh00`). -/
@[simp] theorem pauliStringBasis_succ_apply (nq : ℕ) (i : Fin (4 ^ (nq + 1))) :
    pauliStringBasis (nq + 1) i =
      (pauliStringBasis nq ((pauliProdEquiv nq).symm i).1 ⊗ₖ
          pauliBasis1 ((pauliProdEquiv nq).symm i).2).submatrix
        (qubitProdEquiv nq).symm (qubitProdEquiv nq).symm := by rfl

/-- Recursive step of `pauliStringBasis` evaluated at paired index `pauliProdEquiv nq (i₂, i₁)`:
`h_i^{n_q + 1} = h_{i₂}^{n_q} ⊗ h_{i₁}^1` up to the canonical Hilbert-space reindexing. -/
theorem pauliStringBasis_succ_prod (nq : ℕ) (i₂ : Fin (4 ^ nq)) (i₁ : Fin 4) :
    pauliStringBasis (nq + 1) (pauliProdEquiv nq (i₂, i₁)) =
      (pauliStringBasis nq i₂ ⊗ₖ pauliBasis1 i₁).submatrix
        (qubitProdEquiv nq).symm (qubitProdEquiv nq).symm := by simp

/-- At `nq = 1`, `pauliStringBasis 1` agrees with `pauliBasis1`. -/
theorem pauliStringBasis_one_apply (k : Fin 4) : pauliStringBasis 1 k = pauliBasis1 k := by
  ext r s
  have hk : ((pauliProdEquiv 0).symm k).2 = k := by
    ext; rw [(pauliProdEquiv_symm_val 0 k).2]; exact Nat.mod_eq_of_lt k.isLt
  have hq (x : Fin (2 ^ 1)) : (qubitProdEquiv 0).symm x = (0, x) := by
    ext
    · have := ((qubitProdEquiv 0).symm x).1.isLt; change _ = 0; omega
    · rw [(qubitProdEquiv_symm_val 0 x).2]; exact Nat.mod_eq_of_lt x.isLt
  rw [pauliStringBasis_succ_apply, hk, pauliStringBasis_base_apply, submatrix_apply,
    hq r, hq s, kronecker_apply, one_apply_eq, one_mul]

/-- The `0`-th element of `pauliStringBasis nq` is the normalized identity matrix
`(√(card (Fin (2 ^ nq))))⁻¹ • 1`. -/
theorem pauliStringBasis_zero_eq (nq : ℕ) :
    pauliStringBasis nq 0 =
      ((Real.sqrt (Fintype.card (Fin (2 ^ nq))))⁻¹ : ℂ) •
        (1 : Matrix (Fin (2 ^ nq)) (Fin (2 ^ nq)) ℂ) := by
  induction nq with
  | zero => simp
  | succ nq ih =>
    rw [pauliStringBasis_succ_apply, pauliProdEquiv_symm_zero, ih, pauliBasis1_zero,
      smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
    change (((Real.sqrt (Fintype.card (Fin (2 ^ nq))))⁻¹ : ℂ) *
        ((Real.sqrt (Fintype.card (Fin 2)))⁻¹ : ℂ)) •
        ((1 : Matrix (Fin (2 ^ nq) × Fin 2) (Fin (2 ^ nq) × Fin 2) ℂ)).submatrix
          (qubitProdEquiv nq).symm (qubitProdEquiv nq).symm = _
    rw [Matrix.submatrix_one_equiv]; congr 1; simp only [Fintype.card_fin]
    have hsqrt : Real.sqrt (2 ^ (nq + 1) : ℝ) = Real.sqrt (2 ^ nq : ℝ) * Real.sqrt 2 := by
      rw [pow_succ, ← Real.sqrt_mul (by positivity)]
    push_cast; rw [hsqrt, Complex.ofReal_mul, mul_inv]

/-- Recursive formula for `XMat (pauliStringBasis (nq + 1))` as the `pauliProdEquiv nq`-reindexing
of `XMat (pauliStringBasis nq) ⊗ₖ XMat pauliBasis1` (Section 6). -/
theorem XMat_pauliStringBasis_succ (nq : ℕ) (k l : Fin (4 ^ (nq + 1))) :
    XMat (pauliStringBasis (nq + 1)) k l =
      (XMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ((pauliProdEquiv nq).symm l).1 ⊗ₖ
        XMat pauliBasis1 ((pauliProdEquiv nq).symm k).2
          ((pauliProdEquiv nq).symm l).2).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  rw [show pauliStringBasis (nq + 1) = ((pauliStringBasis nq).kronecker pauliBasis1).reindex
    (qubitProdEquiv nq) (pauliProdEquiv nq) from rfl, XMat_reindex, XMat_kronecker]

/-- Paired-index variant of `XMat_pauliStringBasis_succ`:
`X^{n_q+1}_{(k₂,k₁),(l₂,l₁)} = X^{n_q}_{k₂,l₂} ⊗ X^1_{k₁,l₁}` up to index flattening. -/
theorem XMat_pauliStringBasis_succ_prod (nq : ℕ) (k₂ l₂ : Fin (4 ^ nq)) (k₁ l₁ : Fin 4) :
    XMat (pauliStringBasis (nq + 1)) (pauliProdEquiv nq (k₂, k₁)) (pauliProdEquiv nq (l₂, l₁)) =
      (XMat (pauliStringBasis nq) k₂ l₂ ⊗ₖ XMat pauliBasis1 k₁ l₁).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by simp [XMat_pauliStringBasis_succ]

/-- Recursive formula for `ZMat (pauliStringBasis (nq + 1))` (Paper L1243):
`Z_k^{n_q+1} = (1/2) (Z_{k₂}^{n_q} ⊗ Z_{k₁}^1)` up to base-4 index flattening. -/
theorem ZMat_pauliStringBasis_succ (nq : ℕ) (k : Fin (4 ^ (nq + 1))) :
    ZMat (pauliStringBasis (nq + 1)) k =
      ((1 / 2 : ℂ) • (ZMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ⊗ₖ
          ZMat pauliBasis1 ((pauliProdEquiv nq).symm k).2)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  rw [show pauliStringBasis (nq + 1) = ((pauliStringBasis nq).kronecker pauliBasis1).reindex
    (qubitProdEquiv nq) (pauliProdEquiv nq) from rfl, ZMat_reindex, ZMat_kronecker]

/-- Paired-index variant of `ZMat_pauliStringBasis_succ`. -/
theorem ZMat_pauliStringBasis_succ_prod (nq : ℕ) (k₂ : Fin (4 ^ nq)) (k₁ : Fin 4) :
    ZMat (pauliStringBasis (nq + 1)) (pauliProdEquiv nq (k₂, k₁)) =
      ((1 / 2 : ℂ) • (ZMat (pauliStringBasis nq) k₂ ⊗ₖ ZMat pauliBasis1 k₁)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  simp [ZMat_pauliStringBasis_succ]

/-- Recursive formula for `CMat (pauliStringBasis (nq + 1))` (Paper L1254, L1836):
`C_k^{n_q+1} = (1/2) (C_{k₂}^{n_q} ⊗ B_{k₁}^1 + B_{k₂}^{n_q} ⊗ C_{k₁}^1)` up to flattening. -/
theorem CMat_pauliStringBasis_succ (nq : ℕ) (k : Fin (4 ^ (nq + 1))) :
    CMat (pauliStringBasis (nq + 1)) k =
      ((1 / 2 : ℂ) •
          (CMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ⊗ₖ
              BMat pauliBasis1 ((pauliProdEquiv nq).symm k).2 +
            BMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ⊗ₖ
              CMat pauliBasis1 ((pauliProdEquiv nq).symm k).2)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  rw [show pauliStringBasis (nq + 1) = ((pauliStringBasis nq).kronecker pauliBasis1).reindex
    (qubitProdEquiv nq) (pauliProdEquiv nq) from rfl, CMat_reindex, CMat_kronecker]

/-- Paired-index variant of `CMat_pauliStringBasis_succ`. -/
theorem CMat_pauliStringBasis_succ_prod (nq : ℕ) (k₂ : Fin (4 ^ nq)) (k₁ : Fin 4) :
    CMat (pauliStringBasis (nq + 1)) (pauliProdEquiv nq (k₂, k₁)) =
      ((1 / 2 : ℂ) •
          (CMat (pauliStringBasis nq) k₂ ⊗ₖ BMat pauliBasis1 k₁ +
            BMat (pauliStringBasis nq) k₂ ⊗ₖ CMat pauliBasis1 k₁)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  simp [CMat_pauliStringBasis_succ]

/-- Recursive formula for `BMat (pauliStringBasis (nq + 1))` (Paper L1256, L1838):
`B_k^{n_q+1} = (1/2) (B_{k₂}^{n_q} ⊗ B_{k₁}^1 - C_{k₂}^{n_q} ⊗ C_{k₁}^1)` up to flattening. -/
theorem BMat_pauliStringBasis_succ (nq : ℕ) (k : Fin (4 ^ (nq + 1))) :
    BMat (pauliStringBasis (nq + 1)) k =
      ((1 / 2 : ℂ) •
          (BMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ⊗ₖ
              BMat pauliBasis1 ((pauliProdEquiv nq).symm k).2 -
            CMat (pauliStringBasis nq) ((pauliProdEquiv nq).symm k).1 ⊗ₖ
              CMat pauliBasis1 ((pauliProdEquiv nq).symm k).2)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  rw [show pauliStringBasis (nq + 1) = ((pauliStringBasis nq).kronecker pauliBasis1).reindex
    (qubitProdEquiv nq) (pauliProdEquiv nq) from rfl, BMat_reindex, BMat_kronecker]

/-- Paired-index variant of `BMat_pauliStringBasis_succ`. -/
theorem BMat_pauliStringBasis_succ_prod (nq : ℕ) (k₂ : Fin (4 ^ nq)) (k₁ : Fin 4) :
    BMat (pauliStringBasis (nq + 1)) (pauliProdEquiv nq (k₂, k₁)) =
      ((1 / 2 : ℂ) •
          (BMat (pauliStringBasis nq) k₂ ⊗ₖ BMat pauliBasis1 k₁ -
            CMat (pauliStringBasis nq) k₂ ⊗ₖ CMat pauliBasis1 k₁)).submatrix
        (pauliProdEquiv nq).symm (pauliProdEquiv nq).symm := by
  simp [BMat_pauliStringBasis_succ]

/-- Inductive Hilbert--Schmidt orthonormality of `XMat (pauliStringBasis nq)` for every qubit
count `nq` (Paper Eq. `eq:orthoXX00` and Section 6 induction). -/
theorem trace_XMat_pauliStringBasis (nq : ℕ) (i j i' j' : Fin (4 ^ nq)) :
    (XMat (pauliStringBasis nq) i j * XMat (pauliStringBasis nq) i' j').trace =
      if i = i' ∧ j = j' then 1 else 0 := by
  induction nq with
  | zero =>
    have hz (x : Fin (4 ^ 0)) : x = 0 := Fin.ext (by have := x.isLt; omega)
    rw [hz i, hz j, hz i', hz j']; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  | succ nq ih =>
    rw [show pauliStringBasis (nq + 1) = ((pauliStringBasis nq).kronecker pauliBasis1).reindex
      (qubitProdEquiv nq) (pauliProdEquiv nq) from rfl,
      trace_XMat_reindex_mul, trace_XMat_kronecker_mul, ih, trace_XMat_pauliBasis1]
    have hiff : (((pauliProdEquiv nq).symm i).1 = ((pauliProdEquiv nq).symm i').1 ∧
        ((pauliProdEquiv nq).symm j).1 = ((pauliProdEquiv nq).symm j').1) ∧
        (((pauliProdEquiv nq).symm i).2 = ((pauliProdEquiv nq).symm i').2 ∧
        ((pauliProdEquiv nq).symm j).2 = ((pauliProdEquiv nq).symm j').2) ↔ i = i' ∧ j = j' :=
      ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨(pauliProdEquiv nq).symm.injective (Prod.ext h1 h3),
          (pauliProdEquiv nq).symm.injective (Prod.ext h2 h4)⟩,
        fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    split_ifs with h1 h2 h2 <;> simp_all

/-- Orthonormality of `XMatBasis (pauliStringBasis nq)` as an orthonormal Hermitian basis of
`Matrix (Fin (4 ^ nq)) (Fin (4 ^ nq)) ℂ` (Section 6 conclusion). -/
theorem pauliXMatBasis_orthonormal (nq : ℕ) :
    Orthonormal ℂ (XMatBasis (pauliStringBasis nq) :
      Fin (4 ^ nq) × Fin (4 ^ nq) → Matrix (Fin (4 ^ nq)) (Fin (4 ^ nq)) ℂ) :=
  (XMatBasis (pauliStringBasis nq)).orthonormal

/-- Base-4 digit bijection `(Fin nq → Fin 4) ≃ Fin (4 ^ nq)` repairing the binary-digit
notation printed in Section 6 (L1201--1216). -/
def pauliDigitsEquiv : (nq : ℕ) → (Fin nq → Fin 4) ≃ Fin (4 ^ nq)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun d ↦ funext fun r ↦ r.elim0
      right_inv := fun i ↦ Fin.ext (by have := i.isLt; omega) }
  | nq + 1 =>
    { toFun := fun d ↦ pauliProdEquiv nq (pauliDigitsEquiv nq (Fin.tail d), d 0)
      invFun := fun i ↦ Fin.cons ((pauliProdEquiv nq).symm i).2
        ((pauliDigitsEquiv nq).symm ((pauliProdEquiv nq).symm i).1)
      left_inv := fun d ↦ by simp only [Equiv.symm_apply_apply, Fin.cons_self_tail]
      right_inv := fun i ↦ by
        simp only [Fin.tail_cons, Fin.cons_zero, Equiv.apply_symm_apply, Prod.mk.eta] }

/-- Base case `nq = 0` of `pauliDigitsEquiv`. -/
theorem pauliDigitsEquiv_zero (d : Fin 0 → Fin 4) : pauliDigitsEquiv 0 d = 0 := by rfl

/-- Recursive step of `pauliDigitsEquiv`. -/
@[simp] theorem pauliDigitsEquiv_succ_apply (nq : ℕ) (d : Fin (nq + 1) → Fin 4) :
    pauliDigitsEquiv (nq + 1) d = pauliProdEquiv nq (pauliDigitsEquiv nq (Fin.tail d), d 0) := by
  rfl

/-- Explicit base-4 positional value formula:
`(pauliDigitsEquiv nq d).val = ∑ r : Fin nq, 4 ^ r.val * (d r).val`. -/
theorem pauliDigitsEquiv_val (nq : ℕ) (d : Fin nq → Fin 4) :
    (pauliDigitsEquiv nq d).val = ∑ r : Fin nq, 4 ^ r.val * (d r).val := by
  induction nq with
  | zero => simp
  | succ nq ih =>
    rw [pauliDigitsEquiv_succ_apply, pauliProdEquiv_val, ih, Fin.sum_univ_succ]
    simp only [Fin.tail_def, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Finset.mul_sum]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ']; ring

/-- Recursive Pauli-string expansion in base-4 digit coordinates `d : Fin (nq + 1) → Fin 4`. -/
theorem pauliStringBasis_digits_succ (nq : ℕ) (d : Fin (nq + 1) → Fin 4) :
    pauliStringBasis (nq + 1) (pauliDigitsEquiv (nq + 1) d) =
      (pauliStringBasis nq (pauliDigitsEquiv nq (Fin.tail d)) ⊗ₖ pauliBasis1 (d 0)).submatrix
        (qubitProdEquiv nq).symm (qubitProdEquiv nq).symm := by
  rw [pauliDigitsEquiv_succ_apply, pauliStringBasis_succ_prod]

/-- Every 1-based base-4 Pauli-string index `1 + ∑ r, 4 ^ r.val * (d r).val` lies in
`{1, ..., 4 ^ nq}`. -/
theorem pauliDigits_oneBased_bounds (nq : ℕ) (d : Fin nq → Fin 4) :
    1 ≤ 1 + ∑ r : Fin nq, 4 ^ r.val * (d r).val ∧
      1 + ∑ r : Fin nq, 4 ^ r.val * (d r).val ≤ 4 ^ nq := by
  have hval := (pauliDigitsEquiv nq d).isLt; rw [pauliDigitsEquiv_val] at hval; omega

/-- Every integer `k ∈ {1, ..., 4 ^ nq}` has a unique base-4 representation
`1 + ∑ r : Fin nq, 4 ^ r.val * (d r).val = k`. -/
theorem pauliDigits_oneBased_existsUnique (nq k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 4 ^ nq) :
    ∃! d : Fin nq → Fin 4, 1 + ∑ r : Fin nq, 4 ^ r.val * (d r).val = k := by
  let idx : Fin (4 ^ nq) := ⟨k - 1, by omega⟩
  refine ⟨(pauliDigitsEquiv nq).symm idx, ?_, fun d hd ↦ ?_⟩
  · have hv : (pauliDigitsEquiv nq ((pauliDigitsEquiv nq).symm idx)).val = k - 1 := by simp [idx]
    rw [pauliDigitsEquiv_val] at hv; omega
  · apply (pauliDigitsEquiv nq).injective
    exact Fin.ext (by rw [pauliDigitsEquiv_val, Equiv.apply_symm_apply]; change _ = k - 1; omega)

/-- Counterexample refuting the binary index bound `i = 1 + ∑_{n=1}^{n_q} 2^{n-1} i_n` with
`i_n ∈ {0, 1}` (`i = 1, ..., 2^{n_q}`) printed in Section 6 (L1201--1216) for `n_q = 1`:
no binary tuple `d : Fin 1 → Fin 2` yields `3` or `4`, and no `HermitianBasis (Fin (2 ^ 1))
(Fin (2 ^ 1))` can exist because a 1-qubit Liouville basis requires `4^1 = 4` elements rather than
`2^1 = 2`. -/
theorem erratum_pauli_index_bound_paper_counterexample :
    (¬ ∃ d : Fin 1 → Fin 2, 1 + ∑ r : Fin 1, 2 ^ r.val * (d r).val = 3) ∧
      (¬ ∃ d : Fin 1 → Fin 2, 1 + ∑ r : Fin 1, 2 ^ r.val * (d r).val = 4) ∧
      ¬ Nonempty (HermitianBasis (Fin (2 ^ 1)) (Fin (2 ^ 1))) := by
  have hne (m : ℕ) (hm : 3 ≤ m) :
      ¬ ∃ d : Fin 1 → Fin 2, 1 + ∑ r : Fin 1, 2 ^ r.val * (d r).val = m := by
    rintro ⟨d, hd⟩; have h0 := (d 0).isLt
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul] at hd; omega
  refine ⟨hne 3 (by norm_num), hne 4 (by norm_num), fun ⟨b⟩ ↦ ?_⟩
  have hc := b.card_eq; norm_num at hc

end PauliStringsAndBase4

end Papers.arxiv_2606_26477
