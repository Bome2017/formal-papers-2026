module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Data.Fintype.Sum
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Encoded Single-Qubit Stabilizer Registers and Multi-Register Embeddings

This module builds the canonical encoded-qubit interface on top of
`InformationTheory.Coding.StabilizerCode`, `InformationTheory.Coding.PauliOp`, and
`Cslib.Quantum` for the stabilizer code-generic fault-tolerant quantum computation framework
of Papadopoulos and Ayanzadeh (`arXiv:2601.10964`).

## Main definitions

* `Papers.arxiv_2601_10964.EncodedQubit`: an arbitrary `[[n, 1, d]]` stabilizer code equipped
  with anticommuting involutive logical Pauli operators `(logX, logZ)` and a normalized
  `+1`-eigenstate `ket0` of `logZ`.
* `Papers.arxiv_2601_10964.EncodedQubit.encode`: canonical linear isometric encoding
  `EuclideanSpace ℂ Bool →ₗᵢ[ℂ] QubitHilbert ι` with range equal to `code.codeSubspace`.
* `Papers.arxiv_2601_10964.EncodedQubit.hadamardDual`: Hadamard-dual logical encoding
  swapping `logX` and `logZ` on the same physical stabilizer code.
* `Papers.arxiv_2601_10964.inlPauli`, `Papers.arxiv_2601_10964.inrPauli`,
  `Papers.arxiv_2601_10964.prodStabilizerCode`, `Papers.arxiv_2601_10964.tensorState`,
  `Papers.arxiv_2601_10964.encodePair`: disjoint-register Pauli embeddings, product stabilizer
  codes, and bipartite logical encodings.

## Main results

* `pauliToLin_ofLp`: coordinate-wise matrix-vector action of `PauliOp.toLin` on `QubitHilbert ι`.
* `Papers.arxiv_2601_10964.exists_ket0_of_logicalPair`: every stabilizer code with
  anticommuting involutive `(logX, logZ)` admits a unit `+1`-eigenstate `ket0` of `logZ`.
* `Papers.arxiv_2601_10964.EncodedQubit.range_encode`: the encoding maps onto
  `code.codeSubspace`.
* `Papers.arxiv_2601_10964.EncodedQubit.logX_encode`,
  `Papers.arxiv_2601_10964.EncodedQubit.logZ_encode`,
  `Papers.arxiv_2601_10964.EncodedQubit.encode_hadamardDual`: logical Pauli and Hadamard
  intertwining laws.
* `Papers.arxiv_2601_10964.numLogicalQubits_prodStabilizerCode`,
  `Papers.arxiv_2601_10964.range_encodePair`: parameter and codespace formulas for product
  stabilizer codes.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators ComplexConjugate

/-! ### 1. Pauli operator unitarity and linear-map helpers -/

section PauliBasic

variable {ι : Type*} [Fintype ι]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod2_add_self {α : Type*} (f : α → ZMod 2) : f + f = 0 :=
  funext fun a ↦ zmod2_add_self (f a)

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `(-I) * (-I) = I` in `PauliOp ι`. -/
@[simp] theorem negOne_mul_negOne :
    (PauliOp.negOne (ι := ι)) * PauliOp.negOne = 1 := by
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.xVec_negOne,
      Pi.zero_apply, mul_zero, sum_const_zero, ZMod.val_zero, Nat.cast_zero, add_zero,
      PauliOp.phase_one]
    decide
  · simp
  · simp

/-- `PauliOp.negOne` lies in the center of `PauliOp ι`. -/
theorem negOne_mul_comm (P : PauliOp ι) :
    PauliOp.negOne * P = P * PauliOp.negOne := by
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, PauliOp.xVec_negOne,
      Pi.zero_apply, zero_mul, mul_zero, sum_const_zero, ZMod.val_zero, Nat.cast_zero, add_comm]
  · simp
  · simp

/-- Anticommutation is symmetric: `L * M = (-I) * (M * L)` implies `M * L = (-I) * (L * M)`. -/
theorem anticomm_symm {L M : PauliOp ι} (h : L * M = PauliOp.negOne * (M * L)) :
    M * L = PauliOp.negOne * (L * M) := by
  have h1 := congrArg (PauliOp.negOne * ·) h
  rw [← mul_assoc (PauliOp.negOne (ι := ι)) PauliOp.negOne, negOne_mul_negOne, one_mul] at h1
  exact h1.symm

end PauliBasic

section PauliHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- View a multi-qubit Pauli operator `P` as a unitary matrix in
`Matrix.unitaryGroup (ι → ZMod 2) ℂ`. -/
def pauliToUnitary (P : PauliOp ι) : Matrix.unitaryGroup (ι → ZMod 2) ℂ :=
  ⟨P.toMatrix, by
    rw [Matrix.mem_unitaryGroup_iff']
    exact P.toMatrix_conjTranspose_mul_self⟩

@[simp] theorem coe_pauliToUnitary (P : PauliOp ι) :
    (pauliToUnitary P : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) = P.toMatrix := by
  rfl

/-- `P.toLin` agrees with `Cslib.Quantum.unitaryEquiv (pauliToUnitary P)`. -/
theorem pauliToLin_eq_unitaryEquiv (P : PauliOp ι) (ψ : QubitHilbert ι) :
    P.toLin ψ = unitaryEquiv (pauliToUnitary P) ψ := by
  ext v
  rw [PauliOp.toLin_def, unitaryEquiv_apply, coe_pauliToUnitary]
  rfl

/-- Coordinate action `(P.toLin ψ).ofLp = P.toMatrix *ᵥ ψ.ofLp`. -/
theorem pauliToLin_ofLp (P : PauliOp ι) (ψ : QubitHilbert ι) :
    (P.toLin ψ).ofLp = P.toMatrix *ᵥ ψ.ofLp := by
  rw [pauliToLin_eq_unitaryEquiv, unitaryEquiv_apply, coe_pauliToUnitary]

/-- Every Pauli operator preserves norms on `QubitHilbert ι`. -/
@[simp] theorem norm_pauliToLin (P : PauliOp ι) (ψ : QubitHilbert ι) :
    ‖P.toLin ψ‖ = ‖ψ‖ := by
  rw [pauliToLin_eq_unitaryEquiv, LinearIsometryEquiv.norm_map]

/-- Every Pauli operator preserves inner products on `QubitHilbert ι`. -/
theorem inner_pauliToLin (P : PauliOp ι) (ψ φ : QubitHilbert ι) :
    inner ℂ (P.toLin ψ) (P.toLin φ) = inner ℂ ψ φ := by
  rw [pauliToLin_eq_unitaryEquiv, pauliToLin_eq_unitaryEquiv,
    LinearIsometryEquiv.inner_map_map]

/-- The central sign operator `PauliOp.negOne` acts as `-id` on `QubitHilbert ι`. -/
@[simp] theorem pauliToLin_negOne (ψ : QubitHilbert ι) :
    (PauliOp.negOne (ι := ι)).toLin ψ = -ψ := by
  ext v
  rw [pauliToLin_ofLp, PauliOp.toMatrix_negOne, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

/-- An involutive Pauli operator (`P * P = 1`) is self-adjoint on `QubitHilbert ι`. -/
theorem inner_pauliToLin_left {P : PauliOp ι} (hsq : P * P = 1) (ψ φ : QubitHilbert ι) :
    inner ℂ (P.toLin ψ) φ = inner ℂ ψ (P.toLin φ) := by
  calc inner ℂ (P.toLin ψ) φ
      = inner ℂ (P.toLin (P.toLin ψ)) (P.toLin φ) := (inner_pauliToLin P _ _).symm
    _ = inner ℂ ((P * P).toLin ψ) (P.toLin φ) := by rw [PauliOp.toLin_mul]; rfl
    _ = inner ℂ ψ (P.toLin φ) := by rw [hsq, PauliOp.toLin_one, LinearMap.id_apply]

/-- Every Pauli operator in `C.centralizer` preserves `C.codeSubspace`. -/
theorem pauliToLin_mem_codeSubspace_of_mem_centralizer {C : StabilizerCode ι} {L : PauliOp ι}
    (hL : L ∈ C.centralizer) {ψ : QubitHilbert ι} (hψ : ψ ∈ C.codeSubspace) :
    L.toLin ψ ∈ C.codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff] at hψ ⊢
  intro S hS
  have hcomm : S * L = L * S :=
    Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hL) S hS
  calc S.toLin (L.toLin ψ)
      = (S * L).toLin ψ := by rw [PauliOp.toLin_mul]; rfl
    _ = (L * S).toLin ψ := by rw [hcomm]
    _ = L.toLin (S.toLin ψ) := by rw [PauliOp.toLin_mul]; rfl
    _ = L.toLin ψ := by rw [hψ S hS]

/-- Any two anticommuting operators in `C.centralizer` are nontrivial logical operators. -/
theorem isNontrivialLogical_of_anticomm {C : StabilizerCode ι} {L M : PauliOp ι}
    (hL : L ∈ C.centralizer) (hM : M ∈ C.centralizer)
    (hanti : L * M = PauliOp.negOne * (M * L)) : C.IsNontrivialLogical L := by
  rw [StabilizerCode.isNontrivialLogical_def]
  refine ⟨hL, fun hmem ↦ ?_⟩
  obtain ⟨S, hS, hsymp⟩ := C.mem_symplecticSubspace_iff.mp hmem
  have hSM : Commute S M := Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hM) S hS
  have hLM : Commute L M := by
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, ← hsymp,
      ← PauliOp.commute_iff_symplecticInner_eq_zero]
    exact hSM
  have h1 : M * L = PauliOp.negOne * (M * L) := hLM.eq.symm.trans hanti
  have hneg : (1 : PauliOp ι) = PauliOp.negOne := by
    have h2 := congrArg (· * (M * L)⁻¹) h1
    simpa [mul_assoc] using h2
  exact PauliOp.negOne_ne_one hneg.symm

/-- Constructive existence of a unit `+1`-eigenstate of `logZ` in `C.codeSubspace` for any
single-logical-qubit stabilizer code `C` with anticommuting involutive `(logX, logZ)`. -/
theorem exists_ket0_of_logicalPair {C : StabilizerCode ι}
    {logX logZ : PauliOp ι} (hX : logX ∈ C.centralizer) (hZ : logZ ∈ C.centralizer)
    (hZsq : logZ * logZ = 1) (hanti : logX * logZ = PauliOp.negOne * (logZ * logX)) :
    ∃ ψ : QubitHilbert ι, ψ ∈ C.codeSubspace ∧ ‖ψ‖ = 1 ∧ logZ.toLin ψ = ψ := by
  have hZlog : C.IsNontrivialLogical logZ :=
    isNontrivialLogical_of_anticomm hZ hX (anticomm_symm hanti)
  have hZnotSymp : logZ.symplecticVec ∉ C.symplecticSubspace :=
    ((C.isNontrivialLogical_def logZ).mp hZlog).2
  let S' : Subgroup (PauliOp ι) :=
    { carrier := {P | P ∈ C.stabilizer ∨ ∃ S ∈ C.stabilizer, P = S * logZ}
      mul_mem' := by
        rintro P Q (hP | ⟨S₁, hS₁, rfl⟩) (hQ | ⟨S₂, hS₂, rfl⟩)
        · exact .inl (C.stabilizer.mul_mem hP hQ)
        · exact .inr ⟨P * S₂, C.stabilizer.mul_mem hP hS₂, (mul_assoc _ _ _).symm⟩
        · have hcomm : Q * logZ = logZ * Q :=
            Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) Q hQ
          exact .inr ⟨S₁ * Q, C.stabilizer.mul_mem hS₁ hQ, by
            rw [mul_assoc, ← hcomm, ← mul_assoc]⟩
        · have hcomm : S₂ * logZ = logZ * S₂ :=
            Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) S₂ hS₂
          have heq : (S₁ * logZ) * (S₂ * logZ) = S₁ * S₂ :=
            calc (S₁ * logZ) * (S₂ * logZ)
                = S₁ * (logZ * S₂) * logZ := by simp [mul_assoc]
              _ = S₁ * (S₂ * logZ) * logZ := by rw [← hcomm]
              _ = (S₁ * S₂) * (logZ * logZ) := by simp [mul_assoc]
              _ = S₁ * S₂ := by rw [hZsq, mul_one]
          exact .inl (heq ▸ C.stabilizer.mul_mem hS₁ hS₂)
      one_mem' := .inl C.stabilizer.one_mem
      inv_mem' := by
        rintro P (hP | ⟨S, hS, rfl⟩)
        · exact .inl (C.stabilizer.inv_mem hP)
        · have hcomm : S * logZ = logZ * S :=
            Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) S hS
          have hSinv : S⁻¹ = S := C.inv_eq_self hS
          have hZinv : logZ⁻¹ = logZ := inv_eq_of_mul_eq_one_right hZsq
          exact .inr ⟨S, hS, by rw [_root_.mul_inv_rev, hSinv, hZinv, ← hcomm]⟩ }
  have hS'_comm : ∀ ⦃P Q⦄, P ∈ S' → Q ∈ S' → Commute P Q := by
    rintro P Q (hP | ⟨S₁, hS₁, rfl⟩) (hQ | ⟨S₂, hS₂, rfl⟩)
    · exact C.comm_stabilizer hP hQ
    · exact Commute.mul_right (C.comm_stabilizer hP hS₂)
        (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) P hP)
    · exact Commute.mul_left (C.comm_stabilizer hS₁ hQ)
        (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) Q hQ).symm
    · exact Commute.mul_left
        (Commute.mul_right (C.comm_stabilizer hS₁ hS₂)
          (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) S₁ hS₁))
        (Commute.mul_right
          (Subgroup.mem_centralizer_iff.mp (C.centralizer_def ▸ hZ) S₂ hS₂).symm
          (Commute.refl logZ))
  have hS'_neg : PauliOp.negOne ∉ S' := by
    rintro (hneg | ⟨S, hS, hEq⟩)
    · exact C.negOne_notMem hneg
    · have h0 : (S * logZ).symplecticVec = 0 := by rw [← hEq, PauliOp.symplecticVec_negOne]
      have hsymp : logZ.symplecticVec = S.symplecticVec := by
        ext q
        · have hq := congrArg Prod.fst (congrFun h0 q)
          simp only [PauliOp.symplecticVec_apply, PauliOp.xVec_mul, Pi.add_apply, Pi.zero_apply,
            Prod.fst_zero] at hq
          have := congrArg (S.xVec q + ·) hq
          simpa [← add_assoc, zmod2_add_self] using this
        · have hq := congrArg Prod.snd (congrFun h0 q)
          simp only [PauliOp.symplecticVec_apply, PauliOp.zVec_mul, Pi.add_apply, Pi.zero_apply,
            Prod.snd_zero] at hq
          have := congrArg (S.zVec q + ·) hq
          simpa [← add_assoc, zmod2_add_self] using this
      exact hZnotSymp (C.mem_symplecticSubspace_iff.mpr ⟨S, hS, hsymp.symm⟩)
  let C' : StabilizerCode ι := ⟨S', hS'_comm, hS'_neg⟩
  have hC'_pos : 0 < Module.finrank ℂ C'.codeSubspace := by
    rw [C'.finrank_codeSubspace]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hnt : Nontrivial C'.codeSubspace := Module.nontrivial_of_finrank_pos hC'_pos
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : C'.codeSubspace)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
  · rw [StabilizerCode.mem_codeSubspace_iff]
    intro S hS
    rw [map_smul, (StabilizerCode.mem_codeSubspace_iff.mp hv) S (.inl hS)]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  · rw [map_smul]
    congr 1
    exact (StabilizerCode.mem_codeSubspace_iff.mp hv) logZ
      (.inr ⟨1, C.stabilizer.one_mem, (one_mul _).symm⟩)

end PauliHelpers

/-! ### 2. Encoded single-qubit stabilizer registers -/

/-- A single-logical-qubit (`k = 1`) stabilizer code equipped with anticommuting involutive
logical Pauli operators `logX`, `logZ` and a normalized logical `|0_L⟩` state. -/
@[ext]
structure EncodedQubit (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying `[[n, 1, d]]` stabilizer code. -/
  code : StabilizerCode ι
  /-- Single logical qubit constraint `k = 1`. -/
  num_logical : code.numLogicalQubits = 1
  /-- Logical Pauli-`X` operator. -/
  logX : PauliOp ι
  /-- Logical Pauli-`Z` operator. -/
  logZ : PauliOp ι
  /-- `logX` commutes with every stabilizer in `code`. -/
  logX_mem_centralizer : logX ∈ code.centralizer
  /-- `logZ` commutes with every stabilizer in `code`. -/
  logZ_mem_centralizer : logZ ∈ code.centralizer
  /-- `logX` squares to the identity. -/
  logX_mul_self : logX * logX = 1
  /-- `logZ` squares to the identity. -/
  logZ_mul_self : logZ * logZ = 1
  /-- `logX` and `logZ` anticommute: `X̄ Z̄ = -Z̄ X̄`. -/
  logX_mul_logZ : logX * logZ = PauliOp.negOne * (logZ * logX)
  /-- Normalized logical `|0_L⟩` basis state. -/
  ket0 : QubitHilbert ι
  /-- `ket0` lies in the code subspace. -/
  ket0_mem : ket0 ∈ code.codeSubspace
  /-- `ket0` has unit norm. -/
  norm_ket0 : ‖ket0‖ = 1
  /-- `ket0` is a `+1`-eigenstate of `logZ`. -/
  logZ_ket0 : logZ.toLin ket0 = ket0

namespace EncodedQubit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Construct an `EncodedQubit` from any `k = 1` stabilizer code and anticommuting involutive
logical Pauli pair `(logX, logZ)`. -/
def ofLogicalPair (C : StabilizerCode ι) (hk : C.numLogicalQubits = 1)
    (logX logZ : PauliOp ι) (hX : logX ∈ C.centralizer) (hZ : logZ ∈ C.centralizer)
    (hXsq : logX * logX = 1) (hZsq : logZ * logZ = 1)
    (hanti : logX * logZ = PauliOp.negOne * (logZ * logX)) : EncodedQubit ι :=
  let hEx := exists_ket0_of_logicalPair hX hZ hZsq hanti
  { code := C
    num_logical := hk
    logX := logX
    logZ := logZ
    logX_mem_centralizer := hX
    logZ_mem_centralizer := hZ
    logX_mul_self := hXsq
    logZ_mul_self := hZsq
    logX_mul_logZ := hanti
    ket0 := hEx.choose
    ket0_mem := hEx.choose_spec.1
    norm_ket0 := hEx.choose_spec.2.1
    logZ_ket0 := hEx.choose_spec.2.2 }

@[simp] theorem code_ofLogicalPair (C : StabilizerCode ι) (hk : C.numLogicalQubits = 1)
    (logX logZ : PauliOp ι) (hX : logX ∈ C.centralizer) (hZ : logZ ∈ C.centralizer)
    (hXsq : logX * logX = 1) (hZsq : logZ * logZ = 1)
    (hanti : logX * logZ = PauliOp.negOne * (logZ * logX)) :
    (ofLogicalPair C hk logX logZ hX hZ hXsq hZsq hanti).code = C := by
  rfl

@[simp] theorem logX_ofLogicalPair (C : StabilizerCode ι) (hk : C.numLogicalQubits = 1)
    (logX logZ : PauliOp ι) (hX : logX ∈ C.centralizer) (hZ : logZ ∈ C.centralizer)
    (hXsq : logX * logX = 1) (hZsq : logZ * logZ = 1)
    (hanti : logX * logZ = PauliOp.negOne * (logZ * logX)) :
    (ofLogicalPair C hk logX logZ hX hZ hXsq hZsq hanti).logX = logX := by
  rfl

@[simp] theorem logZ_ofLogicalPair (C : StabilizerCode ι) (hk : C.numLogicalQubits = 1)
    (logX logZ : PauliOp ι) (hX : logX ∈ C.centralizer) (hZ : logZ ∈ C.centralizer)
    (hXsq : logX * logX = 1) (hZsq : logZ * logZ = 1)
    (hanti : logX * logZ = PauliOp.negOne * (logZ * logX)) :
    (ofLogicalPair C hk logX logZ hX hZ hXsq hZsq hanti).logZ = logZ := by
  rfl

/-- Logical `|1_L⟩` basis state defined as `logX |0_L⟩`. -/
def ket1 (Q : EncodedQubit ι) : QubitHilbert ι :=
  Q.logX.toLin Q.ket0

theorem ket1_mem (Q : EncodedQubit ι) : Q.ket1 ∈ Q.code.codeSubspace :=
  pauliToLin_mem_codeSubspace_of_mem_centralizer Q.logX_mem_centralizer Q.ket0_mem

@[simp] theorem norm_ket1 (Q : EncodedQubit ι) : ‖Q.ket1‖ = 1 := by
  rw [ket1, norm_pauliToLin, Q.norm_ket0]

@[simp] theorem logX_ket0 (Q : EncodedQubit ι) : Q.logX.toLin Q.ket0 = Q.ket1 := by
  rfl

@[simp] theorem logX_ket1 (Q : EncodedQubit ι) : Q.logX.toLin Q.ket1 = Q.ket0 := by
  rw [ket1]
  calc Q.logX.toLin (Q.logX.toLin Q.ket0)
      = (Q.logX * Q.logX).toLin Q.ket0 := by rw [PauliOp.toLin_mul]; rfl
    _ = Q.ket0 := by rw [Q.logX_mul_self, PauliOp.toLin_one, LinearMap.id_apply]

@[simp] theorem logZ_ket1 (Q : EncodedQubit ι) : Q.logZ.toLin Q.ket1 = -Q.ket1 := by
  rw [ket1]
  have hanti : Q.logZ * Q.logX = PauliOp.negOne * (Q.logX * Q.logZ) :=
    anticomm_symm Q.logX_mul_logZ
  calc Q.logZ.toLin (Q.logX.toLin Q.ket0)
      = (Q.logZ * Q.logX).toLin Q.ket0 := by rw [PauliOp.toLin_mul]; rfl
    _ = (PauliOp.negOne * (Q.logX * Q.logZ)).toLin Q.ket0 := by rw [hanti]
    _ = PauliOp.negOne.toLin (Q.logX.toLin (Q.logZ.toLin Q.ket0)) := by
        simp [PauliOp.toLin_mul]
    _ = -Q.logX.toLin Q.ket0 := by rw [Q.logZ_ket0, pauliToLin_negOne]

/-- Logical `|0_L⟩` and `|1_L⟩` are orthogonal. -/
theorem inner_ket0_ket1 (Q : EncodedQubit ι) : inner ℂ Q.ket0 Q.ket1 = 0 := by
  have h : inner ℂ Q.ket0 Q.ket1 = -inner ℂ Q.ket0 Q.ket1 := by
    calc inner ℂ Q.ket0 Q.ket1
        = inner ℂ (Q.logZ.toLin Q.ket0) Q.ket1 := by rw [Q.logZ_ket0]
      _ = inner ℂ Q.ket0 (Q.logZ.toLin Q.ket1) := inner_pauliToLin_left Q.logZ_mul_self _ _
      _ = inner ℂ Q.ket0 (-Q.ket1) := by rw [Q.logZ_ket1]
      _ = -inner ℂ Q.ket0 Q.ket1 := inner_neg_right _ _
  linear_combination (1 / 2 : ℂ) * h

theorem inner_ket1_ket0 (Q : EncodedQubit ι) : inner ℂ Q.ket1 Q.ket0 = 0 := by
  rw [← inner_conj_symm, Q.inner_ket0_ket1, map_zero]

/-- Logical computational basis `false ↦ |0_L⟩`, `true ↦ |1_L⟩`. -/
def basisKet (Q : EncodedQubit ι) (b : Bool) : QubitHilbert ι :=
  if b then Q.ket1 else Q.ket0

@[simp] theorem basisKet_false (Q : EncodedQubit ι) : Q.basisKet false = Q.ket0 := by rfl
@[simp] theorem basisKet_true (Q : EncodedQubit ι) : Q.basisKet true = Q.ket1 := by rfl

theorem basisKet_mem (Q : EncodedQubit ι) (b : Bool) : Q.basisKet b ∈ Q.code.codeSubspace := by
  cases b
  · exact Q.ket0_mem
  · exact Q.ket1_mem

/-- `{|0_L⟩, |1_L⟩}` is an orthonormal family in `QubitHilbert ι`. -/
theorem orthonormal_basisKet (Q : EncodedQubit ι) : Orthonormal ℂ Q.basisKet := by
  rw [orthonormal_iff_ite]
  intro a b
  cases a <;> cases b <;> simp [basisKet, inner_self_eq_norm_sq_to_K, Q.norm_ket0, Q.norm_ket1,
    Q.inner_ket0_ket1, Q.inner_ket1_ket0]

/-- `Q.logX` is a nontrivial logical Pauli operator of `Q.code`. -/
theorem isNontrivialLogical_logX (Q : EncodedQubit ι) : Q.code.IsNontrivialLogical Q.logX :=
  isNontrivialLogical_of_anticomm Q.logX_mem_centralizer Q.logZ_mem_centralizer Q.logX_mul_logZ

/-- `Q.logZ` is a nontrivial logical Pauli operator of `Q.code`. -/
theorem isNontrivialLogical_logZ (Q : EncodedQubit ι) : Q.code.IsNontrivialLogical Q.logZ :=
  isNontrivialLogical_of_anticomm Q.logZ_mem_centralizer Q.logX_mem_centralizer
    (anticomm_symm Q.logX_mul_logZ)

/-- Logical `|+_L⟩ = (|0_L⟩ + |1_L⟩) / √2`. -/
def ketPlus (Q : EncodedQubit ι) : QubitHilbert ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Q.ket0 + Q.ket1)

theorem ketPlus_eq (Q : EncodedQubit ι) :
    Q.ketPlus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Q.ket0 + Q.ket1) := by
  rfl

/-- Logical `|-_L⟩ = (|0_L⟩ - |1_L⟩) / √2`. -/
def ketMinus (Q : EncodedQubit ι) : QubitHilbert ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Q.ket0 - Q.ket1)

theorem ketMinus_eq (Q : EncodedQubit ι) :
    Q.ketMinus = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Q.ket0 - Q.ket1) := by
  rfl

theorem ketPlus_mem (Q : EncodedQubit ι) : Q.ketPlus ∈ Q.code.codeSubspace :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ Q.ket0_mem Q.ket1_mem)

theorem ketMinus_mem (Q : EncodedQubit ι) : Q.ketMinus ∈ Q.code.codeSubspace :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ Q.ket0_mem Q.ket1_mem)

@[simp] theorem norm_ketPlus (Q : EncodedQubit ι) : ‖Q.ketPlus‖ = 1 := by
  have hinner : inner ℂ Q.ketPlus Q.ketPlus = 1 := by
    rw [ketPlus, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, Q.inner_ket0_ket1, Q.inner_ket1_ket0, add_zero, zero_add,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Q.norm_ket0, Q.norm_ket1]
    simp only [Complex.conj_ofReal, RCLike.ofReal_one, one_pow]
    have hs := inv_sqrt_two_mul_self
    linear_combination (2 : ℂ) * hs
  have hsq : (‖Q.ketPlus‖ ^ 2 : ℝ) = 1 := by
    have hc : ((‖Q.ketPlus‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    exact Complex.ofReal_injective hc
  nlinarith [norm_nonneg Q.ketPlus]

@[simp] theorem norm_ketMinus (Q : EncodedQubit ι) : ‖Q.ketMinus‖ = 1 := by
  have hinner : inner ℂ Q.ketMinus Q.ketMinus = 1 := by
    rw [ketMinus, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, Q.inner_ket0_ket1, Q.inner_ket1_ket0, sub_zero, zero_sub, sub_neg_eq_add,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Q.norm_ket0, Q.norm_ket1]
    simp only [Complex.conj_ofReal, RCLike.ofReal_one, one_pow]
    have hs := inv_sqrt_two_mul_self
    linear_combination (2 : ℂ) * hs
  have hsq : (‖Q.ketMinus‖ ^ 2 : ℝ) = 1 := by
    have hc : ((‖Q.ketMinus‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      simpa [inner_self_eq_norm_sq_to_K] using hinner
    exact Complex.ofReal_injective hc
  nlinarith [norm_nonneg Q.ketMinus]

@[simp] theorem logX_ketPlus (Q : EncodedQubit ι) : Q.logX.toLin Q.ketPlus = Q.ketPlus := by
  simp [ketPlus, map_smul, map_add, add_comm]

@[simp] theorem logX_ketMinus (Q : EncodedQubit ι) : Q.logX.toLin Q.ketMinus = -Q.ketMinus := by
  simp only [ketMinus, map_smul, map_sub, Q.logX_ket0, Q.logX_ket1]
  rw [← smul_neg, neg_sub]

@[simp] theorem logZ_ketPlus (Q : EncodedQubit ι) : Q.logZ.toLin Q.ketPlus = Q.ketMinus := by
  simp only [ketPlus, ketMinus, map_smul, map_add, Q.logZ_ket0, Q.logZ_ket1, sub_eq_add_neg]

@[simp] theorem logZ_ketMinus (Q : EncodedQubit ι) : Q.logZ.toLin Q.ketMinus = Q.ketPlus := by
  simp only [ketPlus, ketMinus, map_smul, map_sub, Q.logZ_ket0, Q.logZ_ket1, sub_neg_eq_add]

/-- Canonical linear isometric encoding `EuclideanSpace ℂ Bool →ₗᵢ[ℂ] QubitHilbert ι` mapping
`α |0⟩ + β |1⟩` to `α |0_L⟩ + β |1_L⟩`. -/
def encode (Q : EncodedQubit ι) : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] QubitHilbert ι :=
  LinearMap.isometryOfInner
    { toFun := fun ψ ↦ ψ.ofLp false • Q.ket0 + ψ.ofLp true • Q.ket1
      map_add' := fun ψ φ ↦ by simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun c ψ ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
          smul_smul] }
    (fun ψ φ ↦ by
      change inner ℂ (ψ.ofLp false • Q.ket0 + ψ.ofLp true • Q.ket1)
        (φ.ofLp false • Q.ket0 + φ.ofLp true • Q.ket1) = inner ℂ ψ φ
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, Q.inner_ket0_ket1, Q.inner_ket1_ket0, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, Q.norm_ket0, Q.norm_ket1]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]
      simp only [mul_zero, add_zero, zero_add, RCLike.ofReal_one, one_pow, mul_one,
        Pi.star_apply, RCLike.star_def]
      ring)

theorem encode_apply (Q : EncodedQubit ι) (ψ : EuclideanSpace ℂ Bool) :
    Q.encode ψ = ψ.ofLp false • Q.ket0 + ψ.ofLp true • Q.ket1 := by
  rfl

@[simp] theorem encode_ket_false (Q : EncodedQubit ι) :
    Q.encode (ket false) = Q.ket0 := by
  simp [encode_apply]

@[simp] theorem encode_ket_true (Q : EncodedQubit ι) :
    Q.encode (ket true) = Q.ket1 := by
  simp [encode_apply]

theorem encode_ket (Q : EncodedQubit ι) (b : Bool) :
    Q.encode (ket b) = Q.basisKet b := by
  cases b <;> simp

theorem encode_mem_codeSubspace (Q : EncodedQubit ι) (ψ : EuclideanSpace ℂ Bool) :
    Q.encode ψ ∈ Q.code.codeSubspace :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ Q.ket0_mem) (Submodule.smul_mem _ _ Q.ket1_mem)

/-- The image of `Q.encode` is precisely `Q.code.codeSubspace`. -/
theorem range_encode (Q : EncodedQubit ι) :
    LinearMap.range Q.encode.toLinearMap = Q.code.codeSubspace := by
  have hle : LinearMap.range Q.encode.toLinearMap ≤ Q.code.codeSubspace := by
    rintro _ ⟨ψ, rfl⟩
    exact Q.encode_mem_codeSubspace ψ
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj Q.encode.injective, Q.code.finrank_codeSubspace,
    Q.num_logical, finrank_euclideanSpace, Fintype.card_bool, pow_one]

/-- Physical `logX` intertwines `Cslib.Quantum.pauliX` through `Q.encode`. -/
theorem logX_encode (Q : EncodedQubit ι) (ψ : EuclideanSpace ℂ Bool) :
    Q.logX.toLin (Q.encode ψ) =
      Q.encode (unitaryEquiv ⟨pauliX, pauliX_mem_unitaryGroup⟩ ψ) := by
  simp [encode_apply, map_add, map_smul, pauliX_mulVec, add_comm]

/-- Physical `logZ` intertwines `Cslib.Quantum.pauliZ` through `Q.encode`. -/
theorem logZ_encode (Q : EncodedQubit ι) (ψ : EuclideanSpace ℂ Bool) :
    Q.logZ.toLin (Q.encode ψ) =
      Q.encode (unitaryEquiv ⟨pauliZ, pauliZ_mem_unitaryGroup⟩ ψ) := by
  simp [encode_apply, map_add, map_smul, pauliZ_mulVec, Q.logZ_ket0]

/-- The Hadamard dual `EncodedQubit` on the same physical stabilizer code `Q.code`, obtained by
exchanging `logX` and `logZ` and setting `ket0 := ketPlus` (`arXiv:2601.10964`, `main.tex:91-92`).
-/
def hadamardDual (Q : EncodedQubit ι) : EncodedQubit ι where
  code := Q.code
  num_logical := Q.num_logical
  logX := Q.logZ
  logZ := Q.logX
  logX_mem_centralizer := Q.logZ_mem_centralizer
  logZ_mem_centralizer := Q.logX_mem_centralizer
  logX_mul_self := Q.logZ_mul_self
  logZ_mul_self := Q.logX_mul_self
  logX_mul_logZ := anticomm_symm Q.logX_mul_logZ
  ket0 := Q.ketPlus
  ket0_mem := Q.ketPlus_mem
  norm_ket0 := Q.norm_ketPlus
  logZ_ket0 := Q.logX_ketPlus

@[simp] theorem code_hadamardDual (Q : EncodedQubit ι) : Q.hadamardDual.code = Q.code := by rfl
@[simp] theorem logX_hadamardDual (Q : EncodedQubit ι) : Q.hadamardDual.logX = Q.logZ := by rfl
@[simp] theorem logZ_hadamardDual (Q : EncodedQubit ι) : Q.hadamardDual.logZ = Q.logX := by rfl
@[simp] theorem ket0_hadamardDual (Q : EncodedQubit ι) : Q.hadamardDual.ket0 = Q.ketPlus := by rfl
@[simp] theorem ket1_hadamardDual (Q : EncodedQubit ι) : Q.hadamardDual.ket1 = Q.ketMinus :=
  Q.logZ_ketPlus

/-- Encoding in the Hadamard dual `Q.hadamardDual` equals applying the logical Hadamard gate
`Cslib.Quantum.Gate.hadamardMatrix` before `Q.encode` (`main.tex:91-92`). -/
theorem encode_hadamardDual (Q : EncodedQubit ι) (ψ : EuclideanSpace ℂ Bool) :
    Q.hadamardDual.encode ψ =
      Q.encode (unitaryEquiv ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩ ψ) := by
  simp only [encode_apply, ket0_hadamardDual, ket1_hadamardDual, ketPlus, ketMinus,
    unitaryEquiv_apply, Gate.hadamardMatrix_mulVec, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_mul]
  ext v
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- Taking the Hadamard dual twice recovers `Q`. -/
@[simp] theorem hadamardDual_hadamardDual (Q : EncodedQubit ι) :
    Q.hadamardDual.hadamardDual = Q := by
  apply EncodedQubit.ext
  · rfl
  · rfl
  · rfl
  · ext v
    simp only [ket0_hadamardDual, ketPlus, ket1_hadamardDual, ketMinus, WithLp.ofLp_smul,
      WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    have hs := inv_sqrt_two_mul_self
    linear_combination (2 * Q.ket0.ofLp v) * hs

end EncodedQubit

/-! ### 3. Disjoint-register embeddings and product stabilizer codes -/

section SumEquiv

/-- Canonical bijection between bit-strings on `ι₁ ⊕ ι₂` and pairs of bit-strings on `ι₁` and
`ι₂`. -/
def sumFunEquiv (ι₁ ι₂ : Type*) : (ι₁ ⊕ ι₂ → ZMod 2) ≃ (ι₁ → ZMod 2) × (ι₂ → ZMod 2) where
  toFun f := (f ∘ Sum.inl, f ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv f := funext fun x ↦ by cases x <;> rfl
  right_inv p := by ext <;> rfl

/-- Product state `ψ ⊗ φ` in `QubitHilbert (ι₁ ⊕ ι₂)`. -/
def tensorState {ι₁ ι₂ : Type*} (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    QubitHilbert (ι₁ ⊕ ι₂) :=
  WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr)

theorem tensorState_apply {ι₁ ι₂ : Type*} (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂)
    (x : ι₁ ⊕ ι₂ → ZMod 2) :
    (tensorState ψ φ).ofLp x = ψ.ofLp (x ∘ Sum.inl) * φ.ofLp (x ∘ Sum.inr) := by
  rfl

theorem tensorState_add_left {ι₁ ι₂ : Type*} (ψ₁ ψ₂ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    tensorState (ψ₁ + ψ₂) φ = tensorState ψ₁ φ + tensorState ψ₂ φ := by
  ext x; simp [tensorState_apply, add_mul]

theorem tensorState_add_right {ι₁ ι₂ : Type*} (ψ : QubitHilbert ι₁) (φ₁ φ₂ : QubitHilbert ι₂) :
    tensorState ψ (φ₁ + φ₂) = tensorState ψ φ₁ + tensorState ψ φ₂ := by
  ext x; simp [tensorState_apply, mul_add]

theorem tensorState_smul_left {ι₁ ι₂ : Type*} (c : ℂ) (ψ : QubitHilbert ι₁)
    (φ : QubitHilbert ι₂) :
    tensorState (c • ψ) φ = c • tensorState ψ φ := by
  ext x; simp [tensorState_apply, mul_assoc]

theorem tensorState_smul_right {ι₁ ι₂ : Type*} (c : ℂ) (ψ : QubitHilbert ι₁)
    (φ : QubitHilbert ι₂) :
    tensorState ψ (c • φ) = c • tensorState ψ φ := by
  ext x; simp [tensorState_apply]; ring

/-- Isometric identification `QubitHilbert (ι₁ ⊕ ι₂) ≃ₗᵢ[ℂ] ℂ^{(ι₁→ZMod 2) × (ι₂→ZMod 2)}`. -/
def qubitHilbertSumEquiv (ι₁ ι₂ : Type*) [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    QubitHilbert (ι₁ ⊕ ι₂) ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((ι₁ → ZMod 2) × (ι₂ → ZMod 2)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (sumFunEquiv ι₁ ι₂)

theorem qubitHilbertSumEquiv_tensorState {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    qubitHilbertSumEquiv ι₁ ι₂ (tensorState ψ φ) = prodState ψ φ := by
  ext ⟨x₁, x₂⟩
  simp [qubitHilbertSumEquiv, sumFunEquiv, tensorState_apply, prodState_apply]

theorem norm_tensorState {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  rw [← (qubitHilbertSumEquiv ι₁ ι₂).norm_map, qubitHilbertSumEquiv_tensorState, norm_prodState]

theorem inner_tensorState {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (ψ₁ ψ₂ : QubitHilbert ι₁) (φ₁ φ₂ : QubitHilbert ι₂) :
    inner ℂ (tensorState ψ₁ φ₁) (tensorState ψ₂ φ₂) = inner ℂ ψ₁ ψ₂ * inner ℂ φ₁ φ₂ := by
  rw [← (qubitHilbertSumEquiv ι₁ ι₂).inner_map_map, qubitHilbertSumEquiv_tensorState,
    qubitHilbertSumEquiv_tensorState, inner_prodState]

/-- Restrict a joint Pauli operator on `ι₁ ⊕ ι₂` to its phase-zero left component on `ι₁`. -/
def leftPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) : PauliOp ι₁ :=
  ⟨0, P.xVec ∘ Sum.inl, P.zVec ∘ Sum.inl⟩

/-- Restrict a joint Pauli operator on `ι₁ ⊕ ι₂` to its phase-zero right component on `ι₂`. -/
def rightPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) : PauliOp ι₂ :=
  ⟨0, P.xVec ∘ Sum.inr, P.zVec ∘ Sum.inr⟩

@[simp] theorem xVec_leftPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) :
    (leftPart P).xVec = P.xVec ∘ Sum.inl := by rfl
@[simp] theorem zVec_leftPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) :
    (leftPart P).zVec = P.zVec ∘ Sum.inl := by rfl
@[simp] theorem xVec_rightPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) :
    (rightPart P).xVec = P.xVec ∘ Sum.inr := by rfl
@[simp] theorem zVec_rightPart {ι₁ ι₂ : Type*} (P : PauliOp (ι₁ ⊕ ι₂)) :
    (rightPart P).zVec = P.zVec ∘ Sum.inr := by rfl

end SumEquiv

section PauliSum

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Embed a Pauli operator on register `ι₁` into the joint register `ι₁ ⊕ ι₂` (acting as `I` on
`ι₂`). -/
def inlPauli : PauliOp ι₁ →* PauliOp (ι₁ ⊕ ι₂) where
  toFun P := ⟨P.phase, Sum.elim P.xVec 0, Sum.elim P.zVec 0⟩
  map_one' := by
    apply PauliOp.ext
    · rfl
    · funext x; cases x <;> rfl
    · funext x; cases x <;> rfl
  map_mul' P Q := by
    apply PauliOp.ext
    · simp only [PauliOp.phase_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
    · funext x; cases x <;> simp
    · funext x; cases x <;> simp

/-- Embed a Pauli operator on register `ι₂` into the joint register `ι₁ ⊕ ι₂` (acting as `I` on
`ι₁`). -/
def inrPauli : PauliOp ι₂ →* PauliOp (ι₁ ⊕ ι₂) where
  toFun Q := ⟨Q.phase, Sum.elim 0 Q.xVec, Sum.elim 0 Q.zVec⟩
  map_one' := by
    apply PauliOp.ext
    · rfl
    · funext x; cases x <;> rfl
    · funext x; cases x <;> rfl
  map_mul' P Q := by
    apply PauliOp.ext
    · simp only [PauliOp.phase_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, sum_const_zero, zero_add]
    · funext x; cases x <;> simp
    · funext x; cases x <;> simp

@[simp] theorem phase_inlPauli (P : PauliOp ι₁) : (inlPauli (ι₂ := ι₂) P).phase = P.phase := by
  rfl
@[simp] theorem xVec_inlPauli_inl (P : PauliOp ι₁) (q : ι₁) :
    (inlPauli (ι₂ := ι₂) P).xVec (.inl q) = P.xVec q := by rfl
@[simp] theorem xVec_inlPauli_inr (P : PauliOp ι₁) (q : ι₂) :
    (inlPauli (ι₂ := ι₂) P).xVec (.inr q) = 0 := by rfl
@[simp] theorem zVec_inlPauli_inl (P : PauliOp ι₁) (q : ι₁) :
    (inlPauli (ι₂ := ι₂) P).zVec (.inl q) = P.zVec q := by rfl
@[simp] theorem zVec_inlPauli_inr (P : PauliOp ι₁) (q : ι₂) :
    (inlPauli (ι₂ := ι₂) P).zVec (.inr q) = 0 := by rfl

@[simp] theorem phase_inrPauli (Q : PauliOp ι₂) : (inrPauli (ι₁ := ι₁) Q).phase = Q.phase := by
  rfl
@[simp] theorem xVec_inrPauli_inl (Q : PauliOp ι₂) (q : ι₁) :
    (inrPauli (ι₁ := ι₁) Q).xVec (.inl q) = 0 := by rfl
@[simp] theorem xVec_inrPauli_inr (Q : PauliOp ι₂) (q : ι₂) :
    (inrPauli (ι₁ := ι₁) Q).xVec (.inr q) = Q.xVec q := by rfl
@[simp] theorem zVec_inrPauli_inl (Q : PauliOp ι₂) (q : ι₁) :
    (inrPauli (ι₁ := ι₁) Q).zVec (.inl q) = 0 := by rfl
@[simp] theorem zVec_inrPauli_inr (Q : PauliOp ι₂) (q : ι₂) :
    (inrPauli (ι₁ := ι₁) Q).zVec (.inr q) = Q.zVec q := by rfl

/-- Pauli operators supported on disjoint registers `ι₁` and `ι₂` commute. -/
theorem commute_inlPauli_inrPauli (P : PauliOp ι₁) (Q : PauliOp ι₂) :
    Commute (inlPauli (ι₂ := ι₂) P) (inrPauli (ι₁ := ι₁) Q) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
    Fintype.sum_sum_type]
  simp

/-- The Pauli weight on `ι₁ ⊕ ι₂` splits additively across registers `ι₁` and `ι₂`. -/
theorem weight_eq_weight_leftPart_add_rightPart (P : PauliOp (ι₁ ⊕ ι₂)) :
    P.weight = (leftPart P).weight + (rightPart P).weight := by
  simp only [PauliOp.weight_def, PauliOp.support_def, Finset.card_filter, Fintype.sum_sum_type,
    leftPart, rightPart, Function.comp_apply]

end PauliSum

section ProductCodes

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Action of `inlPauli P` on a tensor product state `tensorState ψ φ`. -/
theorem inlPauli_toLin_tensorState (P : PauliOp ι₁) (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    (inlPauli (ι₂ := ι₂) P).toLin (tensorState ψ φ) = tensorState (P.toLin ψ) φ := by
  ext x
  rw [pauliToLin_ofLp, tensorState_apply, pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, tensorState_apply]
  let v₀ : ι₁ ⊕ ι₂ → ZMod 2 := x + (inlPauli (ι₂ := ι₂) P).xVec
  have hv₀ : x = v₀ + (inlPauli (ι₂ := ι₂) P).xVec := by
    simp [v₀, add_assoc, fun_zmod2_add_self]
  rw [Finset.sum_eq_single v₀]
  · let u₀ : ι₁ → ZMod 2 := x ∘ Sum.inl + P.xVec
    have hu₀ : x ∘ Sum.inl = u₀ + P.xVec := by simp [u₀, add_assoc, fun_zmod2_add_self]
    rw [Finset.sum_eq_single u₀]
    · rw [ite_eq_left hv₀, ite_eq_left hu₀]
      simp only [Fintype.prod_sum_type, phase_inlPauli, zVec_inlPauli_inl,
        zVec_inlPauli_inr, zero_mul, ZMod.val_zero, pow_zero, prod_const_one, mul_one]
      have h1 : v₀ ∘ Sum.inl = u₀ := by ext q; rfl
      have h2 : v₀ ∘ Sum.inr = x ∘ Sum.inr := by ext q; simp [v₀]
      have h1' : ∀ q : ι₁, v₀ (.inl q) = u₀ q := fun q ↦ congrFun h1 q
      simp_rw [h1']
      rw [h1, h2]; ring
    · intro u _ hu
      have hne : x ∘ Sum.inl ≠ u + P.xVec := fun h ↦ hu (by
        have := congrArg (· + P.xVec) h
        simpa [u₀, add_assoc, fun_zmod2_add_self] using this.symm)
      simp [hne]
    · intro h; exact (h (mem_univ _)).elim
  · intro v _ hv
    have hne : x ≠ v + (inlPauli (ι₂ := ι₂) P).xVec := fun h ↦ hv (by
      have := congrArg (· + (inlPauli (ι₂ := ι₂) P).xVec) h
      simpa [v₀, add_assoc, fun_zmod2_add_self] using this.symm)
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Action of `inrPauli Q` on a tensor product state `tensorState ψ φ`. -/
theorem inrPauli_toLin_tensorState (Q : PauliOp ι₂) (ψ : QubitHilbert ι₁) (φ : QubitHilbert ι₂) :
    (inrPauli (ι₁ := ι₁) Q).toLin (tensorState ψ φ) = tensorState ψ (Q.toLin φ) := by
  ext x
  rw [pauliToLin_ofLp, tensorState_apply, pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, tensorState_apply]
  let v₀ : ι₁ ⊕ ι₂ → ZMod 2 := x + (inrPauli (ι₁ := ι₁) Q).xVec
  have hv₀ : x = v₀ + (inrPauli (ι₁ := ι₁) Q).xVec := by
    simp [v₀, add_assoc, fun_zmod2_add_self]
  rw [Finset.sum_eq_single v₀]
  · let u₀ : ι₂ → ZMod 2 := x ∘ Sum.inr + Q.xVec
    have hu₀ : x ∘ Sum.inr = u₀ + Q.xVec := by simp [u₀, add_assoc, fun_zmod2_add_self]
    rw [Finset.sum_eq_single u₀]
    · rw [ite_eq_left hv₀, ite_eq_left hu₀]
      simp only [Fintype.prod_sum_type, phase_inrPauli, zVec_inrPauli_inl,
        zVec_inrPauli_inr, zero_mul, ZMod.val_zero, pow_zero, prod_const_one, one_mul]
      have h1 : v₀ ∘ Sum.inl = x ∘ Sum.inl := by ext q; simp [v₀]
      have h2 : v₀ ∘ Sum.inr = u₀ := by ext q; rfl
      have h2' : ∀ q : ι₂, v₀ (.inr q) = u₀ q := fun q ↦ congrFun h2 q
      simp_rw [h2']
      rw [h1, h2]; ring
    · intro u _ hu
      have hne : x ∘ Sum.inr ≠ u + Q.xVec := fun h ↦ hu (by
        have := congrArg (· + Q.xVec) h
        simpa [u₀, add_assoc, fun_zmod2_add_self] using this.symm)
      simp [hne]
    · intro h; exact (h (mem_univ _)).elim
  · intro v _ hv
    have hne : x ≠ v + (inrPauli (ι₁ := ι₁) Q).xVec := fun h ↦ hv (by
      have := congrArg (· + (inrPauli (ι₁ := ι₁) Q).xVec) h
      simpa [v₀, add_assoc, fun_zmod2_add_self] using this.symm)
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

/-- Independent product `C₁ ⊗ C₂` of two stabilizer codes on disjoint registers `ι₁` and `ι₂`. -/
def prodStabilizerCode (C₁ : StabilizerCode ι₁) (C₂ : StabilizerCode ι₂) :
    StabilizerCode (ι₁ ⊕ ι₂) where
  stabilizer :=
    { carrier := {P | ∃ P₁ ∈ C₁.stabilizer, ∃ P₂ ∈ C₂.stabilizer,
        P = inlPauli P₁ * inrPauli P₂}
      mul_mem' := by
        rintro _ _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩ ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩
        refine ⟨P₁ * Q₁, C₁.stabilizer.mul_mem hP₁ hQ₁, P₂ * Q₂, C₂.stabilizer.mul_mem hP₂ hQ₂,
          ?_⟩
        rw [map_mul, map_mul]
        have hcomm := (commute_inlPauli_inrPauli (ι₁ := ι₁) (ι₂ := ι₂) Q₁ P₂).eq
        calc inlPauli P₁ * inrPauli P₂ * (inlPauli Q₁ * inrPauli Q₂)
            = inlPauli P₁ * (inrPauli P₂ * inlPauli Q₁) * inrPauli Q₂ := by simp [mul_assoc]
          _ = inlPauli P₁ * (inlPauli Q₁ * inrPauli P₂) * inrPauli Q₂ := by rw [← hcomm]
          _ = inlPauli P₁ * inlPauli Q₁ * (inrPauli P₂ * inrPauli Q₂) := by simp [mul_assoc]
      one_mem' := ⟨1, C₁.stabilizer.one_mem, 1, C₂.stabilizer.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩
        refine ⟨P₁⁻¹, C₁.stabilizer.inv_mem hP₁, P₂⁻¹, C₂.stabilizer.inv_mem hP₂, ?_⟩
        rw [_root_.mul_inv_rev, ← map_inv, ← map_inv]
        exact (commute_inlPauli_inrPauli (ι₁ := ι₁) (ι₂ := ι₂) P₁⁻¹ P₂⁻¹).eq.symm }
  comm_stabilizer := by
    rintro _ _ ⟨P₁, hP₁, P₂, hP₂, rfl⟩ ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩
    refine Commute.mul_left ?_ ?_
    · exact Commute.mul_right (Commute.map (C₁.comm_stabilizer hP₁ hQ₁) inlPauli)
        (commute_inlPauli_inrPauli P₁ Q₂)
    · exact Commute.mul_right (commute_inlPauli_inrPauli Q₁ P₂).symm
        (Commute.map (C₂.comm_stabilizer hP₂ hQ₂) inrPauli)
  negOne_notMem := by
    rintro ⟨P₁, hP₁, P₂, hP₂, hEq⟩
    have h0₁ : P₁.symplecticVec = 0 := by
      ext q
      · have h := congrFun (congrArg PauliOp.xVec hEq) (.inl q)
        simpa using h.symm
      · have h := congrFun (congrArg PauliOp.zVec hEq) (.inl q)
        simpa using h.symm
    have h0₂ : P₂.symplecticVec = 0 := by
      ext q
      · have h := congrFun (congrArg PauliOp.xVec hEq) (.inr q)
        simpa using h.symm
      · have h := congrFun (congrArg PauliOp.zVec hEq) (.inr q)
        simpa using h.symm
    have h1 := C₁.eq_one_of_symplecticVec_eq_zero hP₁ h0₁
    have h2 := C₂.eq_one_of_symplecticVec_eq_zero hP₂ h0₂
    rw [h1, h2, map_one, map_one, mul_one] at hEq
    exact PauliOp.negOne_ne_one hEq

theorem mem_stabilizer_prodStabilizerCode_iff {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    {P : PauliOp (ι₁ ⊕ ι₂)} :
    P ∈ (prodStabilizerCode C₁ C₂).stabilizer ↔
      ∃ P₁ ∈ C₁.stabilizer, ∃ P₂ ∈ C₂.stabilizer, P = inlPauli P₁ * inrPauli P₂ := by
  exact Iff.rfl

theorem inlPauli_mem_prodStabilizerCode {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    {P₁ : PauliOp ι₁} (hP₁ : P₁ ∈ C₁.stabilizer) :
    inlPauli (ι₂ := ι₂) P₁ ∈ (prodStabilizerCode C₁ C₂).stabilizer :=
  mem_stabilizer_prodStabilizerCode_iff.mpr ⟨P₁, hP₁, 1, C₂.stabilizer.one_mem, by simp⟩

theorem inrPauli_mem_prodStabilizerCode {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    {P₂ : PauliOp ι₂} (hP₂ : P₂ ∈ C₂.stabilizer) :
    inrPauli (ι₁ := ι₁) P₂ ∈ (prodStabilizerCode C₁ C₂).stabilizer :=
  mem_stabilizer_prodStabilizerCode_iff.mpr ⟨1, C₁.stabilizer.one_mem, P₂, hP₂, by simp⟩

/-- Logical qubit count of a product stabilizer code is additive: `k(C₁ ⊗ C₂) = k(C₁) + k(C₂)`. -/
theorem numLogicalQubits_prodStabilizerCode (C₁ : StabilizerCode ι₁) (C₂ : StabilizerCode ι₂) :
    (prodStabilizerCode C₁ C₂).numLogicalQubits = C₁.numLogicalQubits + C₂.numLogicalQubits := by
  have hmem : ∀ v : ι₁ ⊕ ι₂ → ZMod 2 × ZMod 2,
      v ∈ (prodStabilizerCode C₁ C₂).symplecticSubspace ↔
        v ∘ Sum.inl ∈ C₁.symplecticSubspace ∧ v ∘ Sum.inr ∈ C₂.symplecticSubspace := by
    intro v
    rw [StabilizerCode.mem_symplecticSubspace_iff, StabilizerCode.mem_symplecticSubspace_iff,
      StabilizerCode.mem_symplecticSubspace_iff]
    constructor
    · rintro ⟨_, hmemP, rfl⟩
      obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_stabilizer_prodStabilizerCode_iff.mp hmemP
      refine ⟨⟨P₁, hP₁, ?_⟩, ⟨P₂, hP₂, ?_⟩⟩
      · ext q <;> simp
      · ext q <;> simp
    · rintro ⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩
      refine ⟨inlPauli P₁ * inrPauli P₂,
        mem_stabilizer_prodStabilizerCode_iff.mpr ⟨P₁, hP₁, P₂, hP₂, rfl⟩, ?_⟩
      ext x
      · cases x with
        | inl q => simpa using congrArg Prod.fst (congrFun h1 q)
        | inr q => simpa using congrArg Prod.fst (congrFun h2 q)
      · cases x with
        | inl q => simpa using congrArg Prod.snd (congrFun h1 q)
        | inr q => simpa using congrArg Prod.snd (congrFun h2 q)
  let e : (prodStabilizerCode C₁ C₂).symplecticSubspace ≃ₗ[ZMod 2]
      C₁.symplecticSubspace × C₂.symplecticSubspace :=
    { toFun := fun v ↦ (⟨v.1 ∘ Sum.inl, (hmem v.1).mp v.2 |>.1⟩,
        ⟨v.1 ∘ Sum.inr, (hmem v.1).mp v.2 |>.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨Sum.elim p.1.1 p.2.1, (hmem _).mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun v ↦ Subtype.ext (funext fun x ↦ by cases x <;> rfl)
      right_inv := fun p ↦ by ext <;> rfl }
  have hrk : Module.finrank (ZMod 2) (prodStabilizerCode C₁ C₂).symplecticSubspace =
      Module.finrank (ZMod 2) C₁.symplecticSubspace +
        Module.finrank (ZMod 2) C₂.symplecticSubspace := by
    rw [e.finrank_eq, Module.finrank_prod]
  have hle₁ := C₁.finrank_symplecticSubspace_le_card
  have hle₂ := C₂.finrank_symplecticSubspace_le_card
  rw [StabilizerCode.numLogicalQubits_def, StabilizerCode.numLogicalQubits_def,
    StabilizerCode.numLogicalQubits_def, hrk, Fintype.card_sum]
  omega

/-- Tensor product of codewords lies in the product code subspace. -/
theorem tensorState_mem_prodStabilizerCode {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    {ψ : QubitHilbert ι₁} {φ : QubitHilbert ι₂} (hψ : ψ ∈ C₁.codeSubspace)
    (hφ : φ ∈ C₂.codeSubspace) :
    tensorState ψ φ ∈ (prodStabilizerCode C₁ C₂).codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff] at hψ hφ ⊢
  intro P hP
  obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := mem_stabilizer_prodStabilizerCode_iff.mp hP
  rw [PauliOp.toLin_mul, LinearMap.comp_apply, inrPauli_toLin_tensorState, hφ P₂ hP₂,
    inlPauli_toLin_tensorState, hψ P₁ hP₁]

/-- Bipartite linear isometric encoding of two (possibly heterogeneous) single-qubit stabilizer
codes `Q₁` and `Q₂`. -/
def encodePair (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂) :
    EuclideanSpace ℂ (Bool × Bool) →ₗᵢ[ℂ] QubitHilbert (ι₁ ⊕ ι₂) :=
  LinearMap.isometryOfInner
    { toFun := fun Ψ ↦ ∑ p : Bool × Bool, Ψ.ofLp p • tensorState (Q₁.basisKet p.1) (Q₂.basisKet p.2)
      map_add' := fun Ψ Φ ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c Ψ ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          smul_smul] }
    (fun Ψ Φ ↦ by
      change inner ℂ
        (∑ p : Bool × Bool, Ψ.ofLp p • tensorState (Q₁.basisKet p.1) (Q₂.basisKet p.2))
        (∑ q : Bool × Bool, Φ.ofLp q • tensorState (Q₁.basisKet q.1) (Q₂.basisKet q.2)) =
        inner ℂ Ψ Φ
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_tensorState]
      have h1 := orthonormal_iff_ite.mp Q₁.orthonormal_basisKet
      have h2 := orthonormal_iff_ite.mp Q₂.orthonormal_basisKet
      simp only [h1, h2, mul_ite, mul_one, mul_zero]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · simp [RCLike.star_def, mul_comm]
      · intro q _ hqp
        by_cases h1eq : p.1 = q.1
        · have h2ne : p.2 ≠ q.2 := fun h ↦ hqp (Prod.ext h1eq.symm h.symm)
          simp [h2ne]
        · simp [h1eq]
      · intro h; exact (h (mem_univ p)).elim)

theorem encodePair_apply (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂)
    (Ψ : EuclideanSpace ℂ (Bool × Bool)) :
    encodePair Q₁ Q₂ Ψ =
      ∑ p : Bool × Bool, Ψ.ofLp p • tensorState (Q₁.basisKet p.1) (Q₂.basisKet p.2) := by
  rfl

@[simp] theorem encodePair_ket (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂) (a b : Bool) :
    encodePair Q₁ Q₂ (ket (a, b)) = tensorState (Q₁.basisKet a) (Q₂.basisKet b) := by
  rw [encodePair_apply, Finset.sum_eq_single (a, b)]
  · simp
  · intro q _ hq; simp [hq]
  · intro h; exact (h (mem_univ _)).elim

theorem encodePair_prodState (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂)
    (ψ φ : EuclideanSpace ℂ Bool) :
    encodePair Q₁ Q₂ (prodState ψ φ) = tensorState (Q₁.encode ψ) (Q₂.encode φ) := by
  ext x
  simp only [encodePair_apply, Fintype.sum_prod_type, Fintype.sum_bool, prodState_apply,
    EncodedQubit.basisKet_false, EncodedQubit.basisKet_true, EncodedQubit.encode_apply,
    tensorState_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem encodePair_mem_codeSubspace (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂)
    (Ψ : EuclideanSpace ℂ (Bool × Bool)) :
    encodePair Q₁ Q₂ Ψ ∈ (prodStabilizerCode Q₁.code Q₂.code).codeSubspace := by
  rw [encodePair_apply]
  exact Submodule.sum_mem _ fun p _ ↦
    Submodule.smul_mem _ _ (tensorState_mem_prodStabilizerCode (Q₁.basisKet_mem p.1)
      (Q₂.basisKet_mem p.2))

/-- The image of `encodePair Q₁ Q₂` is the entire product code subspace of `Q₁.code ⊗ Q₂.code`. -/
theorem range_encodePair (Q₁ : EncodedQubit ι₁) (Q₂ : EncodedQubit ι₂) :
    LinearMap.range (encodePair Q₁ Q₂).toLinearMap =
      (prodStabilizerCode Q₁.code Q₂.code).codeSubspace := by
  have hle : LinearMap.range (encodePair Q₁ Q₂).toLinearMap ≤
      (prodStabilizerCode Q₁.code Q₂.code).codeSubspace := by
    rintro _ ⟨Ψ, rfl⟩
    exact encodePair_mem_codeSubspace Q₁ Q₂ Ψ
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj (encodePair Q₁ Q₂).injective,
    (prodStabilizerCode Q₁.code Q₂.code).finrank_codeSubspace,
    numLogicalQubits_prodStabilizerCode, Q₁.num_logical, Q₂.num_logical, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_bool]
  norm_num

end ProductCodes

end Papers.arxiv_2601_10964
