module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2607_13666.Substructures
public import TauCeti.InformationTheory.Coding.EuclideanDual

import TauCeti.InformationTheory.Hamming

/-!
# CSS Codes, Lifted-Product QLDPC Codes, and Quasi-Cyclic Specializations

This module formalizes Calderbank–Shor–Steane (CSS) quantum codes, QLDPC codes, syndrome-based
decoding degeneracy, Panteleev–Kalachev lifted-product CSS codes over finite abelian groups,
generalized bicycle (GB) codes, quasi-cyclic generalized hypergraph product (QC-GHP) codes, the
running `[[48, 6, 8]]` GB and `[[882, 24, d]]` QC-GHP examples, and degree/biregularity
preservation under cyclic lifts from `main.tex`
(`arXiv:2607.13666v1`), proved under standard Lean axioms.

## Main declarations

- **CSS & QLDPC codes**: `CSSCode`, `CSSCode.generatedBy_hz_le_checkedBy_hx`,
  `CSSCode.finrank_xLogicalQuotient`, `CSSCode.finrank_zLogicalQuotient`, `pauliWeight`,
  `CSSCode.minDistance`, `CSSCode.minDistance_eq_sInf_pure`, `CSSCode.xSyndrome`,
  `CSSCode.zSyndrome`, `CSSCode.IsDegenerateXError`, `CSSCode.IsDegenerateZError`, `IsQLDPCCode`,
  `IsQLDPCFamily`.
- **Group-algebra lifts & lifted products**: `permMatrix`, `groupRingLiftHom`,
  `groupRingInvolution`, `matrixGroupStar`, `binaryLift`, `binaryLift_matrixGroupStar`,
  `liftedProductHX`, `liftedProductHZ`, `liftedProduct_comm`, `liftedProductCSSCode`.
- **QC-GHP & GB codes**: `circulantLift`, `qcGhpHX`, `qcGhpHZ`, `qcGhpCSSCode`,
  `qcGhp_colWeight_left`, `qcGhp_colWeight_right`, `qcGhp_rowWeight`,
  `isRegularParityCheck_qcGhpHX`, `gbPoly`, `gbHX`, `gbHZ`, `gbCSSCode`,
  `isRegularParityCheck_gbHX`.
- **Running code examples**: `gb48Sa`, `gb48Sb`, `gb48CSSCode`, `gb48CSSCode_logicalDim`,
  `ghp882H1`, `ghp882B`, `ghp882CSSCode`, `isRegularParityCheck_ghp882HX`,
  `isBiregular_tannerGraph_ghp882HX`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`):
- `\label{def:css}`, `\label{eq:css-commutation}` (§2.3.1): `CSSCode`, `CSSCode.logicalDim`,
  `CSSCode.minDistance`, `CSSCode.generatedBy_hz_le_checkedBy_hx`,
  `CSSCode.finrank_xLogicalQuotient`, `CSSCode.finrank_zLogicalQuotient`.
- `\label{def:qldpc}` & §2.3.3: `IsQLDPCCode`, `IsQLDPCFamily`, `CSSCode.xSyndrome`,
  `CSSCode.zSyndrome`, `CSSCode.IsDegenerateXError`, `CSSCode.IsDegenerateZError`.
- `\label{def:liftedproduct}` (§3.2): `permMatrix`, `groupRingInvolution`, `matrixGroupStar`,
  `binaryLift`, `liftedProductHX`, `liftedProductHZ`, `liftedProductCSSCode`.
- `\label{ex:gb}` (§3.2): `gbHX`, `gbHZ`, `gbCSSCode`, `gb48CSSCode`, `gb48CSSCode_logicalDim`.
- `\label{ex:ghp}`, `\label{sec:qcghp-properties}` (§3.2–3.3):
  `qcGhpHX`, `qcGhpHZ`, `qcGhpCSSCode`, `isRegularParityCheck_qcGhpHX`, `ghp882H1`, `ghp882B`,
  `ghp882CSSCode`, `isRegularParityCheck_ghp882HX`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix Kronecker

/-! ### 1. CSS Codes, Logical Dimension, Minimum Distance, and Syndrome Decoding -/

/-- A Calderbank–Shor–Steane (CSS) quantum code specified by binary `X`-check matrix
`H_X : Matrix W_X V (ZMod 2)` and `Z`-check matrix `H_Z : Matrix W_Z V (ZMod 2)` satisfying
the symplectic orthogonality condition `H_X * H_Zᵀ = 0` over `ZMod 2`. -/
@[ext]
structure CSSCode (W_X W_Z V : Type*) [Fintype W_X] [Fintype W_Z] [Fintype V] where
  /-- Pure-`X` stabilizer parity-check matrix `H_X`. -/
  hx : Matrix W_X V (ZMod 2)
  /-- Pure-`Z` stabilizer parity-check matrix `H_Z`. -/
  hz : Matrix W_Z V (ZMod 2)
  /-- Stabilizer commutation condition `H_X * H_Zᵀ = 0` over `ZMod 2`. -/
  comm : hx * hzᵀ = 0

section CSSAPI

variable {W_X W_Z V : Type*} [Fintype W_X] [Fintype W_Z] [Fintype V]

/-- Symmetric commutation identity `H_Z * H_Xᵀ = 0` for a CSS code. -/
theorem CSSCode.hz_mul_hx_transpose (C : CSSCode W_X W_Z V) : C.hz * C.hxᵀ = 0 := by
  have h := congrArg Matrix.transpose C.comm
  simpa [Matrix.transpose_mul] using h

/-- In a CSS code, `H_Z.generatedBy ≤ H_X.checkedBy` (`C_Z^⊥ ⊆ C_X`). -/
theorem CSSCode.generatedBy_hz_le_checkedBy_hx (C : CSSCode W_X W_Z V) :
    C.hz.generatedBy ≤ C.hx.checkedBy :=
  Matrix.generatedBy_le_checkedBy_iff.mpr C.comm

/-- Symmetrically, `H_X.generatedBy ≤ H_Z.checkedBy` (`C_X^⊥ ⊆ C_Z`). -/
theorem CSSCode.generatedBy_hx_le_checkedBy_hz (C : CSSCode W_X W_Z V) :
    C.hx.generatedBy ≤ C.hz.checkedBy :=
  Matrix.generatedBy_le_checkedBy_iff.mpr C.hz_mul_hx_transpose

/-- Euclidean dual formulation `C_X^⊥ ≤ C_Z` (`(H_X.checkedBy)^⊥ ≤ H_Z.checkedBy`). -/
theorem CSSCode.euclideanDual_checkedBy_hx_le_checkedBy_hz (C : CSSCode W_X W_Z V) :
    Submodule.euclideanDual C.hx.checkedBy ≤ C.hz.checkedBy := by
  have heq : C.hx.checkedBy = Submodule.euclideanDual C.hx.generatedBy := by
    ext x
    rw [Submodule.mem_euclideanDual, Matrix.mem_checkedBy_iff]
    constructor
    · intro hx y hy
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
      rw [← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
    · intro h
      ext i
      have hi := h (C.hx.row i) (Matrix.row_mem_generatedBy C.hx i)
      simpa [Matrix.mulVec, Matrix.row] using hi
  rw [heq, Submodule.euclideanDual_euclideanDual]
  exact C.generatedBy_hx_le_checkedBy_hz

/-- Number of physical qubits `n = |V|`. -/
def CSSCode.numQubits (_C : CSSCode W_X W_Z V) : ℕ := Fintype.card V

theorem CSSCode.numQubits_def (C : CSSCode W_X W_Z V) : C.numQubits = Fintype.card V := by rfl

/-- Number of logical qubits `k = |V| - rank(H_X) - rank(H_Z)`. -/
noncomputable def CSSCode.logicalDim (C : CSSCode W_X W_Z V) : ℕ :=
  Fintype.card V - C.hx.rank - C.hz.rank

theorem CSSCode.logicalDim_def (C : CSSCode W_X W_Z V) :
    C.logicalDim = Fintype.card V - C.hx.rank - C.hz.rank := by rfl

/-- Rank inequality `rank(H_X) + rank(H_Z) ≤ |V|` forced by `H_X * H_Zᵀ = 0`. -/
theorem CSSCode.rank_hx_add_rank_hz_le_card (C : CSSCode W_X W_Z V) :
    C.hx.rank + C.hz.rank ≤ Fintype.card V := by
  have hle : Module.finrank (ZMod 2) C.hz.generatedBy ≤
      Module.finrank (ZMod 2) C.hx.checkedBy :=
    Submodule.finrank_mono C.generatedBy_hz_le_checkedBy_hx
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hle
  have hrk : C.hx.rank ≤ Fintype.card V := by
    rw [← Matrix.finrank_generatedBy]
    simpa [Module.finrank_fintype_fun_eq_card] using
      (Submodule.finrank_le C.hx.generatedBy)
  omega

/-- Logical `Z`-operator quotient `H_X.checkedBy ⧸ (H_Z.generatedBy.comap H_X.checkedBy.subtype)`
has dimension `logicalDim = |V| - rank(H_X) - rank(H_Z)`. -/
theorem CSSCode.finrank_zLogicalQuotient (C : CSSCode W_X W_Z V) :
    Module.finrank (ZMod 2)
      (C.hx.checkedBy ⧸ C.hz.generatedBy.comap C.hx.checkedBy.subtype) = C.logicalDim := by
  let S := C.hz.generatedBy.comap C.hx.checkedBy.subtype
  have hmap : S.map C.hx.checkedBy.subtype = C.hz.generatedBy := by
    apply Submodule.map_comap_eq_self
    simpa [Submodule.range_subtype] using C.generatedBy_hz_le_checkedBy_hx
  have hS : Module.finrank (ZMod 2) S = C.hz.rank := by
    have hinj := Submodule.finrank_map_subtype_eq C.hx.checkedBy S
    rw [← hinj, hmap, Matrix.finrank_generatedBy]
  have hadd : Module.finrank (ZMod 2) (C.hx.checkedBy ⧸ S) + C.hz.rank =
      Fintype.card V - C.hx.rank := by
    have hq := Submodule.finrank_quotient_add_finrank S
    rw [hS, Matrix.finrank_checkedBy] at hq
    exact hq
  rw [CSSCode.logicalDim_def, Nat.eq_sub_of_add_eq hadd]

/-- Logical `X`-operator quotient `H_Z.checkedBy ⧸ (H_X.generatedBy.comap H_Z.checkedBy.subtype)`
has dimension `logicalDim = |V| - rank(H_X) - rank(H_Z)`. -/
theorem CSSCode.finrank_xLogicalQuotient (C : CSSCode W_X W_Z V) :
    Module.finrank (ZMod 2)
      (C.hz.checkedBy ⧸ C.hx.generatedBy.comap C.hz.checkedBy.subtype) = C.logicalDim := by
  let S := C.hx.generatedBy.comap C.hz.checkedBy.subtype
  have hmap : S.map C.hz.checkedBy.subtype = C.hx.generatedBy := by
    apply Submodule.map_comap_eq_self
    simpa [Submodule.range_subtype] using C.generatedBy_hx_le_checkedBy_hz
  have hS : Module.finrank (ZMod 2) S = C.hx.rank := by
    have hinj := Submodule.finrank_map_subtype_eq C.hz.checkedBy S
    rw [← hinj, hmap, Matrix.finrank_generatedBy]
  have hadd : Module.finrank (ZMod 2) (C.hz.checkedBy ⧸ S) + C.hx.rank =
      Fintype.card V - C.hz.rank := by
    have hq := Submodule.finrank_quotient_add_finrank S
    rw [hS, Matrix.finrank_checkedBy] at hq
    exact hq
  rw [CSSCode.logicalDim_def, Nat.sub_right_comm, Nat.eq_sub_of_add_eq hadd]

/-- Symplectic weight of an `n`-qubit Pauli operator `(e_X, e_Z) : (V → ZMod 2) × (V → ZMod 2)`,
counting qubits where either `e_X v ≠ 0` or `e_Z v ≠ 0`. -/
def pauliWeight (e : (V → ZMod 2) × (V → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun v : V ↦ e.1 v ≠ 0 ∨ e.2 v ≠ 0).card

theorem pauliWeight_def (e : (V → ZMod 2) × (V → ZMod 2)) :
    pauliWeight e = (Finset.univ.filter fun v : V ↦ e.1 v ≠ 0 ∨ e.2 v ≠ 0).card := by rfl

/-- Minimum Pauli weight of a symplectic operator `(e_X, e_Z)` commuting with all stabilizers
(`e_X ∈ H_Z.checkedBy ∧ e_Z ∈ H_X.checkedBy`) but lying outside the stabilizer group
`¬ (e_X ∈ H_X.generatedBy ∧ e_Z ∈ H_Z.generatedBy)`. -/
noncomputable def CSSCode.minDistance (C : CSSCode W_X W_Z V) : ℕ :=
  sInf {w : ℕ | ∃ e : (V → ZMod 2) × (V → ZMod 2),
    e.1 ∈ C.hz.checkedBy ∧ e.2 ∈ C.hx.checkedBy ∧
    ¬ (e.1 ∈ C.hx.generatedBy ∧ e.2 ∈ C.hz.generatedBy) ∧ pauliWeight e = w}

theorem CSSCode.minDistance_def (C : CSSCode W_X W_Z V) :
    C.minDistance = sInf {w : ℕ | ∃ e : (V → ZMod 2) × (V → ZMod 2),
      e.1 ∈ C.hz.checkedBy ∧ e.2 ∈ C.hx.checkedBy ∧
      ¬ (e.1 ∈ C.hx.generatedBy ∧ e.2 ∈ C.hz.generatedBy) ∧ pauliWeight e = w} := by rfl

/-- Minimum CSS distance equals the minimum Hamming weight over non-stabilizer logical `X` and `Z`
operators `(H_Z.checkedBy \ H_X.generatedBy) ∪ (H_X.checkedBy \ H_Z.generatedBy)`. -/
theorem CSSCode.minDistance_eq_sInf_pure (C : CSSCode W_X W_Z V) :
    C.minDistance = sInf {w : ℕ |
      (∃ x : V → ZMod 2, x ∈ C.hz.checkedBy ∧ x ∉ C.hx.generatedBy ∧ hammingNorm x = w) ∨
      (∃ z : V → ZMod 2, z ∈ C.hx.checkedBy ∧ z ∉ C.hz.generatedBy ∧ hammingNorm z = w)} := by
  rw [CSSCode.minDistance_def]
  let S₁ : Set ℕ := {w : ℕ | ∃ e : (V → ZMod 2) × (V → ZMod 2),
    e.1 ∈ C.hz.checkedBy ∧ e.2 ∈ C.hx.checkedBy ∧
    ¬ (e.1 ∈ C.hx.generatedBy ∧ e.2 ∈ C.hz.generatedBy) ∧ pauliWeight e = w}
  let S₂ : Set ℕ := {w : ℕ |
    (∃ x : V → ZMod 2, x ∈ C.hz.checkedBy ∧ x ∉ C.hx.generatedBy ∧ hammingNorm x = w) ∨
    (∃ z : V → ZMod 2, z ∈ C.hx.checkedBy ∧ z ∉ C.hz.generatedBy ∧ hammingNorm z = w)}
  change sInf S₁ = sInf S₂
  apply le_antisymm
  · by_cases hemp : S₂.Nonempty
    · have hmem : sInf S₂ ∈ S₂ := Nat.sInf_mem hemp
      rcases hmem with ⟨x, hx1, hx2, hwx⟩ | ⟨z, hz1, hz2, hwz⟩
      · rw [← hwx]
        refine Nat.sInf_le ⟨(x, 0), hx1, C.hx.checkedBy.zero_mem, fun h ↦ hx2 h.1, ?_⟩
        simp [pauliWeight_def, hammingNorm]
      · rw [← hwz]
        refine Nat.sInf_le ⟨(0, z), C.hz.checkedBy.zero_mem, hz1, fun h ↦ hz2 h.2, ?_⟩
        simp [pauliWeight_def, hammingNorm]
    · have h1 : sInf S₁ = 0 := by
        rw [Nat.sInf_eq_zero]; right; ext w
        simp only [S₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨x, z⟩, hx, hz, hnot, rfl⟩
        apply hemp
        by_cases hxG : x ∈ C.hx.generatedBy
        · exact ⟨hammingNorm z, Or.inr ⟨z, hz, fun hzG ↦ hnot ⟨hxG, hzG⟩, rfl⟩⟩
        · exact ⟨hammingNorm x, Or.inl ⟨x, hx, hxG, rfl⟩⟩
      rw [h1]; exact Nat.zero_le _
  · by_cases hemp : S₁.Nonempty
    · have hmem : sInf S₁ ∈ S₁ := Nat.sInf_mem hemp
      rcases hmem with ⟨⟨x, z⟩, hx, hz, hnot, hw⟩
      rw [← hw]
      by_cases hxG : x ∈ C.hx.generatedBy
      · have hzG : z ∉ C.hz.generatedBy := fun h ↦ hnot ⟨hxG, h⟩
        refine (Nat.sInf_le (s := S₂) (Or.inr ⟨z, hz, hzG, rfl⟩)).trans ?_
        rw [hammingNorm, pauliWeight_def]
        exact Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, Or.inr hv.2⟩
      · refine (Nat.sInf_le (s := S₂) (Or.inl ⟨x, hx, hxG, rfl⟩)).trans ?_
        rw [hammingNorm, pauliWeight_def]
        exact Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, Or.inl hv.2⟩
    · have h2 : sInf S₂ = 0 := by
        rw [Nat.sInf_eq_zero]; right; ext w
        simp only [S₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨x, hx1, hx2, rfl⟩ | ⟨z, hz1, hz2, rfl⟩)
        · exact hemp ⟨pauliWeight (x, 0), (x, 0), hx1, C.hx.checkedBy.zero_mem,
            fun h ↦ hx2 h.1, rfl⟩
        · exact hemp ⟨pauliWeight (0, z), (0, z), C.hz.checkedBy.zero_mem, hz1,
            fun h ↦ hz2 h.2, rfl⟩
      rw [h2]; exact Nat.zero_le _

/-- `X`-Tanner graph `G_X = tannerGraph C.hx` of a CSS code. -/
def CSSCode.xTannerGraph (C : CSSCode W_X W_Z V) : SimpleGraph (V ⊕ W_X) := tannerGraph C.hx

theorem CSSCode.xTannerGraph_def (C : CSSCode W_X W_Z V) :
    C.xTannerGraph = tannerGraph C.hx := by rfl

/-- `Z`-Tanner graph `G_Z = tannerGraph C.hz` of a CSS code. -/
def CSSCode.zTannerGraph (C : CSSCode W_X W_Z V) : SimpleGraph (V ⊕ W_Z) := tannerGraph C.hz

theorem CSSCode.zTannerGraph_def (C : CSSCode W_X W_Z V) :
    C.zTannerGraph = tannerGraph C.hz := by rfl

/-- `X`-syndrome `H_X *ᵥ e_Z` produced by measuring pure-`X` stabilizers on `Z`-error `e_Z`. -/
def CSSCode.xSyndrome (C : CSSCode W_X W_Z V) (eZ : V → ZMod 2) : W_X → ZMod 2 := C.hx *ᵥ eZ

theorem CSSCode.xSyndrome_def (C : CSSCode W_X W_Z V) (eZ : V → ZMod 2) :
    C.xSyndrome eZ = C.hx *ᵥ eZ := by rfl

/-- `Z`-syndrome `H_Z *ᵥ e_X` produced by measuring pure-`Z` stabilizers on `X`-error `e_X`. -/
def CSSCode.zSyndrome (C : CSSCode W_X W_Z V) (eX : V → ZMod 2) : W_Z → ZMod 2 := C.hz *ᵥ eX

theorem CSSCode.zSyndrome_def (C : CSSCode W_X W_Z V) (eX : V → ZMod 2) :
    C.zSyndrome eX = C.hz *ᵥ eX := by rfl

/-- Two `X`-error estimates `eHatX, eX` differ by a degenerate `X`-stabilizer iff
`eHatX - eX ∈ H_X.generatedBy` (in which case they produce identical `Z`-syndromes). -/
def CSSCode.IsDegenerateXError (C : CSSCode W_X W_Z V) (eHatX eX : V → ZMod 2) : Prop :=
  eHatX - eX ∈ C.hx.generatedBy

theorem CSSCode.isDegenerateXError_def (C : CSSCode W_X W_Z V) (eHatX eX : V → ZMod 2) :
    C.IsDegenerateXError eHatX eX = (eHatX - eX ∈ C.hx.generatedBy) := by rfl

/-- Any degenerate `X`-error residual `eHatX - eX ∈ H_X.generatedBy` preserves `zSyndrome`. -/
theorem CSSCode.zSyndrome_eq_of_isDegenerateXError (C : CSSCode W_X W_Z V)
    {eHatX eX : V → ZMod 2} (hdeg : C.IsDegenerateXError eHatX eX) :
    C.zSyndrome eHatX = C.zSyndrome eX := by
  rw [CSSCode.isDegenerateXError_def] at hdeg
  have hker : eHatX - eX ∈ C.hz.checkedBy := C.generatedBy_hx_le_checkedBy_hz hdeg
  rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, sub_eq_zero] at hker
  simpa [CSSCode.zSyndrome_def] using hker

/-- Two `Z`-error estimates `eHatZ, eZ` differ by a degenerate `Z`-stabilizer iff
`eHatZ - eZ ∈ H_Z.generatedBy`. -/
def CSSCode.IsDegenerateZError (C : CSSCode W_X W_Z V) (eHatZ eZ : V → ZMod 2) : Prop :=
  eHatZ - eZ ∈ C.hz.generatedBy

theorem CSSCode.isDegenerateZError_def (C : CSSCode W_X W_Z V) (eHatZ eZ : V → ZMod 2) :
    C.IsDegenerateZError eHatZ eZ = (eHatZ - eZ ∈ C.hz.generatedBy) := by rfl

theorem CSSCode.xSyndrome_eq_of_isDegenerateZError (C : CSSCode W_X W_Z V)
    {eHatZ eZ : V → ZMod 2} (hdeg : C.IsDegenerateZError eHatZ eZ) :
    C.xSyndrome eHatZ = C.xSyndrome eZ := by
  rw [CSSCode.isDegenerateZError_def] at hdeg
  have hker : eHatZ - eZ ∈ C.hx.checkedBy := C.generatedBy_hz_le_checkedBy_hx hdeg
  rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_sub, sub_eq_zero] at hker
  simpa [CSSCode.xSyndrome_def] using hker

/-- A finite-length QLDPC code is a CSS code whose `H_X` and `H_Z` are `(γMax, kMax)`-sparse. -/
def IsQLDPCCode (C : CSSCode W_X W_Z V) (γMax kMax : ℕ) : Prop :=
  IsLDPCMatrix C.hx γMax kMax ∧ IsLDPCMatrix C.hz γMax kMax

theorem isQLDPCCode_def (C : CSSCode W_X W_Z V) (γMax kMax : ℕ) :
    IsQLDPCCode C γMax kMax = (IsLDPCMatrix C.hx γMax kMax ∧ IsLDPCMatrix C.hz γMax kMax) := by
  rfl

/-- An indexed family `(C i)` of CSS codes is a bounded-degree QLDPC family if both parity-check
families `(C i).hx` and `(C i).hz` are bounded-degree LDPC families. -/
def IsQLDPCFamily {ι : Type*} {W_X W_Z V : ι → Type*}
    [∀ i, Fintype (W_X i)] [∀ i, Fintype (W_Z i)] [∀ i, Fintype (V i)]
    (C : ∀ i, CSSCode (W_X i) (W_Z i) (V i)) : Prop :=
  IsLDPCFamily (fun i ↦ (C i).hx) ∧ IsLDPCFamily (fun i ↦ (C i).hz)

theorem isQLDPCFamily_def {ι : Type*} {W_X W_Z V : ι → Type*}
    [∀ i, Fintype (W_X i)] [∀ i, Fintype (W_Z i)] [∀ i, Fintype (V i)]
    (C : ∀ i, CSSCode (W_X i) (W_Z i) (V i)) :
    IsQLDPCFamily C = (IsLDPCFamily (fun i ↦ (C i).hx) ∧ IsLDPCFamily (fun i ↦ (C i).hz)) := by
  rfl

end CSSAPI

/-! ### 2. Group-Algebra Lifts and Panteleev–Kalachev Lifted-Product CSS Codes -/

section PermMatrixNoFintype

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Regular permutation matrix `P_g : Matrix G G (ZMod 2)` over `ZMod 2` for `g : G`, with
`(P_g)_{h, k} = 1` iff `h = g + k` (i.e. `h - k = g`). -/
def permMatrix (g : G) : Matrix G G (ZMod 2) :=
  Matrix.of fun h k ↦ if h - k = g then 1 else 0

theorem permMatrix_def (g : G) :
    permMatrix g = Matrix.of fun h k ↦ if h - k = g then (1 : ZMod 2) else 0 := by rfl

@[simp, grind =] theorem permMatrix_apply (g h k : G) :
    permMatrix g h k = if h - k = g then 1 else 0 := by rfl

@[simp] theorem permMatrix_zero : permMatrix (0 : G) = 1 := by
  ext h k
  simp [permMatrix_apply, Matrix.one_apply, sub_eq_zero]

/-- Inversion corresponds to matrix transpose: `P_{-g} = P_gᵀ`. -/
@[simp] theorem permMatrix_neg (g : G) : permMatrix (-g) = (permMatrix g)ᵀ := by
  ext h k
  simp only [permMatrix_apply, Matrix.transpose_apply]
  have heq : (h - k = -g) ↔ (k - h = g) := by
    constructor <;> intro h1 <;> [rw [← neg_sub, h1, neg_neg]; rw [← neg_sub, h1]]
  simp [heq]

end PermMatrixNoFintype

section GroupRingStarNoFintype

variable {G : Type*} [AddCommGroup G]

/-- Group-algebra involution `(∑ a_g [g])* = ∑ a_g [-g]` on `AddMonoidAlgebra (ZMod 2) G`. -/
noncomputable def groupRingInvolution :
    AddMonoidAlgebra (ZMod 2) G →+* AddMonoidAlgebra (ZMod 2) G :=
  (AddMonoidAlgebra.domCongr (R := ZMod 2) (A := ZMod 2) (AddEquiv.neg G)).toRingEquiv.toRingHom

theorem groupRingInvolution_coeff (p : AddMonoidAlgebra (ZMod 2) G) (g : G) :
    (groupRingInvolution p).coeff g = p.coeff (-g) := by
  change (AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg G) p).coeff g =
    p.coeff (-g)
  rw [AddMonoidAlgebra.coeff_domCongr]
  simp

@[simp] theorem groupRingInvolution_involutive (p : AddMonoidAlgebra (ZMod 2) G) :
    groupRingInvolution (groupRingInvolution p) = p := by
  ext g; simp [groupRingInvolution_coeff]

@[simp] theorem groupRingInvolution_single (g : G) (a : ZMod 2) :
    groupRingInvolution (AddMonoidAlgebra.single g a) = AddMonoidAlgebra.single (-g) a := by
  change AddMonoidAlgebra.domCongr (ZMod 2) (ZMod 2) (AddEquiv.neg G)
    (AddMonoidAlgebra.single g a) = AddMonoidAlgebra.single (-g) a
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

/-- Conjugate-transpose `M*` of a matrix over `AddMonoidAlgebra (ZMod 2) G`:
`(matrixGroupStar M) i j = groupRingInvolution (M j i)`. -/
noncomputable def matrixGroupStar {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    Matrix C R (AddMonoidAlgebra (ZMod 2) G) :=
  Mᵀ.map groupRingInvolution

theorem matrixGroupStar_def {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    matrixGroupStar M = Mᵀ.map groupRingInvolution := by rfl

@[simp, grind =] theorem matrixGroupStar_apply {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) (j : C) (i : R) :
    matrixGroupStar M j i = groupRingInvolution (M i j) := by rfl

@[simp] theorem matrixGroupStar_involutive {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    matrixGroupStar (matrixGroupStar M) = M := by
  ext i j; simp

private lemma matrixGroupStar_kronecker {R₁ C₁ R₂ C₂ : Type*}
    (A : Matrix R₁ C₁ (AddMonoidAlgebra (ZMod 2) G))
    (B : Matrix R₂ C₂ (AddMonoidAlgebra (ZMod 2) G)) :
    matrixGroupStar (A ⊗ₖ B) = matrixGroupStar A ⊗ₖ matrixGroupStar B := by
  ext ⟨c₁, c₂⟩ ⟨r₁, r₂⟩
  simp [Matrix.kroneckerMap_apply, map_mul]

private lemma matrixGroupStar_one (n : Type*) [DecidableEq n] :
    matrixGroupStar (1 : Matrix n n (AddMonoidAlgebra (ZMod 2) G)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]

end GroupRingStarNoFintype

section LiftedProduct

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Regular representation homomorphism `P_{g + g'} = P_g * P_{g'}`. -/
theorem permMatrix_add (g g' : G) : permMatrix (g + g') = permMatrix g * permMatrix g' := by
  ext h k
  rw [Matrix.mul_apply, permMatrix_apply]
  have hsum : ∑ x : G, permMatrix g h x * permMatrix g' x k =
      ∑ x : G, if x = h - g ∧ x - k = g' then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [permMatrix_apply]
    by_cases h1 : h - x = g <;> by_cases h2 : x - k = g'
    · have hx : x = h - g := by rw [← h1, sub_sub_cancel]
      simp [hx]
    · simp [h1, h2]
    · have hx : x ≠ h - g := fun hc ↦ h1 (by rw [hc, sub_sub_cancel])
      simp [h1, h2, hx]
    · simp [h1, h2]
  rw [hsum]
  by_cases hgg : h - k = g + g'
  · have huniq : ∀ x : G, (x = h - g ∧ x - k = g') ↔ x = h - g := by
      intro x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
      rw [hx, sub_right_comm, hgg, add_sub_cancel_left]
    simp [hgg, huniq]
  · have hemp : ∀ x : G, ¬ (x = h - g ∧ x - k = g') := by
      rintro x ⟨rfl, h2⟩
      apply hgg
      rw [← h2]; abel
    simp [hgg, hemp]

/-- Regular representation `Multiplicative G →* Matrix G G (ZMod 2)`. -/
def permMatrixMonoidHom : Multiplicative G →* Matrix G G (ZMod 2) where
  toFun g := permMatrix g.toAdd
  map_one' := permMatrix_zero
  map_mul' g g' := permMatrix_add g.toAdd g'.toAdd

/-- Group-algebra lift `AddMonoidAlgebra (ZMod 2) G →+* Matrix G G (ZMod 2)` sending `∑ a_g [g]`
to `∑ a_g P_g`. -/
noncomputable def groupRingLiftHom : AddMonoidAlgebra (ZMod 2) G →+* Matrix G G (ZMod 2) :=
  (AddMonoidAlgebra.lift (ZMod 2) (Matrix G G (ZMod 2)) G permMatrixMonoidHom).toRingHom

theorem groupRingLiftHom_apply (p : AddMonoidAlgebra (ZMod 2) G) (h k : G) :
    groupRingLiftHom p h k = p.coeff (h - k) := by
  change (AddMonoidAlgebra.lift (ZMod 2) (Matrix G G (ZMod 2)) G permMatrixMonoidHom p) h k =
    p.coeff (h - k)
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, Matrix.sum_apply]
  have hterm : ∀ g : G, (p.coeff g • permMatrixMonoidHom (Multiplicative.ofAdd g)) h k =
      if h - k = g then p.coeff g else 0 := fun g ↦ by
    change (p.coeff g • permMatrix g) h k = if h - k = g then p.coeff g else 0
    simp [Matrix.smul_apply, permMatrix_apply, smul_eq_mul, mul_ite]
  simp_rw [hterm]
  by_cases hmem : h - k ∈ p.coeff.support
  · rw [Finset.sum_eq_single (h - k)]
    · simp
    · intro g _ hg
      have hne : h - k ≠ g := Ne.symm hg
      simp [hne]
    · intro hc; exact False.elim (hc hmem)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro g hg
      have hne : h - k ≠ g := fun heq ↦ hmem (heq ▸ hg)
      simp [hne]

@[simp] theorem groupRingLiftHom_single (g : G) (a : ZMod 2) :
    groupRingLiftHom (AddMonoidAlgebra.single g a) = a • permMatrix g := by
  change AddMonoidAlgebra.lift (ZMod 2) (Matrix G G (ZMod 2)) G permMatrixMonoidHom
    (AddMonoidAlgebra.single g a) = a • permMatrix g
  rw [AddMonoidAlgebra.lift_single]
  rfl

@[simp] theorem groupRingLiftHom_involution (p : AddMonoidAlgebra (ZMod 2) G) :
    groupRingLiftHom (groupRingInvolution p) = (groupRingLiftHom p)ᵀ := by
  ext h k
  rw [groupRingLiftHom_apply, Matrix.transpose_apply, groupRingLiftHom_apply,
    groupRingInvolution_coeff, neg_sub]

/-- Binary lift `M̃ : Matrix (R × G) (C × G) (ZMod 2)` of a group-algebra matrix
`M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)`, replacing each `(i, j)` entry by its `G × G`
regular-representation block. -/
noncomputable def binaryLift {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) : Matrix (R × G) (C × G) (ZMod 2) :=
  Matrix.of fun ig jh ↦ groupRingLiftHom (M ig.1 jh.1) ig.2 jh.2

theorem binaryLift_def {R C : Type*} (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    binaryLift M = Matrix.of fun ig jh ↦ groupRingLiftHom (M ig.1 jh.1) ig.2 jh.2 := by rfl

@[simp, grind =] theorem binaryLift_apply {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) (ig : R × G) (jh : C × G) :
    binaryLift M ig jh = (M ig.1 jh.1).coeff (ig.2 - jh.2) := by
  rw [binaryLift_def, Matrix.of_apply, groupRingLiftHom_apply]

/-- Conjugate-transpose commutes with binary lifting: `binaryLift (M*) = (binaryLift M)ᵀ`. -/
@[simp] theorem binaryLift_matrixGroupStar {R C : Type*}
    (M : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    binaryLift (matrixGroupStar M) = (binaryLift M)ᵀ := by
  ext ⟨j, h⟩ ⟨i, k⟩
  simp [binaryLift_apply, groupRingInvolution_coeff, neg_sub]

/-- Binary lifting respects matrix addition. -/
@[simp] theorem binaryLift_add {R C : Type*}
    (M N : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) :
    binaryLift (M + N) = binaryLift M + binaryLift N := by
  ext ⟨i, h⟩ ⟨j, k⟩; simp [binaryLift_apply]

/-- Binary lifting respects matrix multiplication. -/
@[simp] theorem binaryLift_mul {R S C : Type*} [Fintype S]
    (M : Matrix R S (AddMonoidAlgebra (ZMod 2) G))
    (N : Matrix S C (AddMonoidAlgebra (ZMod 2) G)) :
    binaryLift (M * N) = binaryLift M * binaryLift N := by
  ext ⟨i, h⟩ ⟨j, k⟩
  rw [binaryLift_def, Matrix.of_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply]
  simp only [map_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [binaryLift_def, binaryLift_def, Matrix.of_apply, Matrix.of_apply]

@[simp] theorem binaryLift_zero {R C : Type*} :
    binaryLift (0 : Matrix R C (AddMonoidAlgebra (ZMod 2) G)) = 0 := by
  ext ⟨i, h⟩ ⟨j, k⟩; simp [binaryLift_apply]

/-- General Panteleev–Kalachev lifted-product `X`-parity-check matrix
`H_X = [binaryLift (H₁ ⊗ₖ 1) | binaryLift (1 ⊗ₖ H₂*)]`. -/
noncomputable def liftedProductHX {R₁ N₁ R₂ N₂ : Type*} [DecidableEq N₂] [DecidableEq R₁]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    Matrix ((R₁ × N₂) × G) (((N₁ × N₂) × G) ⊕ ((R₁ × R₂) × G)) (ZMod 2) :=
  Matrix.fromCols (binaryLift (H₁ ⊗ₖ (1 : Matrix N₂ N₂ (AddMonoidAlgebra (ZMod 2) G))))
    (binaryLift ((1 : Matrix R₁ R₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ matrixGroupStar H₂))

theorem liftedProductHX_def {R₁ N₁ R₂ N₂ : Type*} [DecidableEq N₂] [DecidableEq R₁]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    liftedProductHX H₁ H₂ =
      Matrix.fromCols (binaryLift (H₁ ⊗ₖ (1 : Matrix N₂ N₂ (AddMonoidAlgebra (ZMod 2) G))))
        (binaryLift ((1 : Matrix R₁ R₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ matrixGroupStar H₂)) := by
  rfl

/-- General Panteleev–Kalachev lifted-product `Z`-parity-check matrix
`H_Z = [binaryLift (1 ⊗ₖ H₂) | binaryLift (H₁* ⊗ₖ 1)]`. -/
noncomputable def liftedProductHZ {R₁ N₁ R₂ N₂ : Type*} [DecidableEq N₁] [DecidableEq R₂]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    Matrix ((N₁ × R₂) × G) (((N₁ × N₂) × G) ⊕ ((R₁ × R₂) × G)) (ZMod 2) :=
  Matrix.fromCols (binaryLift ((1 : Matrix N₁ N₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ H₂))
    (binaryLift (matrixGroupStar H₁ ⊗ₖ (1 : Matrix R₂ R₂ (AddMonoidAlgebra (ZMod 2) G))))

theorem liftedProductHZ_def {R₁ N₁ R₂ N₂ : Type*} [DecidableEq N₁] [DecidableEq R₂]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    liftedProductHZ H₁ H₂ =
      Matrix.fromCols (binaryLift ((1 : Matrix N₁ N₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ H₂))
        (binaryLift (matrixGroupStar H₁ ⊗ₖ (1 : Matrix R₂ R₂ (AddMonoidAlgebra (ZMod 2) G)))) := by
  rfl

/-- CSS orthogonality `H_X * H_Zᵀ = 0` for any lifted-product pair `(H₁, H₂)` over `ZMod 2[G]`. -/
theorem liftedProduct_comm {R₁ N₁ R₂ N₂ : Type*}
    [Fintype R₁] [Fintype N₁] [Fintype R₂] [Fintype N₂]
    [DecidableEq R₁] [DecidableEq N₁] [DecidableEq R₂] [DecidableEq N₂]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    liftedProductHX H₁ H₂ * (liftedProductHZ H₁ H₂)ᵀ = 0 := by
  rw [liftedProductHX_def, liftedProductHZ_def, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows]
  have h1 : (binaryLift ((1 : Matrix N₁ N₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ H₂))ᵀ =
      binaryLift ((1 : Matrix N₁ N₁ (AddMonoidAlgebra (ZMod 2) G)) ⊗ₖ matrixGroupStar H₂) := by
    rw [← binaryLift_matrixGroupStar, matrixGroupStar_kronecker, matrixGroupStar_one]
  have h2 : (binaryLift (matrixGroupStar H₁ ⊗ₖ
        (1 : Matrix R₂ R₂ (AddMonoidAlgebra (ZMod 2) G))))ᵀ =
      binaryLift (H₁ ⊗ₖ (1 : Matrix R₂ R₂ (AddMonoidAlgebra (ZMod 2) G))) := by
    rw [← binaryLift_matrixGroupStar, matrixGroupStar_kronecker, matrixGroupStar_involutive,
      matrixGroupStar_one]
  rw [h1, h2, ← binaryLift_mul, ← binaryLift_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, ← binaryLift_add]
  have hchar : ∀ x : Matrix (R₁ × N₂) (N₁ × R₂) (AddMonoidAlgebra (ZMod 2) G), x + x = 0 := by
    intro x; ext ⟨r₁, n₂⟩ ⟨n₁, r₂⟩ g; exact CharTwo.add_self_eq_zero _
  rw [hchar, binaryLift_zero]

/-- Panteleev–Kalachev lifted-product quantum CSS code associated with `(H₁, H₂)`. -/
noncomputable def liftedProductCSSCode {R₁ N₁ R₂ N₂ : Type*}
    [Fintype R₁] [Fintype N₁] [Fintype R₂] [Fintype N₂]
    [DecidableEq R₁] [DecidableEq N₁] [DecidableEq R₂] [DecidableEq N₂]
    (H₁ : Matrix R₁ N₁ (AddMonoidAlgebra (ZMod 2) G))
    (H₂ : Matrix R₂ N₂ (AddMonoidAlgebra (ZMod 2) G)) :
    CSSCode ((R₁ × N₂) × G) ((N₁ × R₂) × G) (((N₁ × N₂) × G) ⊕ ((R₁ × R₂) × G)) where
  hx := liftedProductHX H₁ H₂
  hz := liftedProductHZ H₁ H₂
  comm := liftedProduct_comm H₁ H₂

end LiftedProduct

/-! ### 3. Quasi-Cyclic GHP Codes, Generalized Bicycle Codes, and Degree Preservation -/

section QuasiCyclicGHP

/-- Circulant binary matrix `Matrix.circulant (fun x : ZMod ℓ ↦ b.coeff x)` associated with a
group-ring element `b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)`. -/
def circulantLift {ℓ : ℕ} (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    Matrix (ZMod ℓ) (ZMod ℓ) (ZMod 2) :=
  Matrix.circulant fun x ↦ b.coeff x

theorem circulantLift_def {ℓ : ℕ} (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    circulantLift b = Matrix.circulant fun x ↦ b.coeff x := by rfl

@[simp, grind =] theorem circulantLift_apply {ℓ : ℕ} (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ))
    (h k : ZMod ℓ) : circulantLift b h k = b.coeff (h - k) := by rfl

/-- On `G = ZMod ℓ`, `groupRingLiftHom b` agrees identically with `circulantLift b`. -/
theorem groupRingLiftHom_eq_circulantLift {ℓ : ℕ} [NeZero ℓ]
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    groupRingLiftHom b = circulantLift b := by
  ext h k; rw [groupRingLiftHom_apply, circulantLift_apply]

/-- QC-GHP `X`-parity-check matrix `H_X = [binaryLift H₁ | I_{r₁} ⊗ (circulantLift b)ᵀ]`
(`r₂ = n₂ = 1` specialization of `liftedProductHX` over `ZMod ℓ`). -/
noncomputable def qcGhpHX {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    Matrix (Fin r₁ × ZMod ℓ) ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) (ZMod 2) :=
  Matrix.fromCols (binaryLift H₁)
    ((1 : Matrix (Fin r₁) (Fin r₁) (ZMod 2)) ⊗ₖ (circulantLift b)ᵀ)

theorem qcGhpHX_def {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    qcGhpHX H₁ b = Matrix.fromCols (binaryLift H₁)
      ((1 : Matrix (Fin r₁) (Fin r₁) (ZMod 2)) ⊗ₖ (circulantLift b)ᵀ) := by rfl

/-- QC-GHP `Z`-parity-check matrix `H_Z = [I_{n₁} ⊗ circulantLift b | (binaryLift H₁)ᵀ]`. -/
noncomputable def qcGhpHZ {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    Matrix (Fin n₁ × ZMod ℓ) ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) (ZMod 2) :=
  Matrix.fromCols ((1 : Matrix (Fin n₁) (Fin n₁) (ZMod 2)) ⊗ₖ circulantLift b)
    (binaryLift H₁)ᵀ

theorem qcGhpHZ_def {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    qcGhpHZ H₁ b = Matrix.fromCols ((1 : Matrix (Fin n₁) (Fin n₁) (ZMod 2)) ⊗ₖ circulantLift b)
      (binaryLift H₁)ᵀ := by rfl

/-- Equivalence identifying `qcGhpHX H₁ b` with the `r₂ = n₂ = 1` specialization of
`liftedProductHX H₁ (Matrix.of fun _ _ : Fin 1 ↦ b)`. -/
theorem qcGhpHX_eq_submatrix_liftedProductHX {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    qcGhpHX H₁ b = (liftedProductHX H₁ (Matrix.of fun _ _ : Fin 1 ↦ b)).submatrix
      (fun ⟨i, g⟩ ↦ ((i, 0), g))
      (Sum.map (fun ⟨j, g⟩ ↦ ((j, 0), g)) (fun ⟨i, g⟩ ↦ ((i, 0), g))) := by
  ext ⟨i, g⟩ (⟨j, h⟩ | ⟨i', h⟩)
  · simp [qcGhpHX_def, liftedProductHX_def]
  · simp only [qcGhpHX_def, liftedProductHX_def, Matrix.submatrix_apply, Sum.map_inr,
      Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, binaryLift_apply,
      Matrix.transpose_apply, circulantLift_apply]
    by_cases hi : i = i'
    · subst hi
      simp [groupRingInvolution_coeff, neg_sub]
    · simp [hi]

/-- CSS orthogonality `qcGhpHX H₁ b * (qcGhpHZ H₁ b)ᵀ = 0`. -/
theorem qcGhp_comm {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    qcGhpHX H₁ b * (qcGhpHZ H₁ b)ᵀ = 0 := by
  ext ⟨i, g⟩ ⟨j, h⟩
  rw [qcGhpHX_def, qcGhpHZ_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.add_apply, Matrix.zero_apply]
  have h1 : (binaryLift H₁ * ((1 : Matrix (Fin n₁) (Fin n₁) (ZMod 2)) ⊗ₖ circulantLift b)ᵀ)
      (i, g) (j, h) = ∑ k : ZMod ℓ, (H₁ i j).coeff (g - k) * b.coeff (h - k) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp [Matrix.kroneckerMap_apply]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Matrix.kroneckerMap_apply, Ne.symm hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have h2 : (((1 : Matrix (Fin r₁) (Fin r₁) (ZMod 2)) ⊗ₖ (circulantLift b)ᵀ) *
      (binaryLift H₁)ᵀᵀ) (i, g) (j, h) = ∑ k : ZMod ℓ, (H₁ i j).coeff (g - k) * b.coeff (h - k) :=
    by
    rw [Matrix.transpose_transpose, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.transpose_apply,
        circulantLift_apply, binaryLift_apply]
      refine (Equiv.sum_comp (Equiv.subLeft (g + h))
        (fun k ↦ b.coeff (k - g) * (H₁ i j).coeff (k - h))).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have e1 : g + h - k - g = h - k := by abel
      have e2 : g + h - k - h = g - k := by abel
      rw [Equiv.subLeft_apply, e1, e2, mul_comm]
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun k _ ↦ by
        simp [Matrix.kroneckerMap_apply, Ne.symm hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [h1, h2, CharTwo.add_self_eq_zero]

/-- QC-GHP CSS code over `ZMod ℓ` associated with `(H₁, b)`. -/
noncomputable def qcGhpCSSCode {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) :
    CSSCode (Fin r₁ × ZMod ℓ) (Fin n₁ × ZMod ℓ) ((Fin n₁ × ZMod ℓ) ⊕ (Fin r₁ × ZMod ℓ)) where
  hx := qcGhpHX H₁ b
  hz := qcGhpHZ H₁ b
  comm := qcGhp_comm H₁ b

/-- Support weight `#p.coeff.support` of a binary group-algebra element `p`. -/
def groupRingWeight {G : Type*} (p : AddMonoidAlgebra (ZMod 2) G) : ℕ := p.coeff.support.card

theorem groupRingWeight_def {G : Type*} (p : AddMonoidAlgebra (ZMod 2) G) :
    groupRingWeight p = p.coeff.support.card := by rfl

private lemma card_filter_sub_ne_zero {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (g : ZMod ℓ) :
    (Finset.univ.filter fun h : ZMod ℓ ↦ p.coeff (h - g) ≠ 0).card = groupRingWeight p := by
  rw [groupRingWeight_def]
  refine Finset.card_bij (fun h _ ↦ h - g)
    (fun h hh ↦ Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hh).2)
    (fun h₁ _ h₂ _ heq ↦ sub_left_inj.mp heq) ?_
  intro x hx
  exact ⟨x + g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa using Finsupp.mem_support_iff.mp hx⟩, add_sub_cancel_right x g⟩

private lemma card_filter_sub_left_ne_zero {ℓ : ℕ} [NeZero ℓ]
    (p : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (g : ZMod ℓ) :
    (Finset.univ.filter fun h : ZMod ℓ ↦ p.coeff (g - h) ≠ 0).card = groupRingWeight p := by
  rw [groupRingWeight_def]
  refine Finset.card_bij (fun h _ ↦ g - h)
    (fun h hh ↦ Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hh).2)
    (fun h₁ _ h₂ _ heq ↦ sub_right_inj.mp heq) ?_
  intro x hx
  exact ⟨g - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa [sub_sub_cancel] using Finsupp.mem_support_iff.mp hx⟩, sub_sub_cancel g x⟩

/-- Left-block variable degree in `qcGhpHX H₁ b`: column `(j, h)` has weight
`∑ i, groupRingWeight (H₁ i j)`. -/
theorem qcGhp_colWeight_left {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (j : Fin n₁) (h : ZMod ℓ) :
    colWeight (qcGhpHX H₁ b) (.inl (j, h)) = ∑ i : Fin r₁, groupRingWeight (H₁ i j) := by
  rw [colWeight_def, qcGhpHX_def]
  simp only [Matrix.fromCols_apply_inl, binaryLift_apply, Finset.card_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_filter]
  exact card_filter_sub_ne_zero (H₁ i j) h

/-- Right-block variable degree in `qcGhpHX H₁ b`: column `(i, h)` has weight `groupRingWeight b`.
-/
theorem qcGhp_colWeight_right {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (i : Fin r₁) (h : ZMod ℓ) :
    colWeight (qcGhpHX H₁ b) (.inr (i, h)) = groupRingWeight b := by
  rw [colWeight_def, qcGhpHX_def, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp only [Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul,
      Matrix.transpose_apply, circulantLift_apply, ← Finset.card_filter]
    exact card_filter_sub_left_ne_zero b h
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun g _ ↦ by
      simp [Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, hi']
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Check degree in `qcGhpHX H₁ b`: row `(i, g)` has weight
`(∑ j, groupRingWeight (H₁ i j)) + groupRingWeight b`. -/
theorem qcGhp_rowWeight {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    (H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ)))
    (b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)) (i : Fin r₁) (g : ZMod ℓ) :
    rowWeight (qcGhpHX H₁ b) (i, g) =
      (∑ j : Fin n₁, groupRingWeight (H₁ i j)) + groupRingWeight b := by
  rw [rowWeight_def, qcGhpHX_def, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.fromCols_apply_inl, binaryLift_apply, ← Finset.card_filter]
    exact card_filter_sub_left_ne_zero (H₁ i j) g
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        one_mul, Matrix.transpose_apply, circulantLift_apply, ← Finset.card_filter]
      exact card_filter_sub_ne_zero b g
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun h _ ↦ by
        simp [Matrix.fromCols_apply_inr, Matrix.kroneckerMap_apply, Ne.symm hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Regularity preservation under cyclic lift: if `H₁` has constant group-ring column weight `γ`
and row weight `w₁'`, and `b` has support weight `γ`, then `qcGhpHX H₁ b` is `(γ, w₁' + γ)`-regular
(and its Tanner graph is `(γ, w₁' + γ)`-biregular). -/
theorem isRegularParityCheck_qcGhpHX {r₁ n₁ ℓ : ℕ} [NeZero ℓ]
    {H₁ : Matrix (Fin r₁) (Fin n₁) (AddMonoidAlgebra (ZMod 2) (ZMod ℓ))}
    {b : AddMonoidAlgebra (ZMod 2) (ZMod ℓ)} {γ w₁' : ℕ}
    (hcol : ∀ j : Fin n₁, ∑ i : Fin r₁, groupRingWeight (H₁ i j) = γ)
    (hrow : ∀ i : Fin r₁, ∑ j : Fin n₁, groupRingWeight (H₁ i j) = w₁')
    (hb : groupRingWeight b = γ) :
    IsRegularParityCheck (qcGhpHX H₁ b) γ (w₁' + γ) := by
  rw [isRegularParityCheck_iff]
  refine ⟨?_, fun ⟨i, g⟩ ↦ by rw [qcGhp_rowWeight, hrow i, hb]⟩
  rintro (⟨j, h⟩ | ⟨i, h⟩)
  · rw [qcGhp_colWeight_left, hcol j]
  · rw [qcGhp_colWeight_right, hb]

/-- Indicator polynomial `∑ s ∈ S, [s]` in `AddMonoidAlgebra (ZMod 2) (ZMod ℓ)` of `S : Finset`. -/
noncomputable def gbPoly {ℓ : ℕ} (S : Finset (ZMod ℓ)) : AddMonoidAlgebra (ZMod 2) (ZMod ℓ) :=
  ∑ s ∈ S, AddMonoidAlgebra.single s 1

theorem gbPoly_def {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    gbPoly S = ∑ s ∈ S, AddMonoidAlgebra.single s (1 : ZMod 2) := by rfl

@[simp, grind =] theorem gbPoly_coeff {ℓ : ℕ} (S : Finset (ZMod ℓ)) (x : ZMod ℓ) :
    (gbPoly S).coeff x = if x ∈ S then 1 else 0 := by
  rw [gbPoly_def, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp
    · intro s _ hsx
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hsx)]
    · intro hnot; exact False.elim (hnot hx)
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hxs : x ≠ s := fun h ↦ hx (h ▸ hs)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hxs]

@[simp] theorem groupRingWeight_gbPoly {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    groupRingWeight (gbPoly S) = S.card := by
  rw [groupRingWeight_def]
  have hsupp : (gbPoly S).coeff.support = S := by
    ext x
    rw [Finsupp.mem_support_iff, gbPoly_coeff]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hsupp]

/-- Generalized bicycle (GB) `X`-parity-check matrix `H_X = [circulant A | circulant B]` over
`ZMod ℓ` associated with support sets `S_a, S_b : Finset (ZMod ℓ)`. -/
noncomputable def gbHX {ℓ : ℕ} (Sa Sb : Finset (ZMod ℓ)) :
    Matrix (ZMod ℓ) (ZMod ℓ ⊕ ZMod ℓ) (ZMod 2) :=
  Matrix.fromCols (circulantLift (gbPoly Sa)) (circulantLift (gbPoly Sb))

theorem gbHX_def {ℓ : ℕ} (Sa Sb : Finset (ZMod ℓ)) :
    gbHX Sa Sb = Matrix.fromCols (circulantLift (gbPoly Sa)) (circulantLift (gbPoly Sb)) := by rfl

/-- Generalized bicycle (GB) `Z`-parity-check matrix `H_Z = [Bᵀ | Aᵀ]`. -/
noncomputable def gbHZ {ℓ : ℕ} (Sa Sb : Finset (ZMod ℓ)) :
    Matrix (ZMod ℓ) (ZMod ℓ ⊕ ZMod ℓ) (ZMod 2) :=
  Matrix.fromCols (circulantLift (gbPoly Sb))ᵀ (circulantLift (gbPoly Sa))ᵀ

theorem gbHZ_def {ℓ : ℕ} (Sa Sb : Finset (ZMod ℓ)) :
    gbHZ Sa Sb = Matrix.fromCols (circulantLift (gbPoly Sb))ᵀ (circulantLift (gbPoly Sa))ᵀ := by rfl

/-- `gbHX Sa Sb` is equivalent via `Fin 1 × ZMod ℓ ≃ ZMod ℓ` to `qcGhpHX` at `r₁ = n₁ = 1`
with `H₁ = (gbPoly Sa)` and reversed second polynomial `groupRingInvolution (gbPoly Sb)`. -/
theorem gbHX_eq_submatrix_qcGhpHX {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    gbHX Sa Sb = (qcGhpHX (Matrix.of fun _ _ : Fin 1 ↦ gbPoly Sa)
      (groupRingInvolution (gbPoly Sb))).submatrix (fun g ↦ (0, g))
      (Sum.map (fun g ↦ (0, g)) (fun g ↦ (0, g))) := by
  ext g (h | h)
  · simp [gbHX_def, qcGhpHX_def]
  · simp [gbHX_def, qcGhpHX_def, Matrix.kroneckerMap_apply, groupRingInvolution_coeff, neg_sub]

/-- CSS orthogonality `gbHX Sa Sb * (gbHZ Sa Sb)ᵀ = 0` for generalized bicycle codes. -/
theorem gb_comm {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    gbHX Sa Sb * (gbHZ Sa Sb)ᵀ = 0 := by
  rw [gbHX_def, gbHZ_def, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hcomm : circulantLift (gbPoly Sa) * circulantLift (gbPoly Sb) =
      circulantLift (gbPoly Sb) * circulantLift (gbPoly Sa) := by
    rw [circulantLift_def, circulantLift_def,
      Matrix.circulant_mul_comm (fun x ↦ (gbPoly Sa).coeff x) (fun x ↦ (gbPoly Sb).coeff x)]
  rw [hcomm]
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _

/-- Generalized bicycle CSS code over `ZMod ℓ` associated with `S_a, S_b : Finset (ZMod ℓ)`. -/
noncomputable def gbCSSCode {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    CSSCode (ZMod ℓ) (ZMod ℓ) (ZMod ℓ ⊕ ZMod ℓ) where
  hx := gbHX Sa Sb
  hz := gbHZ Sa Sb
  comm := gb_comm Sa Sb

/-- Variable and check degrees in `tannerGraph (gbHX Sa Sb)`: check degree is `#Sa + #Sb`,
left variable degree is `#Sa`, and right variable degree is `#Sb`. -/
theorem gbHX_degree_inr {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) (c : ZMod ℓ) :
    (tannerGraph (gbHX Sa Sb)).degree (.inr c) = Sa.card + Sb.card := by
  rw [← rowWeight_eq_degree_tannerGraph, rowWeight_def, gbHX_def, Finset.card_filter,
    Fintype.sum_sum_type]
  congr 1
  · simp only [Matrix.fromCols_apply_inl, circulantLift_apply, ← Finset.card_filter]
    simpa using card_filter_sub_left_ne_zero (gbPoly Sa) c
  · simp only [Matrix.fromCols_apply_inr, circulantLift_apply, ← Finset.card_filter]
    simpa using card_filter_sub_left_ne_zero (gbPoly Sb) c

theorem gbHX_degree_inl_inl {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) (v : ZMod ℓ) :
    (tannerGraph (gbHX Sa Sb)).degree (.inl (.inl v)) = Sa.card := by
  rw [← colWeight_eq_degree_tannerGraph, colWeight_def, gbHX_def]
  simp only [Matrix.fromCols_apply_inl, circulantLift_apply]
  simpa using card_filter_sub_ne_zero (gbPoly Sa) v

theorem gbHX_degree_inl_inr {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) (v : ZMod ℓ) :
    (tannerGraph (gbHX Sa Sb)).degree (.inl (.inr v)) = Sb.card := by
  rw [← colWeight_eq_degree_tannerGraph, colWeight_def, gbHX_def]
  simp only [Matrix.fromCols_apply_inr, circulantLift_apply]
  simpa using card_filter_sub_ne_zero (gbPoly Sb) v

/-- When `#Sa = γ` and `#Sb = γ`, `gbHX Sa Sb` is `(γ, 2 * γ)`-regular. -/
theorem isRegularParityCheck_gbHX {ℓ : ℕ} [NeZero ℓ] {Sa Sb : Finset (ZMod ℓ)} {γ : ℕ}
    (ha : Sa.card = γ) (hb : Sb.card = γ) :
    IsRegularParityCheck (gbHX Sa Sb) γ (2 * γ) := by
  rw [isRegularParityCheck_iff_isBiregular_tannerGraph, isBiregular_iff]
  refine ⟨isBipartiteWith_tannerGraph _, ?_, fun c ↦ by rw [gbHX_degree_inr, ha, hb, two_mul]⟩
  rintro (v | v)
  · rw [gbHX_degree_inl_inl, ha]
  · rw [gbHX_degree_inl_inr, hb]

end QuasiCyclicGHP

/-! ### 4. Concrete Code Examples: `[[48, 6, 8]]` GB Code and `[[882, 24, d]]` QC-GHP Code -/

section RunningExamples

/-- Support `S_a = {0, 2, 8, 15} ⊂ ZMod 24` of the `[[48, 6, 8]]` GB code. -/
def gb48Sa : Finset (ZMod 24) := {0, 2, 8, 15}

theorem gb48Sa_def : gb48Sa = ({0, 2, 8, 15} : Finset (ZMod 24)) := by rfl

/-- Support `S_b = {0, 2, 12, 17} ⊂ ZMod 24` of the `[[48, 6, 8]]` GB code. -/
def gb48Sb : Finset (ZMod 24) := {0, 2, 12, 17}

theorem gb48Sb_def : gb48Sb = ({0, 2, 12, 17} : Finset (ZMod 24)) := by rfl

@[simp] theorem card_gb48Sa : gb48Sa.card = 4 := by rw [gb48Sa_def]; decide
@[simp] theorem card_gb48Sb : gb48Sb.card = 4 := by rw [gb48Sb_def]; decide

/-- The `[[48, 6, 8]]` generalized bicycle CSS code over `ZMod 24`. -/
noncomputable def gb48CSSCode : CSSCode (ZMod 24) (ZMod 24) (ZMod 24 ⊕ ZMod 24) :=
  gbCSSCode gb48Sa gb48Sb

theorem gb48CSSCode_numQubits : gb48CSSCode.numQubits = 48 := by
  rw [CSSCode.numQubits_def]; decide

theorem isRegularParityCheck_gb48HX : IsRegularParityCheck (gbHX gb48Sa gb48Sb) 4 8 :=
  isRegularParityCheck_gbHX card_gb48Sa card_gb48Sb

private lemma circulantLift_bezout_gb48 :
    circulantLift (gbPoly ({1, 2, 5, 6, 7, 10, 12} : Finset (ZMod 24))) *
        circulantLift (gbPoly gb48Sa) +
      circulantLift (gbPoly ({0, 1, 3, 4, 8, 10} : Finset (ZMod 24))) *
        circulantLift (gbPoly gb48Sb) =
      circulantLift (gbPoly ({0, 3} : Finset (ZMod 24))) := by
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [circulantLift_apply, gbPoly_coeff, gb48Sa_def, gb48Sb_def]
  revert i j; decide

/-- Exact rank `rank(gbHX gb48Sa gb48Sb) = 21` over `ZMod 2` via Bézout factor `1 + x^3`. -/
theorem rank_gb48HX : (gbHX gb48Sa gb48Sb).rank = 21 := by
  let v : Fin 3 → (ZMod 24 → ZMod 2) := fun r i ↦ if i.val % 3 = r.val then 1 else 0
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hr := congrFun hc (r.val : ZMod 24)
    have hval : ((r.val : ZMod 24).val) % 3 = r.val := by fin_cases r <;> decide
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, hval] at hr
    rw [Finset.sum_eq_single r] at hr
    · simpa using hr
    · intro r' _ hr'
      have hne : r.val ≠ r'.val := Fin.val_ne_of_ne hr'.symm
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
  have hv_mem : ∀ r : Fin 3, v r ∈ (gbHX gb48Sa gb48Sb)ᵀ.checkedBy := by
    intro r
    rw [Matrix.mem_checkedBy_iff]
    ext (j | j)
    · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, gbHX_def,
        Matrix.fromCols_apply_inl, circulantLift_apply, gbPoly_coeff, gb48Sa_def, v]
      revert r j; decide
    · simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, gbHX_def,
        Matrix.fromCols_apply_inr, circulantLift_apply, gbPoly_coeff, gb48Sb_def, v]
      revert r j; decide
  have hspan : (gbHX gb48Sa gb48Sb)ᵀ.checkedBy = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · intro x hx
      rw [Matrix.mem_checkedBy_iff] at hx
      have hA : (circulantLift (gbPoly gb48Sa))ᵀ *ᵥ x = 0 := by
        ext j
        have hj := congrFun hx (.inl j)
        simpa [gbHX_def, Matrix.mulVec, dotProduct] using hj
      have hB : (circulantLift (gbPoly gb48Sb))ᵀ *ᵥ x = 0 := by
        ext j
        have hj := congrFun hx (.inr j)
        simpa [gbHX_def, Matrix.mulVec, dotProduct] using hj
      have hbez : (circulantLift (gbPoly ({0, 3} : Finset (ZMod 24))))ᵀ *ᵥ x = 0 := by
        have hcommA : (circulantLift (gbPoly gb48Sa))ᵀ *
            (circulantLift (gbPoly ({1, 2, 5, 6, 7, 10, 12} : Finset (ZMod 24))))ᵀ =
            (circulantLift (gbPoly ({1, 2, 5, 6, 7, 10, 12} : Finset (ZMod 24))))ᵀ *
            (circulantLift (gbPoly gb48Sa))ᵀ := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, circulantLift_def, circulantLift_def,
            Matrix.circulant_mul_comm]
        have hcommB : (circulantLift (gbPoly gb48Sb))ᵀ *
            (circulantLift (gbPoly ({0, 1, 3, 4, 8, 10} : Finset (ZMod 24))))ᵀ =
            (circulantLift (gbPoly ({0, 1, 3, 4, 8, 10} : Finset (ZMod 24))))ᵀ *
            (circulantLift (gbPoly gb48Sb))ᵀ := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, circulantLift_def, circulantLift_def,
            Matrix.circulant_mul_comm]
        rw [← circulantLift_bezout_gb48, Matrix.transpose_add, Matrix.transpose_mul,
          Matrix.transpose_mul, hcommA, hcommB, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hA,
          Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, add_zero]
      have hstep : ∀ j : ZMod 24, x (j + 3) = x j := by
        intro j
        have hj := congrFun hbez j
        have hsum : ((circulantLift (gbPoly ({0, 3} : Finset (ZMod 24))))ᵀ *ᵥ x) j =
            x j + x (j + 3) := by
          rw [Matrix.mulVec, dotProduct]
          have hsub_all : ∀ a i : ZMod 24,
              (circulantLift (gbPoly ({0, 3} : Finset (ZMod 24))))ᵀ a i =
                if i = a ∨ i = a + 3 then 1 else 0 := by
            intro a i
            simp only [Matrix.transpose_apply, circulantLift_apply, gbPoly_coeff]
            revert a i; decide
          simp_rw [hsub_all j, ite_mul, one_mul, zero_mul]
          have hne : ∀ a : ZMod 24, a ≠ a + 3 := by decide
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfilter : (Finset.univ.filter fun i : ZMod 24 ↦ i = j ∨ i = j + 3) = {j, j + 3} := by
            ext i; simp
          rw [hfilter, Finset.sum_pair (hne j)]
        rw [hsum, Pi.zero_apply] at hj
        have hneg : x (j + 3) = -x j := eq_neg_of_add_eq_zero_right hj
        simpa [CharTwo.neg_eq] using hneg
      have hmod : ∀ n : ℕ, x (n : ZMod 24) = x ((n % 3 : ℕ) : ZMod 24) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases hn : n < 3
          · rw [Nat.mod_eq_of_lt hn]
          · have hge : 3 ≤ n := Nat.le_of_not_lt hn
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
            have hmlt : m < 3 + m := by omega
            have hcast : ((3 + m : ℕ) : ZMod 24) = (m : ZMod 24) + 3 := by push_cast; ring
            rw [hcast, hstep, ih m hmlt, Nat.add_mod_left]
      have hx_eq : x = ∑ r : Fin 3, x (r.val : ZMod 24) • v r := by
        ext i
        have hi : (i.val : ZMod 24) = i := ZMod.natCast_zmod_val i
        rw [Finset.sum_apply, ← hi, hmod i.val]
        have hr_lt : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
        rw [Finset.sum_eq_single ⟨i.val % 3, hr_lt⟩]
        · simp [v, hi]
        · intro r _ hr
          have hne : i.val % 3 ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
          simp [v, hi, hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hx_eq]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩; exact hv_mem r
  have hfinrank : Module.finrank (ZMod 2) (gbHX gb48Sa gb48Sb)ᵀ.checkedBy = 3 := by
    rw [hspan, finrank_span_eq_card hv_li, Fintype.card_fin]
  have hchk := Matrix.finrank_checkedBy (gbHX gb48Sa gb48Sb)ᵀ
  rw [hfinrank, ZMod.card, Matrix.rank_transpose] at hchk
  have hrle : (gbHX gb48Sa gb48Sb).rank ≤ 24 := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_generatedBy]
    simpa [Module.finrank_fintype_fun_eq_card, ZMod.card] using
      (Submodule.finrank_le (gbHX gb48Sa gb48Sb)ᵀ.generatedBy)
  omega

/-- Dual rank `rank(gbHZ gb48Sa gb48Sb) = 21` by column-swap transpose symmetry. -/
theorem rank_gb48HZ : (gbHZ gb48Sa gb48Sb).rank = 21 := by
  let eRow : ZMod 24 ≃ ZMod 24 := Equiv.neg (ZMod 24)
  let eCol : ZMod 24 ⊕ ZMod 24 ≃ ZMod 24 ⊕ ZMod 24 :=
    (Equiv.sumComm (ZMod 24) (ZMod 24)).trans
      (Equiv.sumCongr (Equiv.neg (ZMod 24)) (Equiv.neg (ZMod 24)))
  have hswap : gbHZ gb48Sa gb48Sb = (gbHX gb48Sa gb48Sb).submatrix eRow eCol := by
    ext i (j | j)
    · simp [eRow, eCol, gbHZ_def, gbHX_def, circulantLift_apply]
      congr 2; abel
    · simp [eRow, eCol, gbHZ_def, gbHX_def, circulantLift_apply]
      congr 2; abel
  rw [hswap, Matrix.rank_submatrix (gbHX gb48Sa gb48Sb) eRow eCol, rank_gb48HX]

/-- The `[[48, 6, 8]]` GB code encodes `logicalDim = 6` logical qubits. -/
theorem gb48CSSCode_logicalDim : gb48CSSCode.logicalDim = 6 := by
  rw [CSSCode.logicalDim_def]
  change Fintype.card (ZMod 24 ⊕ ZMod 24) - (gbHX gb48Sa gb48Sb).rank -
    (gbHZ gb48Sa gb48Sb).rank = 6
  rw [rank_gb48HX, rank_gb48HZ]
  have hcard : Fintype.card (ZMod 24 ⊕ ZMod 24) = 48 := by decide
  rw [hcard]

/-- Cyclic shift matrix `S_7` on `Fin 7` with `(S_7)_{i, k} = 1` iff `(i - k) mod 7 = 1`. -/
def cyclicShift7 (R : Type*) [Zero R] [One R] : Matrix (Fin 7) (Fin 7) R :=
  Matrix.of fun i k ↦ if (i.val + 7 - k.val) % 7 = 1 then 1 else 0

theorem cyclicShift7_def (R : Type*) [Zero R] [One R] :
    cyclicShift7 R = Matrix.of fun i k : Fin 7 ↦
      if (i.val + 7 - k.val) % 7 = 1 then (1 : R) else 0 := by rfl

@[simp, grind =] theorem cyclicShift7_apply (R : Type*) [Zero R] [One R] (i k : Fin 7) :
    cyclicShift7 R i k = if (i.val + 7 - k.val) % 7 = 1 then 1 else 0 := by rfl

/-- The `7 × 7` protograph matrix `H₁ = x^{27} I_7 + S_7 + x^{54} S_7^2` over
`AddMonoidAlgebra (ZMod 2) (ZMod 63)` for the `[[882, 24, d]]` QC-GHP code. -/
noncomputable def ghp882H1 : Matrix (Fin 7) (Fin 7) (AddMonoidAlgebra (ZMod 2) (ZMod 63)) :=
  Matrix.of fun i k ↦
    if i = k then AddMonoidAlgebra.single 27 1
    else if (i.val + 7 - k.val) % 7 = 1 then AddMonoidAlgebra.single 0 1
    else if (i.val + 7 - k.val) % 7 = 2 then AddMonoidAlgebra.single 54 1
    else 0

theorem ghp882H1_def : ghp882H1 = Matrix.of fun i k : Fin 7 ↦
    if i = k then AddMonoidAlgebra.single (27 : ZMod 63) (1 : ZMod 2)
    else if (i.val + 7 - k.val) % 7 = 1 then AddMonoidAlgebra.single 0 1
    else if (i.val + 7 - k.val) % 7 = 2 then AddMonoidAlgebra.single 54 1
    else 0 := by rfl

/-- Polynomial decomposition `ghp882H1 = x^{27} • 1 + S_7 + x^{54} • S_7^2`. -/
theorem ghp882H1_eq_poly_cyclicShift7 :
    ghp882H1 = AddMonoidAlgebra.single (27 : ZMod 63) (1 : ZMod 2) • 1 +
      cyclicShift7 (AddMonoidAlgebra (ZMod 2) (ZMod 63)) +
      AddMonoidAlgebra.single (54 : ZMod 63) (1 : ZMod 2) •
        (cyclicShift7 (AddMonoidAlgebra (ZMod 2) (ZMod 63))) ^ 2 := by
  have hS2 : ∀ a b : Fin 7, ((cyclicShift7 (AddMonoidAlgebra (ZMod 2) (ZMod 63))) ^ 2) a b =
      if (a.val + 7 - b.val) % 7 = 2 then 1 else 0 := by
    intro a b
    rw [sq, Matrix.mul_apply]
    simp only [cyclicShift7_apply]
    have hidx : (a.val + 7 - b.val) % 7 = 2 ↔
        ∃ m : Fin 7, (a.val + 7 - m.val) % 7 = 1 ∧ (m.val + 7 - b.val) % 7 = 1 := by
      revert a b; decide
    by_cases h2 : (a.val + 7 - b.val) % 7 = 2
    · simp only [h2, ↓reduceIte]
      obtain ⟨m, hm1, hm2⟩ := hidx.mp h2
      rw [Finset.sum_eq_single m]
      · simp [hm1, hm2]
      · intro m' _ hm'
        have hnot : ¬ ((a.val + 7 - m'.val) % 7 = 1 ∧ (m'.val + 7 - b.val) % 7 = 1) := by
          revert a b m m' hm1 hm2 hm'; decide
        by_cases ha : (a.val + 7 - m'.val) % 7 = 1
        · have hb : (m'.val + 7 - b.val) % 7 ≠ 1 := fun hb ↦ hnot ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ m))
    · simp only [h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases ha : (a.val + 7 - m.val) % 7 = 1
      · have hb : (m.val + 7 - b.val) % 7 ≠ 1 := fun hb ↦ h2 (hidx.mpr ⟨m, ha, hb⟩)
        simp [ha, hb]
      · simp [ha]
  have hik_all : ∀ a b : Fin 7,
      (a = b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 = 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 = 2) ∨
      (a ≠ b ∧ (a.val + 7 - b.val) % 7 ≠ 1 ∧ (a.val + 7 - b.val) % 7 ≠ 2) := by
    decide
  ext i k g
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hS2 i k]
  rw [ghp882H1_def, Matrix.of_apply, cyclicShift7_apply]
  rcases hik_all i k with ⟨rfl, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp [AddMonoidAlgebra.one_def]
  · simp [h0, h1, AddMonoidAlgebra.one_def]
  · simp [h0, h2, AddMonoidAlgebra.one_def]
  · simp [h0, h1, h2]

/-- Second-block polynomial `b(x) = 1 + x + x^6` in `AddMonoidAlgebra (ZMod 2) (ZMod 63)` for the
`[[882, 24, d]]` QC-GHP code. -/
noncomputable def ghp882B : AddMonoidAlgebra (ZMod 2) (ZMod 63) :=
  gbPoly ({0, 1, 6} : Finset (ZMod 63))

theorem ghp882B_def : ghp882B = gbPoly ({0, 1, 6} : Finset (ZMod 63)) := by
  rfl

@[simp] theorem groupRingWeight_ghp882B : groupRingWeight ghp882B = 3 := by
  rw [ghp882B_def, groupRingWeight_gbPoly]
  decide

/-- The `[[882, 24, d]]` QC-GHP CSS code over `ZMod 63`. -/
noncomputable def ghp882CSSCode :
    CSSCode (Fin 7 × ZMod 63) (Fin 7 × ZMod 63) ((Fin 7 × ZMod 63) ⊕ (Fin 7 × ZMod 63)) :=
  qcGhpCSSCode ghp882H1 ghp882B

theorem ghp882CSSCode_numQubits : ghp882CSSCode.numQubits = 882 := by
  rw [CSSCode.numQubits_def]
  simp [ZMod.card]

private lemma groupRingWeight_ghp882H1 (i k : Fin 7) :
    groupRingWeight (ghp882H1 i k) =
      if i = k ∨ (i.val + 7 - k.val) % 7 = 1 ∨ (i.val + 7 - k.val) % 7 = 2 then 1 else 0 := by
  rw [ghp882H1_def, Matrix.of_apply, groupRingWeight_def]
  have hsingle : ∀ a : ZMod 63,
      (AddMonoidAlgebra.single a (1 : ZMod 2)).coeff.support.card = 1 := fun a ↦ by
    have hsupp : (AddMonoidAlgebra.single a (1 : ZMod 2)).coeff.support = {a} := by
      ext x
      rw [Finsupp.mem_support_iff, Finset.mem_singleton, AddMonoidAlgebra.coeff_single]
      by_cases hx : x = a
      · subst hx; simp
      · rw [Finsupp.single_eq_of_ne hx]
        simp [hx]
    rw [hsupp, Finset.card_singleton]
  by_cases h0 : i = k
  · simp only [h0, true_or, ↓reduceIte]; exact hsingle 27
  · by_cases h1 : (i.val + 7 - k.val) % 7 = 1
    · simp only [h0, h1, true_or, or_true, ↓reduceIte]; exact hsingle 0
    · by_cases h2 : (i.val + 7 - k.val) % 7 = 2
      · simp only [h0, h2, or_true, ↓reduceIte]; exact hsingle 54
      · simp [h0, h1, h2]

/-- `qcGhpHX ghp882H1 ghp882B` is `(3, 6)`-regular. -/
theorem isRegularParityCheck_ghp882HX :
    IsRegularParityCheck (qcGhpHX ghp882H1 ghp882B) 3 6 := by
  have hcol : ∀ k : Fin 7, ∑ i : Fin 7, groupRingWeight (ghp882H1 i k) = 3 := by
    intro k; simp_rw [groupRingWeight_ghp882H1]; revert k; decide
  have hrow : ∀ i : Fin 7, ∑ k : Fin 7, groupRingWeight (ghp882H1 i k) = 3 := by
    intro i; simp_rw [groupRingWeight_ghp882H1]; revert i; decide
  exact isRegularParityCheck_qcGhpHX hcol hrow groupRingWeight_ghp882B

/-- The Tanner graph of the `[[882, 24, d]]` QC-GHP code is `(3, 6)`-biregular. -/
theorem isBiregular_tannerGraph_ghp882HX :
    IsBiregular (tannerGraph (qcGhpHX ghp882H1 ghp882B)) 3 6 :=
  (isRegularParityCheck_iff_isBiregular_tannerGraph _ 3 6).mp isRegularParityCheck_ghp882HX

end RunningExamples

end Papers.arxiv_2607_13666
