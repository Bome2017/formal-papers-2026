module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24323, https://arxiv.org/abs/2609.24323. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24323.Defs
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Matrix, Derivation-Range, and Semidirect-Split Helpers for 3D Leibniz Algebras

This module provides reusable matrix, derivation-range, basis-extraction, and Lie-algebra
splitting infrastructure built on top of `Papers.arxiv_2609_24323.Defs` and
`TauCeti.Algebra.Lie.SemiDirect.Basic`.

## Main declarations

- `Leibniz3D.mat3_eq_iff`, `Leibniz3D.mat3EntryHom`,
  `Leibniz3D.derivationLieAlgebra_mem_range_iff_of_param`, `Leibniz3D.bracket_eq_of_toMatrixHom`,
  `Leibniz3D.derivationOfMatrix`: entrywise matrix equality, linear coordinate extraction,
  parameterized derivation-range characterization, and matrix-to-derivation bracket transfer.
- `Leibniz3D.mem_range_toMatrixHom_nilpTable_iff`,
  `Leibniz3D.mem_range_toMatrixHom_oneDimKernelTable_iff`,
  `Leibniz3D.mem_range_toMatrixHom_twoDimKernelTable_iff`: exact scalar-equation characterizations
  of derivation matrices for the three generic 3D left Leibniz table families.
- `Leibniz3D.lieSubalgebraBasisOfSpan`, `Leibniz3D.coordBasis3`, `Leibniz3D.basisOfTriple`,
  `Leibniz3D.basisReorder3`: basis extraction onto spanned Lie subalgebras and invertible
  3-vector basis construction and reordering.
- `Leibniz3D.isLieAbelian_and_prod_of_basis2`, `Leibniz3D.semiDirect_of_basis2`,
  `Leibniz3D.aff2PlusCenter_of_basis3`, `Leibniz3D.lieEquivOfAff2PlusCenter`,
  `Leibniz3D.semiDirectEquivOfBasisCompl`, `Leibniz3D.semiDirect_of_basis_compl`:
  canonical direct-product and semidirect-sum splitting constructions for 2D abelian, 2D affine,
  3D `(F x ⋊ F y) ⊕ F c`, and general complementary basis-partition Lie algebras.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`: supporting algebraic
  infrastructure for Sections 3–6 (`\label{thm:L3}`–`\label{thm:L16}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Matrix, parameterized range, and span-carrier helpers -/

section MatrixAndRangeHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Entrywise equality criterion for two `mat3` matrices. -/
theorem mat3_eq_iff {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 ↔
    a00 = b00 ∧ a01 = b01 ∧ a02 = b02 ∧
    a10 = b10 ∧ a11 = b11 ∧ a12 = b12 ∧
    a20 = b20 ∧ a21 = b21 ∧ a22 = b22 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 0 0) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 0 1) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 0 2) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 1 0) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 1 1) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 1 2) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 2 0) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 2 1) h
    · simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M 2 2) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Linear coordinate projection sending a `3 × 3` matrix to its `(i, j)` entry. -/
def mat3EntryHom {R : Type*} [Semiring R] (i j : Fin 3) :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] R where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem mat3EntryHom_apply {R : Type*} [Semiring R] (i j : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) R) :
    mat3EntryHom i j M = M i j :=
  rfl

/-- Characterization of `(derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range`
from a linear parameterization `param` and right-inverse coordinate projection `coord`. -/
theorem derivationLieAlgebra_mem_range_iff_of_param {F : Type*} [CommRing F]
    {k : ℕ} {T : LeibnizTable3 F}
    (param : (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin k → F))
    (hmem : ∀ c : Fin k → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
      ∃ c : Fin k → F, M = param c := by
  refine ⟨fun hM ↦ ⟨coord M, (hright M hM).symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact hmem c

/-- Infer a Lie-bracket identity `⁅x, y⁆ = z` in `derivationLieAlgebra F (StdLeibniz3 T)` from
the corresponding commutator identity on matrices under `toMatrixHom`. -/
theorem bracket_eq_of_toMatrixHom {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    {x y z : derivationLieAlgebra F (StdLeibniz3 T)}
    (h : ⁅derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) x,
          derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) y⁆ =
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) z) :
    ⁅x, y⁆ = z := by
  rw [← LieHom.map_lie] at h
  exact (toMatrixHom_eq_iff T ⁅x, y⁆ z).mp h

/-- Recover the derivation in `derivationLieAlgebra F (StdLeibniz3 T)` corresponding to a matrix
`M` in `(derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range`. -/
noncomputable def derivationOfMatrix {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range) :
    derivationLieAlgebra F (StdLeibniz3 T) :=
  (derivationLieAlgebra.equivRangeToMatrixHom (StdLeibniz3.stdBasis T)).symm ⟨M, hM⟩

@[simp] theorem toMatrixHom_derivationOfMatrix {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (derivationOfMatrix M hM) = M :=
  congrArg Subtype.val
    ((derivationLieAlgebra.equivRangeToMatrixHom (StdLeibniz3.stdBasis T)).apply_symm_apply
      ⟨M, hM⟩)

@[simp] theorem lieIdealOfSpan_toSubmodule {F ι L : Type*} [CommRing F] [LieRing L]
    [LieAlgebra F L] (b : Module.Basis ι F L) (t : Set L)
    (ht : ∀ (i : ι), ∀ y ∈ t, ⁅b i, y⁆ ∈ Submodule.span F t) :
    (lieIdealOfSpan b t ht).toSubmodule = Submodule.span F t :=
  rfl

@[simp] theorem lieSubalgebraOfSpan_toSubmodule {F L : Type*} [CommRing F] [LieRing L]
    [LieAlgebra F L] (s : Set L)
    (hs : ∀ x ∈ s, ∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span F s) :
    (lieSubalgebraOfSpan s hs).toSubmodule = Submodule.span F s :=
  rfl

end MatrixAndRangeHelpers

/-! ### Derivation-matrix characterizations for the three generic table families -/

section TableCharacterizations

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Exact six-equation characterization of derivation matrices for
`nilpTable (1 : F) c01 c10 c11`. -/
theorem mem_range_toMatrixHom_nilpTable_iff {F : Type*} [CommRing F]
    (c01 c10 c11 : F) (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom
        (StdLeibniz3.stdBasis (nilpTable (1 : F) c01 c10 c11))).range ↔
      M 0 2 = 0 ∧
      M 1 2 = 0 ∧
      M 2 2 = 2 * M 0 0 + (c01 + c10) * M 1 0 ∧
      c01 * M 2 2 = M 0 0 * c01 + M 1 0 * c11 + M 0 1 + M 1 1 * c01 ∧
      c10 * M 2 2 = M 0 1 + M 1 1 * c10 + M 0 0 * c10 + M 1 0 * c11 ∧
      c11 * M 2 2 = M 0 1 * (c01 + c10) + 2 * M 1 1 * c11 := by
  rw [StdLeibniz3.mem_range_toMatrixHom_iff_table]
  constructor
  · intro h
    have h000 := h 0 0 0
    have h001 := h 0 0 1
    have h002 := h 0 0 2
    have h012 := h 0 1 2
    have h102 := h 1 0 2
    have h112 := h 1 1 2
    simp only [nilpTable_table, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_false,
      mul_zero, Finset.sum_const_zero, add_zero, ite_true, mul_one, zero_add]
      at h000 h001 h002 h012 h102 h112
    refine ⟨h000, h001, ?_, ?_, ?_, ?_⟩
    · linear_combination h002
    · linear_combination h012
    · linear_combination h102
    · linear_combination h112
  · rintro ⟨h02, h12, h22, h012, h102, h112⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [nilpTable_table, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, ite_false, mul_zero, add_zero, ite_true, mul_one,
        zero_add, h02, h12]
    all_goals first
      | ring1
      | linear_combination h22
      | linear_combination h012
      | linear_combination h102
      | linear_combination h112

/-- Exact scalar-equation characterization of derivation matrices for
`oneDimKernelTable u c00 (0 : F) 0 c11 r hm hs`. -/
theorem mem_range_toMatrixHom_oneDimKernelTable_iff {F : Type*} [CommRing F]
    (u c00 c11 r : F)
    (hm : u * ((0 : F) + 0) = r * 0) (hs : (2 * u - r) * c11 = 0)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom
        (StdLeibniz3.stdBasis (oneDimKernelTable u c00 (0 : F) 0 c11 r hm hs))).range ↔
      c00 * M 0 2 = 0 ∧ u * M 0 2 = 0 ∧ c11 * M 0 2 = 0 ∧ r * M 0 2 = 0 ∧
      c00 * M 1 2 = 0 ∧ u * M 1 2 = 0 ∧ c11 * M 1 2 = 0 ∧ r * M 1 2 = 0 ∧
      u * M 0 1 = 0 ∧ r * M 0 1 = 0 ∧
      u * M 0 0 = 0 ∧ r * M 0 0 = 0 ∧
      c00 * M 2 2 = 2 * c00 * M 0 0 + r * M 2 0 ∧
      u * M 2 1 = c00 * M 0 1 + c11 * M 1 0 + r * M 2 1 ∧
      u * M 2 1 + c00 * M 0 1 + c11 * M 1 0 = 0 ∧
      c11 * M 2 2 = 2 * c11 * M 1 1 := by
  rw [StdLeibniz3.mem_range_toMatrixHom_iff_table]
  constructor
  · intro h
    have h000 := h 0 0 0
    have h001 := h 0 0 1
    have h002 := h 0 0 2
    have h010 := h 0 1 0
    have h011 := h 0 1 1
    have h012 := h 0 1 2
    have h020 := h 0 2 0
    have h021 := h 0 2 1
    have h022 := h 0 2 2
    have h102 := h 1 0 2
    have h110 := h 1 1 0
    have h111 := h 1 1 1
    have h112 := h 1 1 2
    have h122 := h 1 2 2
    have h201 := h 2 0 1
    simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, mul_zero,
      add_zero, zero_add] at h000 h001 h002 h010 h011 h012 h020 h021
    simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, mul_zero,
      add_zero, zero_add] at h022 h102 h110 h111 h112 h122 h201
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h000
    · have h211 := h 2 1 1
      simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, mul_zero,
        add_zero] at h211
      linear_combination -h211
    · linear_combination h110
    · linear_combination h020
    · linear_combination h001
    · linear_combination h201
    · linear_combination h111
    · linear_combination h021 + h201
    · linear_combination h010
    · linear_combination -h122 - h111
    · linear_combination -h011
    · linear_combination -h022 - h000
    · linear_combination h002
    · linear_combination h012
    · linear_combination -h102
    · linear_combination h112
  · rintro ⟨hc00_02, hu_02, hc11_02, hr_02, hc00_12, hu_12, hc11_12, hr_12,
      hu_01, hr_01, hu_00, hr_00, h002, h012, h102, h112⟩ i j k
    fin_cases i
    · fin_cases j <;> fin_cases k <;>
        simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, mul_zero, add_zero, zero_add]
      · linear_combination hc00_02
      · linear_combination hc00_12
      · linear_combination h002
      · linear_combination hu_01
      · linear_combination -hu_00
      · linear_combination h012
      · linear_combination hr_02
      · linear_combination hr_12 - hu_12
      · linear_combination -hr_00 - hc00_02
    · fin_cases j <;> fin_cases k <;>
        simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, mul_zero, add_zero, zero_add]
      · linear_combination -hu_01
      · linear_combination hu_00
      · linear_combination -h102
      · linear_combination hc11_02
      · linear_combination hc11_12
      · linear_combination h112
      · linear_combination hu_02
      · linear_combination -hr_01 - hc11_12
    · fin_cases j <;> fin_cases k <;>
        simp only [oneDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, mul_zero, add_zero, zero_add]
      · linear_combination hu_12
      · linear_combination -hc00_02
      · linear_combination -hu_02
      · linear_combination -hc11_12
      · linear_combination -hr_02

/-- Exact scalar-equation characterization of derivation matrices for
`twoDimKernelTable (1 : F) 0 m11 m12 m21 m22`. -/
theorem mem_range_toMatrixHom_twoDimKernelTable_iff {F : Type*} [CommRing F]
    (m11 m12 m21 m22 : F) (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom
        (StdLeibniz3.stdBasis (twoDimKernelTable (1 : F) 0 m11 m12 m21 m22))).range ↔
      M 0 1 = 0 ∧
      M 0 2 = 0 ∧
      M 1 1 = 2 * M 0 0 + m11 * M 1 0 + m21 * M 2 0 ∧
      M 2 1 = m12 * M 1 0 + m22 * M 2 0 ∧
      m12 * M 1 2 = m11 * M 0 0 + m21 * M 2 1 ∧
      m11 * M 2 1 + m12 * M 2 2 = m12 * M 0 0 + m12 * M 1 1 + m22 * M 2 1 ∧
      m21 * M 1 1 + m22 * M 1 2 = m21 * M 0 0 + m11 * M 1 2 + m21 * M 2 2 ∧
      m21 * M 2 1 = m22 * M 0 0 + m12 * M 1 2 := by
  rw [StdLeibniz3.mem_range_toMatrixHom_iff_table]
  constructor
  · intro h
    have h101 := h 1 0 1
    have h201 := h 2 0 1
    have h001 := h 0 0 1
    have h002 := h 0 0 2
    have h011 := h 0 1 1
    have h012 := h 0 1 2
    have h021 := h 0 2 1
    have h022 := h 0 2 2
    simp only [twoDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, mul_zero,
      add_zero, zero_add, mul_one] at h101 h201 h001 h002 h011 h012 h021 h022
    have h01 : M 0 1 = 0 := h101.symm
    have h02 : M 0 2 = 0 := h201.symm
    rw [h01] at h011
    rw [h02] at h021
    refine ⟨h01, h02, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h001
    · linear_combination h002
    · linear_combination h011
    · linear_combination h012
    · linear_combination h021
    · linear_combination h022
  · rintro ⟨h01, h02, h1, h2, h3, h4, h5, h6⟩ i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [twoDimKernelTable_table, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, mul_zero, add_zero, zero_add, h01, h02]
    all_goals first
      | ring1
      | linear_combination h1
      | linear_combination h2
      | linear_combination h3
      | linear_combination h4
      | linear_combination h5
      | linear_combination h6

end TableCharacterizations

/-! ### Basis extraction and invertible 3-vector basis construction -/

section BasisHelpers

/-- Extract a `Module.Basis κ F ↥H` for a Lie subalgebra `H` whose underlying submodule is spanned
by an injective sub-family `b ∘ f` of a basis `b`. -/
noncomputable def lieSubalgebraBasisOfSpan {F ι κ D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) (f : κ → ι)
    (hf : Function.Injective f) (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F (Set.range (b ∘ f))) :
    Module.Basis κ F ↥H :=
  let v : κ → ↥H := fun k ↦
    ⟨b (f k), show b (f k) ∈ H.toSubmodule from hH ▸ Submodule.subset_span ⟨k, rfl⟩⟩
  have hv_li : LinearIndependent F v := by
    refine LinearIndependent.of_comp H.toSubmodule.subtype ?_
    exact (b.linearIndependent.comp f hf)
  have hv_sp : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro x _
    have hx : (x : D) ∈ Submodule.span F (Set.range (b ∘ f)) := hH ▸ x.2
    have hmap : (x : D) ∈ Submodule.map H.toSubmodule.subtype (Submodule.span F (Set.range v)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact hx
    rcases hmap with ⟨y, hy, hyx⟩
    have hxy : y = x := Subtype.ext hyx
    rwa [← hxy]
  Module.Basis.mk hv_li hv_sp

@[simp] theorem coe_lieSubalgebraBasisOfSpan {F ι κ D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) (f : κ → ι)
    (hf : Function.Injective f) (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F (Set.range (b ∘ f))) (k : κ) :
    ((lieSubalgebraBasisOfSpan b f hf H hH k : ↥H) : D) = b (f k) := by
  simp [lieSubalgebraBasisOfSpan]

/-- Extract a `Module.Basis κ F ↥I` for a Lie ideal `I` whose underlying submodule is spanned
by an injective sub-family `b ∘ f` of a basis `b`. -/
noncomputable def lieIdealBasisOfSpan {F ι κ D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) (f : κ → ι)
    (hf : Function.Injective f) (I : LieIdeal F D)
    (hI : I.toSubmodule = Submodule.span F (Set.range (b ∘ f))) :
    Module.Basis κ F ↥I :=
  (lieSubalgebraBasisOfSpan b f hf I.toLieSubalgebra hI).map
    { toLinearMap :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

@[simp] theorem coe_lieIdealBasisOfSpan {F ι κ D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) (f : κ → ι)
    (hf : Function.Injective f) (I : LieIdeal F D)
    (hI : I.toSubmodule = Submodule.span F (Set.range (b ∘ f))) (k : κ) :
    ((lieIdealBasisOfSpan b f hf I hI k : ↥I) : D) = b (f k) := by
  change ((lieSubalgebraBasisOfSpan b f hf I.toLieSubalgebra hI k :
    ↥I.toLieSubalgebra) : D) = b (f k)
  exact coe_lieSubalgebraBasisOfSpan b f hf I.toLieSubalgebra hI k

/-- Extract a 3-element basis `Module.Basis (Fin 3) F ↥H` from a `k`-element basis `b` at three
pairwise distinct indices `i0, i1, i2 : Fin k` spanning `H.toSubmodule`. -/
noncomputable def coordBasis3 {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    {k : ℕ} (b : Module.Basis (Fin k) F D) (i0 i1 i2 : Fin k)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F ({b i0, b i1, b i2} : Set D)) :
    Module.Basis (Fin 3) F ↥H :=
  let f : Fin 3 → Fin k := ![i0, i1, i2]
  have hf : Function.Injective f := by
    intro a c hac
    fin_cases a <;> fin_cases c
    · rfl
    · exact absurd hac h01
    · exact absurd hac h02
    · exact absurd hac.symm h01
    · rfl
    · exact absurd hac h12
    · exact absurd hac.symm h02
    · exact absurd hac.symm h12
    · rfl
  have hspan : Submodule.span F (Set.range (b ∘ f)) =
      Submodule.span F ({b i0, b i1, b i2} : Set D) := by
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [f]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  lieSubalgebraBasisOfSpan b f hf H (hH.trans hspan.symm)

@[simp] theorem coe_coordBasis3_zero {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    {k : ℕ} (b : Module.Basis (Fin k) F D) (i0 i1 i2 : Fin k)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F ({b i0, b i1, b i2} : Set D)) :
    ((coordBasis3 b i0 i1 i2 h01 h02 h12 H hH 0 : ↥H) : D) = b i0 := by
  simp [coordBasis3]

@[simp] theorem coe_coordBasis3_one {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    {k : ℕ} (b : Module.Basis (Fin k) F D) (i0 i1 i2 : Fin k)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F ({b i0, b i1, b i2} : Set D)) :
    ((coordBasis3 b i0 i1 i2 h01 h02 h12 H hH 1 : ↥H) : D) = b i1 := by
  simp [coordBasis3]

@[simp] theorem coe_coordBasis3_two {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    {k : ℕ} (b : Module.Basis (Fin k) F D) (i0 i1 i2 : Fin k)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F ({b i0, b i1, b i2} : Set D)) :
    ((coordBasis3 b i0 i1 i2 h01 h02 h12 H hH 2 : ↥H) : D) = b i2 := by
  simp [coordBasis3]

/-- Form a `Module.Basis (Fin 3) F V` from three vectors `x, y, z : V` expressed as an invertible
`3 × 3` linear combination `A` of an existing basis `b : Module.Basis (Fin 3) F V`. -/
noncomputable def basisOfTriple {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (x y z : V)
    (A : Matrix (Fin 3) (Fin 3) F) (hunit : IsUnit A.det)
    (hx : x = A 0 0 • b 0 + A 1 0 • b 1 + A 2 0 • b 2)
    (hy : y = A 0 1 • b 0 + A 1 1 • b 1 + A 2 1 • b 2)
    (hz : z = A 0 2 • b 0 + A 1 2 • b 1 + A 2 2 • b 2) :
    Module.Basis (Fin 3) F V :=
  let e : V ≃ₗ[F] V := Matrix.toLinearEquiv b A hunit
  let v : Fin 3 → V := ![x, y, z]
  have hv : v = fun j ↦ e (b j) := by
    ext j
    fin_cases j
    · simp [v, e, Matrix.toLin_self, Fin.sum_univ_three, hx, add_assoc]
    · simp [v, e, Matrix.toLin_self, Fin.sum_univ_three, hy, add_assoc]
    · simp [v, e, Matrix.toLin_self, Fin.sum_univ_three, hz, add_assoc]
  have hv_li : LinearIndependent F v := by
    rw [hv]
    exact b.linearIndependent.map' e.toLinearMap e.ker
  have hv_sp : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [hv, show (fun j ↦ e (b j)) = e ∘ b from rfl, Set.range_comp,
      show (⇑e '' Set.range b) = (e : V →ₗ[F] V) '' Set.range b from rfl,
      ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective]
  Module.Basis.mk hv_li hv_sp

@[simp] theorem basisOfTriple_zero {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (x y z : V)
    (A : Matrix (Fin 3) (Fin 3) F) (hunit : IsUnit A.det)
    (hx : x = A 0 0 • b 0 + A 1 0 • b 1 + A 2 0 • b 2)
    (hy : y = A 0 1 • b 0 + A 1 1 • b 1 + A 2 1 • b 2)
    (hz : z = A 0 2 • b 0 + A 1 2 • b 1 + A 2 2 • b 2) :
    basisOfTriple b x y z A hunit hx hy hz 0 = x := by
  simp [basisOfTriple]

@[simp] theorem basisOfTriple_one {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (x y z : V)
    (A : Matrix (Fin 3) (Fin 3) F) (hunit : IsUnit A.det)
    (hx : x = A 0 0 • b 0 + A 1 0 • b 1 + A 2 0 • b 2)
    (hy : y = A 0 1 • b 0 + A 1 1 • b 1 + A 2 1 • b 2)
    (hz : z = A 0 2 • b 0 + A 1 2 • b 1 + A 2 2 • b 2) :
    basisOfTriple b x y z A hunit hx hy hz 1 = y := by
  simp [basisOfTriple]

@[simp] theorem basisOfTriple_two {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (x y z : V)
    (A : Matrix (Fin 3) (Fin 3) F) (hunit : IsUnit A.det)
    (hx : x = A 0 0 • b 0 + A 1 0 • b 1 + A 2 0 • b 2)
    (hy : y = A 0 1 • b 0 + A 1 1 • b 1 + A 2 1 • b 2)
    (hz : z = A 0 2 • b 0 + A 1 2 • b 1 + A 2 2 • b 2) :
    basisOfTriple b x y z A hunit hx hy hz 2 = z := by
  simp [basisOfTriple]

/-- Reorder a `Module.Basis (Fin 3) F V` along a permutation `σ : Equiv.Perm (Fin 3)`. -/
noncomputable def basisReorder3 {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (σ : Equiv.Perm (Fin 3)) :
    Module.Basis (Fin 3) F V :=
  b.reindex σ.symm

@[simp] theorem basisReorder3_apply {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 3) F V) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    basisReorder3 b σ i = b (σ i) := by
  simp [basisReorder3]

end BasisHelpers

/-! ### Canonical Lie-algebra decomposition constructions -/

section Decompositions

private theorem set_isCompl_singleton_fin2 :
    IsCompl ({(0 : Fin 2)} : Set (Fin 2)) {1} := by
  have h : ({(1 : Fin 2)} : Set (Fin 2)) = ({(0 : Fin 2)} : Set (Fin 2))ᶜ := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact isCompl_compl

private theorem set_isCompl_pair_fin3 :
    IsCompl ({(0 : Fin 3), 1} : Set (Fin 3)) {2} := by
  have h : ({(2 : Fin 3)} : Set (Fin 3)) = ({(0 : Fin 3), 1} : Set (Fin 3))ᶜ := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact isCompl_compl

private theorem isLieAbelian_of_basis2 {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0) :
    IsLieAbelian D := by
  refine ⟨fun x y ↦ ?_⟩
  have hcomm : ∀ u ∈ Set.range b, ∀ v ∈ Set.range b, ⁅u, v⁆ = 0 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact lie_self (b 0)
    · exact hb
    · rw [← lie_skew, hb, neg_zero]
    · exact lie_self (b 1)
  have hx : x ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  have hy : y ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
  refine Submodule.span_induction (p := fun a _ ↦ ⁅a, y⁆ = 0) ?_ (by simp) ?_ ?_ hx
  · intro u hu
    refine Submodule.span_induction (p := fun c _ ↦ ⁅u, c⁆ = 0) ?_ (by simp) ?_ ?_ hy
    · intro v hv; exact hcomm u hu v hv
    · intro _ _ _ _ hc hd; rw [lie_add, hc, hd, add_zero]
    · intro r _ _ hc; rw [lie_smul, hc, smul_zero]
  · intro _ _ _ _ ha hb'; rw [add_lie, ha, hb', add_zero]
  · intro r _ _ ha; rw [smul_lie, ha, smul_zero]

/-- One-dimensional abelian ideal `F (b i)` inside a 2D abelian Lie algebra with basis `b`. -/
noncomputable def abelianBasis2Ideal {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0) (i : Fin 2) : LieIdeal F D :=
  lieIdealOfSpan b {b i} fun j y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp
    · rw [← lie_skew, hb, neg_zero]; exact Submodule.zero_mem _
    · rw [hb]; exact Submodule.zero_mem _
    · simp

@[simp] theorem abelianBasis2Ideal_toSubmodule {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0)
    (i : Fin 2) :
    (abelianBasis2Ideal b hb i).toSubmodule = Submodule.span F {b i} :=
  rfl

/-- Each 1D ideal `F (b i)` in `abelianBasis2Ideal` is Lie-abelian. -/
theorem abelianBasis2Ideal_isLieAbelian {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0)
    (i : Fin 2) :
    IsLieAbelian (abelianBasis2Ideal b hb i) :=
  isLieAbelian_of_span (abelianBasis2Ideal b hb i).toLieSubalgebra {b i} rfl fun x hx y hy ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact lie_self _

/-- The two 1D ideals `F (b 0)` and `F (b 1)` of a 2D abelian Lie algebra have complementary
underlying submodules. -/
theorem abelianBasis2_isCompl {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0) :
    IsCompl (abelianBasis2Ideal b hb 0).toSubmodule (abelianBasis2Ideal b hb 1).toSubmodule := by
  simpa [abelianBasis2Ideal_toSubmodule] using isCompl_span_basisSubset b set_isCompl_singleton_fin2

/-- Direct-product Lie equivalence `D ≃ₗ⁅F⁆ ↥I₀ × ↥I₁` for a 2D abelian Lie algebra. -/
noncomputable def abelianBasis2ProdEquiv {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0) :
    D ≃ₗ⁅F⁆ ↥(abelianBasis2Ideal b hb 0) × ↥(abelianBasis2Ideal b hb 1) :=
  prodEquivOfIsCompl (abelianBasis2Ideal b hb 0) (abelianBasis2Ideal b hb 1)
    (abelianBasis2_isCompl b hb)

/-- **Abelian 2D split**: a 2D Lie algebra with basis `b` satisfying `⁅b 0, b 1⁆ = 0` is abelian
and decomposes as the direct product of two complementary 1D abelian ideals `F (b 0)` and
`F (b 1)`. -/
theorem isLieAbelian_and_prod_of_basis2 {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 0, b 1⁆ = 0) :
    IsLieAbelian D ∧
      ∃ I₀ I₁ : LieIdeal F D,
        I₀.toSubmodule = Submodule.span F {b 0} ∧
        I₁.toSubmodule = Submodule.span F {b 1} ∧
        IsLieAbelian I₀ ∧ IsLieAbelian I₁ ∧
        IsCompl I₀.toSubmodule I₁.toSubmodule ∧
        Nonempty (D ≃ₗ⁅F⁆ ↥I₀ × ↥I₁) :=
  ⟨isLieAbelian_of_basis2 b hb, abelianBasis2Ideal b hb 0, abelianBasis2Ideal b hb 1,
    rfl, rfl, abelianBasis2Ideal_isLieAbelian b hb 0, abelianBasis2Ideal_isLieAbelian b hb 1,
    abelianBasis2_isCompl b hb, ⟨abelianBasis2ProdEquiv b hb⟩⟩

/-- Abelian 1D ideal `F (b 0)` inside a 2D Lie algebra with `⁅b 1, b 0⁆ = b 0`. -/
noncomputable def semiDirect2Ideal {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) : LieIdeal F D :=
  lieIdealOfSpan b {b 0} fun i y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp
    · rw [hb]; exact Submodule.subset_span (Set.mem_singleton (b 0))

/-- Abelian 1D Lie subalgebra `F (b 1)` inside a 2D Lie algebra with basis `b`. -/
noncomputable def semiDirect2Subalgebra {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) : LieSubalgebra F D :=
  lieSubalgebraOfSpan {b 1} fun x hx y hy ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    simp

@[simp] theorem semiDirect2Ideal_toSubmodule {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) :
    (semiDirect2Ideal b hb).toSubmodule = Submodule.span F {b 0} :=
  rfl

@[simp] theorem semiDirect2Subalgebra_toSubmodule {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) :
    (semiDirect2Subalgebra b).toSubmodule = Submodule.span F {b 1} :=
  rfl

/-- The 1D ideal `semiDirect2Ideal b hb` is Lie-abelian. -/
theorem semiDirect2Ideal_isLieAbelian {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) :
    IsLieAbelian (semiDirect2Ideal b hb) :=
  isLieAbelian_of_span (semiDirect2Ideal b hb).toLieSubalgebra {b 0} rfl fun x hx y hy ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact lie_self _

/-- The 1D Lie subalgebra `semiDirect2Subalgebra b` is Lie-abelian. -/
theorem semiDirect2Subalgebra_isLieAbelian {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 2) F D) :
    IsLieAbelian (semiDirect2Subalgebra b) :=
  isLieAbelian_of_span (semiDirect2Subalgebra b) {b 1} rfl fun x hx y hy ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact lie_self _

/-- The 1D ideal `F (b 0)` and 1D subalgebra `F (b 1)` have complementary submodules. -/
theorem semiDirect2_isCompl {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) :
    IsCompl (semiDirect2Ideal b hb).toSubmodule (semiDirect2Subalgebra b).toSubmodule := by
  simpa [semiDirect2Ideal_toSubmodule, semiDirect2Subalgebra_toSubmodule] using
    isCompl_span_basisSubset b set_isCompl_singleton_fin2

/-- Semidirect-sum isomorphism `(↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆ D` for a 2D Lie
algebra with `⁅b 1, b 0⁆ = b 0`. -/
noncomputable def semiDirect2Equiv {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) :
    (↥(semiDirect2Ideal b hb) ⋊⁅(LieIdeal.ad (semiDirect2Ideal b hb)).comp
        (semiDirect2Subalgebra b).incl⁆ ↥(semiDirect2Subalgebra b)) ≃ₗ⁅F⁆ D :=
  LieIdeal.semiDirectSumEquiv (semiDirect2Ideal b hb) (semiDirect2Subalgebra b)
    (semiDirect2_isCompl b hb)

/-- **2D semidirect split**: a 2D Lie algebra with basis `b` satisfying `⁅b 1, b 0⁆ = b 0` splits
as the semidirect sum of the abelian ideal `F (b 0)` and the abelian subalgebra `F (b 1)`. -/
theorem semiDirect_of_basis2 {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 2) F D) (hb : ⁅b 1, b 0⁆ = b 0) :
    ∃ (I : LieIdeal F D) (H : LieSubalgebra F D),
      I.toSubmodule = Submodule.span F {b 0} ∧
      H.toSubmodule = Submodule.span F {b 1} ∧
      IsLieAbelian I ∧ IsLieAbelian H ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆ D) :=
  ⟨semiDirect2Ideal b hb, semiDirect2Subalgebra b, rfl, rfl,
    semiDirect2Ideal_isLieAbelian b hb, semiDirect2Subalgebra_isLieAbelian b,
    semiDirect2_isCompl b hb, ⟨semiDirect2Equiv b hb⟩⟩

/-- Two-dimensional ideal `F (b 0) ⊕ F (b 1)` inside a 3D Lie algebra with
`⁅b 1, b 0⁆ = b 0`, `⁅b 0, b 2⁆ = 0`, `⁅b 1, b 2⁆ = 0`. -/
noncomputable def aff2PlusCenterIdeal {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    LieIdeal F D :=
  lieIdealOfSpan b {b 0, b 1} fun i y hy ↦ by
    have hb0 : b 0 ∈ Submodule.span F ({b 0, b 1} : Set D) :=
      Submodule.subset_span (Set.mem_insert (b 0) {b 1})
    rcases hy with rfl | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · simp
      · rw [h10]; exact hb0
      · rw [← lie_skew, h02, neg_zero]; exact Submodule.zero_mem _
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [← lie_skew, h10]; exact Submodule.neg_mem _ hb0
      · simp
      · rw [← lie_skew, h12, neg_zero]; exact Submodule.zero_mem _

/-- One-dimensional central ideal `F (b 2)` inside a 3D Lie algebra with
`⁅b 0, b 2⁆ = 0`, `⁅b 1, b 2⁆ = 0`. -/
noncomputable def aff2PlusCenterCenterIdeal {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 3) F D)
    (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    LieIdeal F D :=
  lieIdealOfSpan b {b 2} fun i y hy ↦ by
    rcases Set.mem_singleton_iff.mp hy with rfl
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [h02]; exact Submodule.zero_mem _
    · rw [h12]; exact Submodule.zero_mem _
    · simp

@[simp] theorem aff2PlusCenterIdeal_toSubmodule {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    (aff2PlusCenterIdeal b h10 h02 h12).toSubmodule = Submodule.span F {b 0, b 1} :=
  rfl

@[simp] theorem aff2PlusCenterCenterIdeal_toSubmodule {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 3) F D)
    (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    (aff2PlusCenterCenterIdeal b h02 h12).toSubmodule = Submodule.span F {b 2} :=
  rfl

/-- In a 3D Lie algebra with `⁅b 0, b 2⁆ = 0` and `⁅b 1, b 2⁆ = 0`, the basis vector `b 2` lies
in `LieAlgebra.center F D`. -/
theorem mem_lieCenter_of_aff2PlusCenter {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 3) F D) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    b 2 ∈ LieAlgebra.center F D :=
  mem_lieCenter_of_basis b fun i ↦ by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · exact h02
    · exact h12
    · exact lie_self (b 2)

/-- The 1D ideal `aff2PlusCenterCenterIdeal b h02 h12` is contained in `LieAlgebra.center F D`. -/
theorem aff2PlusCenterCenterIdeal_le_center {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 3) F D)
    (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    aff2PlusCenterCenterIdeal b h02 h12 ≤ LieAlgebra.center F D := by
  change (aff2PlusCenterCenterIdeal b h02 h12).toSubmodule ≤
    (LieAlgebra.center F D).toSubmodule
  rw [aff2PlusCenterCenterIdeal_toSubmodule, Submodule.span_le]
  rintro x rfl
  exact mem_lieCenter_of_aff2PlusCenter b h02 h12

/-- The 2D ideal `F (b 0) ⊕ F (b 1)` and 1D central ideal `F (b 2)` have complementary
underlying submodules. -/
theorem aff2PlusCenter_isCompl {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    IsCompl (aff2PlusCenterIdeal b h10 h02 h12).toSubmodule
      (aff2PlusCenterCenterIdeal b h02 h12).toSubmodule := by
  have h1 : b '' ({(0 : Fin 3), 1} : Set (Fin 3)) = {b 0, b 1} := by
    ext x
    simp
  have h2 : b '' ({(2 : Fin 3)} : Set (Fin 3)) = {b 2} := by
    ext x
    simp
  simpa [aff2PlusCenterIdeal_toSubmodule, aff2PlusCenterCenterIdeal_toSubmodule, h1, h2] using
    isCompl_span_basisSubset b set_isCompl_pair_fin3

/-- Direct-product isomorphism `D ≃ₗ⁅F⁆ ↥I₁ × ↥J` separating the 2D non-abelian summand `I₁`
from the 1D central summand `J`. -/
noncomputable def aff2PlusCenterProdEquiv {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    D ≃ₗ⁅F⁆ ↥(aff2PlusCenterIdeal b h10 h02 h12) × ↥(aff2PlusCenterCenterIdeal b h02 h12) :=
  prodEquivOfIsCompl (aff2PlusCenterIdeal b h10 h02 h12) (aff2PlusCenterCenterIdeal b h02 h12)
    (aff2PlusCenter_isCompl b h10 h02 h12)

private theorem aff2PlusCenter_inj : Function.Injective (![0, 1] : Fin 2 → Fin 3) := by
  intro a c hac
  fin_cases a <;> fin_cases c
  · rfl
  · exact absurd hac (by decide)
  · exact absurd hac.symm (by decide)
  · rfl

private noncomputable def aff2PlusCenterInnerBasis {F D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    Module.Basis (Fin 2) F ↥(aff2PlusCenterIdeal b h10 h02 h12) :=
  lieIdealBasisOfSpan b (![0, 1] : Fin 2 → Fin 3) aff2PlusCenter_inj
    (aff2PlusCenterIdeal b h10 h02 h12)
    (by
      rw [aff2PlusCenterIdeal_toSubmodule]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Function.comp_apply]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨j, rfl⟩
        fin_cases j <;> simp)

/-- **3D `(F x ⋊ F y) ⊕ F c` split**: given `b : Module.Basis (Fin 3) F D` with
`⁅b 1, b 0⁆ = b 0`, `⁅b 0, b 2⁆ = 0`, `⁅b 1, b 2⁆ = 0`, decomposes `D ≃ₗ⁅F⁆ ↥I₁ × ↥J` with
`J ≤ LieAlgebra.center F D` and `↥I₁ ≃ₗ⁅F⁆ ↥K₁ ⋊ ↥K₂` for complementary 1D abelian `K₁, K₂`. -/
theorem aff2PlusCenter_of_basis3 {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 3) F D)
    (h10 : ⁅b 1, b 0⁆ = b 0) (h02 : ⁅b 0, b 2⁆ = 0) (h12 : ⁅b 1, b 2⁆ = 0) :
    b 2 ∈ LieAlgebra.center F D ∧
      ∃ (I₁ J : LieIdeal F D),
        I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
        J.toSubmodule = Submodule.span F {b 2} ∧
        J ≤ LieAlgebra.center F D ∧
        IsCompl I₁.toSubmodule J.toSubmodule ∧
        Nonempty (D ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
        ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
          (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
          K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
          K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
          IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
          IsCompl K₁.toSubmodule K₂.toSubmodule ∧
          Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  let I₁ := aff2PlusCenterIdeal b h10 h02 h12
  let J := aff2PlusCenterCenterIdeal b h02 h12
  let bI := aff2PlusCenterInnerBasis b h10 h02 h12
  have hb0_eq : (bI 0 : D) = b 0 := by simp [bI, aff2PlusCenterInnerBasis]
  have hb1_eq : (bI 1 : D) = b 1 := by simp [bI, aff2PlusCenterInnerBasis]
  have h10I : ⁅bI 1, bI 0⁆ = bI 0 := by
    apply Subtype.ext
    change ⁅(bI 1 : D), (bI 0 : D)⁆ = (bI 0 : D)
    rw [hb1_eq, hb0_eq, h10]
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁ab, hK₂ab, hKcompl, ⟨eI⟩⟩ := semiDirect_of_basis2 bI h10I
  have hb0 : b 0 ∈ I₁ := by rw [← hb0_eq]; exact (bI 0).2
  have hb1 : b 1 ∈ I₁ := by rw [← hb1_eq]; exact (bI 1).2
  have hbI0 : bI 0 = ⟨b 0, hb0⟩ := Subtype.ext hb0_eq
  have hbI1 : bI 1 = ⟨b 1, hb1⟩ := Subtype.ext hb1_eq
  rw [hbI0] at hK₁
  rw [hbI1] at hK₂
  exact ⟨mem_lieCenter_of_aff2PlusCenter b h02 h12, I₁, J, rfl, rfl,
    aff2PlusCenterCenterIdeal_le_center b h02 h12, aff2PlusCenter_isCompl b h10 h02 h12,
    ⟨aff2PlusCenterProdEquiv b h10 h02 h12⟩, hb0, hb1, K₁, K₂, hK₁, hK₂, hK₁ab, hK₂ab,
    hKcompl, ⟨eI⟩⟩

/-- Explicit Lie algebra isomorphism `D₁ ≃ₗ⁅F⁆ D₂` between any two 3D Lie algebras admitting
bases `b₁, b₂` with `(F x ⋊ F y) ⊕ F c` brackets. -/
noncomputable def lieEquivOfAff2PlusCenter {F D₁ D₂ : Type*} [CommRing F]
    [LieRing D₁] [LieAlgebra F D₁] [LieRing D₂] [LieAlgebra F D₂]
    (b₁ : Module.Basis (Fin 3) F D₁) (b₂ : Module.Basis (Fin 3) F D₂)
    (h10₁ : ⁅b₁ 1, b₁ 0⁆ = b₁ 0) (h02₁ : ⁅b₁ 0, b₁ 2⁆ = 0) (h12₁ : ⁅b₁ 1, b₁ 2⁆ = 0)
    (h10₂ : ⁅b₂ 1, b₂ 0⁆ = b₂ 0) (h02₂ : ⁅b₂ 0, b₂ 2⁆ = 0) (h12₂ : ⁅b₂ 1, b₂ 2⁆ = 0) :
    D₁ ≃ₗ⁅F⁆ D₂ :=
  lieEquivOfBasis b₁ b₂ fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · simp
    · rw [← lie_skew, h10₁, map_neg, Module.Basis.equiv_apply, Equiv.refl_apply,
        ← lie_skew, h10₂]
    · rw [h02₁, map_zero, h02₂]
    · rw [h10₁, Module.Basis.equiv_apply, Equiv.refl_apply, h10₂]
    · simp
    · rw [h12₁, map_zero, h12₂]
    · rw [← lie_skew, h02₁, neg_zero, map_zero, ← lie_skew, h02₂, neg_zero]
    · rw [← lie_skew, h12₁, neg_zero, map_zero, ← lie_skew, h12₂, neg_zero]
    · simp

/-- Complementarity of the ideal `lieIdealOfSpan b (b '' s) ht` and the subalgebra
`lieSubalgebraOfSpan (b '' t) hs` attached to complementary basis index subsets `s, t`. -/
theorem isCompl_lieIdealOfSpan_lieSubalgebraOfSpan {F ι D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) {s t : Set ι} (hst : IsCompl s t)
    (ht : ∀ i : ι, ∀ y ∈ b '' s, ⁅b i, y⁆ ∈ Submodule.span F (b '' s))
    (hs : ∀ x ∈ b '' t, ∀ y ∈ b '' t, ⁅x, y⁆ ∈ Submodule.span F (b '' t)) :
    IsCompl (lieIdealOfSpan b (b '' s) ht).toSubmodule
      (lieSubalgebraOfSpan (b '' t) hs).toSubmodule := by
  rw [lieIdealOfSpan_toSubmodule, lieSubalgebraOfSpan_toSubmodule]
  exact isCompl_span_basisSubset b hst

/-- Explicit semidirect-sum isomorphism `(↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆ D`
for `I := lieIdealOfSpan b (b '' s) ht` and `H := lieSubalgebraOfSpan (b '' t) hs`. -/
noncomputable def semiDirectEquivOfBasisCompl {F ι D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) {s t : Set ι} (hst : IsCompl s t)
    (ht : ∀ i : ι, ∀ y ∈ b '' s, ⁅b i, y⁆ ∈ Submodule.span F (b '' s))
    (hs : ∀ x ∈ b '' t, ∀ y ∈ b '' t, ⁅x, y⁆ ∈ Submodule.span F (b '' t)) :
    (↥(lieIdealOfSpan b (b '' s) ht) ⋊⁅(LieIdeal.ad (lieIdealOfSpan b (b '' s) ht)).comp
        (lieSubalgebraOfSpan (b '' t) hs).incl⁆
      ↥(lieSubalgebraOfSpan (b '' t) hs)) ≃ₗ⁅F⁆ D :=
  LieIdeal.semiDirectSumEquiv (lieIdealOfSpan b (b '' s) ht) (lieSubalgebraOfSpan (b '' t) hs)
    (isCompl_lieIdealOfSpan_lieSubalgebraOfSpan b hst ht hs)

/-- **General complementary basis-partition semidirect split**: given complementary index subsets
`s, t` of a basis `b` such that `b '' s` spans an ideal `I` and `b '' t` spans a subalgebra `H`,
record their span equalities, complementarity, and semidirect-sum decomposition. -/
theorem semiDirect_of_basis_compl {F ι D : Type*} [CommRing F]
    [LieRing D] [LieAlgebra F D] (b : Module.Basis ι F D) {s t : Set ι} (hst : IsCompl s t)
    (ht : ∀ i : ι, ∀ y ∈ b '' s, ⁅b i, y⁆ ∈ Submodule.span F (b '' s))
    (hs : ∀ x ∈ b '' t, ∀ y ∈ b '' t, ⁅x, y⁆ ∈ Submodule.span F (b '' t)) :
    let I := lieIdealOfSpan b (b '' s) ht
    let H := lieSubalgebraOfSpan (b '' t) hs
    I.toSubmodule = Submodule.span F (b '' s) ∧
      H.toSubmodule = Submodule.span F (b '' t) ∧
      IsCompl I.toSubmodule H.toSubmodule ∧
      Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆ D) :=
  ⟨rfl, rfl, isCompl_lieIdealOfSpan_lieSubalgebraOfSpan b hst ht hs,
    ⟨semiDirectEquivOfBasisCompl b hst ht hs⟩⟩

end Decompositions

end Papers.arxiv_2609_24323.Leibniz3D
