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

public import Papers.arxiv_2609_24323.SemidirectHelpers

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivation Lie Algebras of Non-Nilpotent 3D Left Leibniz Algebras with 1D Kernel

This module determines the derivation Lie algebras of the remaining three-dimensional non-Lie left
Leibniz algebras with one-dimensional Leibniz kernel (`L₇`, `L₈(λ)` in characteristic two, `L₉`,
`L₁₀(r)` for `r ≠ 0`, and `L₁₁` in characteristic different from two), together with the alternate
presentation of `L₇`, parameter-independence isomorphisms for `Der(L₈(λ))` and `Der(L₁₀(r))`,
and the explicit shift derivation on `L₉`.

## Main declarations

- `Leibniz3D.tableL7Alt`, `Leibniz3D.equivL7Alt`, `Leibniz3D.derivationEquivL7Alt`: alternate
  presentation `[e₁, e₁] = e₃`, `[e₁, e₂] = -e₂`, `[e₂, e₁] = e₂` of `L₇` and its induced
  derivation-algebra isomorphism onto `Der(L₇)`.
- `Leibniz3D.derivation_L7`: matrix realization, dimension `3`, and `(F u ⋊ F v) ⊕ F w`
  decomposition of `Der(L₇)`.
- `Leibniz3D.derivation_L8`, `Leibniz3D.derivation_L8_equiv`: matrix realization, dimension `3`,
  `(F u ⋊ F v) ⊕ F w` decomposition, and `λ`-independence of `Der(L₈(λ))` in characteristic two.
- `Leibniz3D.derivation_L9`, `Leibniz3D.remL9_shiftDeriv`: matrix realization, dimension `3`,
  `(F u ⋊ F v) ⊕ F w` decomposition of `Der(L₉)`, and the nonzero shift derivation
  `a₁ ↦ a₂, a₂ ↦ 0, a₃ ↦ 0`.
- `Leibniz3D.derivation_L10`, `Leibniz3D.derivation_L10_equiv`: matrix realization, dimension `3`,
  `(F u ⋊ F v) ⊕ F w` decomposition, and `r`-independence of `Der(L₁₀(r))` for `r ≠ 0`.
- `Leibniz3D.derivation_L11`: matrix realization, dimension `2`, and `F u ⋊ F v` semidirect-sum
  decomposition of `Der(L₁₁)` when `ringChar F ≠ 2`.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{rem:basis}`:
  `Leibniz3D.tableL7Alt`, `Leibniz3D.equivL7Alt`, `Leibniz3D.derivationEquivL7Alt`.
- `derivation_algebras_3d_leibniz.tex`, Section 4 and
  `\label{tab:summary}`: `Leibniz3D.derivation_L7`, `Leibniz3D.derivation_L8`,
  `Leibniz3D.derivation_L8_equiv`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L9}`:
  `Leibniz3D.derivation_L9`.
- `derivation_algebras_3d_leibniz.tex`, `\label{rem:L9old}`:
  `Leibniz3D.remL9_shiftDeriv`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L10}`:
  `Leibniz3D.derivation_L10`, `Leibniz3D.derivation_L10_equiv`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L11}`:
  `Leibniz3D.derivation_L11`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Alternate presentation of `L₇` -/

section AlternateL7

/-- Alternate structure-constant table for `L₇` over any commutative ring `F`:
`[e₁, e₁] = e₃`, `[e₁, e₂] = -e₂`, `[e₂, e₁] = e₂`. -/
def tableL7Alt (F : Type*) [CommRing F] : LeibnizTable3 F :=
  oneDimKernelTable (-1) 1 0 0 0 0 (by simp) (by simp)

/-- Structure constants of `tableL7Alt F`. -/
@[simp] theorem tableL7Alt_table (F : Type*) [CommRing F] (i j k : Fin 3) :
    (tableL7Alt F).table i j k =
      (oneDimKernelTable (-1 : F) 1 0 0 0 0 (by simp) (by simp)).table i j k :=
  rfl

/-- **Remark**: Over any commutative ring `F`, isomorphism from the alternate
presentation `tableL7Alt F` to `tableL7 F` via `a₁ = -e₁`, `a₂ = e₂`, `a₃ = e₃`. -/
noncomputable def equivL7Alt (F : Type*) [CommRing F] :
    LeibnizEquiv F (StdLeibniz3 (tableL7Alt F)) (StdLeibniz3 (tableL7 F)) :=
  let e := StdLeibniz3.stdBasis (tableL7Alt F)
  let A : Matrix (Fin 3) (Fin 3) F := mat3 (-1) 0 0 0 1 0 0 0 1
  let b : Module.Basis (Fin 3) F (StdLeibniz3 (tableL7Alt F)) :=
    basisOfTriple e (-e 0) (e 1) (e 2) A
      (by rw [mat3_det]; simp)
      (by simp [A]) (by simp [A]) (by simp [A])
  StdLeibniz3.equivOfBasis b (tableL7 F) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [b, e, Fin.sum_univ_three, tableL7_def F]

@[simp] theorem equivL7Alt_apply_zero (F : Type*) [CommRing F] :
    equivL7Alt F (StdLeibniz3.stdBasis (tableL7Alt F) 0) =
      -StdLeibniz3.stdBasis (tableL7 F) 0 := by
  have h : equivL7Alt F (-StdLeibniz3.stdBasis (tableL7Alt F) 0) =
      StdLeibniz3.stdBasis (tableL7 F) 0 := by
    dsimp only [equivL7Alt]
    conv_lhs =>
      arg 2
      rw [← basisOfTriple_zero (StdLeibniz3.stdBasis (tableL7Alt F))
        (-StdLeibniz3.stdBasis (tableL7Alt F) 0) (StdLeibniz3.stdBasis (tableL7Alt F) 1)
        (StdLeibniz3.stdBasis (tableL7Alt F) 2) (mat3 (-1) 0 0 0 1 0 0 0 1)
        (by rw [mat3_det]; simp) (by simp) (by simp) (by simp)]
    exact StdLeibniz3.equivOfBasis_apply_basis _ (tableL7 F) _ 0
  rw [map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

@[simp] theorem equivL7Alt_apply_one (F : Type*) [CommRing F] :
    equivL7Alt F (StdLeibniz3.stdBasis (tableL7Alt F) 1) =
      StdLeibniz3.stdBasis (tableL7 F) 1 := by
  dsimp only [equivL7Alt]
  conv_lhs =>
    arg 2
    rw [← basisOfTriple_one (StdLeibniz3.stdBasis (tableL7Alt F))
      (-StdLeibniz3.stdBasis (tableL7Alt F) 0) (StdLeibniz3.stdBasis (tableL7Alt F) 1)
      (StdLeibniz3.stdBasis (tableL7Alt F) 2) (mat3 (-1) 0 0 0 1 0 0 0 1)
      (by rw [mat3_det]; simp) (by simp) (by simp) (by simp)]
  exact StdLeibniz3.equivOfBasis_apply_basis _ (tableL7 F) _ 1

@[simp] theorem equivL7Alt_apply_two (F : Type*) [CommRing F] :
    equivL7Alt F (StdLeibniz3.stdBasis (tableL7Alt F) 2) =
      StdLeibniz3.stdBasis (tableL7 F) 2 := by
  dsimp only [equivL7Alt]
  conv_lhs =>
    arg 2
    rw [← basisOfTriple_two (StdLeibniz3.stdBasis (tableL7Alt F))
      (-StdLeibniz3.stdBasis (tableL7Alt F) 0) (StdLeibniz3.stdBasis (tableL7Alt F) 1)
      (StdLeibniz3.stdBasis (tableL7Alt F) 2) (mat3 (-1) 0 0 0 1 0 0 0 1)
      (by rw [mat3_det]; simp) (by simp) (by simp) (by simp)]
  exact StdLeibniz3.equivOfBasis_apply_basis _ (tableL7 F) _ 2

/-- Over any commutative ring `F`, conjugation Lie algebra isomorphism
`Der(tableL7Alt F) ≃ₗ⁅F⁆ Der(L₇)` induced by `equivL7Alt F`. -/
noncomputable def derivationEquivL7Alt (F : Type*) [CommRing F] :
    derivationLieAlgebra F (StdLeibniz3 (tableL7Alt F)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL7 F)) :=
  derivationLieAlgebra.congr (equivL7Alt F)

end AlternateL7

/-! ### Derivation Lie algebras of `L₇`, `L₈(λ)`, `L₉`, `L₁₀(r)`, and `L₁₁` -/

section DerivationTheorems

attribute [local instance 100] LieRing.ofAssociativeRing

/-! #### Shared helpers for `(F u ⋊ F v) ⊕ F w` derivation Lie algebras -/

section SharedHelpers

private theorem mem_range_toMatrixHom_of_oneDim_eq {F : Type*} [CommRing F]
    {T₀ : LeibnizTable3 F} (u c00 c11 r : F)
    (hm : u * ((0 : F) + 0) = r * 0) (hs : (2 * u - r) * c11 = 0)
    (h : ∀ i j k : Fin 3, T₀.table i j k =
      (oneDimKernelTable u c00 (0 : F) 0 c11 r hm hs).table i j k)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T₀)).range ↔
      c00 * M 0 2 = 0 ∧ u * M 0 2 = 0 ∧ c11 * M 0 2 = 0 ∧ r * M 0 2 = 0 ∧
      c00 * M 1 2 = 0 ∧ u * M 1 2 = 0 ∧ c11 * M 1 2 = 0 ∧ r * M 1 2 = 0 ∧
      u * M 0 1 = 0 ∧ r * M 0 1 = 0 ∧
      u * M 0 0 = 0 ∧ r * M 0 0 = 0 ∧
      c00 * M 2 2 = 2 * c00 * M 0 0 + r * M 2 0 ∧
      u * M 2 1 = c00 * M 0 1 + c11 * M 1 0 + r * M 2 1 ∧
      u * M 2 1 + c00 * M 0 1 + c11 * M 1 0 = 0 ∧
      c11 * M 2 2 = 2 * c11 * M 1 1 := by
  have hT : T₀ = oneDimKernelTable u c00 (0 : F) 0 c11 r hm hs :=
    LeibnizTable3.ext (funext fun i ↦ funext fun j ↦ funext fun k ↦ h i j k)
  rw [hT]
  exact mem_range_toMatrixHom_oneDimKernelTable_iff u c00 c11 r hm hs M

private def paramAff3 {F : Type*} [CommRing F] (ε ρ : F) :
    (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 0 0 0 (c 0) (c 1) 0 (c 2) (ε * c 0) (ρ * c 2)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]
    simp only [Pi.add_apply, add_zero, mul_add, and_self]
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]
    simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, mul_zero, mul_left_comm, and_self]

private def coordAff3 {F : Type*} [CommRing F] :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F) :=
  LinearMap.pi ![mat3EntryHom 1 0, mat3EntryHom 1 1, mat3EntryHom 2 0]

private theorem coordAff3_paramAff3 {F : Type*} [CommRing F] (ε ρ : F) (c : Fin 3 → F) :
    coordAff3 (paramAff3 ε ρ c) = c := by
  ext i
  fin_cases i <;> simp [coordAff3, paramAff3]

private theorem mem_range_paramAff3_oneDim {F : Type*} [CommRing F]
    {T₀ : LeibnizTable3 F} (u c00 c11 r ε ρ : F)
    (hm : u * ((0 : F) + 0) = r * 0) (hs : (2 * u - r) * c11 = 0)
    (h : ∀ i j k : Fin 3, T₀.table i j k =
      (oneDimKernelTable u c00 (0 : F) 0 c11 r hm hs).table i j k)
    (hc00 : c00 * ρ = r) (hur : (u - r) * ε = c11)
    (hue : u * ε + c11 = 0) (hc11 : c11 * ρ = 0) (h2c : 2 * c11 = 0)
    (c : Fin 3 → F) :
    paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T₀)).range := by
  rw [mem_range_toMatrixHom_of_oneDim_eq u c00 c11 r hm hs h]
  simp only [paramAff3, LinearMap.coe_mk, AddHom.coe_mk, mat3_00, mat3_01, mat3_02,
    mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, mul_zero, add_zero, zero_add]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · calc c00 * (ρ * c 2) = (c00 * ρ) * c 2 := by ring
      _ = r * c 2 := by rw [hc00]
  · calc u * (ε * c 0) = (u - r) * ε * c 0 + r * (ε * c 0) := by ring
      _ = c11 * c 0 + r * (ε * c 0) := by rw [hur]
  · calc u * (ε * c 0) + c11 * c 0 = (u * ε + c11) * c 0 := by ring
      _ = 0 := by rw [hue, zero_mul]
  · calc c11 * (ρ * c 2) = c11 * ρ * c 2 := by ring
      _ = 2 * c11 * c 1 := by rw [hc11, h2c, zero_mul, zero_mul]

private theorem paramAff3_coordAff3_eq_of_entries {F : Type*} [CommRing F] (ε ρ : F)
    {M : Matrix (Fin 3) (Fin 3) F}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 0) (h02 : M 0 2 = 0)
    (h12 : M 1 2 = 0) (h21 : M 2 1 = ε * M 1 0) (h22 : M 2 2 = ρ * M 2 0) :
    paramAff3 ε ρ (coordAff3 M) = M := by
  conv_rhs => rw [← mat3_eta M]
  rw [paramAff3, LinearMap.coe_mk, AddHom.coe_mk, mat3_eq_iff]
  simp [coordAff3, h00, h01, h02, h12, h21, h22]

private noncomputable def aff3Basis {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 T)) :=
  derivationBasisOfParam (paramAff3 ε ρ) coordAff3 hmem (coordAff3_paramAff3 ε ρ) hright

private theorem toMatrixHom_aff3Basis_zero {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
        (aff3Basis ε ρ hmem hright 0) =
      mat3 0 0 0 1 0 0 0 ε 0 := by
  rw [aff3Basis, toMatrixHom_derivationBasisOfParam]
  simp [paramAff3]

private theorem toMatrixHom_aff3Basis_one {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
        (aff3Basis ε ρ hmem hright 1) =
      mat3 0 0 0 0 1 0 0 0 0 := by
  rw [aff3Basis, toMatrixHom_derivationBasisOfParam]
  simp [paramAff3]

private theorem toMatrixHom_aff3Basis_two {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
        (aff3Basis ε ρ hmem hright 2) =
      mat3 0 0 0 0 0 0 1 0 ρ := by
  rw [aff3Basis, toMatrixHom_derivationBasisOfParam]
  simp [paramAff3]

private theorem aff3Basis_bracket_10 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F) (hε : -ε = ε)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    ⁅aff3Basis ε ρ hmem hright 1, aff3Basis ε ρ hmem hright 0⁆ =
      aff3Basis ε ρ hmem hright 0 := by
  refine bracket_eq_of_toMatrixHom ?_
  rw [toMatrixHom_aff3Basis_one, toMatrixHom_aff3Basis_zero, mat3_lie, mat3_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, ?_, by ring⟩
  simpa using hε

private theorem aff3Basis_bracket_02 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F) (hρε : ρ * ε = 0)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    ⁅aff3Basis ε ρ hmem hright 0, aff3Basis ε ρ hmem hright 2⁆ = 0 := by
  refine bracket_eq_of_toMatrixHom ?_
  rw [toMatrixHom_aff3Basis_zero, toMatrixHom_aff3Basis_two, map_zero, mat3_zero, mat3_lie,
    mat3_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, ?_, by ring⟩
  simpa [mul_comm] using neg_eq_zero.mpr hρε

private theorem aff3Basis_bracket_12 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (ε ρ : F)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    ⁅aff3Basis ε ρ hmem hright 1, aff3Basis ε ρ hmem hright 2⁆ = 0 := by
  refine bracket_eq_of_toMatrixHom ?_
  rw [toMatrixHom_aff3Basis_one, toMatrixHom_aff3Basis_two, map_zero, mat3_zero, mat3_lie,
    mat3_eq_iff]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem aff3_derivation_spec {F : Type*} [Field F] {T : LeibnizTable3 F}
    (ε ρ : F) (hε : -ε = ε) (hρε : ρ * ε = 0)
    (hmem : ∀ c : Fin 3 → F,
      paramAff3 ε ρ c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      paramAff3 ε ρ (coordAff3 M) = M) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c (ε * a) (ρ * c)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 T)) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 T)),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) =
          mat3 0 0 0 1 0 0 0 ε 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 1) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 2) =
          mat3 0 0 0 0 0 0 1 0 ρ ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 T)) ∧
        ∃ (I₁ J : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 T))),
          I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
          J.toSubmodule = Submodule.span F {b 2} ∧
          J ≤ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 T)) ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 T) ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  refine ⟨fun M ↦ ?_, ?_, ?_⟩
  · rw [derivationLieAlgebra_mem_range_iff_of_param (paramAff3 ε ρ) coordAff3 hmem hright M]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, c 2, hc⟩,
      fun ⟨a, b, c, hM⟩ ↦ ⟨![a, b, c], hM⟩⟩
  · exact finrank_derivation_eq_of_param (paramAff3 ε ρ) coordAff3 hmem
      (coordAff3_paramAff3 ε ρ) hright
  · refine ⟨aff3Basis ε ρ hmem hright,
      toMatrixHom_aff3Basis_zero ε ρ hmem hright,
      toMatrixHom_aff3Basis_one ε ρ hmem hright,
      toMatrixHom_aff3Basis_two ε ρ hmem hright,
      aff3Basis_bracket_10 ε ρ hε hmem hright,
      aff2PlusCenter_of_basis3 (aff3Basis ε ρ hmem hright)
        (aff3Basis_bracket_10 ε ρ hε hmem hright)
        (aff3Basis_bracket_02 ε ρ hρε hmem hright)
        (aff3Basis_bracket_12 ε ρ hmem hright)⟩

end SharedHelpers

/-! #### Derivation Lie algebra of `L₇` -/

section TypeL7

private theorem hmem_L7 {F : Type*} [CommRing F] (c : Fin 3 → F) :
    paramAff3 (0 : F) 0 c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F))).range :=
  mem_range_paramAff3_oneDim 1 1 0 0 0 0 (by simp) (by simp) (tableL7_def F)
    (by ring) (by ring) (by ring) (by ring) (by ring) c

private theorem hright_L7 {F : Type*} [CommRing F] (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F))).range) :
    paramAff3 (0 : F) 0 (coordAff3 M) = M := by
  rw [mem_range_toMatrixHom_of_oneDim_eq 1 1 0 0 (by simp) (by simp) (tableL7_def F) M] at hM
  rcases hM with ⟨_, h02, _, _, _, h12, _, _, h01, _, h00, _, h22, _, h21, _⟩
  refine paramAff3_coordAff3_eq_of_entries 0 0 ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h12
  · linear_combination h21 - h01
  · linear_combination h22 + 2 * h00

/-- Derivation Lie algebra of `L₇` over any field `F`: matrix realization, dimension `3`,
canonical basis `u, v, w` with `[v, u] = u` and `w ∈ center`, and `(F u ⋊ F v) ⊕ F w`
decomposition. -/
theorem derivation_L7 (F : Type*) [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 0) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL7 F))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL7 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F)) (b 0) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F)) (b 1) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL7 F)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL7 F))) ∧
        ∃ (I₁ J : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL7 F)))),
          I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
          J.toSubmodule = Submodule.span F {b 2} ∧
          J ≤ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL7 F))) ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL7 F)) ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  simpa only [zero_mul] using
    aff3_derivation_spec (T := tableL7 F) (0 : F) 0 (by ring) (by ring) hmem_L7 hright_L7

end TypeL7

/-! #### Derivation Lie algebra of `L₈(λ)` in characteristic two -/

section TypeL8

private theorem hmem_L8 {F : Type*} [Field F] (h2 : ringChar F = 2) (lam : F) (c : Fin 3 → F) :
    paramAff3 (1 : F) 0 c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam))).range := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  exact mem_range_paramAff3_oneDim 1 lam 1 0 1 0 (by simp) (by simp [ht]) (tableL8_def h2 lam)
    (by ring) (by ring) (by linear_combination ht) (by ring) (by linear_combination ht) c

private theorem hright_L8 {F : Type*} [Field F] (h2 : ringChar F = 2) (lam : F)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom
      (StdLeibniz3.stdBasis (tableL8 h2 lam))).range) :
    paramAff3 (1 : F) 0 (coordAff3 M) = M := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [mem_range_toMatrixHom_of_oneDim_eq 1 lam 1 0 (by simp) (by simp [ht])
    (tableL8_def h2 lam) M] at hM
  rcases hM with ⟨_, h02, _, _, _, h12, _, _, h01, _, h00, _, _, h21, _, h22⟩
  refine paramAff3_coordAff3_eq_of_entries 1 0 ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h12
  · linear_combination h21 + lam * h01
  · rw [zero_mul]
    linear_combination h22 + M 1 1 * ht

private theorem neg_one_eq_one_of_char_two {F : Type*} [Field F] (h2 : ringChar F = 2) :
    -(1 : F) = 1 := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  linear_combination -ht

/-- Derivation Lie algebra of `L₈(λ)` over any field `F` of characteristic two: matrix
realization, dimension `3`, canonical basis `u, v, w` with `[v, u] = u` and `w ∈ center`, and
`(F u ⋊ F v) ⊕ F w` decomposition. -/
theorem derivation_L8 {F : Type*} [Field F] (h2 : ringChar F = 2) (lam : F) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c a 0) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam)) (b 0) =
          mat3 0 0 0 1 0 0 0 1 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam)) (b 1) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL8 h2 lam)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 0 ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam))) ∧
        ∃ (I₁ J : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam)))),
          I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
          J.toSubmodule = Submodule.span F {b 2} ∧
          J ≤ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam))) ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam)) ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  simpa only [one_mul, zero_mul] using
    aff3_derivation_spec (T := tableL8 h2 lam) (1 : F) 0
      (neg_one_eq_one_of_char_two h2) (zero_mul 1) (hmem_L8 h2 lam) (hright_L8 h2 lam)

/-- Independence of `λ`: over any field `F` of characteristic two,
`Der(L₈(λ₁)) ≃ₗ⁅F⁆ Der(L₈(λ₂))` for all `λ₁, λ₂ : F`. -/
noncomputable def derivation_L8_equiv {F : Type*} [Field F] (h2 : ringChar F = 2)
    (lam₁ lam₂ : F) :
    derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam₁)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL8 h2 lam₂)) :=
  let h₁ := (derivation_L8 h2 lam₁).2.2
  let h₂ := (derivation_L8 h2 lam₂).2.2
  lieEquivOfAff2PlusCenter h₁.choose h₂.choose
    h₁.choose_spec.2.2.2.1
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₁.choose_spec.2.2.2.2.1 _)
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₁.choose_spec.2.2.2.2.1 _)
    h₂.choose_spec.2.2.2.1
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₂.choose_spec.2.2.2.2.1 _)
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₂.choose_spec.2.2.2.2.1 _)

end TypeL8

/-! #### Derivation Lie algebra of `L₉` and shift derivation remark -/

section TypeL9

private theorem hmem_L9 {F : Type*} [CommRing F] (c : Fin 3 → F) :
    paramAff3 (0 : F) 1 c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F))).range :=
  mem_range_paramAff3_oneDim 0 1 0 1 0 1 (by simp) (by simp) (tableL9_def F)
    (by ring) (by ring) (by ring) (by ring) (by ring) c

private theorem hright_L9 {F : Type*} [CommRing F] (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F))).range) :
    paramAff3 (0 : F) 1 (coordAff3 M) = M := by
  rw [mem_range_toMatrixHom_of_oneDim_eq 0 1 0 1 (by simp) (by simp) (tableL9_def F) M] at hM
  rcases hM with ⟨h02, _, _, _, h12, _, _, _, _, h01, _, h00, h22, h21, _, _⟩
  refine paramAff3_coordAff3_eq_of_entries 0 1 ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h12
  · linear_combination -h21 - h01
  · linear_combination h22 + 2 * h00

/-- **Theorem**: Derivation Lie algebra of `L₉` over any field `F`: matrix
realization, dimension `3` in every characteristic, canonical basis `u, v, w` with `[v, u] = u`
and `w ∈ center`, and `(F u ⋊ F v) ⊕ F w` decomposition. -/
theorem derivation_L9 (F : Type*) [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 c) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL9 F))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL9 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F)) (b 0) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F)) (b 1) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL9 F)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 1 ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL9 F))) ∧
        ∃ (I₁ J : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL9 F)))),
          I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
          J.toSubmodule = Submodule.span F {b 2} ∧
          J ≤ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL9 F))) ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL9 F)) ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  simpa only [zero_mul, one_mul] using
    aff3_derivation_spec (T := tableL9 F) (0 : F) 1 (by ring) (by ring) hmem_L9 hright_L9

/-- **Remark**: Over any nontrivial commutative ring `F`, the linear
endomorphism of `L₉` sending `a₁ ↦ a₂`, `a₂ ↦ 0`, `a₃ ↦ 0` is a nonzero derivation of `L₉`. -/
theorem remL9_shiftDeriv (F : Type*) [CommRing F] [Nontrivial F] :
    let L := StdLeibniz3 (tableL9 F)
    let a := StdLeibniz3.stdBasis (tableL9 F)
    let d : Module.End F L := a.constr F ![a 1, 0, 0]
    d (a 0) = a 1 ∧ d (a 1) = 0 ∧ d (a 2) = 0 ∧
      d ∈ derivationLieAlgebra F L ∧ d ≠ 0 := by
  intro L a d
  have hd0 : d (a 0) = a 1 := by simp [d]
  have hd1 : d (a 1) = 0 := by simp [d]
  have hd2 : d (a 2) = 0 := by simp [d]
  refine ⟨hd0, hd1, hd2, derivationLieAlgebra.mem_of_basis a d fun i j ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [a, StdLeibniz3.lie_stdBasis, tableL9_def F, Fin.sum_univ_three, hd0, hd1, hd2]
  · have h1 : a 1 = 0 := by rw [← hd0, h0, LinearMap.zero_apply]
    have hc := congrArg (fun x : L ↦ x.coords 1) h1
    rw [StdLeibniz3.stdBasis_apply_coords, StdLeibniz3.zero_coords] at hc
    simp at hc

end TypeL9

/-! #### Derivation Lie algebra of `L₁₀(r)` for `r ≠ 0` -/

section TypeL10

private theorem hmem_L10 {F : Type*} [CommRing F] (r : F) (c : Fin 3 → F) :
    paramAff3 (0 : F) r c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r))).range :=
  mem_range_paramAff3_oneDim 1 1 0 r 0 r (by simp) (by simp) (tableL10_def r)
    (by ring) (by ring) (by ring) (by ring) (by ring) c

private theorem hright_L10 {F : Type*} [Field F] (r : F) (hr : r ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom
      (StdLeibniz3.stdBasis (tableL10 r))).range) :
    paramAff3 (0 : F) r (coordAff3 M) = M := by
  rw [mem_range_toMatrixHom_of_oneDim_eq 1 1 0 r (by simp) (by simp) (tableL10_def r) M] at hM
  rcases hM with ⟨_, h02, _, _, _, h12, _, _, h01, _, _, hr00, h22, _, h21, _⟩
  have h00 : M 0 0 = 0 := (mul_eq_zero.mp hr00).resolve_left hr
  refine paramAff3_coordAff3_eq_of_entries 0 r ?_ ?_ ?_ ?_ ?_ ?_
  · exact h00
  · linear_combination h01
  · linear_combination h02
  · linear_combination h12
  · linear_combination h21 - h01
  · linear_combination h22 + 2 * h00

/-- **Theorem**: Derivation Lie algebra of `L₁₀(r)` (`r ≠ 0`) over any field
`F`: matrix realization, dimension `3`, canonical basis `u, v, w` with `[v, u] = u` and
`w ∈ center`, and `(F u ⋊ F v) ⊕ F w` decomposition. -/
theorem derivation_L10 {F : Type*} [Field F] (r : F) (hr : r ≠ 0) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r))).range ↔
        ∃ a b c : F, M = mat3 0 0 0 a b 0 c 0 (r * c)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL10 r))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL10 r))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r)) (b 0) =
          mat3 0 0 0 1 0 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r)) (b 1) =
          mat3 0 0 0 0 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL10 r)) (b 2) =
          mat3 0 0 0 0 0 0 1 0 r ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL10 r))) ∧
        ∃ (I₁ J : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL10 r)))),
          I₁.toSubmodule = Submodule.span F {b 0, b 1} ∧
          J.toSubmodule = Submodule.span F {b 2} ∧
          J ≤ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL10 r))) ∧
          IsCompl I₁.toSubmodule J.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL10 r)) ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
          ∃ (hb0 : b 0 ∈ I₁) (hb1 : b 1 ∈ I₁)
            (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
            K₁.toSubmodule = Submodule.span F {(⟨b 0, hb0⟩ : ↥I₁)} ∧
            K₂.toSubmodule = Submodule.span F {(⟨b 1, hb1⟩ : ↥I₁)} ∧
            IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
            IsCompl K₁.toSubmodule K₂.toSubmodule ∧
            Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) := by
  simpa only [zero_mul] using
    aff3_derivation_spec (T := tableL10 r) (0 : F) r (by ring) (mul_zero r)
      (hmem_L10 r) (hright_L10 r hr)

/-- Independence of `r ≠ 0`: over any field `F`, `Der(L₁₀(r₁)) ≃ₗ⁅F⁆ Der(L₁₀(r₂))` for all
nonzero `r₁, r₂ : F`. -/
noncomputable def derivation_L10_equiv {F : Type*} [Field F] (r₁ r₂ : F)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    derivationLieAlgebra F (StdLeibniz3 (tableL10 r₁)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL10 r₂)) :=
  let h₁ := (derivation_L10 r₁ hr₁).2.2
  let h₂ := (derivation_L10 r₂ hr₂).2.2
  lieEquivOfAff2PlusCenter h₁.choose h₂.choose
    h₁.choose_spec.2.2.2.1
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₁.choose_spec.2.2.2.2.1 _)
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₁.choose_spec.2.2.2.2.1 _)
    h₂.choose_spec.2.2.2.1
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₂.choose_spec.2.2.2.2.1 _)
    ((LieModule.mem_maxTrivSubmodule _ _ _ _).mp h₂.choose_spec.2.2.2.2.1 _)

end TypeL10

/-! #### Derivation Lie algebra of `L₁₁` in characteristic different from two -/

section TypeL11

private def paramL11 {F : Type*} [CommRing F] :
    (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 0 0 0 (c 0) (c 1) 0 0 (-c 0) (2 * c 1)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]
    simp only [Pi.add_apply, add_zero, neg_add, mul_add, and_self]
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]
    simp only [RingHom.id_apply, smul_eq_mul, Pi.smul_apply, mul_zero, mul_neg, mul_left_comm,
      and_self]

private def coordL11 {F : Type*} [CommRing F] :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) :=
  LinearMap.pi ![mat3EntryHom 1 0, mat3EntryHom 1 1]

private theorem coordL11_paramL11 {F : Type*} [CommRing F] (c : Fin 2 → F) :
    coordL11 (paramL11 c) = c := by
  ext i
  fin_cases i <;> simp [coordL11, paramL11]

private theorem hmem_L11 {F : Type*} [CommRing F] (c : Fin 2 → F) :
    paramL11 c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F))).range := by
  rw [mem_range_toMatrixHom_of_oneDim_eq 1 0 1 2 (by simp) (by ring) (tableL11_def F)]
  simp only [paramL11, LinearMap.coe_mk, AddHom.coe_mk, mat3_00, mat3_01, mat3_02,
    mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L11 {F : Type*} [Field F] (h2 : ringChar F ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F))).range) :
    paramL11 (coordL11 M) = M := by
  rw [mem_range_toMatrixHom_of_oneDim_eq 1 0 1 2 (by simp) (by ring) (tableL11_def F) M] at hM
  rcases hM with ⟨_, h02, _, _, _, h12, _, _, h01, _, h00, _, h20, _, h21, h22⟩
  have ht : (2 : F) ≠ 0 := ringChar_ne_two_iff.mp h2
  have h20' : M 2 0 = 0 := (mul_eq_zero.mp (by linear_combination -h20)).resolve_left ht
  conv_rhs => rw [← mat3_eta M]
  rw [paramL11, LinearMap.coe_mk, AddHom.coe_mk, mat3_eq_iff]
  simp only [coordL11, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mat3EntryHom_apply]
  refine ⟨?_, ?_, ?_, trivial, trivial, ?_, ?_, ?_, ?_⟩
  · linear_combination -h00
  · linear_combination -h01
  · linear_combination -h02
  · linear_combination -h12
  · linear_combination -h20'
  · linear_combination -h21
  · linear_combination -h22

/-- **Theorem**: Derivation Lie algebra of `L₁₁` over any field `F` with
`ringChar F ≠ 2`: matrix realization, dimension `2`, canonical basis `u, v` with `[v, u] = u`, and
semidirect-sum decomposition `D = (F u) ⋊ (F v)`. -/
theorem derivation_L11 {F : Type*} [Field F] (h2 : ringChar F ≠ 2) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F))).range ↔
        ∃ a b : F, M = mat3 0 0 0 a b 0 0 (-a) (2 * b)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL11 F))) = 2 ∧
      ∃ b : Module.Basis (Fin 2) F (derivationLieAlgebra F (StdLeibniz3 (tableL11 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F)) (b 0) =
          mat3 0 0 0 1 0 0 0 (-1) 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F)) (b 1) =
          mat3 0 0 0 0 1 0 0 0 2 ∧
        ⁅b 1, b 0⁆ = b 0 ∧
        ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL11 F))))
          (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL11 F)))),
          I.toSubmodule = Submodule.span F {b 0} ∧
          H.toSubmodule = Submodule.span F {b 1} ∧
          IsLieAbelian I ∧ IsLieAbelian H ∧
          IsCompl I.toSubmodule H.toSubmodule ∧
          Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
            derivationLieAlgebra F (StdLeibniz3 (tableL11 F))) := by
  let b := derivationBasisOfParam paramL11 coordL11 hmem_L11 coordL11_paramL11 (hright_L11 h2)
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F)) (b 0) =
      mat3 0 0 0 1 0 0 0 (-1) 0 := by
    rw [toMatrixHom_derivationBasisOfParam]
    simp [paramL11]
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL11 F)) (b 1) =
      mat3 0 0 0 0 1 0 0 0 2 := by
    rw [toMatrixHom_derivationBasisOfParam]
    simp [paramL11]
  have h10 : ⁅b 1, b 0⁆ = b 0 := by
    refine bracket_eq_of_toMatrixHom ?_
    rw [hb1, hb0, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨fun M ↦ ?_, finrank_derivation_eq_of_param paramL11 coordL11 hmem_L11
      coordL11_paramL11 (hright_L11 h2), b, hb0, hb1, h10, semiDirect_of_basis2 b h10⟩
  rw [derivationLieAlgebra_mem_range_iff_of_param paramL11 coordL11 hmem_L11 (hright_L11 h2) M]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, hc⟩, fun ⟨a, b, hM⟩ ↦ ⟨![a, b], hM⟩⟩

end TypeL11

end DerivationTheorems

end Papers.arxiv_2609_24323.Leibniz3D
