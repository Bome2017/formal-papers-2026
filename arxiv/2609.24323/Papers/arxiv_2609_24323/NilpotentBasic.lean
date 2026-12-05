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
# Nilpotent 3D Leibniz Algebras with Characteristic-Independent Derivation Structure

This module establishes the alternate presentation equivalence from `\label{rem:basis}` for `L₂`,
provides shared 4-parameter and 5-parameter derivation-basis helpers for nilpotent 3D Leibniz
algebras, and determines the derivation Lie algebras of `L₁`, `L₂`, `L₃(α)` (`α ≠ 0, -1`), and
`L₆(δ)` over an arbitrary field `F`.

## Main declarations

- `Leibniz3D.tableL2Alt`, `Leibniz3D.equivL2Alt`, `Leibniz3D.derivationEquivL2Alt`: alternate
  presentation `[e₁, e₁] = [e₂, e₁] = e₃` of `L₂` and its induced derivation Lie algebra
  isomorphism onto `Der(L₂)`.
- `Leibniz3D.IsNilp4SemiDirectSplit`, `Leibniz3D.isNilp4SemiDirectSplit_of_basis4`,
  `Leibniz3D.nilpParam4_range_iff`, `Leibniz3D.nilpParam5_range_iff`,
  `Leibniz3D.nilpSubalgebraBasis3OfSpan`: shared nilpotent basis and decomposition infrastructure.
- `Leibniz3D.derivation_L1`, `Leibniz3D.derivation_L2`, `Leibniz3D.derivation_L2Alt`:
  5-dimensional `(F v ⊕ F w ⊕ F t) ⋊ (F u ⊕ F z)` structure of `Der(L₁)` and 4-dimensional
  `(F w ⊕ F z) ⋊ (F u ⊕ F v)` structure of `Der(L₂)` and `Der(L₂Alt)`.
- `Leibniz3D.derivation_L3`: matrix realization, dimension `4`, and `(F w ⊕ F z) ⋊ (F u ⊕ F v)`
  decomposition of `Der(L₃(α))` for `α ≠ 0, -1`.
- `Leibniz3D.derivation_L6`: characteristic-free matrix realization, dimension `4`, and
  `(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition of `Der(L₆(δ))`.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{rem:basis}`:
  `Leibniz3D.tableL2Alt`, `Leibniz3D.equivL2Alt`, `Leibniz3D.derivationEquivL2Alt`.
- `derivation_algebras_3d_leibniz.tex`, Section 3 and
  `\label{tab:summary}` (`L₁`, `L₂`): `Leibniz3D.derivation_L1`, `Leibniz3D.derivation_L2`,
  `Leibniz3D.derivation_L2Alt`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L3}`:
  `Leibniz3D.derivation_L3`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L6}`:
  `Leibniz3D.derivation_L6`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Shared nilpotent matrix, basis, and decomposition helpers -/

section SharedHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Entrywise equivalence `mat3 a00 ... a22 = M` for an arbitrary `3 × 3` matrix `M`. -/
theorem nilpMat3_eq_iff_entries {R : Type*} (M : Matrix (Fin 3) (Fin 3) R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 = M ↔
      a00 = M 0 0 ∧ a01 = M 0 1 ∧ a02 = M 0 2 ∧
      a10 = M 1 0 ∧ a11 = M 1 1 ∧ a12 = M 1 2 ∧
      a20 = M 2 0 ∧ a21 = M 2 1 ∧ a22 = M 2 2 := by
  conv_lhs => rw [← mat3_eta M]
  exact mat3_eq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Coordinate projection extracting four entries of a `3 × 3` matrix. -/
def nilpCoord4 {F : Type*} [CommRing F] (i0 j0 i1 j1 i2 j2 i3 j3 : Fin 3) :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F) :=
  LinearMap.pi ![mat3EntryHom i0 j0, mat3EntryHom i1 j1, mat3EntryHom i2 j2, mat3EntryHom i3 j3]

@[simp] theorem nilpCoord4_apply {F : Type*} [CommRing F] (i0 j0 i1 j1 i2 j2 i3 j3 : Fin 3)
    (M : Matrix (Fin 3) (Fin 3) F) :
    nilpCoord4 i0 j0 i1 j1 i2 j2 i3 j3 M =
      ![M i0 j0, M i1 j1, M i2 j2, M i3 j3] := by
  ext k; fin_cases k <;> rfl

/-- Coordinate projection extracting five entries of a `3 × 3` matrix. -/
def nilpCoord5 {F : Type*} [CommRing F]
    (i0 j0 i1 j1 i2 j2 i3 j3 i4 j4 : Fin 3) :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 5 → F) :=
  LinearMap.pi ![mat3EntryHom i0 j0, mat3EntryHom i1 j1, mat3EntryHom i2 j2,
    mat3EntryHom i3 j3, mat3EntryHom i4 j4]

@[simp] theorem nilpCoord5_apply {F : Type*} [CommRing F]
    (i0 j0 i1 j1 i2 j2 i3 j3 i4 j4 : Fin 3) (M : Matrix (Fin 3) (Fin 3) F) :
    nilpCoord5 i0 j0 i1 j1 i2 j2 i3 j3 i4 j4 M =
      ![M i0 j0, M i1 j1, M i2 j2, M i3 j3, M i4 j4] := by
  ext k; fin_cases k <;> rfl

/-- Evaluation of `derivationBasisOfParam` at index `0` for `k = 4`. -/
theorem nilp_toMatrixHom_basis4_0 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 4 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright 0) = param ![1, 0, 0, 0] := by
  rw [toMatrixHom_derivationBasisOfParam]
  congr 1; ext i; fin_cases i <;> simp

/-- Evaluation of `derivationBasisOfParam` at index `1` for `k = 4`. -/
theorem nilp_toMatrixHom_basis4_1 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 4 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright 1) = param ![0, 1, 0, 0] := by
  rw [toMatrixHom_derivationBasisOfParam]
  congr 1; ext i; fin_cases i <;> simp

/-- Evaluation of `derivationBasisOfParam` at index `2` for `k = 4`. -/
theorem nilp_toMatrixHom_basis4_2 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 4 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright 2) = param ![0, 0, 1, 0] := by
  rw [toMatrixHom_derivationBasisOfParam]
  congr 1; ext i; fin_cases i <;> simp

/-- Evaluation of `derivationBasisOfParam` at index `3` for `k = 4`. -/
theorem nilp_toMatrixHom_basis4_3 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 4 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright 3) = param ![0, 0, 0, 1] := by
  rw [toMatrixHom_derivationBasisOfParam]
  congr 1; ext i; fin_cases i <;> simp

/-- Evaluation of `derivationBasisOfParam` at index `i` for `k = 5`. -/
theorem nilp_toMatrixHom_basis5 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 5 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 5 → F))
    (hmem : ∀ v : Fin 5 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 5 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) (i : Fin 5) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (derivationBasisOfParam param coord hmem hleft hright i) =
        param (fun j ↦ if i = j then 1 else 0) := by
  rw [toMatrixHom_derivationBasisOfParam]
  congr 1; ext j; simp [Pi.single_apply, eq_comm]

/-- Four-parameter range characterization for `toMatrixHom`. -/
theorem nilpParam4_range_iff {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (f : F → F → F → F → Matrix (Fin 3) (Fin 3) F)
    (hf : ∀ a b c d : F, param ![a, b, c, d] = f a b c d)
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
      ∃ a b c d : F, M = f a b c d := by
  rw [derivationLieAlgebra_mem_range_iff_of_param param coord hmem hright]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v 0, v 1, v 2, v 3, ?_⟩,
    fun ⟨a, b, c, d, hv⟩ ↦ ⟨![a, b, c, d], hv.trans (hf a b c d).symm⟩⟩
  rw [hv, ← hf (v 0) (v 1) (v 2) (v 3)]
  congr 1; ext i; fin_cases i <;> rfl

/-- Five-parameter range characterization for `toMatrixHom`. -/
theorem nilpParam5_range_iff {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 5 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 5 → F))
    (f : F → F → F → F → F → Matrix (Fin 3) (Fin 3) F)
    (hf : ∀ a b c d e : F, param ![a, b, c, d, e] = f a b c d e)
    (hmem : ∀ v : Fin 5 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
      ∃ a b c d e : F, M = f a b c d e := by
  rw [derivationLieAlgebra_mem_range_iff_of_param param coord hmem hright]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v 0, v 1, v 2, v 3, v 4, ?_⟩,
    fun ⟨a, b, c, d, e, hv⟩ ↦ ⟨![a, b, c, d, e], hv.trans (hf a b c d e).symm⟩⟩
  rw [hv, ← hf (v 0) (v 1) (v 2) (v 3) (v 4)]
  congr 1; ext i; fin_cases i <;> rfl

private theorem isCompl_fin4_23_01 :
    IsCompl ({(2 : Fin 4), 3} : Set (Fin 4)) ({(0 : Fin 4), 1} : Set (Fin 4)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp at hx hy
  · rw [codisjoint_iff]; ext x; fin_cases x <;> simp

private theorem isCompl_fin5_124_03 :
    IsCompl ({(1 : Fin 5), 2, 4} : Set (Fin 5)) ({(0 : Fin 5), 3} : Set (Fin 5)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx hy; fin_cases x <;> simp at hx hy
  · rw [codisjoint_iff]; ext x; fin_cases x <;> simp

/-- Statement that a 4D Lie algebra `D` with basis `b : Fin 4 → D` (`u, v, w, z`) decomposes as
`D ≃ₗ⁅F⁆ (F w ⊕ F z) ⋊ (F u ⊕ F v)` with abelian ideal `F w ⊕ F z` and abelian subalgebra
`F u ⊕ F v`. -/
def IsNilp4SemiDirectSplit {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b : Module.Basis (Fin 4) F D) : Prop :=
  ⁅b 0, b 1⁆ = 0 ∧
  ⁅b 2, b 3⁆ = 0 ∧
  ∃ (I : LieIdeal F D) (H : LieSubalgebra F D),
    I.toSubmodule = Submodule.span F {b 2, b 3} ∧
    H.toSubmodule = Submodule.span F {b 0, b 1} ∧
    IsLieAbelian I ∧
    IsLieAbelian H ∧
    IsCompl I.toSubmodule H.toSubmodule ∧
    Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆ D)

/-- Construct `IsNilp4SemiDirectSplit b` from abelianness of `{b 0, b 1}` and `{b 2, b 3}` and
stability of `span {b 2, b 3}` under bracketing with `b 0` and `b 1`. -/
theorem isNilp4SemiDirectSplit_of_basis4 {F D : Type*} [CommRing F] [LieRing D]
    [LieAlgebra F D] (b : Module.Basis (Fin 4) F D)
    (h01 : ⁅b 0, b 1⁆ = 0) (h23 : ⁅b 2, b 3⁆ = 0)
    (h02 : ⁅b 0, b 2⁆ ∈ Submodule.span F ({b 2, b 3} : Set D))
    (h03 : ⁅b 0, b 3⁆ ∈ Submodule.span F ({b 2, b 3} : Set D))
    (h12 : ⁅b 1, b 2⁆ ∈ Submodule.span F ({b 2, b 3} : Set D))
    (h13 : ⁅b 1, b 3⁆ ∈ Submodule.span F ({b 2, b 3} : Set D)) :
    IsNilp4SemiDirectSplit b := by
  have hs : b '' ({(2 : Fin 4), 3} : Set (Fin 4)) = {b 2, b 3} := by ext x; simp
  have ht : b '' ({(0 : Fin 4), 1} : Set (Fin 4)) = {b 0, b 1} := by ext x; simp
  have hI_mem : ∀ (i : Fin 4), ∀ y ∈ b '' ({(2 : Fin 4), 3} : Set (Fin 4)),
      ⁅b i, y⁆ ∈ Submodule.span F (b '' ({(2 : Fin 4), 3} : Set (Fin 4))) := by
    rw [hs]
    intro i y hy
    rcases hy with rfl | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact h02
      · exact h12
      · simp
      · rw [← lie_skew, h23, neg_zero]; exact Submodule.zero_mem _
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · exact h03
      · exact h13
      · rw [h23]; exact Submodule.zero_mem _
      · simp
  have hH_mem : ∀ x ∈ b '' ({(0 : Fin 4), 1} : Set (Fin 4)),
      ∀ y ∈ b '' ({(0 : Fin 4), 1} : Set (Fin 4)),
      ⁅x, y⁆ ∈ Submodule.span F (b '' ({(0 : Fin 4), 1} : Set (Fin 4))) := by
    rw [ht]
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · rw [h01]; exact Submodule.zero_mem _
    · rw [← lie_skew, h01, neg_zero]; exact Submodule.zero_mem _
    · simp
  rcases semiDirect_of_basis_compl b isCompl_fin4_23_01 hI_mem hH_mem with
    ⟨hI_span, hH_span, hcompl, hsemi⟩
  let I := lieIdealOfSpan b (b '' ({(2 : Fin 4), 3} : Set (Fin 4))) hI_mem
  let H := lieSubalgebraOfSpan (b '' ({(0 : Fin 4), 1} : Set (Fin 4))) hH_mem
  have hIab : IsLieAbelian I :=
    isLieAbelian_of_span I.toLieSubalgebra {b 2, b 3}
      (hI_span.trans (congrArg (Submodule.span F) hs))
      fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact lie_self _
        · exact h23
        · rw [← lie_skew, h23, neg_zero]
        · exact lie_self _
  have hHab : IsLieAbelian H :=
    isLieAbelian_of_span H {b 0, b 1}
      (hH_span.trans (congrArg (Submodule.span F) ht))
      fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact lie_self _
        · exact h01
        · rw [← lie_skew, h01, neg_zero]
        · exact lie_self _
  exact ⟨h01, h23, I, H, by rw [hI_span, hs], by rw [hH_span, ht], hIab, hHab, hcompl, hsemi⟩

/-- Extract a 3-element `Module.Basis` on a 3D Lie subalgebra `H` spanned by `b ∘ idx`. -/
noncomputable def nilpSubalgebraBasis3OfSpan {F D : Type*} [CommRing F] [LieRing D]
    [LieAlgebra F D] (b : Module.Basis (Fin 5) F D) (idx : Fin 3 → Fin 5)
    (hinj : Function.Injective idx) (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F (Set.range (b ∘ idx))) :
    Module.Basis (Fin 3) F ↥H :=
  let v : Fin 3 → ↥H := fun i ↦
    ⟨b (idx i), by
      change b (idx i) ∈ H.toSubmodule
      rw [hH]
      exact Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp H.toSubmodule.subtype (b.linearIndependent.comp idx hinj)
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span F (Set.range (H.toSubmodule.subtype ∘ v)) := by
      change x ∈ H.toSubmodule at hx
      rwa [hH] at hx
    rw [Set.range_comp, ← Submodule.map_span] at hx'
    rcases Submodule.mem_map.mp hx' with ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy
  Module.Basis.mk hli hsp

@[simp] theorem coe_nilpSubalgebraBasis3OfSpan {F D : Type*} [CommRing F] [LieRing D]
    [LieAlgebra F D] (b : Module.Basis (Fin 5) F D) (idx : Fin 3 → Fin 5)
    (hinj : Function.Injective idx) (H : LieSubalgebra F D)
    (hH : H.toSubmodule = Submodule.span F (Set.range (b ∘ idx))) (i : Fin 3) :
    (nilpSubalgebraBasis3OfSpan b idx hinj H hH i : D) = b (idx i) := by
  simp [nilpSubalgebraBasis3OfSpan]

end SharedHelpers

/-! ### Alternate presentation of `L₂` -/

section AlternateL2

/-- Alternate structure-constant table for `L₂` over any commutative ring `F`:
`[e₁, e₁] = [e₂, e₁] = e₃`. -/
def tableL2Alt (F : Type*) [CommRing F] : LeibnizTable3 F :=
  nilpTable 1 0 1 0

/-- Structure constants of `tableL2Alt F`. -/
theorem tableL2Alt_def (F : Type*) [CommRing F] :
    tableL2Alt F = nilpTable 1 0 1 0 := rfl

/-- **Remark**: Over any commutative ring `F`, isomorphism from the alternate
presentation `tableL2Alt F` to `tableL2 F` via `a₁ = e₁`, `a₂ = e₁ - e₂`, `a₃ = e₃`. -/
noncomputable def equivL2Alt (F : Type*) [CommRing F] :
    LeibnizEquiv F (StdLeibniz3 (tableL2Alt F)) (StdLeibniz3 (tableL2 F)) :=
  let e := StdLeibniz3.stdBasis (tableL2Alt F)
  let A : Matrix (Fin 3) (Fin 3) F := mat3 1 1 0 0 (-1) 0 0 0 1
  have hunit : IsUnit A.det := by
    rw [mat3_det]
    have hd : (1 : F) * (-1) * 1 - 1 * 0 * 0 - 1 * 0 * 1 + 1 * 0 * 0 + 0 * 0 * 0 -
        0 * (-1) * 0 = -1 := by ring
    rw [hd]
    exact isUnit_one.neg
  let b : Module.Basis (Fin 3) F (StdLeibniz3 (tableL2Alt F)) :=
    basisOfTriple e (e 0) (e 0 - e 1) (e 2) A hunit
      (by simp [A]) (by simp [A, sub_eq_add_neg]) (by simp [A])
  StdLeibniz3.equivOfBasis b (tableL2 F) fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_three]
        simp only [b, basisOfTriple_zero, basisOfTriple_one, basisOfTriple_two]
        ext k; fin_cases k <;>
          · simp [e, Bracket.bracket, Fin.sum_univ_three]
            simp [tableL2_def F, tableL2Alt_def F]

/-- Induced Lie algebra isomorphism `Der(L₂Alt) ≃ₗ⁅F⁆ Der(L₂)`. -/
noncomputable def derivationEquivL2Alt (F : Type*) [CommRing F] :
    derivationLieAlgebra F (StdLeibniz3 (tableL2Alt F)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL2 F)) :=
  derivationLieAlgebra.congr (equivL2Alt F)

end AlternateL2

/-! ### Derivation Lie algebras of `L₁`, `L₂`, `L₃(α)`, and `L₆(δ)` -/

section NilpCharacteristicFree

attribute [local instance 100] LieRing.ofAssociativeRing

private def paramL1 (F : Type*) [CommRing F] :
    (Fin 5 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) 0 0 (c 1) (c 3) 0 (c 2) (c 4) (2 * c 0)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL1_apply {F : Type*} [CommRing F] (c : Fin 5 → F) :
    paramL1 F c = mat3 (c 0) 0 0 (c 1) (c 3) 0 (c 2) (c 4) (2 * c 0) := rfl

private theorem hmem_L1 {F : Type*} [CommRing F] (c : Fin 5 → F) :
    paramL1 F c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F))).range := by
  rw [tableL1_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL1_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L1 {F : Type*} [CommRing F] (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F))).range) :
    paramL1 F (nilpCoord5 0 0 1 0 2 0 1 1 2 1 M) = M := by
  rw [tableL1_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, h01, _, _⟩
  rw [paramL1_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord5, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
  refine ⟨trivial, ?_, h02.symm, trivial, trivial, h12.symm, trivial, trivial, ?_⟩
  · linear_combination h01
  · linear_combination -h22

private theorem hleft_L1 {F : Type*} [CommRing F] (c : Fin 5 → F) :
    nilpCoord5 0 0 1 0 2 0 1 1 2 1 (paramL1 F c) = c := by
  ext i; fin_cases i <;> simp [nilpCoord5]

/-- Derivation Lie algebra of `L₁` over any field `F`: matrix realization, dimension `5`,
canonical basis `u, v, w, z, t`, ideal `I = F v ⊕ F w ⊕ F t` with `[v, t] = -w`, abelian
subalgebra `H = F u ⊕ F z`, and `D = I ⋊ H`. -/
theorem derivation_L1 (F : Type*) [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F))).range ↔
        ∃ a b c d e : F, M = mat3 a 0 0 b d 0 c e (2 * a)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL1 F))) = 5 ∧
    ∃ b : Module.Basis (Fin 5) F (derivationLieAlgebra F (StdLeibniz3 (tableL1 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 0) =
        mat3 1 0 0 0 0 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 1) =
        mat3 0 0 0 1 0 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 3) =
        mat3 0 0 0 0 1 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 4) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 1, b 4⁆ = -b 2 ∧
      ⁅b 0, b 3⁆ = 0 ∧
      ⁅b 0, b 1⁆ = -b 1 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 4⁆ = (2 : F) • b 4 ∧
      ⁅b 3, b 1⁆ = b 1 ∧
      ⁅b 3, b 4⁆ = -b 4 ∧
      ⁅b 3, b 2⁆ = 0 ∧
      ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL1 F))))
        (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL1 F)))),
        I.toSubmodule = Submodule.span F {b 1, b 2, b 4} ∧
        H.toSubmodule = Submodule.span F {b 0, b 3} ∧
        IsLieAbelian H ∧
        IsCompl I.toSubmodule H.toSubmodule ∧
        Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
          derivationLieAlgebra F (StdLeibniz3 (tableL1 F))) := by
  let b := derivationBasisOfParam (paramL1 F) (nilpCoord5 0 0 1 0 2 0 1 1 2 1)
    hmem_L1 hleft_L1 hright_L1
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 0) =
      mat3 1 0 0 0 0 0 0 0 2 := by
    rw [nilp_toMatrixHom_basis5]; simp
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 1) =
      mat3 0 0 0 1 0 0 0 0 0 := by
    rw [nilp_toMatrixHom_basis5]; simp
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0 := by
    rw [nilp_toMatrixHom_basis5]; simp
  have hb3 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 3) =
      mat3 0 0 0 0 1 0 0 0 0 := by
    rw [nilp_toMatrixHom_basis5]; simp
  have hb4 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL1 F)) (b 4) =
      mat3 0 0 0 0 0 0 0 1 0 := by
    rw [nilp_toMatrixHom_basis5]; simp
  have h14 : ⁅b 1, b 4⁆ = -b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb4, map_neg, hb2, mat3_lie, ← neg_one_smul F, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h24 : ⁅b 2, b 4⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb2, hb4, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h03 : ⁅b 0, b 3⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h01 : ⁅b 0, b 1⁆ = -b 1 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb0, hb1, map_neg, hb1, mat3_lie, ← neg_one_smul F, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h02 : ⁅b 0, b 2⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h04 : ⁅b 0, b 4⁆ = (2 : F) • b 4 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb4, map_smul, hb4, mat3_lie, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h31 : ⁅b 3, b 1⁆ = b 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb3, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h34 : ⁅b 3, b 4⁆ = -b 4 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb3, hb4, map_neg, hb4, mat3_lie, ← neg_one_smul F, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h32 : ⁅b 3, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb3, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hs : b '' ({(1 : Fin 5), 2, 4} : Set (Fin 5)) = {b 1, b 2, b 4} := by ext x; simp
  have ht : b '' ({(0 : Fin 5), 3} : Set (Fin 5)) = {b 0, b 3} := by ext x; simp
  have hI_mem : ∀ (i : Fin 5), ∀ y ∈ b '' ({(1 : Fin 5), 2, 4} : Set (Fin 5)),
      ⁅b i, y⁆ ∈ Submodule.span F (b '' ({(1 : Fin 5), 2, 4} : Set (Fin 5))) := by
    rw [hs]
    have hb1m : b 1 ∈ Submodule.span F ({b 1, b 2, b 4} : Set _) := Submodule.subset_span (by simp)
    have hb2m : b 2 ∈ Submodule.span F ({b 1, b 2, b 4} : Set _) := Submodule.subset_span (by simp)
    have hb4m : b 4 ∈ Submodule.span F ({b 1, b 2, b 4} : Set _) := Submodule.subset_span (by simp)
    intro i y hy
    rcases hy with rfl | rfl | rfl
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h01]; exact Submodule.neg_mem _ hb1m
      · simp
      · rw [← lie_skew, h12, neg_zero]; exact Submodule.zero_mem _
      · rw [h31]; exact hb1m
      · rw [← lie_skew, h14, neg_neg]; exact hb2m
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h02]; exact hb2m
      · rw [h12]; exact Submodule.zero_mem _
      · simp
      · rw [h32]; exact Submodule.zero_mem _
      · rw [← lie_skew, h24, neg_zero]; exact Submodule.zero_mem _
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h04]; exact Submodule.smul_mem _ _ hb4m
      · rw [h14]; exact Submodule.neg_mem _ hb2m
      · rw [h24]; exact Submodule.zero_mem _
      · rw [h34]; exact Submodule.neg_mem _ hb4m
      · simp
  have hH_mem : ∀ x ∈ b '' ({(0 : Fin 5), 3} : Set (Fin 5)),
      ∀ y ∈ b '' ({(0 : Fin 5), 3} : Set (Fin 5)),
      ⁅x, y⁆ ∈ Submodule.span F (b '' ({(0 : Fin 5), 3} : Set (Fin 5))) := by
    rw [ht]
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · rw [h03]; exact Submodule.zero_mem _
    · rw [← lie_skew, h03, neg_zero]; exact Submodule.zero_mem _
    · simp
  rcases semiDirect_of_basis_compl b isCompl_fin5_124_03 hI_mem hH_mem with
    ⟨hI_span, hH_span, hcompl, hsemi⟩
  let I := lieIdealOfSpan b (b '' ({(1 : Fin 5), 2, 4} : Set (Fin 5))) hI_mem
  let H := lieSubalgebraOfSpan (b '' ({(0 : Fin 5), 3} : Set (Fin 5))) hH_mem
  have hHab : IsLieAbelian H :=
    isLieAbelian_of_span H {b 0, b 3} (by rw [hH_span, ht])
      fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact lie_self _
        · exact h03
        · rw [← lie_skew, h03, neg_zero]
        · exact lie_self _
  refine ⟨nilpParam5_range_iff (paramL1 F) (nilpCoord5 0 0 1 0 2 0 1 1 2 1)
      (fun a b c d e ↦ mat3 a 0 0 b d 0 c e (2 * a))
      (fun a b c d e ↦ by simp) hmem_L1 hright_L1,
    finrank_derivation_eq_of_param (paramL1 F) (nilpCoord5 0 0 1 0 2 0 1 1 2 1)
      hmem_L1 hleft_L1 hright_L1,
    b, hb0, hb1, hb2, hb3, hb4, h14, h03, h01, h02, h04, h31, h34, h32,
    I, H, by rw [hI_span, hs], by rw [hH_span, ht], hHab, hcompl, hsemi⟩

private theorem nilp_basis4_bracket_13 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 T)))
    {x y : F}
    (hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 1) =
      mat3 0 x 0 1 y 0 0 0 y)
    (hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0)
    (hb3 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 3) =
      mat3 0 0 0 0 0 0 0 1 0) :
    ⁅b 1, b 3⁆ = -b 2 := by
  apply bracket_eq_of_toMatrixHom
  rw [hb1, hb3, map_neg, hb2, mat3_lie, ← neg_one_smul F, mat3_smul, mat3_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private def paramL3 (F : Type*) [CommRing F] (α : F) :
    (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) 0 0 (c 1) (c 0 + (1 + α) * c 1) 0 (c 2) (c 3) (2 * c 0 + (1 + α) * c 1)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL3_apply {F : Type*} [CommRing F] (α : F) (c : Fin 4 → F) :
    paramL3 F α c =
      mat3 (c 0) 0 0 (c 1) (c 0 + (1 + α) * c 1) 0 (c 2) (c 3) (2 * c 0 + (1 + α) * c 1) := rfl

private theorem hmem_L3 {F : Type*} [CommRing F] (α : F) (c : Fin 4 → F) :
    paramL3 F α c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α))).range := by
  rw [tableL3_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL3_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L3 {F : Type*} [Field F] (α : F) (hα1 : α ≠ -1)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α))).range) :
    paramL3 F α (nilpCoord4 0 0 1 0 2 0 2 1 M) = M := by
  rw [tableL3_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, _, h10, h11⟩
  have h1α : 1 + α ≠ 0 := fun h0 ↦ hα1 (eq_neg_of_add_eq_zero_right h0)
  have h01_0 : M 0 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -h11 : (1 + α) * M 0 1 = 0)).resolve_left h1α
  rw [paramL3_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord4, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
  refine ⟨trivial, h01_0.symm, h02.symm, trivial, ?_, h12.symm, trivial, trivial, ?_⟩
  · linear_combination -h22 + h10 + h01_0
  · linear_combination -h22

private theorem hleft_L3 {F : Type*} [CommRing F] (α : F) (c : Fin 4 → F) :
    nilpCoord4 0 0 1 0 2 0 2 1 (paramL3 F α c) = c := by
  ext i; fin_cases i <;> simp [nilpCoord4]

private theorem nilp_basis4_common_relations {F : Type*} [Field F] {T : LeibnizTable3 F}
    (param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F))
    (hmem : ∀ v : Fin 4 → F,
      param v ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ v : Fin 4 → F, coord (param v) = v)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (hp0 : param ![1, 0, 0, 0] = mat3 1 0 0 0 1 0 0 0 2)
    (hp2 : param ![0, 0, 1, 0] = mat3 0 0 0 0 0 0 1 0 0)
    (hp3 : param ![0, 0, 0, 1] = mat3 0 0 0 0 0 0 0 1 0) :
    let b := derivationBasisOfParam param coord hmem hleft hright
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) = mat3 1 0 0 0 1 0 0 0 2 ∧
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 2) = mat3 0 0 0 0 0 0 1 0 0 ∧
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 3) = mat3 0 0 0 0 0 0 0 1 0 ∧
    ⁅b 2, b 3⁆ = 0 ∧ ⁅b 0, b 2⁆ = b 2 ∧ ⁅b 0, b 3⁆ = b 3 := by
  intro b
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) =
      mat3 1 0 0 0 1 0 0 0 2 := (nilp_toMatrixHom_basis4_0 param coord hmem hleft hright).trans hp0
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0 := (nilp_toMatrixHom_basis4_2 param coord hmem hleft hright).trans hp2
  have hb3 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 3) =
      mat3 0 0 0 0 0 0 0 1 0 := (nilp_toMatrixHom_basis4_3 param coord hmem hleft hright).trans hp3
  refine ⟨hb0, hb2, hb3, ?_, ?_, ?_⟩
  · apply bracket_eq_of_toMatrixHom; rw [hb2, hb3, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · apply bracket_eq_of_toMatrixHom; rw [hb0, hb3, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **Theorem**: Derivation Lie algebra of `L₃(α)` (`α ≠ 0, -1`) over any
field `F`: matrix realization, dimension `4`, canonical basis `u, v, w, z`, and
`(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition. -/
theorem derivation_L3 {F : Type*} [Field F] (α : F) (_hα0 : α ≠ 0) (hα1 : α ≠ -1) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α))).range ↔
        ∃ a b c d : F,
          M = mat3 a 0 0 b (a + (1 + α) * b) 0 c d (2 * a + (1 + α) * b)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL3 α))) = 4 ∧
    ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL3 α))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α)) (b 1) =
        mat3 0 0 0 1 (1 + α) 0 0 0 (1 + α) ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = (1 + α) • b 2 ∧
      ⁅b 1, b 3⁆ = -b 2 ∧
      IsNilp4SemiDirectSplit b := by
  let b := derivationBasisOfParam (paramL3 F α) (nilpCoord4 0 0 1 0 2 0 2 1)
    (hmem_L3 α) (hleft_L3 α) (hright_L3 α hα1)
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL3 α)) (b 1) =
      mat3 0 0 0 1 (1 + α) 0 0 0 (1 + α) := by rw [nilp_toMatrixHom_basis4_1]; simp
  rcases nilp_basis4_common_relations (paramL3 F α) (nilpCoord4 0 0 1 0 2 0 2 1)
      (hmem_L3 α) (hleft_L3 α) (hright_L3 α hα1) (by simp) (by simp) (by simp) with
    ⟨hb0, hb2, hb3, h23, h02, h03⟩
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = (1 + α) • b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb2, map_smul, hb2, mat3_lie, mat3_smul, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h13 : ⁅b 1, b 3⁆ = -b 2 := nilp_basis4_bracket_13 b hb1 hb2 hb3
  have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  refine ⟨nilpParam4_range_iff (paramL3 F α) (nilpCoord4 0 0 1 0 2 0 2 1)
      (fun a b c d ↦ mat3 a 0 0 b (a + (1 + α) * b) 0 c d (2 * a + (1 + α) * b))
      (fun a b c d ↦ by simp) (hmem_L3 α) (hright_L3 α hα1),
    finrank_derivation_eq_of_param (paramL3 F α) (nilpCoord4 0 0 1 0 2 0 2 1)
      (hmem_L3 α) (hleft_L3 α) (hright_L3 α hα1),
    b, hb0, hb1, hb2, hb3, h02, h03, h12, h13,
    isNilp4SemiDirectSplit_of_basis4 b h01 h23
      (by rw [h02]; exact hb2m) (by rw [h03]; exact hb3m)
      (by rw [h12]; exact Submodule.smul_mem _ _ hb2m)
      (by rw [h13]; exact Submodule.neg_mem _ hb2m)⟩

/-- Derivation Lie algebra of `L₂` over any field `F`: matrix realization, dimension `4`,
canonical basis `u, v, w, z`, and `(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition. -/
theorem derivation_L2 (F : Type*) [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F))).range ↔
        ∃ a b c d : F, M = mat3 a 0 0 b (a + b) 0 c d (2 * a + b)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL2 F))) = 4 ∧
    ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL2 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F)) (b 1) =
        mat3 0 0 0 1 1 0 0 0 1 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = b 2 ∧
      ⁅b 1, b 3⁆ = -b 2 ∧
      IsNilp4SemiDirectSplit b := by
  have hmem : ∀ c : Fin 4 → F,
      paramL3 F 0 c ∈
        (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F))).range := by
    intro c
    rw [tableL2_def, mem_range_toMatrixHom_nilpTable_iff]
    simp only [paramL3_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_22]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F))).range,
      paramL3 F 0 (nilpCoord4 0 0 1 0 2 0 2 1 M) = M := by
    intro M hM
    rw [tableL2_def, mem_range_toMatrixHom_nilpTable_iff] at hM
    rcases hM with ⟨h02, h12, h22, h01, h10, _⟩
    have h01_0 : M 0 1 = 0 := by linear_combination -h10
    rw [paramL3_apply, nilpMat3_eq_iff_entries]
    simp only [nilpCoord4, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
    refine ⟨trivial, h01_0.symm, h02.symm, trivial, ?_, h12.symm, trivial, trivial, ?_⟩
    · linear_combination -h22 + h01 + h01_0
    · linear_combination -h22
  let b := derivationBasisOfParam (paramL3 F 0) (nilpCoord4 0 0 1 0 2 0 2 1)
    hmem (hleft_L3 0) hright
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL2 F)) (b 1) =
      mat3 0 0 0 1 1 0 0 0 1 := by rw [nilp_toMatrixHom_basis4_1]; simp
  rcases nilp_basis4_common_relations (paramL3 F 0) (nilpCoord4 0 0 1 0 2 0 2 1)
      hmem (hleft_L3 0) hright (by simp) (by simp) (by simp) with
    ⟨hb0, hb2, hb3, h23, h02, h03⟩
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = b 2 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h13 : ⁅b 1, b 3⁆ = -b 2 := nilp_basis4_bracket_13 b hb1 hb2 hb3
  have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  refine ⟨nilpParam4_range_iff (paramL3 F 0) (nilpCoord4 0 0 1 0 2 0 2 1)
      (fun a b c d ↦ mat3 a 0 0 b (a + b) 0 c d (2 * a + b))
      (fun a b c d ↦ by simp) hmem hright,
    finrank_derivation_eq_of_param (paramL3 F 0) (nilpCoord4 0 0 1 0 2 0 2 1)
      hmem (hleft_L3 0) hright,
    b, hb0, hb1, hb2, hb3, h02, h03, h12, h13,
    isNilp4SemiDirectSplit_of_basis4 b h01 h23
      (by rw [h02]; exact hb2m) (by rw [h03]; exact hb3m)
      (by rw [h12]; exact hb2m) (by rw [h13]; exact Submodule.neg_mem _ hb2m)⟩

/-- Derivation Lie algebra invariants of the alternate presentation `tableL2Alt F`, transported
along `derivationEquivL2Alt`. -/
theorem derivation_L2Alt (F : Type*) [Field F] :
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL2Alt F))) = 4 ∧
    Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL2Alt F)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL2 F))) :=
  ⟨(derivationEquivL2Alt F).toLinearEquiv.finrank_eq.trans (derivation_L2 F).2.1,
    ⟨derivationEquivL2Alt F⟩⟩

private def paramL6 (F : Type*) [CommRing F] (δ : F) :
    (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) (-δ * c 1) 0 (c 1) (c 0 + c 1) 0 (c 2) (c 3) (2 * c 0 + c 1)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL6_apply {F : Type*} [CommRing F] (δ : F) (c : Fin 4 → F) :
    paramL6 F δ c = mat3 (c 0) (-δ * c 1) 0 (c 1) (c 0 + c 1) 0 (c 2) (c 3) (2 * c 0 + c 1) := rfl

private theorem hmem_L6 {F : Type*} [CommRing F] (δ : F) (c : Fin 4 → F) :
    paramL6 F δ c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ))).range := by
  rw [tableL6_def, mem_range_toMatrixHom_nilpTable_iff]
  simp only [paramL6_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_22]
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem hright_L6 {F : Type*} [CommRing F] (δ : F) (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ))).range) :
    paramL6 F δ (nilpCoord4 0 0 1 0 2 0 2 1 M) = M := by
  rw [tableL6_def, mem_range_toMatrixHom_nilpTable_iff] at hM
  rcases hM with ⟨h02, h12, h22, h01, h10, _⟩
  rw [paramL6_apply, nilpMat3_eq_iff_entries]
  simp only [nilpCoord4, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
  refine ⟨trivial, ?_, h02.symm, trivial, ?_, h12.symm, trivial, trivial, ?_⟩
  · linear_combination h10
  · linear_combination -h22 + h01 - h10
  · linear_combination -h22

private theorem hleft_L6 {F : Type*} [CommRing F] (δ : F) (c : Fin 4 → F) :
    nilpCoord4 0 0 1 0 2 0 2 1 (paramL6 F δ c) = c := by
  ext i; fin_cases i <;> simp [nilpCoord4]

/-- **Theorem**: Derivation Lie algebra of `L₆(δ)` over any field `F` in
every characteristic: matrix realization, dimension `4`, canonical basis `u, v, w, z`, and
`(F w ⊕ F z) ⋊ (F u ⊕ F v)` decomposition. -/
theorem derivation_L6 {F : Type*} [Field F] (δ : F) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ))).range ↔
        ∃ a b c d : F, M = mat3 a (-δ * b) 0 b (a + b) 0 c d (2 * a + b)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL6 δ))) = 4 ∧
    ∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL6 δ))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ)) (b 0) =
        mat3 1 0 0 0 1 0 0 0 2 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ)) (b 1) =
        mat3 0 (-δ) 0 1 1 0 0 0 1 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ)) (b 3) =
        mat3 0 0 0 0 0 0 0 1 0 ∧
      ⁅b 0, b 2⁆ = b 2 ∧
      ⁅b 0, b 3⁆ = b 3 ∧
      ⁅b 1, b 2⁆ = b 2 + δ • b 3 ∧
      ⁅b 1, b 3⁆ = -b 2 ∧
      IsNilp4SemiDirectSplit b := by
  let b := derivationBasisOfParam (paramL6 F δ) (nilpCoord4 0 0 1 0 2 0 2 1)
    (hmem_L6 δ) (hleft_L6 δ) (hright_L6 δ)
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL6 δ)) (b 1) =
      mat3 0 (-δ) 0 1 1 0 0 0 1 := by rw [nilp_toMatrixHom_basis4_1]; simp
  rcases nilp_basis4_common_relations (paramL6 F δ) (nilpCoord4 0 0 1 0 2 0 2 1)
      (hmem_L6 δ) (hleft_L6 δ) (hright_L6 δ) (by simp) (by simp) (by simp) with
    ⟨hb0, hb2, hb3, h23, h02, h03⟩
  have h01 : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12 : ⁅b 1, b 2⁆ = b 2 + δ • b 3 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb1, hb2, map_add, map_smul, hb2, hb3, mat3_lie, mat3_smul, mat3_add, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h13 : ⁅b 1, b 3⁆ = -b 2 := nilp_basis4_bracket_13 b hb1 hb2 hb3
  have hb2m : b 2 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  have hb3m : b 3 ∈ Submodule.span F ({b 2, b 3} : Set _) := Submodule.subset_span (by simp)
  refine ⟨nilpParam4_range_iff (paramL6 F δ) (nilpCoord4 0 0 1 0 2 0 2 1)
      (fun a b c d ↦ mat3 a (-δ * b) 0 b (a + b) 0 c d (2 * a + b))
      (fun a b c d ↦ by simp) (hmem_L6 δ) (hright_L6 δ),
    finrank_derivation_eq_of_param (paramL6 F δ) (nilpCoord4 0 0 1 0 2 0 2 1)
      (hmem_L6 δ) (hleft_L6 δ) (hright_L6 δ),
    b, hb0, hb1, hb2, hb3, h02, h03, h12, h13,
    isNilp4SemiDirectSplit_of_basis4 b h01 h23
      (by rw [h02]; exact hb2m) (by rw [h03]; exact hb3m)
      (by rw [h12]; exact Submodule.add_mem _ hb2m (Submodule.smul_mem _ _ hb3m))
      (by rw [h13]; exact Submodule.neg_mem _ hb2m)⟩

end NilpCharacteristicFree

end Papers.arxiv_2609_24323.Leibniz3D
