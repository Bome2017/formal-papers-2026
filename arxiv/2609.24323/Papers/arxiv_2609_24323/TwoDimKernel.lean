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
# Derivation Lie Algebras of 3D Leibniz Algebras with Two-Dimensional Kernel

This module establishes the alternate presentation equivalences from `\label{rem:basis}` for
`L₁₃`, `L₁₄(1)`, and `L₁₅`, and computes the derivation Lie algebras `derivationLieAlgebra F L`,
their dimensions, canonical parameter bases, Lie brackets, and structural decompositions for all
five three-dimensional non-Lie left Leibniz types with two-dimensional Leibniz kernel (`L₁₂`,
`L₁₃`, `L₁₄(ρ)`, `L₁₅`, and `L₁₆(β, γ)`) over an arbitrary field `F`.

## Main declarations

- `Leibniz3D.IsAbelian2DDeriv`, `Leibniz3D.IsAff2PlusCenterSplit`: canonical structural predicates
  for 2D abelian derivation algebras `F u ⊕ F v` and 3D `(F x ⋊ F y) ⊕ F z` splits.
- `Leibniz3D.equivStdOfTriple`, `Leibniz3D.tableL13Alt`, `Leibniz3D.equivL13Alt`,
  `Leibniz3D.derivationEquivL13Alt`, `Leibniz3D.tableL14OneAlt`, `Leibniz3D.equivL14OneAlt`,
  `Leibniz3D.derivationEquivL14OneAlt`, `Leibniz3D.tableL15Alt`, `Leibniz3D.equivL15Alt`,
  `Leibniz3D.derivationEquivL15Alt`: alternate basis presentations of `L₁₃`, `L₁₄(1)`, and `L₁₅`
  and their induced derivation Lie algebra isomorphisms.
- `Leibniz3D.derivation_L12`, `Leibniz3D.derivation_L13`: derivation Lie algebra matrix forms,
  dimensions, basis brackets, and `(F v ⊕ F w) ⋊ F u` / `F u ⊕ F v` decompositions for `L₁₂`
  and `L₁₃`.
- `Leibniz3D.gl2EquivDerivationL14One`, `Leibniz3D.derivation_L14_ne_one`,
  `Leibniz3D.derivation_L14_one`, `Leibniz3D.derivation_L14`: derivation Lie algebra dichotomy
  for `L₁₄(ρ)` (`ρ ≠ 0`), yielding a 2D abelian algebra when `ρ ≠ 1` and `gl₂(F) ≃ₗ⁅F⁆ Der(L)`
  when `ρ = 1`.
- `Leibniz3D.derivation_L15_char_ne_two`, `Leibniz3D.derivation_L15_char_two`,
  `Leibniz3D.derivation_L15`: derivation Lie algebra dichotomy for `L₁₅`, yielding a 2D abelian
  algebra when `ringChar F ≠ 2` and `(F v ⋊ F u) ⊕ F (v + w)` when `ringChar F = 2`.
- `Leibniz3D.derivation_L16_regular`, `Leibniz3D.derivation_L16_char_two_zero`,
  `Leibniz3D.derivation_L16`: derivation Lie algebra dichotomy for `L₁₆(β, γ)` with
  `X^2 - C γ * X - C β` irreducible.
- `Leibniz3D.derivation_L13Alt`, `Leibniz3D.derivation_L14OneAlt`,
  `Leibniz3D.derivation_L15Alt`: transported derivation invariants for `\label{rem:basis}`.

## Source correspondence

- `derivation_algebras_3d_leibniz.tex`, `\label{rem:basis}`:
  `Leibniz3D.equivStdOfTriple`, `Leibniz3D.tableL13Alt`, `Leibniz3D.equivL13Alt`,
  `Leibniz3D.derivationEquivL13Alt`, `Leibniz3D.tableL14OneAlt`, `Leibniz3D.equivL14OneAlt`,
  `Leibniz3D.derivationEquivL14OneAlt`, `Leibniz3D.tableL15Alt`, `Leibniz3D.equivL15Alt`,
  `Leibniz3D.derivationEquivL15Alt`.
- `derivation_algebras_3d_leibniz.tex`, Section 5 and
  `\label{tab:summary}` (`L₁₂`–`L₁₆(β, γ)`): `Leibniz3D.IsAbelian2DDeriv`,
  `Leibniz3D.IsAff2PlusCenterSplit`, `Leibniz3D.derivation_L12`, `Leibniz3D.derivation_L13`,
  `Leibniz3D.derivation_L13Alt`, `Leibniz3D.derivation_L14OneAlt`, `Leibniz3D.derivation_L15Alt`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L14}`:
  `Leibniz3D.gl2EquivDerivationL14One`, `Leibniz3D.derivation_L14_ne_one`,
  `Leibniz3D.derivation_L14_one`, `Leibniz3D.derivation_L14`.
- `derivation_algebras_3d_leibniz.tex`, `\label{thm:L16}`:
  `Leibniz3D.derivation_L16_regular`, `Leibniz3D.derivation_L16_char_two_zero`,
  `Leibniz3D.derivation_L16`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24323.Leibniz3D

open LeftLeibnizAlgebra

/-! ### Private matrix, basis-change, and splitting helpers -/

section PrivateHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

@[simp] private theorem vec2_0 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
@[simp] private theorem vec2_1 {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl
@[simp] private theorem vec3_0 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
@[simp] private theorem vec3_1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] private theorem vec3_2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private theorem mat3_eq_iff_entries {R : Type*} (M : Matrix (Fin 3) (Fin 3) R)
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 = M ↔
      a00 = M 0 0 ∧ a01 = M 0 1 ∧ a02 = M 0 2 ∧
      a10 = M 1 0 ∧ a11 = M 1 1 ∧ a12 = M 1 2 ∧
      a20 = M 2 0 ∧ a21 = M 2 1 ∧ a22 = M 2 2 := by
  conv_lhs => rw [← mat3_eta M]
  exact mat3_eq_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private def mat3Param {F : Type*} [CommRing F] {k : ℕ}
    (f00 f01 f02 f10 f11 f12 f20 f21 f22 : (Fin k → F) →ₗ[F] F) :
    (Fin k → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (f00 c) (f01 c) (f02 c) (f10 c) (f11 c) (f12 c) (f20 c) (f21 c) (f22 c)
  map_add' c d := by simp only [map_add]; rw [mat3_add]
  map_smul' r c := by simp only [map_smul, RingHom.id_apply]; rw [mat3_smul]

@[simp] private theorem mat3Param_apply {F : Type*} [CommRing F] {k : ℕ}
    (f00 f01 f02 f10 f11 f12 f20 f21 f22 : (Fin k → F) →ₗ[F] F) (c : Fin k → F) :
    mat3Param f00 f01 f02 f10 f11 f12 f20 f21 f22 c =
      mat3 (f00 c) (f01 c) (f02 c) (f10 c) (f11 c) (f12 c) (f20 c) (f21 c) (f22 c) := rfl

private def mat3Coord2 {F : Type*} [CommRing F] (i0 j0 i1 j1 : Fin 3) :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) :=
  LinearMap.pi ![mat3EntryHom i0 j0, mat3EntryHom i1 j1]

private def mat3Coord3 {F : Type*} [CommRing F] (i0 j0 i1 j1 i2 j2 : Fin 3) :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F) :=
  LinearMap.pi ![mat3EntryHom i0 j0, mat3EntryHom i1 j1, mat3EntryHom i2 j2]

private def mat3Coord4 {F : Type*} [CommRing F] (i0 j0 i1 j1 i2 j2 i3 j3 : Fin 3) :
    Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F) :=
  LinearMap.pi
    ![mat3EntryHom i0 j0, mat3EntryHom i1 j1, mat3EntryHom i2 j2, mat3EntryHom i3 j3]

private theorem piSingle2_zero {F : Type*} [CommRing F] :
    (Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F) = ![1, 0] := by ext i; fin_cases i <;> simp
private theorem piSingle2_one {F : Type*} [CommRing F] :
    (Pi.single (1 : Fin 2) (1 : F) : Fin 2 → F) = ![0, 1] := by ext i; fin_cases i <;> simp
private theorem piSingle3_zero {F : Type*} [CommRing F] :
    (Pi.single (0 : Fin 3) (1 : F) : Fin 3 → F) = ![1, 0, 0] := by ext i; fin_cases i <;> simp
private theorem piSingle3_one {F : Type*} [CommRing F] :
    (Pi.single (1 : Fin 3) (1 : F) : Fin 3 → F) = ![0, 1, 0] := by ext i; fin_cases i <;> simp
private theorem piSingle3_two {F : Type*} [CommRing F] :
    (Pi.single (2 : Fin 3) (1 : F) : Fin 3 → F) = ![0, 0, 1] := by ext i; fin_cases i <;> simp
private theorem piSingle4_val {F : Type*} [CommRing F] (i : Fin 4) :
    (Pi.single i (1 : F) : Fin 4 → F) = fun j ↦ if i = j then 1 else 0 := by
  ext j; simp [Pi.single_apply, eq_comm]

private noncomputable def param3Basis {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F))
    (hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin 3 → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 T)) :=
  derivationBasisOfParam param coord hmem hleft hright

private theorem toMatrixHom_param3Basis_zero {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F))
    (hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin 3 → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (param3Basis param coord hmem hleft hright 0) = param ![1, 0, 0] := by
  rw [param3Basis, toMatrixHom_derivationBasisOfParam, piSingle3_zero]

private theorem toMatrixHom_param3Basis_one {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F))
    (hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin 3 → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (param3Basis param coord hmem hleft hright 1) = param ![0, 1, 0] := by
  rw [param3Basis, toMatrixHom_derivationBasisOfParam, piSingle3_one]

private theorem toMatrixHom_param3Basis_two {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F))
    (hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin 3 → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)
      (param3Basis param coord hmem hleft hright 2) = param ![0, 0, 1] := by
  rw [param3Basis, toMatrixHom_derivationBasisOfParam, piSingle3_two]

private theorem param3_range_iff {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F))
    (f : F → F → F → Matrix (Fin 3) (Fin 3) F)
    (hf : ∀ x y z : F, param ![x, y, z] = f x y z)
    (hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
      ∃ x y z : F, M = f x y z := by
  rw [derivationLieAlgebra_mem_range_iff_of_param param coord hmem hright]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, c 2, ?_⟩,
    fun ⟨x, y, z, hc⟩ ↦ ⟨![x, y, z], hc.trans (hf x y z).symm⟩⟩
  rw [hc, ← hf (c 0) (c 1) (c 2)]; congr 1; ext i; fin_cases i <;> rfl

/-- Statement that `Der(StdLeibniz3 T)` is 2-dimensional abelian with basis matrices `A₀, A₁` and
parameterized matrix range `f`. -/
def IsAbelian2DDeriv {F : Type*} [CommRing F] (T : LeibnizTable3 F)
    (f : F → F → Matrix (Fin 3) (Fin 3) F) (A₀ A₁ : Matrix (Fin 3) (Fin 3) F) : Prop :=
  (∀ M : Matrix (Fin 3) (Fin 3) F,
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
      ∃ a b : F, M = f a b) ∧
  Module.finrank F (derivationLieAlgebra F (StdLeibniz3 T)) = 2 ∧
  ∃ b : Module.Basis (Fin 2) F (derivationLieAlgebra F (StdLeibniz3 T)),
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) = A₀ ∧
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 1) = A₁ ∧
    ⁅b 0, b 1⁆ = 0 ∧
    IsLieAbelian (derivationLieAlgebra F (StdLeibniz3 T)) ∧
    ∃ I₀ I₁ : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 T)),
      I₀.toSubmodule = Submodule.span F {b 0} ∧
      I₁.toSubmodule = Submodule.span F {b 1} ∧
      IsLieAbelian I₀ ∧ IsLieAbelian I₁ ∧
      IsCompl I₀.toSubmodule I₁.toSubmodule ∧
      Nonempty (derivationLieAlgebra F (StdLeibniz3 T) ≃ₗ⁅F⁆ ↥I₀ × ↥I₁)

theorem isAbelian2DDeriv_def {F : Type*} [CommRing F] (T : LeibnizTable3 F)
    (f : F → F → Matrix (Fin 3) (Fin 3) F) (A₀ A₁ : Matrix (Fin 3) (Fin 3) F) :
    IsAbelian2DDeriv T f A₀ A₁ ↔
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
          ∃ a b : F, M = f a b) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 T)) = 2 ∧
      ∃ b : Module.Basis (Fin 2) F (derivationLieAlgebra F (StdLeibniz3 T)),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) = A₀ ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 1) = A₁ ∧
        ⁅b 0, b 1⁆ = 0 ∧
        IsLieAbelian (derivationLieAlgebra F (StdLeibniz3 T)) ∧
        ∃ I₀ I₁ : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 T)),
          I₀.toSubmodule = Submodule.span F {b 0} ∧
          I₁.toSubmodule = Submodule.span F {b 1} ∧
          IsLieAbelian I₀ ∧ IsLieAbelian I₁ ∧
          IsCompl I₀.toSubmodule I₁.toSubmodule ∧
          Nonempty (derivationLieAlgebra F (StdLeibniz3 T) ≃ₗ⁅F⁆ ↥I₀ × ↥I₁) :=
  Iff.rfl

/-- Statement that a 3D Lie algebra `D` with basis vectors `x, y` and central vector `z` splits as
`D ≃ₗ⁅F⁆ (F x ⋊ F y) × F z`. -/
def IsAff2PlusCenterSplit {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (x y z : D) : Prop :=
  z ∈ LieAlgebra.center F D ∧
  ∃ (I₁ J : LieIdeal F D),
    I₁.toSubmodule = Submodule.span F {x, y} ∧
    J.toSubmodule = Submodule.span F {z} ∧
    J ≤ LieAlgebra.center F D ∧
    IsCompl I₁.toSubmodule J.toSubmodule ∧
    Nonempty (D ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
    ∃ (hxI : x ∈ I₁) (hyI : y ∈ I₁)
      (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
      K₁.toSubmodule = Submodule.span F {(⟨x, hxI⟩ : ↥I₁)} ∧
      K₂.toSubmodule = Submodule.span F {(⟨y, hyI⟩ : ↥I₁)} ∧
      IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
      IsCompl K₁.toSubmodule K₂.toSubmodule ∧
      Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁)

theorem isAff2PlusCenterSplit_def {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (x y z : D) :
    IsAff2PlusCenterSplit (F := F) x y z ↔
      z ∈ LieAlgebra.center F D ∧
      ∃ (I₁ J : LieIdeal F D),
        I₁.toSubmodule = Submodule.span F {x, y} ∧
        J.toSubmodule = Submodule.span F {z} ∧
        J ≤ LieAlgebra.center F D ∧
        IsCompl I₁.toSubmodule J.toSubmodule ∧
        Nonempty (D ≃ₗ⁅F⁆ ↥I₁ × ↥J) ∧
        ∃ (hxI : x ∈ I₁) (hyI : y ∈ I₁)
          (K₁ : LieIdeal F ↥I₁) (K₂ : LieSubalgebra F ↥I₁),
          K₁.toSubmodule = Submodule.span F {(⟨x, hxI⟩ : ↥I₁)} ∧
          K₂.toSubmodule = Submodule.span F {(⟨y, hyI⟩ : ↥I₁)} ∧
          IsLieAbelian K₁ ∧ IsLieAbelian K₂ ∧
          IsCompl K₁.toSubmodule K₂.toSubmodule ∧
          Nonempty ((↥K₁ ⋊⁅(LieIdeal.ad K₁).comp K₂.incl⁆ ↥K₂) ≃ₗ⁅F⁆ ↥I₁) :=
  Iff.rfl

private theorem abelian2DOfParam {F : Type*} [Field F] {T : LeibnizTable3 F}
    (param : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F))
    (hmem : ∀ c : Fin 2 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range)
    (hleft : ∀ c : Fin 2 → F, coord (param c) = c)
    (hright : ∀ M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range,
      param (coord M) = M)
    (hcomm : ⁅param ![1, 0], param ![0, 1]⁆ = 0) :
    IsAbelian2DDeriv T (fun a b ↦ param ![a, b]) (param ![1, 0]) (param ![0, 1]) := by
  have hrange : ∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T)).range ↔
        ∃ a b : F, M = param ![a, b] := by
    intro M; rw [derivationLieAlgebra_mem_range_iff_of_param param coord hmem hright]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, ?_⟩, fun ⟨a, b, hc⟩ ↦ ⟨![a, b], hc⟩⟩
    rw [hc]; congr 1; ext i; fin_cases i <;> rfl
  let b := derivationBasisOfParam param coord hmem hleft hright
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 0) = param ![1, 0] := by
    rw [toMatrixHom_derivationBasisOfParam, piSingle2_zero]
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis T) (b 1) = param ![0, 1] := by
    rw [toMatrixHom_derivationBasisOfParam, piSingle2_one]
  have hbr : ⁅b 0, b 1⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, map_zero, hcomm]
  exact ⟨hrange, finrank_derivation_eq_of_param param coord hmem hleft hright, b, hb0, hb1, hbr,
    isLieAbelian_and_prod_of_basis2 b hbr⟩

private theorem aff2PlusCenter_of_triple_eq {F D : Type*} [CommRing F] [LieRing D] [LieAlgebra F D]
    (b' : Module.Basis (Fin 3) F D) (x y z : D)
    (hx : b' 0 = x) (hy : b' 1 = y) (hz : b' 2 = z)
    (h10 : ⁅y, x⁆ = x) (h02 : ⁅x, z⁆ = 0) (h12 : ⁅y, z⁆ = 0) :
    IsAff2PlusCenterSplit (F := F) x y z := by
  have h10' : ⁅b' 1, b' 0⁆ = b' 0 := by rw [hx, hy, h10]
  have h02' : ⁅b' 0, b' 2⁆ = 0 := by rw [hx, hz, h02]
  have h12' : ⁅b' 1, b' 2⁆ = 0 := by rw [hy, hz, h12]
  rcases aff2PlusCenter_of_basis3 b' h10' h02' h12' with
    ⟨hzC, I₁, J, hI₁, hJ, hJle, hcompl, hprod, hb0I, hb1I, K₁, K₂, hK₁, hK₂,
      hK₁ab, hK₂ab, hKcompl, hKsemi⟩
  have hxI : x ∈ I₁ := hx ▸ hb0I
  have hyI : y ∈ I₁ := hy ▸ hb1I
  have hsub1 : (⟨b' 0, hb0I⟩ : ↥I₁) = ⟨x, hxI⟩ := Subtype.ext hx
  have hsub2 : (⟨b' 1, hb1I⟩ : ↥I₁) = ⟨y, hyI⟩ := Subtype.ext hy
  exact ⟨hz ▸ hzC, I₁, J, by rwa [hx, hy] at hI₁, by rwa [hz] at hJ, hJle, hcompl, hprod,
    hxI, hyI, K₁, K₂, by rwa [hsub1] at hK₁, by rwa [hsub2] at hK₂, hK₁ab, hK₂ab, hKcompl,
    hKsemi⟩

private theorem aff2PlusCenter_shift_of_basis3 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 T)))
    (h01 : ⁅b 0, b 1⁆ = b 1) (h1z : ⁅b 1, b 1 + b 2⁆ = 0) (h0z : ⁅b 0, b 1 + b 2⁆ = 0) :
    IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 1 + b 2) := by
  have hunit : IsUnit (mat3 (0 : F) 1 0 1 0 1 0 0 1).det := by
    rw [mat3_det]
    have hd : (0 : F) * 0 * 1 - 0 * 1 * 0 - 1 * 1 * 1 + 1 * 1 * 0 + 0 * 1 * 0 - 0 * 0 * 0 = -1 := by
      ring
    rw [hd]; exact isUnit_one.neg
  have hp0 : b 1 = (mat3 (0 : F) 1 0 1 0 1 0 0 1) 0 0 • b 0 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 1 0 • b 1 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 2 0 • b 2 := by rw [mat3_00, mat3_10, mat3_20]; module
  have hp1 : b 0 = (mat3 (0 : F) 1 0 1 0 1 0 0 1) 0 1 • b 0 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 1 1 • b 1 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 2 1 • b 2 := by rw [mat3_01, mat3_11, mat3_21]; module
  have hp2 : b 1 + b 2 = (mat3 (0 : F) 1 0 1 0 1 0 0 1) 0 2 • b 0 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 1 2 • b 1 +
      (mat3 (0 : F) 1 0 1 0 1 0 0 1) 2 2 • b 2 := by rw [mat3_02, mat3_12, mat3_22]; module
  exact aff2PlusCenter_of_triple_eq
    (basisOfTriple b (b 1) (b 0) (b 1 + b 2) (mat3 0 1 0 1 0 1 0 0 1) hunit hp0 hp1 hp2)
    (b 1) (b 0) (b 1 + b 2)
    (basisOfTriple_zero _ _ _ _ _ _ _ _ _)
    (basisOfTriple_one _ _ _ _ _ _ _ _ _)
    (basisOfTriple_two _ _ _ _ _ _ _ _ _)
    h01 h1z h0z

private theorem aff2PlusCenter_swap_of_basis3 {F : Type*} [CommRing F] {T : LeibnizTable3 F}
    (b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 T)))
    (h01 : ⁅b 0, b 1⁆ = b 1) (h12 : ⁅b 1, b 2⁆ = 0) (h02 : ⁅b 0, b 2⁆ = 0) :
    IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 2) :=
  aff2PlusCenter_of_triple_eq (basisReorder3 b (Equiv.swap 0 1)) (b 1) (b 0) (b 2)
    (basisReorder3_apply b (Equiv.swap 0 1) 0)
    (basisReorder3_apply b (Equiv.swap 0 1) 1)
    (basisReorder3_apply b (Equiv.swap 0 1) 2)
    h01 h12 h02

private theorem transport_abelian_deriv {F D₁ D₂ : Type*} [Field F]
    [LieRing D₁] [LieAlgebra F D₁] [LieRing D₂] [LieAlgebra F D₂]
    (e : D₁ ≃ₗ⁅F⁆ D₂) (hdim : Module.finrank F D₂ = 2) (hab : IsLieAbelian D₂) :
    Module.finrank F D₁ = 2 ∧ IsLieAbelian D₁ ∧ Nonempty (D₁ ≃ₗ⁅F⁆ D₂) :=
  ⟨e.toLinearEquiv.finrank_eq.trans hdim,
    ⟨fun x y ↦ e.injective (by rw [LieHom.map_lie, trivial_lie_zero, map_zero])⟩, ⟨e⟩⟩

end PrivateHelpers

/-! ### Alternate presentations -/

section AlternatePresentations

/-- Coordinate criterion for a `basisOfTriple` on `StdLeibniz3 T` to satisfy the structure
constants of `T'`. -/
theorem basisOfTriple_std_match {F : Type*} [CommRing F]
    {T T' : LeibnizTable3 F} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F)
    (hunit : IsUnit (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det)
    (hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 p i *
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q j * T.table p q k) =
      ∑ m : Fin 3, T'.table i j m * mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 k m)
    (i j : Fin 3) :
    let e := StdLeibniz3.stdBasis T
    let b := basisOfTriple e
      (a00 • e 0 + a10 • e 1 + a20 • e 2)
      (a01 • e 0 + a11 • e 1 + a21 • e 2)
      (a02 • e 0 + a12 • e 1 + a22 • e 2)
      (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) hunit
      (by rw [mat3_00, mat3_10, mat3_20])
      (by rw [mat3_01, mat3_11, mat3_21])
      (by rw [mat3_02, mat3_12, mat3_22])
    ⁅b i, b j⁆ = ∑ k : Fin 3, T'.table i j k • b k := by
  intro e b
  have h0 : b 0 = a00 • e 0 + a10 • e 1 + a20 • e 2 := basisOfTriple_zero _ _ _ _ _ _ _ _ _
  have h1 : b 1 = a01 • e 0 + a11 • e 1 + a21 • e 2 := basisOfTriple_one _ _ _ _ _ _ _ _ _
  have h2 : b 2 = a02 • e 0 + a12 • e 1 + a22 • e 2 := basisOfTriple_two _ _ _ _ _ _ _ _ _
  have hcoords : ∀ p q : Fin 3,
      (b p).coords q = (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) q p := fun p q ↦ by
    fin_cases p
    · change (b 0).coords q = mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q 0
      rw [h0]; fin_cases q <;> simp [e]
    · change (b 1).coords q = mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q 1
      rw [h1]; fin_cases q <;> simp [e]
    · change (b 2).coords q = mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q 2
      rw [h2]; fin_cases q <;> simp [e]
  ext k
  rw [StdLeibniz3.lie_coords, StdLeibniz3.sum_coords]
  simpa only [hcoords, StdLeibniz3.smul_coords, Pi.smul_apply, smul_eq_mul] using hc i j k

/-- Construct a `LeibnizEquiv` between two `StdLeibniz3` algebras from a column change-of-basis
matrix whose determinant is a unit. -/
noncomputable def equivStdOfTriple {F : Type*} [CommRing F]
    (T T' : LeibnizTable3 F) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F)
    (hunit : IsUnit (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det)
    (hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 p i *
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q j * T.table p q k) =
      ∑ m : Fin 3, T'.table i j m * mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 k m) :
    LeibnizEquiv F (StdLeibniz3 T) (StdLeibniz3 T') :=
  let e := StdLeibniz3.stdBasis T
  let b := basisOfTriple e
    (a00 • e 0 + a10 • e 1 + a20 • e 2)
    (a01 • e 0 + a11 • e 1 + a21 • e 2)
    (a02 • e 0 + a12 • e 1 + a22 • e 2)
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) hunit
    (by rw [mat3_00, mat3_10, mat3_20])
    (by rw [mat3_01, mat3_11, mat3_21])
    (by rw [mat3_02, mat3_12, mat3_22])
  StdLeibniz3.equivOfBasis b T'
    (basisOfTriple_std_match a00 a01 a02 a10 a11 a12 a20 a21 a22 hunit hc)

private theorem equivStdOfTriple_apply_basis {F : Type*} [CommRing F]
    (T T' : LeibnizTable3 F) (a00 a01 a02 a10 a11 a12 a20 a21 a22 : F)
    (hunit : IsUnit (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22).det)
    (hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 p i *
        mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 q j * T.table p q k) =
      ∑ m : Fin 3, T'.table i j m * mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 k m) :
    let e := StdLeibniz3.stdBasis T
    equivStdOfTriple T T' a00 a01 a02 a10 a11 a12 a20 a21 a22 hunit hc
      (a00 • e 0 + a10 • e 1 + a20 • e 2) = StdLeibniz3.stdBasis T' 0 ∧
    equivStdOfTriple T T' a00 a01 a02 a10 a11 a12 a20 a21 a22 hunit hc
      (a01 • e 0 + a11 • e 1 + a21 • e 2) = StdLeibniz3.stdBasis T' 1 ∧
    equivStdOfTriple T T' a00 a01 a02 a10 a11 a12 a20 a21 a22 hunit hc
      (a02 • e 0 + a12 • e 1 + a22 • e 2) = StdLeibniz3.stdBasis T' 2 := by
  intro e
  dsimp only [equivStdOfTriple]
  let b := basisOfTriple e
    (a00 • e 0 + a10 • e 1 + a20 • e 2)
    (a01 • e 0 + a11 • e 1 + a21 • e 2)
    (a02 • e 0 + a12 • e 1 + a22 • e 2)
    (mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22) hunit
    (by rw [mat3_00, mat3_10, mat3_20])
    (by rw [mat3_01, mat3_11, mat3_21])
    (by rw [mat3_02, mat3_12, mat3_22])
  have hb := basisOfTriple_std_match (T := T) (T' := T')
    a00 a01 a02 a10 a11 a12 a20 a21 a22 hunit hc
  refine ⟨?_, ?_, ?_⟩
  · have h0 := StdLeibniz3.equivOfBasis_apply_basis b T' hb 0
    rwa [basisOfTriple_zero] at h0
  · have h1 := StdLeibniz3.equivOfBasis_apply_basis b T' hb 1
    rwa [basisOfTriple_one] at h1
  · have h2 := StdLeibniz3.equivOfBasis_apply_basis b T' hb 2
    rwa [basisOfTriple_two] at h2

/-- Alternate presentation of `L₁₃`: `[e₁, e₁] = e₃`,
`[e₁, e₂] = e₂ + lam • e₃`. -/
def tableL13Alt (F : Type*) [CommRing F] (lam : F) : LeibnizTable3 F :=
  twoDimKernelTable 0 1 1 lam 0 0

theorem tableL13Alt_def (F : Type*) [CommRing F] (lam : F) :
    tableL13Alt F lam = twoDimKernelTable 0 1 1 lam 0 0 := rfl

/-- Change-of-basis equivalence from `StdLeibniz3 (tableL13Alt F lam)` to `StdLeibniz3 (tableL13 F)`
via `a₁ = e₁ + e₂`, `a₂ = e₂ + (lam + 1) • e₃`, `a₃ = -e₃`. -/
noncomputable def equivL13Alt {F : Type*} [CommRing F] (lam : F) :
    LeibnizEquiv F (StdLeibniz3 (tableL13Alt F lam)) (StdLeibniz3 (tableL13 F)) :=
  equivStdOfTriple (tableL13Alt F lam) (tableL13 F) 1 0 0 1 1 0 0 (lam + 1) (-1)
    (by
      rw [mat3_det]
      have hd : (1 : F) * 1 * (-1) - 1 * 0 * (lam + 1) - 0 * 1 * (-1) +
          0 * 0 * 0 + 0 * 1 * (lam + 1) - 0 * 1 * 0 = -1 := by ring
      rw [hd]; exact isUnit_one.neg)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL13Alt_def, tableL13_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring)

/-- Explicit action of `equivL13Alt lam` on `e₁ + e₂`, `e₂ + (lam + 1) • e₃`, and `-e₃`. -/
theorem equivL13Alt_apply_basis {F : Type*} [CommRing F] (lam : F) :
    let e := StdLeibniz3.stdBasis (tableL13Alt F lam)
    equivL13Alt lam (e 0 + e 1) = StdLeibniz3.stdBasis (tableL13 F) 0 ∧
      equivL13Alt lam (e 1 + (lam + 1) • e 2) = StdLeibniz3.stdBasis (tableL13 F) 1 ∧
      equivL13Alt lam (-e 2) = StdLeibniz3.stdBasis (tableL13 F) 2 := by
  intro e
  have hunit : IsUnit (mat3 1 0 0 1 1 0 0 (lam + 1) (-1)).det := by
    rw [mat3_det]
    have hd : (1 : F) * 1 * (-1) - 1 * 0 * (lam + 1) - 0 * 1 * (-1) +
        0 * 0 * 0 + 0 * 1 * (lam + 1) - 0 * 1 * 0 = -1 := by ring
    rw [hd]; exact isUnit_one.neg
  have hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 1 0 0 1 1 0 0 (lam + 1) (-1) p i *
        mat3 1 0 0 1 1 0 0 (lam + 1) (-1) q j * (tableL13Alt F lam).table p q k) =
      ∑ m : Fin 3, (tableL13 F).table i j m * mat3 1 0 0 1 1 0 0 (lam + 1) (-1) k m :=
    fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL13Alt_def, tableL13_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring
  have h := equivStdOfTriple_apply_basis (tableL13Alt F lam) (tableL13 F)
    1 0 0 1 1 0 0 (lam + 1) (-1) hunit hc
  simp only [one_smul, zero_smul, add_zero, zero_add, neg_smul] at h
  exact h

/-- Induced Lie algebra isomorphism of derivation Lie algebras for `L₁₃` under `\label{rem:basis}`.
-/
noncomputable def derivationEquivL13Alt {F : Type*} [CommRing F] (lam : F) :
    derivationLieAlgebra F (StdLeibniz3 (tableL13Alt F lam)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL13 F)) :=
  derivationLieAlgebra.congr (equivL13Alt lam)

/-- Alternate presentation of `L₁₄(1)`: `[e₁, e₁] = [e₁, e₃] = e₃`,
`[e₁, e₂] = e₂`. -/
def tableL14OneAlt (F : Type*) [CommRing F] : LeibnizTable3 F :=
  twoDimKernelTable 0 1 1 0 0 1

theorem tableL14OneAlt_def (F : Type*) [CommRing F] :
    tableL14OneAlt F = twoDimKernelTable 0 1 1 0 0 1 := rfl

/-- Change-of-basis equivalence from `StdLeibniz3 (tableL14OneAlt F)` to
`StdLeibniz3 (tableL14 (1 : F))` via `a₁ = e₁`, `a₂ = e₃`, `a₃ = e₂`. -/
noncomputable def equivL14OneAlt {F : Type*} [CommRing F] :
    LeibnizEquiv F (StdLeibniz3 (tableL14OneAlt F)) (StdLeibniz3 (tableL14 (1 : F))) :=
  equivStdOfTriple (tableL14OneAlt F) (tableL14 (1 : F)) 1 0 0 0 0 1 0 1 0
    (by
      rw [mat3_det]
      have hd : (1 : F) * 0 * 0 - 1 * 1 * 1 - 0 * 0 * 0 +
          0 * 1 * 0 + 0 * 0 * 1 - 0 * 0 * 0 = -1 := by ring
      rw [hd]; exact isUnit_one.neg)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL14OneAlt_def, tableL14_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring)

/-- Explicit action of `equivL14OneAlt` on the swapped basis `(e₁, e₃, e₂)`. -/
theorem equivL14OneAlt_apply_basis {F : Type*} [CommRing F] :
    let e := StdLeibniz3.stdBasis (tableL14OneAlt F)
    equivL14OneAlt (e 0) = StdLeibniz3.stdBasis (tableL14 (1 : F)) 0 ∧
      equivL14OneAlt (e 2) = StdLeibniz3.stdBasis (tableL14 (1 : F)) 1 ∧
      equivL14OneAlt (e 1) = StdLeibniz3.stdBasis (tableL14 (1 : F)) 2 := by
  intro e
  have hunit : IsUnit (mat3 (1 : F) 0 0 0 0 1 0 1 0).det := by
    rw [mat3_det]
    have hd : (1 : F) * 0 * 0 - 1 * 1 * 1 - 0 * 0 * 0 +
        0 * 1 * 0 + 0 * 0 * 1 - 0 * 0 * 0 = -1 := by ring
    rw [hd]; exact isUnit_one.neg
  have hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 (1 : F) 0 0 0 0 1 0 1 0 p i *
        mat3 (1 : F) 0 0 0 0 1 0 1 0 q j * (tableL14OneAlt F).table p q k) =
      ∑ m : Fin 3, (tableL14 (1 : F)).table i j m * mat3 (1 : F) 0 0 0 0 1 0 1 0 k m :=
    fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL14OneAlt_def, tableL14_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring
  have h := equivStdOfTriple_apply_basis (tableL14OneAlt F) (tableL14 (1 : F))
    1 0 0 0 0 1 0 1 0 hunit hc
  simp only [one_smul, zero_smul, add_zero, zero_add] at h
  exact h

/-- Induced Lie algebra isomorphism of derivation Lie algebras for `L₁₄(1)` under
`\label{rem:basis}`. -/
noncomputable def derivationEquivL14OneAlt {F : Type*} [CommRing F] :
    derivationLieAlgebra F (StdLeibniz3 (tableL14OneAlt F)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL14 (1 : F))) :=
  derivationLieAlgebra.congr equivL14OneAlt

/-- Alternate presentation of `L₁₅`: `[e₁, e₁] = [e₁, e₃] = e₃`,
`[e₁, e₂] = e₂ + lam • e₃`. -/
def tableL15Alt (F : Type*) [CommRing F] (lam : F) : LeibnizTable3 F :=
  twoDimKernelTable 0 1 1 lam 0 1

theorem tableL15Alt_def (F : Type*) [CommRing F] (lam : F) :
    tableL15Alt F lam = twoDimKernelTable 0 1 1 lam 0 1 := rfl

/-- Change-of-basis equivalence from `StdLeibniz3 (tableL15Alt F lam)` to `StdLeibniz3 (tableL15 F)`
for `lam ≠ 0` via `a₁ = e₁ + e₂ - (1 + lam) • e₃`, `a₂ = e₂`, `a₃ = lam • e₃`. -/
noncomputable def equivL15Alt {F : Type*} [Field F] (lam : F) (hlam : lam ≠ 0) :
    LeibnizEquiv F (StdLeibniz3 (tableL15Alt F lam)) (StdLeibniz3 (tableL15 F)) :=
  equivStdOfTriple (tableL15Alt F lam) (tableL15 F) 1 0 0 1 1 0 (-(1 + lam)) 0 lam
    (by
      rw [mat3_det]
      have hd : (1 : F) * 1 * lam - 1 * 0 * 0 - 0 * 1 * lam +
          0 * 0 * (-(1 + lam)) + 0 * 1 * 0 - 0 * 1 * (-(1 + lam)) = lam := by ring
      rw [hd]; exact hlam.isUnit)
    (fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL15Alt_def, tableL15_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring)

/-- Explicit action of `equivL15Alt lam hlam` on `e₁ + e₂ - (1 + lam) • e₃`, `e₂`, and
`lam • e₃`. -/
theorem equivL15Alt_apply_basis {F : Type*} [Field F] (lam : F) (hlam : lam ≠ 0) :
    let e := StdLeibniz3.stdBasis (tableL15Alt F lam)
    equivL15Alt lam hlam (e 0 + e 1 - (1 + lam) • e 2) = StdLeibniz3.stdBasis (tableL15 F) 0 ∧
      equivL15Alt lam hlam (e 1) = StdLeibniz3.stdBasis (tableL15 F) 1 ∧
      equivL15Alt lam hlam (lam • e 2) = StdLeibniz3.stdBasis (tableL15 F) 2 := by
  intro e
  have hunit : IsUnit (mat3 1 0 0 1 1 0 (-(1 + lam)) 0 lam).det := by
    rw [mat3_det]
    have hd : (1 : F) * 1 * lam - 1 * 0 * 0 - 0 * 1 * lam +
        0 * 0 * (-(1 + lam)) + 0 * 1 * 0 - 0 * 1 * (-(1 + lam)) = lam := by ring
    rw [hd]; exact hlam.isUnit
  have hc : ∀ i j k : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        mat3 1 0 0 1 1 0 (-(1 + lam)) 0 lam p i *
        mat3 1 0 0 1 1 0 (-(1 + lam)) 0 lam q j * (tableL15Alt F lam).table p q k) =
      ∑ m : Fin 3, (tableL15 F).table i j m * mat3 1 0 0 1 1 0 (-(1 + lam)) 0 lam k m :=
    fun i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [tableL15Alt_def, tableL15_def, twoDimKernelTable_table, mat3_00, mat3_01,
          mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, Fin.sum_univ_three,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero,
          add_zero, zero_add] <;> ring
  have h := equivStdOfTriple_apply_basis (tableL15Alt F lam) (tableL15 F)
    1 0 0 1 1 0 (-(1 + lam)) 0 lam hunit hc
  simp only [one_smul, zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- Induced Lie algebra isomorphism of derivation Lie algebras for `L₁₅` under `\label{rem:basis}`.
-/
noncomputable def derivationEquivL15Alt {F : Type*} [Field F] (lam : F) (hlam : lam ≠ 0) :
    derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL15 F)) :=
  derivationLieAlgebra.congr (equivL15Alt lam hlam)

end AlternatePresentations

/-! ### Derivation Lie algebra of `L₁₂` -/

section L12Section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Derivation Lie algebra of `L₁₂` over an arbitrary field `F` in every characteristic:
3-dimensional, with matrix form `mat3 a 0 0 b (2 * a) 0 c b (3 * a)`, basis `u, v, w`
satisfying `⁅u, v⁆ = v` and `⁅u, w⁆ = (2 : F) • w`, semidirect decomposition
`(F v ⊕ F w) ⋊ F u`, and central `w` when `ringChar F = 2`. -/
theorem derivation_L12 {F : Type*} [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F))).range ↔
        ∃ a b c : F, M = mat3 a 0 0 b (2 * a) 0 c b (3 * a)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F))) = 3 ∧
    ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 0) =
        mat3 1 0 0 0 2 0 0 0 3 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 1) =
        mat3 0 0 0 1 0 0 0 1 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 2) =
        mat3 0 0 0 0 0 0 1 0 0 ∧
      ⁅b 0, b 1⁆ = b 1 ∧
      ⁅b 0, b 2⁆ = (2 : F) • b 2 ∧
      (ringChar F = 2 →
        b 2 ∈ LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F))) ∧
        Submodule.span F {b 2} ≤
          (LieAlgebra.center F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F)))).toSubmodule) ∧
      ∃ (I : LieIdeal F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F))))
        (H : LieSubalgebra F (derivationLieAlgebra F (StdLeibniz3 (tableL12 F)))),
        I.toSubmodule = Submodule.span F {b 1, b 2} ∧
        H.toSubmodule = Submodule.span F {b 0} ∧
        IsLieAbelian I ∧ IsLieAbelian H ∧
        IsCompl I.toSubmodule H.toSubmodule ∧
        Nonempty ((↥I ⋊⁅(LieIdeal.ad I).comp H.incl⁆ ↥H) ≃ₗ⁅F⁆
          derivationLieAlgebra F (StdLeibniz3 (tableL12 F))) := by
  let D := derivationLieAlgebra F (StdLeibniz3 (tableL12 F))
  let p0 : (Fin 3 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 3 → F) →ₗ[F] F := LinearMap.proj 1
  let p2 : (Fin 3 → F) →ₗ[F] F := LinearMap.proj 2
  let param : (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F :=
    mat3Param p0 0 0 p1 ((2 : F) • p0) 0 p2 p1 ((3 : F) • p0)
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 3 → F) := mat3Coord3 0 0 1 0 2 0
  have hmem : ∀ c : Fin 3 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F))).range := by
    intro c; rw [tableL12_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
      mat3_20, mat3_21, mat3_22, p0, p1, p2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  have hleft : ∀ c : Fin 3 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord3, param, p0, p1, p2]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F))).range,
      param (coord M) = M := by
    intro M hM; rw [tableL12_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
    rcases hM with ⟨h01, h02, h11, h21, h12, h22, _, _⟩
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.coe_proj,
      smul_eq_mul, coord, mat3Coord3, LinearMap.pi_apply, Matrix.cons_val,
      mat3EntryHom_apply, p0, p1, p2]
    refine ⟨trivial, h01.symm, h02.symm, trivial, ?_, ?_, trivial, ?_, ?_⟩
    · linear_combination -h11
    · linear_combination -h12
    · linear_combination -h21
    · linear_combination -h22 - h11
  have hrange := param3_range_iff param coord (fun a b c ↦ mat3 a 0 0 b (2 * a) 0 c b (3 * a))
    (fun a b c ↦ by simp [param, p0, p1, p2]) hmem hright
  have hdim : Module.finrank F D = 3 := finrank_derivation_eq_of_param param coord hmem hleft hright
  let b := param3Basis param coord hmem hleft hright
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 0) =
      mat3 1 0 0 0 2 0 0 0 3 := by
    rw [toMatrixHom_param3Basis_zero]; simp [param, p0, p1, p2]
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 1) =
      mat3 0 0 0 1 0 0 0 1 0 := by
    rw [toMatrixHom_param3Basis_one]; simp [param, p0, p1, p2]
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL12 F)) (b 2) =
      mat3 0 0 0 0 0 0 1 0 0 := by
    rw [toMatrixHom_param3Basis_two]; simp [param, p0, p1, p2]
  have h01_br : ⁅b 0, b 1⁆ = b 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h02_br : ⁅b 0, b 2⁆ = (2 : F) • b 2 := by
    apply bracket_eq_of_toMatrixHom
    rw [hb0, hb2, map_smul, hb2, mat3_lie, mat3_smul, mat3_eq_iff]
    simp only [smul_eq_mul]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12_br : ⁅b 1, b 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hchar2 : ringChar F = 2 →
      b 2 ∈ LieAlgebra.center F D ∧
      Submodule.span F {b 2} ≤ (LieAlgebra.center F D).toSubmodule := by
    intro h2
    have hmemC : b 2 ∈ LieAlgebra.center F D := mem_lieCenter_of_basis b fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [h02_br, two_eq_zero_iff_ringChar_eq_two.mpr h2, zero_smul]
      · exact h12_br
      · exact lie_self (b 2)
    exact ⟨hmemC, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmemC)⟩
  let s : Set (Fin 3) := {1, 2}
  let t : Set (Fin 3) := {0}
  have hst : IsCompl s t := by
    have hcomp : t = sᶜ := by ext i; fin_cases i <;> simp [s, t]
    rw [hcomp]; exact isCompl_compl
  have himg_s : b '' s = {b 1, b 2} := by ext x; simp [s]
  have himg_t : b '' t = {b 0} := by ext x; simp [t]
  have ht_ideal : ∀ i : Fin 3, ∀ y ∈ b '' s, ⁅b i, y⁆ ∈ Submodule.span F (b '' s) := by
    intro i y hy; rw [himg_s] at hy ⊢
    have hb1m : b 1 ∈ Submodule.span F ({b 1, b 2} : Set D) :=
      Submodule.subset_span (Set.mem_insert (b 1) {b 2})
    have hb2m : b 2 ∈ Submodule.span F ({b 1, b 2} : Set D) :=
      Submodule.subset_span (Set.mem_insert_of_mem (b 1) rfl)
    rcases hy with rfl | rfl <;>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [h01_br]; exact hb1m
    · rw [lie_self]; exact Submodule.zero_mem _
    · rw [← lie_skew, h12_br, neg_zero]; exact Submodule.zero_mem _
    · rw [h02_br]; exact Submodule.smul_mem _ (2 : F) hb2m
    · rw [h12_br]; exact Submodule.zero_mem _
    · rw [lie_self]; exact Submodule.zero_mem _
  have hs_sub : ∀ x ∈ b '' t, ∀ y ∈ b '' t, ⁅x, y⁆ ∈ Submodule.span F (b '' t) := by
    intro x hx y hy; rw [himg_t] at hx hy ⊢; rcases hx with rfl; rcases hy with rfl
    rw [lie_self]; exact Submodule.zero_mem _
  obtain ⟨hI, hH, hcompl, hsemi⟩ := semiDirect_of_basis_compl b hst ht_ideal hs_sub
  let I := lieIdealOfSpan b (b '' s) ht_ideal
  let H := lieSubalgebraOfSpan (b '' t) hs_sub
  have hIab : IsLieAbelian I :=
    isLieAbelian_of_span I.toLieSubalgebra (b '' s) rfl fun x hx y hy ↦ by
      rw [himg_s] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact lie_self _
      · exact h12_br
      · rw [← lie_skew, h12_br, neg_zero]
      · exact lie_self _
  have hHab : IsLieAbelian H := isLieAbelian_of_span H (b '' t) rfl fun x hx y hy ↦ by
    rw [himg_t] at hx hy; rcases hx with rfl; rcases hy with rfl; exact lie_self _
  exact ⟨hrange, hdim, b, hb0, hb1, hb2, h01_br, h02_br, hchar2,
    I, H, hI.trans (by rw [himg_s]), hH.trans (by rw [himg_t]), hIab, hHab, hcompl, hsemi⟩

end L12Section

/-! ### Derivation Lie algebra of `L₁₃` -/

section L13Section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Derivation Lie algebra of `L₁₃` over an arbitrary field `F`: 2-dimensional abelian Lie
algebra with matrix form `mat3 0 0 0 a a 0 b a 0`, decomposing as `F u ⊕ F v`. -/
theorem derivation_L13 {F : Type*} [Field F] :
    IsAbelian2DDeriv (tableL13 F) (fun a b ↦ mat3 0 0 0 a a 0 b a 0)
      (mat3 0 0 0 1 1 0 0 1 0) (mat3 0 0 0 0 0 0 1 0 0) := by
  let p0 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 1
  let param : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F := mat3Param 0 0 0 p0 p0 0 p1 p0 0
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) := mat3Coord2 1 0 2 0
  have hmem : ∀ c : Fin 2 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL13 F))).range := by
    intro c; rw [tableL13_def, mem_range_toMatrixHom_twoDimKernelTable_iff]; simp [param, p0, p1]
  have hleft : ∀ c : Fin 2 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord2, param, p0, p1]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL13 F))).range,
      param (coord M) = M := by
    intro M hM; rw [tableL13_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
    rcases hM with ⟨h01, h02, h11, h21, h12, h22, h7, _⟩
    have h12_0 : M 1 2 = 0 := by linear_combination -h7
    have h00_0 : M 0 0 = 0 := by linear_combination -h12 + h12_0
    rw [h00_0] at h11 h22
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.coe_proj, coord, mat3Coord2,
      LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply, p0, p1]
    refine ⟨h00_0.symm, h01.symm, h02.symm, trivial, ?_, h12_0.symm, trivial, ?_, ?_⟩
    · linear_combination -h11
    · linear_combination -h21
    · linear_combination -h22 - h11 + h21
  have hcomm : ⁅param ![1, 0], param ![0, 1]⁆ = 0 := by
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.proj_apply,
      vec2_0, vec2_1, p0, p1]
    rw [mat3_lie, mat3_zero, mat3_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hab := abelian2DOfParam param coord hmem hleft hright hcomm
  simpa [IsAbelian2DDeriv, param, p0, p1] using hab

/-- Derivation Lie algebra invariants of the alternate presentation `tableL13Alt F lam`,
transported along `derivationEquivL13Alt lam`. -/
theorem derivation_L13Alt {F : Type*} [Field F] (lam : F) :
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL13Alt F lam))) = 2 ∧
    IsLieAbelian (derivationLieAlgebra F (StdLeibniz3 (tableL13Alt F lam))) ∧
    Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL13Alt F lam)) ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL13 F))) := by
  rcases derivation_L13 (F := F) with ⟨_, hdim, _, _, _, _, hab, _⟩
  exact transport_abelian_deriv (derivationEquivL13Alt lam) hdim hab

end L13Section

/-! ### Derivation Lie algebra of `L₁₄(ρ)` -/

section L14Section

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem mem_range_toMatrixHom_L14_one_iff {F : Type*} [CommRing F]
    (M : Matrix (Fin 3) (Fin 3) F) :
    M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range ↔
      M 0 0 = 0 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = M 1 0 ∧ M 2 1 = M 2 0 := by
  rw [tableL14_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
  constructor
  · rintro ⟨h01, h02, h11, h21, h3, _, _, _⟩
    have h00 : M 0 0 = 0 := by linear_combination -h3
    rw [h00] at h11
    exact ⟨h00, h01, h02, by linear_combination h11, by linear_combination h21⟩
  · rintro ⟨h00, h01, h02, h11, h21⟩; rw [h00] at *
    exact ⟨h01, h02, by linear_combination h11, by linear_combination h21,
      by ring, by ring, by ring, by ring⟩

/-- Explicit Lie algebra isomorphism `gl₂(F) ≃ₗ⁅F⁆ Der(L₁₄(1))` sending `B = mat2 a c b d` to the
derivation with matrix `mat3 0 0 0 a a c b b d`. -/
noncomputable def gl2EquivDerivationL14One {F : Type*} [CommRing F] :
    Matrix (Fin 2) (Fin 2) F ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL14 (1 : F))) where
  toFun B :=
    derivationOfMatrix (mat3 0 0 0 (B 0 0) (B 0 0) (B 0 1) (B 1 0) (B 1 0) (B 1 1))
      (by rw [mem_range_toMatrixHom_L14_one_iff]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp)
  invFun D :=
    let M := derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) D
    mat2 (M 1 0) (M 1 2) (M 2 0) (M 2 2)
  map_add' B C := by
    rw [← toMatrixHom_eq_iff, map_add, toMatrixHom_derivationOfMatrix,
      toMatrixHom_derivationOfMatrix, toMatrixHom_derivationOfMatrix, mat3_add, mat3_eq_iff]
    exact ⟨by ring, by ring, by ring, rfl, rfl, rfl, rfl, rfl, rfl⟩
  map_smul' r B := by
    rw [← toMatrixHom_eq_iff, map_smul, toMatrixHom_derivationOfMatrix,
      toMatrixHom_derivationOfMatrix, mat3_smul, mat3_eq_iff]
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_zero]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  map_lie' {B C} := by
    rw [← toMatrixHom_eq_iff, LieHom.map_lie, toMatrixHom_derivationOfMatrix,
      toMatrixHom_derivationOfMatrix, toMatrixHom_derivationOfMatrix]
    have hB : B = mat2 (B 0 0) (B 0 1) (B 1 0) (B 1 1) := (mat2_eta B).symm
    have hC : C = mat2 (C 0 0) (C 0 1) (C 1 0) (C 1 1) := (mat2_eta C).symm
    conv_lhs => rw [hB, hC, mat2_lie]
    simp only [mat2_00, mat2_01, mat2_10, mat2_11]
    rw [mat3_lie, mat3_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  left_inv B := by
    dsimp only; rw [toMatrixHom_derivationOfMatrix, mat3_10, mat3_12, mat3_20, mat3_22]
    exact mat2_eta B
  right_inv D := by
    dsimp only; rw [← toMatrixHom_eq_iff, toMatrixHom_derivationOfMatrix]
    let M := derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) D
    obtain ⟨h00, h01, h02, h11, h21⟩ := (mem_range_toMatrixHom_L14_one_iff M).mp ⟨D, rfl⟩
    rw [mat2_00, mat2_01, mat2_10, mat2_11, mat3_eq_iff_entries]
    exact ⟨h00.symm, h01.symm, h02.symm, rfl, h11.symm, rfl, rfl, h21.symm, rfl⟩

@[simp] theorem toMatrixHom_gl2EquivDerivationL14One {F : Type*} [CommRing F]
    (B : Matrix (Fin 2) (Fin 2) F) :
    derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))
      (gl2EquivDerivationL14One B) =
      mat3 0 0 0 (B 0 0) (B 0 0) (B 0 1) (B 1 0) (B 1 0) (B 1 1) := by
  change derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))
    (gl2EquivDerivationL14One.toFun B) = _
  dsimp only [gl2EquivDerivationL14One]; rw [toMatrixHom_derivationOfMatrix]

/-- Derivation Lie algebra of `L₁₄(ρ)` for `ρ ≠ 0` and `ρ ≠ 1`:
2-dimensional abelian Lie algebra with matrix form `mat3 0 0 0 a a 0 0 0 b`. -/
theorem derivation_L14_ne_one {F : Type*} [Field F] (ρ : F) (hρ : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    IsAbelian2DDeriv (tableL14 ρ) (fun a b ↦ mat3 0 0 0 a a 0 0 0 b)
      (mat3 0 0 0 1 1 0 0 0 0) (mat3 0 0 0 0 0 0 0 0 1) := by
  let p0 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 1
  let param : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F := mat3Param 0 0 0 p0 p0 0 0 0 p1
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) := mat3Coord2 1 0 2 2
  have hmem : ∀ c : Fin 2 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ))).range := by
    intro c; rw [tableL14_def, mem_range_toMatrixHom_twoDimKernelTable_iff]; simp [param, p0, p1]
  have hleft : ∀ c : Fin 2 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord2, param, p0, p1]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ))).range,
      param (coord M) = M := by
    intro M hM; rw [tableL14_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
    rcases hM with ⟨h01, h02, h11, h21, h3, h4, h5, _⟩
    have h00 : M 0 0 = 0 := by linear_combination -h3
    have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
    have h21_0 : M 2 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h4 : (ρ - 1) * M 2 1 = 0)).resolve_left hρ1'
    have h20_0 : M 2 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h21 + h21_0 : ρ * M 2 0 = 0)).resolve_left hρ
    have h12_0 : M 1 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination h5 : (ρ - 1) * M 1 2 = 0)).resolve_left hρ1'
    rw [h00] at h11
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.coe_proj, coord, mat3Coord2,
      LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply, p0, p1]
    refine ⟨h00.symm, h01.symm, h02.symm, trivial, ?_, h12_0.symm, h20_0.symm, h21_0.symm, trivial⟩
    linear_combination -h11
  have hcomm : ⁅param ![1, 0], param ![0, 1]⁆ = 0 := by
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.proj_apply,
      vec2_0, vec2_1, p0, p1]
    rw [mat3_lie, mat3_zero, mat3_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hab := abelian2DOfParam param coord hmem hleft hright hcomm
  simpa [IsAbelian2DDeriv, param, p0, p1] using hab

/-- Derivation Lie algebra of `L₁₄(1)`: 4-dimensional Lie algebra with
matrix form `mat3 0 0 0 a a c b b d`, isomorphic to `gl₂(F)` via `gl2EquivDerivationL14One`. -/
theorem derivation_L14_one {F : Type*} [Field F] :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range ↔
        ∃ a b c d : F, M = mat3 0 0 0 a a c b b d) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL14 (1 : F)))) = 4 ∧
    (∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL14 (1 : F)))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) (b 0) =
        mat3 0 0 0 1 1 0 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) (b 1) =
        mat3 0 0 0 0 0 0 1 1 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) (b 2) =
        mat3 0 0 0 0 0 1 0 0 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F))) (b 3) =
        mat3 0 0 0 0 0 0 0 0 1) ∧
    (∀ a b c d : F,
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))
        (gl2EquivDerivationL14One (mat2 a c b d)) = mat3 0 0 0 a a c b b d) := by
  let p0 : (Fin 4 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 4 → F) →ₗ[F] F := LinearMap.proj 1
  let p2 : (Fin 4 → F) →ₗ[F] F := LinearMap.proj 2
  let p3 : (Fin 4 → F) →ₗ[F] F := LinearMap.proj 3
  let param : (Fin 4 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F := mat3Param 0 0 0 p0 p0 p2 p1 p1 p3
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 4 → F) := mat3Coord4 1 0 2 0 1 2 2 2
  have hmem : ∀ c : Fin 4 → F,
      param c ∈
        (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range := by
    intro c; rw [mem_range_toMatrixHom_L14_one_iff]; simp [param, p0, p1, p2, p3]
  have hleft : ∀ c : Fin 4 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord4, param, p0, p1, p2, p3]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range,
      param (coord M) = M := by
    intro M hM; rw [mem_range_toMatrixHom_L14_one_iff] at hM
    rcases hM with ⟨h00, h01, h02, h11, h21⟩
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.coe_proj, coord, mat3Coord4,
      LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply, p0, p1, p2, p3]
    exact ⟨h00.symm, h01.symm, h02.symm, trivial, h11.symm, trivial, trivial, h21.symm, trivial⟩
  have hrange : ∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 (1 : F)))).range ↔
        ∃ a b c d : F, M = mat3 0 0 0 a a c b b d := by
    intro M; rw [derivationLieAlgebra_mem_range_iff_of_param param coord hmem hright]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v 0, v 1, v 2, v 3, by rw [hv]; simp [param, p0, p1, p2, p3]⟩,
      fun ⟨a, b, c, d, hM⟩ ↦ ⟨![a, b, c, d], by rw [hM]; simp [param, p0, p1, p2, p3]⟩⟩
  let b := derivationBasisOfParam param coord hmem hleft hright
  refine ⟨hrange, finrank_derivation_eq_of_param param coord hmem hleft hright,
    ⟨b, ?_, ?_, ?_, ?_⟩, fun a b c d ↦ by simp⟩
  · rw [toMatrixHom_derivationBasisOfParam, piSingle4_val]; simp [param, p0, p1, p2, p3]
  · rw [toMatrixHom_derivationBasisOfParam, piSingle4_val]; simp [param, p0, p1, p2, p3]
  · rw [toMatrixHom_derivationBasisOfParam, piSingle4_val]; simp [param, p0, p1, p2, p3]
  · rw [toMatrixHom_derivationBasisOfParam, piSingle4_val]; simp [param, p0, p1, p2, p3]

/-- Combined theorem for `L₁₄(ρ)` (`ρ ≠ 0`), distinguishing the generic
2D abelian case `ρ ≠ 1` and the exceptional 4D case `ρ = 1` isomorphic to `gl₂(F)`. -/
theorem derivation_L14 {F : Type*} [Field F] (ρ : F) (hρ : ρ ≠ 0) :
    (ρ ≠ 1 → IsAbelian2DDeriv (tableL14 ρ) (fun a b ↦ mat3 0 0 0 a a 0 0 0 b)
      (mat3 0 0 0 1 1 0 0 0 0) (mat3 0 0 0 0 0 0 0 0 1)) ∧
    (ρ = 1 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ))).range ↔
          ∃ a b c d : F, M = mat3 0 0 0 a a c b b d) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL14 ρ))) = 4 ∧
      (∃ b : Module.Basis (Fin 4) F (derivationLieAlgebra F (StdLeibniz3 (tableL14 ρ))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ)) (b 0) =
          mat3 0 0 0 1 1 0 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ)) (b 1) =
          mat3 0 0 0 0 0 0 1 1 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ)) (b 2) =
          mat3 0 0 0 0 0 1 0 0 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ)) (b 3) =
          mat3 0 0 0 0 0 0 0 0 1) ∧
      ∃ e : Matrix (Fin 2) (Fin 2) F ≃ₗ⁅F⁆ derivationLieAlgebra F (StdLeibniz3 (tableL14 ρ)),
        ∀ a b c d : F,
          derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL14 ρ))
            (e (mat2 a c b d)) = mat3 0 0 0 a a c b b d) := by
  refine ⟨fun hρ1 ↦ derivation_L14_ne_one ρ hρ hρ1, fun h1 ↦ ?_⟩
  subst h1
  rcases derivation_L14_one (F := F) with ⟨hr, hd, hb, hgl2⟩
  exact ⟨hr, hd, hb, gl2EquivDerivationL14One, hgl2⟩

/-- Derivation Lie algebra invariants of the alternate presentation `tableL14OneAlt F`,
transported along `gl2EquivDerivationL14One` and
`derivationEquivL14OneAlt`. -/
theorem derivation_L14OneAlt {F : Type*} [Field F] :
    Nonempty (Matrix (Fin 2) (Fin 2) F ≃ₗ⁅F⁆
      derivationLieAlgebra F (StdLeibniz3 (tableL14OneAlt F))) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL14OneAlt F))) = 4 := by
  let e := gl2EquivDerivationL14One.trans (derivationEquivL14OneAlt (F := F)).symm
  exact ⟨⟨e⟩,
    (derivationEquivL14OneAlt (F := F)).toLinearEquiv.finrank_eq.trans
      (derivation_L14_one (F := F)).2.1⟩

end L14Section

/-! ### Derivation Lie algebra of `L₁₅` -/

section L15Section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Derivation Lie algebra of `L₁₅` when `ringChar F ≠ 2`: 2-dimensional abelian Lie algebra
with matrix form `mat3 0 0 0 a a 0 b (a + b) a`. -/
theorem derivation_L15_char_ne_two {F : Type*} [Field F] (h2 : ringChar F ≠ 2) :
    IsAbelian2DDeriv (tableL15 F) (fun a b ↦ mat3 0 0 0 a a 0 b (a + b) a)
      (mat3 0 0 0 1 1 0 0 1 1) (mat3 0 0 0 0 0 0 1 1 0) := by
  let p0 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 1
  let param : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F :=
    mat3Param 0 0 0 p0 p0 0 p1 (p0 + p1) p0
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) := mat3Coord2 1 0 2 0
  have hmem : ∀ c : Fin 2 → F,
      param c ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range := by
    intro c; rw [tableL15_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.proj_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
      mat3_20, mat3_21, mat3_22, p0, p1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  have hleft : ∀ c : Fin 2 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord2, param, p0, p1]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range,
      param (coord M) = M := by
    intro M hM; rw [tableL15_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
    rcases hM with ⟨h01, h02, h11, h21, h12, h22, _, h8⟩
    have h00_0 : M 0 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination -h8 - h12 : 2 * M 0 0 = 0)).resolve_left
        (ringChar_ne_two_iff.mp h2)
    rw [h00_0] at h11 h12 h22
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.coe_proj,
      coord, mat3Coord2, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply, p0, p1]
    refine ⟨h00_0.symm, h01.symm, h02.symm, trivial, ?_, ?_, trivial, ?_, ?_⟩
    · linear_combination -h11
    · linear_combination -h12
    · linear_combination -h21
    · linear_combination -h22 - h11
  have hcomm : ⁅param ![1, 0], param ![0, 1]⁆ = 0 := by
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.proj_apply, vec2_0, vec2_1, add_zero, zero_add, p0, p1]
    rw [mat3_lie, mat3_zero, mat3_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hab := abelian2DOfParam param coord hmem hleft hright hcomm
  simpa [IsAbelian2DDeriv, param, p0, p1] using hab

private def paramL15Char2 (F : Type*) [CommRing F] :
    (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) 0 0 (c 1) (c 1) (c 0) (c 2) (c 1 + c 2) (c 0 + c 1)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL15Char2_apply {F : Type*} [CommRing F] (c : Fin 3 → F) :
    paramL15Char2 F c = mat3 (c 0) 0 0 (c 1) (c 1) (c 0) (c 2) (c 1 + c 2) (c 0 + c 1) := rfl

private theorem hmem_L15_char_two {F : Type*} [Field F] (h2 : ringChar F = 2) (c : Fin 3 → F) :
    paramL15Char2 F c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL15_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
  simp only [paramL15Char2_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_20, mat3_21, mat3_22]
  refine ⟨trivial, trivial, ?_, by ring, by ring, by ring, by ring, ?_⟩
  · linear_combination -(c 0) * ht
  · linear_combination -(c 0) * ht

private theorem hright_L15_char_two {F : Type*} [Field F] (h2 : ringChar F = 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range) :
    paramL15Char2 F (mat3Coord3 0 0 1 0 2 0 M) = M := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL15_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
  rcases hM with ⟨h01, h02, h11, h21, h12, h22, _, _⟩
  rw [ht, zero_mul, zero_add] at h11
  rw [paramL15Char2_apply, mat3_eq_iff_entries]
  simp only [mat3Coord3, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
  refine ⟨trivial, h01.symm, h02.symm, trivial, ?_, ?_, trivial, ?_, ?_⟩
  · linear_combination -h11
  · linear_combination -h12
  · linear_combination -h21
  · linear_combination -h22 - h11

private theorem hleft_L15_char_two {F : Type*} [CommRing F] (c : Fin 3 → F) :
    mat3Coord3 0 0 1 0 2 0 (paramL15Char2 F c) = c := by
  ext i; fin_cases i <;> simp [mat3Coord3]

private noncomputable def basisL15Char2 {F : Type*} [Field F] (h2 : ringChar F = 2) :
    Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) :=
  param3Basis (paramL15Char2 F) (mat3Coord3 0 0 1 0 2 0)
    (hmem_L15_char_two h2) hleft_L15_char_two (hright_L15_char_two h2)

/-- Derivation Lie algebra of `L₁₅` when `ringChar F = 2`: 3-dimensional Lie algebra with
matrix form `mat3 s 0 0 a a s b (a + b) (s + a)`, basis `u, v, w` satisfying `⁅u, v⁆ = v`
and `v + w ∈ center`, and decomposition `D ≃ₗ⁅F⁆ (F v ⋊ F u) ⊕ F (v + w)`. -/
theorem derivation_L15_char_two {F : Type*} [Field F] (h2 : ringChar F = 2) :
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range ↔
        ∃ s a b : F, M = mat3 s 0 0 a a s b (a + b) (s + a)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) = 3 ∧
    ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 0) =
        mat3 1 0 0 0 0 1 0 0 1 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 1) =
        mat3 0 0 0 1 1 0 0 1 1 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 2) =
        mat3 0 0 0 0 0 0 1 1 0 ∧
      ⁅b 0, b 1⁆ = b 1 ∧
      IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 1 + b 2) := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  have hrange := param3_range_iff (paramL15Char2 F) (mat3Coord3 0 0 1 0 2 0)
    (fun s a b ↦ mat3 s 0 0 a a s b (a + b) (s + a))
    (fun s a b ↦ by simp) (hmem_L15_char_two h2) (hright_L15_char_two h2)
  have hdim : Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) = 3 :=
    finrank_derivation_eq_of_param (paramL15Char2 F) (mat3Coord3 0 0 1 0 2 0)
      (hmem_L15_char_two h2) hleft_L15_char_two (hright_L15_char_two h2)
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))
      (basisL15Char2 h2 0) = mat3 1 0 0 0 0 1 0 0 1 := by
    rw [basisL15Char2, toMatrixHom_param3Basis_zero]; simp
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))
      (basisL15Char2 h2 1) = mat3 0 0 0 1 1 0 0 1 1 := by
    rw [basisL15Char2, toMatrixHom_param3Basis_one]; simp
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))
      (basisL15Char2 h2 2) = mat3 0 0 0 0 0 0 1 1 0 := by
    rw [basisL15Char2, toMatrixHom_param3Basis_two]; simp
  have h01_br : ⁅basisL15Char2 h2 0, basisL15Char2 h2 1⁆ = basisL15Char2 h2 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring, ?_⟩
    · linear_combination -ht
    · linear_combination -ht
  have h02_br : ⁅basisL15Char2 h2 0, basisL15Char2 h2 2⁆ = basisL15Char2 h2 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
    linear_combination -ht
  have h12_br : ⁅basisL15Char2 h2 1, basisL15Char2 h2 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h0z : ⁅basisL15Char2 h2 0, basisL15Char2 h2 1 + basisL15Char2 h2 2⁆ = 0 := by
    rw [lie_add, h01_br, h02_br, ← two_smul F (basisL15Char2 h2 1), ht, zero_smul]
  have h1z : ⁅basisL15Char2 h2 1, basisL15Char2 h2 1 + basisL15Char2 h2 2⁆ = 0 := by
    rw [lie_add, lie_self, h12_br, add_zero]
  exact ⟨hrange, hdim, basisL15Char2 h2, hb0, hb1, hb2, h01_br,
    aff2PlusCenter_shift_of_basis3 (basisL15Char2 h2) h01_br h1z h0z⟩

/-- Combined theorem for `L₁₅`: 2D abelian when `ringChar F ≠ 2` and 3D `(F v ⋊ F u) ⊕ F (v + w)`
when `ringChar F = 2`. -/
theorem derivation_L15 {F : Type*} [Field F] :
    (ringChar F ≠ 2 → IsAbelian2DDeriv (tableL15 F) (fun a b ↦ mat3 0 0 0 a a 0 b (a + b) a)
      (mat3 0 0 0 1 1 0 0 1 1) (mat3 0 0 0 0 0 0 1 1 0)) ∧
    (ringChar F = 2 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F))).range ↔
          ∃ s a b : F, M = mat3 s 0 0 a a s b (a + b) (s + a)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL15 F))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 0) =
          mat3 1 0 0 0 0 1 0 0 1 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 1) =
          mat3 0 0 0 1 1 0 0 1 1 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL15 F)) (b 2) =
          mat3 0 0 0 0 0 0 1 1 0 ∧
        ⁅b 0, b 1⁆ = b 1 ∧
        IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 1 + b 2)) :=
  ⟨derivation_L15_char_ne_two, derivation_L15_char_two⟩

/-- Derivation Lie algebra invariants of the alternate presentation `tableL15Alt F lam`
(`lam ≠ 0`), transported along `derivationEquivL15Alt lam hlam`. -/
theorem derivation_L15Alt {F : Type*} [Field F] (lam : F) (hlam : lam ≠ 0) :
    (ringChar F ≠ 2 →
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam))) = 2 ∧
      IsLieAbelian (derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam))) ∧
      Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam)) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL15 F)))) ∧
    (ringChar F = 2 →
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam))) = 3 ∧
      Nonempty (derivationLieAlgebra F (StdLeibniz3 (tableL15Alt F lam)) ≃ₗ⁅F⁆
        derivationLieAlgebra F (StdLeibniz3 (tableL15 F)))) := by
  let e := derivationEquivL15Alt lam hlam
  refine ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases derivation_L15_char_ne_two h2 with ⟨_, hdim, _, _, _, _, hab, _⟩
    exact transport_abelian_deriv e hdim hab
  · exact ⟨e.toLinearEquiv.finrank_eq.trans (derivation_L15_char_two h2).2.1, ⟨e⟩⟩

end L15Section

/-! ### Derivation Lie algebra of `L₁₆(β, γ)` -/

section L16Section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Derivation Lie algebra of `L₁₆(β, γ)` (`X^2 - C γ * X - C β` irreducible) in the regular
case `ringChar F ≠ 2 ∨ γ ≠ 0`: 2-dimensional abelian Lie algebra with matrix
form `mat3 0 0 0 a (β * b) (β * (a + γ * b)) b (a + γ * b) (γ * a + (β + γ ^ 2) * b)`. -/
theorem derivation_L16_regular {F : Type*} [Field F] (β γ : F)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β))
    (hreg : ringChar F ≠ 2 ∨ γ ≠ 0) :
    β ≠ 0 ∧
    IsAbelian2DDeriv (tableL16 β γ)
      (fun a b ↦ mat3 0 0 0 a (β * b) (β * (a + γ * b)) b (a + γ * b) (γ * a + (β + γ ^ 2) * b))
      (mat3 0 0 0 1 0 β 0 1 γ) (mat3 0 0 0 0 β (β * γ) 1 γ (β + γ ^ 2)) := by
  have hβ : β ≠ 0 := ne_zero_of_irreducible_quad hirr
  let p0 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 0
  let p1 : (Fin 2 → F) →ₗ[F] F := LinearMap.proj 1
  let param : (Fin 2 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F :=
    mat3Param 0 0 0 p0 (β • p1) (β • (p0 + γ • p1)) p1 (p0 + γ • p1)
      (γ • p0 + (β + γ ^ 2) • p1)
  let coord : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin 2 → F) := mat3Coord2 1 0 2 0
  have hmem : ∀ c : Fin 2 → F,
      param c ∈
        (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ))).range := by
    intro c; rw [tableL16_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul, mat3_00, mat3_01, mat3_02,
      mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22, p0, p1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  have hleft : ∀ c : Fin 2 → F, coord (param c) = c := by
    intro c; ext i; fin_cases i <;> simp [coord, mat3Coord2, param, p0, p1]
  have hright : ∀ M ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ))).range,
      param (coord M) = M := by
    intro M hM; rw [tableL16_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
    rcases hM with ⟨h01, h02, h11, h21, h12, h22, h7, h8⟩
    have h00_0 : M 0 0 = 0 := by
      rcases hreg with h2 | hγ
      · exact (mul_eq_zero.mp (by linear_combination -β * h22 - h7 + γ * h12 :
          (2 * β) * M 0 0 = 0)).resolve_left (mul_ne_zero (ringChar_ne_two_iff.mp h2) hβ)
      · exact (mul_eq_zero.mp (by linear_combination -h8 - h12 : γ * M 0 0 = 0)).resolve_left hγ
    rw [h00_0] at h11 h22
    rw [mat3Param_apply, mat3_eq_iff_entries]
    simp only [LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.coe_proj, smul_eq_mul, coord, mat3Coord2, LinearMap.pi_apply,
      Matrix.cons_val, mat3EntryHom_apply, p0, p1]
    refine ⟨h00_0.symm, h01.symm, h02.symm, trivial, ?_, ?_, trivial, ?_, ?_⟩
    · linear_combination -h11
    · linear_combination -h12 - β * h21
    · linear_combination -h21
    · linear_combination -h22 - h11 - γ * h21
  have hcomm : ⁅param ![1, 0], param ![0, 1]⁆ = 0 := by
    simp only [param, mat3Param_apply, LinearMap.zero_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul, vec2_0, vec2_1, mul_zero, add_zero,
      mul_one, zero_add, p0, p1]
    rw [mat3_lie, mat3_zero, mat3_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hab := abelian2DOfParam param coord hmem hleft hright hcomm
  refine ⟨hβ, ?_⟩
  simpa only [IsAbelian2DDeriv, param, mat3Param_apply, LinearMap.zero_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.proj_apply, smul_eq_mul, vec2_0, vec2_1, mul_zero, add_zero,
    mul_one, zero_add, p0, p1] using hab

private def paramL16Char2 {F : Type*} [CommRing F] (β : F) :
    (Fin 3 → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun c := mat3 (c 0) 0 0 (c 1) (β * c 2) (β * c 1) (c 2) (c 1) (c 0 + β * c 2)
  map_add' c d := by
    rw [mat3_add, mat3_eq_iff]; simp only [Pi.add_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1
  map_smul' r c := by
    rw [mat3_smul, mat3_eq_iff]; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring1

@[simp] private theorem paramL16Char2_apply {F : Type*} [CommRing F] (β : F) (c : Fin 3 → F) :
    paramL16Char2 β c = mat3 (c 0) 0 0 (c 1) (β * c 2) (β * c 1) (c 2) (c 1) (c 0 + β * c 2) :=
  rfl

private theorem hmem_L16_char_two {F : Type*} [Field F] (β : F) (h2 : ringChar F = 2)
    (c : Fin 3 → F) :
    paramL16Char2 β c ∈
      (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))).range := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL16_def, mem_range_toMatrixHom_twoDimKernelTable_iff]
  simp only [paramL16Char2_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
    mat3_20, mat3_21, mat3_22]
  refine ⟨trivial, trivial, ?_, by ring, by ring, by ring, ?_, by ring⟩
  · linear_combination -(c 0) * ht
  · linear_combination -(β * c 0) * ht

private theorem hright_L16_char_two {F : Type*} [Field F] (β : F) (h2 : ringChar F = 2)
    (M : Matrix (Fin 3) (Fin 3) F)
    (hM : M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))).range) :
    paramL16Char2 β (mat3Coord3 0 0 1 0 2 0 M) = M := by
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  rw [tableL16_def, mem_range_toMatrixHom_twoDimKernelTable_iff] at hM
  rcases hM with ⟨h01, h02, h11, h21, h12, h22, _, _⟩
  rw [ht, zero_mul, zero_add] at h11
  rw [paramL16Char2_apply, mat3_eq_iff_entries]
  simp only [mat3Coord3, LinearMap.pi_apply, Matrix.cons_val, mat3EntryHom_apply]
  refine ⟨trivial, h01.symm, h02.symm, trivial, ?_, ?_, trivial, ?_, ?_⟩
  · linear_combination -h11
  · linear_combination -h12 - β * h21
  · linear_combination -h21
  · linear_combination -h22 - h11

private theorem hleft_L16_char_two {F : Type*} [CommRing F] (β : F) (c : Fin 3 → F) :
    mat3Coord3 0 0 1 0 2 0 (paramL16Char2 β c) = c := by
  ext i; fin_cases i <;> simp [mat3Coord3]

private noncomputable def basisL16Char2 {F : Type*} [Field F] (β : F) (h2 : ringChar F = 2) :
    Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β 0))) :=
  param3Basis (paramL16Char2 β) (mat3Coord3 0 0 1 0 2 0)
    (hmem_L16_char_two β h2) (hleft_L16_char_two β) (hright_L16_char_two β h2)

/-- Derivation Lie algebra of `L₁₆(β, 0)` (`X^2 - C β` irreducible) in characteristic two:
3-dimensional Lie algebra with matrix form
`mat3 s 0 0 a (β * b) (β * a) b a (s + β * b)`, basis `u, v, w` satisfying `⁅u, v⁆ = v` and
`w ∈ center`, and decomposition `D ≃ₗ⁅F⁆ (F v ⋊ F u) ⊕ F w`. -/
theorem derivation_L16_char_two_zero {F : Type*} [Field F] (β γ : F)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β))
    (h2 : ringChar F = 2) (hγ : γ = 0) :
    β ≠ 0 ∧
    (∀ M : Matrix (Fin 3) (Fin 3) F,
      M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ))).range ↔
        ∃ s a b : F, M = mat3 s 0 0 a (β * b) (β * a) b a (s + β * b)) ∧
    Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β γ))) = 3 ∧
    ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β γ))),
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 0) =
        mat3 1 0 0 0 0 0 0 0 1 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 1) =
        mat3 0 0 0 1 0 β 0 1 0 ∧
      derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 2) =
        mat3 0 0 0 0 β 0 1 0 β ∧
      ⁅b 0, b 1⁆ = b 1 ∧
      IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 2) := by
  have hβ : β ≠ 0 := ne_zero_of_irreducible_quad hirr
  subst hγ
  have ht : (2 : F) = 0 := two_eq_zero_iff_ringChar_eq_two.mpr h2
  have hrange := param3_range_iff (paramL16Char2 β) (mat3Coord3 0 0 1 0 2 0)
    (fun s a b ↦ mat3 s 0 0 a (β * b) (β * a) b a (s + β * b))
    (fun s a b ↦ by simp) (hmem_L16_char_two β h2) (hright_L16_char_two β h2)
  have hdim : Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β 0))) = 3 :=
    finrank_derivation_eq_of_param (paramL16Char2 β) (mat3Coord3 0 0 1 0 2 0)
      (hmem_L16_char_two β h2) (hleft_L16_char_two β) (hright_L16_char_two β h2)
  have hb0 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))
      (basisL16Char2 β h2 0) = mat3 1 0 0 0 0 0 0 0 1 := by
    rw [basisL16Char2, toMatrixHom_param3Basis_zero]; simp
  have hb1 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))
      (basisL16Char2 β h2 1) = mat3 0 0 0 1 0 β 0 1 0 := by
    rw [basisL16Char2, toMatrixHom_param3Basis_one]; simp
  have hb2 : derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β 0))
      (basisL16Char2 β h2 2) = mat3 0 0 0 0 β 0 1 0 β := by
    rw [basisL16Char2, toMatrixHom_param3Basis_two]; simp
  have h01_br : ⁅basisL16Char2 β h2 0, basisL16Char2 β h2 1⁆ = basisL16Char2 β h2 1 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb1, mat3_lie, mat3_eq_iff]
    refine ⟨by ring, by ring, by ring, ?_, by ring, ?_, by ring, by ring, by ring⟩
    · linear_combination -ht
    · linear_combination -β * ht
  have h02_br : ⁅basisL16Char2 β h2 0, basisL16Char2 β h2 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb0, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h12_br : ⁅basisL16Char2 β h2 1, basisL16Char2 β h2 2⁆ = 0 := by
    apply bracket_eq_of_toMatrixHom; rw [hb1, hb2, map_zero, mat3_lie, mat3_zero, mat3_eq_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  exact ⟨hβ, hrange, hdim, basisL16Char2 β h2, hb0, hb1, hb2, h01_br,
    aff2PlusCenter_swap_of_basis3 (basisL16Char2 β h2) h01_br h12_br h02_br⟩

/-- Combined theorem for `L₁₆(β, γ)` with `X^2 - C γ * X - C β` irreducible:
`β ≠ 0`, 2D abelian when `ringChar F ≠ 2 ∨ γ ≠ 0`, and 3D `(F v ⋊ F u) ⊕ F w` when
`ringChar F = 2` and `γ = 0`. -/
theorem derivation_L16 {F : Type*} [Field F] (β γ : F)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β)) :
    β ≠ 0 ∧
    ((ringChar F ≠ 2 ∨ γ ≠ 0) →
      IsAbelian2DDeriv (tableL16 β γ)
        (fun a b ↦ mat3 0 0 0 a (β * b) (β * (a + γ * b)) b (a + γ * b) (γ * a + (β + γ ^ 2) * b))
        (mat3 0 0 0 1 0 β 0 1 γ) (mat3 0 0 0 0 β (β * γ) 1 γ (β + γ ^ 2))) ∧
    (ringChar F = 2 → γ = 0 →
      (∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ (derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ))).range ↔
          ∃ s a b : F, M = mat3 s 0 0 a (β * b) (β * a) b a (s + β * b)) ∧
      Module.finrank F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β γ))) = 3 ∧
      ∃ b : Module.Basis (Fin 3) F (derivationLieAlgebra F (StdLeibniz3 (tableL16 β γ))),
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 0) =
          mat3 1 0 0 0 0 0 0 0 1 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 1) =
          mat3 0 0 0 1 0 β 0 1 0 ∧
        derivationLieAlgebra.toMatrixHom (StdLeibniz3.stdBasis (tableL16 β γ)) (b 2) =
          mat3 0 0 0 0 β 0 1 0 β ∧
        ⁅b 0, b 1⁆ = b 1 ∧
        IsAff2PlusCenterSplit (F := F) (b 1) (b 0) (b 2)) :=
  ⟨ne_zero_of_irreducible_quad hirr,
    fun hreg ↦ (derivation_L16_regular β γ hirr hreg).2,
    fun h2 hγ ↦ (derivation_L16_char_two_zero β γ hirr h2 hγ).2⟩

end L16Section

end Papers.arxiv_2609_24323.Leibniz3D
